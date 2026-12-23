/-
The types of the square faces of the odd Khovanov cube of a planar code.
-/
import Canon.Khovanov.Odd.SignAssignment
import Canon.Lemmas.ExteriorAlgebra.Annihilator
import Canon.Lemmas.Khovanov.Odd.EdgeMapCompose
import Canon.Lemmas.Khovanov.Odd.SquareSigns

/-!
# The faces of the odd cube

Every square face of the cube of resolutions of a diagram code is of exactly one of the types A, C,
X, Y.  Away from ladybug configurations the two composites are equal or opposite over every ring,
and over the integers no integer kills them; on a ladybug configuration both vanish.  In the first case the
sign with which they differ, and in the second the type X or Y, are read off
`KhovanovOdd.squareSign` at the under darts of the turned arrows.

* `OddKhovanov.underTail`: the under dart on the strand at the tail of a turned arrow.
* `OddKhovanov.face_kind`: the two kinds of faces.
* `OddKhovanov.face_type`: every face has one of the four types.
* `OddKhovanov.squareSign_eq_one_of`, `squareSign_eq_neg_one_of`: the prescribed product of each
  type.
-/

namespace OddKhovanov

open Diagram Function KhovanovB.CubeCommutes KhovanovOdd

universe u

variable {R : Type u} [CommRing R] {D : PD}

/-- The under dart on the strand of the `1`-smoothing at the tail of the turned arrow of `c`. -/
def underTail (a : Arrows D) (c : D.Crossing) : ZMod 4 :=
  if D.isOver (a.turnedTail c) then (a.turnedTail c).2 + 1 else (a.turnedTail c).2

section UnderTail

variable (a : Arrows D) (c : D.Crossing)

/-- The dart `underTail a c` lies on the under strand. -/
theorem isOver_underTail : D.isOver (c, underTail a c) = false := by
  obtain ⟨i, e, -⟩ := turned_pair a c
  unfold underTail
  rw [e]
  cases h : D.isOver (c, i)
  · simpa using h
  · simp only [if_true]
    rw [D.isOver_rot, h, Bool.not_true]

/-- Where `c` has the `1`-smoothing, the circle at the tail of the turned arrow is the one through
its under dart. -/
theorem dartCircle_turnedTail {t : D.State} (ht : t c = true) :
    D.dartCircle t (a.turnedTail c) = D.dartCircle t (c, underTail a c) := by
  obtain ⟨i, e, -⟩ := turned_pair a c
  unfold underTail
  rw [e]
  cases h : D.isOver (c, i)
  · simp
  · simp only [if_true]
    rw [← D.dartCircle_smooth t (c, i)]
    unfold PD.smooth
    rw [if_pos (h.trans ht.symm)]

/-- Where `c` has the `1`-smoothing, the circle at the head of the turned arrow is the one through
the opposite under dart. -/
theorem dartCircle_turnedHead {t : D.State} (ht : t c = true) :
    D.dartCircle t (a.turnedHead c) = D.dartCircle t (c, underTail a c + 2) := by
  obtain ⟨i, e, e'⟩ := turned_pair a c
  unfold underTail
  rw [e, e']
  cases h : D.isOver (c, i)
  · simp
  · simp only [if_true]
    rw [← D.dartCircle_smooth t (c, i + 2), show i + 1 + 2 = i + 2 + 1 by ring]
    unfold PD.smooth
    rw [if_pos ((KhovanovB.LadybugFace.isOver_add_two D c i).trans (h.trans ht.symm))]

/-- The difference of the two circles at the turned arrow, read at its under darts. -/
theorem arrowDiff_eq {t : D.State} (ht : t c = true) :
    arrowDiff R a t c = Finsupp.single (D.dartCircle t (c, underTail a c)) 1 -
      Finsupp.single (D.dartCircle t (c, underTail a c + 2)) 1 := by
  rw [arrowDiff, dartCircle_turnedTail a c ht, dartCircle_turnedHead a c ht]

/-- An integer that kills the difference of two circles is zero. -/
theorem smul_arrowDiff_eq_zero {t : D.State}
    (h : D.dartCircle t (c, 0) ≠ D.dartCircle t (c, 2)) {n : ℤ}
    (hn : n • ExteriorAlgebra.ι ℤ (arrowDiff ℤ a t c) = 0) : n = 0 := by
  rw [← map_zsmul, ExteriorAlgebra.ι_eq_zero_iff] at hn
  have h' := congrArg (fun v => v (D.dartCircle t (a.turnedTail c))) hn
  have hne : D.dartCircle t (a.turnedTail c) ≠ D.dartCircle t (a.turnedHead c) := fun e =>
    h ((turnedTail_eq_turnedHead_iff a t).1 e)
  simpa [arrowDiff, Finsupp.single_eq_of_ne hne] using h'

end UnderTail

/-- The value of the composite along the first side of a face. -/
theorem path_apply (a : Arrows D) (f : Face D) (x : (∀ s, CircleExterior R D s)) :
    f.path R a x = Pi.single (update (update f.source f.fst true) f.snd true)
      (edgeMap R a f.edge₂ (edgeMap R a f.edge₁ (x f.source))) := by
  simp only [Face.path, LinearMap.comp_apply, edgeHom, LinearMap.coe_single, LinearMap.proj_apply]
  congr 1
  exact congrArg _ (Pi.single_eq_same (M := CircleExterior R D) _ _)

/-- The value of the composite along the second side of a face. -/
theorem path'_apply (a : Arrows D) (f : Face D) (x : (∀ s, CircleExterior R D s)) :
    f.path' R a x = Pi.single (update (update f.source f.snd true) f.fst true)
      (edgeMap R a f.edge₄ (edgeMap R a f.edge₃ (x f.source))) := by
  simp only [Face.path', LinearMap.comp_apply, edgeHom, LinearMap.coe_single, LinearMap.proj_apply]
  congr 1
  exact congrArg _ (Pi.single_eq_same (M := CircleExterior R D) _ _)

/-- The two composites are proportional, if their values are families over the last state that
are. -/
theorem path_eq_smul_path' {a : Arrows D} {f : Face D}
    (F G : ∀ t, CircleExterior R D f.source → CircleExterior R D t) (σ : R)
    (hF : ∀ ω, edgeMap R a f.edge₂ (edgeMap R a f.edge₁ ω) =
      F (update (update f.source f.fst true) f.snd true) ω)
    (hG : ∀ ω, edgeMap R a f.edge₄ (edgeMap R a f.edge₃ ω) =
      G (update (update f.source f.snd true) f.fst true) ω)
    (h : ∀ ω, F (update (update f.source f.fst true) f.snd true) ω =
      σ • G (update (update f.source f.fst true) f.snd true) ω) :
    f.path R a = σ • f.path' R a := by
  have key : ∀ t t' : D.State, t = t' → ∀ ω,
      (Pi.single t (G t ω) : (∀ s, CircleExterior R D s)) = Pi.single t' (G t' ω) := by
    rintro t _ rfl ω
    rfl
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.smul_apply, path_apply, path'_apply]
  refine (congrArg _ ((hF _).trans (h _))).trans ((Pi.single_smul _ _ _).trans ?_)
  exact congrArg _ ((key _ _ (update_comm f.fst_ne_snd.symm true true f.source).symm _).trans
    (congrArg _ (hG _).symm))

/-- An integer killing the first composite kills its value on the unit. -/
theorem smul_value_eq_zero {a : Arrows D} {f : Face D} {n : ℤ}
    {v : CircleExterior ℤ D (update (update f.source f.fst true) f.snd true)}
    (hv : edgeMap ℤ a f.edge₂ (edgeMap ℤ a f.edge₁ 1) = v) (hn : n • f.path ℤ a = 0) :
    n • v = 0 := by
  subst hv
  have h := congrArg (fun g : (∀ s, CircleExterior ℤ D s) →ₗ[ℤ] (∀ s, CircleExterior ℤ D s) =>
    g (Pi.single f.source 1) (update (update f.source f.fst true) f.snd true)) hn
  simp only [LinearMap.smul_apply, LinearMap.zero_apply, Pi.smul_apply, Pi.zero_apply,
    path_apply] at h
  rw [Pi.single_eq_same f.source] at h
  exact (congrArg (n • ·) (Pi.single_eq_same (M := CircleExterior ℤ D) _ _)).symm.trans h

/-- The second crossing of a face has the `0`-smoothing after the first change. -/
theorem update_fst_snd (f : Face D) : update f.source f.fst true f.snd = false :=
  f.edge₂.2

/-- The first crossing of a face has the `0`-smoothing after the second change. -/
theorem update_snd_fst (f : Face D) : update f.source f.snd true f.fst = false :=
  f.edge₄.2

section Cases

variable {a : Arrows D} {f : Face D}

/-- The two darts of a crossing with the `0`-smoothing are merged or split. -/
theorem mergeOrSplit_zero (u : D.State) (c : D.Crossing) (hc : u c = false) :
    MergeOrSplit (D.circleOf u) (D.circleOf (update u c true)) (D.edgeOf (c, 0))
      (D.edgeOf (c, 2)) := by
  simpa only [zero_add] using D.isPlanar.mergeOrSplit_dart u c hc 0

/-- The two composites on a face of two independent splits. -/
theorem face_split_split (S1 : D.dartCircle f.source (f.fst, 0) = D.dartCircle f.source (f.fst, 2))
    (T2 : D.dartCircle (update f.source f.fst true) (f.snd, 0) =
      D.dartCircle (update f.source f.fst true) (f.snd, 2))
    (S2 : D.dartCircle f.source (f.snd, 0) = D.dartCircle f.source (f.snd, 2))
    (T1 : D.dartCircle (update f.source f.snd true) (f.fst, 0) =
      D.dartCircle (update f.source f.snd true) (f.fst, 2)) :
    (∀ n : ℤ, n • f.path ℤ a = 0 → n = 0) ∧ f.path R a = (-1 : R) • f.path' R a := by
  set u := update f.source f.fst true with hu
  set t := update u f.snd true
  have hyt : D.dartCircle t (f.snd, 0) ≠ D.dartCircle t (f.snd, 2) :=
    ((mergeOrSplit_zero u f.snd (update_fst_snd f)).split T2).1
  refine ⟨fun n hn => ?_, ?_⟩
  · have h : n • (ExteriorAlgebra.ι ℤ (arrowDiff ℤ a t f.snd) *
        ExteriorAlgebra.ι ℤ (arrowDiff ℤ a t f.fst)) = 0 :=
      smul_value_eq_zero ((edgeMap_comp_split_split a f.source_fst (update_fst_snd f) S1 T2 1).trans
        (by rw [map_one, mul_one])) hn
    -- the circles of the middle state tell the two differences apart
    let ψ : (D.Circle t →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ fun C =>
      if circleTransfer D t u C = D.dartCircle u (a.turnedTail f.fst) then (1 : ℤ) else 0
    have hfine : ∀ d d', D.dartCircle t d = D.dartCircle t d' →
        D.dartCircle u d = D.dartCircle u d' :=
      fun _ _ h => dartCircle_of_split (update_fst_snd f) T2 h
    have ey : D.dartCircle u (a.turnedTail f.snd) = D.dartCircle u (a.turnedHead f.snd) :=
      (turnedTail_eq_turnedHead_iff a _).2 T2
    have ex : D.dartCircle u (a.turnedHead f.fst) ≠ D.dartCircle u (a.turnedTail f.fst) :=
      fun e => ((mergeOrSplit_zero f.source f.fst f.source_fst).split S1).1
        ((turnedTail_eq_turnedHead_iff a _).1 e.symm)
    have hψy : ψ (arrowDiff ℤ a t f.snd) = 0 := by
      simp only [ψ, arrowDiff, map_sub, Finsupp.linearCombination_single, one_smul,
        circleTransfer_dartCircle hfine, ey, sub_self]
    have hψx : ψ (arrowDiff ℤ a t f.fst) = 1 := by
      simp only [ψ, arrowDiff, map_sub, Finsupp.linearCombination_single, one_smul,
        circleTransfer_dartCircle hfine, if_true, if_neg ex, sub_zero]
    have h2 := congrArg (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℤ _)) ψ) h
    rw [map_zsmul, map_zero, ExteriorAlgebra.contractLeft_ι_mul', hψy, zero_smul, zero_sub,
      CliffordAlgebra.contractLeft_ι, hψx, map_one, mul_one, smul_neg, neg_eq_zero] at h2
    exact smul_arrowDiff_eq_zero a f.snd hyt h2
  · refine path_eq_smul_path'
      (fun w ω => ExteriorAlgebra.ι R (arrowDiff R a w f.snd) *
        ExteriorAlgebra.ι R (arrowDiff R a w f.fst) * transferHom R D f.source w ω)
      (fun w ω => ExteriorAlgebra.ι R (arrowDiff R a w f.fst) *
        ExteriorAlgebra.ι R (arrowDiff R a w f.snd) * transferHom R D f.source w ω) (-1)
      (fun ω => edgeMap_comp_split_split a f.source_fst (update_fst_snd f) S1 T2 ω)
      (fun ω => edgeMap_comp_split_split a f.source_snd (update_snd_fst f) S2 T1 ω) fun ω => ?_
    rw [ExteriorAlgebra.ι_mul_ι_eq_neg, smul_mul_assoc]

/-- The two composites on a face of a split followed by an independent merge. -/
theorem face_split_merge (S1 : D.dartCircle f.source (f.fst, 0) = D.dartCircle f.source (f.fst, 2))
    (T2 : D.dartCircle (update f.source f.fst true) (f.snd, 0) ≠
      D.dartCircle (update f.source f.fst true) (f.snd, 2))
    (S2 : D.dartCircle f.source (f.snd, 0) ≠ D.dartCircle f.source (f.snd, 2))
    (T1 : D.dartCircle (update f.source f.snd true) (f.fst, 0) =
      D.dartCircle (update f.source f.snd true) (f.fst, 2)) :
    (∀ n : ℤ, n • f.path ℤ a = 0 → n = 0) ∧ f.path R a = (1 : R) • f.path' R a := by
  have hxt : D.dartCircle (update (update f.source f.fst true) f.snd true) (f.fst, 0) ≠
      D.dartCircle (update (update f.source f.fst true) f.snd true) (f.fst, 2) := by
    rw [update_comm f.fst_ne_snd true true f.source]
    exact ((mergeOrSplit_zero _ f.fst (update_snd_fst f)).split T1).1
  refine ⟨fun n hn => smul_arrowDiff_eq_zero a f.fst hxt (smul_value_eq_zero
    ((edgeMap_comp_split_merge a f.source_fst (update_fst_snd f) S1 T2 1).trans
      (by rw [map_one, mul_one])) hn), ?_⟩
  exact path_eq_smul_path'
    (fun w ω => ExteriorAlgebra.ι R (arrowDiff R a w f.fst) * transferHom R D f.source w ω)
    (fun w ω => ExteriorAlgebra.ι R (arrowDiff R a w f.fst) * transferHom R D f.source w ω) 1
    (fun ω => edgeMap_comp_split_merge a f.source_fst (update_fst_snd f) S1 T2 ω)
    (fun ω => edgeMap_comp_merge_split a f.source_snd (update_snd_fst f) S2 T1 ω)
    fun ω => (one_smul _ _).symm

/-- The two composites on a face of a merge followed by an independent split. -/
theorem face_merge_split (S1 : D.dartCircle f.source (f.fst, 0) ≠ D.dartCircle f.source (f.fst, 2))
    (T2 : D.dartCircle (update f.source f.fst true) (f.snd, 0) =
      D.dartCircle (update f.source f.fst true) (f.snd, 2))
    (S2 : D.dartCircle f.source (f.snd, 0) = D.dartCircle f.source (f.snd, 2))
    (T1 : D.dartCircle (update f.source f.snd true) (f.fst, 0) ≠
      D.dartCircle (update f.source f.snd true) (f.fst, 2)) :
    (∀ n : ℤ, n • f.path ℤ a = 0 → n = 0) ∧ f.path R a = (1 : R) • f.path' R a := by
  refine ⟨fun n hn => smul_arrowDiff_eq_zero a f.snd
    ((mergeOrSplit_zero _ f.snd (update_fst_snd f)).split T2).1 (smul_value_eq_zero
    ((edgeMap_comp_merge_split a f.source_fst (update_fst_snd f) S1 T2 1).trans
      (by rw [map_one, mul_one])) hn), ?_⟩
  exact path_eq_smul_path'
    (fun w ω => ExteriorAlgebra.ι R (arrowDiff R a w f.snd) * transferHom R D f.source w ω)
    (fun w ω => ExteriorAlgebra.ι R (arrowDiff R a w f.snd) * transferHom R D f.source w ω) 1
    (fun ω => edgeMap_comp_merge_split a f.source_fst (update_fst_snd f) S1 T2 ω)
    (fun ω => edgeMap_comp_split_merge a f.source_snd (update_snd_fst f) S2 T1 ω)
    fun ω => (one_smul _ _).symm

/-- The two composites on a face of two merges. -/
theorem face_merge_merge (S1 : D.dartCircle f.source (f.fst, 0) ≠ D.dartCircle f.source (f.fst, 2))
    (T2 : D.dartCircle (update f.source f.fst true) (f.snd, 0) ≠
      D.dartCircle (update f.source f.fst true) (f.snd, 2))
    (S2 : D.dartCircle f.source (f.snd, 0) ≠ D.dartCircle f.source (f.snd, 2))
    (T1 : D.dartCircle (update f.source f.snd true) (f.fst, 0) ≠
      D.dartCircle (update f.source f.snd true) (f.fst, 2)) :
    (∀ n : ℤ, n • f.path ℤ a = 0 → n = 0) ∧ f.path R a = (1 : R) • f.path' R a := by
  refine ⟨fun n hn => ?_, ?_⟩
  · have h : n • (1 : CircleExterior ℤ D (update (update f.source f.fst true) f.snd true)) = 0 :=
      smul_value_eq_zero ((edgeMap_comp_merge_merge a f.source_fst (update_fst_snd f) S1 T2 1).trans
        (map_one _)) hn
    simpa using congrArg ExteriorAlgebra.algebraMapInv h
  · exact path_eq_smul_path' (fun w ω => transferHom R D f.source w ω)
      (fun w ω => transferHom R D f.source w ω) 1
      (fun ω => edgeMap_comp_merge_merge a f.source_fst (update_fst_snd f) S1 T2 ω)
      (fun ω => edgeMap_comp_merge_merge a f.source_snd (update_snd_fst f) S2 T1 ω)
      fun ω => (one_smul _ _).symm

/-- The two composites and the prescribed product on parallel arcs. -/
theorem face_parallel (ty : Bool)
    (n1 : D.dartCircle f.source (f.fst, 0) ≠ D.dartCircle f.source (f.fst, 2))
    (e2' : D.dartCircle (update f.source f.fst true) (f.snd, 0) =
      D.dartCircle (update f.source f.fst true) (f.snd, 2))
    (n2 : D.dartCircle f.source (f.snd, 0) ≠ D.dartCircle f.source (f.snd, 2))
    (e1' : D.dartCircle (update f.source f.snd true) (f.fst, 0) =
      D.dartCircle (update f.source f.snd true) (f.fst, 2)) :
    (∀ n : ℤ, n • f.path ℤ a = 0 → n = 0) ∧
      f.path R a = ((-squareSign D (underTail a) ty f.source f.fst f.snd : ℤ) : R) • f.path' R a := by
  set k := underTail a with hk
  set t := update (update f.source f.fst true) f.snd true with ht
  have ik : ∀ (u : D.State) (c : D.Crossing),
      D.dartCircle u (c, k c) = D.dartCircle u (c, k c + 2) ↔
        D.dartCircle u (c, 0) = D.dartCircle u (c, 2) :=
    fun u c => D.dartCircle_opp_iff_zero u c _
  have htx : t f.fst = true := by rw [ht, update_of_ne f.fst_ne_snd, update_self]
  have hty : t f.snd = true := update_self ..
  have N1 : D.dartCircle f.source (f.fst, k f.fst) ≠ D.dartCircle f.source (f.fst, k f.fst + 2) :=
    fun h => n1 ((ik _ _).1 h)
  have N2 : D.dartCircle f.source (f.snd, k f.snd) ≠ D.dartCircle f.source (f.snd, k f.snd + 2) :=
    fun h => n2 ((ik _ _).1 h)
  obtain ⟨-, htop, hxy'⟩ :=
    parallel_cases f.fst_ne_snd f.source_fst f.source_snd N1 N2 ((ik _ _).2 e2')
  obtain ⟨-, htop', -⟩ :=
    parallel_cases f.fst_ne_snd.symm f.source_snd f.source_fst N2 N1 ((ik _ _).2 e1')
  rw [update_comm f.fst_ne_snd.symm true true f.source, ← ht] at htop'
  rw [← ht] at htop hxy'
  -- the head of the first arrow
  have e4 : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
  obtain ⟨-, -, hhead⟩ := parallel_cases (k := fun c => k c + 2) f.fst_ne_snd f.source_fst
    f.source_snd (by simpa only [e4] using N1.symm) (by simpa only [e4] using N2.symm)
    (by simpa only [e4] using ((ik _ _).2 e2').symm)
  rw [← ht] at hhead
  simp only [e4] at hhead
  refine ⟨fun n hn => smul_arrowDiff_eq_zero a f.snd (fun e => htop ((ik _ _).2 e))
    (smul_value_eq_zero ((edgeMap_comp_merge_split a f.source_fst (update_fst_snd f) n1 e2' 1).trans
      (by rw [map_one, mul_one])) hn), ?_⟩
  refine path_eq_smul_path'
    (fun w ω => ExteriorAlgebra.ι R (arrowDiff R a w f.snd) * transferHom R D f.source w ω)
    (fun w ω => ExteriorAlgebra.ι R (arrowDiff R a w f.fst) * transferHom R D f.source w ω) _
    (fun ω => edgeMap_comp_merge_split a f.source_fst (update_fst_snd f) n1 e2' ω)
    (fun ω => edgeMap_comp_merge_split a f.source_snd (update_snd_fst f) n2 e1' ω) fun ω => ?_
  rw [squareSign, if_neg fun h => N1 h.1, if_pos ⟨N1, N2, (ik _ _).2 e2'⟩, ← ht,
    arrowDiff_eq a f.fst htx, arrowDiff_eq a f.snd hty, ← hk]
  by_cases htt : D.dartCircle t (f.fst, k f.fst) = D.dartCircle t (f.snd, k f.snd)
  · have hhh : D.dartCircle t (f.fst, k f.fst + 2) = D.dartCircle t (f.snd, k f.snd + 2) :=
      hhead.resolve_right fun h => htop' (htt.trans h.symm)
    rw [if_pos htt, neg_neg, Int.cast_one, one_smul, htt, hhh]
  · have hth := hxy'.resolve_left htt
    have hht : D.dartCircle t (f.fst, k f.fst + 2) = D.dartCircle t (f.snd, k f.snd) :=
      hhead.resolve_left fun h => htop' (hth.trans h.symm)
    rw [if_neg htt, hth, hht, ← neg_sub, map_neg, neg_mul, Int.cast_neg, Int.cast_one, neg_smul,
      one_smul]

end Cases

/-- The kind of a face: either its two composites differ by the opposite of the prescribed
product and no integer kills them, or they vanish and the face has type X or Y. -/
theorem face_kind (R : Type u) [CommRing R] (a : Arrows D) (ty : Bool) (f : Face D) :
    (¬ KhovanovB.IsLadybug D f.source f.fst f.snd ∧
        (∀ n : ℤ, n • f.path ℤ a = 0 → n = 0) ∧
        f.path R a = ((-squareSign D (underTail a) ty f.source f.fst f.snd : ℤ) : R) •
          f.path' R a) ∨
      (f.path R a = 0 ∧ f.path' R a = 0 ∧
        ((IsTypeX a f ∧ ¬ IsTypeY a f ∧
            squareSign D (underTail a) ty f.source f.fst f.snd = if ty then -1 else 1) ∨
          (IsTypeY a f ∧ ¬ IsTypeX a f ∧
            squareSign D (underTail a) ty f.source f.fst f.snd = if ty then 1 else -1))) := by
  obtain ⟨s, x, y, hlt, hx, hy⟩ := f
  have hxy : x ≠ y := hlt.ne
  have hy' : update s x true y = false := by rw [update_of_ne hxy.symm, hy]
  have hx' : update s y true x = false := by rw [update_of_ne hxy, hx]
  have hcomm : update (update s y true) x true = update (update s x true) y true :=
    update_comm hxy.symm true true s
  set t := update (update s x true) y true with ht
  set k := underTail a with hk
  have ik : ∀ (u : D.State) (c : D.Crossing), D.dartCircle u (c, k c) = D.dartCircle u (c, k c + 2) ↔
      D.dartCircle u (c, 0) = D.dartCircle u (c, 2) := fun u c => D.dartCircle_opp_iff_zero u c _
  have hms := fun u c => mergeOrSplit_zero (D := D) u c
  have h11 := hms (update s y true) x hx'
  have hx11 := hms (update s x true) y hy'
  rw [hcomm] at h11
  have nonlady : (D.dartCircle s (x, 0) = D.dartCircle s (x, 2) →
      D.dartCircle s (y, 0) = D.dartCircle s (y, 2) →
      D.dartCircle (update s x true) (y, 0) = D.dartCircle (update s x true) (y, 2)) →
      ¬ KhovanovB.IsLadybug D s x y := fun h hl =>
    hl.2.2.2.2 (h ((hl.2.2.2.1 0 0).trans (hl.2.2.2.1 2 0).symm)
      ((hl.2.2.2.1 0 0).symm.trans (hl.2.2.2.1 0 2)))
  rcases face_types (hms s x hx) (hms s y hy) h11 hx11 with
    ⟨t1, t2⟩ | ⟨n1, e1', n2, e2', -⟩ | ⟨e1, n1', e2, n2', e12⟩
  · simp only [D.circleOf_edgeOf] at t1 t2
    refine Or.inl ⟨nonlady fun _ h2 => t2.1 h2, ?_⟩
    by_cases S1 : D.dartCircle s (x, 0) = D.dartCircle s (x, 2) <;>
      by_cases S2 : D.dartCircle s (y, 0) = D.dartCircle s (y, 2)
    · have hsq : squareSign D k ty s x y = 1 := by
        rw [squareSign, if_pos ⟨(ik _ _).2 S1, (ik _ _).2 S2⟩, if_pos ((ik _ _).2 (t2.1 S2))]
      rw [hsq, Int.cast_neg, Int.cast_one]
      exact face_split_split (f := ⟨s, x, y, hlt, hx, hy⟩) S1 (t2.1 S2) S2 (t1.1 S1)
    · have hsq : squareSign D k ty s x y = -1 := by
        rw [squareSign, if_neg fun h => S2 ((ik _ _).1 h.2), if_neg fun h => h.1 ((ik _ _).2 S1)]
      rw [hsq, neg_neg, Int.cast_one]
      exact face_split_merge (f := ⟨s, x, y, hlt, hx, hy⟩) S1 (fun h => S2 (t2.2 h)) S2 (t1.1 S1)
    · have hsq : squareSign D k ty s x y = -1 := by
        rw [squareSign, if_neg fun h => S1 ((ik _ _).1 h.1), if_neg fun h => h.2.1 ((ik _ _).2 S2)]
      rw [hsq, neg_neg, Int.cast_one]
      exact face_merge_split (f := ⟨s, x, y, hlt, hx, hy⟩) S1 (t2.1 S2) S2 (fun h => S1 (t1.2 h))
    · have hsq : squareSign D k ty s x y = -1 := by
        rw [squareSign, if_neg fun h => S1 ((ik _ _).1 h.1),
          if_neg fun h => S2 (t2.2 ((ik _ _).1 h.2.2))]
      rw [hsq, neg_neg, Int.cast_one]
      exact face_merge_merge (f := ⟨s, x, y, hlt, hx, hy⟩) S1 (fun h => S2 (t2.2 h)) S2
        (fun h => S1 (t1.2 h))
  · simp only [D.circleOf_edgeOf] at n1 e1' n2 e2'
    exact Or.inl ⟨nonlady fun h1 _ => absurd h1 n1,
      face_parallel (f := ⟨s, x, y, hlt, hx, hy⟩) ty n1 e2' n2 e1'⟩
  · -- a ladybug configuration
    simp only [D.circleOf_edgeOf] at e1 n1' e2 n2' e12
    have hlad : KhovanovB.IsLadybug D s x y := by
      refine ⟨hxy, hx, hy, fun i j => ?_, n2'⟩
      rw [D.dartCircle_eq_of_opp (k := 0) (by simpa using e1) i 0,
        D.dartCircle_eq_of_opp (k := 0) (by simpa using e2) j 0, e12]
    have hzero : ∀ (p q : D.Crossing) (hp : s p = false) (hq : update s p true q = false),
        D.dartCircle s (p, 0) = D.dartCircle s (p, 2) →
        D.dartCircle (update s p true) (q, 0) ≠ D.dartCircle (update s p true) (q, 2) →
        (D.dartCircle (update (update s p true) q true) (p, 0) =
          D.dartCircle (update (update s p true) q true) (p, 2)) →
        ∀ ω, edgeMap R a ⟨(update s p true, q), hq⟩ (edgeMap R a ⟨(s, p), hp⟩ ω) = 0 := by
      intro p q hp hq e n top ω
      rw [edgeMap_comp_split_merge a hp hq e n ω, arrowDiff,
        (turnedTail_eq_turnedHead_iff a _).2 top, sub_self, map_zero, zero_mul]
    have topx : D.dartCircle t (x, 0) = D.dartCircle t (x, 2) := by
      rw [← hcomm]
      exact ((hms (update s y true) x hx').merge n1').2.1
    have topy : D.dartCircle (update (update s y true) x true) (y, 0) =
        D.dartCircle (update (update s y true) x true) (y, 2) := by
      rw [hcomm]
      exact ((hms (update s x true) y hy').merge n2').2.1
    have S1 : D.dartCircle s (x, k x) = D.dartCircle s (x, k x + 2) := (ik _ _).2 e1
    have S2 : D.dartCircle s (y, k y) = D.dartCircle s (y, k y + 2) := (ik _ _).2 e2
    have N2 : ¬ D.dartCircle (update s x true) (y, k y) =
        D.dartCircle (update s x true) (y, k y + 2) := fun h => n2' ((ik _ _).1 h)
    have hsx : D.dartCircle (update s x true) (x, k x) ≠
        D.dartCircle (update s x true) (x, k x + 2) := fun h =>
      ((hms s x hx).split e1).1 ((ik _ _).1 h)
    have hsy : D.dartCircle (update s y true) (y, k y) ≠
        D.dartCircle (update s y true) (y, k y + 2) := fun h =>
      ((hms s y hy).split e2).1 ((ik _ _).1 h)
    -- the matched circle of the tail of `x`
    have hmatch : ∀ Z : D.Circle (update s y true),
        KhovanovB.LadybugMatched D s x y
            (D.dartCircle _ (a.turnedTail x)) Z ↔ Z = D.dartCircle (update s y true) (x, k x) := by
      intro Z
      rw [dartCircle_turnedTail a x (update_self ..)]
      constructor
      · rintro ⟨i, hi, hZ, rfl⟩
        have hi' : D.isOver (x, i) = false :=
          ((KhovanovB.LadybugFace.smooth_eq_succ_iff s x i).1 hi).trans hx
        have key : ∀ o : ZMod 4 → Bool, (∀ j, o (j + 1) = !o j) → ∀ i j : ZMod 4,
            o i = false → o j = false → i = j ∨ i = j + 2 := by decide
        rcases key (fun j => D.isOver (x, j)) (D.isOver_rot x) i (k x) hi' (isOver_underTail a x)
          with rfl | rfl
        · rfl
        · exact absurd hZ hsx
      · rintro rfl
        exact ⟨k x, (KhovanovB.LadybugFace.smooth_eq_succ_iff s x _).2
          ((isOver_underTail a x).trans hx.symm), rfl, rfl⟩
    have hX : IsTypeX a ⟨s, x, y, hlt, hx, hy⟩ ↔
        D.dartCircle (update s y true) (x, k x) = D.dartCircle (update s y true) (y, k y) := by
      refine ⟨fun h => ?_, fun h => ⟨hlad, (hmatch _).2 ?_⟩⟩
      · have e := (hmatch _).1 h.2
        rw [dartCircle_turnedTail a y (update_self ..)] at e
        exact e.symm
      · rw [dartCircle_turnedTail a y (update_self ..)]
        exact h.symm
    have hY : IsTypeY a ⟨s, x, y, hlt, hx, hy⟩ ↔
        D.dartCircle (update s y true) (x, k x) = D.dartCircle (update s y true) (y, k y + 2) := by
      refine ⟨fun h => ?_, fun h => ⟨hlad, (hmatch _).2 ?_⟩⟩
      · have e := (hmatch _).1 h.2
        rw [dartCircle_turnedHead a y (update_self ..)] at e
        exact e.symm
      · rw [dartCircle_turnedHead a y (update_self ..)]
        exact h.symm
    refine Or.inr ⟨LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_, ?_⟩
    · rw [path_apply]
      exact (congrArg _ (hzero x y hx hy' e1 n2' topx (v s))).trans (Pi.single_zero _)
    · rw [path'_apply]
      exact (congrArg _ (hzero y x hy hx' e2 n1' topy (v s))).trans (Pi.single_zero _)
    · dsimp only
      rw [squareSign, if_pos ⟨S1, S2⟩, if_neg N2]
      by_cases htt : D.dartCircle (update s y true) (x, k x) =
          D.dartCircle (update s y true) (y, k y)
      · refine Or.inl ⟨hX.2 htt, fun h => hsy (htt.symm.trans (hY.1 h)), ?_⟩
        rw [if_pos htt, mul_one]
      · have hsame : D.dartCircle s (x, k x) = D.dartCircle s (y, k y) :=
          hlad.2.2.2.1 _ _
        rcases (split_iff hy S2 _ _).1 hsame with h | ⟨h, -⟩
        · exact absurd h htt
        · refine Or.inr ⟨hY.2 (h.resolve_left htt), fun h' => htt (hX.1 h'), ?_⟩
          rw [if_neg htt]
          cases ty <;> rfl

/-- The prescribed products are `1` or `-1`. -/
theorem squareSign_eq_one_or_neg_one (k : D.Crossing → ZMod 4) (ty : Bool) (s : D.State)
    (x y : D.Crossing) : squareSign D k ty s x y = 1 ∨ squareSign D k ty s x y = -1 := by
  unfold squareSign
  cases ty <;> split_ifs <;> simp

/-- **Every face has one of the four types**, and on the types X and Y both composites vanish. -/
theorem face_type (a : Arrows D) (f : Face D) :
    (IsTypeA a f ∨ IsTypeC a f ∨ IsTypeX a f ∨ IsTypeY a f) ∧
      (IsTypeX a f ∨ IsTypeY a f → f.path ℤ a = 0 ∧ f.path' ℤ a = 0) := by
  rcases face_kind ℤ a false f with ⟨hl, hn, he⟩ | ⟨h0, h0', h⟩
  · have hne : f.path ℤ a ≠ 0 := fun h => one_ne_zero (hn 1 (by rw [h, smul_zero]))
    refine ⟨?_, fun h => absurd (h.elim (·.1) (·.1)) hl⟩
    rcases squareSign_eq_one_or_neg_one (underTail a) false f.source f.fst f.snd with e | e <;>
      rw [e] at he
    · exact Or.inl ⟨hne, by simpa using he⟩
    · exact Or.inr (Or.inl ⟨hne, by simpa using he⟩)
  · refine ⟨?_, fun _ => ⟨h0, h0'⟩⟩
    rcases h with ⟨h, -, -⟩ | ⟨h, -, -⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- The even faces: type A, and type X or Y according to the convention. -/
theorem squareSign_eq_one_of (a : Arrows D) (ty : Bool) (f : Face D)
    (h : IsTypeA a f ∨ (if ty then IsTypeY a f else IsTypeX a f)) :
    squareSign D (underTail a) ty f.source f.fst f.snd = 1 := by
  rcases face_kind ℤ a ty f with ⟨hl, hn, he⟩ | ⟨h0, -, hk⟩
  · rcases h with ⟨-, hA⟩ | h
    · refine (squareSign_eq_one_or_neg_one _ _ _ _ _).resolve_right fun e => ?_
      rw [e, neg_neg, Int.cast_one, one_smul] at he
      have h2 : (2 : ℤ) • f.path ℤ a = 0 := by
        rw [two_smul]
        nth_rewrite 1 [hA]
        rw [← he, neg_add_cancel]
      exact two_ne_zero (hn 2 h2)
    · cases ty <;> exact absurd h.1 hl
  · rcases h with h | h
    · exact absurd h0 h.1
    · rcases hk with ⟨hX, hY, e⟩ | ⟨hY, hX, e⟩ <;> cases ty
      · exact e
      · exact absurd h hY
      · exact absurd h hX
      · exact e

/-- The odd faces: type C, and type Y or X according to the convention. -/
theorem squareSign_eq_neg_one_of (a : Arrows D) (ty : Bool) (f : Face D)
    (h : IsTypeC a f ∨ (if ty then IsTypeX a f else IsTypeY a f)) :
    squareSign D (underTail a) ty f.source f.fst f.snd = -1 := by
  rcases face_kind ℤ a ty f with ⟨hl, hn, he⟩ | ⟨h0, -, hk⟩
  · rcases h with ⟨-, hC⟩ | h
    · refine (squareSign_eq_one_or_neg_one _ _ _ _ _).resolve_left fun e => ?_
      rw [e, Int.cast_neg, Int.cast_one, neg_one_smul] at he
      have h2 : (2 : ℤ) • f.path ℤ a = 0 := by
        rw [two_smul]
        nth_rewrite 1 [he]
        rw [← hC, neg_add_cancel]
      exact two_ne_zero (hn 2 h2)
    · cases ty <;> exact absurd h.1 hl
  · rcases h with h | h
    · exact absurd h0 h.1
    · rcases hk with ⟨hX, hY, e⟩ | ⟨hY, hX, e⟩ <;> cases ty
      · exact absurd h hY
      · exact e
      · exact e
      · exact absurd h hX

end OddKhovanov
