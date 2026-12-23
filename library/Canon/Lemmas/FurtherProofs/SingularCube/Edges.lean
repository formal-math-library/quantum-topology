/-
The maps of the edges of a cube of resolutions, found from the action of the circles.
-/
import Canon.Lemmas.Khovanov.EdgeRigidity
import Canon.Lemmas.Khovanov.ReverseEdge
import Canon.Lemmas.FurtherProofs.SingularCube.KhovanovPage

/-!
# The edges of a cube of resolutions, up to sign

Let the groups at the two ends of an edge of the cube of resolutions be free on the labellings of
the circles.  A map along the edge that commutes with multiplication by `x` at every point of the
diagram, and that together with a map back gives multiplication by the sum of the two variables at
the crossing, is Khovanov's map of that edge up to sign, as soon as it has his degree on the
generator.

## Main result

* `FurtherProofs.SingularCube.exists_eq_smul_edgeMap`: the map along an edge.
-/

open Diagram KhovanovB SingularInstanton

noncomputable section

namespace FurtherProofs.SingularCube

section Matrix

open CubeCommutes

variable {X A B : Type*} [Fintype X] [DecidableEq X] [Fintype A] [Fintype B] [DecidableEq A]
  [DecidableEq B] {f : X → A} {g : X → B} {p q : X}

/-- A matrix along a merge or a split that commutes with the variables of all points, and that
with a matrix back multiplies by the sum of the variables of the two strands, is that of the edge
up to sign. -/
theorem exists_eq_unit_mul_edgeCoeff (h : MergeOrSplit f g p q) (hf : Function.Surjective f)
    (hg : Function.Surjective g) {M : (A → Bool) → (B → Bool) → ℤ}
    {N : (B → Bool) → (A → Bool) → ℤ} (hM : ∀ e, MarkCommutes f g M e)
    (hN : ∀ e, MarkCommutes g f N e)
    (hMN : ∀ l, ∑ l', M (fun _ => false) l' * N l' l =
      pointCoeff f p (fun _ => false) l + pointCoeff f q (fun _ => false) l)
    (hm : f p ≠ f q → ∀ l', M (fun _ => false) l' ≠ 0 → ∀ b, l' b = false)
    (hs : f p = f q → (∀ l', M (fun _ => false) l' ≠ 0 →
      (Finset.univ.filter fun b => l' b = true).card = 1) ∧
        ∀ l, N (fun _ => false) l ≠ 0 → ∀ a, l a = false) :
    ∃ ε : ℤˣ, ∀ l l', M l l' =
      ε * edgeCoeff f g p q CubeCommutes.mulCoeff CubeCommutes.comulCoeff l l' := by
  obtain ⟨r, hr⟩ := exists_eq_mul_edgeCoeff h hf hg hM fun l' h' => by
    split_ifs with hpq
    · exact (hs hpq).1 l' h'
    · simp [hm hpq l' h']
  suffices hu : IsUnit r by
    obtain ⟨ε, rfl⟩ := hu
    exact ⟨ε, hr⟩
  simp only [hr, Int.cast_id] at hMN
  let δ : A → Bool := Function.update (fun _ => false) (f p) true
  have hp : pointCoeff f p (fun _ => false) δ = 1 :=
    if_pos ⟨rfl, Function.update_self .., fun z hz => Function.update_of_ne hz ..⟩
  by_cases hpq : f p = f q
  · have hq : pointCoeff f q (fun _ => false) δ = 1 := by rw [← hp, pointCoeff, pointCoeff, hpq]
    obtain ⟨r', hr'⟩ := exists_eq_mul_edgeCoeff h.symm hg hf hN fun l h' => by
      rw [if_neg (h.split hpq).1]
      simp [(hs hpq).2 l h']
    have h1 := hMN δ
    simp only [hr', Int.cast_id, mul_mul_mul_comm r, ← Finset.mul_sum,
      sum_edgeCoeff_mul_edgeCoeff h hf hg, hp, hq] at h1
    exact IsUnit.of_mul_eq_one r' (by omega)
  · have hq : pointCoeff f q (fun _ => false) δ = 0 :=
      if_neg fun h' => by simpa [δ, Ne.symm hpq] using h'.2.1
    refine isUnit_of_dvd_one ?_
    rw [← add_zero 1, ← hp, ← hq, ← hMN]
    exact Finset.dvd_sum fun l' _ => mul_assoc r _ _ ▸ dvd_mul_right r _

omit [Fintype B] [DecidableEq B] in
/-- An additive map between integral functions is given by its matrix. -/
theorem apply_eq_sum (F : (A → ℤ) →+ B → ℤ) (g : A → ℤ) (b : B) :
    F g b = ∑ a, g a * F (Pi.single a 1) b := by
  conv_lhs => rw [← Finset.univ_sum_single g, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← smul_eq_mul, ← Pi.smul_apply, ← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]

end Matrix

variable {P : PD}

/-- The labelling with all labels `1`, as a function on the labellings. -/
def topLabel (v : Fin P.numCrossings → Fin 2) : (P.mirror.Circle (mirrorState v) → Bool) → ℤ :=
  Pi.single (fun _ => false) 1

/-- Multiplication by `x` on the circle `C`. -/
def circleMap (v : Fin P.numCrossings → Fin 2) (C : P.mirror.Circle (mirrorState v))
    (g : (P.mirror.Circle (mirrorState v) → Bool) → ℤ) :
    (P.mirror.Circle (mirrorState v) → Bool) → ℤ :=
  fun l => if l C then g (Function.update l C false) else 0

/-- The circle through the dart `d` at a vertex. -/
abbrev circleAt (v : Fin P.numCrossings → Fin 2) (d : P.mirror.Dart) :
    P.mirror.Circle (mirrorState v) := P.mirror.dartCircle (mirrorState v) d

/-- The circle without crossings of number `l` at a vertex. -/
abbrev loopAt (v : Fin P.numCrossings → Fin 2) (l : Fin P.mirror.loops) :
    P.mirror.Circle (mirrorState v) := P.mirror.loopCircle (mirrorState v) l

variable {M : (Fin P.numCrossings → Fin 2) → Type} [∀ v, AddCommGroup (M v)]
  {v u : Fin P.numCrossings → Fin 2} {i : Fin P.numCrossings}

/-- Multiplication by `x` on a labelling. -/
theorem circleMap_single (C : P.mirror.Circle (mirrorState v))
    (l : P.mirror.Circle (mirrorState v) → Bool) :
    circleMap v C (Pi.single l 1) =
      if l C = false then Pi.single (Function.update l C true) 1 else 0 := by
  funext z
  rw [circleMap, Pi.single_apply, ite_apply, Pi.single_apply, Pi.zero_apply, ← ite_and, ← ite_and]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨h, rfl⟩
    simp [← h]
  · rintro ⟨h, rfl⟩
    simp [← h]

/-- Multiplication by `x` on the labelling with all labels `1`. -/
theorem circleMap_topLabel (e : P.mirror.Edge) (l : P.mirror.Circle (mirrorState v) → Bool) :
    circleMap v (P.mirror.circleOf _ e) (topLabel v) l =
      CubeCommutes.pointCoeff (P.mirror.circleOf _) e (fun _ => false) l := by
  rw [circleMap, topLabel, Pi.single_apply, CubeCommutes.pointCoeff, ← ite_and]
  refine if_congr ⟨fun h => ⟨rfl, h.1, fun z hz => ?_⟩,
    fun h => ⟨h.2.1, funext fun C => ?_⟩⟩ rfl rfl
  · simpa [hz] using congrFun h.2 (P.mirror.circleOf _ z)
  · obtain ⟨z, rfl⟩ := P.mirror.circleOf_surjective _ C
    by_cases hz : P.mirror.circleOf (mirrorState v) z = P.mirror.circleOf _ e
    · simp [hz]
    · simpa [hz] using h.2.2 z hz

/-- Along an edge the smoothing of the mirror image changes from the first to the second. -/
theorem mirrorState_eq_update (hi : u i = 0) (hv : v = Function.update u i 1) :
    mirrorState v i = false ∧ mirrorState u = Function.update (mirrorState v) i true := by
  refine ⟨by simp [mirrorState, hv], funext fun (k : Fin P.numCrossings) => ?_⟩
  show decide (u k = 0) = Function.update (fun c => decide (v c = 0)) i true k
  rcases eq_or_ne k i with rfl | hk
  · simp [hi]
  · simp [hv, hk]

/-- An edge merges two circles or splits one. -/
theorem mergeOrSplit_mirrorState (hi : u i = 0) (hv : v = Function.update u i 1) :
    CubeCommutes.MergeOrSplit (P.mirror.circleOf (mirrorState v))
      (P.mirror.circleOf (mirrorState u)) (P.mirror.edgeOf (i, 0)) (P.mirror.edgeOf (i, 2)) :=
  CubeCommutes.mergeOrSplit_of_forall P.mirror.circleOf (fun c => P.mirror.edgeOf (c, 0))
    (fun c => P.mirror.edgeOf (c, 2)) P.mirror.isPlanar.circleOf_merge_or_split _ _ i
    (mirrorState_eq_update hi hv).1 (mirrorState_eq_update hi hv).2

/-- The matrix of Khovanov's map along an edge, in terms of the circles at its ends. -/
theorem edgeIncidence_enhance (hi : u i = 0) (hv : v = Function.update u i 1)
    (x : P.mirror.Circle (mirrorState v) → Bool) (y : P.mirror.Circle (mirrorState u) → Bool) :
    edgeIncidence mulCoeff comulCoeff P.mirror i (enhance ⟨v, x⟩) (enhance ⟨u, y⟩) =
      CubeCommutes.edgeCoeff (P.mirror.circleOf (mirrorState v)) (P.mirror.circleOf (mirrorState u))
        (P.mirror.edgeOf (i, 0)) (P.mirror.edgeOf (i, 2)) CubeCommutes.mulCoeff
        CubeCommutes.comulCoeff x y := by
  have h := mirrorState_eq_update hi hv
  revert y
  simp only [enhance]
  generalize mirrorState u = t at *
  obtain ⟨hs, rfl⟩ := h
  exact edgeIncidence_eq_edgeCoeff P.mirror _ _ hs x

/-- The matrix of a map that commutes with multiplication by `x` on the circles through every
point. -/
theorem markCommutes_of_circleMap
    (F : ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) →+
      (P.mirror.Circle (mirrorState u) → Bool) → ℤ)
    (hF : ∀ d g, F (circleMap v (circleAt v d) g) = circleMap u (circleAt u d) (F g))
    (hFl : ∀ l g, F (circleMap v (loopAt v l) g) = circleMap u (loopAt u l) (F g))
    (e : P.mirror.Edge) :
    CubeCommutes.MarkCommutes (P.mirror.circleOf (mirrorState v))
      (P.mirror.circleOf (mirrorState u)) (fun x y => F (Pi.single x 1) y) e := by
  have h (g) : F (circleMap v (P.mirror.circleOf _ e) g) =
      circleMap u (P.mirror.circleOf _ e) (F g) := by
    rcases e with e | l
    · induction e using Quotient.ind with | _ d => exact hF d g
    · exact hFl l g
  intro x y
  have h1 := congrFun (h (Pi.single x 1)) y
  rw [circleMap_single, apply_ite F, map_zero, ite_apply] at h1
  exact h1.symm

/-- **The map along an edge is Khovanov's, up to sign**, if it commutes with the variables of the
circles, has his degree on the generator, and gives with a map back the sum of the variables of
the two strands at the crossing. -/
theorem exists_eq_smul_edgeMap (φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ M v)
    (hi : u i = 0) (hv : v = Function.update u i 1) (f : M v →+ M u) (h : M u →+ M v)
    (hf : ∀ d g, f (φ v (circleMap v (circleAt v d) g)) = φ u (circleMap u (circleAt u d)
      ((φ u).symm (f (φ v g)))))
    (hfl : ∀ l g, f (φ v (circleMap v (loopAt v l) g)) = φ u (circleMap u (loopAt u l)
      ((φ u).symm (f (φ v g)))))
    (hh : ∀ d g, h (φ u (circleMap u (circleAt u d) g)) = φ v (circleMap v (circleAt v d)
      ((φ v).symm (h (φ u g)))))
    (hhl : ∀ l g, h (φ u (circleMap u (loopAt u l) g)) = φ v (circleMap v (loopAt v l)
      ((φ v).symm (h (φ u g)))))
    (hfh : h (f (φ v (topLabel v))) = φ v (circleMap v (circleAt v (i, 0)) (topLabel v) +
      circleMap v (circleAt v (i, 2)) (topLabel v)))
    (hm : circleAt v (i, 0) ≠ circleAt v (i, 2) → ∃ n : ℤ, f (φ v (topLabel v)) =
      φ u (n • topLabel u))
    (hs : circleAt v (i, 0) = circleAt v (i, 2) → (∃ n : P.mirror.Circle (mirrorState u) → ℤ,
      f (φ v (topLabel v)) = φ u (∑ᶠ C, n C • circleMap u C (topLabel u))) ∧
        ∃ n : ℤ, h (φ u (topLabel u)) = φ v (n • topLabel v)) :
    ∃ ε : ℤˣ, ∀ g, f (φ v g) = (ε : ℤ) • φ u (edgeMap v u i g) := by
  have hms := mergeOrSplit_mirrorState hi hv
  let F := ((φ u).symm.toAddMonoidHom.comp f).comp (φ v).toAddMonoidHom
  let H := ((φ v).symm.toAddMonoidHom.comp h).comp (φ u).toAddMonoidHom
  have hF (g) : f (φ v g) = φ u (F g) := ((φ u).apply_symm_apply _).symm
  have hH (g) : h (φ u g) = φ v (H g) := ((φ v).apply_symm_apply _).symm
  simp only [hF, hH, AddEquiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at hf hfl hh hhl
  simp only [hF, hH, EmbeddingLike.apply_eq_iff_eq] at hfh hm hs
  have htop {w : Fin P.numCrossings → Fin 2} {n : ℤ} (l) (hl : (n • topLabel w) l ≠ 0) (b) :
      l b = false := by
    rw [topLabel, Pi.smul_apply, Pi.single_apply] at hl
    exact congrFun (by_contra fun hl' => hl (by rw [if_neg hl', smul_zero])) b
  have h0 : circleAt v (i, 0) = P.mirror.circleOf _ (P.mirror.edgeOf (i, 0)) := rfl
  have h2 : circleAt v (i, 2) = P.mirror.circleOf _ (P.mirror.edgeOf (i, 2)) := rfl
  have hsum : ∀ l, ∑ l', F (topLabel v) l' * H (Pi.single l' 1) l =
      CubeCommutes.pointCoeff (P.mirror.circleOf _) (P.mirror.edgeOf (i, 0)) (fun _ => false) l +
        CubeCommutes.pointCoeff (P.mirror.circleOf _) (P.mirror.edgeOf (i, 2)) (fun _ => false) l :=
    fun l => by
      rw [← apply_eq_sum, hfh, Pi.add_apply, h0, h2, circleMap_topLabel, circleMap_topLabel]
  obtain ⟨ε, hε⟩ := exists_eq_unit_mul_edgeCoeff hms (P.mirror.circleOf_surjective _)
    (P.mirror.circleOf_surjective _) (markCommutes_of_circleMap F hf hfl)
    (markCommutes_of_circleMap H hh hhl) hsum
    (fun hpq l' hl' => by
      obtain ⟨n, hn⟩ := hm hpq
      exact htop l' (hn ▸ hl')) fun hpq => by
    obtain ⟨⟨n, hn⟩, n', hn'⟩ := hs hpq
    refine ⟨fun l' hl' => ?_, fun l hl => htop l (hn' ▸ hl)⟩
    rw [← topLabel, hn, finsum_eq_sum_of_fintype, Finset.sum_apply] at hl'
    obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl'
    rw [Pi.smul_apply, circleMap, topLabel, Pi.single_apply, ← ite_and] at hC
    obtain ⟨h1, h2⟩ := by_contra fun h' => hC (by rw [if_neg h', smul_zero])
    refine Finset.card_eq_one.2 ⟨C, Finset.ext fun b => ?_⟩
    rcases eq_or_ne b C with rfl | hb
    · simp [h1]
    · simpa [hb] using congrFun h2 b
  refine ⟨ε, fun g => ?_⟩
  rw [hF, ← map_zsmul]
  refine congrArg _ (funext fun y => ?_)
  rw [apply_eq_sum, Pi.smul_apply, edgeMap, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hε, edgeIncidence_enhance hi hv]
  ring

end FurtherProofs.SingularCube
