import Canon.Bridge.Proofs.ChordDiagram.Circles
import Canon.LieSuper.ChordWeightSystem
import Canon.Lemmas.LieSuper.ClosedChord
import Canon.Lemmas.Links3.Proofs.LieSuper.LieValue
import Canon.Other.Proofs.FiniteType.LieWeightSystem

/-!
# The weight system of a Lie superalgebra on chord diagrams

A metrised Lie superalgebra with a representation of finite dimension gives a function on the chord
diagrams on a circle. The proofs define it by `Canon.FiniteType.lieWeightSystem`, through the
contraction of a multilinear form with the Casimir tensors of the chords; the official weight system
`LieSuperalgebraB.chordWeightSystem` goes through the universal enveloping superalgebra. The two
functions are the same.

## Main results

* `isRepresentation_toMatrix`, `supertrace_toMatrix`: representations and supertraces in a
  homogeneous basis.
* `lieWordValue_eq_supertrace`: the value at a word, through the universal enveloping superalgebra.
* `lieWeightSystem_eq_chordWeightSystem`: the two weight systems agree on every chord diagram.
-/

namespace Published3.Links.LieSuper

open Canon.FiniteType Module

section Representation

variable {K L V κ : Type*} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  [Fintype κ] [DecidableEq κ] {g : LieSuperalgebra K L} {G : SuperGrading K V} {e : Basis κ K V}
  {ε : κ → ZMod 2}

/-- The matrices of a representation in a homogeneous basis are a representation by matrices. -/
theorem isRepresentation_toMatrix (he : ∀ a, e a ∈ G.part (ε a)) (ρ : g.Representation G) :
    (official g).IsRepresentation ε ((LinearMap.toMatrix e e).toLinearMap ∘ₗ ρ.toLinearMap) := by
  refine ⟨fun i x hx a b hab => ?_, fun i j x y hx hy => ?_⟩
  · have h : IsHomogeneousBasis G e ε := he
    refine (LinearMap.toMatrix_apply e e _ a b).trans
      (h.repr_eq_zero (ρ.map_mem x hx _ _ (he b)) fun h' => hab ?_)
    rw [h', add_comm (ε b), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [official_bracket, ρ.map_bracket x hx y hy, map_sub, map_smul, LinearMap.toMatrix_mul,
      LinearMap.toMatrix_mul]
    rfl

/-- The supertrace of an endomorphism is that of its matrix in a homogeneous basis. -/
theorem supertrace_toMatrix [FiniteDimensional K V] (he : ∀ a, e a ∈ G.part (ε a))
    (f : Module.End K V) :
    Matrix.supertrace ε (LinearMap.toMatrix e e f) = G.supertrace f := by
  have h : IsHomogeneousBasis G e ε := he
  rw [h.supertrace_eq_sum, Matrix.supertrace, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.smul_apply, Matrix.entryLinearMap_apply, LinearMap.toMatrix_apply, smul_eq_mul]
  congr 1
  rcases zmod_two_eq (ε a) with h | h <;> simp [h, ZMod.val_one]

end Representation

section Contraction

variable {α : Type*} {m : ℕ} {w : Fin m → α}

/-- The places of a word in which every letter occurs twice are joined in pairs. -/
theorem exists_partner (hw : IsChordWord w) : ∃ π : Equiv.Perm (Fin m),
    (∀ x, π (π x) = x) ∧ (∀ x, π x ≠ x) ∧ ∀ x y, w x = w y ↔ x = y ∨ π x = y := by
  choose ν hν hu using hw
  have hνν : Function.Involutive ν := fun x =>
    (hu (ν x) x ⟨(hν x).1.symm, (hν x).2.symm⟩).symm
  refine ⟨hνν.toPerm, hνν, fun x => (hν x).1, fun x y => ⟨fun h => ?_, ?_⟩⟩
  · exact or_iff_not_imp_left.2 fun hxy => (hu x y ⟨Ne.symm hxy, h.symm⟩).symm
  · rintro (rfl | rfl)
    · rfl
    · exact (hν x).2.symm

/-- The weight of a labelling of the places of a word: one Koszul sign for each crossing of two
chords and one coefficient for each chord. -/
theorem edgeWeight_eq_crossingSign_mul [DecidableEq α] {K I : Type*} [CommRing K]
    {p : I → ZMod 2} {Ω : I → I → K} (hΩ : ∀ i j, p i ≠ p j → Ω i j = 0)
    {π : Equiv.Perm (Fin m)} (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x)
    (hw : ∀ x y, w x = w y ↔ x = y ∨ π x = y) (i : Fin m → I) :
    Jacobi.Diagram.edgeWeight p Ω (fun y : Fin m => (y : ℕ)) π i =
      crossingSign K w (p ∘ i) * ∏ q ∈ chordEnds w, Ω (i q.1) (i q.2) := by
  have hE : chordEnds w = (Finset.univ.filter fun x => x < π x).image fun x => (x, π x) := by
    ext ⟨a, c⟩
    simp only [mem_chordEnds, Finset.mem_image, Finset.mem_filter_univ, hw, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl | rfl⟩
      · exact absurd h (lt_irrefl _)
      · exact ⟨a, h, rfl, rfl⟩
    · rintro ⟨x, h, rfl, rfl⟩
      exact ⟨h, .inr rfl⟩
  have hprod : ∏ q ∈ chordEnds w, Ω (i q.1) (i q.2) =
      ∏ x : Fin m, if (x : ℕ) < (π x : ℕ) then Ω (i x) (i (π x)) else 1 := by
    rw [hE, Finset.prod_image fun a _ c _ h => congrArg Prod.fst h, Finset.prod_filter]
    rfl
  rw [Jacobi.Diagram.edgeWeight, hprod]
  by_cases h0 : (∏ x : Fin m, if (x : ℕ) < (π x : ℕ) then Ω (i x) (i (π x)) else 1) = 0
  · rw [h0, mul_zero, mul_zero]
  have hd1 : ∀ x : Fin m, x < π x → p (i (π x)) = p (i x) := fun x hx => by
    by_contra hne
    refine h0 (Finset.prod_eq_zero (Finset.mem_univ x) ?_)
    rw [if_pos (Fin.lt_def.mp hx), hΩ _ _ (Ne.symm hne)]
  have hd : ∀ x : Fin m, p (i (π x)) = p (i x) := fun x => by
    rcases lt_or_gt_of_ne (hπ' x) with hx | hx
    · have := hd1 (π x) (by rw [hπ]; exact hx)
      rw [hπ] at this
      exact this.symm
    · exact hd1 x hx
  congr 1
  rw [← orderSign_eq_koszul, orderSign_comm]
  refine (orderSign_eq_crossingSign (R := K) hπ hπ' hw
    (isAdjacentRanking_edgeRank Fin.val_injective hπ hπ') (p ∘ i) hd).trans ?_
  rw [Finset.prod_eq_one, mul_one]
  intro x hx
  have hx' : (x : ℕ) < (π x : ℕ) := (Finset.mem_filter.1 hx).2
  refine if_neg ?_
  simp only [Jacobi.Diagram.edgeRank, hπ, hx', if_true, if_neg hx'.not_gt]
  omega

end Contraction

variable {K L V κ : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebra K L} {B : LinearMap.BilinForm K L} {G : SuperGrading K V} {e : Basis κ K V}
  {ε : κ → ZMod 2}

/-- The value of the weight system of the proofs at a word in which every letter occurs twice is the
supertrace of the image of the weight of the word in the universal enveloping superalgebra. -/
theorem lieWordValue_eq_supertrace (hB : g.IsMetric B) (he : ∀ a, e a ∈ G.part (ε a))
    (ρ : g.Representation G) {l : List ℕ} (hl : ∀ a ∈ l, l.count a = 2) :
    lieWordValue B ρ l = Matrix.supertrace ε ((isRepresentation_toMatrix he ρ).envelopingMap
      (LieSuper.universalWeightSystem.codeWeight (official g) B hB.nondegenerate l)) := by
  obtain ⟨π, hπ, hπ', hw⟩ := exists_partner (isChordWord_get hl)
  let b : (official g).HomogeneousBasis _ :=
    ⟨g.toSuperGrading.homogeneousBasis, g.toSuperGrading.homogeneousParity,
      g.toSuperGrading.isHomogeneousBasis_homogeneousBasis⟩
  let E := Equiv.emptySum (Fin 0 × Fin 3) (Fin l.length)
  let D : Jacobi.Diagram (Fin 0) (Fin l.length) :=
    { pair := E.trans (π.trans E.symm)
      pair_pair x := by simp [hπ]
      pair_ne x h := hπ' (E x) ((Equiv.symm_apply_eq E).1 h) }
  have hD : LieSuper.legPerm D = π := by
    ext x
    simp [LieSuper.legPerm, D, E]
  have hget : ∀ i j : Fin l.length, D.pair (Sum.inr i) = Sum.inr j → l.get j = l.get i :=
    fun i j hij => by
      rw [LieSuper.pair_inr_eq, hD] at hij
      exact ((hw i j).2 (.inr (Sum.inr_injective hij))).symm
  have hF : ∀ x : Fin l.length → L, ρ.supertraceForm l.length x =
      Matrix.supertrace ε ((isRepresentation_toMatrix he ρ).envelopingMap
        (List.ofFn fun i => LieSuper.UniversalEnveloping.ι (official g) (x i)).prod) := fun x => by
    rw [ρ.supertraceForm_apply, ← supertrace_toMatrix he]
    refine congrArg _ ((map_list_prod (LinearMap.toMatrixAlgEquiv e) _).trans
      (Eq.trans ?_ (map_list_prod (isRepresentation_toMatrix he ρ).envelopingMap _).symm))
    rw [List.map_ofFn, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => Eq.symm ?_))
    exact LieSuper.UniversalEnveloping.lift_ι _ _ (x i)
  rw [← LieSuper.sum_tensorCoeff_smul_prod_eq_codeWeight ((isMetric_iff g B).1 hB) b l hl D hget,
    map_sum, map_sum, lieWordValue, contract, contractInBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, LieSuper.tensorCoeff_eq_edgeWeight, hD, hF,
    edgeWeight_eq_crossingSign_mul (w := l.get) (fun i j hij => ?_) hπ hπ' hw i]
  · rfl
  · exact (g.toSuperGrading.isHomogeneousBasis_homogeneousBasis).inv_toMatrix_eq_zero
      hB.nondegenerate hB.even hij

/-- On the chord diagram with a given Gauss code the weight system of a representation takes the
supertrace of the image of the weight of the code in the universal enveloping superalgebra. -/
private theorem chordWeightSystem_mk [CharZero K] (k : Type*) [CommRing k] [Algebra k K]
    {h : LieSuperalgebraB K L} (hB : h.IsMetrized B) {τ : L →ₗ[K] Matrix κ κ K}
    (hτ : h.IsRepresentation ε τ) {w : Fin 1 → List ℕ} (hw : _root_.ChordDiagram.IsCode w) :
    h.chordWeightSystem k B ε τ
        (ChordDiagram.Space.of k (ChordDiagram.OnCircles.mk w hw)) =
      Matrix.supertrace ε (hτ.envelopingMap
        (LieSuper.universalWeightSystem.codeWeight h B hB.nondegenerate (w 0))) := by
  have hof : Jacobi.ofChordSpace k (ChordDiagram.Space.of k (ChordDiagram.OnCircles.mk w hw)) =
      Jacobi.TangleSpace.of k _ (Jacobi.ofChordDiagram (ChordDiagram.OnCircles.mk w hw)) := by
    refine (Finsupp.lift_apply ..).trans ((Finsupp.sum_single_index ?_).trans (one_smul k _))
    exact zero_smul k _
  rw [LieSuperalgebraB.chordWeightSystem, LinearMap.comp_apply, hof, LieSuperalgebraB.weightSystem,
    dif_pos ⟨hτ, ‹_›⟩, ← LieSuperalgebraB.closedUniversalWeightSystem_ofChordDiagram_mk hB hw]
  exact Jacobi.TangleSpace.lift_of ..

/-- **The weight systems agree.** Let `g` be a metrised Lie superalgebra over a field of
characteristic zero, with a representation `ρ` on a super vector space with a homogeneous basis `e`.
At every chord diagram on the circle the weight system of the proofs has the value of the official
weight system of the matrices of `ρ`. -/
theorem lieWeightSystem_eq_chordWeightSystem [CharZero K] (k : Type*) [CommRing k] [Algebra k K]
    (hB : g.IsMetric B) (he : ∀ a, e a ∈ G.part (ε a)) (ρ : g.Representation G) {n : ℕ}
    (D : Canon.FiniteType.ChordDiagram Skeleton.circle n) :
    lieWeightSystem hB ρ n D = (official g).chordWeightSystem k B ε
      ((LinearMap.toMatrix e e).toLinearMap ∘ₗ ρ.toLinearMap)
      (ChordDiagram.Space.of k (ChordDiagram.OnCircles.ofOther (k := 1) D)) := by
  obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  have hv := ChordDiagram.isCode_otherWords (k := 1) v
  rw [ChordDiagram.OnCircles.ofOther_mk, chordWeightSystem_mk k ((isMetric_iff g B).1 hB)
    (isRepresentation_toMatrix he ρ) hv, ← lieWordValue_eq_supertrace hB he ρ fun a ha => ?_]
  · exact (lieWordValue_map B ρ Fin.val_injective _).symm
  · have := hv 0 a ha
    rwa [Fin.sum_univ_one] at this

end Published3.Links.LieSuper
