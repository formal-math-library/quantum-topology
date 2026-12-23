import Canon.Lemmas.FurtherTheory.GFusion.RepresentativeSet
import Canon.Lemmas.HQFT.StateSum.Closed.Sum
import Canon.Lemmas.HQFT.StateSum.Reps

/-!
# The state sum with holonomies for any representatives of the simple objects

In `HQFT.IsGradedStateSum` the representatives of the simple objects of the neutral component
contain the unit object itself.  Any other representatives give the same state sums.

* `HQFT.gradedStateSum_eq_of_representatives`
* `HQFT.isGradedStateSum_iff_representatives`
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT

section Equiv

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {γ : Grading G C}
  {n n' : G → ℕ} {S : ∀ a, Fin (n a) → C} {S' : ∀ a, Fin (n' a) → C}

/-- Objects to which every simple object of its degree is isomorphic, each to exactly one,
correspond to the members of a representative set. -/
theorem exists_equiv_of_representatives (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hmem : ∀ a i, γ.component a (S' a i)) (hS' : ∀ a i, IsSimpleObject k (S' a i))
    (hex : ∀ a Y, γ.component a Y → IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ S' a i)) (a : G) :
    ∃ e : Fin (n a) ≃ Fin (n' a), ∀ i, Nonempty (S a i ≅ S' a (e i)) := by
  choose f hf hf' using fun i => hex a (S a i) ((hS a).mem i) ((hS a).end_scalar i)
  refine ⟨Equiv.ofBijective f ⟨fun i j hij => ?_, fun j => ?_⟩, hf⟩
  · by_contra hne
    have h := (hS a).eq_zero i j hne ((hf i).some ≪≫ eqToIso (by rw [hij]) ≪≫ (hf j).some.symm).hom
    exact Grading.id_ne_zero_of_end_bijective ((hS a).end_scalar i)
      ((Iso.hom_inv_id _).symm.trans (by rw [h, Limits.zero_comp]))
  · obtain ⟨⟨b, i⟩, ⟨e⟩, -⟩ := FurtherTheory.existsUnique_iso_of_isRepresentativeSet
      (Grading.isRepresentativeSet_of_forall hS) (hS' a j)
    obtain rfl : b = a := by
      by_contra hb
      exact Grading.id_ne_zero_of_end_bijective (hS' a j) ((Iso.inv_hom_id e).symm.trans (by
        rw [γ.eq_zero_of_ne hb ((hS b).mem i) (hmem a j) e.hom, Limits.comp_zero]))
    exact ⟨i, ((hex b _ (hmem b j) (hS' b j)).unique
      ⟨e.symm ≪≫ (hf i).some⟩ ⟨Iso.refl _⟩)⟩

/-- A simple object of a degree is isomorphic to exactly one member of a representative set in
this degree. -/
theorem existsUnique_iso_of_representatives (hS : ∀ a, γ.IsRepresentativeSimples k a (S a)) {a : G}
    {Y : C} (ha : γ.component a Y) (hY : IsSimpleObject k Y) : ∃! i, Nonempty (Y ≅ S a i) := by
  obtain ⟨⟨b, i⟩, ⟨e⟩, hu⟩ := FurtherTheory.existsUnique_iso_of_isRepresentativeSet
    (Grading.isRepresentativeSet_of_forall hS) hY
  obtain rfl : b = a := by
    by_contra hb
    exact Grading.id_ne_zero_of_end_bijective hY ((Iso.inv_hom_id e).symm.trans (by
      rw [γ.eq_zero_of_ne hb ((hS b).mem i) ha e.hom, Limits.comp_zero]))
  exact ⟨i, ⟨e.symm⟩, fun j ⟨e'⟩ => eq_of_heq (Sigma.mk.inj_iff.1 (hu ⟨b, j⟩ ⟨e'.symm⟩)).2⟩

end Equiv

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {n n' : G → ℕ} {S : ∀ a, Fin (n a) → C} {S' : ∀ a, Fin (n' a) → C}

/-- **Any representatives.**  The state sum for any representatives of the simple objects of each
degree is the one for a representative set. -/
theorem gradedStateSum_eq_of_representatives (hγ : γ.IsGFusion k)
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a)) (hmem : ∀ a i, γ.component a (S' a i))
    (hS' : ∀ a i, IsSimpleObject k (S' a i))
    (hex : ∀ a Y, γ.component a Y → IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ S' a i))
    {M : Type u} [TopologicalSpace M] {T : TriangulationB M}
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (oT : T.Orientation 3)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) :
    gradedStateSum k n' S' hS' T oT α =
      gradedStateSum k n S (fun a i => (hS a).end_scalar i) T oT α := by
  obtain ⟨R⟩ := StateSum.nonempty_reps hγ
  choose e he using exists_equiv_of_representatives hS hmem hS' hex
  choose r hr using fun a => R.exists_equiv a (hS a)
  have hP := oT.negSigns.isOrientation_positiveOrderings hK
  unfold gradedStateSum
  rw [_root_.StateSum.categoryDim_eq_of_equiv k (e 1) (he 1),
    ← finsum_comp_equiv (Equiv.piCongrRight fun d => e (α d)⁻¹)]
  refine congrArg _ (finsum_congr fun ℓ => congrArg₂ (· * ·) ?_ (finprod_congr fun d => ?_))
  · exact (StateSum.simplicialInvariant_categoryModel_eq R hK hP (fun d => ⟨_, r _ (ℓ d)⟩) _
      fun d => ⟨(he _ (ℓ d)).some.symm ≪≫ (hr _ (ℓ d)).some⟩).trans
        (StateSum.simplicialInvariant_categoryModel_eq R hK hP (fun d => ⟨_, r _ (ℓ d)⟩) _
          fun d => hr _ (ℓ d)).symm
  · rw [_root_.StateSum.sphericalTrace_id, _root_.StateSum.sphericalTrace_id]
    exact (PivotalCategoryB.scalarDim_eq_of_iso k (he _ (ℓ d)).some).symm

/-- **The invariant with any representatives.**  In the definition of the state sum invariant the
representatives may be any simple objects such that every simple object of their degree is
isomorphic to exactly one of them; the unit object itself need not be among them. -/
theorem isGradedStateSum_iff_representatives {X : Type v'} [TopologicalSpace X] {x : X}
    {φ : FundamentalGroup.Concat X x ≃* G} {M : Type u} [TopologicalSpace M] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M]
    {o : Manifold.Orientation I M} {g : C(M, X)} {z : k} :
    IsGradedStateSum k γ φ o g z ↔
      ∀ z' : k, (∃ (T : TriangulationB M) (oT : T.Orientation 3) (g' : C(M, X))
        (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) (n : G → ℕ)
        (S : ∀ a, Fin (n a) → C) (hS : ∀ a i, IsSimpleObject k (S a i)),
          (∀ a i, γ.component a (S a i)) ∧
          (∀ a Y, γ.component a Y → IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ S a i)) ∧
          γ.IsGFusion k ∧ PivotalCategoryB.categoryDim k (S 1) ≠ 0 ∧
          T.complex.toPreAbstractSimplicialComplex.IsSingularManifold ∧
          Manifold.IsFundamentalCycle o oT.singularChain ∧ g.Homotopic g' ∧
          HasEdgeHolonomy T g' φ α ∧ z' = gradedStateSum k n S hS T oT α) ↔ z' = z := by
  refine forall_congr' fun z' => iff_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨T, oT, g', α, n, S, hS, h⟩
    exact ⟨T, oT, g', α, n, S, fun a => (hS a).end_scalar, fun a => (hS a).mem,
      fun a Y => existsUnique_iso_of_representatives hS, h⟩
  · rintro ⟨T, oT, g', α, n', S', hS', hmem, hex, hγ, hd, hK, hfc, hg, hα, rfl⟩
    choose n S hS using hγ.exists_simples
    obtain ⟨e, he⟩ := exists_equiv_of_representatives hS hmem hS' hex 1
    exact ⟨T, oT, g', α, n, S, hS, hγ, _root_.StateSum.categoryDim_eq_of_equiv k e he ▸ hd, hK,
      hfc, hg, hα, gradedStateSum_eq_of_representatives hγ hS hmem hS' hex hK oT α⟩

end HQFT

end
