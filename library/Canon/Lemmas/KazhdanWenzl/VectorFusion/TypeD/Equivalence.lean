/-
Two braided categories labelled by the weights of type D are equivalent.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Determinant.Equivalence
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Determinant.Halves
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Towers
import Canon.Lemmas.KazhdanWenzl.VectorFusion.TypeD.ReferenceTower
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Weights
import Canon.Lemmas.FurtherNotions.TubaWenzl.Determinant

/-!
# Uniqueness of the categories of type D

The eigenvalues of the braiding determine the parameters of a category labelled by the weights of
type `D_n` of level `M`. There is a braided functor to it from the orthogonal fusion category of
`O(2 n)` with these parameters, which sends the determinant to the unit object. The category is
generated over the image by an isomorphism of these, so two of them are equivalent.

* `TubaWenzl.IsVectorLabelling.exists_twisted_functor`: the functor.
* `TubaWenzl.exists_equivalence_weightsD`: the equivalence.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory KazhdanWenzl TensorCat Module
  Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u v' u'

namespace TubaWenzl

section Generated

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsTensor ℂ C] [IsSemisimple C] {n : ℕ} {S loop : Set (Fin n → ℤ)} {L : (Fin n → ℤ) → C} {X : C}

/-- The object of a weight that is reached from `0` is a summand of a power of the generator. -/
theorem IsVectorLabelling.exists_retract (hL : IsVectorLabelling S loop L X) {x : Fin n → ℤ}
    (hx : Relation.ReflTransGen (fun x y => y ∈ S ∧ VectorStep x y) 0 x) :
    x ∈ S ∧ ∃ m, Nonempty (Retract (L x) (lpow X m)) := by
  have := IsLocallyFinite.hasKernels ℂ C
  induction hx with
  | refl => exact ⟨hL.zero_mem, 0, hL.unit.map fun e => Retract.ofIso e.symm⟩
  | @tail x y _ hxy ih =>
    obtain ⟨hxS, m, ⟨r⟩⟩ := ih
    have := hL.simple y hxy.1
    have := IsLocallyFinite.finite_hom (k := ℂ) (L y) (L x ⊗ X)
    have h1 : finrank ℂ (L y ⟶ L x ⊗ X) = 1 := by
      rw [hL.finrank_hom x hxS y hxy.1, if_neg hxy.2.ne]
      exact if_pos hxy.2
    obtain ⟨f, hf⟩ := finrank_pos_iff_exists_ne_zero.1 (h1 ▸ one_pos)
    obtain ⟨s, hs⟩ := exists_retraction hf
    exact ⟨hxy.1, m + 1, ⟨(⟨f, s, hs⟩ : Retract (L y) (L x ⊗ X)).trans (r.map (tensorRight X))⟩⟩

end Generated

section Functor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsTensor ℂ C] [IsSemisimple C] {n M a : ℕ} {L : (Fin n → ℤ) → C} {X : C}
  {P : Param ℂ} {γ b : ℂ} {p : ExactPairing X X} {T : Tower P fun n => End (lpow X n)}
  {O : Type u'} [Category.{v'} O] [Preadditive O] [Linear ℂ O] [MonoidalCategory O]
  [BraidedCategory O] [IsTensor ℂ O] [IsSemisimple O] {Y : YoungDiagram → O}
  {p' : ExactPairing (Y oneBox) (Y oneBox)} {T' : Tower P fun n => End (lpow (Y oneBox) n)}

/-- **The functor from the orthogonal fusion category** to a category of type `D`. -/
theorem IsVectorLabelling.exists_twisted_functor (hn : 3 ≤ n) (hM : 3 ≤ M) (ha : n = a + 2)
    (hL : IsVectorLabelling (weightsD n M) ∅ L X)
    (hY : IsBoxRuleLabelling (completedLabels (2 * n) M) Y) (hT : T.IsPowerTower p γ)
    (hT' : T'.IsPowerTower p' γ) (hγ : γ ≠ 0)
    (hb : rSymbol ℂ X X (L (Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1)) =
      (γ * b) • LinearMap.id)
    (hgen : ∀ n, Function.Surjective (T'.genHom n))
    (hzero : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow (Y oneBox) m ⟶ lpow (Y oneBox) m', f = 0)
    (g : RetractPres.Generates (lpow (Y oneBox)))
    {i : Y (YoungDiagram.hookShape 0 (2 * n - 1)) ⟶ lpow (Y oneBox) (a + 2 + a + 2)}
    (hi : T'.IsTangleLine p' i b)
    (e : Y (YoungDiagram.hookShape 0 (2 * n - 1)) ⊗ Y (YoungDiagram.hookShape 0 (2 * n - 1)) ≅
      𝟙_ O) :
    ∃ (F : O ⥤ C) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear ℂ)
      (u : 𝟙_ C ⟶ F.obj (Y (YoungDiagram.hookShape 0 (2 * n - 1)))),
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u) ≫ μ F _ _ = ε F ≫ F.map e.inv ∧
      (∀ A B : O, Function.Bijective
        fun x : (A ⟶ B) × (Y (YoungDiagram.hookShape 0 (2 * n - 1)) ⊗ A ⟶ B) =>
          F.map x.1 + twisted F u x.2) ∧
      RetractPres.Generates F.obj ∧ Nonempty (F.obj (Y oneBox) ≅ X) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalPreadditive O := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have : MonoidalLinear ℂ O := IsMultitensor.monoidalLinear
  have hmem {s : ℤ} (hs : s = 1 ∨ s = -1) :
      (fun i : Fin n => if i.val + 1 = n then s else 1) ∈ weightsD n M :=
    (funext fun i => if_pos i.2 : signedColumn n s n = _) ▸ signedColumn_mem hn (by omega) hs n
  have hS {s : ℤ} (hs : s = 1 ∨ s = -1) := hL.simple _ (hmem hs)
  have := hS (.inl rfl)
  have := hS (.inr rfl)
  obtain ⟨f₁, h₁⟩ := hL.exists_isTangleLine hn hM ha hT hγ hb (.inl rfl)
  obtain ⟨f₂, h₂⟩ := hL.exists_isTangleLine hn hM ha hT hγ hb (.inr rfl)
  have hdet : YoungDiagram.hookShape 0 (2 * n - 1) ∈ completedLabels (2 * n) M :=
    Or.inl (hookShape_mem_orthogonalLabels.2 ⟨by omega, by omega⟩)
  have := hY.2.2.2.1 _ hdet
  have hS' : IsEmpty (L (fun i => if i.val + 1 = n then 1 else 1) ≅
      L (fun i => if i.val + 1 = n then -1 else 1)) := by
    refine ⟨fun e => ?_⟩
    have h1 := (hL.existsUnique _ (hS (.inl rfl))).unique
      ⟨hmem (.inl rfl), ⟨Iso.refl _⟩⟩ ⟨hmem (.inr rfl), ⟨e⟩⟩
    have h2 := congrFun h1 ⟨n - 1, by omega⟩
    simp only [show n - 1 + 1 = n by omega, if_true] at h2
    omega
  have hD : IsEmpty (Y (YoungDiagram.hookShape 0 (2 * n - 1)) ≅ 𝟙_ O) :=
    ⟨fun e => YoungDiagram.hookShape_ne_bot _ _ <|
      IsBoxRuleLabelling.label_eq hY hdet hY.1 ⟨e ≪≫ hY.2.2.1.some⟩⟩
  obtain ⟨F, hB, hA, hF, u, hu, hbij, h⟩ := hT.exists_twisted_functor_of_halves hT' hγ hgen hzero g
    hS' h₁ h₂ hi (fun m => (finrank_unit_lpow_typeD hn hM hL hY m).le) hD e
  refine ⟨F, hB, hA, hF, u, hu, hbij, generates_of_simple_retract ℂ _ fun S hS => ?_, ?_⟩
  · obtain ⟨x, ⟨hx, ⟨e⟩⟩, -⟩ := hL.existsUnique S hS
    obtain ⟨-, m, ⟨r⟩⟩ := hL.exists_retract (weightsD_reach hn hx)
    exact ⟨lpow (Y oneBox) m, ⟨(Retract.ofIso e).trans (r.trans (Retract.ofIso (h m).some.symm))⟩⟩
  · exact ⟨F.mapIso (λ_ _).symm ≪≫ (h 1).some ≪≫ λ_ _⟩

end Functor

variable {A : Type w} [Ring A] {B : Set A} (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B)

/-- **Uniqueness in type D.** Two braided categorifications labelled by the weights of type `D` with
the same eigenvalues of the braiding are equivalent. -/
theorem exists_equivalence_weightsD {n M : ℕ} (hn : 3 ≤ n) (hM : 3 ≤ M)
    {L : (Fin n → ℤ) → 𝒞.C} {X : 𝒞.C} (hL : IsVectorLabelling (weightsD n M) ∅ L X)
    {L' : (Fin n → ℤ) → 𝒞'.C} {X' : 𝒞'.C} (hL' : IsVectorLabelling (weightsD n M) ∅ L' X')
    {Y Z : 𝒞.C} {Y' Z' : 𝒞'.C}
    (hY : Nonempty (Y ≅ L (Pi.single ⟨0, by omega⟩ 2)))
    (hZ : Nonempty (Z ≅ L (Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1)))
    (hY' : Nonempty (Y' ≅ L' (Pi.single ⟨0, by omega⟩ 2)))
    (hZ' : Nonempty (Z' ≅ L' (Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1)))
    {a b c : ℂ} (h : HasEigenvalues X Y Z a b c) (h' : HasEigenvalues X' Y' Z' a b c) :
    ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X') := by
  have := 𝒞.isTensor.toIsMultitensor
  have := 𝒞'.isTensor.toIsMultitensor
  have : MonoidalPreadditive 𝒞.C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalPreadditive 𝒞'.C := IsMultitensor.monoidalPreadditiveB ℂ
  obtain ⟨P, γ, p, T, hγ, hT, -, -, -, rfl, rfl, rfl, hr, hq⟩ := hL.exists_parameters hn hM hY hZ h
  obtain ⟨p', T', hT', -⟩ := hL'.exists_powerTower hn hM hY' hZ' hγ h'
  rw [neg_mul_comm] at h h'
  have h₁ := h.of_iso (Iso.refl X) hY.some hZ.some
  have h₁' := h'.of_iso (Iso.refl X') hY'.some hZ'.some
  have hγ0 : γ ≠ 0 := fun h => by simp [h] at hγ
  obtain ⟨A₀, _, B₀, 𝒪, V, p₀, T₀, hV, hT₀, hgen, hb₀, hzero, g⟩ :=
    exists_reference_typeD.{v, u} hn hM hq hr hγ
  have := 𝒪.isTensor.toIsMultitensor
  have : MonoidalPreadditive 𝒪.C := IsMultitensor.monoidalPreadditiveB ℂ
  obtain ⟨a, ha⟩ : ∃ a, n = a + 2 := ⟨n - 2, by omega⟩
  obtain ⟨i, hi⟩ := IsBoxRuleLabelling.exists_isTangleLine hM
    (show 2 * n = a + 2 + a + 2 by omega) hV hT₀ hγ0 hb₀
  obtain ⟨e⟩ := (FurtherNotions.TubaWenzl.nonempty_determinant_iso ℂ (by omega) hM hV).1
  obtain ⟨F, _, _, _, u, hu, hF, hg, ⟨j⟩⟩ := hL.exists_twisted_functor hn hM ha hV hT hT₀ hγ0
    h₁.2.1.2 hgen hzero g hi e
  obtain ⟨F', _, _, _, u', hu', hF', hg', ⟨j'⟩⟩ := hL'.exists_twisted_functor hn hM ha hV hT' hT₀
    hγ0 h₁'.2.1.2 hgen hzero g hi e
  have : HasFiniteBiproducts 𝒞.C := IsLocallyFinite.hasFiniteBiproducts ℂ 𝒞.C
  have : HasFiniteBiproducts 𝒞'.C := IsLocallyFinite.hasFiniteBiproducts ℂ 𝒞'.C
  have : IsIdempotentComplete 𝒞.C :=
    letI := IsLocallyFinite.toAbelian ℂ 𝒞.C
    Idempotents.isIdempotentComplete_of_abelian 𝒞.C
  have : IsIdempotentComplete 𝒞'.C :=
    letI := IsLocallyFinite.toAbelian ℂ 𝒞'.C
    Idempotents.isIdempotentComplete_of_abelian 𝒞'.C
  obtain ⟨G, hB, _, _, hG, hGF⟩ :=
    exists_braided_equivalence_of_twisted (k := ℂ) F F' u u' hu hu' hF hF' hg hg'
  exact ⟨G, hB, ⟨IsTensorFunctor.of_isEquivalence G, hG⟩,
    ⟨G.mapIso j.symm ≪≫ (hGF (V oneBox)).some ≪≫ j'⟩⟩

end TubaWenzl
