/-
1-morphisms that commute with a nondegenerate class and with its centralizer.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingAdjoint
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitConstraint
import Canon.Lemmas.TensorCat.Condensation.CenterFactorization

/-!
# Commuting with all endomorphisms of the unit

Let `N` be a fusion subcategory of the endomorphisms of the unit object with trivial Müger centre,
and let `S` be its centralizer. Every endomorphism of the unit is a sum of composites of one in `N`
with one in `S`. So a 1-morphism that commutes with `N` and with `S` commutes with all of them.

## Main results

* `CategoryTheory.Pseudofunctor.StrongTrans.commutes_of_forall`: the 1-morphisms at which a
  2-morphism of components is natural are closed under sums.
* `CommutesWith.of_centralizer`: commuting with `N` and `S` is commuting with all endomorphisms.
-/

universe w₀ w₁ w₂ w v₁ v₂ v u₁ u₂ u

open CategoryTheory Bicategory Limits TensorCat HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F F' : M ⥤ᵖ D} {θ θ' : F ⟶ F'}

/-- The 1-morphisms commuting with a 2-morphism of components are closed under sums. -/
theorem commutes_of_forall {a b : M} {f : a ⟶ b} {ι : Type*} {g : ι → (a ⟶ b)} (i : ∀ j, f ⟶ g j)
    {A : θ.app a ⟶ θ'.app a} {B : θ.app b ⟶ θ'.app b}
    (hi : ∀ {x y : F.map f ≫ θ.app b ⟶ θ'.app a ≫ F'.map f},
      (∀ j, x ≫ θ'.app a ◁ F'.map₂ (i j) = y ≫ θ'.app a ◁ F'.map₂ (i j)) → x = y)
    (hg : ∀ j, F.map (g j) ◁ B ≫ (θ'.naturality (g j)).hom =
      (θ.naturality (g j)).hom ≫ A ▷ F'.map (g j)) :
    F.map f ◁ B ≫ (θ'.naturality f).hom = (θ.naturality f).hom ≫ A ▷ F'.map f := by
  refine hi fun j => ?_
  rw [Category.assoc, ← θ'.naturality_naturality, whisker_exchange_assoc, hg, Category.assoc,
    ← whisker_exchange, θ.naturality_naturality_assoc]

end CategoryTheory.Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

/-- Morphisms are equal if they are so after each of a family of summands. -/
theorem eq_of_forall_comp_eq {C : Type u} [Category.{v} C] [Preadditive C] {X Y : C} {ι : Type*}
    [Fintype ι] {Z : ι → C} {i : ∀ j, Y ⟶ Z j} {r : ∀ j, Z j ⟶ Y} (h : ∑ j, i j ≫ r j = 𝟙 Y)
    {x y : X ⟶ Y} (hxy : ∀ j, x ≫ i j = y ≫ i j) : x = y := by
  rw [← Category.comp_id x, ← Category.comp_id y, ← h, Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← Category.assoc, ← Category.assoc, hxy]

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}
  {k : Type w₀} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [IsFusion k (EndMonoidal MC.tensorUnit.unit)]
  (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
  (N S : ObjectProperty (EndMonoidal MC.tensorUnit.unit)) [IsFusionSubcategory k N]

/-- **Generation.** A 1-morphism that commutes with a nondegenerate class and with its centralizer
commutes with all endomorphisms of the unit. -/
theorem CommutesWith.of_centralizer (hC : MC.IsLinear k)
    (hN : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      HasTrivialMugerCenter N.FullSubcategory)
    (hS : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      S = centralizer N)
    {a a' : M} {h : TwoHalfBraiding MC a} {h' : TwoHalfBraiding MC a'} {f : a ⟶ a'}
    (hf : CommutesWith N h.squares h'.squares f) (hf' : CommutesWith S h.squares h'.squares f) :
    CommutesWith ⊤ h.squares h'.squares f := by
  obtain ⟨γ, hγ⟩ := hf
  have hγ' := hf'.natural (nonempty_app_lApp_iso h) γ
  refine ⟨γ, fun p _ => ?_⟩
  simp only [tensorInterchange_symm_eq] at hγ hγ' ⊢
  simp only [tensorInterchange_eq] at hγ hγ' ⊢
  let := UnitBraiding.endSwapBraided MC.tensorUnit θ
  have := IsFusionSubcategory.isThickMonoidal k N
  have : IsFusion k N.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k N
  have := hC.toLocallyLinear
  obtain ⟨hT, -⟩ := isDeligneProduct_tensor_centralizer_of_isNondegenerate_fullSubcategory
    (k := k) N ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr hN)
  obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨e⟩⟩ := hT.exists_biproduct p
  let t := h.app MC.tensorUnit.unit ≫ MC.tensorHom (𝟙 MC.tensorUnit.unit) f
  let G (q r : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) :
      (q ⟶ r) →+ (t ≫ MC.tensorHom q (𝟙 a') ⟶ t ≫ MC.tensorHom r (𝟙 a')) :=
    .mk' (fun η => t ◁ rightMap₂ η a') fun η η' => by
      have h₁ := hC.map₂_add_smul_left η η' (𝟙 (𝟙 a')) 1
      rw [one_smul, one_smul] at h₁
      exact (congrArg (t ◁ ·) h₁).trans (LocallyLinear.whiskerLeft_add (k := k) _ _ _)
  have hG {q r s : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (η : q ⟶ r) (η' : r ⟶ s) :
      G q s (η ≫ η') = G q r η ≫ G r s η' := by
    show t ◁ _ = t ◁ _ ≫ t ◁ _
    rw [rightMap₂_comp, Bicategory.whiskerLeft_comp]
  have h₁ : ∑ j, G _ _ (e.inv ≫ b.π j) ≫ G _ _ (b.ι j ≫ e.hom) = 𝟙 (t ≫ MC.tensorHom p (𝟙 a')) := by
    have h₂ : ∑ j, (e.inv ≫ b.π j) ≫ b.ι j ≫ e.hom = 𝟙 p := by
      simpa [Preadditive.comp_sum, Preadditive.sum_comp] using
        congrArg (fun f => e.inv ≫ f ≫ e.hom) (IsBilimit.total hb)
    simp only [← hG, ← map_sum]
    rw [h₂]
    exact (congrArg (t ◁ ·) (rightMap₂_id _ _)).trans (Bicategory.whiskerLeft_id _ _)
  let σ := Pseudofunctor.StrongTrans.postWhisker (sectRMap f) MC.tensor ≫ h'.braid
  let σ' := h.braid ≫ Pseudofunctor.StrongTrans.postWhisker (sectLMap f) MC.tensor
  let Γ : σ.app MC.tensorUnit.unit ⟶ σ'.app MC.tensorUnit.unit := γ.hom
  refine Pseudofunctor.StrongTrans.commutes_of_forall (θ := σ) (θ' := σ')
    (g := fun j => (X j).obj ≫ (Y j).obj) (A := Γ) (B := Γ) (fun j => e.inv ≫ b.π j) ?_ fun j =>
      Pseudofunctor.StrongTrans.commutes_comp (A := Γ) (B := Γ) (C := Γ) _ _ (hγ _ (X j).property)
        (hγ' _ (hS.ge _ (Y j).property))
  exact fun hxy => eq_of_forall_comp_eq h₁ hxy

end FurtherProofs.EmergentFermions
