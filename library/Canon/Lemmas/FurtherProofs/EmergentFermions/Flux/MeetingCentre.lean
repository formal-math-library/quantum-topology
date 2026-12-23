/-
The Drinfeld centre of a connected fusion 2-category meets every component of a fusion 2-category.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Invertible
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.Degrees
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.Nondegenerate
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.PermutingHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.TransparentSum
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.UnitBraiding

/-!
# The centre meets every component

Let a finite group grade the components of a fusion 2-category `D`, and let `D` have the Drinfeld
centre of a connected fusion 2-category. If the centre met the degrees of a proper normal subgroup
only, a sum of copies of the identity, permuted by the quotient, would be a transparent endomorphism
of its unit. Such an endomorphism is a sum of central copies of the identity, and these are not
permuted.

* `FurtherProofs.EmergentFermions.exists_hom_centre_of_connected`: every object of the grading has
  a nonzero 1-morphism to the image of an object of the centre.
-/

universe w₀ w w₂ v v₂ u u₂

open CategoryTheory Bicategory HigherFusion TensorCat FarTopology.Fusion Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {M : Type u} [Bicategory.{w, v} M]
  {MC : MonoidalBicategory M} [IsAlgClosed k] [CharZero k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)]

/-- Sums of composites that give an identity, along isomorphisms. -/
theorem sum_comp_conj {C : Type*} [Category C] [Preadditive C] {a b c d : C} (m : a ≅ b)
    (e : c ≅ d) {J : Type*} [Fintype J] {ι : J → (b ⟶ d)} {π : J → (d ⟶ b)}
    (h : ∑ i, π i ≫ ι i = 𝟙 d) :
    ∑ i, (e.hom ≫ π i ≫ m.inv) ≫ m.hom ≫ ι i ≫ e.inv = 𝟙 c := by
  have h' (i : J) : (e.hom ≫ π i ≫ m.inv) ≫ m.hom ≫ ι i ≫ e.inv = e.hom ≫ (π i ≫ ι i) ≫ e.inv := by
    simp
  rw [Finset.sum_congr rfl fun i _ => h' i, ← Preadditive.comp_sum, ← Preadditive.sum_comp, h,
    Category.id_comp, e.hom_inv_id]

/-- Composites with a 2-morphism between, along isomorphisms. -/
theorem comp_conj {C : Type*} [Category C] {a b c d : C} (m : a ≅ b) (e : c ≅ d) (ι : b ⟶ d)
    (π : d ⟶ b) :
    (m.hom ≫ ι ≫ e.inv) ≫ e.hom ≫ π ≫ m.inv = m.hom ≫ (ι ≫ π) ≫ m.inv := by
  simp

omit [∀ a b : D, Preadditive (a ⟶ b)] in
/-- Compatibility with cells at one object, along compatible 2-morphisms. -/
theorem compatibleAt_conj {S : TensorAssociator D} {a a' : D} {h : BraidFamily S a}
    {h' : BraidFamily S a'} {f g f' g' : a ⟶ a'} {γ : CellOver S h h' f} {δ : CellOver S h h' g}
    {γ' : CellOver S h h' f'} {δ' : CellOver S h h' g'} {m : f ⟶ f'} {e : g' ⟶ g} {z : D}
    (hm : CellCompatible γ γ' m) (he : CellCompatible δ' δ e) {η θ : f' ⟶ g'}
    (H : rightMap₂ η z ▷ h' z ≫ (δ' z).hom = (γ' z).hom ≫ h z ◁ leftMap₂ z θ) :
    rightMap₂ (m ≫ η ≫ e) z ▷ h' z ≫ (δ z).hom =
      (γ z).hom ≫ h z ◁ leftMap₂ z (m ≫ θ ≫ e) := by
  have hr {f g k : a ⟶ a'} (η : f ⟶ g) (θ : g ⟶ k) :
      rightMap₂ (S := S) (η ≫ θ) z = rightMap₂ η z ≫ rightMap₂ θ z :=
    (tensorRightBy S z).map₂_comp η θ
  have hl {f g k : a ⟶ a'} (η : f ⟶ g) (θ : g ⟶ k) :
      leftMap₂ (S := S) z (η ≫ θ) = leftMap₂ z η ≫ leftMap₂ z θ :=
    (tensorLeftBy S z).map₂_comp η θ
  simp only [hr, hl, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [he z, reassoc_of% H, reassoc_of% hm z]

omit [IsAlgClosed k] [CharZero k] in
/-- 2-morphisms from an identity with scalar endomorphisms are sums of given ones. -/
theorem exists_sum_smul {C : Type*} [Category C] [Preadditive C] [Linear k C] {a b c : C}
    (m : a ≅ b) (hb : ∀ φ : b ⟶ b, ∃ x : k, φ = x • 𝟙 b) {J : Type*} [Fintype J] {ι : J → (a ⟶ c)}
    {π : J → (c ⟶ a)} (h : ∑ i, π i ≫ ι i = 𝟙 c) (θ : a ⟶ c) : ∃ x : J → k, θ = ∑ i, x i • ι i := by
  choose x hx using fun i => hb (m.inv ≫ (θ ≫ π i) ≫ m.hom)
  refine ⟨x, ?_⟩
  have h' (i : J) : θ ≫ π i ≫ ι i = x i • ι i := by
    have h₁ := congrArg (fun t => m.hom ≫ t ≫ m.inv ≫ ι i) (hx i)
    simpa using h₁
  rw [← Finset.sum_congr rfl fun i _ => h' i, ← Preadditive.comp_sum, h, Category.comp_id]

/-- **Every simple object of a group has a nonzero 1-morphism to an image of the centre** if the
centre is that of a connected fusion 2-category. -/
theorem exists_hom_centre_of_connected (hC : IsFusionTwoCategory k MC)
    (hconn : ∀ d : M, ¬ IsZero (𝟙 d) → ∃ f : MC.tensorUnit.unit ⟶ d, ¬ IsZero f)
    (L : CentreLaws MC) (hD : IsFusionTwoCategory k MD) {K : CentralHomomorphism L.braided MD}
    (hK : K.IsDrinfeldCentre)
    (hl : letI := preadditiveHalfBraided hC.isLinear
      letI := linearHalfBraided hC.isLinear
      K.toPseudofunctor.IsLinear k) {Γ : Type} [Group Γ] [Finite Γ]
    {R : Γ → D} (hR : ∀ z : D, ∃ c : ObjectCover R z, ∑ i, c.part i = 𝟙 (𝟙 z))
    (hs : ∀ g, Simple (𝟙 (R g))) (h₁ : ∃ e : MD.tensorUnit.unit ⟶ R 1, Bicategory.IsEquivalence e)
    (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b))
    (hp : ∀ a b, Bicategory.IsEquivalence (p a b)) (g : Γ) :
    ∃ (b : HalfBraided MC) (x : R g ⟶ K.obj b), ¬ IsZero x := by
  have := hC.isLinear.toLocallyLinear
  have := hD.isLinear.toLocallyLinear
  let _ := preadditiveHalfBraided hC.isLinear
  let _ := linearHalfBraided hC.isLinear
  have (a b : D) : HasFiniteBiproducts (a ⟶ b) :=
    have := (hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple a b).1
    inferInstance
  obtain ⟨N, hN, hgN, hq⟩ := exists_subgroup_of_degrees hD K hs h₁ p hp
  let _ : Fintype (Γ ⧸ N) := Fintype.ofFinite _
  let U : HalfBraided MC := L.unitObj
  let X : HalfBraided MD := ⟨K.obj U, K.halfBraiding U⟩
  obtain ⟨s, ι, π, h11, h12, hsum, hc⟩ := exists_permuting_hom hD.isLinear hR p hp
    (QuotientGroup.mk' N) (fun x hx => QuotientGroup.eq.2 (hq x hx)) X
  have := hK.isEquivalence_lift U U
  let f : U ⟶ U := (K.lift U U).objPreimage s
  let e : (K.lift U U).obj f ≅ s := (K.lift U U).objObjPreimageIso s
  let e' : K.map f ≅ TwoHalfBraiding.Hom.hom s :=
    ⟨e.hom.1, e.inv.1, congrArg Subtype.val e.hom_inv_id, congrArg Subtype.val e.inv_hom_id⟩
  let ι' (i : Γ ⧸ N) : K.map (𝟙 U) ⟶ K.map f := (K.mapId U).hom ≫ ι i ≫ e'.inv
  let π' (i : Γ ⧸ N) : K.map f ⟶ K.map (𝟙 U) := e'.hom ≫ π i ≫ (K.mapId U).inv
  have hs' : ∑ i, π' i ≫ ι' i = 𝟙 (K.map f) := sum_comp_conj (K.mapId U) e' hsum
  have hc' (c : Γ) (i) : rightMap₂ (ι' i) (R c) ▷ (K.halfBraiding U).app (R c) ≫
        (K.cell f (R c)).hom =
      (K.cell (𝟙 U) (R c)).hom ≫ (K.halfBraiding U).app (R c) ◁
        leftMap₂ (R c) (ι' (i * QuotientGroup.mk' N c)) := by
    exact compatibleAt_conj (K.cell_id U) e.inv.2 (hc c i)
  have hf (b : HalfBraided MC) : IsTransparentAt L.braided f b :=
    isTransparentAt_of_sum hD.isLinear (fun {a b _ _ _ _} h =>
        have := hK.isEquivalence_lift a b
        (K.lift a b).map_injective (Subtype.ext h))
      (nonempty_doubleBraiding_unit_iso L.braided b) ι' π' hs' fun i =>
        compatible_of_cover hD.isLinear hR (X := X) (X' := X) (K.cell_natural _) (K.cell_natural _)
          fun c x hx => by
            have hcN : QuotientGroup.mk' N c = 1 :=
              (QuotientGroup.eq_one_iff c).2 ((hgN c).2 ⟨b, x, hx⟩)
            rw [hc' c i, hcN, mul_one]
  obtain ⟨n, j, q, hjq⟩ := exists_unit_sum_of_isTransparentAt hC hconn L hf
  have hsU : Simple (𝟙 (K.obj U)) := by
    have := hD.simple_unit
    exact Reduction.simple_id_of_equivalent ⟨K.ι.inv, K.ι.hom, ⟨K.ι.counit.symm⟩, ⟨K.ι.unit.symm⟩⟩
  have hk (φ : 𝟙 (K.obj U) ⟶ 𝟙 (K.obj U)) : ∃ x : k, φ = x • 𝟙 _ := by
    obtain ⟨x, hx⟩ := (isFusion_end hD.isFiniteSemisimpleTwoCategory (K.obj U)).unit_end.2 φ
    exact ⟨x, hx.symm.trans (Algebra.algebraMap_eq_smul_one x)⟩
  have := hl.additive U U
  have := hl.linear U U
  let F := K.toPseudofunctor.mapFunctor U U
  have hj₀ : ∑ i, q i ≫ j i = 𝟙 f := Subtype.ext
    ((map_sum (compatibleSubmodule hC.isLinear f f).subtype (fun i => q i ≫ j i) _).trans hjq)
  have hj : ∑ i, F.map (q i) ≫ F.map (j i) = 𝟙 (K.map f) := by
    simp_rw [← F.map_comp]
    rw [← F.map_sum, hj₀]
    exact F.map_id f
  obtain ⟨x, hx⟩ := exists_sum_smul (K.mapId U) hk hj (ι' 1)
  have hθ : K.map₂ (∑ i, x i • j i) = ι' 1 := by
    rw [hx]
    exact (F.map_sum _ _).trans (Finset.sum_congr rfl fun i _ => F.map_smul _ _)
  refine (hgN g).1 ((QuotientGroup.eq_one_iff g).1 ?_)
  by_contra hg
  have h₀ := (cancel_epi _).1 ((K.cell_map₂ (∑ i, x i • j i) (R g)).symm.trans (hθ ▸ hc' g 1))
  have hu : Bicategory.IsEquivalence ((K.halfBraiding U).app (R g)) := by
    obtain ⟨E, hE⟩ := (K.halfBraiding U).isEquivalence (R g)
    exact (show Bicategory.IsEquivalence ((K.halfBraiding U).braid.app (R g)) from
      hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩)
  have h₁ := congrArg (· ≫ leftMap₂ (R g) (π' 1)) (hu.whiskerLeft_injective h₀)
  have hl₂ (η : K.map (𝟙 U) ⟶ K.map f) : leftMap₂ (S := MD.toTensorAssociator) (R g) η ≫
      leftMap₂ (R g) (π' 1) = leftMap₂ (R g) (η ≫ π' 1) :=
    ((tensorLeftBy MD.toTensorAssociator (R g)).map₂_comp _ _).symm
  have h₂ : ι' 1 ≫ π' 1 = 𝟙 _ := by
    rw [comp_conj (K.mapId U) e', h11, Category.id_comp, Iso.hom_inv_id]
  have h₃ : ι' (1 * QuotientGroup.mk' N g) ≫ π' 1 = 0 := by
    rw [comp_conj (K.mapId U) e', h12 _ _ (by rwa [one_mul]), zero_comp, comp_zero]
  have h₄ : leftMap₂ (S := MD.toTensorAssociator) (R g) (𝟙 (K.map (𝟙 U))) =
      leftMap₂ (R g) (0 : K.map (𝟙 U) ⟶ K.map (𝟙 U)) := by
    rw [← h₂, ← h₃, ← hl₂, ← hl₂]
    exact hθ ▸ h₁
  have := tensorLeftFunctor_additive hD.isLinear (𝟙 (R g)) (K.obj U) (K.obj U)
  have h₅ : IsZero (𝟙 (MD.tensorObj (R g) (K.obj U))) :=
    ((IsZero.iff_id_eq_zero _).2 (((tensorLeftBy MD.toTensorAssociator (R g)).map₂_id _).symm.trans
      (h₄.trans ((tensorLeftFunctor MD (𝟙 (R g)) (K.obj U) (K.obj U)).map_zero _ _)))).of_iso
      (((tensorLeftBy MD.toTensorAssociator (R g)).mapId _).symm ≪≫
        (tensorLeftBy MD.toTensorAssociator (R g)).map₂Iso (K.mapId U).symm)
  have h₆ : Bicategory.IsEquivalence (MD.rInv (R g) ≫ MD.tensorHom (𝟙 (R g)) K.ι.hom) :=
    (isEquivalence_rInv MD (R g)).comp
      (isEquivalence_tensor_right MD (R g) ⟨K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩)
  obtain ⟨v, ⟨η⟩, ⟨ε⟩⟩ := h₆
  have := hs g
  have h₇ : Simple (𝟙 (MD.tensorObj (R g) (K.obj U))) :=
    Reduction.simple_id_of_equivalent ⟨v, _, ⟨ε.symm⟩, ⟨η.symm⟩⟩
  exact Simple.not_isZero _ h₅

end FurtherProofs.EmergentFermions

end
