import Canon.Lemmas.FusionTheory.Spin
import Canon.Lemmas.LatticeConjectures.Skein.Loop.Slide

/-!
# The vacuum and the pairs of a category with splittings

The label of the vacuum is the unit object in such a way that the unit vectors of the vacuum
splittings are the unitors. A pair vector `p : T.V a a' T.one` is then a cup `pairCup p` and a
pair vector `q : T.V a' a T.one` a cap `pairCap q`; their zigzags are the amplitude of the pair.

## Main definitions

* `LatticeConjectures.Skein.Splittings.Vacuum`: the normalised isomorphism of the vacuum label
  with the unit object.
* `LatticeConjectures.Skein.Splittings.Vacuum.pairCup`, `pairCap`: the cup and cap of a pair.
* `LatticeConjectures.Skein.Splittings.Vacuum.exactPairing`: the duality of a pair.

## Main results

* `LatticeConjectures.Skein.Splittings.exists_vacuum`: the normalised isomorphism exists.
* `LatticeConjectures.Skein.Splittings.Vacuum.exists_rightDual_iso`: the chosen right dual of a
  label is its antiparticle, with these cups and caps; the evaluation of the other side is the
  quantum dimension times the cap of the other pair.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace LatticeConjectures.Skein.Splittings

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
  {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

/-- An isomorphism of the vacuum label with the unit object under which the unit vectors of the
vacuum splittings are the unitors. -/
structure Vacuum (σ : Splittings B θ S) where
  /-- The isomorphism. -/
  iso : S T.one ≅ 𝟙_ C
  /-- The unit vector on the left is the right unitor. -/
  split_unitL : ∀ a, σ.split a T.one a (T.unitL a) = (ρ_ (S a)).inv ≫ S a ◁ iso.inv
  /-- The unit vector on the right is the left unitor. -/
  split_unitR : ∀ a, σ.split T.one a a (T.unitR a) = (λ_ (S a)).inv ≫ iso.inv ▷ S a

variable (σ : Splittings B θ S)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Moving brackets with the vacuum in the middle is the identity. -/
theorem split_unit_middle (x w u : M) (ψ : T.V x w u) :
    σ.split x w u ψ ≫ σ.split x T.one x (T.unitL x) ▷ S w ≫ (α_ _ _ _).hom =
      σ.split x w u ψ ≫ S x ◁ σ.split T.one w w (T.unitR w) := by
  rw [σ.assoc x T.one w u ⟨x, T.unitL x, ψ⟩, Fintype.sum_eq_single ⟨w, ψ, T.unitR w⟩]
  · rw [T.triangle, one_smul]
  · rintro ⟨f, h, i⟩ hne
    obtain rfl := T.vacuum_left w f i
    obtain rfl := T.unitR_unique w i
    rw [T.F_vacuum_middle, if_neg (fun he => hne (by rw [he])), zero_smul]

/-- A category with splittings and the vacuum at the unit object has a normalised isomorphism
of the two. -/
theorem exists_vacuum (h : Nonempty (S T.one ≅ 𝟙_ C)) : Nonempty (Vacuum σ) := by
  obtain ⟨e⟩ := h
  have hL : ∀ a, ∃ l : ℂ,
      (ρ_ (S a)).inv ≫ S a ◁ e.inv = l • σ.split a T.one a (T.unitL a) := fun a => by
    refine ⟨(σ.split a T.one a).repr ((ρ_ (S a)).inv ≫ S a ◁ e.inv) (T.unitL a), ?_⟩
    conv_lhs => rw [← (σ.split a T.one a).sum_repr ((ρ_ (S a)).inv ≫ S a ◁ e.inv)]
    exact Fintype.sum_eq_single _ fun x hx => absurd (T.unitL_unique a x) hx
  have hR : ∀ a, ∃ l : ℂ,
      (λ_ (S a)).inv ≫ e.inv ▷ S a = l • σ.split T.one a a (T.unitR a) := fun a => by
    refine ⟨(σ.split T.one a a).repr ((λ_ (S a)).inv ≫ e.inv ▷ S a) (T.unitR a), ?_⟩
    conv_lhs => rw [← (σ.split T.one a a).sum_repr ((λ_ (S a)).inv ≫ e.inv ▷ S a)]
    exact Fintype.sum_eq_single _ fun x hx => absurd (T.unitR_unique a x) hx
  choose l hl using hL
  choose r hr using hR
  have key : ∀ x w u, T.V x w u → l x = r w := fun x w u ψ => by
    have h1 : ((ρ_ (S x)).inv ≫ S x ◁ e.inv) ▷ S w ≫ (α_ _ _ _).hom =
        S x ◁ ((λ_ (S w)).inv ≫ e.inv ▷ S w) := by simp
    have h2 := congrArg (σ.split x w u ψ ≫ ·) h1
    simp only [hl, hr, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, σ.split_unit_middle] at h2
    rw [← sub_eq_zero, ← sub_smul] at h2
    refine sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right fun h0 => ?_)
    have h3 : σ.split x w u ψ ≫ S x ◁ (σ.split T.one w w (T.unitR w) ≫
        σ.fuse (T.unitR w)) = 0 := by
      rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, h0, zero_comp]
    rw [σ.split_fuse, if_pos rfl, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h3
    exact (σ.split x w u).ne_zero ψ h3
  have hlc : ∀ a, l a = l T.one := fun a => by
    rw [key a T.one a (T.unitL a), key T.one T.one T.one (T.unitL T.one)]
  have hrc : ∀ a, r a = l T.one := fun a => (key T.one a a (T.unitR a)).symm
  have h0 : l T.one ≠ 0 := fun h => (σ.split T.one T.one T.one).ne_zero (T.unitL T.one) <| by
    have hid : 𝟙 (S T.one) = ((ρ_ (S T.one)).inv ≫ S T.one ◁ e.inv) ≫
        (S T.one ◁ e.hom ≫ (ρ_ (S T.one)).hom) := by simp
    rw [hl, h, zero_smul, zero_comp] at hid
    rw [← Category.id_comp (σ.split T.one T.one T.one _), hid, zero_comp]
  refine ⟨⟨⟨l T.one • e.hom, (l T.one)⁻¹ • e.inv, ?_, ?_⟩, fun a => ?_, fun a => ?_⟩⟩
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ h0, one_smul,
      e.hom_inv_id]
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ h0, one_smul,
      e.inv_hom_id]
  · rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, hl, hlc a, smul_smul,
      inv_mul_cancel₀ h0, one_smul]
  · rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, hr, hrc a, smul_smul,
      inv_mul_cancel₀ h0, one_smul]

namespace Vacuum

variable {σ} (ν : Vacuum σ)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The fusion with the vacuum on the right is the right unitor. -/
theorem fuse_unitL (a : M) :
    σ.fuse (T.unitL a) = S a ◁ ν.iso.hom ≫ (ρ_ (S a)).hom := by
  refine σ.hom_ext fun c ψ => ?_
  obtain rfl := T.vacuum_right a c ψ
  obtain rfl := T.unitL_unique a ψ
  rw [σ.split_fuse, if_pos rfl, ν.split_unitL, Category.assoc, ← whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The fusion with the vacuum on the left is the left unitor. -/
theorem fuse_unitR (a : M) :
    σ.fuse (T.unitR a) = ν.iso.hom ▷ S a ≫ (λ_ (S a)).hom := by
  refine σ.hom_ext fun c ψ => ?_
  obtain rfl := T.vacuum_left a c ψ
  obtain rfl := T.unitR_unique a ψ
  rw [σ.split_fuse, if_pos rfl, ν.split_unitR, Category.assoc, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- The cup of a pair created from the vacuum. -/
def pairCup {a a' : M} (p : T.V a a' T.one) : 𝟙_ C ⟶ S a ⊗ S a' :=
  ν.iso.inv ≫ σ.split a a' T.one p

/-- The cap of a pair annihilated into the vacuum. -/
def pairCap {a a' : M} (q : T.V a' a T.one) : S a' ⊗ S a ⟶ 𝟙_ C :=
  σ.fuse q ≫ ν.iso.hom

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A pair that is created and annihilated is nothing. -/
theorem pairCup_pairCap {a a' : M} (p : T.V a a' T.one) :
    ν.pairCup p ≫ ν.pairCap p = 𝟙 (𝟙_ C) := by
  simp only [pairCup, pairCap, Category.assoc]
  rw [← Category.assoc (σ.split a a' T.one p), σ.split_fuse, if_pos rfl, Category.id_comp,
    Iso.inv_hom_id]

omit [MonoidalLinear ℂ C] in
/-- The zigzag of a label. -/
theorem zigzag_right {a a' : M} (p : T.V a a' T.one) (q : T.V a' a T.one) :
    (λ_ (S a)).inv ≫ ν.pairCup p ▷ S a ≫ (α_ _ _ _).hom ≫ S a ◁ ν.pairCap q ≫
        (ρ_ (S a)).hom =
      T.F a a' a a ⟨T.one, p, T.unitR a⟩ ⟨T.one, T.unitL a, q⟩ • 𝟙 (S a) := by
  simp only [pairCup, pairCap, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [← Category.assoc (λ_ (S a)).inv, ← ν.split_unitR, ← ν.fuse_unitL,
    ← Category.assoc (σ.split a a' T.one p ▷ S a), ← Category.assoc (σ.split T.one a a _),
    σ.assoc a a' a a ⟨T.one, p, T.unitR a⟩, Preadditive.sum_comp,
    Fintype.sum_eq_single ⟨T.one, T.unitL a, q⟩]
  · rw [Linear.smul_comp, Category.assoc, ← whiskerLeft_comp_assoc, σ.split_fuse, if_pos rfl,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, σ.split_fuse, if_pos rfl]
  · rintro ⟨f, h, i⟩ hne
    rw [Linear.smul_comp, Category.assoc, ← whiskerLeft_comp_assoc]
    by_cases hf : f = T.one
    · subst hf
      obtain rfl := T.unitL_unique a h
      rw [σ.split_fuse, if_neg (fun he => hne (by simp only at he; rw [he])),
        MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero, smul_zero]
    · rw [σ.hom_eq_zero hf (σ.split a' a f i ≫ σ.fuse q), MonoidalPreadditive.whiskerLeft_zero,
        zero_comp, comp_zero, smul_zero]

omit [MonoidalLinear ℂ C] in
/-- The zigzag of its antiparticle with the same pair. -/
theorem zigzag_left {a a' : M} (p : T.V a a' T.one) (q : T.V a' a T.one) :
    (ρ_ (S a')).inv ≫ S a' ◁ ν.pairCup p ≫ (α_ _ _ _).inv ≫ ν.pairCap q ▷ S a' ≫
        (λ_ (S a')).hom =
      T.F a a' a a ⟨T.one, p, T.unitR a⟩ ⟨T.one, T.unitL a, q⟩ • 𝟙 (S a') := by
  simp only [pairCup, pairCap, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [← Category.assoc (ρ_ (S a')).inv, ← ν.split_unitL, ← ν.fuse_unitR,
    ← Category.assoc (σ.split a' T.one a' _), σ.assoc_inv a' a a' a' ⟨T.one, T.unitL a', p⟩,
    Preadditive.sum_comp, Fintype.sum_eq_single ⟨T.one, q, T.unitR a'⟩]
  · rw [Linear.smul_comp, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, σ.split_fuse, if_pos rfl, id_whiskerRight, Category.id_comp,
      σ.split_fuse, if_pos rfl, T.zigzag_star p q, star_star]
  · rintro ⟨f, h, i⟩ hne
    rw [Linear.smul_comp, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc]
    by_cases hf : f = T.one
    · subst hf
      obtain rfl := T.unitR_unique a' i
      rw [σ.split_fuse, if_neg (fun he => hne (by simp only at he; rw [he])),
        MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero, smul_zero]
    · rw [σ.hom_eq_zero hf (σ.split a' a f h ≫ σ.fuse q), MonoidalPreadditive.zero_whiskerRight,
        zero_comp, comp_zero, smul_zero]

/-- A pair is a duality, the cap divided by the amplitude of the zigzag. -/
@[instance_reducible]
def exactPairing {a a' : M} (p : T.V a a' T.one) (q : T.V a' a T.one) :
    ExactPairing (S a) (S a') where
  coevaluation' := ν.pairCup p
  evaluation' := (T.F a a' a a ⟨T.one, p, T.unitR a⟩ ⟨T.one, T.unitL a, q⟩)⁻¹ • ν.pairCap q
  coevaluation_evaluation' := by
    rw [← cancel_epi (ρ_ (S a')).inv, ← cancel_mono (λ_ (S a')).hom]
    simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, ν.zigzag_left p q, smul_smul,
      inv_mul_cancel₀ (T.zigzag_ne_zero p q), one_smul, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
  evaluation_coevaluation' := by
    rw [← cancel_epi (λ_ (S a)).inv, ← cancel_mono (ρ_ (S a)).hom]
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, ν.zigzag_right p q, smul_smul,
      inv_mul_cancel₀ (T.zigzag_ne_zero p q), one_smul, Iso.inv_hom_id, Iso.inv_hom_id_assoc]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The exchange carries the cap of a pair to that of the pair in the other order. -/
theorem braiding_pairCap {a a' : M} (p : T.V a a' T.one) (q : T.V a' a T.one) :
    (β_ (S a) (S a')).hom ≫ ν.pairCap q = B.R a a' T.one p q • ν.pairCap p := by
  simp only [pairCap]
  rw [← Category.assoc, ← Linear.smul_comp]
  congr 1
  refine σ.hom_ext fun c ψ => ?_
  rw [← Category.assoc, σ.braid, Preadditive.sum_comp, Linear.comp_smul]
  by_cases hc : c = T.one
  · subst hc
    have := T.subsingleton_V_one a a'
    have := T.subsingleton_V_one a' a
    rw [Fintype.sum_subsingleton _ q, Linear.smul_comp, Subsingleton.elim ψ p, σ.split_fuse,
      if_pos rfl, σ.split_fuse, if_pos rfl]
  · rw [σ.hom_eq_zero hc (σ.split a a' c ψ ≫ σ.fuse p), smul_zero]
    exact Finset.sum_eq_zero fun _ _ => by
      rw [Linear.smul_comp, σ.hom_eq_zero hc (σ.split a' a c _ ≫ σ.fuse q), smul_zero]

/-- The evaluation of the other side of a pair, twist and exchange before the cap, is the quantum
dimension times the cap of the pair in the other order. -/
theorem twist_braiding_evaluation {a a' : M} (p : T.V a a' T.one) (q : T.V a' a T.one) :
    θ.hom.app (S a) ▷ S a' ≫ (β_ (S a) (S a')).hom ≫
        ((T.F a a' a a ⟨T.one, p, T.unitR a⟩ ⟨T.one, T.unitL a, q⟩)⁻¹ • ν.pairCap q) =
      (T.qdim a : ℂ) • ν.pairCap p := by
  simp only [σ.twist, Functor.id_obj, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, ν.braiding_pairCap p q, smul_smul]
  congr 1
  have h := B.topologicalSpin_mul_R p q
  have h0 := T.zigzag_ne_zero p q
  field_simp
  linear_combination h

/-- The chosen right dual of a label is its antiparticle, with the cup and cap of a pair; the
evaluation of the other side is the quantum dimension times the cap of the other pair. -/
theorem exists_rightDual_iso [RightRigidCategory C] {a a' : M} (p : T.V a a' T.one)
    (q : T.V a' a T.one) :
    ∃ j : S a' ≅ (S a)ᘁ,
      η_ (S a) (S a)ᘁ = ν.pairCup p ≫ S a ◁ j.hom ∧
      ε_ (S a) (S a)ᘁ = j.inv ▷ S a ≫
        ((T.F a a' a a ⟨T.one, p, T.unitR a⟩ ⟨T.one, T.unitL a, q⟩)⁻¹ • ν.pairCap q) ∧
      θ.hom.app (S a) ▷ (S a)ᘁ ≫ (β_ (S a) (S a)ᘁ).hom ≫ ε_ (S a) (S a)ᘁ =
        S a ◁ j.inv ≫ ((T.qdim a : ℂ) • ν.pairCap p) := by
  let P₁ : ExactPairing (S a) (S a') := ν.exactPairing p q
  let P₂ : ExactPairing (S a) (S a)ᘁ := inferInstance
  have hη : @ExactPairing.coevaluation _ _ _ (S a) (S a') P₁ ≫
      S a ◁ (rightDualIso P₁ P₂).hom = η_ (S a) (S a)ᘁ := by
    have h := @coevaluation_comp_rightAdjointMate C _ _ (S a) (S a) ⟨(S a)ᘁ⟩ ⟨S a'⟩ (𝟙 _)
    simp only [id_whiskerRight, Category.comp_id] at h
    exact h
  have hε : (rightDualIso P₁ P₂).inv ▷ S a ≫
      @ExactPairing.evaluation _ _ _ (S a) (S a') P₁ = ε_ (S a) (S a)ᘁ := by
    have h := @rightAdjointMate_comp_evaluation C _ _ (S a) (S a) ⟨S a'⟩ ⟨(S a)ᘁ⟩ (𝟙 _)
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
    exact h
  refine ⟨rightDualIso P₁ P₂, hη.symm, hε.symm, ?_⟩
  rw [← hε, ← BraidedCategory.braiding_naturality_right_assoc (S a)]
  erw [← whisker_exchange_assoc]
  exact congrArg (S a ◁ _ ≫ ·) (ν.twist_braiding_evaluation p q)

end Vacuum

end LatticeConjectures.Skein.Splittings
