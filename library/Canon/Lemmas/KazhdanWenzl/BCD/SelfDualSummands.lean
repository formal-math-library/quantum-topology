/-
The summands of the square of a self-dual object in a braided category are self-dual.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.EigenvaluesDistinct
import Canon.Lemmas.KazhdanWenzl.BCD.SelfDualCrossing

/-!
# The summands of a tensor square with three summands are self-dual

Let `X ⊗ X` be the sum of the unit object and two other simple objects `A`, `B` in a semisimple
braided category. Then `A` and `B` are dual to themselves: a duality between `A` and `B` makes
the half turn exchange the two idempotents, so the braiding has the same eigenvalue `a` on both,
and then the two ways to pass a strand across the idempotent of `A` show that the half turn fixes
it.

* `TubaWenzl.EigenDecomposition.crossing_slide`: what passing a strand across an idempotent says.
* `TubaWenzl.EigenDecomposition.crossing_forms_of_eq`: the crossing when the eigenvalues agree.
* `TubaWenzl.EigenDecomposition.false_of_half_turn`: the half turn does not kill a summand.
* `TubaWenzl.HasThreeSummandSquare.finrank_unit_left_self`: the summands are self-dual.
-/

namespace TubaWenzl

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module KazhdanWenzl.SelfDual

universe w v u

section Turn

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {X : C} [ExactPairing X X]

/-- The half turn of `g` followed by `f` vanishes when `f ⊗ g` does on the nested coevaluations. -/
theorem rot_rot_cupcap_comp {f g : X ⊗ X ⟶ X ⊗ X}
    (hz : ∀ φ : 𝟙_ C ⟶ (X ⊗ X) ⊗ (X ⊗ X), φ ≫ (f ⊗ₘ g) = 0) :
    rot (rot g (cupcap X)) (cupcap X) ≫ f = 0 := by
  let φ : 𝟙_ C ⟶ (X ⊗ X) ⊗ (X ⊗ X) := 𝟙 _ ⊗≫ η_ X X ⊗≫ X ◁ η_ X X ▷ X ⊗≫ 𝟙 _
  let E : (X ⊗ X) ⊗ (X ⊗ X) ⟶ 𝟙_ C := 𝟙 _ ⊗≫ X ◁ ε_ X X ▷ X ⊗≫ ε_ X X ⊗≫ 𝟙 _
  calc rot (rot g (cupcap X)) (cupcap X) ≫ f
      = 𝟙 _ ⊗≫ φ ▷ (X ⊗ X) ⊗≫ ((X ⊗ X) ◁ g) ▷ (X ⊗ X) ⊗≫
          ((X ⊗ X) ◁ E ≫ f ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        simp only [rot, bend, unbend_cupcap, φ, E]
        monoidal
    _ = 𝟙 _ ⊗≫ φ ▷ (X ⊗ X) ⊗≫ ((X ⊗ X) ◁ g) ▷ (X ⊗ X) ⊗≫
          (f ▷ ((X ⊗ X) ⊗ (X ⊗ X)) ≫ (X ⊗ X) ◁ E) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (φ ≫ (X ⊗ X) ◁ g ≫ f ▷ (X ⊗ X)) ▷ (X ⊗ X) ⊗≫ (X ⊗ X) ◁ E ⊗≫ 𝟙 _ := by
        monoidal
    _ = 0 := by
        rw [← tensorHom_def' f g, hz φ]
        simp [monoidalComp]

variable [BraidedCategory C]

omit [Preadditive C] [MonoidalPreadditive C] [ExactPairing X X] in
/-- An endomorphism of two strands passes a third strand. -/
theorem onFirst_braidings (g : X ⊗ X ⟶ X ⊗ X) :
    onFirst g ≫ onLast (β_ X X).hom ≫ onFirst (β_ X X).hom =
      (onLast (β_ X X).hom ≫ onFirst (β_ X X).hom) ≫ onLast g := by
  have h := BraidedCategory.braiding_naturality_left g X
  rw [BraidedCategory.braiding_tensor_left_hom] at h
  simp only [onFirst, onLast, Category.assoc] at h ⊢
  rw [← cancel_mono (α_ X X X).hom]
  simp [h]

omit [Preadditive C] [MonoidalPreadditive C] [ExactPairing X X] in
/-- An endomorphism of two strands passes a third strand from below. -/
theorem onFirst_braidings_inv (g : X ⊗ X ⟶ X ⊗ X) :
    onFirst g ≫ onLast (β_ X X).inv ≫ onFirst (β_ X X).inv =
      (onLast (β_ X X).inv ≫ onFirst (β_ X X).inv) ≫ onLast g := by
  have h := BraidedCategory.braiding_naturality_right X g
  rw [BraidedCategory.braiding_tensor_right_hom] at h
  have h' : onLast g ≫ onFirst (β_ X X).hom ≫ onLast (β_ X X).hom =
      (onFirst (β_ X X).hom ≫ onLast (β_ X X).hom) ≫ onFirst g := by
    simp only [onFirst, onLast, Category.assoc] at h ⊢
    rw [h]
    simp
  simp only [Category.assoc] at h'
  have e₁ : ∀ {T : C} (f : (X ⊗ X) ⊗ X ⟶ T), onLast (β_ X X).inv ≫ onFirst (β_ X X).inv ≫
      onFirst (β_ X X).hom ≫ onLast (β_ X X).hom ≫ f = f := fun f => by simp [onFirst, onLast]
  have e₂ : onFirst (β_ X X).hom ≫ onLast (β_ X X).hom ≫ onLast (β_ X X).inv ≫
      onFirst (β_ X X).inv = 𝟙 _ := by simp [onFirst, onLast]
  conv_lhs => rw [← e₁ (onFirst g ≫ _)]
  rw [← reassoc_of% h', e₂, Category.comp_id, Category.assoc]

end Turn

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

namespace EigenDecomposition

variable [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} [ExactPairing X X] {a b l d : k}
  {P Q : X ⊗ X ⟶ X ⊗ X} (h : EigenDecomposition X a b l d P Q)
include h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The coevaluation followed by the first idempotent is zero. -/
theorem coev_left : η_ X X ≫ P = 0 := by
  rw [← inv_smul_smul₀ h.d_ne (η_ X X ≫ P), ← Linear.smul_comp, ← h.coev_cupcap, Category.assoc,
    h.cupcap_left, comp_zero, smul_zero]

/-- A crossing `u = x + β (ε ≫ η)` with value `y` on the coevaluation that passes a strand
across any endomorphism of two strands gives the quarter turn of the idempotent of a summand. -/
theorem crossing_slide {u : X ⊗ X ⟶ X ⊗ X} {x β y κ : k}
    (hu : u = x • 𝟙 _ + β • cupcap X) (hy : η_ X X ≫ u = y • η_ X X)
    (hκ : rot (cupcap X) P = κ • 𝟙 _)
    (hn : onFirst P ≫ onLast u ≫ onFirst u = (onLast u ≫ onFirst u) ≫ onLast P) :
    (x * x) • P + (β * κ) • u = (y * β) • rot P (cupcap X) := by
  have hP : P ≫ u = x • P := by
    rw [hu, Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul, Category.comp_id,
      h.left_cupcap, smul_zero, add_zero]
  have hcap : capLast X ≫ onLast u = y • capLast X := by
    simp only [capLast, onLast, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, hy, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul]
  have e1 : unbend (rot u P ≫ u) = capLast X ≫ onFirst P ≫ onLast u ≫ onFirst u := by
    have e : unbend (rot u P ≫ u) = unbend (rot u P) ≫ onFirst u := by
      simp [unbend, onFirst]
    rw [e, rot, unbend_bend]
    simp [capLast, onFirst, onLast, unbend]
  have e2 : rot u P ≫ u = y • rot P u := by
    rw [← bend_unbend (rot u P ≫ u), e1, hn]
    simp only [Category.assoc, reassoc_of% hcap, Linear.smul_comp]
    simp [rot, bend, unbend, capLast, onFirst, onLast, MonoidalLinear.smul_whiskerRight]
  have e3 : rot u P = x • P + (β * κ) • 𝟙 _ := by
    rw [hu, ← rotₗ_apply k, map_add, map_smul, map_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, rotₗ_apply, rot_id, hκ, smul_smul]
  have e4 : rot P u = β • rot P (cupcap X) := by
    rw [hu, ← rotₗ_apply k, map_add, map_smul, map_smul, rotₗ_apply, rotₗ_apply,
      rot_id_right (g := P) (l := (0 : k)) (by rw [h.coev_left, zero_smul]), zero_smul, smul_zero,
      zero_add]
  rw [e3, e4, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp, Category.id_comp, hP,
    smul_smul, smul_smul] at e2
  exact e2

/-- When the eigenvalues agree, the crossing and its inverse are combinations of the identity
and the cup-cap, and the eigenvalue determines the two other scalars. -/
theorem crossing_forms_of_eq (hab : a = b) :
    (β_ X X).hom = a • 𝟙 _ + a⁻¹ • cupcap X ∧ (β_ X X).inv = a⁻¹ • 𝟙 _ + a • cupcap X ∧
      l = -(a ^ 3)⁻¹ ∧ d = -(a ^ 2)⁻¹ - a ^ 2 := by
  subst hab
  have ha := h.left_ne_zero
  have hl := h.unit_ne_zero
  have hd := h.d_ne
  have hinj : Function.Injective fun z : k => z • P := smul_left_injective k h.left_ne
  have hinjQ : Function.Injective fun z : k => z • Q := smul_left_injective k h.right_ne
  have hinjE : Function.Injective fun z : k => z • cupcap X :=
    smul_left_injective k h.cupcap_ne
  obtain ⟨β, hβ⟩ : ∃ β, β = (l - a) / d := ⟨_, rfl⟩
  have hc : (β_ X X).hom = a • 𝟙 _ + β • cupcap X := by
    rw [hβ, ← h.sum, h.braiding]
    match_scalars <;> field_simp
    ring
  have hrel : (a * l) • 𝟙 (X ⊗ X) + β • (β_ X X).inv = cupcap X := by
    have h0 := rot_braiding_braiding (X := X)
    rw [← rotₗ_apply k] at h0
    conv_lhs at h0 => arg 2; rw [hc]
    rw [map_add, map_smul, map_smul, rotₗ_apply, rotₗ_apply, rot_id_right h.coev_braiding,
      rot_braiding_cupcap, smul_smul] at h0
    exact h0
  have q1 : a * l + β * a⁻¹ = 0 := hinj (by
    have h0 := congrArg (· ≫ P) hrel
    simp only [Preadditive.add_comp, Linear.smul_comp, Category.id_comp, h.braiding_inv_left,
      h.cupcap_left, smul_smul, ← add_smul] at h0
    simpa using h0)
  have q2 : a * l + β * l⁻¹ = d := hinjE (by
    have h0 := congrArg (· ≫ cupcap X) hrel
    simp only [Preadditive.add_comp, Linear.smul_comp, Category.id_comp, h.braiding_inv_cupcap,
      h.cupcap_cupcap, smul_smul, ← add_smul] at h0
    exact h0)
  have hβ' : β * d = l - a := by rw [hβ, div_mul_cancel₀ _ hd]
  have hbl : β = -(a ^ 2 * l) := by
    field_simp at q1
    linear_combination q1
  have hcube : a ^ 3 * l = -1 := by
    have h0 : (a ^ 3 * l + 1) * (a - l) = 0 := by
      rw [← q2] at hβ'
      field_simp at hβ'
      rw [hbl] at hβ'
      apply mul_right_cancel₀ hl
      linear_combination hβ'
    rcases mul_eq_zero.1 h0 with h0 | h0
    · linear_combination h0
    · rw [sub_eq_zero.1 h0, sub_self, zero_div] at hβ
      have : a ^ 2 * l = 0 := by linear_combination hbl - hβ
      exact absurd this (mul_ne_zero (pow_ne_zero 2 ha) hl)
  have hl' : l = -(a ^ 3)⁻¹ := by
    field_simp
    linear_combination hcube
  have hβa : β = a⁻¹ := by
    rw [hbl, hl']
    field_simp
  have hd' : d = -(a ^ 2)⁻¹ - a ^ 2 := by
    rw [← q2, hβa, hl']
    field_simp
    ring
  have hci : (β_ X X).inv = a⁻¹ • 𝟙 _ + a • cupcap X := by
    refine h.hom_ext ?_ ?_ ?_ <;>
      simp only [Preadditive.add_comp, Linear.smul_comp, Category.id_comp, h.braiding_inv_left,
        h.swap.braiding_inv_left, h.cupcap_left, h.swap.cupcap_left, h.braiding_inv_cupcap,
        h.cupcap_cupcap, smul_zero, add_zero, smul_smul, ← add_smul]
    congr 1
    rw [hl', hd']
    field_simp
    ring
  exact ⟨hβa ▸ hc, hci, hl', hd'⟩

/-- When the eigenvalues agree the half turn fixes the idempotent of a summand, so it does not
kill it. -/
theorem false_of_half_turn {κ : k} (hab : a = b) (hκ : rot (cupcap X) P = κ • 𝟙 _)
    (hR : rot (rot P (cupcap X)) (cupcap X) ≫ P = 0) : False := by
  obtain ⟨hc, hci, hl', hd'⟩ := h.crossing_forms_of_eq hab
  subst hab
  have ha := h.left_ne_zero
  have hl := h.unit_ne_zero
  have hinj : Function.Injective fun z : k => z • P := smul_left_injective k h.left_ne
  have hinjQ : Function.Injective fun z : k => z • Q := smul_left_injective k h.right_ne
  have hcoev : η_ X X ≫ (β_ X X).inv = l⁻¹ • η_ X X := by
    calc η_ X X ≫ (β_ X X).inv = l⁻¹ • ((l • η_ X X) ≫ (β_ X X).inv) := by
          rw [Linear.smul_comp, inv_smul_smul₀ hl]
      _ = l⁻¹ • η_ X X := by rw [← h.coev_braiding, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
  have s1 := h.crossing_slide hc h.coev_braiding hκ (onFirst_braidings P)
  have s2 := h.crossing_slide hci hcoev hκ (onFirst_braidings_inv P)
  rw [hc, hl'] at s1
  rw [hci, hl'] at s2
  set F := rot P (cupcap X) with hFdef
  have hF : F = (-a ^ 6) • P + (-(a ^ 4 * κ)) • 𝟙 _ + (-(a ^ 2 * κ)) • cupcap X := by
    rw [← inv_smul_smul₀ (show -(a ^ 3)⁻¹ * a⁻¹ ≠ 0 by simp [ha]) F, ← s1]
    match_scalars <;> field_simp
  rw [hF] at s2
  have t1 := congrArg (· ≫ P) s2
  have t2 := congrArg (· ≫ Q) s2
  simp only [Preadditive.add_comp, Linear.smul_comp, Category.id_comp, h.left_idem,
    h.cupcap_left, h.left_right, h.swap.cupcap_left, smul_zero, add_zero, zero_add, smul_smul,
    smul_add, ← add_smul] at t1 t2
  have q3 := hinj t1
  have q4 := hinjQ t2
  have hRe : rot (rot P (cupcap X)) (cupcap X) =
      (-a ^ 6) • F + (-(a ^ 4 * κ)) • cupcap X + (-(a ^ 2 * κ)) • 𝟙 _ := by
    rw [← hFdef, ← rotₗ_apply k]
    conv_lhs => rw [hF]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, rotₗ_apply, rot_id,
      rot_cupcap_cupcap, ← hFdef]
  rw [hRe, hF] at hR
  simp only [Preadditive.add_comp, Linear.smul_comp, Category.id_comp, h.left_idem,
    h.cupcap_left, smul_zero, add_zero, smul_smul, smul_add, ← add_smul] at hR
  have q5 := (smul_eq_zero.1 hR).resolve_right h.left_ne
  field_simp at q3 q4 q5
  refine one_ne_zero (α := k) ?_
  apply mul_right_cancel₀ (pow_ne_zero 2 ha)
  grobner

end EigenDecomposition

namespace HasThreeSummandSquare

variable (k) [IsAlgClosed k] [IsTensor k C] [IsSemisimple C] {X A B : C}

/-- **The summands of the tensor square are self-dual**, in a braided category. -/
theorem finrank_unit_left_self (h : HasThreeSummandSquare X A B) :
    finrank k (𝟙_ C ⟶ A ⊗ A) = 1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hsum := h.finrank_unit_left k
  by_contra hne
  have h0 : finrank k (𝟙_ C ⟶ A ⊗ A) = 0 := by omega
  obtain ⟨hU, hA, hB⟩ := h.finrank_hom_summands k
  have sc : ∀ T : C, finrank k (T ⟶ X ⊗ X) = 1 →
      ∃ c : k, rSymbol k X X T = c • LinearMap.id := fun T hT => by
    obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 hT
    obtain ⟨c, hc⟩ := hspan (rSymbol k X X T v)
    refine ⟨c, LinearMap.ext fun w => ?_⟩
    obtain ⟨s, rfl⟩ := hspan w
    rw [map_smul, ← hc, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
  obtain ⟨a, ha⟩ := sc A hA
  obtain ⟨b, hb⟩ := sc B hB
  obtain ⟨l, hl⟩ := sc (𝟙_ C) hU
  obtain ⟨p⟩ := h.nonempty_exactPairing k
  obtain ⟨d, P, Q, hE, -, ⟨r, s, hrs⟩, -⟩ := h.exists_eigenDecomposition k ha hb hl
  have hfin := fun Z W : C => IsLocallyFinite.finite_hom (k := k) Z W
  have hz : ∀ φ : 𝟙_ C ⟶ (X ⊗ X) ⊗ (X ⊗ X), φ ≫ (P ⊗ₘ P) = 0 := fun φ => by
    have : Subsingleton (𝟙_ C ⟶ A ⊗ A) := Module.finrank_zero_iff.1 h0
    rw [← hrs, ← tensorHom_comp_tensorHom, ← Category.assoc,
      Subsingleton.elim (φ ≫ (r ⊗ₘ r)) 0, zero_comp]
  have hR := rot_rot_cupcap_comp hz
  have hab : a = b := by
    have hc : rot (rot (β_ X X).hom (cupcap X)) (cupcap X) = (β_ X X).hom := by
      rw [rot_braiding_cupcap, rot_braiding_inv_cupcap]
    have hQ : rot (rot Q (cupcap X)) (cupcap X) ≫ P = P := by
      have h1 : rot (rot (𝟙 (X ⊗ X)) (cupcap X)) (cupcap X) = 𝟙 _ := by
        rw [rot_id, rot_cupcap_cupcap]
      rw [← hE.sum] at h1
      simp only [← rotₗ_apply k, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply] at h1
      simp only [rotₗ_apply, rot_cupcap_cupcap, rot_id] at h1
      have h2 := congrArg (· ≫ P) h1
      rw [hE.sum] at h2
      simpa [hR, hE.cupcap_left] using h2
    rw [hE.braiding] at hc
    simp only [← rotₗ_apply k, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply] at hc
    simp only [rotₗ_apply, rot_cupcap_cupcap, rot_id] at hc
    have h2 := congrArg (· ≫ P) hc
    simp only [Preadditive.add_comp, Linear.smul_comp, hR, hQ, hE.cupcap_left, hE.left_idem,
      hE.right_left, smul_zero, zero_add, add_zero] at h2
    exact (smul_left_injective k hE.left_ne h2).symm
  have := h.simple
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨κ, hκ⟩ := endomorphism_simple_eq_smul_id k (contraction P)
  refine hE.false_of_half_turn hab (κ := κ) ?_ hR
  rw [rot_comp_coevaluation_evaluation, ← hκ, MonoidalLinear.smul_whiskerRight, id_whiskerRight]

end HasThreeSummandSquare

end TubaWenzl
