/-
Orientations from signs of classes of operators which gauge transformations carry along.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Coherent

/-!
# Signs at fields from signs of classes

The linearised equation at a field which tends to given limits at the ends of a manifold belongs to
a class of operators.  Let signs for these classes be given which gauge transformations carry along.
If each field is carried to one with such limits, the signs of the classes give an orientation of
the linearised equations at all fields.  It is compatible with glueing if the signs are.

## Main definitions

* `FurtherProofs.InstantonKnot.AreGaugeSigns`: signs which gauge transformations carry along.
* `FurtherProofs.InstantonKnot.BelongsTo`: fields which are carried to fields with limits.
* `FurtherProofs.InstantonKnot.AreGaugeSigns.orientation`: the orientation.

## Main results

* `FurtherProofs.InstantonKnot.AreGaugeSigns.gaugeSign_eq`: the signs do not depend on the gauge
  transformation.
* `FurtherProofs.InstantonKnot.AreGaugeSigns.sign_smul`: gauge transformations carry the
  orientation along.
* `FurtherProofs.InstantonKnot.OrientsMoving.exists_nhds_isGlued`: the orientation is compatible
  with **glueing**.
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Γ X 𝓛 Z E F : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The operators `A y` belong to the classes `𝒟 y`, and the orientation `o` is given by the signs
`σ y` of these classes. -/
structure Orientation.IsGivenBy {Y : Type*} [TopologicalSpace Y] {A : Y → E →L[ℝ] F}
    (o : Orientation A) (𝒟 : Y → Set (E →L[ℝ] F)) (σ : Y → BorderFunction E F) : Prop where
  mem (y : Y) : A y ∈ 𝒟 y
  sign_eq {y : Y} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} : corner S = A y →
    S.IsInvertible → o.sign y S = σ y S

section Glued

variable {E₁ F₁ E₂ F₂ ι : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {D : Z → E →L[ℝ] F}
  {𝒟 : Z → Set (E →L[ℝ] F)} {σ : Z → BorderFunction E F} {𝒟₁ : Z → Set (E₁ →L[ℝ] F₁)}
  {σ₁ : Z → BorderFunction E₁ F₁} {𝒟₂ : Z → Set (E₂ →L[ℝ] F₂)} {σ₂ : Z → BorderFunction E₂ F₂}
  {χ : ℤ} [CompleteSpace E] [CompleteSpace F]

/-- **Orientations which are given by signs that multiply** are compatible with glueing, locally
uniformly in the parameter. -/
theorem OrientsMoving.exists_nhds_isGlued (h : OrientsMoving D 𝒟 σ)
    (hP : ∀ z, IsGlueing l P (𝒟 z) (𝒟₁ z) (𝒟₂ z))
    (hχ : ∀ z, Multiplies l P χ (𝒟 z) (σ z) (𝒟₁ z) (σ₁ z) (𝒟₂ z) (σ₂ z)) (z₀ : Z) :
    ∃ V ∈ 𝓝 z₀, ∀ {Y Y₁ Y₂ : Type*} [TopologicalSpace Y] [TopologicalSpace Y₁]
      [TopologicalSpace Y₂] {A : Y → E →L[ℝ] F} {A₁ : Y₁ → E₁ →L[ℝ] F₁} {A₂ : Y₂ → E₂ →L[ℝ] F₂}
      {o : Orientation A} {o₁ : Orientation A₁} {o₂ : Orientation A₂} {f : Y → Z}
      {g : Y₁ → Y₂ → Z}, (∀ y, f y ∈ V) → (∀ y₁ y₂, g y₁ y₂ ∈ V) →
      o.IsGivenBy (fun y => 𝒟 (f y)) (fun y => σ (f y)) →
      (∀ y₂, o₁.IsGivenBy (fun y₁ => 𝒟₁ (g y₁ y₂)) fun y₁ => σ₁ (g y₁ y₂)) →
      (∀ y₁, o₂.IsGivenBy (fun y₂ => 𝒟₂ (g y₁ y₂)) fun y₂ => σ₂ (g y₁ y₂)) →
        Orientation.IsGlued l P (fun _ _ _ => χ) (fun _ => o) o₁ o₂ := by
  obtain ⟨V, hV, h1⟩ := h.exists_nhds_glued hP hχ z₀
  refine ⟨V, hV, fun {_ _ _ _ _ _ A _ _ o _ _ f g} hf hg ho ho₁ ho₂ y₁ y₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂
    i₁ i₂ => ?_⟩
  obtain ⟨ε, hε, h2⟩ := h1 _ (hg y₁ y₂) (hS₁ ▸ (ho₁ y₂).mem y₁) (hS₂ ▸ (ho₂ y₁).mem y₂) i₁ i₂
  obtain ⟨ε', hε', h3⟩ :=
    (hP z₀).isExhausting.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  refine ⟨min ε ε', lt_min hε hε', ?_⟩
  filter_upwards [h2, h3] with i h2 h3 y hy
  rw [← hS₁, ← hS₂] at hy
  rw [ho.sign_eq (Pieces.corner_glued ..) (h3 _ (by
      rw [corner_together]
      exact hy.mono (min_le_right _ _))), h2 _ (hf y) _ (ho.mem y) (hy.mono (min_le_left _ _)),
    (ho₁ y₂).sign_eq hS₁ i₁, (ho₂ y₁).sign_eq hS₂ i₂, mul_assoc]

end Glued

/-- The signs `σ s z` orient the classes `𝒟 s z` of operators, which belong to the fields in `K s`
and move along with the operators `D z`.  The group `Γ` of gauge transformations carries the signs
along. -/
structure AreGaugeSigns (a : Γ →* E ≃L[ℝ] E) (b : Γ →* F ≃L[ℝ] F) (K : 𝓛 → Set X)
    (D : Z → E →L[ℝ] F) (𝒟 : 𝓛 → Z → Set (E →L[ℝ] F)) (σ : 𝓛 → Z → BorderFunction E F) : Prop where
  orientsMoving (s : 𝓛) : OrientsMoving D (𝒟 s) (σ s)
  carriesSigns {s t : 𝓛} {x : X} (g : Γ) (z : Z) : x ∈ K s → g • x ∈ K t →
    CarriesSigns (𝒟 s z) (σ s z) (𝒟 t z) (σ t z) (a g) (b g)

variable (a : Γ →* E ≃L[ℝ] E) (b : Γ →* F ≃L[ℝ] F) (K : 𝓛 → Set X) {D : Z → E →L[ℝ] F}
  {𝒟 : 𝓛 → Z → Set (E →L[ℝ] F)} (σ : 𝓛 → Z → BorderFunction E F)

open Classical in
/-- The sign of an operator at the field `x`: a gauge transformation leads to a field with
limits. -/
def gaugeSign (x : X) (z : Z) {p q : ℕ} (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) : ℤ :=
  if h : ∃ y : Γ × 𝓛, y.1 • x ∈ K y.2 then
    σ h.choose.2 z (carried (a h.choose.1) (b h.choose.1) S) else 0

/-- The operator `A y` at the field `u y` belongs to the classes with the parameter `f y` after a
gauge transformation. -/
structure BelongsTo (𝒟 : 𝓛 → Z → Set (E →L[ℝ] F)) {Y : Type*} [TopologicalSpace Y]
    (A : Y → E →L[ℝ] F) (u : Y → X) (f : Y → Z) : Prop where
  continuous : Continuous f
  exists_smul_mem (y : Y) : ∃ (g : Γ) (s : 𝓛), g • u y ∈ K s
  mem {y : Y} {g : Γ} {s : 𝓛} : g • u y ∈ K s →
    (b g).toContinuousLinearMap ∘L A y ∘L (a g).symm.toContinuousLinearMap ∈ 𝒟 s (f y)
  eventually_smul_mem {y : Y} {g : Γ} {s : 𝓛} : g • u y ∈ K s → ∀ᶠ y' in 𝓝 y, g • u y' ∈ K s

variable {a b K σ}

private theorem carried_mul (g h : Γ) {p q : ℕ} (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) :
    carried (a (g * h)) (b (g * h)) S = carried (a g) (b g) (carried (a h) (b h) S) := by
  rw [map_mul, map_mul]
  rfl

namespace AreGaugeSigns

variable (h : AreGaugeSigns a b K D 𝒟 σ)
include h

/-- **The sign does not depend on the gauge transformation.** -/
theorem gaugeSign_eq {x : X} {g : Γ} {s : 𝓛} {z : Z} {p q : ℕ}
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hg : g • x ∈ K s)
    (hS : corner (carried (a g) (b g) S) ∈ 𝒟 s z) (hi : S.IsInvertible) :
    gaugeSign a b K σ x z S = σ s z (carried (a g) (b g) S) := by
  have h1 : ∃ y : Γ × 𝓛, y.1 • x ∈ K y.2 := ⟨(g, s), hg⟩
  rw [gaugeSign, dif_pos h1]
  have h2 := h1.choose_spec
  generalize h1.choose = y at h2 ⊢
  rw [← inv_mul_cancel_right y.1 g, mul_smul] at h2
  rw [← (h.carriesSigns _ z hg h2).sign_eq hS (isInvertible_carried hi), ← carried_mul,
    inv_mul_cancel_right]

variable {Y : Type*} [TopologicalSpace Y] {A : Y → E →L[ℝ] F} {u : Y → X} {f : Y → Z}
  [CompleteSpace E] [CompleteSpace F]

/-- **The orientation** which is given by the signs of the classes. -/
def orientation (hA : BelongsTo a b K 𝒟 A u f) : Orientation A where
  sign y _ _ S := gaugeSign a b K σ (u y) (f y) S
  sign_eq_one_or {y p q S} hS hi := by
    obtain ⟨g, s, hg⟩ := hA.exists_smul_mem y
    have h1 : corner (carried (a g) (b g) S) ∈ 𝒟 s (f y) := by
      rw [corner_carried, hS]
      exact hA.mem hg
    rw [h.gaugeSign_eq hg h1 hi]
    exact mul_self_eq_one_iff.1
      (((h.orientsMoving s).orients (f y)).mul_self h1 (isInvertible_carried hi))
  sign_eq_mul_relSign {y p q p' q' S S'} hS hS' hi hi' := by
    obtain ⟨g, s, hg⟩ := hA.exists_smul_mem y
    have h1 : corner (carried (a g) (b g) S) ∈ 𝒟 s (f y) := by
      rw [corner_carried, hS]
      exact hA.mem hg
    have h2 : corner (carried (a g) (b g) S') ∈ 𝒟 s (f y) := by
      rw [corner_carried, hS']
      exact hA.mem hg
    rw [h.gaugeSign_eq hg h1 hi, h.gaugeSign_eq hg h2 hi',
      ((h.orientsMoving s).orients (f y)).eq_mul_sign h1 h2 (isInvertible_carried hi)
        (isInvertible_carried hi')]
    congr 1
    refine sign_comp_prodMap hi hi' ?_ ⟨(a g).symm, rfl⟩ ⟨b g, rfl⟩
    rw [hS, hS', sub_self]
    exact zero_mem _
  eventually_sign_eq {y p q S} hS hi := by
    obtain ⟨g, s, hg⟩ := hA.exists_smul_mem y
    have h1 {y' : Y} {S' : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS' : corner S' = A y')
        (hg' : g • u y' ∈ K s) : corner (carried (a g) (b g) S') ∈ 𝒟 s (f y') := by
      rw [corner_carried, hS']
      exact hA.mem hg'
    obtain ⟨V, hV, h2⟩ := (h.orientsMoving s).exists_nhds (f y)
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      (isInvertible_carried (a := a g) (b := b g) hi).eventually_nhds
    have h3 : Continuous fun S' : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ) =>
        carried (a g) (b g) S' :=
      continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
    have h4 := h3.continuousAt.eventually (Metric.ball_mem_nhds (carried (a g) (b g) S) hr)
    have h5 := (hA.continuous.continuousAt.eventually hV).and (hA.eventually_smul_mem hg)
    filter_upwards [(h4.and hi.eventually_nhds).prod_inr_nhds y, h5.prod_inl_nhds S]
      with x ⟨hx, hi'⟩ ⟨hx', hg'⟩ hc
    rw [h.gaugeSign_eq hg' (h1 hc hg') hi', h.gaugeSign_eq hg (h1 hS hg) hi]
    exact (h2 _ (mem_of_mem_nhds hV) _ hx' (h1 hS hg) (h1 hc hg') fun R hR =>
      hb R ((convex_ball _ r).segment_subset (Metric.mem_ball_self hr) hx hR)).symm

/-- **Gauge transformations carry the orientation along.** -/
theorem sign_smul (hA : BelongsTo a b K 𝒟 A u f) {y y' : Y} {g : Γ} (hu : u y' = g • u y)
    (hf : f y' = f y) {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S = A y)
    (hi : S.IsInvertible) :
    (h.orientation hA).sign y' (carried (a g) (b g) S) = (h.orientation hA).sign y S := by
  obtain ⟨k, s, hk⟩ := hA.exists_smul_mem y'
  have h1 : (k * g) • u y ∈ K s := by rwa [mul_smul, ← hu]
  have h2 : corner (carried (a (k * g)) (b (k * g)) S) ∈ 𝒟 s (f y) := by
    rw [corner_carried, hS]
    exact hA.mem h1
  refine Eq.trans ?_ (h.gaugeSign_eq h1 h2 hi).symm
  rw [carried_mul, ← hf] at h2 ⊢
  exact h.gaugeSign_eq hk h2 (isInvertible_carried hi)

/-- The signs at fields with limits. -/
theorem isGivenBy {s : 𝓛} (hA : BelongsTo a b K 𝒟 A u f) {Y' : Type*} [TopologicalSpace Y']
    {e : Y' → Y} (he : Continuous e) (hs : ∀ y, u (e y) ∈ K s) :
    ((h.orientation hA).comap he).IsGivenBy (fun y => 𝒟 s (f (e y))) fun y => σ s (f (e y)) := by
  have h1 (y : Y') : (1 : Γ) • u (e y) ∈ K s := (one_smul Γ (u (e y))).symm ▸ hs y
  have h2 {p q : ℕ} (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) : carried (a 1) (b 1) S = S := by
    rw [map_one, map_one]
    rfl
  have h3 (y : Y') : A (e y) ∈ 𝒟 s (f (e y)) := by
    have h4 := hA.mem (h1 y)
    rw [map_one, map_one] at h4
    exact h4
  refine ⟨h3, fun {y p q S} hS hi => ?_⟩
  exact (h.gaugeSign_eq (h1 y) ((h2 S).symm ▸ hS ▸ h3 y) hi).trans
    (congrArg (fun S => σ s _ S) (h2 S))

end AreGaugeSigns

end FurtherProofs.InstantonKnot
