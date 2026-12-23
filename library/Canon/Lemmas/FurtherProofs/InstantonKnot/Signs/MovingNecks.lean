/-
Signs of moving classes of operators over longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Comparable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingNecks.Core

/-!
# Signs over longer and longer necks

On manifolds with longer and longer necks let operators move with a parameter, and let them split
into operators over the two halves, locally uniformly.  If the signs of glued operators are products
for one parameter, up to a sign for each manifold, they are so for all parameters of a connected
space, and locally uniformly.

## Main definition

* `FurtherProofs.InstantonKnot.MultipliesOver`: the signs of glued operators are products for all
  parameters in a set, uniformly.

## Main results

* `FurtherProofs.InstantonKnot.multipliesOver_of_pair`: one pair of operators is enough.
* `FurtherProofs.InstantonKnot.exists_multipliesOver`: **one parameter is enough**.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι Z : Type*} [TopologicalSpace Z] {l : Filter ι} {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] {E₁ F₁ E₂ F₂ E' F' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The signs `σ i z` of operators with parameters `z` in `U` which are glued are products of the
signs `σ₁` and `σ₂`, up to the order of the further unknowns and equations and up to the signs
`χ i`. -/
def MultipliesOver (l : Filter ι) (P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)) (χ : ι → ℤ)
    (U : Set Z) (D : ∀ i, Z → E i →L[ℝ] F i) (σ : ∀ i, Z → BorderFunction (E i) (F i))
    (D₁ : Z → E₁ →L[ℝ] F₁) (σ₁ : Z → BorderFunction E₁ F₁) (D₂ : Z → E₂ →L[ℝ] F₂)
    (σ₂ : Z → BorderFunction E₂ F₂) : Prop :=
  ∀ z ∈ U, ∀ ⦃p₁ q₁ p₂ q₂ : ℕ⦄ (S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ))
    (S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)), corner S₁ ∈ comparable (D₁ z) →
      corner S₂ ∈ comparable (D₂ z) → S₁.IsInvertible → S₂.IsInvertible → ∃ ε > 0, ∀ᶠ i in l,
        ∀ z' ∈ U, ∀ T ∈ comparable (D i z'), (P i).IsSplit T ((corner S₁).prodMap (corner S₂)) ε →
          σ i z' ((P i).glued T (together S₁ S₂)) =
            (-1) ^ (p₁ * (p₂ + q₂)) * (χ i * (σ₁ z S₁ * σ₂ z S₂))

omit [TopologicalSpace Z] in
theorem MultipliesOver.mono {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {χ : ι → ℤ}
    {U V : Set Z} {D : ∀ i, Z → E i →L[ℝ] F i} {σ : ∀ i, Z → BorderFunction (E i) (F i)}
    {D₁ : Z → E₁ →L[ℝ] F₁} {σ₁ : Z → BorderFunction E₁ F₁} {D₂ : Z → E₂ →L[ℝ] F₂}
    {σ₂ : Z → BorderFunction E₂ F₂} (h : MultipliesOver l P χ V D σ D₁ σ₁ D₂ σ₂) (hU : U ⊆ V) :
    MultipliesOver l P χ U D σ D₁ σ₁ D₂ σ₂ := fun z hz _ _ _ _ S₁ S₂ h₁ h₂ i₁ i₂ => by
  obtain ⟨ε, hε, e⟩ := h z (hU hz) S₁ S₂ h₁ h₂ i₁ i₂
  exact ⟨ε, hε, e.mono fun i hi z' hz' => hi z' (hU hz')⟩

/-- Glued operators depend continuously on the operator over the whole. -/
private theorem continuous_glued {X Y X' Y' U W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (P : Pieces X Y X' Y') (S : X' × U →L[ℝ] Y' × W) :
    Continuous fun T => P.glued T S := by
  have h : (fun T => P.glued T S) =
      fun T => P.glued 0 S + .inl ℝ Y W ∘L T ∘L .fst ℝ X U := by
    refine funext fun T => ContinuousLinearMap.ext fun x => Prod.ext ?_ (add_zero _).symm
    change T x.1 + P.glueF (S (0, x.2)).1 = 0 + P.glueF (S (0, x.2)).1 + T x.1
    rw [zero_add, add_comm]
  rw [h]
  exact continuous_const.add (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))

variable [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)] [CompleteSpace E₁] [CompleteSpace F₁]
  [CompleteSpace E₂] [CompleteSpace F₂]
  {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {D : ∀ i, Z → E i →L[ℝ] F i}
  {σ : ∀ i, Z → BorderFunction (E i) (F i)} {D₁ : Z → E₁ →L[ℝ] F₁} {σ₁ : Z → BorderFunction E₁ F₁}
  {D₂ : Z → E₂ →L[ℝ] F₂} {σ₂ : Z → BorderFunction E₂ F₂} {χ : ι → ℤ}
  (hP : IsExhausting l P) (h : ∀ i, OrientsMoving (D i) (fun z => comparable (D i z)) (σ i))
  (h₁ : OrientsMoving D₁ (fun z => comparable (D₁ z)) σ₁)
  (h₂ : OrientsMoving D₂ (fun z => comparable (D₂ z)) σ₂)
  (hs : ∀ z, IsSplitting (l ×ˢ 𝓝 z) (fun x => P x.1) (fun x => D x.1 x.2)
    ((D₁ z).prodMap (D₂ z)))
include hP h

omit [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] in
/-- **Signs do not jump**, uniformly in the length of the neck: they are constant along segments of
invertible operators. -/
private theorem exists_nhds_segment [LocallyConnectedSpace Z] {z₀ : Z} {p q : ℕ}
    {R : (E₁ × E₂) × (Fin p → ℝ) →L[ℝ] (F₁ × F₂) × (Fin q → ℝ)} (hR : R.IsInvertible)
    (hs : IsSplitting (l ×ˢ 𝓝 z₀) (fun x => P x.1) (fun x => D x.1 x.2) (corner R)) :
    ∃ U ∈ 𝓝 z₀, ∀ᶠ i in l, ∀ z ∈ U, ∀ z' ∈ U,
      (∀ {m n : ℕ} {S S' : E i × (Fin m → ℝ) →L[ℝ] F i × (Fin n → ℝ)},
        corner S ∈ comparable (D i z) → corner S' ∈ comparable (D i z') →
          (∀ B ∈ segment ℝ S S', B.IsInvertible) → σ i z S = σ i z' S') ∧
      σ i z ((P i).glued (D i z) R) = σ i z' ((P i).glued (D i z') R) := by
  obtain ⟨ε, hε, e⟩ := hP.exists_isInvertible_glued hR
  obtain ⟨a, ha, b, hb, hab⟩ := eventually_prod_iff.1 (hs ε hε)
  obtain ⟨U, hU, hUo, hz₀, hUc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    ‹LocallyConnectedSpace Z› z₀ _ hb
  refine ⟨U, hUo.mem_nhds hz₀, ?_⟩
  filter_upwards [ha, e] with i hi ei z hz z' hz'
  have := isPreconnected_iff_preconnectedSpace.1 hUc.isPreconnected
  have h3 {z : Z} (hz : z ∈ U) : (P i).IsSplit (D i z) (corner R) ε := hab hi (hU hz)
  have h4 (z : Z) : corner ((P i).glued (D i z) R) ∈ comparable (D i z) := by
    rw [Pieces.corner_glued]
    exact self_mem_comparable _
  have h5 : σ i z ((P i).glued (D i z) R) = σ i z' ((P i).glued (D i z') R) :=
    ((h i).comap continuous_subtype_val).eq_of_continuous (Z := U)
      (S := fun z => (P i).glued (D i z) R)
        ((continuous_glued (P i) R).comp ((h i).continuous.comp continuous_subtype_val))
          (fun z => h4 z) (fun z => ei _ (h3 z.2)) ⟨z, hz⟩ ⟨z', hz'⟩
  refine ⟨fun {m n S S'} hS hS' hB => ?_, h5⟩
  rw [((h i).orients z).eq_mul_sign (h4 z) hS (ei _ (h3 hz)) (hB _ (left_mem_segment ..)),
    ((h i).orients z').eq_mul_sign (h4 z') hS' (ei _ (h3 hz')) (hB _ (right_mem_segment ..)), h5,
    sign_eq_of_segment (fun B => isInvertible_of_mem_segment ei (h3 hz) (h3 hz')) hB
      (((h i).isOperatorClass z).sub_mem (h4 z) hS)
      (((h i).isOperatorClass z').sub_mem (h4 z') hS')]

omit h [TopologicalSpace Z] [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
  [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] in
/-- Operators which split exist in each class. -/
private theorem eventually_exists_isSplit {z : Z}
    (hs : IsSplitting l P (fun i => D i z) ((D₁ z).prodMap (D₂ z))) {T₁ : E₁ →L[ℝ] F₁}
    {T₂ : E₂ →L[ℝ] F₂} (h₁ : T₁ ∈ comparable (D₁ z)) (h₂ : T₂ ∈ comparable (D₂ z)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i in l, ∃ T ∈ comparable (D i z), (P i).IsSplit T (T₁.prodMap T₂) ε := by
  have hC := prodMap_mem_approximable (mem_comparable.1 h₁) (mem_comparable.1 h₂)
  have h3 : (D₁ z).prodMap (D₂ z) + (T₁ - D₁ z).prodMap (T₂ - D₂ z) = T₁.prodMap T₂ :=
    ContinuousLinearMap.ext fun x => Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
  filter_upwards [hs.add (hP.isSplitting_of_mem_approximable hC) ε hε] with i hi
  refine ⟨_, ?_, h3 ▸ hi⟩
  rw [mem_comparable, add_sub_cancel_left]
  exact comp_mem_approximable _ (mem_approximable_comp hC _)

include h₁ h₂

/-- **One pair of operators is enough** to see that the signs multiply for one parameter. -/
theorem multipliesOver_of_pair {z : Z} {p₁ q₁ p₂ q₂ : ℕ}
    {R₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {R₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} (m₁ : corner R₁ ∈ comparable (D₁ z))
    (m₂ : corner R₂ ∈ comparable (D₂ z)) (i₁ : R₁.IsInvertible) (i₂ : R₂.IsInvertible)
    (hχ : ∀ ε > 0, ∀ᶠ i in l, ∃ T ∈ comparable (D i z),
      (P i).IsSplit T ((corner R₁).prodMap (corner R₂)) ε ∧ σ i z ((P i).glued T (together R₁ R₂)) =
        (-1) ^ (p₁ * (p₂ + q₂)) * (χ i * (σ₁ z R₁ * σ₂ z R₂))) :
    MultipliesOver l P χ {z} D σ D₁ σ₁ D₂ σ₂ := by
  intro y hy n₁ k₁ n₂ k₂ S₁ S₂ hS₁ hS₂ j₁ j₂
  obtain rfl : y = z := hy
  have iR := isInvertible_together i₁ i₂
  have iS := isInvertible_together j₁ j₂
  have hd₁ := (h₁.isOperatorClass y).sub_mem m₁ hS₁
  have hd₂ := (h₂.isOperatorClass y).sub_mem m₂ hS₂
  obtain ⟨ε₂, hε₂, e₂⟩ := hP.exists_sign_glued_eq iR iS (by
    rw [corner_together, corner_together]
    exact prodMap_mem_approximable hd₁ hd₂)
  obtain ⟨ε₃, hε₃, e₃⟩ := hP.exists_isInvertible_glued iR
  obtain ⟨ε₄, hε₄, e₄⟩ := hP.exists_isInvertible_glued iS
  simp only [corner_together] at e₂ e₃ e₄
  refine ⟨min ε₂ ε₄, lt_min hε₂ hε₄, ?_⟩
  filter_upwards [e₂, e₃, e₄, hχ _ (lt_min hε₂ hε₃)] with i e₂ e₃ e₄ ⟨T', hT', t, e⟩ y' hy' T hT s
  obtain rfl : y' = y := hy'
  have hpar := (h₂.isOperatorClass y').modEq m₂ hS₂ i₂ j₂
  have g : (-1 : ℤ) ^ (p₁ * (p₂ + q₂)) * (-1) ^ ((p₁ + n₁) * (p₂ + q₂)) =
      (-1) ^ (n₁ * (n₂ + k₂)) := by
    rw [← pow_add, show p₁ * (p₂ + q₂) + (p₁ + n₁) * (p₂ + q₂) =
      n₁ * (p₂ + q₂) + 2 * (p₁ * (p₂ + q₂)) by ring]
    exact neg_one_pow_congr ((Nat.add_mul_mod_self_left _ _ _).trans (hpar.mul_left n₁))
  rw [((h i).orients y').eq_mul_sign (S := (P i).glued T' (together R₁ R₂))
    (by rwa [Pieces.corner_glued]) (by rwa [Pieces.corner_glued]) (e₃ _ (t.mono (min_le_right _ _)))
    (e₄ _ (s.mono (min_le_right _ _))), e, e₂ T' T (t.mono (min_le_left _ _))
      (s.mono (min_le_left _ _)) (((h i).isOperatorClass y').sub_mem hT' hT),
    sign_together i₁ j₁ i₂ j₂ hd₁ hd₂, (h₁.orients y').eq_mul_sign m₁ hS₁ i₁ j₁,
    (h₂.orients y').eq_mul_sign m₂ hS₂ i₂ j₂]
  linear_combination (χ i * σ₁ y' R₁ * σ₂ y' R₂ * sign R₁ S₁ * sign R₂ S₂) * g

include hs

/-- Signs which multiply for one parameter do so for near parameters, uniformly. -/
private theorem exists_nhds_multipliesOver [LocallyConnectedSpace Z] (z₀ : Z) :
    ∃ U ∈ 𝓝 z₀, ∀ y ∈ U, ∀ χ : ι → ℤ, MultipliesOver l P χ {y} D σ D₁ σ₁ D₂ σ₂ →
      MultipliesOver l P χ U D σ D₁ σ₁ D₂ σ₂ := by
  have hs' (y : Z) : IsSplitting l P (fun i => D i y) ((D₁ y).prodMap (D₂ y)) := fun ε hε =>
    (hs y ε hε).curry.mono fun _ hi => hi.self_of_nhds
  obtain ⟨p₁, q₁, R₁, hR₁, i₁⟩ := (h₁.isOperatorClass z₀).exists_corner_eq (self_mem_comparable _)
  obtain ⟨p₂, q₂, R₂, hR₂, i₂⟩ := (h₂.isOperatorClass z₀).exists_corner_eq (self_mem_comparable _)
  obtain ⟨V, hV, e⟩ := exists_nhds_segment hP h (isInvertible_together i₁ i₂) (z₀ := z₀) (by
    rw [corner_together, hR₁, hR₂]
    exact hs z₀)
  have a₁ := (tendsto_moved h₁.continuous z₀ R₁).eventually i₁.eventually_nhds
  have a₂ := (tendsto_moved h₂.continuous z₀ R₂).eventually i₂.eventually_nhds
  have c₁ (y : Z) : corner (moved D₁ z₀ y R₁) = D₁ y := by
    rw [corner_moved, hR₁, add_sub_cancel]
  have c₂ (y : Z) : corner (moved D₂ z₀ y R₂) = D₂ y := by
    rw [corner_moved, hR₂, add_sub_cancel]
  have m₁ (y : Z) : corner (moved D₁ z₀ y R₁) ∈ comparable (D₁ y) := c₁ y ▸ self_mem_comparable _
  have m₂ (y : Z) : corner (moved D₂ z₀ y R₂) ∈ comparable (D₂ y) := c₂ y ▸ self_mem_comparable _
  refine ⟨_, inter_mem hV ((a₁.and a₂).and ((h₁.eventually_eq (hR₁ ▸ self_mem_comparable _) i₁).and
    (h₂.eventually_eq (hR₂ ▸ self_mem_comparable _) i₂))), fun y₀ ⟨hy₀, ⟨b₁, b₂⟩, s₁, s₂⟩ χ hχ y
      ⟨hy, ⟨b₁', b₂'⟩, s₁', s₂'⟩ n₁ k₁ n₂ k₂ S₁ S₂ hS₁ hS₂ j₁ j₂ => ?_⟩
  obtain ⟨ε₁, hε₁, e₁⟩ := hχ y₀ rfl _ _ (m₁ y₀) (m₂ y₀) b₁ b₂
  have hy' : MultipliesOver l P χ {y} D σ D₁ σ₁ D₂ σ₂ := by
    refine multipliesOver_of_pair hP h h₁ h₂ (m₁ y) (m₂ y) b₁' b₂' fun ε hε => ?_
    filter_upwards [e, e₁, hs' y₀ _ hε₁, hs' y ε hε] with i e e₁ t₁ t
    refine ⟨D i y, self_mem_comparable _, by rwa [c₁, c₂], ?_⟩
    have g := e₁ y₀ rfl _ (self_mem_comparable _) (by rwa [c₁, c₂])
    rw [glued_together_moved] at g ⊢
    rw [(e y hy y₀ hy₀).2, g, s₁, s₂, s₁', s₂']
  obtain ⟨ε₂, hε₂, e₂⟩ := hy' y rfl S₁ S₂ hS₁ hS₂ j₁ j₂
  obtain ⟨ε₃, hε₃, e₃⟩ := hP.exists_isInvertible_glued (isInvertible_together j₁ j₂)
  refine ⟨ε₃, hε₃, ?_⟩
  filter_upwards [e, e₂, e₃, eventually_exists_isSplit hP (hs' y) hS₁ hS₂ (lt_min hε₂ hε₃)]
    with i e e₂ e₃ ⟨T', hT', t⟩ y' ⟨hy', _⟩ T hT s
  rw [← e₂ y rfl T' hT' (t.mono (min_le_left _ _))]
  rw [← corner_together] at s t
  exact (e y' hy' y hy).1 (by rwa [Pieces.corner_glued]) (by rwa [Pieces.corner_glued]) fun B =>
    isInvertible_of_mem_segment e₃ s (t.mono (min_le_right _ _))

/-- **Signs which multiply for one parameter** do so for all parameters of a connected space, and
locally uniformly. -/
theorem exists_multipliesOver [PreconnectedSpace Z] [LocallyConnectedSpace Z] {z₀ : Z}
    (hχ : MultipliesOver l P χ {z₀} D σ D₁ σ₁ D₂ σ₂) (z : Z) :
    ∃ U ∈ 𝓝 z, MultipliesOver l P χ U D σ D₁ σ₁ D₂ σ₂ := by
  have key : MultipliesOver l P χ {z} D σ D₁ σ₁ D₂ σ₂ := by
    refine (IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun z =>
      MultipliesOver l P χ {z} D σ D₁ σ₁ D₂ σ₂)
        ((IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_) z₀ z).mp hχ
    obtain ⟨U, hU, h3⟩ := exists_nhds_multipliesOver hP h h₁ h₂ hs z
    filter_upwards [hU] with y hy
    exact propext ⟨fun h4 => (h3 y hy χ h4).mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hU)),
      fun h4 => (h3 z (mem_of_mem_nhds hU) χ h4).mono (Set.singleton_subset_iff.2 hy)⟩
  obtain ⟨U, hU, h3⟩ := exists_nhds_multipliesOver hP h h₁ h₂ hs z
  exact ⟨U, hU, h3 z (mem_of_mem_nhds hU) χ key⟩

end FurtherProofs.InstantonKnot
