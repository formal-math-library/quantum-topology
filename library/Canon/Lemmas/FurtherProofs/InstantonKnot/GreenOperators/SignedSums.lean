/-
Coherent signs of direct sums of operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Sum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoupledPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SplitCarried
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving.Glueing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OwnLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SumSigns

/-!
# Coherent signs of direct sums of operators over a line

Operators `1 + b R` on pairs of paths are operators on paths of pairs.  Hence coherent signs of
direct sums are coherent signs of such operators.

## Main definitions

* `FurtherProofs.InstantonKnot.pairHull σ R₁ R₂ κ₀ κ₁`: operators on pairs of paths with the
  limits `κ₀` and `κ₁`.
* `FurtherProofs.InstantonKnot.pairIso a₁ a₂`: isomorphisms of two spaces of paths, side by side.
* `FurtherProofs.InstantonKnot.greenTogether S₁ S₂`: the direct sum of two operators with further
  unknowns and equations.

## Main results

* `FurtherProofs.InstantonKnot.IsSignedLine.isGreenLine`: coherent signs on pairs of paths.
* `FurtherProofs.InstantonKnot.IsGreenLine.exists_sum`: **coherent signs of direct sums.**
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MeasureTheory WithLp
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace ℝ H₂] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {σ : ℝ}
  {hσ : σ * σ = 1} {𝓛 : Type*}

section Static

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {l : Filter ι} [l.NeBot]
  {Y : ι → ι → Pieces E F (E × E) (F × F)} {𝒟 : Set (E →L[ℝ] F)} {M : E →L[ℝ] F}

/-- Operators which are comparable with an invertible one have even index. -/
theorem IsOperatorClass.hasParity_zero (h : IsOperatorClass 𝒟) (hM : M ∈ 𝒟) (hi : M.IsInvertible) :
    HasParity 𝒟 0 := fun _ _ _ hS hS' =>
  (ZMod.natCast_eq_natCast_iff _ _ _).2
    (h.modEq hS (S' := withoutBorder M) hM hS' (isInvertible_withoutBorder hi))

/-- **Coherent signs of operators with one limit** `M`. -/
theorem exists_isSignedLine_const (𝓛 : Type*) (hM : M ∈ 𝒟) (hi : M.IsInvertible)
    (hg : ∀ᶠ i in l, IsGlueing l (Y i) 𝒟 𝒟 𝒟)
    (hM' : ∀ᶠ i in l, IsSplitting l (Y i) (fun _ => M) (M.prodMap M)) :
    ∃ σ, IsSignedLine l Y (fun _ _ : 𝓛 => 𝒟) (fun _ _ => σ) ∧ σ (withoutBorder M) = 1 := by
  have h1 := isInvertible_withoutBorder hi
  obtain ⟨σ, hσ, h2⟩ := hg.exists.choose_spec.whole.exists_orients (S := withoutBorder M) hM h1
    (one_mul 1)
  refine ⟨σ, ⟨fun _ _ _ => hg, fun _ _ => hσ, fun _ _ _ => ?_⟩, h2⟩
  filter_upwards [hg, hM'] with i g hM'
  have h3 := isInvertible_together h1 h1
  refine g.multiplies_of_pair hσ hσ hσ (S₁ := withoutBorder M) (S₂ := withoutBorder M) hM hM h1 h1
    ?_
  obtain ⟨ε₁, hε₁, e₁⟩ := g.isExhausting.exists_sign_glued_eq h3 h3 (by
    rw [sub_self]
    exact zero_mem _)
  obtain ⟨ε₂, hε₂, e₂⟩ := g.isExhausting.exists_isInvertible_glued h3
  simp only [corner_together] at e₁ e₂
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  filter_upwards [e₁, e₂, hM' _ (lt_min hε₁ hε₂)] with j e₁ e₂ hj T hT hTs
  have h4 : (Y i j).glued M (together (withoutBorder M) (withoutBorder M)) = withoutBorder M :=
    eq_of_corner_eq Pieces.corner_glued
  rw [hσ.eq_mul_sign (S := (Y i j).glued M (together (withoutBorder M) (withoutBorder M)))
    (by rwa [Pieces.corner_glued]) (by rwa [Pieces.corner_glued])
    (e₂ M (hj.mono (min_le_right _ _))) (e₂ T (hTs.mono (min_le_right _ _))),
    e₁ M T (hj.mono (min_le_left _ _)) (hTs.mono (min_le_left _ _)) (g.whole.sub_mem hM hT),
    sign_self, h4, h2]
  rfl

end Static

/-- Operators on pairs of paths with the limits `κ₀` and `κ₁`. -/
def pairHull (σ : ℝ) (R₁ : PathOperator H₁) (R₂ : PathOperator H₂)
    (κ₀ κ₁ : WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)) :
    Set (SquarePaths H₁ × SquarePaths H₂ →L[ℝ] SquarePaths H₁ × SquarePaths H₂) :=
  carriedClass (lpProd H₁ H₂ volume) (lpProd H₁ H₂ volume) (greenHull σ (greenSum R₁ R₂) κ₀ κ₁)

theorem mem_pairHull {κ₀ κ₁ : WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)}
    {T : SquarePaths H₁ × SquarePaths H₂ →L[ℝ] SquarePaths H₁ × SquarePaths H₂} :
    T ∈ pairHull σ R₁ R₂ κ₀ κ₁ ↔ (lpProd H₁ H₂ volume).symm.toContinuousLinearMap ∘L T ∘L
      (lpProd H₁ H₂ volume).toContinuousLinearMap ∈ greenHull σ (greenSum R₁ R₂) κ₀ κ₁ :=
  .rfl

/-- Direct sums of operators are operators on pairs of paths. -/
theorem prodMap_mem_pairHull {β₀ β₁ : H₁ →L[ℝ] H₁} {β₀' β₁' : H₂ →L[ℝ] H₂} {T₁ : PathOperator H₁}
    {T₂ : PathOperator H₂} (h₁ : T₁ ∈ greenHull σ R₁ β₀ β₁) (h₂ : T₂ ∈ greenHull σ R₂ β₀' β₁') :
    T₁.prodMap T₂ ∈ pairHull σ R₁ R₂ (termSum β₀ β₀') (termSum β₁ β₁') := by
  obtain ⟨K₁, hK₁, h₁⟩ := h₁
  obtain ⟨K₂, hK₂, h₂⟩ := h₂
  refine ⟨_, prodMap_mem_carriedClass_greenSum hK₁ hK₂, ?_⟩
  have h3 := comp_mem_approximable (lpProd H₁ H₂ volume).symm.toContinuousLinearMap
    (mem_approximable_comp (prodMap_mem_approximable h₁ h₂)
      (lpProd H₁ H₂ volume).toContinuousLinearMap)
  have h4 : (lpProd H₁ H₂ volume).symm.toContinuousLinearMap ∘L T₁.prodMap T₂ ∘L
      (lpProd H₁ H₂ volume).toContinuousLinearMap - (lpProd H₁ H₂ volume).symm.toContinuousLinearMap
        ∘L K₁.prodMap K₂ ∘L (lpProd H₁ H₂ volume).toContinuousLinearMap =
      (lpProd H₁ H₂ volume).symm.toContinuousLinearMap ∘L ((T₁ - K₁).prodMap (T₂ - K₂)) ∘L
        (lpProd H₁ H₂ volume).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun f => (map_sub (lpProd H₁ H₂ volume).symm _ _).symm
  rwa [← h4] at h3

/-- Isomorphisms of two spaces of paths are one of the space of paths of pairs. -/
def pairIso (a₁ : SquarePaths H₁ ≃L[ℝ] SquarePaths H₁) (a₂ : SquarePaths H₂ ≃L[ℝ] SquarePaths H₂) :
    SquarePaths (WithLp 2 (H₁ × H₂)) ≃L[ℝ] SquarePaths (WithLp 2 (H₁ × H₂)) :=
  (lpProd H₁ H₂ volume).trans ((a₁.prodCongr a₂).trans (lpProd H₁ H₂ volume).symm)

/-- Isomorphisms of pairs, carried to another space. -/
private theorem conj_trans {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : G ≃L[ℝ] E) (a b : E ≃L[ℝ] E) (T : E →L[ℝ] E) :
    e.symm.toContinuousLinearMap ∘L (b.toContinuousLinearMap ∘L T ∘L
        a.symm.toContinuousLinearMap) ∘L e.toContinuousLinearMap =
      (e.trans (b.trans e.symm)).toContinuousLinearMap ∘L
        (e.symm.toContinuousLinearMap ∘L T ∘L e.toContinuousLinearMap) ∘L
          (e.trans (a.trans e.symm)).symm.toContinuousLinearMap := by
  ext1 f
  simp

/-- Isomorphisms of operators on pairs of paths. -/
theorem conj_mem_pairHull {κ₀ κ₁ : WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)}
    {a₁ b₁ : SquarePaths H₁ ≃L[ℝ] SquarePaths H₁} {a₂ b₂ : SquarePaths H₂ ≃L[ℝ] SquarePaths H₂}
    {T : SquarePaths H₁ × SquarePaths H₂ →L[ℝ] SquarePaths H₁ × SquarePaths H₂} :
    (b₁.prodCongr b₂).toContinuousLinearMap ∘L T ∘L (a₁.prodCongr a₂).symm.toContinuousLinearMap ∈
      pairHull σ R₁ R₂ κ₀ κ₁ ↔ (pairIso b₁ b₂).toContinuousLinearMap ∘L
        ((lpProd H₁ H₂ volume).symm.toContinuousLinearMap ∘L T ∘L
          (lpProd H₁ H₂ volume).toContinuousLinearMap) ∘L
            (pairIso a₁ a₂).symm.toContinuousLinearMap ∈ greenHull σ (greenSum R₁ R₂) κ₀ κ₁ :=
  iff_of_eq (congrArg (· ∈ greenHull σ (greenSum R₁ R₂) κ₀ κ₁)
    (conj_trans (lpProd H₁ H₂ volume) (a₁.prodCongr a₂) (b₁.prodCongr b₂) T))

private theorem carriedClass_symm_pairHull
    (κ₀ κ₁ : WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)) :
    carriedClass (lpProd H₁ H₂ volume).symm (lpProd H₁ H₂ volume).symm (pairHull σ R₁ R₂ κ₀ κ₁) =
      greenHull σ (greenSum R₁ R₂) κ₀ κ₁ := by
  refine Set.ext fun T => ?_
  have h1 : (lpProd H₁ H₂ volume).symm.toContinuousLinearMap ∘L
    ((lpProd H₁ H₂ volume).toContinuousLinearMap ∘L T ∘L
      (lpProd H₁ H₂ volume).symm.toContinuousLinearMap) ∘L
        (lpProd H₁ H₂ volume).toContinuousLinearMap = T := by
    ext1 f
    simp
  exact iff_of_eq (congrArg (· ∈ greenHull σ (greenSum R₁ R₂) κ₀ κ₁) h1)

/-- Signs on pairs of paths which are kept. -/
theorem KeepsLine.symm_pairHull {κ : 𝓛 → WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)}
    {τ : 𝓛 → 𝓛 →
      BorderFunction (SquarePaths H₁ × SquarePaths H₂) (SquarePaths H₁ × SquarePaths H₂)}
    {φ : 𝓛 → 𝓛} {a₁ b₁ : SquarePaths H₁ ≃L[ℝ] SquarePaths H₁}
    {a₂ b₂ : SquarePaths H₂ ≃L[ℝ] SquarePaths H₂}
    (h : KeepsLine φ (a₁.prodCongr a₂) (b₁.prodCongr b₂)
      (fun s t => pairHull σ R₁ R₂ (κ s) (κ t)) τ) :
    KeepsLine φ (pairIso a₁ a₂) (pairIso b₁ b₂)
      (fun s t => greenHull σ (greenSum R₁ R₂) (κ s) (κ t)) fun s t =>
        (τ s t).carried (lpProd H₁ H₂ volume).symm (lpProd H₁ H₂ volume).symm := by
  have h1 := h.conj (lpProd H₁ H₂ volume).symm (lpProd H₁ H₂ volume).symm
  simp only [carriedClass_symm_pairHull] at h1
  exact h1

variable [CompleteSpace H₁] [CompleteSpace H₂]
  {κ₀ κ₁ κ₂ : WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)}

/-- Operators on pairs of paths are glued. -/
theorem isGlueing_pairHull (h₁ : IsGreen R₁) (h₂ : IsGreen R₂) (hσ : σ * σ = 1) (a : ℝ)
    (i₀ : (greenOperator (greenSum R₁ R₂) (.const ℝ κ₀)).IsInvertible)
    (i₁ : (greenOperator (greenSum R₁ R₂) (.const ℝ κ₁)).IsInvertible)
    (i₂ : (greenOperator (greenSum R₁ R₂) (.const ℝ κ₂)).IsInvertible) :
    IsGlueing atTop (fun r => (timePieces hσ a r).beside (timePieces hσ a r))
      (pairHull σ R₁ R₂ κ₀ κ₂) (pairHull σ R₁ R₂ κ₀ κ₁) (pairHull σ R₁ R₂ κ₁ κ₂) :=
  ((h₁.sum h₂).isGlueing hσ a i₀ i₁ i₂).hull.carried
    ((isExhausting_timePieces hσ a).beside (isExhausting_timePieces hσ a))
      (.of_forall fun r => isCarried_timePieces hσ a r)

variable {κ : 𝓛 → WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁ × SquarePaths H₂) (SquarePaths H₁ × SquarePaths H₂)}

/-- Coherent signs of operators on pairs of paths. -/
theorem IsSignedLine.isGreenLine (h₁ : IsGreen R₁) (h₂ : IsGreen R₂)
    (hi : ∀ s, (greenOperator (greenSum R₁ R₂) (.const ℝ (κ s))).IsInvertible)
    (h : IsSignedLine atTop
      (fun (a : Ioi (0 : ℝ)) r => (timePieces hσ a r).beside (timePieces hσ a r))
      (fun s t => pairHull σ R₁ R₂ (κ s) (κ t)) τ) :
    IsGreenLine hσ (greenSum R₁ R₂) κ fun s t =>
      (τ s t).carried (lpProd H₁ H₂ volume).symm (lpProd H₁ H₂ volume).symm where
  isGreen := h₁.sum h₂
  isInvertible := hi
  isSignedLine := by
    refine h.carried (fun r s t => .of_forall fun a => ((h₁.sum h₂).isGlueing hσ a (hi r) (hi s)
      (hi t)).hull) (fun s t T hT => ?_) (.of_forall fun a η hη => .of_forall fun r => ?_)
    · have h2 : (lpProd H₁ H₂ volume).toContinuousLinearMap ∘L T ∘L
          (lpProd H₁ H₂ volume).symm.toContinuousLinearMap ∈ pairHull σ R₁ R₂ (κ s) (κ t) :=
        comp_comp_mem_carriedClass hT
      exact h2
    · exact (isCarried_timePieces (H := H₁) (H' := H₂) hσ a r).symm.isNearlyCarried hη.le

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Direct sums of static operators are invertible. -/
theorem isInvertible_greenOperator_termSum {β₁ : H₁ →L[ℝ] H₁} {β₂ : H₂ →L[ℝ] H₂}
    (h₁ : (greenOperator R₁ (.const ℝ β₁)).IsInvertible)
    (h₂ : (greenOperator R₂ (.const ℝ β₂)).IsInvertible) :
    (greenOperator (greenSum R₁ R₂) (.const ℝ (termSum β₁ β₂))).IsInvertible := by
  have h3 : greenOperator (greenSum R₁ R₂) (.const ℝ (termSum β₁ β₂)) =
      (lpProd H₁ H₂ volume).symm.toContinuousLinearMap ∘L
        (greenOperator R₁ (.const ℝ β₁)).prodMap (greenOperator R₂ (.const ℝ β₂)) ∘L
          (lpProd H₁ H₂ volume).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun f => (lpProd H₁ H₂ volume).eq_symm_apply.2
      (lpProd_greenOperator (fun _ => rfl) f)
  rw [h3]
  exact ContinuousLinearMap.IsInvertible.comp ⟨_, rfl⟩ ((h₁.prodMap h₂).comp ⟨_, rfl⟩)

/-- The direct sum of two operators with further unknowns and equations. -/
def greenTogether {p₁ q₁ p₂ q₂ : ℕ}
    (S₁ : SquarePaths H₁ × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H₁ × (Fin q₁ → ℝ))
    (S₂ : SquarePaths H₂ × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q₂ → ℝ)) :
    SquarePaths (WithLp 2 (H₁ × H₂)) × (Fin (p₁ + p₂) → ℝ) →L[ℝ]
      SquarePaths (WithLp 2 (H₁ × H₂)) × (Fin (q₁ + q₂) → ℝ) :=
  carried (lpProd H₁ H₂ volume).symm (lpProd H₁ H₂ volume).symm (together S₁ S₂)

variable {β₁ : 𝓛 → H₁ →L[ℝ] H₁} {β₂ : 𝓛 → H₂ →L[ℝ] H₂}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {σ₂ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₂) (SquarePaths H₂)} {d : 𝓛 → ZMod 2}

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Isomorphisms of the summands carry operators on pairs of paths along. -/
private theorem prodCongr_mem_pairHull (h₁ : IsGreenLine hσ R₁ β₁ σ₁) (h₂ : IsGreenLine hσ R₂ β₂ σ₂)
    {φ : 𝓛 → 𝓛} {a₁ b₁ : SquarePaths H₁ ≃L[ℝ] SquarePaths H₁}
    {a₂ b₂ : SquarePaths H₂ ≃L[ℝ] SquarePaths H₂}
    (k₁ : KeepsLine φ a₁ b₁ (fun s t => greenHull σ R₁ (β₁ s) (β₁ t)) σ₁)
    (k₂ : KeepsLine φ a₂ b₂ (fun s t => greenHull σ R₂ (β₂ s) (β₂ t)) σ₂) {s t : 𝓛}
    {T : SquarePaths H₁ × SquarePaths H₂ →L[ℝ] SquarePaths H₁ × SquarePaths H₂}
    (hc : IsOperatorClass (pairHull σ R₁ R₂ (termSum (β₁ s) (β₂ s)) (termSum (β₁ t) (β₂ t))))
    (hT : T ∈ pairHull σ R₁ R₂ (termSum (β₁ s) (β₂ s)) (termSum (β₁ t) (β₂ t))) :
    (b₁.prodCongr b₂).toContinuousLinearMap ∘L T ∘L (a₁.prodCongr a₂).symm.toContinuousLinearMap ∈
      pairHull σ R₁ R₂ (termSum (β₁ (φ s)) (β₂ (φ s))) (termSum (β₁ (φ t)) (β₂ (φ t))) := by
  obtain ⟨_, _, S₁, hS₁, -⟩ := (h₁.isSignedLine.isOperatorClass s t).exists_isInvertible
  obtain ⟨_, _, S₂, hS₂, -⟩ := (h₂.isSignedLine.isOperatorClass s t).exists_isInvertible
  obtain ⟨K, hK, h3⟩ := prodMap_mem_pairHull (k₁.mem hS₁) (k₂.mem hS₂)
  refine ⟨K, hK, ?_⟩
  have h4 := hc.sub_mem (prodMap_mem_pairHull hS₁ hS₂) hT
  have h5 := comp_mem_approximable ((lpProd H₁ H₂ volume).symm.toContinuousLinearMap ∘L
    (b₁.prodCongr b₂).toContinuousLinearMap) (mem_approximable_comp h4
      ((a₁.prodCongr a₂).symm.toContinuousLinearMap ∘L (lpProd H₁ H₂ volume).toContinuousLinearMap))
  convert add_mem h5 h3 using 1
  refine ContinuousLinearMap.ext fun f => ?_
  have h6 (x y : SquarePaths H₁ × SquarePaths H₂) : (lpProd H₁ H₂ volume).symm (b₁.prodCongr b₂ x) -
      K f = (lpProd H₁ H₂ volume).symm (b₁.prodCongr b₂ (x - y)) +
        ((lpProd H₁ H₂ volume).symm (b₁.prodCongr b₂ y) - K f) := by
    rw [map_sub, map_sub, sub_add_sub_cancel]
  exact h6 _ _

/-- **Coherent signs of direct sums** of operators over a line. -/
theorem IsGreenLine.exists_sum (h₁ : IsGreenLine hσ R₁ β₁ σ₁) (h₂ : IsGreenLine hσ R₂ β₂ σ₂)
    (hd : ∀ s t, HasParity (greenHull σ R₂ (β₂ s) (β₂ t)) (d s + d t)) :
    ∃ τ, IsGreenLine hσ (greenSum R₁ R₂) (fun s => termSum (β₁ s) (β₂ s)) τ ∧
      (∀ {s t p₁ q₁ p₂ q₂} {S₁ : SquarePaths H₁ × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H₁ × (Fin q₁ → ℝ)}
        {S₂ : SquarePaths H₂ × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q₂ → ℝ)},
        corner S₁ ∈ greenHull σ R₁ (β₁ s) (β₁ t) → corner S₂ ∈ greenHull σ R₂ (β₂ s) (β₂ t) →
        S₁.IsInvertible → S₂.IsInvertible → τ s t (greenTogether S₁ S₂) =
          (-1) ^ (p₁ * (p₂ + q₂)) * ((-1) ^ (d s * (p₁ + q₁ : ℕ)).val * (σ₁ s t S₁ * σ₂ s t S₂))) ∧
      ∀ {φ a₁ b₁ a₂ b₂}, KeepsLine φ a₁ b₁ (fun s t => greenHull σ R₁ (β₁ s) (β₁ t)) σ₁ →
        KeepsLine φ a₂ b₂ (fun s t => greenHull σ R₂ (β₂ s) (β₂ t)) σ₂ → (∀ s, d (φ s) = d s) →
          KeepsLine φ (pairIso a₁ a₂) (pairIso b₁ b₂) (fun s t => greenHull σ (greenSum R₁ R₂)
            (termSum (β₁ s) (β₂ s)) (termSum (β₁ t) (β₂ t))) τ := by
  choose e he using fun s t => (h₁.isSignedLine.isOperatorClass s t).exists_hasParity
  have hi (s) := isInvertible_greenOperator_termSum (h₁.isInvertible s) (h₂.isInvertible s)
  have hg (r s t : 𝓛) : ∀ᶠ a : Ioi (0 : ℝ) in atTop,
      IsGlueing atTop (fun r => (timePieces hσ a r).beside (timePieces hσ a r))
        (pairHull σ R₁ R₂ (termSum (β₁ r) (β₂ r)) (termSum (β₁ t) (β₂ t)))
        (pairHull σ R₁ R₂ (termSum (β₁ r) (β₂ r)) (termSum (β₁ s) (β₂ s)))
        (pairHull σ R₁ R₂ (termSum (β₁ s) (β₂ s)) (termSum (β₁ t) (β₂ t))) :=
    .of_forall fun a => isGlueing_pairHull h₁.isGreen h₂.isGreen hσ a (hi r) (hi s) (hi t)
  obtain ⟨τ, hτ, h4⟩ := h₁.isSignedLine.exists_beside h₂.isSignedLine hg prodMap_mem_pairHull he hd
  refine ⟨_, hτ.isGreenLine h₁.isGreen h₂.isGreen hi,
    fun {s t p₁ q₁ p₂ q₂ S₁ S₂} hS₁ hS₂ i₁ i₂ => ?_, fun {φ a₁ b₁ a₂ b₂} k₁ k₂ hφ => ?_⟩
  · refine ((τ s t).carried_apply (lpProd H₁ H₂ volume).symm (lpProd H₁ H₂ volume).symm _).trans ?_
    rw [h4 s t S₁ S₂ hS₁ hS₂ i₁ i₂, he s t hS₁ i₁]
  · refine KeepsLine.symm_pairHull (k₁.beside k₂ h₁.isSignedLine.isOperatorClass
      h₂.isSignedLine.isOperatorClass hτ.isOperatorClass hτ.orients h4 prodMap_mem_pairHull
        (fun s t => ?_)
        fun {s t T} hT => prodCongr_mem_pairHull h₁ h₂ k₁ k₂ (hτ.isOperatorClass s t) hT)
    obtain ⟨p, q, S, hS, i⟩ := (h₁.isSignedLine.isOperatorClass s t).exists_isInvertible
    rw [hφ, ← he s t hS i, ← he (φ s) (φ t) (S := carried a₁ b₁ S)
      (by rw [corner_carried]; exact k₁.mem hS) (isInvertible_carried i)]

end FurtherProofs.InstantonKnot
