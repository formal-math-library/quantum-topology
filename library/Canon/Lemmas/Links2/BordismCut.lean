/-
The Morse functions of the two pieces of a cobordism cut at a regular level.
-/
import Canon.Bordism.Decomposition
import Canon.Geometry.Manifold.Transversality
import Canon.Lemmas.Bordism.AdaptedCut
import Canon.Lemmas.Bordism.GluingMaps

/-!
# Morse functions on the pieces of a cut cobordism

Let `F` be an adapted Morse function on a cobordism `W` and let `t` be a level without critical
points.  Then `W` is decomposed into the part `F ≤ t` and the part `t ≤ F`, and `F` restricts to an
adapted Morse function on each of the two parts, rescaled to the interval `[0, 1]`.

## Main results

* `Published2.BordismCut.exists_adaptedMorseFunction_comp`: the Morse function read on a part
  between two regular levels.
* `Published2.BordismCut.exists_lower`, `Published2.BordismCut.exists_upper`: the Morse functions
  of the two parts.
* `Published2.BordismCut.exists_decomposition`: the decomposition at a regular level.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold BordismB

noncomputable section

namespace Published2.BordismCut

variable {m : ℕ} {M P : ClosedOrientedManifold m} {W : BordismB M P}

/-- An injective linear map of a Euclidean space to itself is surjective. -/
private theorem surjective_of_injective {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (h : Injective L) :
    Surjective L :=
  LinearMap.injective_iff_surjective.1 (show Injective L.toLinearMap from h)

/-- A non-zero continuous linear functional is surjective. -/
private theorem surjective_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (L : E →L[ℝ] ℝ) (h : L ≠ 0) : Surjective L :=
  LinearMap.surjective (f := L.toLinearMap) fun h0 => h (ContinuousLinearMap.ext fun v =>
    congrArg (fun K => K v) h0)

/-- An adapted Morse function `F` of a cobordism, read on a part between the regular levels
`α < β`, is `α + (β - α) g` for an adapted Morse function `g` of that part, and the critical
points of `g` are the points of the part at which `F` is critical. -/
theorem exists_adaptedMorseFunction_comp (F : AdaptedMorseFunction W)
    {M' N' : ClosedOrientedManifold m} {V : BordismB M' N'} {j : V.carrier → W.carrier} {α β : ℝ}
    (hαβ : α < β) (hj : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j) (hji : Injective j)
    (himm : ∀ w, Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j w))
    (hloc : ∀ w, w ∉ (𝓡∂ (m + 1)).boundary V.carrier →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j w)
    (hin : ∀ w, F.toFun (j w) = α ↔ w ∈ V.inCollar '' {p | p.1.1 0 = 0})
    (hout : ∀ w, F.toFun (j w) = β ↔ w ∈ V.outCollar '' {p | p.1.1 0 = 0})
    (hmem : ∀ w, F.toFun (j w) ∈ Icc α β)
    (hreg : ∀ x, F.toFun x = α ∨ F.toFun x = β → ¬ IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x) :
    ∃ g : AdaptedMorseFunction V, (∀ w, F.toFun (j w) = α + (β - α) * g.toFun w) ∧
      ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) g.toFun w ↔
        IsCriticalPoint (𝓡∂ (m + 1)) F.toFun (j w) := by
  have hpos : 0 < β - α := sub_pos.2 hαβ
  set c := (β - α)⁻¹
  have hc : 0 < c := inv_pos.2 hpos
  set f' : V.carrier → ℝ := fun w => F.toFun (j w) + -α
  have hev : ∀ w, ∀ᶠ y in 𝓝 w, f' y = (F.toFun ∘ j) y + -α := fun w =>
    Filter.Eventually.of_forall fun _ => rfl
  -- a point of the part is critical exactly when its image is
  have hcomp : ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) (F.toFun ∘ j) w ↔
      IsCriticalPoint (𝓡∂ (m + 1)) F.toFun (j w) := by
    intro w
    have hFd := (F.contMDiff_toFun (j w)).mdifferentiableAt (by simp)
    have hjd := (hj w).mdifferentiableAt (by simp)
    constructor
    · rintro ⟨-, h0⟩
      refine ⟨hFd, ?_⟩
      rw [mfderiv_comp w hFd hjd] at h0
      have hsurj : Surjective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j w) :=
        surjective_of_injective _ (himm w)
      ext v
      obtain ⟨u, rfl⟩ := hsurj v
      exact congrArg (fun L => L u) h0
    · rintro ⟨-, h0⟩
      refine ⟨hFd.comp w hjd, ?_⟩
      rw [mfderiv_comp w hFd hjd, h0]
      exact ContinuousLinearMap.zero_comp _
  have hcrit : ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) (c • f') w ↔
      IsCriticalPoint (𝓡∂ (m + 1)) F.toFun (j w) := fun w => by
    rw [isCriticalPoint_const_smul_iff hc.ne', isCriticalPoint_congr_add_const (hev w), hcomp]
  have hnb : ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) (c • f') w →
      w ∉ (𝓡∂ (m + 1)).boundary V.carrier := by
    intro w hw hb
    rw [V.boundary_eq, mem_union, ← hin, ← hout] at hb
    exact hreg _ hb ((hcrit w).1 hw)
  have hint : ∀ w, w ∉ (𝓡∂ (m + 1)).boundary V.carrier → (𝓡∂ (m + 1)).IsInteriorPoint w :=
    fun w hw => ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint w).resolve_right hw
  refine ⟨{
      toFun := c • f'
      contMDiff_toFun := (contDiff_const.mul (contDiff_id.add contDiff_const)).contMDiff.comp
        (F.contMDiff_toFun.comp hj)
      preimage_zero := ?_
      preimage_one := ?_
      mem_Icc := fun w => ?_
      nondegenerate := fun w hw => ?_
      isInteriorPoint := fun w hw => hint w (hnb w hw)
      injOn := fun x hx y hy h => hji (F.injOn ((hcrit x).1 hx) ((hcrit y).1 hy) ?_) },
    fun w => ?_, hcrit⟩
  · ext w
    rw [← hin]
    show c * (F.toFun (j w) + -α) = 0 ↔ _
    rw [mul_eq_zero, or_iff_right hc.ne', ← sub_eq_add_neg, sub_eq_zero]
  · ext w
    rw [← hout]
    show c * (F.toFun (j w) + -α) = 1 ↔ _
    rw [inv_mul_eq_one₀ hpos.ne']
    constructor <;> intro h <;> linarith
  · show c * (F.toFun (j w) + -α) ∈ Icc (0 : ℝ) 1
    obtain ⟨h0, h1⟩ := hmem w
    refine ⟨mul_nonneg hc.le (by linarith), ?_⟩
    rw [inv_mul_le_iff₀ hpos]
    linarith
  · have hw' := hnb w hw
    rw [isNondegenerateCriticalPointB_const_smul_iff hc.ne',
      isNondegenerateCriticalPoint_congr_add_const (hint w hw')
        (((F.contMDiff_toFun.comp hj) w).of_le (by norm_cast)) (hev w),
      isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hloc w hw')
        (Filter.Eventually.of_forall fun y => F.contMDiff_toFun y) (hint w hw')
        (F.isInteriorPoint _ ((hcrit w).1 hw))]
    exact F.nondegenerate _ ((hcrit w).1 hw)
  · have h' := mul_left_cancel₀ hc.ne' (show c * f' x = c * f' y from h)
    exact add_right_cancel h'
  · show F.toFun (j w) = α + (β - α) * (c * (F.toFun (j w) + -α))
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    ring

section Decomposition

variable {d : Decomposition W} {f : W.carrier → ℝ} {t : ℝ}
  (h₁ : range d.inclFirst = {x | f x ≤ t}) (h₂ : range d.inclSecond = {x | t ≤ f x})
include h₁ h₂

/-- If the two pieces of a cobordism are the parts `f ≤ t` and `t ≤ f`, the points of the first
piece on the level `t` are those of its outgoing end. -/
theorem apply_inclFirst_eq_iff (w : d.first.carrier) :
    f (d.inclFirst w) = t ↔ w ∈ d.first.outCollar '' {p | p.1.1 0 = 0} := by
  constructor
  · intro hw
    obtain ⟨w', hw'⟩ := h₂.superset (show t ≤ f (d.inclFirst w) from hw.ge)
    obtain ⟨y, rfl, -⟩ := (d.isGluing.eq_iff w w').1 hw'.symm
    exact ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  · rintro ⟨⟨s, y⟩, hs, rfl⟩
    obtain rfl : s = halfLineMk 0 := by
      rw [← halfLineMk_coord s]
      exact congrArg halfLineMk hs
    refine le_antisymm (h₁.subset (mem_range_self _)) ?_
    rw [(d.isGluing.eq_iff _ _).2 ⟨y, rfl, rfl⟩]
    exact h₂.subset (mem_range_self _)

/-- If the two pieces of a cobordism are the parts `f ≤ t` and `t ≤ f`, the points of the second
piece on the level `t` are those of its incoming end. -/
theorem apply_inclSecond_eq_iff (w : d.second.carrier) :
    f (d.inclSecond w) = t ↔ w ∈ d.second.inCollar '' {p | p.1.1 0 = 0} := by
  constructor
  · intro hw
    obtain ⟨w', hw'⟩ := h₁.superset (show f (d.inclSecond w) ≤ t from hw.le)
    obtain ⟨y, -, rfl⟩ := (d.isGluing.eq_iff w' w).1 hw'
    exact ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  · rintro ⟨⟨s, y⟩, hs, rfl⟩
    obtain rfl : s = halfLineMk 0 := by
      rw [← halfLineMk_coord s]
      exact congrArg halfLineMk hs
    refine le_antisymm ?_ (h₂.subset (mem_range_self _))
    rw [← (d.isGluing.eq_iff _ _).2 ⟨y, rfl, rfl⟩]
    exact h₁.subset (mem_range_self _)

end Decomposition

section Morse

variable {F : AdaptedMorseFunction W} {d : Decomposition W} {t : ℝ}
  (h₁ : range d.inclFirst = {x | F.toFun x ≤ t}) (h₂ : range d.inclSecond = {x | t ≤ F.toFun x})
  (hreg : ∀ x, F.toFun x = t → ¬ IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x)
include h₁ h₂ hreg

/-- **The Morse function of the lower part**: the given function divided by `t`. -/
theorem exists_lower (ht : 0 < t) :
    ∃ g : AdaptedMorseFunction d.first, (∀ w, F.toFun (d.inclFirst w) = t * g.toFun w) ∧
      ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) g.toFun w ↔
        IsCriticalPoint (𝓡∂ (m + 1)) F.toFun (d.inclFirst w) := by
  obtain ⟨ε, hε, hcol⟩ := d.isGluing.exists_inCollar
  obtain ⟨g, hg, hcrit⟩ := exists_adaptedMorseFunction_comp F (α := 0) (β := t) ht
    d.isGluing.contMDiff_left d.isGluing.injective_left d.isGluing.injective_mfderiv_left
    (fun w hw => d.isGluing.isLocalDiffeomorphAt_left w fun h => hw (by
      rw [d.first.boundary_eq]; exact Or.inr h))
    (fun w => ⟨fun hw => by
      obtain ⟨p, hp, hpx⟩ := F.preimage_zero.subset (show d.inclFirst w ∈ F.toFun ⁻¹' {0} from hw)
      refine ⟨p, hp, d.isGluing.injective_left ?_⟩
      rw [hcol p (by rw [show p.1.1 0 = 0 from hp]; exact hε), hpx],
      fun ⟨p, hp, hpw⟩ => by
        subst hpw
        rw [hcol p (by rw [show p.1.1 0 = 0 from hp]; exact hε)]
        exact F.preimage_zero.superset ⟨p, hp, rfl⟩⟩)
    (apply_inclFirst_eq_iff h₁ h₂)
    (fun w => ⟨(F.mem_Icc _).1, h₁.subset (mem_range_self w)⟩)
    (fun x hx hc => hx.elim (fun h0 => by
      obtain ⟨p, hp, rfl⟩ := F.preimage_zero.subset (show x ∈ F.toFun ⁻¹' {0} from h0)
      refine ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (F.isInteriorPoint _ hc) ?_
      show _ ∈ (𝓡∂ (m + 1)).boundary W.carrier
      rw [W.boundary_eq]
      exact Or.inl ⟨p, hp, rfl⟩) fun h1 => hreg x h1 hc)
  exact ⟨g, fun w => by rw [hg]; ring, hcrit⟩

/-- **The Morse function of the upper part**: the given function minus `t`, divided by `1 - t`. -/
theorem exists_upper (ht : t < 1) :
    ∃ g : AdaptedMorseFunction d.second,
      (∀ w, F.toFun (d.inclSecond w) = t + (1 - t) * g.toFun w) ∧
      ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) g.toFun w ↔
        IsCriticalPoint (𝓡∂ (m + 1)) F.toFun (d.inclSecond w) := by
  obtain ⟨ε, hε, hcol⟩ := d.isGluing.exists_outCollar
  exact exists_adaptedMorseFunction_comp F (α := t) (β := 1) ht
    d.isGluing.contMDiff_right d.isGluing.injective_right d.isGluing.injective_mfderiv_right
    (fun w hw => d.isGluing.isLocalDiffeomorphAt_right w fun h => hw (by
      rw [d.second.boundary_eq]; exact Or.inl h))
    (apply_inclSecond_eq_iff h₁ h₂)
    (fun w => ⟨fun hw => by
      obtain ⟨p, hp, hpx⟩ := F.preimage_one.subset (show d.inclSecond w ∈ F.toFun ⁻¹' {1} from hw)
      refine ⟨p, hp, d.isGluing.injective_right ?_⟩
      rw [hcol p (by rw [show p.1.1 0 = 0 from hp]; exact hε), hpx],
      fun ⟨p, hp, hpw⟩ => by
        subst hpw
        rw [hcol p (by rw [show p.1.1 0 = 0 from hp]; exact hε)]
        exact F.preimage_one.superset ⟨p, hp, rfl⟩⟩)
    (fun w => ⟨h₂.subset (mem_range_self w), (F.mem_Icc _).2⟩)
    (fun x hx hc => hx.elim (fun h1 => hreg x h1 hc) fun h0 => by
      obtain ⟨p, hp, rfl⟩ := F.preimage_one.subset (show x ∈ F.toFun ⁻¹' {1} from h0)
      refine ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (F.isInteriorPoint _ hc) ?_
      show _ ∈ (𝓡∂ (m + 1)).boundary W.carrier
      rw [W.boundary_eq]
      exact Or.inr ⟨p, hp, rfl⟩)

end Morse

/-- **Cutting at a regular level.**  A value `t` of an adapted Morse function strictly between `0`
and `1` which is not a critical value decomposes the cobordism into the parts `F ≤ t` and
`t ≤ F`. -/
theorem exists_decomposition (F : AdaptedMorseFunction W) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hreg : ∀ x, F.toFun x = t → ¬ IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x) :
    ∃ d : Decomposition W, range d.inclFirst = {x | F.toFun x ≤ t} ∧
      range d.inclSecond = {x | t ≤ F.toFun x} := by
  obtain ⟨L, W₁, W₂, j₁, j₂, -, -, hG, hr₁, hr₂, -⟩ := F.exists_isGluing_of_regular h0 h1 hreg
  exact ⟨⟨L, W₁, W₂, j₁, j₂, hG⟩, hr₁, hr₂⟩

/-- A value without critical points of a smooth function is a regular value. -/
theorem isRegularValue {f : W.carrier → ℝ} (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) {t : ℝ}
    (hreg : ∀ x, f x = t → ¬ IsCriticalPoint (𝓡∂ (m + 1)) f x) :
    IsRegularValue (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f t := fun x hx => by
  have hd : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x := (hf x).mdifferentiableAt (by simp)
  exact ⟨hd, surjective_of_ne_zero (E := EuclideanSpace ℝ (Fin (m + 1))) _ fun h =>
    hreg x hx ⟨hd, h⟩⟩

/-- A regular value is not taken at a critical point. -/
theorem not_isCriticalPoint {f : W.carrier → ℝ} {t : ℝ}
    (h : IsRegularValue (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f t) {x : W.carrier} (hx : f x = t) :
    ¬ IsCriticalPoint (𝓡∂ (m + 1)) f x := by
  rintro ⟨-, h0⟩
  obtain ⟨v, hv⟩ := (h x hx).2 (1 : ℝ)
  rw [h0] at hv
  exact zero_ne_one (α := ℝ) hv

end Published2.BordismCut
