/-
Coherent signs of coupled operators over a line beside partners.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SumTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledSums

/-!
# Coupled operators beside partners

An operator over a line and the adjoint of another one are coupled.  Their static limits are ends,
which become complex linear beside a partner.  If this is so for the coupled operator, too, then its
sign is the ratio which belongs to its ends and the partner.

## Main definitions

* `FurtherProofs.InstantonKnot.CoupledEnd`: the static limits of coupled operators.
* `FurtherProofs.InstantonKnot.IsLinearEnd`: ends which become complex linear.
* `FurtherProofs.InstantonKnot.IsCoupledLine`: coupled operators which become complex linear.

## Main results

* `FurtherProofs.InstantonKnot.IsCoupledLine.eq_of_equation`: **the sign if both operators have a
  further equation.**
* `FurtherProofs.InstantonKnot.IsCoupledLine.eq_of_isInvertible`: the sign if both operators are
  invertible.
* `FurtherProofs.InstantonKnot.IsCoupledLine.eq_of_columns`: the sign if the second operator has
  two further equations.
-/

open ContinuousLinearMap Filter MeasureTheory Set Topology
open AffineMap (lineMap lineMap_apply_module')
open scoped BoundedContinuousFunction RealInnerProductSpace
open private isBelow_corner from Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Linear

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Below

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {R : PathOperator H} {R' : PathOperator H'}
  {σ : ℝ} {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {p₀ p₁ : unitInterval → H →L[ℝ] H}
  {β' : H' →L[ℝ] H'} {τ : BorderFunction (SquarePaths H) (SquarePaths H)} {c : ℤ}

/-- The signs of operators which are bounded below until they become complex linear. -/
private theorem IsRatioBeside.eq_of_isBelow (h : IsRatioBeside σ R R' J C p₀ p₁ β' τ c)
    (h₀ : ∀ z, p₀ z = lineMap (p₀ 0) (p₀ 1) (z : ℝ))
    (h₁ : ∀ z, p₁ z = lineMap (p₁ 0) (p₁ 1) (z : ℝ)) {m n : ℕ} (hm : Even m) (hn : Even n)
    {S K : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    (hS : corner S ∈ greenHull σ R (p₀ 0) (p₁ 0)) (hi : S.IsInvertible)
    (hK : corner K ∈ greenHull σ R (p₀ 1) (p₁ 1))
    (hb : ∀ z : unitInterval, z ≠ 0 → IsBelow (lineMap S K (z : ℝ)))
    (hl : IsLinearBeside R R' J C β' K) : τ S = c := by
  obtain ⟨D, ς, hς, h2, h3⟩ := h
  have h4 : Continuous fun z : unitInterval => lineMap S K (z : ℝ) :=
    AffineMap.lineMap_continuous.comp continuous_subtype_val
  have h5 := isInvertible_of_isBelow h4 (fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [Icc.coe_zero, AffineMap.lineMap_apply_zero]
      exact isBelow_of_isInvertible hi
    · exact hb z hz) (z₀ := 0) (by rwa [Icc.coe_zero, AffineMap.lineMap_apply_zero])
  have h6 := hς.eq_of_continuous h4 (fun z => by
    have h7 : corner (lineMap S K (z : ℝ)) = lineMap (corner S) (corner K) (z : ℝ) := by
      rw [lineMap_apply_module', lineMap_apply_module']
      rfl
    rw [h7, h₀ z, h₁ z]
    exact lineMap_mem_greenHull hS hK z) h5 1 0
  have h7 := h5 1
  rw [Icc.coe_one, AffineMap.lineMap_apply_one] at h6 h7
  rw [Icc.coe_zero, AffineMap.lineMap_apply_zero] at h6
  rw [← h3 hm hn hK h7 hl, h6, h2 S hS hi, one_mul]

end Below

universe u

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {H' : Type*}
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

variable (H₁ H₂) in
/-- The static limits of two coupled operators: the terms `β₁` and `β₂` of both of them, and the
couplings `n` and `n'`. -/
structure CoupledEnd where
  /-- The term of the first operator. -/
  β₁ : H₁ →L[ℝ] H₁
  /-- The term of the second operator. -/
  β₂ : H₂ →L[ℝ] H₂
  /-- The coupling from the first operator to the second one. -/
  n : H₁ →L[ℝ] H₂
  /-- The coupling whose adjoint leads back. -/
  n' : H₁ →L[ℝ] H₂

/-- The limit of coupled operators while the coupling is switched on. -/
def CoupledEnd.path (s : CoupledEnd H₁ H₂) (κ : ℝ) (z : unitInterval) :
    WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
  termSum s.β₁ (adjoint s.β₂) + (z * κ : ℝ) • coupling s.n s.n'

variable {s t : CoupledEnd H₁ H₂} {κ : ℝ}

theorem CoupledEnd.path_zero : s.path κ 0 = termSum s.β₁ (adjoint s.β₂) := by
  rw [path, Icc.coe_zero, zero_mul, zero_smul, add_zero]

theorem CoupledEnd.path_one :
    s.path κ 1 = termSum s.β₁ (adjoint s.β₂) + κ • coupling s.n s.n' := by
  simp [path]

private theorem path_eq_lineMap (s : CoupledEnd H₁ H₂) (κ : ℝ) (z : unitInterval) : s.path κ z =
    lineMap (s.path κ 0) (s.path κ 1) (z : ℝ) := by
  rw [CoupledEnd.path_zero, CoupledEnd.path_one, CoupledEnd.path, lineMap_apply_module',
    add_sub_cancel_left, smul_smul, add_comm]

/-- The coupled static operators with the limits `s` are bounded below, and in the end they become
complex linear beside the static operator `1 + β' R'`. -/
structure IsLinearEnd (R₁ : PathOperator H₁) (R₂ : PathOperator H₂) (R' : PathOperator H')
    (J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')) (κ : ℝ)
    (s : CoupledEnd H₁ H₂) (β' : H' →L[ℝ] H') : Prop where
  isBelow (z : ℝ) (hz : z ∈ Ioc 0 κ) : IsBelow (coupledOperator R₁ R₂ (s.n.compLpL 2 volume)
    (s.n'.compLpL 2 volume) (.const ℝ s.β₁) (.const ℝ s.β₂) z)
  isLinearBeside : IsLinearBeside (greenSum R₁ (adjoint R₂)) R' J C β' (withoutBorder
    (coupledOperator R₁ R₂ (s.n.compLpL 2 volume) (s.n'.compLpL 2 volume) (.const ℝ s.β₁)
      (.const ℝ s.β₂) κ))

/-- The operators `1 + b₁ R₁` and `1 + b₂ R₂` are coupled, with the limits `s` and `t`.  With the
further columns `a` the coupled operators are bounded below, and in the end they become complex
linear beside the static operator `1 + β' R'`. -/
structure IsCoupledLine (σ : ℝ) (R₁ : PathOperator H₁) (R₂ : PathOperator H₂) (R' : PathOperator H')
    (J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')) (κ : ℝ)
    (s t : CoupledEnd H₁ H₂) (β' : H' →L[ℝ] H') (b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁) (b₂ : ℝ →ᵇ H₂ →L[ℝ] H₂)
    (N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂) {m : ℕ} (a : Fin m → SquarePaths H₂) : Prop where
  tendsto_fst_atBot : Tendsto (fun x => b₁ (σ * x)) atBot (𝓝 s.β₁)
  tendsto_fst_atTop : Tendsto (fun x => b₁ (σ * x)) atTop (𝓝 t.β₁)
  tendsto_snd_atBot : Tendsto (fun x => b₂ (σ * x)) atBot (𝓝 s.β₂)
  tendsto_snd_atTop : Tendsto (fun x => b₂ (σ * x)) atTop (𝓝 t.β₂)
  mem_greenHull : coupledOperator R₁ R₂ N N' b₁ b₂ κ ∈
    greenHull σ (greenSum R₁ (adjoint R₂)) (s.path κ 1) (t.path κ 1)
  isBelow (z : ℝ) (hz : z ∈ Ioc 0 κ) : IsBelow (withColumns (coupledOperator R₁ R₂ N N' b₁ b₂ z)
    fun i => (lpProd H₁ H₂ volume).symm (0, a i))
  isLinearBeside : IsLinearBeside (greenSum R₁ (adjoint R₂)) R' J C β'
    (withColumns (coupledOperator R₁ R₂ N N' b₁ b₂ κ)
      fun i => (lpProd H₁ H₂ volume).symm (0, a i))

variable {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {R' : PathOperator H'} {σ : ℝ}
  {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}
  {β' : H' →L[ℝ] H'}

/-- **Ends which become complex linear** are partners of the static operator. -/
theorem IsLinearEnd.arePartnerPaths {q : unitInterval → H' →L[ℝ] H'}
    (h : IsLinearEnd R₁ R₂ R' J C κ s (q 1)) (hκ : 0 < κ)
    (h₁ : (greenOperator R₁ (.const ℝ s.β₁)).IsInvertible)
    (h₂ : (greenOperator R₂ (.const ℝ s.β₂)).IsInvertible) (hq : Continuous q)
    (hqi : ∀ z, (greenOperator R' (.const ℝ (q z))).IsInvertible) :
    ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) q := by
  have hc : Continuous (s.path κ) :=
    continuous_const.add ((continuous_subtype_val.mul continuous_const).smul continuous_const)
  refine ⟨hc, hq, fun z => ?_, hqi, ?_⟩
  · have h3 := isInvertible_greenOperator_adjoint h₂
    rw [adjointTerm_const] at h3
    have h4 := isInvertible_greenOperator_termSum h₁ h3
    refine isInvertible_of_isBelow (T := fun z => greenOperator (greenSum R₁ (adjoint R₂))
      (.const ℝ (s.path κ z))) (continuous_greenOperator_const continuous_const hc) (fun z => ?_)
        (z₀ := 0) (by rwa [CoupledEnd.path_zero]) z
    rcases eq_or_ne z 0 with rfl | h0
    · rw [CoupledEnd.path_zero]
      exact isBelow_of_isInvertible h4
    · rw [CoupledEnd.path, greenOperator_coupling]
      exact h.isBelow _ ⟨mul_pos (unitInterval.pos_iff_ne_zero.2 h0) hκ,
        mul_le_of_le_one_left hκ.le z.2.2⟩
  · rw [CoupledEnd.path_one, greenOperator_coupling]
    exact h.isLinearBeside

namespace IsCoupledLine

variable {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁} {b₂ : ℝ →ᵇ H₂ →L[ℝ] H₂}
  {N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂} {m : ℕ} {a : Fin m → SquarePaths H₂} {c : ℤ}
  {τ : BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂))) (SquarePaths (WithLp 2 (H₁ × H₂)))}

private theorem withColumns_elim {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : E →L[ℝ] F) (c : Fin 0 → F) :
    withColumns K c = withoutBorder K :=
  eq_of_corner_eq (corner_withColumns K c)

private theorem corner_fst_mem (h : IsCoupledLine σ R₁ R₂ R' J C κ s t β' b₁ b₂ N N' a) :
    greenOperator R₁ b₁ ∈ greenHull σ R₁ s.β₁ t.β₁ :=
  subset_hull _ ⟨b₁, h.tendsto_fst_atBot, h.tendsto_fst_atTop, rfl⟩

private theorem corner_snd_mem (h : IsCoupledLine σ R₁ R₂ R' J C κ s t β' b₁ b₂ N N' a) :
    greenOperator (adjoint R₂) (adjointTerm b₂) ∈
      greenHull σ (adjoint R₂) (adjoint s.β₂) (adjoint t.β₂) := by
  have h1 := (adjoint (𝕜 := ℝ) (E := H₂) (F := H₂)).continuous
  exact subset_hull _ ⟨adjointTerm b₂, (h1.tendsto _).comp h.tendsto_snd_atBot,
    (h1.tendsto _).comp h.tendsto_snd_atTop, rfl⟩

/-- **The sign of a coupled operator** if both operators have a further equation. -/
theorem eq_of_equation {a : Fin 0 → SquarePaths H₂} {w : SquarePaths H₂}
    (h : IsCoupledLine σ R₁ R₂ R' J C κ s t β' b₁ b₂ N N' a) (hκ : 0 < κ)
    (hc : IsRatioBeside σ (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) (t.path κ) β' τ c)
    {S₁ : SquarePaths H₁ × (Fin 0 → ℝ) →L[ℝ] SquarePaths H₁ × (Fin 1 → ℝ)}
    {S₂ : SquarePaths H₂ × (Fin 0 → ℝ) →L[ℝ] SquarePaths H₂ × (Fin 1 → ℝ)}
    (hS₁ : corner S₁ = greenOperator R₁ b₁) (i₁ : S₁.IsInvertible)
    (hS₂ : ∀ x, S₂ x = (greenOperator R₂ b₂ x.1, fun _ => ⟪w, R₂ x.1⟫)) (i₂ : S₂.IsInvertible)
    (hw : ∀ e g, ∀ r : ℝ, S₁ (e, 0) = (0, 1) →
      greenOperator (adjoint R₂) (adjointTerm b₂) g + r • w = κ • N (R₁ e) → r < 0) :
    τ (greenTogether S₁ (withColumns (greenOperator (adjoint R₂) (adjointTerm b₂))
      fun _ : Fin 1 => w)) = c := by
  obtain ⟨D, ς, hς, h0, h1⟩ := hc
  obtain ⟨S₂', hS₂'⟩ : ∃ S₂', S₂' = withColumns (greenOperator (adjoint R₂) (adjointTerm b₂))
    fun _ : Fin 1 => w := ⟨_, rfl⟩
  have hS : AreAdjoint R₂ b₂ S₂ S₂' := ⟨fun i => i.elim0, fun _ => w,
    fun x => (hS₂ x).trans (by simp), fun x => Prod.ext (by simp [hS₂']) (Subsingleton.elim _ _)⟩
  obtain ⟨⟨e, x⟩, he⟩ := i₁.surjective (0, 1)
  obtain rfl : x = 0 := Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := (hS.isInvertible i₂).surjective (κ • N (R₁ e), 0)
  have hy1 := congrArg Prod.fst hy
  have h2 := lpProd_coupledOperator (R₁ := R₁) (R₂ := R₂) (N := N) (N' := N') (b₁ := b₁)
    (b₂ := b₂) (κ := κ) e 0
  have m₁ : corner S₁ ∈ greenHull σ R₁ s.β₁ t.β₁ := hS₁ ▸ h.corner_fst_mem
  have m₂ : corner S₂' ∈ greenHull σ (adjoint R₂) (adjoint s.β₂) (adjoint t.β₂) :=
    hS.corner_snd ▸ h.corner_snd_mem
  have h4 : (fun z => greenHull σ (greenSum R₁ (adjoint R₂)) (s.path κ z) (t.path κ z)) =
      fun z : unitInterval => greenHull σ (greenSum R₁ (adjoint R₂))
        (lineMap (termSum s.β₁ (adjoint s.β₂)) (s.path κ 1) (z : ℝ))
        (lineMap (termSum t.β₁ (adjoint t.β₂)) (t.path κ 1) (z : ℝ)) := funext fun z => by
    rw [path_eq_lineMap s, path_eq_lineMap t, CoupledEnd.path_zero, CoupledEnd.path_zero]
  have h4 := h4 ▸ hς
  obtain ⟨h5, h6⟩ := h4.eq_greenTogether_of_coupled m₁ m₂ i₁ (hS.isInvertible i₂) h.mem_greenHull he
    (b := y) (by rw [h2]; exact hy1.trans (by simp))
      (hw e y.1 (y.2 0) he (Eq.trans (by simp [hS₂']) hy1)) fun z hz => by
        rw [hS₁, hS.corner_snd, lineMap_coupledOperator]
        have h7 := isBelow_corner (h.isBelow _ ⟨mul_pos (unitInterval.pos_iff_ne_zero.2 hz) hκ,
          mul_le_of_le_one_left hκ.le z.2.2⟩)
        rwa [corner_withColumns] at h7
  have h7 := h0 (greenTogether S₁ S₂')
    (by rw [CoupledEnd.path_zero, CoupledEnd.path_zero]; exact corner_greenTogether_mem m₁ m₂)
    (isInvertible_carried (isInvertible_together i₁ (hS.isInvertible i₂)))
  have h8 := h.isLinearBeside
  rw [withColumns_elim] at h8
  have h9 := h1 (S := withoutBorder (coupledOperator R₁ R₂ N N' b₁ b₂ κ)) .zero .zero
    h.mem_greenHull (isInvertible_withoutBorder h5) h8
  have h10 := (h7.trans (one_mul _)).symm.trans (h6.symm.trans h9)
  subst hS₂'
  exact h10

/-- The signs of coupled operators if only the second one has further equations. -/
private theorem eq_of_even (h : IsCoupledLine σ R₁ R₂ R' J C κ s t β' b₁ b₂ N N' a) (hκ : 0 < κ)
    (hc : IsRatioBeside σ (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) (t.path κ) β' τ c)
    {n : ℕ} (hn : Even n) {S₂ : SquarePaths H₂ × (Fin 0 → ℝ) →L[ℝ] SquarePaths H₂ × (Fin n → ℝ)}
    {S₂' : SquarePaths H₂ × (Fin n → ℝ) →L[ℝ] SquarePaths H₂ × (Fin 0 → ℝ)}
    {K : ℝ → SquarePaths (WithLp 2 (H₁ × H₂)) × (Fin (0 + n) → ℝ) →L[ℝ]
      SquarePaths (WithLp 2 (H₁ × H₂)) × (Fin (0 + 0) → ℝ)}
    (i₁ : (greenOperator R₁ b₁).IsInvertible) (hS₂ : AreAdjoint R₂ b₂ S₂ S₂') (i₂ : S₂.IsInvertible)
    (hK : corner (K κ) = coupledOperator R₁ R₂ N N' b₁ b₂ κ)
    (hKz : ∀ z, lineMap (greenTogether (withoutBorder (greenOperator R₁ b₁)) S₂') (K κ) z =
      K (z * κ)) (hb : ∀ z ∈ Ioc 0 κ, IsBelow (K z))
    (hl : IsLinearBeside (greenSum R₁ (adjoint R₂)) R' J C β' (K κ)) :
    τ (greenTogether (withoutBorder (greenOperator R₁ b₁)) S₂') = c := by
  refine hc.eq_of_isBelow (path_eq_lineMap s κ) (path_eq_lineMap t κ)
    ((zero_add n).symm ▸ hn) .zero ?_ (isInvertible_carried
      (isInvertible_together (isInvertible_withoutBorder i₁) (hS₂.isInvertible i₂)))
    (hK ▸ h.mem_greenHull) (fun z hz => ?_) hl
  · rw [CoupledEnd.path_zero, CoupledEnd.path_zero]
    exact corner_greenTogether_mem h.corner_fst_mem (hS₂.corner_snd ▸ h.corner_snd_mem)
  · rw [hKz]
    exact hb _ ⟨mul_pos (unitInterval.pos_iff_ne_zero.2 hz) hκ,
      mul_le_of_le_one_left hκ.le z.2.2⟩

/-- **The sign of a coupled operator** if both operators are invertible. -/
theorem eq_of_isInvertible {a : Fin 0 → SquarePaths H₂}
    (h : IsCoupledLine σ R₁ R₂ R' J C κ s t β' b₁ b₂ N N' a) (hκ : 0 < κ)
    (hc : IsRatioBeside σ (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) (t.path κ) β' τ c)
    (i₁ : (greenOperator R₁ b₁).IsInvertible) (i₂ : (greenOperator R₂ b₂).IsInvertible) :
    τ (greenTogether (withoutBorder (greenOperator R₁ b₁))
      (withoutBorder (greenOperator (adjoint R₂) (adjointTerm b₂)))) = c := by
  have h1 := h.isLinearBeside
  have h2 := h.isBelow
  simp only [withColumns_elim] at h1 h2
  refine h.eq_of_even hκ hc .zero (K := fun z => withoutBorder (coupledOperator R₁ R₂ N N' b₁ b₂ z))
    i₁ (S₂ := withoutBorder (greenOperator R₂ b₂))
    ⟨fun i => i.elim0, fun i => i.elim0, fun x => ?_, fun x => ?_⟩
    (isInvertible_withoutBorder i₂) rfl (fun z => ?_) h2 h1
  · exact Prod.ext (by simp [withoutBorder]) (Subsingleton.elim _ _)
  · exact Prod.ext (by simp [withoutBorder]) (Subsingleton.elim _ _)
  · rw [← lineMap_coupledOperator, greenTogether_eq_withoutBorder, lineMap_apply_module',
      lineMap_apply_module']
    exact eq_of_corner_eq rfl

/-- **The sign of a coupled operator** if the second operator has two further equations. -/
theorem eq_of_columns {a : Fin 2 → SquarePaths H₂}
    (h : IsCoupledLine σ R₁ R₂ R' J C κ s t β' b₁ b₂ N N' a) (hκ : 0 < κ)
    (hc : IsRatioBeside σ (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) (t.path κ) β' τ c)
    {S₂ : SquarePaths H₂ × (Fin 0 → ℝ) →L[ℝ] SquarePaths H₂ × (Fin 2 → ℝ)}
    (i₁ : (greenOperator R₁ b₁).IsInvertible)
    (hS₂ : ∀ x, S₂ x = (greenOperator R₂ b₂ x.1, fun i => ⟪a i, R₂ x.1⟫)) (i₂ : S₂.IsInvertible) :
    τ (greenTogether (withoutBorder (greenOperator R₁ b₁))
      (withColumns (greenOperator (adjoint R₂) (adjointTerm b₂)) a)) = c := by
  refine h.eq_of_even hκ hc even_two (K := fun z => withColumns (coupledOperator R₁ R₂ N N' b₁ b₂ z)
    fun i => (lpProd H₁ H₂ volume).symm (0, a i)) i₁ ⟨fun i => i.elim0, a,
      fun x => (hS₂ x).trans (by simp), fun x => Prod.ext (by simp) (Subsingleton.elim _ _)⟩ i₂
      (corner_withColumns (coupledOperator R₁ R₂ N N' b₁ b₂ κ)
        fun i => (lpProd H₁ H₂ volume).symm (0, a i)) (fun z => ?_) h.isBelow h.isLinearBeside
  rw [← lineMap_coupledOperator, greenTogether_withColumns]
  exact lineMap_withColumns _ _ _ _

end IsCoupledLine

end FurtherProofs.InstantonKnot
