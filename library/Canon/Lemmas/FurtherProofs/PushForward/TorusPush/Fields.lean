/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Near
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.FrameMap
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.UnitalClass

/-!
# Fields of projections along frames

A continuous field of projections takes functions to fields of operators, and homotopies of fields
to homotopies of maps.  A compact operator at the frames of one family over a map is a field at the
frames of another.

## Main definitions

* `KTheory.projectionMap`: the functions times a field of projections.

## Main results

* `KTheory.CompactOperatorBundle.exists_frameField`: the change of the frames.
-/

noncomputable section

open Filter Topology
open scoped ZeroAtInfty

namespace KTheory

section Projections

variable {X Y Ω B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Ω]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  (m : CocompactMap Ω Y) {L : Ω → B} (hL : Continuous L) (hi : ∀ q, L q * L q = L q)
  (hb : ∀ q, ‖L q‖ ≤ 1)

/-- **The functions times a field of projections**, for a proper map to the space of the
functions. -/
def projectionMap : C₀(Y, ℂ) →ₙₐ[ℂ] C₀(Ω, B) where
  toFun f := ⟨⟨fun q => f (m q) • L q, ((map_continuous f).comp (map_continuous m)).smul hL⟩, by
    refine squeeze_zero_norm (fun q => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.1 ((zero_at_infty f).comp (cocompact_tendsto m)))
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb q)⟩
  map_smul' c f := ZeroAtInftyContinuousMap.ext fun q => mul_smul c (f (m q)) (L q)
  map_zero' := ZeroAtInftyContinuousMap.ext fun q => zero_smul ℂ (L q)
  map_add' f g := ZeroAtInftyContinuousMap.ext fun q => add_smul (f (m q)) (g (m q)) (L q)
  map_mul' f g := ZeroAtInftyContinuousMap.ext fun q => by
    change (f (m q) * g (m q)) • L q = (f (m q) • L q) * (g (m q) • L q)
    rw [smul_mul_smul_comm, hi]

@[simp]
theorem projectionMap_apply (f : C₀(Y, ℂ)) (q : Ω) :
    projectionMap m hL hi hb f q = f (m q) • L q := rfl

/-- **Homotopies of fields of projections.** -/
theorem continuous_projectionMap {L : X → Ω → B} (hL : Continuous fun p : X × Ω => L p.1 p.2)
    (hi : ∀ t q, L t q * L t q = L t q) (hb : ∀ t q, ‖L t q‖ ≤ 1) (f : C₀(Y, ℂ)) :
    Continuous fun t =>
      projectionMap m (hL.comp (Continuous.prodMk_right t)) (hi t) (hb t) f := by
  refine continuous_iff_continuousAt.2 fun t₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨C, hC, hf⟩ := AlgAction.exists_isCompact_norm_lt
    (projectionMap (B := ℂ) (L := fun _ => 1) m continuous_const (by simp) (by simp) f)
    (by positivity : 0 < ε / 4)
  have h := hC.eventually_forall_of_forall_eventually (x₀ := t₀)
    (P := fun t q => ‖f (m q) • L t q - f (m q) • L t₀ q‖ < ε / 2) fun q _ => by
      have h : Continuous fun p : X × Ω => ‖f (m p.2) • L p.1 p.2 - f (m p.2) • L t₀ p.2‖ := by
        have h₁ : Continuous fun p : X × Ω => f (m p.2) :=
          (map_continuous f).comp ((map_continuous m).comp continuous_snd)
        exact ((h₁.smul hL).sub
          (h₁.smul (hL.comp (continuous_const.prodMk continuous_snd)))).norm
      exact h.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hε))
  filter_upwards [h] with t ht
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [dist_eq_norm]
  refine AlgAction.norm_zeroAtInfty_le (half_pos hε).le fun q => ?_
  by_cases hq : q ∈ C
  · exact (ht q hq).le
  · have hq' : ‖f (m q)‖ < ε / 4 := by simpa using hf q hq
    refine (norm_sub_le (f (m q) • L t q) (f (m q) • L t₀ q)).trans ?_
    rw [norm_smul, norm_smul]
    have h₁ := mul_le_of_le_one_right (norm_nonneg (f (m q))) (hb t q)
    have h₂ := mul_le_of_le_one_right (norm_nonneg (f (m q))) (hb t₀ q)
    linarith

end Projections

namespace CompactOperatorBundle

variable {G Z H P Ω : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Z] [MulAction G Z]
  [ContinuousSMul G Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G Z H P}
  [TopologicalSpace Ω] {E F : Ω → P}

/-- **The change of the frames** of a compact operator. -/
theorem exists_frameField (hE : Continuous E) (hF : Continuous F)
    (h : ∀ q, τ.proj (E q) = τ.proj (F q)) {T : H →L[ℂ] H} (hT : IsCompactOperator T) :
    ∃ L : Ω → (H →L[ℂ] H), Continuous L ∧ ∀ q (u : unitary (H →L[ℂ] H)), τ.act (F q) u = E q →
      L q = star (u : H →L[ℂ] H) * T * (u : H →L[ℂ] H) := by
  choose u hu using fun q => τ.exists_act_eq (F q) (E q) (h q).symm
  have hL : ∀ q (w : unitary (H →L[ℂ] H)), τ.act (F q) w = E q →
      star (u q : H →L[ℂ] H) * T * (u q : H →L[ℂ] H) =
        star (w : H →L[ℂ] H) * T * (w : H →L[ℂ] H) := fun q w hw => by
    obtain ⟨z, hz⟩ := (τ.act_eq_act_iff _ _ _).1 ((hu q).trans hw.symm)
    exact star_mul_mul_eq_of_eq_smul hz _
  refine ⟨fun q => star (u q : H →L[ℂ] H) * T * (u q : H →L[ℂ] H),
    continuous_iff_continuousAt.2 fun q₀ => ?_, hL⟩
  obtain ⟨O, hO, hq₀, -, w, hw, hwp⟩ := τ.exists_act_lift_near isOpen_univ hE.continuousOn
    hF.continuousOn (fun q _ => h q) (Set.mem_univ q₀)
  exact ((hw.continuousOn_conj (continuousOn_const (c := T)) fun _ => hT).congr fun q hq =>
    hL q _ (hwp q hq)).continuousAt (hO.mem_nhds hq₀)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Z] {J : Ω → Z} (hJ : IsOpenEmbedding J)
  (hE : Continuous E) (hp : ∀ q, τ.proj (E q) = J q) (m : CocompactMap Ω Y)

section

variable {L : Ω → H →L[ℂ] H} (hL : Continuous L) (hi : ∀ q, L q * L q = L q) (hb : ∀ q, ‖L q‖ ≤ 1)
  (hc : ∀ q, IsCompactOperator (L q))

/-- **The sections of functions times a field of projections** along frames. -/
def projectionPush : C₀(Y, ℂ) →ₙₐ[ℂ] τ.Sections :=
  alongFrames hJ hE hp (projectionMap m hL hi hb) fun f q => (hc q).smul (f (m q))

/-- The values at the frames. -/
@[simp]
theorem projectionPush_frame (f : C₀(Y, ℂ)) (q : Ω) :
    projectionPush hJ hE hp m hL hi hb hc f (E q) = f (m q) • L q :=
  alongFrames_frame hJ hE hp _ _ f q

/-- The values elsewhere. -/
theorem projectionPush_eq_zero (f : C₀(Y, ℂ)) {r : P} (h : τ.proj r ∉ Set.range J) :
    projectionPush hJ hE hp m hL hi hb hc f r = 0 :=
  alongFrames_eq_zero hJ hE hp _ _ f h

end

variable [IsTopologicalGroup G] [CompactSpace G] [MulAction G Ω] [MulAction G Y]
  [ContinuousSMul G Y] [LocallyCompactSpace Y] {π : G → unitary (H →L[ℂ] H)}
  (hJg : ∀ (g : G) q, J (g • q) = g • J q)
  (hEg : ∀ (g : G) q, g • E q = τ.act (E (g • q)) (π g))
  (hm : ∀ (g : G) q, m (g • q) = g • m q)

include hJg hEg hm in
/-- They are an equivariant map. -/
theorem isEquivariant_projectionPush {L : Ω → H →L[ℂ] H} (hL : Continuous L)
    (hi : ∀ q, L q * L q = L q) (hb : ∀ q, ‖L q‖ ≤ 1) (hc : ∀ q, IsCompactOperator (L q))
    (hLg : ∀ (g : G) q, L (g • q) = (π g : H →L[ℂ] H) * L q * star (π g : H →L[ℂ] H)) :
    ((AlgAction.trivialAction G ℂ).zeroAtInftySpace Y).IsEquivariant τ.sectionsAction
      (projectionPush hJ hE hp m hL hi hb hc) :=
  isEquivariant_alongFrames hJ hE hp _ _ hJg hEg fun g f q => by
    change f (g⁻¹ • m (g • q)) • L (g • q) =
      (π g : H →L[ℂ] H) * (f (m q) • L q) * star (π g : H →L[ℂ] H)
    rw [hm, inv_smul_smul, hLg, mul_smul_comm, smul_mul_assoc]

/-- **Homotopic fields of projections** give the same classes. -/
theorem k0Map_projectionPush_eq {L : ℝ → Ω → H →L[ℂ] H}
    (hL : Continuous fun p : ℝ × Ω => L p.1 p.2) (hi : ∀ t q, L t q * L t q = L t q)
    (hb : ∀ t q, ‖L t q‖ ≤ 1) (hc : ∀ t q, IsCompactOperator (L t q))
    (hLg : ∀ t (g : G) q, L t (g • q) = (π g : H →L[ℂ] H) * L t q * star (π g : H →L[ℂ] H))
    (s t : ℝ) :
    AlgAction.k0Map _ (isEquivariant_projectionPush hJ hE hp m hJg hEg hm
        (hL.comp (Continuous.prodMk_right s)) (hi s) (hb s) (hc s) (hLg s)) =
      AlgAction.k0Map _ (isEquivariant_projectionPush hJ hE hp m hJg hEg hm
        (hL.comp (Continuous.prodMk_right t)) (hi t) (hb t) (hc t) (hLg t)) :=
  AlgAction.k0Map_eq_of_homotopy
    (fun t => projectionPush hJ hE hp m (hL.comp (Continuous.prodMk_right t)) (hi t) (hb t) (hc t))
    (fun f => continuous_alongFrames hJ hE hp _ _ (continuous_projectionMap m hL hi hb f))
    (fun t => isEquivariant_projectionPush hJ hE hp m hJg hEg hm
        (hL.comp (Continuous.prodMk_right t)) (hi t) (hb t) (hc t) (hLg t)) s t

end CompactOperatorBundle

end KTheory

end
