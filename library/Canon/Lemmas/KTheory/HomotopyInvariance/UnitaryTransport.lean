/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.HomotopyInvariance.FrameTransport
import Canon.Lemmas.KTheory.Transgression.StrongUnitaryGroup

/-!
# Unitary operators along a homotopy

Let frames of a twisting be moved along an equivariant homotopy, compatibly with the unitary group
but not with the group that acts on the spaces.  The translate of a moved frame and the moved
translate differ by a unitary operator.  These operators can be chosen continuously in all
parameters, equal to the identity at the time zero.

## Main definitions

* `KTheory.CompactOperatorBundle.conjugate`: an operator in the coordinates of another frame.

## Main results

* `KTheory.CompactOperatorBundle.exists_unitary_transport`: the operators at all times.
-/

open Set Topology unitInterval Supplements

noncomputable section

namespace KTheory.CompactOperatorBundle

section conjugate

variable {G Y H P Z : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Z]
  (τ : CompactOperatorBundle G Y H P)

open Classical in
/-- The operator that is `A` in the coordinates of the frame `r`, in the coordinates of the frame
`p`. -/
def conjugate (r p : P) (A : unitary (H →L[ℂ] H)) : unitary (H →L[ℂ] H) :=
  if h : ∃ u, τ.act r u = p then star h.choose * A * h.choose else 1

theorem conjugate_act (r : P) (u A : unitary (H →L[ℂ] H)) :
    τ.conjugate r (τ.act r u) A = star u * A * u := by
  have h : ∃ v, τ.act r v = τ.act r u := ⟨u, rfl⟩
  obtain ⟨θ, hθ⟩ := τ.exists_phase_of_act_eq h.choose_spec
  have h' : phase θ * star (phase θ * u) = star u := by
    rw [← mul_phase, star_mul, mul_assoc, Unitary.star_mul_self, mul_one]
  rw [conjugate, dif_pos h, hθ, mul_phase_mul, ← mul_assoc, ← mul_assoc, h']

theorem isStrongOn_conjugate {r p : Z → P} {A : Z → unitary (H →L[ℂ] H)} {s : Set Z}
    (hs : IsOpen s) (hr : ContinuousOn r s) (hp : ContinuousOn p s) (hA : IsStrongOn A s)
    (h : ∀ z ∈ s, τ.proj (p z) = τ.proj (r z)) :
    IsStrongOn (fun z => τ.conjugate (r z) (p z) (A z)) s := fun x z hz => by
  obtain ⟨O, hO, hzO, hOs, u, hu, hu'⟩ := τ.exists_act_lift_near hs hp hr h hz
  refine (ContinuousOn.continuousAt (s := O) ?_ (hO.mem_nhds hzO)).continuousWithinAt
  refine IsStrongOn.congr ((hu.star.mul (hA.mono hOs)).mul hu) (fun y hy => ?_) x
  rw [← hu' y hy, conjugate_act]

end conjugate

variable {G B Y H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace B] [MulAction G B] [ContinuousSMul G B] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G Y H P)

/-- **The unitary operators at all times of a homotopy.** -/
theorem exists_unitary_transport [NormalSpace (G × B)] [ParacompactSpace (G × B)]
    [LindelofSpace (G × B)] {f₀ f₁ : EquivariantMap G B Y} {F : f₀.1.Homotopy f₁.1}
    (hF : ∀ (g : G) t b, F (t, g • b) = g • F (t, b)) {S : τ.PullbackFrames f₀ × I → P}
    (hS : Continuous S) (hS₀ : ∀ q, S (q, 0) = q.1.2)
    (hSp : ∀ q t, τ.proj (S (q, t)) = F (t, q.1.1))
    (hSa : ∀ q u t, S ((τ.pullback f₀).act q u, t) = τ.act (S (q, t)) u) :
    ∃ W : (G × τ.PullbackFrames f₀) × I → unitary (H →L[ℂ] H), IsStrongOn W univ ∧
      (∀ z, W (z, 0) = 1) ∧
      (∀ g q t, τ.act (S (q, t)) (W ((g, q), t)) = g • S (g⁻¹ • q, t)) ∧
      ∀ g q u t, W ((g, (τ.pullback f₀).act q u), t) = star u * W ((g, q), t) * u := by
  classical
  let T := τ.pullback f₀
  let E := {e : ((G × τ.PullbackFrames f₀) × I) × StrongUnitary H //
    τ.act (S (e.1.1.2, e.1.2)) e.2.out = e.1.1.1 • S (e.1.1.1⁻¹ • e.1.1.2, e.1.2)}
  let b : E → G × τ.PullbackFrames f₀ := fun e => e.1.1.1
  let h : E → I := fun e => e.1.1.2
  let π : G × τ.PullbackFrames f₀ → G × B := fun z => (z.1, z.2.1.1)
  have hc : ∀ u v : unitary (H →L[ℂ] H), u * (star u * v) = v := fun u v => by
    rw [← mul_assoc, Unitary.mul_star_self, one_mul]
  have hc' : ∀ u v : unitary (H →L[ℂ] H), star u * (u * v) = v := fun u v => by
    rw [← mul_assoc, Unitary.star_mul_self, one_mul]
  have hact : ∀ (e : E) u, τ.act (S (T.act (b e).2 u, h e)) (star u * e.1.2.out * u) =
      (b e).1 • S ((b e).1⁻¹ • T.act (b e).2 u, h e) := fun e u => by
    rw [hSa, τ.act_mul, ← mul_assoc, ← mul_assoc, Unitary.mul_star_self, one_mul, ← τ.act_mul,
      T.smul_act, hSa, τ.smul_act]
    exact congrArg (fun p => τ.act p u) e.2
  let a : unitary (H →L[ℂ] H) → E → E := fun u e =>
    ⟨((((b e).1, T.act (b e).2 u), h e), .mk (star u * e.1.2.out * u)), hact e u⟩
  have hb : Continuous b := continuous_subtype_val.fst.fst
  have hh : Continuous h := continuous_subtype_val.fst.snd
  have hπ : Continuous π := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).fst
  have hloc : ∀ (m : G × B) (t : I), ∃ (O : Set (G × B)) (J : Set I) (T : E → I → E), IsOpen O ∧
      m ∈ O ∧ IsOpen J ∧ t ∈ J ∧ IsTransport b h a (π ⁻¹' O) J T := by
    intro m t
    obtain ⟨U, hU, hm, r, hr, hrp⟩ := T.exists_section m.2
    have hU' : IsOpen {z : (G × B) × I | z.1.2 ∈ U} := hU.preimage continuous_fst.snd
    have hr' : ContinuousOn (fun z : (G × B) × I => r z.1.2) {z | z.1.2 ∈ U} :=
      hr.comp continuous_fst.snd.continuousOn fun z hz => hz
    obtain ⟨O', hO', hmO', hOU, V, hV, hV'⟩ := τ.exists_act_lift_near hU'
      (f := fun z => z.1.1 • S (z.1.1⁻¹ • r z.1.2, z.2)) (g := fun z => S (r z.1.2, z.2))
      (y₀ := (m, t)) (τ.continuous_smul.comp_continuousOn (continuous_fst.fst.continuousOn.prodMk
        (hS.comp_continuousOn ((T.continuous_smul.comp_continuousOn
          (continuous_fst.fst.inv.continuousOn.prodMk hr')).prodMk continuous_snd.continuousOn))))
      (hS.comp_continuousOn (hr'.prodMk continuous_snd.continuousOn)) (fun z hz => by
        rw [τ.proj_smul, hSp, hSp, ← hF]
        exact congrArg (fun c => F (z.2, c)) (smul_inv_smul _ _)) hm
    obtain ⟨O, J, hO, hJ, hmO, ht, hOJ⟩ := isOpen_prod_iff.1 hO' m t hmO'
    have hact' : ∀ e v t, (π (b e), t) ∈ O' → T.act (r (π (b e)).2) v = (b e).2 →
        τ.act (S ((b e).2, t)) (star v * V (π (b e), t) * v) =
          (b e).1 • S ((b e).1⁻¹ • (b e).2, t) := fun e v t ht hv => by
      rw [← hv, hSa, τ.act_mul, mul_assoc, hc, ← τ.act_mul, hV' _ ht, ← τ.smul_act, ← hSa,
        ← T.smul_act]
    -- the operator at the time `t`
    let w : E → I → unitary (H →L[ℂ] H) := fun e t =>
      T.conjugate (r (π (b e)).2) (b e).2 (V (π (b e), t) * star (V (π (b e), h e))) * e.1.2.out
    have hw : ∀ e t, π (b e) ∈ O → h e ∈ J → t ∈ J → ∃ v θ, T.act (r (π (b e)).2) v = (b e).2 ∧
        e.1.2.out = phase θ * (star v * V (π (b e), h e) * v) ∧
        w e t = phase θ * (star v * V (π (b e), t) * v) := fun e t he hs ht => by
      have hs' := hOJ (mk_mem_prod he hs)
      obtain ⟨v, hv⟩ := T.exists_act_eq (r (π (b e)).2) (b e).2 (hrp _ (hOU hs'))
      obtain ⟨θ, hθ⟩ := τ.exists_phase_of_act_eq (e.2.trans (hact' e v _ hs' hv).symm)
      refine ⟨v, θ, hv, hθ, ?_⟩
      simp only [w]
      rw [hθ, ← hv, conjugate_act, mul_phase_mul]
      simp only [mul_assoc, hc, hc']
    have hw' : ∀ e t, π (b e) ∈ O → h e ∈ J → t ∈ J →
        τ.act (S ((b e).2, t)) (w e t) = (b e).1 • S ((b e).1⁻¹ • (b e).2, t) :=
      fun e t he hs ht => by
        obtain ⟨v, θ, hv, -, hwt⟩ := hw e t he hs ht
        rw [hwt, τ.act_phase_mul, hact' e v t (hOJ (mk_mem_prod he ht)) hv]
    let K : E → I → E := fun e t =>
      if h : τ.act (S ((b e).2, t)) (w e t) = (b e).1 • S ((b e).1⁻¹ • (b e).2, t) then
        ⟨((b e, t), .mk (w e t)), h⟩ else e
    have hK : ∀ e t, π (b e) ∈ O → h e ∈ J → t ∈ J → (K e t).1 = ((b e, t), .mk (w e t)) :=
      fun e t he hs ht => by simp only [K, dif_pos (hw' e t he hs ht)]
    refine ⟨O, J, K, hO, hmO, hJ, ht, ⟨?_, fun e t he hs ht => ?_, fun e t he hs ht => ?_,
      fun e he hs => Subtype.ext ?_, fun u e t he hs ht => Subtype.ext ?_⟩⟩
    · have hD : IsOpen {z : E × I | b z.1 ∈ π ⁻¹' O ∧ h z.1 ∈ J ∧ z.2 ∈ J} :=
        ((hO.preimage hπ).preimage (hb.comp continuous_fst)).inter
          ((hJ.preimage (hh.comp continuous_fst)).inter (hJ.preimage continuous_snd))
      have hbπ : Continuous fun z : E × I => π (b z.1) := hπ.comp (hb.comp continuous_fst)
      have hws : IsStrongOn (fun z : E × I => w z.1 z.2)
          {z | b z.1 ∈ π ⁻¹' O ∧ h z.1 ∈ J ∧ z.2 ∈ J} := by
        refine (T.isStrongOn_conjugate hD (hr.comp hbπ.snd.continuousOn fun z hz =>
            hOU (hOJ (mk_mem_prod hz.1 hz.2.1))) (hb.comp continuous_fst).snd.continuousOn
          ((hV.comp (hbπ.prodMk continuous_snd).continuousOn fun z hz =>
            hOJ (mk_mem_prod hz.1 hz.2.2)).mul
            (hV.comp (hbπ.prodMk (hh.comp continuous_fst)).continuousOn fun z hz =>
              hOJ (mk_mem_prod hz.1 hz.2.1)).star)
          fun z hz => (hrp _ (hOU (hOJ (mk_mem_prod hz.1 hz.2.1)))).symm).mul fun x => ?_
        exact (StrongUnitary.continuous_iff.1
          (continuous_subtype_val.comp continuous_fst).snd x).continuousOn
      refine IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr
        (f := fun z : E × I => ((b z.1, z.2), StrongUnitary.mk (w z.1 z.2))) ?_
        fun z hz => hK _ _ hz.1 hz.2.1 hz.2.2)
      exact ((hb.comp continuous_fst).prodMk continuous_snd).continuousOn.prodMk
        (continuousOn_iff_continuous_domRestrict.2 (StrongUnitary.continuous_iff.2 fun x =>
          continuousOn_iff_continuous_domRestrict.1 (hws x)))
    · exact congrArg (fun z => z.1.1) (hK e t he hs ht)
    · exact congrArg (fun z => z.1.2) (hK e t he hs ht)
    · obtain ⟨v, θ, -, hv, hv'⟩ := hw e _ he hs hs
      rw [hK e _ he hs hs, hv', ← hv]
      rfl
    · obtain ⟨v, -, hv, -⟩ := hw e t he hs ht
      rw [hK (a u e) t he hs ht]
      change _ = ((((K e t).1.1.1.1, T.act (K e t).1.1.1.2 u), (K e t).1.1.2),
        StrongUnitary.mk (star u * (K e t).1.2.out * u))
      rw [hK e t he hs ht]
      refine Prod.ext rfl (congrArg StrongUnitary.mk ?_)
      change T.conjugate (r (π (b e)).2) (T.act (b e).2 u) _ * (star u * e.1.2.out * u) =
        star u * (T.conjugate (r (π (b e)).2) (b e).2 _ * e.1.2.out) * u
      rw [← hv, T.act_mul, conjugate_act, conjugate_act]
      simp only [star_mul, mul_assoc, hc]
      rfl
  let x : G × τ.PullbackFrames f₀ → E := fun z => ⟨((z, 0), .mk 1), by
    change τ.act (S (z.2, 0)) 1 = z.1 • S (z.1⁻¹ • z.2, 0)
    rw [τ.act_one, hS₀, hS₀]
    exact (smul_inv_smul _ _).symm⟩
  have hx : Continuous x :=
    ((continuous_id.prodMk continuous_const).prodMk continuous_const).subtype_mk _
  have h1 : ∀ u : unitary (H →L[ℂ] H), star u * 1 * u = 1 := fun u => by
    rw [mul_one, Unitary.star_mul_self]
  obtain ⟨L, hL, hL₀, hLb, hLh, hLa⟩ := exists_lift_of_isTransport (a := a) hπ hb hh
    (fun _ _ => rfl) (fun _ _ => rfl) hloc hx (fun _ => rfl)
    (c := fun u z => (z.1, T.act z.2 u)) fun u z =>
      Subtype.ext (Prod.ext rfl (congrArg StrongUnitary.mk (h1 u).symm))
  have hE : ∀ (e : E) z t, b e = z → h e = t →
      τ.act (S (z.2, t)) e.1.2.out = z.1 • S (z.1⁻¹ • z.2, t) := by
    rintro e _ _ rfl rfl
    exact e.2
  exact ⟨fun z => (L z).1.2.out, fun x => (StrongUnitary.continuous_iff.1
    (continuous_subtype_val.comp hL).snd x).continuousOn,
    fun z => congrArg (fun e : E => e.1.2) (hL₀ z),
    fun g q t => hE _ (g, q) t (hLb ((g, q), t)) (hLh ((g, q), t)),
    fun g q u t => congrArg (fun e : E => e.1.2) (hLa u (g, q) t)⟩

end KTheory.CompactOperatorBundle
