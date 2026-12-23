import Canon.Lemmas.FurtherTheorems.KitaevVacuum.GroundState

/-!
# The ground state grown from the vacuum as a sum over the gauge group

The gauge transformations at the vertices generate a finite group of permutations of the labellings
of the edges.  The vector `ξ₀ = ∏_v A_v |e⟩` is the average of the basis vectors to which this group
carries the vacuum `|e⟩`.

## Main results

* `FurtherTheorems.KitaevVacuum.groundState_eq_average`: the ground state as this average.
-/

namespace FurtherTheorems.KitaevVacuum

open CombinatorialMapB Quantum Quantum.GaugeCut

variable {D V E F : Type*} [Finite D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (M : CombinatorialMapB D V E F) (o : {dir : E → D // ∀ e, M.edge (dir e) = e})
  {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- `FurtherTheorems.KitaevVacuum.groundState` is the average of `h|e⟩` over the group `𝒢` that the
gauge transformations at the vertices generate: `∏_v A_v |e⟩ = |𝒢|⁻¹ ∑_{h ∈ 𝒢} h|e⟩`, where `|e⟩` is
the labelling of all edges by the identity. -/
theorem groundState_eq_average (𝒢 : Subgroup (Equiv.Perm (E → G))) [Fintype 𝒢]
    (h𝒢 : 𝒢 = Subgroup.closure {h | ∃ v g, ∀ x, h x = M.gaugeTransform o v g x}) :
    groundState M o G =
      (Fintype.card 𝒢 : ℂ)⁻¹ • ∑ h : 𝒢, EuclideanSpace.single (h.1 1) (1 : ℂ) := by
  -- the average of a vector over the group
  let a : EuclideanSpace ℂ (E → G) → (E → G) → ℂ := fun φ x =>
    (Fintype.card 𝒢 : ℂ)⁻¹ * ∑ h : 𝒢, φ.ofLp (h.1 x)
  -- the gauge transformations are in the group
  have hmem : ∀ (v : V) (g : G), ∃ h : 𝒢, ∀ x, h.1 x =
      GaugeCut.gauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e)))
        (Pi.mulSingle v g) x := fun v g => by
    have hone : ∀ x : E → G, GaugeCut.gauge (fun e => M.vert (o.1 e))
        (fun e => M.vert (M.flip (o.1 e))) (1 : V → G) x = x := fun x =>
      funext fun e => by simp [GaugeCut.gauge]
    let k : Equiv.Perm (E → G) :=
      ⟨GaugeCut.gauge _ _ (Pi.mulSingle v g), GaugeCut.gauge _ _ (Pi.mulSingle v g)⁻¹,
        fun x => by rw [gauge_gauge, inv_mul_cancel, hone],
        fun x => by rw [gauge_gauge, mul_inv_cancel, hone]⟩
    exact ⟨⟨k, h𝒢 ▸ Subgroup.subset_closure
      ⟨v, g, fun x => (M.gaugeTransform_eq_gauge o v g x).symm⟩⟩, fun x => rfl⟩
  -- the average does not see the vertex terms
  have ha : a (groundState M o G) = a (EuclideanSpace.single 1 1) := by
    let P : (EuclideanSpace ℂ (E → G) →L[ℂ] EuclideanSpace ℂ (E → G)) → Prop := fun T =>
      ∀ φ, a (T φ) = a φ
    have hP : P (Finset.univ.noncommProd (M.quantumDoubleVertexTerm o G)
        (fun v _ w _ _ => M.commute_quantumDoubleVertexTerm o v w)) := by
      refine Finset.noncommProd_induction _ _ _ P (fun S T hS hT φ => (hS _).trans (hT φ))
        (fun φ => rfl) fun v _ φ => funext fun x => ?_
      change _ * _ = _ * _
      congr 1
      simp only [quantumDoubleVertexTerm_apply]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hg : ∀ g : G, ∑ h : 𝒢, φ.ofLp (GaugeCut.gauge (fun e => M.vert (o.1 e))
          (fun e => M.vert (M.flip (o.1 e))) (Pi.mulSingle v g) (h.1 x)) =
            ∑ h : 𝒢, φ.ofLp (h.1 x) := fun g => by
        obtain ⟨k, hk⟩ := hmem v g
        simp only [← hk]
        exact Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun h => rfl
      rw [Finset.sum_congr rfl fun g _ => hg g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    exact hP _
  -- the ground state is its own average
  have hinv : ∀ h ∈ 𝒢, ∀ x, (groundState M o G).ofLp (h x) = (groundState M o G).ofLp x := by
    intro h hh
    rw [h𝒢] at hh
    induction hh using Subgroup.closure_induction with
    | mem h hh =>
      obtain ⟨v, g, hg⟩ := hh
      intro x
      rw [hg, gaugeTransform_eq_gauge]
      exact (M.quantumDoubleVertexTerm_apply_eq_self_iff o v _).1
        (quantumDoubleVertexTerm_groundState M o v) g x
    | one => exact fun x => rfl
    | mul h k _ _ hh hk => exact fun x => (hh (k x)).trans (hk x)
    | inv h _ hh => exact fun x => by rw [← hh, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  ext x
  have hx := congrFun ha x
  simp only [a, hinv _ (Subtype.prop _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hx
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at hx
  rw [hx, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv 𝒢) _ _ fun h => ?_
  simp only [PiLp.single_apply, Equiv.inv_apply, InvMemClass.coe_inv]
  refine if_congr ?_ rfl rfl
  rw [Equiv.Perm.eq_inv_iff_eq]

end FurtherTheorems.KitaevVacuum
