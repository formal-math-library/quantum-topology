/-
Pairs of sheets with as few crossings as possible.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FewerCrossings

/-!
# Pairs of sheets with fewest crossings

In a simply connected manifold a transverse pair of sheets without spheres is changed off the edge
to one with as few crossings as possible, all of whose components meet the edge.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsMinimalPair`

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isMinimalPair`
* `FurtherTheorems.ZeroSurgery.exists_isLiftedPair_of_edge`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real
open Canon Canon.Sutured Canon.Sutured.Piece

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ φ' ψ : N → ℂ}

/-- A transverse pair of sheets without spheres, all of whose components meet the edge, with as few
crossings as possible. -/
structure IsMinimalPair (P : Piece N) (φ ψ : N → ℂ) : Prop where
  isTransversePair : P.IsTransversePair φ ψ
  sphereFree_left : SphereFree (P.sheet φ)
  sphereFree_right : SphereFree (P.sheet ψ)
  meetsEdge_left : P.MeetsEdge φ
  meetsEdge_right : P.MeetsEdge ψ
  not_hasFewerCrossings : ¬ HasFewerCrossings P φ ψ

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- A smaller sheet has no more crossings. -/
private theorem crossings_le (hp : P.IsTransversePair φ ψ) (hp' : P.IsTransversePair φ' ψ)
    (h : ∀ x ∈ P.sheet φ', φ' =ᶠ[𝓝 x] φ) : P.crossings φ' ψ ≤ P.crossings φ ψ := by
  have hsub : P.sheet φ' ∩ P.sheet ψ ⊆ P.sheet φ ∩ P.sheet ψ := fun x hx =>
    ⟨⟨hx.1.1, (h x hx.1).self_of_nhds ▸ hx.1.2⟩, hx.2⟩
  have hfin : (connectedComponentIn (P.sheet φ ∩ P.sheet ψ) '' (P.sheet φ ∩ P.sheet ψ)).Finite := by
    have : CompactSpace ↥(P.sheet φ ∩ P.sheet ψ) := isCompact_iff_compactSpace.1 hp.isCompact_inter
    refine (hp.oneManifoldBoundary.finite_components.image (image Subtype.val)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, mem_range_self (⟨x, hx⟩ : ↥(P.sheet φ ∩ P.sheet ψ)),
      (connectedComponentIn_eq_image hx).symm⟩
  refine ncard_le_ncard ?_ hfin
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, hsub hx, (connectedComponentIn_of_clopen hsub hp'.isCompact_inter.isClosed
    (fun z hz => ?_) hx).symm⟩
  filter_upwards [h z hz.1] with y hy hyφ using ⟨⟨hyφ.1.1, hy.trans hyφ.1.2⟩, hyφ.2⟩

variable [SigmaCompactSpace N] [SimplyConnectedSpace N]

/-- **A pair with fewest crossings.** -/
theorem exists_isMinimalPair (hN : IsOrientableManifold 3 N) (hp : P.IsTransversePair φ ψ)
    (hφ : SphereFree (P.sheet φ)) (hψ : SphereFree (P.sheet ψ)) :
    ∃ φ' ψ', IsMinimalPair P φ' ψ' ∧ EqOn φ' φ P.edge ∧ EqOn ψ' ψ P.edge ∧
      eulerCharacteristic ↥(P.sheet φ) + eulerCharacteristic ↥(P.sheet ψ) ≤
        eulerCharacteristic ↥(P.sheet φ') + eulerCharacteristic ↥(P.sheet ψ') := by
  classical
  have hex : ∃ n, ∃ φ' ψ' : N → ℂ, P.IsTransversePair φ' ψ' ∧ SphereFree (P.sheet φ') ∧
      SphereFree (P.sheet ψ') ∧ EqOn φ' φ P.edge ∧ EqOn ψ' ψ P.edge ∧
      eulerCharacteristic ↥(P.sheet φ) + eulerCharacteristic ↥(P.sheet ψ) ≤
        eulerCharacteristic ↥(P.sheet φ') + eulerCharacteristic ↥(P.sheet ψ') ∧
      P.crossings φ' ψ' = n :=
    ⟨_, φ, ψ, hp, hφ, hψ, fun _ _ => rfl, fun _ _ => rfl, le_rfl, rfl⟩
  obtain ⟨φ₁, ψ₁, hp₁, hφ₁, hψ₁, eφ₁, eψ₁, hχ₁, hn⟩ := Nat.find_spec hex
  obtain ⟨φ₂, hφ₂, mφ₂, fφ₂, eφ₂, hχφ, -, nφ₂, -⟩ := hp₁.isSheet_left.exists_meetsEdge hN hφ₁
  obtain ⟨ψ₂, hψ₂, mψ₂, fψ₂, eψ₂, hχψ, -, nψ₂, -⟩ := hp₁.isSheet_right.exists_meetsEdge hN hψ₁
  have hp₂ := hp₁.congr_left hφ₂ fun x hx => nφ₂ x hx.1
  have hp₃ := (hp₂.symm.congr_left hψ₂ fun x hx => nψ₂ x hx.1).symm
  have hle : P.crossings φ₂ ψ₂ ≤ Nat.find hex := by
    rw [← hn, crossings_comm]
    exact (crossings_le hp₂.symm hp₃.symm nψ₂).trans
      ((crossings_comm P ψ₁ φ₂).trans_le (crossings_le hp₁ hp₂ nφ₂))
  refine ⟨φ₂, ψ₂, ⟨hp₃, fφ₂, fψ₂, mφ₂, mψ₂, ?_⟩, eφ₂.trans eφ₁, eψ₂.trans eψ₁, by linarith⟩
  rintro ⟨φ₃, ψ₃, h1, h2, h3, h4, h5, h6, h7⟩
  exact Nat.find_min hex (h7.trans_le hle) ⟨φ₃, ψ₃, h1, h2, h3, h4.trans (eφ₂.trans eφ₁),
    h5.trans (eψ₂.trans eψ₁), by linarith, rfl⟩

/-- **A lift from the edge.**  Two sheets whose quotient has a lift on the connected edge are a
lifted pair with this lift there. -/
theorem exists_isLiftedPair_of_edge (hE : IsPreconnected P.edge) (hφ : P.IsSheet φ)
    (hψ : P.IsSheet ψ) {u : N → ℝ} (hu : ContinuousOn u P.edge)
    (heq : ∀ x ∈ P.edge, φ x = ψ x * (Circle.exp (2 * π * u x) : ℂ)) :
    ∃ v V, P.IsLiftedPair φ ψ v V ∧ EqOn v u P.edge := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hside := edge_subset_side (P := P)
  set g : N → Circle := fun x => sheetClass φ x / sheetClass ψ x
  have hg : ∀ x ∈ P.side, φ x = ψ x * g x := fun x hx => by
    rw [Circle.coe_div, coe_sheetClass (hφ.norm_eq_one x hx), coe_sheetClass (hψ.norm_eq_one x hx),
      mul_div_cancel₀]
    exact norm_ne_zero_iff.1 (by rw [hψ.norm_eq_one x hx]; exact one_ne_zero)
  have hexp : ∀ x ∈ P.edge, Circle.exp (2 * π * u x) = g x := fun x hx =>
    Circle.coe_injective (mul_left_cancel₀ (norm_ne_zero_iff.1 (by
      rw [hψ.norm_eq_one x (hside hx)]; exact one_ne_zero))
        ((heq x hx).symm.trans (hg x (hside hx))))
  obtain ⟨θ, hθ, hθg⟩ : HasLiftOn g P.side := HasLiftOn.side_of_edge P.continuous_height
    (hφ.continuousOn_sheetClass.div' hψ.continuousOn_sheetClass)
    ⟨fun x => 2 * π * u x, continuousOn_const.mul hu, hexp⟩
  -- the two lifts differ by a whole number of turns on the edge
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ x ∈ P.edge, θ x = 2 * π * (u x + n) := by
    have hint : ∀ x ∈ P.edge, ∃ n : ℤ, θ x / (2 * π) - u x = n := fun x hx => by
      obtain ⟨n, hn⟩ := exists_int_of_exp_eq (s := θ x / (2 * π)) (t := u x) (by
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hθg x (hside hx), hexp x hx])
      exact ⟨n, by rw [hn, add_sub_cancel_left]⟩
    rcases P.edge.eq_empty_or_nonempty with he | ⟨a, ha⟩
    · exact ⟨0, by simp [he]⟩
    obtain ⟨n, hn⟩ := hint a ha
    refine ⟨n, fun x hx => ?_⟩
    have := (countable_range ((↑) : ℤ → ℝ)).isTotallyDisconnected _
      (by rintro _ ⟨y, hy, rfl⟩; exact (hint y hy).imp fun _ h => h.symm)
      (hE.image (fun x => θ x / (2 * π) - u x) (((hθ.mono hside).div_const _).sub hu))
      (mem_image_of_mem _ hx) (mem_image_of_mem _ ha)
    simp only [hn] at this
    rw [← this, add_sub_cancel, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  obtain ⟨v, V, hd, hv⟩ := exists_isLiftedPair hφ hψ (u := fun x => θ x / (2 * π) - n)
    ((hθ.div_const _).sub continuousOn_const) fun x hx => by
      rw [hg x hx, ← hθg x hx]
      refine congrArg (fun c : Circle => ψ x * (c : ℂ)) (Circle.exp_eq_exp.2 ⟨n, ?_⟩)
      field_simp
      ring
  refine ⟨v, V, hd, fun x hx => (hv (hside hx)).trans ?_⟩
  simp only [hn x hx]
  rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne', add_sub_cancel_right]

end FurtherTheorems.ZeroSurgery

end
