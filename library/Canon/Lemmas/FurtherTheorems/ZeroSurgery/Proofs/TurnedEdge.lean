/-
The transverse pair made from two opposite sheets of large Euler characteristic.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ProductRim
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CountPair
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.EdgeLift
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.MinimalPair
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.RisingFibre
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TurnedPair

/-!
# The turned pair of two opposite sheets

Of two opposite sheets that climb in the bands the conjugate of the second is turned a little, so
that the angle between them climbs on the edge from just below zero to just above the number of
copies.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsTurnedEdge`

## Main results

* `FurtherTheorems.ZeroSurgery.IsCountPair.exists_isTurnedEdge`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- On the edge `φ'` is `φ`, `ψ'` is the conjugate of `ψ` turned back by a small angle that climbs
in the bands, and `v` is the lift of their quotient. -/
structure IsTurnedEdge (P : Piece N) (δ : ℝ) (o : N → ℝ) (k l : ℕ) (ζ η : ℝ) (φ ψ φ' ψ' : N → ℂ)
    (v : N → ℝ) : Prop where
  left : EqOn φ' φ P.edge
  right : ∀ x ∈ P.edge, ψ' x = starRingEnd ℂ (ψ x) *
    (Circle.exp (-(2 * π * (ζ * bandTurn δ (o x) (P.sign x) + η))) : ℂ)
  lift : ∀ x ∈ P.edge, v x = edgeLift δ ζ η k l (o x) (P.sign x)

variable {P : Piece N} {δ : ℝ} {o : N → ℝ} {e : N × ℝ → N} {k l : ℕ} {φ ψ : N → ℂ}

/-- **The turned pair.** From two opposite sheets a pair with fewest crossings, with the same values
on the edge but for a small turn of the second and with no smaller sum of Euler characteristics. -/
theorem IsCountPair.exists_isTurnedEdge [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    [SimplyConnectedSpace N] (h : IsCountPair P δ o e k l φ ψ) (hN : IsOrientableManifold 3 N)
    (hE : IsPreconnected P.edge) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ ζ ∈ Ioo 0 η₀, ∃ η ∈ Ioo 0 (ζ * bandStep 1 (1 / 32)), ∃ (φ' ψ' : N → ℂ) (v : N → ℝ)
      (V : Set N), P.IsLiftedPair φ' ψ' v V ∧ IsMinimalPair P φ' ψ' ∧
        IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v ∧
        eulerCharacteristic ↥(P.sheet φ) + eulerCharacteristic ↥(P.sheet ψ) ≤
          eulerCharacteristic ↥(P.sheet φ') + eulerCharacteristic ↥(P.sheet ψ') := by
  obtain ⟨u, hu, heq, hue⟩ := h.exists_shift
  have hS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => bandTurn δ (o x) (P.sign x) :=
    (contDiff_bandTurn δ).contMDiff.comp (h.isSideChoice.contMDiff.prodMk_space P.contMDiff_sign)
  have hψ := sheet_conj_comp P ψ
  obtain ⟨ζ₀, hζ₀, H⟩ := exists_turnedPair h.left.isSheet h.right.isSheet.conj hS
  obtain ⟨ζ, h0, hζ⟩ := exists_between (lt_min hζ₀ hη₀)
  obtain ⟨hζ1, hζ2⟩ := lt_min_iff.1 hζ
  obtain ⟨η, hη, ψ₁, hp, ⟨E⟩, h1⟩ := H ζ ⟨h0, hζ1⟩ _ (mul_pos h0 bandStep_one_pos)
  rw [hψ] at E
  obtain ⟨φ', ψ', hmin, h2, h3, hχ⟩ :=
    exists_isMinimalPair hN hp h.left.sphereFree (h.right.sphereFree.of_homeomorph E)
  have hψ' (x : N) (hx : x ∈ P.edge) : ψ' x = starRingEnd ℂ (ψ x) *
      (Circle.exp (-(2 * π * (ζ * bandTurn δ (o x) (P.sign x) + η))) : ℂ) := (h3 hx).trans (h1 x)
  obtain ⟨v, V, hd, hv⟩ := exists_isLiftedPair_of_edge hE hmin.isTransversePair.isSheet_left
    hmin.isTransversePair.isSheet_right (u := fun x => u x + (ζ * bandTurn δ (o x) (P.sign x) + η))
    ((hu.mono edge_subset_side).add
      ((continuous_const.mul hS.continuous).add continuous_const).continuousOn) fun x hx => by
      rw [h2 hx, heq x (edge_subset_side hx), hψ' x hx, mul_assoc (starRingEnd ℂ (ψ x)),
        ← Circle.coe_mul, ← Circle.exp_add]
      ring_nf
  refine ⟨ζ, ⟨h0, hζ2⟩, η, hη, φ', ψ', v, V, hd, hmin, ⟨h2, hψ', fun x hx => ?_⟩, ?_⟩
  · refine (hv hx).trans ?_
    simp only [hue x hx, edgeLift]
  · rwa [eulerCharacteristic_eq_of_homotopyEquiv E.toHomotopyEquiv]

/-- The points of the edge between the first and the last copy lie near the sutures. -/
theorem IsCountPair.abs_sign_lt (h : IsCountPair P δ o e k l φ ψ) {φ' ψ' : N → ℂ} {v : N → ℝ}
    {ζ η : ℝ} (hζ : 0 < ζ) (hη : η ∈ Icc 0 (ζ * bandStep 1 (1 / 32)))
    (ht : IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v) {x : N} (hx : x ∈ P.edge)
    (hv : v x ∈ Ioo (0 : ℝ) (k + l)) : |P.sign x| < δ / 4 :=
  abs_lt_of_edgeLift_mem h.left.isBanded.pos hζ.le hη.1 hη.2 (h.isSideChoice.mem_Icc x)
    (ht.lift x hx ▸ hv)

/-- On the edge near the sutures the lift climbs and no level falls. -/
theorem IsCountPair.exists_rising_vector (h : IsCountPair P δ o e k l φ ψ) {φ' ψ' : N → ℂ}
    {v : N → ℝ} {V : Set N} (hd : P.IsLiftedPair φ' ψ' v V) {ζ η : ℝ} (hζ : 0 < ζ)
    (ht : IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v) {x : N} (hx : x ∈ P.edge)
    (hs : |P.sign x| < δ / 4) :
    ∃ z : TangentSpace (𝓡 3) x,
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x z) = 0 ∧
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x z) = 1 ∧
      0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x z) ∧
      ∀ w ∈ Ioc (0 : ℝ) (1 / 4),
        0 ≤ (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (levelFun w v φ' ψ') x z) := by
  have hδ := h.left.isBanded.pos
  have he := h.left.isBanded.chart
  obtain ⟨⟨y, t⟩, ⟨hy, htI⟩, rfl⟩ := he.bijOn.surjOn ⟨hx, by linarith⟩
  rw [he.sign y hy t htI] at hs
  have hI : ∀ s ∈ Ioo (-(δ / 4)) (δ / 4), s ∈ Icc (-δ) δ := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hedge : ∀ s ∈ Ioo (-(δ / 4)) (δ / 4), e (y, s) ∈ P.edge ∧ P.sign (e (y, s)) = s :=
    fun s hs => ⟨(he.bijOn.mapsTo (mk_mem_prod hy (hI s hs))).1, he.sign y hy s (hI s hs)⟩
  have ho : ∀ s ∈ Ioo (-(δ / 4)) (δ / 4), o (e (y, s)) = o y := fun s hs =>
    sideChoice_apply_band hδ.le he h.isSideChoice hy (mem_connectedComponentIn hy) (hI s hs)
  have hoy := h.isSideChoice.mem_Icc y
  have hb : (Circle.exp (2 * π * Canon.turn (starRingEnd ℂ (ψ y))) : ℂ) = starRingEnd ℂ (ψ y) :=
    exp_turn (by rw [Complex.norm_conj, h.right.isSheet.norm_eq_one y hy.1.ge])
  set B : ℝ → ℝ := fun s => Canon.turn (starRingEnd ℂ (ψ y)) -
    l * (bandClimb (2 * δ) (o y) s - o y) - (ζ * bandTurn δ (o y) s + η)
  have hlift : ∀ s ∈ Ioo (-(δ / 4)) (δ / 4), v (e (y, s)) = edgeLift δ ζ η k l (o y) s :=
    fun s hs => by rw [ht.lift _ (hedge s hs).1, ho s hs, (hedge s hs).2]
  obtain ⟨z, h1, h2, h3, h4⟩ := FurtherTheorems.ZeroSurgery.exists_rising_vector hd
    (h.contMDiff_fibre y hy) isOpen_Ioo (abs_lt.1 hs) hedge (B := B)
    (fun a _ b _ hab => by
      have e1 := mul_le_mul_of_nonneg_left (monotone_bandClimb (show 0 < 2 * δ by linarith) hoy hab)
        (l.cast_nonneg (α := ℝ))
      have e2 := mul_le_mul_of_nonneg_left (monotone_bandTurn hδ hoy hab) hζ.le
      simp only [B]
      linarith)
    (fun s hs => by
      rw [ht.right _ (hedge s hs).1, ho s hs, (hedge s hs).2, h.band_right y hy s (hI s hs),
        map_mul, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, mul_assoc, ← Circle.coe_mul,
        ← Circle.exp_add]
      conv_rhs => rw [show 2 * π * B s = 2 * π * Canon.turn (starRingEnd ℂ (ψ y)) +
        (-(2 * π * (l * (bandClimb (2 * δ) (o y) s - o y))) +
          -(2 * π * (ζ * bandTurn δ (o y) s + η))) by simp only [B]; ring, Circle.exp_add,
        Circle.coe_mul, hb])
    (fun a ha b hb hab => by
      have e1 := mul_le_mul_of_nonneg_left (monotone_bandClimb hδ hoy hab) (k.cast_nonneg (α := ℝ))
      simp only [hlift a ha, hlift b hb, B, edgeLift]
      linarith)
  refine ⟨z, h1, h2, ?_, h4⟩
  rw [h3, EventuallyEq.deriv_eq (f := edgeLift δ ζ η k l (o y))
    (by filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.1 hs)] with s hs using hlift s hs)]
  exact deriv_edgeLift_pos hδ hζ η k l
    (h.isSideChoice.eq_zero_or_one hy.1 (by rw [hy.2, abs_zero]; exact hδ.le)) hs.le

end FurtherTheorems.ZeroSurgery

end
