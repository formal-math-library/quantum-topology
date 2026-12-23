/-
Zooming in at a point of differentiability of an equivariant boundary map.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.BoundaryMap
import Canon.Lemmas.Hyperbolic.Rigidity.LinearConjugacy
import Canon.Lemmas.Hyperbolic.Rigidity.IsometryLimit

/-!
# An equivariant boundary map comes from an isometry

Let a map of the upper half-space intertwine two groups of isometries and have a boundary map,
differentiable at a point `a` with injective derivative, and let the vertical line over `a` come
arbitrarily low within bounded distance of an orbit of the first group (`a` is a conical point).
Zooming in at `a` makes the boundary map the conjugate of a linear map by two isometries. If the
first group fixes no boundary point, the linear map is a similarity, as it conjugates an isometry
moving `∞` to an isometry. So the boundary map is that of an isometry.

* `Hyperbolic.HalfSpaceModel.BoundaryData.map_boundaryMap`: the boundary map is equivariant.
* `Hyperbolic.HalfSpaceModel.BoundaryData.exists_linear_conj`: the zoom.
* `Hyperbolic.HalfSpaceModel.BoundaryData.exists_isometry`: the boundary map is that of an isometry.
-/

open Real Filter Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

theorem dist_inv_apply (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (x y : HalfSpaceModel n) :
    dist (g⁻¹ x) y = dist x (g y) := by
  rw [← g.dist_eq, IsometryEquiv.apply_inv_self]

/-- A map fixing `∞` read through two similarities. -/
theorem map_boundaryMap_similarity (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {c : ℝ} (hc : 0 < c) (a : EuclideanSpace ℝ (Fin n)) (η : OnePoint (EuclideanSpace ℝ (Fin n))) :
    (boundaryMap (similarity c⁻¹ (inv_pos.2 hc) (.refl ℝ _) a) η).map f =
      boundaryMap (similarity c⁻¹ (inv_pos.2 hc) (.refl ℝ _) (f a))
        (η.map fun v => c • (f (a + c⁻¹ • v) - f a)) := by
  induction η using OnePoint.rec with
  | infty => simp
  | coe v => simp [inv_smul_smul₀ hc.ne', add_comm a]

theorem bijective_onePointMap {X : Type*} {f : X → X} (hf : Function.Bijective f) :
    Function.Bijective (OnePoint.map f) := by
  refine ⟨Option.map_injective hf.1, fun η => ?_⟩
  induction η using OnePoint.rec with
  | infty => exact ⟨OnePoint.infty, rfl⟩
  | coe v =>
    obtain ⟨w, rfl⟩ := hf.2 v
    exact ⟨w, rfl⟩

/-- Two bijections that agree outside one point agree there too. -/
theorem eq_of_bijective_of_eq_off {α β : Type*} {P Q : α → β} (hP : Function.Bijective P)
    (hQ : Function.Injective Q) {a : α} (h : ∀ x, x ≠ a → P x = Q x) : P a = Q a := by
  obtain ⟨x, hx⟩ := hP.2 (Q a)
  rcases eq_or_ne x a with rfl | hxa
  · exact hx
  · exact absurd (hQ (hx.symm.trans (h x hxa))) hxa.symm

namespace BoundaryData

variable {H : ℝ} {F : HalfSpaceModel n → HalfSpaceModel n}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- The map extends to the boundary by `f`, fixing `∞`. -/
theorem tendsto_boundaryNhds (hB : BoundaryData H F f) (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    Tendsto F (boundaryNhds ξ) (boundaryNhds (ξ.map f)) := by
  induction ξ using OnePoint.rec with
  | infty =>
    rw [OnePoint.map_infty, boundaryNhds_infty, tendsto_comap_iff]
    exact hB.tendsto_infty
  | coe a =>
    rw [OnePoint.map_some, boundaryNhds_coe, boundaryNhds_coe, tendsto_comap_iff]
    exact hB.tendsto a

/-- The boundary map intertwines what the map intertwines. -/
theorem map_boundaryMap (hB : BoundaryData H F f) {g h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (he : ∀ p, F (g p) = h (F p)) (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    (boundaryMap g ξ).map f = boundaryMap h (ξ.map f) :=
  eq_of_tendsto_boundaryNhds ((hB.tendsto_boundaryNhds _).comp (tendsto_boundaryMap g ξ))
    (((tendsto_boundaryMap h _).comp (hB.tendsto_boundaryNhds ξ)).congr fun p => (he p).symm)

/-- Over a point of differentiability with injective derivative the image of the point at a small
height stays at bounded distance from the point at the same height over the image. -/
theorem exists_dist_le (hB : BoundaryData H F f) (hn : n ≠ 0) {a : EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n))}
    (hA : Function.Injective A) (hd : HasFDerivAt f A a) :
    ∃ K, ∀ᶠ c : ℝ in atTop, ∀ hc : 0 < c⁻¹,
      dist (F (mk' a c⁻¹ hc)) (mk' (f a) c⁻¹ hc) ≤ K := by
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact ⟨EuclideanSpace.single 0 1, by simp⟩
  have hH := hB.one_le
  set l := ‖A u‖ with hl
  have hl0 : 0 < l := norm_pos_iff.2 fun h0 => by
    have : u = 0 := hA (h0.trans (map_zero A).symm)
    simp [this] at hu
  refine ⟨1 + (H ^ 2 + 1) * (2 * H * l) / 2 + H / l, ?_⟩
  have hq := (hd.lim_real u).norm
  filter_upwards [hq.eventually (Icc_mem_nhds (by linarith : l / 2 < ‖A u‖)
    (by linarith : ‖A u‖ < 2 * l)), eventually_gt_atTop 0] with c hc hc0 hc'
  obtain ⟨hc1, hc2⟩ := hc
  rw [norm_smul, norm_of_nonneg hc0.le] at hc1 hc2
  have hb : ‖a + c⁻¹ • u - a‖ = c⁻¹ := by
    rw [add_sub_cancel_left, norm_smul, norm_of_nonneg hc'.le, hu, mul_one]
  have hb0 : 0 < ‖a + c⁻¹ • u - a‖ := hb.symm ▸ hc'
  have hpt : mk' a ‖a + c⁻¹ • u - a‖ hb0 = mk' a c⁻¹ hc' := ext_horiz (by simp)
      (by rw [height_mk', height_mk', hb])
  have h1 := hB.height_le a (a + c⁻¹ • u) hb0
  have h2 := hB.le_height a (a + c⁻¹ • u) hb0
  have h3 := hB.near_vertical a c⁻¹ hc'
  rw [hpt] at h1 h2
  set p := F (mk' a c⁻¹ hc') with hp
  set w := ‖f (a + c⁻¹ • u) - f a‖ with hw
  have h4 := norm_horiz_sub_le_rad (f a) p
  have ht := height_pos' p
  have h5 : p.height * c ≤ 2 * H * l := by
    calc p.height * c ≤ H * w * c := mul_le_mul_of_nonneg_right h1 hc0.le
      _ = H * (c * w) := by ring
      _ ≤ H * (2 * l) := mul_le_mul_of_nonneg_left hc2 (by linarith)
      _ = 2 * H * l := by ring
  have h6 : l / (2 * H) ≤ p.height * c := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hc0.le]
  refine (le_cosh_self _).trans ?_
  rw [cosh_dist_horiz, horiz_mk', height_mk']
  have h7 : ‖horiz p - f a‖ ^ 2 ≤ H ^ 2 * p.height ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h4.trans h3) 2
  have h8 : (‖horiz p - f a‖ ^ 2 + (p.height - c⁻¹) ^ 2) / (2 * p.height * c⁻¹) ≤
      (H ^ 2 + 1) * (p.height * c) / 2 + (p.height * c)⁻¹ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h7 (sq_nonneg c), mul_pos ht hc0]
  have h9 : (p.height * c)⁻¹ ≤ 2 * H / l := by
    refine (inv_anti₀ (by positivity) h6).trans (le_of_eq ?_)
    rw [inv_div]
  have h10 : (H ^ 2 + 1) * (p.height * c) ≤ (H ^ 2 + 1) * (2 * H * l) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have h11 : 2 * H / l / 2 = H / l := by ring
  linarith

/-- Zooming in at a point of differentiability: a linear map is the boundary map conjugated by two
isometries. -/
theorem exists_linear_conj (hB : BoundaryData H F f) (hn : n ≠ 0) {L C : ℝ} (hL : 0 ≤ L)
    (hF : ∀ p q, dist (F p) (F q) ≤ L * dist p q + C) {G : Type*} [Group G]
    (r r' : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (he : ∀ g p, F (r g p) = r' g (F p))
    (p₀ : HalfSpaceModel n) {a : EuclideanSpace ℝ (Fin n)}
    {A₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hA : Function.Injective A₀)
    (hd : HasFDerivAt f A₀ a) {R : ℝ}
    (hcon : ∀ ε, 0 < ε → ∃ s, ∃ hs : 0 < s, s < ε ∧ ∃ g, dist (mk' a s hs) (r g p₀) ≤ R) :
    ∃ (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin n)))
        (α β : HalfSpaceModel n ≃ᵢ HalfSpaceModel n),
      ∀ ξ, (boundaryMap α ξ).map A = boundaryMap β (ξ.map f) := by
  set A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin n)) := LinearEquiv.ofInjectiveEndo
      A₀.toLinearMap hA with hAdef
  have hAapply : ∀ v, A v = A₀ v := fun v => rfl
  obtain ⟨K, hK⟩ := hB.exists_dist_le hn hA hd
  choose s hs hsε γ hγ' using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  set c : ℕ → ℝ := fun k => (s k)⁻¹ with hcdef
  have hc : ∀ k, 0 < c k := fun k => inv_pos.2 (hs k)
  have hctop : Tendsto c atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    have h := inv_anti₀ (hs k) (hsε k).le
    rw [one_div, inv_inv] at h
    linarith
  have hγ : ∀ k, dist (mk' a (c k)⁻¹ (inv_pos.2 (hc k))) (r (γ k) p₀) ≤ R := fun k => by
    simp only [hcdef, inv_inv]
    exact hγ' k
  set e : HalfSpaceModel n := mk' 0 1 one_pos with he'
  set S : EuclideanSpace ℝ (Fin n) → ℕ → HalfSpaceModel n ≃ᵢ HalfSpaceModel n :=
    fun b k => similarity (c k)⁻¹ (inv_pos.2 (hc k)) (.refl ℝ _) b with hS
  have hSe : ∀ b k, S b k e = mk' b (c k)⁻¹ (inv_pos.2 (hc k)) := fun b k =>
    ext_horiz (by simp [hS, he']) (by simp [hS, he'])
  set α : ℕ → HalfSpaceModel n ≃ᵢ HalfSpaceModel n := fun k => (S a k)⁻¹ * r (γ k) with hα
  set β : ℕ → HalfSpaceModel n ≃ᵢ HalfSpaceModel n := fun k => (S (f a) k)⁻¹ * r' (γ k) with hβ
  have hrel : ∀ k ξ, (boundaryMap (α k) ξ).map (fun v => c k • (f (a + (c k)⁻¹ • v) - f a)) =
      boundaryMap (β k) (ξ.map f) := fun k ξ => by
    apply (boundaryMap_bijective (S (f a) k)).1
    have h1 : r (γ k) = S a k * α k := by rw [hα, mul_inv_cancel_left]
    have h2 : r' (γ k) = S (f a) k * β k := by rw [hβ, mul_inv_cancel_left]
    have h3 := hB.map_boundaryMap (he (γ k)) ξ
    rw [h1, h2, boundaryMap_mul (S a k), boundaryMap_mul (S (f a) k)] at h3
    rw [← h3]
    exact (map_boundaryMap_similarity f (hc k) a _).symm
  set U : Ultrafilter ℕ := Ultrafilter.of atTop with hU
  have hUtop : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨α₀, hα₀⟩ := exists_tendsto_boundaryMap_of_bounded U α (R := dist e p₀ + R) <| by
    refine .of_forall fun k => ?_
    have h1 := dist_triangle (α k e) (α k p₀) e
    rw [IsometryEquiv.dist_eq] at h1
    have h2 : dist (α k p₀) e ≤ R := by
      rw [hα, IsometryEquiv.mul_apply, dist_inv_apply, hSe, dist_comm]
      exact hγ k
    linarith
  obtain ⟨β₀, hβ₀⟩ :=
    exists_tendsto_boundaryMap_of_bounded U β (R := dist e (F p₀) + (L * R + C + K)) <| by
      filter_upwards [hUtop (hctop.eventually hK)] with k hk
      have h1 := dist_triangle (β k e) (β k (F p₀)) e
      rw [IsometryEquiv.dist_eq] at h1
      have h2 : dist (β k (F p₀)) e ≤ L * R + C + K := by
        rw [hβ, IsometryEquiv.mul_apply, dist_inv_apply, hSe, ← he]
        refine (dist_triangle _ (F (mk' a (c k)⁻¹ (inv_pos.2 (hc k)))) _).trans ?_
        have h3 := hF (r (γ k) p₀) (mk' a (c k)⁻¹ (inv_pos.2 (hc k)))
        have h4 := mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le (hγ k)) hL
        linarith [hk (inv_pos.2 (hc k))]
      linarith
  refine ⟨A, α₀, β₀, ?_⟩
  have key : ∀ ξ, boundaryMap α₀ ξ ≠ OnePoint.infty →
      (boundaryMap α₀ ξ).map A = boundaryMap β₀ (ξ.map f) := by
    intro ξ hξ
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hξ
    have hlim : Tendsto (fun k => boundaryMap (α k) ξ) U
        (𝓝 (v : OnePoint (EuclideanSpace ℝ (Fin n)))) := hv ▸ hα₀ ξ
    set w : ℕ → EuclideanSpace ℝ (Fin n) := fun k => Function.invFun
        ((↑) : EuclideanSpace ℝ (Fin n) → OnePoint (EuclideanSpace ℝ (Fin n))) (boundaryMap (α k) ξ)
    have hwk : ∀ᶠ k in (U : Filter ℕ), (w k : OnePoint (EuclideanSpace ℝ (Fin n))) = boundaryMap
        (α k) ξ :=
      (hlim.eventually (OnePoint.isOpen_range_coe.mem_nhds (Set.mem_range_self v))).mono
        fun k hk => Function.invFun_eq hk
    have hw : Tendsto w U (𝓝 v) :=
      OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2
        (hlim.congr' (hwk.mono fun k hk => hk.symm))
    have hlim2 : Tendsto (fun k => c k • (f (a + (c k)⁻¹ • w k) - f a)) U (𝓝 (A₀ v)) := by
      refine (hasFDerivWithinAt_univ.2 hd).lim ?_ (.of_forall fun _ => Set.mem_univ _) ?_
      · have h0 := ((tendsto_inv_atTop_zero.comp hctop).mono_left hUtop).smul hw
        simpa using h0
      · exact hw.congr fun k => (smul_inv_smul₀ (hc k).ne' _).symm
    have hlim3 : Tendsto (fun k => boundaryMap (β k) (ξ.map f)) U
        (𝓝 ((A₀ v : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n)))) := by
      refine ((OnePoint.continuous_coe.tendsto _).comp hlim2).congr' (hwk.mono fun k hk => ?_)
      change _ = boundaryMap (β k) (ξ.map f)
      rw [← hrel k ξ, ← hk]
      rfl
    rw [← hv, OnePoint.map_some, hAapply]
    exact tendsto_nhds_unique hlim3 (hβ₀ _)
  intro ξ
  by_cases hξ : boundaryMap α₀ ξ = OnePoint.infty
  · refine eq_of_bijective_of_eq_off (P := fun η => (boundaryMap α₀ η).map A)
      (Q := fun η => boundaryMap β₀ (η.map f))
      ((bijective_onePointMap A.bijective).comp (boundaryMap_bijective α₀))
      ((boundaryMap_bijective β₀).1.comp (bijective_onePointMap hB.bijective).1)
      fun η hη => key η fun h => hη ((boundaryMap_bijective α₀).1 (h.trans hξ.symm))
  · exact key ξ hξ

/-- The boundary map is that of an isometry. -/
theorem exists_isometry (hB : BoundaryData H F f) (hn : n ≠ 0) {L C : ℝ} (hL : 0 ≤ L)
    (hF : ∀ p q, dist (F p) (F q) ≤ L * dist p q + C) {G : Type*} [Group G]
    (r r' : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (he : ∀ g p, F (r g p) = r' g (F p))
    (p₀ : HalfSpaceModel n) {a : EuclideanSpace ℝ (Fin n)}
    {A₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hA : Function.Injective A₀)
    (hd : HasFDerivAt f A₀ a) {R : ℝ}
    (hcon : ∀ ε, 0 < ε → ∃ s, ∃ hs : 0 < s, s < ε ∧ ∃ g, dist (mk' a s hs) (r g p₀) ≤ R)
    (hmove : ∀ ξ, ∃ g, boundaryMap (r g) ξ ≠ ξ) :
    ∃ Φ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, ∀ g, Φ * r g = r' g * Φ := by
  obtain ⟨A, α, β, hrel⟩ := hB.exists_linear_conj hn hL hF r r' he p₀ hA hd hcon
  obtain ⟨g, hg'⟩ := hmove (boundaryMap α⁻¹ OnePoint.infty)
  have hg : boundaryMap (α * r g * α⁻¹) OnePoint.infty ≠ OnePoint.infty := fun h => hg' <| by
    rw [boundaryMap_mul, boundaryMap_mul] at h
    exact (boundaryMap_bijective α).1 (h.trans (boundaryMap_symm_apply α.symm _).symm)
  obtain ⟨c, hc, hcA⟩ := exists_norm_eq_mul_of_conj A (h := β * r' g * β⁻¹) hg fun η => by
    obtain ⟨ξ, rfl⟩ := (boundaryMap_bijective α).2 η
    rw [← boundaryMap_mul (α * r g * α⁻¹), inv_mul_cancel_right, boundaryMap_mul α, hrel ξ, hrel (boundaryMap (r g) ξ),
      ← boundaryMap_mul, inv_mul_cancel_right, boundaryMap_mul, hB.map_boundaryMap (he g)]
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := exists_boundaryMap_eq_affine A hc hcA 0
  have hΨ : ∀ η, boundaryMap Ψ η = η.map A := fun η => by
    induction η using OnePoint.rec with
    | infty => exact hΨ1
    | coe v => simpa using hΨ2 v
  refine ⟨β⁻¹ * Ψ * α, fun g => eq_of_boundaryMap_eq hn fun ξ => ?_⟩
  have hΦ : ∀ ξ, boundaryMap (β⁻¹ * Ψ * α) ξ = ξ.map f := fun ξ => by
    rw [boundaryMap_mul, boundaryMap_mul, hΨ, hrel]
    exact boundaryMap_symm_apply β _
  rw [boundaryMap_mul, hΦ, hB.map_boundaryMap (he g), boundaryMap_mul (r' g), hΦ]

end BoundaryData

end Hyperbolic.HalfSpaceModel

end
