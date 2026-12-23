import Canon.Lemmas.MarkedSurface.StrandShear
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PuncturePolar
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Shears of the plane which separate directions at the origin

Finitely many strands which meet every circle of radius at most `δ` about the origin once each, at
distinct points and away from the point of angle `θ₀`, are carried to distinct directions near the
origin by an isotopy of the plane which keeps the distance from the origin. The isotopy comes from
the shears of the half-plane, by doubling the angle.

* `Published.Links.IntegerLamination.exists_planeShear`: the isotopy.
-/

noncomputable section

open Set Real Canon.MarkedSurface Filter Topology
open MarkedSurface (halfPlane upperAngle polarPoint)

namespace Published.Links.IntegerLamination

/-- The map of the half-plane onto the plane which doubles the angle and turns by `θ₀`. -/
def doubleAngle (θ₀ : ℝ) (z : halfPlane) : EuclideanSpace ℝ (Fin 2) :=
  polarPlane ‖(z : ℂ)‖ (θ₀ + 2 * upperAngle z)

theorem norm_doubleAngle (θ₀ : ℝ) (z : halfPlane) : ‖doubleAngle θ₀ z‖ = ‖(z : ℂ)‖ := by
  rw [doubleAngle, norm_polarPlane, abs_norm]

theorem doubleAngle_of_eq {θ₀ r φ : ℝ} (hr : 0 < r) (hφ : φ ∈ Icc 0 π) {z : halfPlane}
    (hz : (z : ℂ) = polarPoint r φ) : doubleAngle θ₀ z = polarPlane r (θ₀ + 2 * φ) := by
  rw [doubleAngle, hz, MarkedSurface.norm_polarPoint hr.le,
    MarkedSurface.upperAngle_polarPoint hr hφ]

theorem continuous_doubleAngle (θ₀ : ℝ) : Continuous (doubleAngle θ₀) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h0 : (z : ℂ) = 0
  · have h : doubleAngle θ₀ z = 0 := by rw [doubleAngle, h0, norm_zero, polarPlane_zero]
    rw [ContinuousAt, h]
    refine squeeze_zero_norm (fun z' => (norm_doubleAngle θ₀ z').le) ?_
    have hc : Continuous fun z : halfPlane => ‖(z : ℂ)‖ := continuous_subtype_val.norm
    simpa [h0] using hc.tendsto z
  · have h : Continuous fun p : ℝ × ℝ => polarPlane p.1 p.2 :=
      (contDiff_polarPlane contDiff_fst contDiff_snd).continuous
    exact h.continuousAt.comp (f := fun z : halfPlane => (‖(z : ℂ)‖, θ₀ + 2 * upperAngle z))
      (continuous_subtype_val.norm.continuousAt.prodMk (continuousAt_const.add
        (continuousAt_const.mul ((MarkedSurface.continuousAt_upperAngle z.2 h0).comp
          continuousAt_subtype_val))))

theorem isProperMap_doubleAngle (θ₀ : ℝ) : IsProperMap (doubleAngle θ₀) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_doubleAngle θ₀, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hc : IsClosed halfPlane := isClosed_le continuous_const Complex.continuous_im
  refine (hc.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall (0 : ℂ) R)).of_isClosed_subset
      (hK.isClosed.preimage (continuous_doubleAngle θ₀)) fun z hz => ?_
  have := hR hz
  rw [mem_closedBall_zero_iff, norm_doubleAngle] at this
  exact mem_closedBall_zero_iff.2 this

theorem surjective_doubleAngle (θ₀ : ℝ) : Function.Surjective (doubleAngle θ₀) := by
  intro w
  obtain ⟨θ, -, hθ⟩ := exists_eq_polarPlane w
  set t := toIcoMod two_pi_pos θ₀ θ with ht
  have htm : t ∈ Ico θ₀ (θ₀ + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hφ : (t - θ₀) / 2 ∈ Icc 0 π := ⟨by linarith [htm.1], by linarith [htm.2]⟩
  refine ⟨⟨polarPoint ‖w‖ ((t - θ₀) / 2),
    MarkedSurface.polarPoint_mem_halfPlane (norm_nonneg w) hφ⟩, ?_⟩
  obtain hw | hw := (norm_nonneg w).eq_or_lt
  · have h : ‖doubleAngle θ₀ ⟨polarPoint ‖w‖ ((t - θ₀) / 2),
        MarkedSurface.polarPoint_mem_halfPlane (norm_nonneg w) hφ⟩‖ = 0 := by
      rw [norm_doubleAngle, MarkedSurface.norm_polarPoint (norm_nonneg w), hw]
    rw [norm_eq_zero.1 h, norm_eq_zero.1 hw.symm]
  · rw [doubleAngle_of_eq hw hφ rfl, show θ₀ + 2 * ((t - θ₀) / 2) = t by ring]
    conv_rhs => rw [hθ, ← toIcoMod_add_toIcoDiv_zsmul two_pi_pos θ₀ θ, zsmul_eq_mul,
      polarPlane_add_int_mul]

/-- The map which doubles the angle only glues points of the edge. -/
theorem eq_or_of_doubleAngle_eq {θ₀ : ℝ} {z z' : halfPlane}
    (h : doubleAngle θ₀ z = doubleAngle θ₀ z') : z = z' ∨
      (upperAngle z = 0 ∨ upperAngle z = π) ∧ (upperAngle z' = 0 ∨ upperAngle z' = π) := by
  have hz := MarkedSurface.upperAngle_mem z.2
  have hz' := MarkedSurface.upperAngle_mem z'.2
  have hn : ‖(z : ℂ)‖ = ‖(z' : ℂ)‖ := by rw [← norm_doubleAngle θ₀, h, norm_doubleAngle]
  obtain h0 | h0 := (norm_nonneg (z : ℂ)).eq_or_lt
  · exact .inl (Subtype.ext ((norm_eq_zero.1 h0.symm).trans (norm_eq_zero.1 (hn ▸ h0.symm)).symm))
  obtain ⟨-, k, hk⟩ := (polarPlane_eq_iff h0 (norm_nonneg _)).1 h
  have hk' : upperAngle z' = upperAngle z + k * π := by linarith
  obtain hk1 | rfl | hk1 : k ≤ -1 ∨ k = 0 ∨ 1 ≤ k := by omega
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
    refine .inr ⟨.inr ?_, .inl ?_⟩ <;> nlinarith [pi_pos, hz.1, hz.2, hz'.1, hz'.2]
  · left
    rw [Int.cast_zero, zero_mul, add_zero] at hk'
    refine Subtype.ext ?_
    rw [← MarkedSurface.polarPoint_upperAngle z, ← MarkedSurface.polarPoint_upperAngle z', hn, hk']
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    refine .inr ⟨.inl ?_, .inr ?_⟩ <;> nlinarith [pi_pos, hz.1, hz.2, hz'.1, hz'.2]

/-- A map of the half-plane onto itself which keeps the distance from the origin and the order of
the angles is the identity on the edge. -/
theorem eq_self_of_upperAngle {g : halfPlane → halfPlane} (hg : Function.Surjective g)
    (hn : ∀ z, ‖(g z : ℂ)‖ = ‖(z : ℂ)‖)
    (hlt : ∀ z z' : halfPlane, (z : ℂ) ≠ 0 → ‖(z : ℂ)‖ = ‖(z' : ℂ)‖ →
      upperAngle z < upperAngle z' → upperAngle (g z) < upperAngle (g z'))
    {z : halfPlane} (hz : upperAngle z = 0 ∨ upperAngle z = π) : g z = z := by
  by_cases h0 : (z : ℂ) = 0
  · exact Subtype.ext ((norm_eq_zero.1 ((hn z).trans (norm_eq_zero.2 h0))).trans h0.symm)
  obtain ⟨y, hy⟩ := hg z
  have hyz : ‖(y : ℂ)‖ = ‖(z : ℂ)‖ := by rw [← hn y, hy]
  have hy0 : (y : ℂ) ≠ 0 := norm_ne_zero_iff.1 (hyz ▸ norm_ne_zero_iff.2 h0)
  have hm := MarkedSurface.upperAngle_mem y.2
  have hgm := MarkedSurface.upperAngle_mem (g z).2
  have ha : upperAngle y = upperAngle z := by
    obtain hz | hz := hz
    · refine le_antisymm (not_lt.1 fun h => ?_) (hz ▸ hm.1)
      have := hlt z y h0 hyz.symm h
      rw [hy, hz] at this
      exact this.not_ge hgm.1
    · refine le_antisymm (hz ▸ hm.2) (not_lt.1 fun h => ?_)
      have := hlt y z hy0 hyz h
      rw [hy, hz] at this
      exact this.not_ge hgm.2
  have : y = z := Subtype.ext <| by
    rw [← MarkedSurface.polarPoint_upperAngle y, ← MarkedSurface.polarPoint_upperAngle z, hyz, ha]
  rwa [this] at hy

/-- A continuous family of maps of the half-plane which agree on glued points gives a continuous
family of maps of the plane. -/
theorem continuous_comp_surjInv {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] {θ₀ : ℝ}
    {F : T → halfPlane → X} (hF : Continuous fun p : T × halfPlane => F p.1 p.2)
    (h : ∀ t z z', doubleAngle θ₀ z = doubleAngle θ₀ z' → F t z = F t z') :
    Continuous fun p : T × EuclideanSpace ℝ (Fin 2) =>
      F p.1 (Function.surjInv (surjective_doubleAngle θ₀) p.2) := by
  have hq : IsQuotientMap (Prod.map (id : T → T) (doubleAngle θ₀)) :=
    (isProperMap_id.prodMap (isProperMap_doubleAngle θ₀)).isClosedMap.isQuotientMap
      (continuous_id.prodMap (continuous_doubleAngle θ₀))
      (Function.surjective_id.prodMap (surjective_doubleAngle θ₀))
  refine hq.continuous_iff.2 (hF.congr fun p => h _ _ _ ?_)
  exact (Function.surjInv_eq (surjective_doubleAngle θ₀) _).symm

/-- **Shears of the plane separating strands.** Strands with distinct angles `x a r` in
`(θ₀, θ₀ + 2π)` at every radius `r ≤ δ` are carried by an isotopy of the plane, which is supported
in the disc of radius `δ` and keeps the distance from the origin, to the distinct directions `c a`
near the origin. -/
theorem exists_planeShear {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ) (θ₀ : ℝ) {x : ι → ℝ → ℝ}
    (hx : ∀ a, ContinuousOn (x a) (Ioc 0 δ))
    (hx0 : ∀ a, ∀ r ∈ Ioc 0 δ, x a r ∈ Ioo θ₀ (θ₀ + 2 * π))
    (hne : ∀ a b, a ≠ b → ∀ r ∈ Ioc 0 δ, x a r ≠ x b r) :
    ∃ c : ι → ℝ, Function.Injective c ∧ (∀ a, c a ∈ Ioo θ₀ (θ₀ + 2 * π)) ∧
    ∃ G G' : unitInterval → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Continuous (fun p : unitInterval × EuclideanSpace ℝ (Fin 2) ↦ G p.1 p.2) ∧
      (∀ u, Continuous (G' u)) ∧ (∀ u z, G' u (G u z) = z) ∧ (∀ u z, G u (G' u z) = z) ∧
      (∀ u z, δ ≤ ‖z‖ → G u z = z) ∧ (∀ z, G 0 z = z) ∧ (∀ u z, ‖G u z‖ = ‖z‖) ∧
      ∀ (u : unitInterval) a, ∀ r ∈ Ioc 0 δ, G u (polarPlane r (x a r)) = polarPlane r
        ((1 - u * MarkedSurface.shearCutoff δ r) * x a r +
          u * MarkedSurface.shearCutoff δ r * c a) := by
  obtain ⟨c, hc, hc0, H, H', hH, hH', hl, hr, hout, h0, hn, hlt, hval⟩ :=
    MarkedSurface.exists_strandShear hδ (x := fun a r => (x a r - θ₀) / 2)
      (fun a => ((hx a).sub continuousOn_const).div_const 2)
      (fun a r hr => ⟨by linarith [(hx0 a r hr).1], by linarith [(hx0 a r hr).2]⟩)
      fun a b hab r hr h => hne a b hab r hr (by linarith)
  have hedge : ∀ u z z', doubleAngle θ₀ z = doubleAngle θ₀ z' →
      doubleAngle θ₀ (H u z) = doubleAngle θ₀ (H u z') ∧
        doubleAngle θ₀ (H' u z) = doubleAngle θ₀ (H' u z') := by
    intro u z z' h
    have he : ∀ z : halfPlane, (upperAngle z = 0 ∨ upperAngle z = π) → H u z = z ∧ H' u z = z :=
      fun z hz => by
        have := eq_self_of_upperAngle (fun w => ⟨H' u w, hr u w⟩) (hn u) (hlt u) hz
        exact ⟨this, by conv_lhs => rw [← this, hl]⟩
    obtain rfl | ⟨hz, hz'⟩ := eq_or_of_doubleAngle_eq h
    · exact ⟨rfl, rfl⟩
    · rw [(he z hz).1, (he z hz).2, (he z' hz').1, (he z' hz').2]
      exact ⟨h, h⟩
  set σ := Function.surjInv (surjective_doubleAngle θ₀) with hσ
  have hσ' : ∀ w, doubleAngle θ₀ (σ w) = w := Function.surjInv_eq (surjective_doubleAngle θ₀)
  have hG : ∀ u z, doubleAngle θ₀ (H u (σ (doubleAngle θ₀ z))) = doubleAngle θ₀ (H u z) :=
    fun u z => (hedge u _ _ (hσ' _)).1
  have hG' : ∀ u z, doubleAngle θ₀ (H' u (σ (doubleAngle θ₀ z))) = doubleAngle θ₀ (H' u z) :=
    fun u z => (hedge u _ _ (hσ' _)).2
  refine ⟨fun a => θ₀ + 2 * c a, fun a b h => hc (by simpa using h),
    fun a => ⟨by linarith [(hc0 a).1], by linarith [(hc0 a).2]⟩,
    fun u w => doubleAngle θ₀ (H u (σ w)), fun u w => doubleAngle θ₀ (H' u (σ w)), ?_, fun u => ?_,
    fun u w => ?_, fun u w => ?_, fun u w hw => ?_, fun w => ?_, fun u w => ?_, fun u a r hr => ?_⟩
  · exact continuous_comp_surjInv (F := fun u z => doubleAngle θ₀ (H u z))
      ((continuous_doubleAngle θ₀).comp hH) fun u z z' h => (hedge u z z' h).1
  · exact (continuous_comp_surjInv (F := fun (_ : Unit) z => doubleAngle θ₀ (H' u z))
      ((continuous_doubleAngle θ₀).comp ((hH' u).comp continuous_snd))
      fun _ z z' h => (hedge u z z' h).2).comp (continuous_const (y := ()).prodMk continuous_id)
  · exact (hG' u _).trans ((congrArg _ (hl u _)).trans (hσ' w))
  · exact (hG u _).trans ((congrArg _ (hr u _)).trans (hσ' w))
  · exact (congrArg _ (hout u _ (by rwa [← norm_doubleAngle θ₀, hσ']))).trans (hσ' w)
  · exact (congrArg _ (h0 _)).trans (hσ' w)
  · rw [norm_doubleAngle, hn, ← norm_doubleAngle θ₀, hσ']
  · have hy : (x a r - θ₀) / 2 ∈ Icc 0 π :=
      ⟨by linarith [(hx0 a r hr).1], by linarith [(hx0 a r hr).2]⟩
    set s := (u : ℝ) * MarkedSurface.shearCutoff δ r with hs
    have hs0 : 0 ≤ s := mul_nonneg u.2.1 (Real.smoothTransition.nonneg _)
    have hs1 : s ≤ 1 :=
      mul_le_one₀ u.2.2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    let z : halfPlane := ⟨polarPoint r ((x a r - θ₀) / 2),
      MarkedSurface.polarPoint_mem_halfPlane hr.1.le hy⟩
    have hz : doubleAngle θ₀ z = polarPlane r (x a r) :=
      (doubleAngle_of_eq hr.1 hy rfl).trans (congrArg _ (by ring))
    have h := hG u z
    rw [hz, doubleAngle_of_eq hr.1 (convex_Icc 0 π hy (Ioo_subset_Icc_self (hc0 a))
      (sub_nonneg.2 hs1) hs0 (by ring)) (hval u a r hr z rfl)] at h
    exact h.trans (congrArg _ (by simp only [smul_eq_mul]; ring))

end Published.Links.IntegerLamination
