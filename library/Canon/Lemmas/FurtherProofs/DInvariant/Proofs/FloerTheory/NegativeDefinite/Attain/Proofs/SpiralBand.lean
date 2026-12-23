import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralTriangle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralOdd

/-!
# Spirals in a band about the meridian

Let a positive band in the place of the meridian have it as core, one strand of the lower circles
as radius `s = L`, away from the others, and the middle circle as the rising curve `s = C r`.
The triangle between the radius, the core and the curve is then the meridian factor of a spiral
triangle.  Its multiplicity at a point of the band is the number of periods of the point in the
triangle, and it is zero off the band out of the thin bands.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_bandSpiral`: the class, its
  multiplicities and the count. -/

open scoped Manifold ContDiff Topology Real ComplexConjugate

open Set Function Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
  Manifold3 FloerAnalysis FloerAnalysis.Surgery

open FloerAnalysis.Isotopy (IsBand IsPositiveAt IsCutSides cutTriangle cutPeriods bandDeriv)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- A continuous function with values in a countable set is constant on a connected set. -/
theorem eq_of_mapsTo_countable {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {f : X → ℝ} (hf : ContinuousOn f s) {Λ : Set ℝ} (hΛ : Λ.Countable) (hm : MapsTo f s Λ) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  by_contra hne
  wlog hlt : f x < f y generalizing x y
  · exact this hy hx (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  refine (Cardinal.Real.Ioo_countable_iff (x := f x) (y := f y)).not.2 (not_le.2 hlt)
    (hΛ.mono fun r hr => ?_)
  obtain ⟨z, hz, rfl⟩ :=
    (hs.image f hf).Icc_subset ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (Ioo_subset_Icc_self hr)
  exact hm hz

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ}
  {hε : 0 < ε} {hε' : ε ≤ 1} (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

/-- **The spiral in a band.**  The class of the spiral triangle, with its multiplicities in the
band and off it, and the odd count of the classes that vanish where it does. -/
theorem exists_bandSpiral (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε3 : 3 * ε < 1)
    (hεr : 2 * ε ≤ F.radius) (hK : Disjoint (F.thinSet (3 * ε) (2 * ε)) K)
    (hadm : (F.quadruple h hS hc).IsAdmissible)
    {G : ℝ × ℝ → S} (hG : IsBand G) (hpos : ∀ s, IsPositiveAt G s) {C : ℝ → ℝ} {L θ b a : ℝ}
    (hC : ContDiff ℝ ∞ C) (hmono : Monotone C) (hθ : ∀ r, C r = L ↔ r = θ) (hd : 0 < deriv C θ)
    (hθ0 : θ ≠ 0) (hθ1 : |θ| < 1)
    (hdisj : ∀ p ∈ cutTriangle C L θ, ∀ i : Fin t, G p ∉ F.band i '' {p | |p.2| < 1})
    (hbase : ∀ p ∈ cutTriangle C L θ, G p ≠ F.base)
    (hrest : IsClosed ((circleSet F.lower ∩ G '' cutTriangle C L θ) \
      G '' {p | |p.2| ≤ |θ| ∧ ∃ k : ℤ, p.1 = L + k * (2 * π)}))
    (hmer : ∀ s, F.meridianSystem (Fin.last t) (Circle.exp (s - a)) = G (s, 0))
    (hmerOnly : ∀ p : ℝ × ℝ, |p.2| ≤ |θ| → G p ∈ circleSet F.meridianSystem → p.2 = 0)
    (hb : b ≠ 0)
    (hmid : ∀ r, |r| < 1 → F.middleSystem hε hε' (Fin.last t) (Circle.exp (b * r)) = G (C r, r))
    (hmidOnly : ∀ p : ℝ × ℝ, |p.2| ≤ |θ| → G p ∈ circleSet (F.middleSystem hε hε') →
      ∃ k : ℤ, p.1 = C p.2 + k * (2 * π))
    {x : (F.quadruple h hS hc).Generator 0 1} {v : (F.quadruple h hS hc).Generator 0 2}
    {τ : Equiv.Perm (Fin (t + 1))} {P V : Fin (t + 1) → S}
    (hx : x.1 = SymmetricProductSpace.mk P) (hv : v.1 = SymmetricProductSpace.mk V)
    (hrun : ∀ r ∈ uIcc 0 θ, ∃ (u : Circle) (a : ℝ), a ≠ 0 ∧
      F.lower (τ.symm (Fin.last t)) u = G (L, r) ∧
      velocity (F.lower (τ.symm (Fin.last t))) u = a * bandDeriv G (L, r) (0, 1))
    (hxL : G (L, 0) = P (τ.symm (Fin.last t))) (hy₀ : G (C 0, 0) = F.torus (0, 3 / 10 * ε))
    (hvL : G (L, θ) = V (τ.symm (Fin.last t)))
    (hloc : ∀ k (i : Fin t), τ k = i.castSucc →
      F.HasLocalTriangle F.meridianSystem (F.middleSystem hε hε') ε k i.castSucc (P k)
        (F.band i (0, 0)) (V k)) :
    ∃ ψ : (F.quadruple h hS hc).TriClass x (h.topFirst hS hc) v,
      IsTriangleIndex (range ∘ (F.quadruple h hS hc).curve 0)
        (range ∘ (F.quadruple h hS hc).curve 1) (range ∘ (F.quadruple h hS hc).curve 2) ψ 0 ∧
      IsTriangleMultiplicity (show (F.quadruple h hS hc).Surface from F.base) ψ 0 ∧
      (∀ p, p ∉ G '' cutTriangle C L θ → (∀ i : Fin t, p ∉ F.band i '' {p | |p.2| ≤ 3 * ε}) →
        IsTriangleMultiplicity (show (F.quadruple h hS hc).Surface from p) ψ 0) ∧
      (∀ i : Fin t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y : ℝ, |y| < 1 → ∀ s : ℝ, s = π - δ ∨ s = π + δ →
        IsTriangleMultiplicity (show (F.quadruple h hS hc).Surface from F.band i (s, y)) ψ 0) ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 → (∀ i : Fin t, G p ∉ F.band i '' {p | |p.2| < 1}) →
        G p ∉ circleSet F.lower →
        G p ∉ circleSet F.meridianSystem → G p ∉ circleSet (F.middleSystem hε hε') →
        IsTriangleMultiplicity (show (F.quadruple h hS hc).Surface from G p) ψ
          ({k : ℤ | (p.1 + k * (2 * π), p.2) ∈ cutTriangle C L θ}.ncard : ℤ)) ∧
      (∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (F.quadruple h hS hc).Surface
          (F.quadruple h hS hc).d)) (Ψ : Fin (t + 1) → ℂ → S) (Φ : ℂ → ℝ × ℝ),
        u ∈ triangleModuli 𝓘(ℝ, Fin (F.quadruple h hS hc).d → ℂ)
          (fun _ => StandardDisk.smulI 0) ψ ∧
        (∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z) ∧
        Ψ (τ.symm (Fin.last t)) = G ∘ Φ ∧
        (∀ k, τ k ≠ Fin.last t → Ψ k '' closedBall 0 1 ⊆ F.piece (τ k)) ∧
        ContinuousOn Φ (closedBall 0 1) ∧ BijOn Φ (closedBall 0 1) (cutTriangle C L θ) ∧
        HasCutSides C L θ Φ ∧ IsSpiralFactors F hε hε' τ Ψ) ∧
      ∀ Δ : MultiAnalyticData (F.quadruple h hS hc),
        Surgery.HasOddCountAt Δ 0 1 2 x.1 (h.topFirst hS hc).1 v.1
          {p | (∀ m, p ∉ circleSet ((F.quadruple h hS hc).curve m)) ∧
            IsTriangleMultiplicity p ψ 0} := by
  classical
  have hheight : ∀ p ∈ cutTriangle C L θ, |p.2| ≤ |θ| := fun p hp => by
    simpa using abs_sub_left_of_mem_uIcc hp.1
  set R : Set (ℝ × ℝ) := {p | |p.2| ≤ |θ| ∧ ∃ k : ℤ, p.1 = L + k * (2 * π)}
  have hsides : IsCutSides G C L θ (G '' R) (circleSet (F.middleSystem hε hε'))
      (circleSet F.meridianSystem) := by
    refine ⟨fun s w hs hw hP hA z hz z' hz' => ?_, fun s w hs hw hP hB z hz z' hz' => ?_,
      fun p hp hp' => hmerOnly p (Isotopy.abs_snd_le_of_mem_cutPeriods hp) hp'⟩
    · refine eq_of_mapsTo_countable hs (continuous_fst.comp_continuousOn hw)
        (countable_range fun k : ℤ => L + k * (2 * π)) (fun y hy => ?_) hz hz'
      obtain ⟨r, ⟨hr, k, hk⟩, e⟩ := hA y hy
      obtain ⟨-, m, hm⟩ := hG.injective r (w y) (hr.trans_lt hθ1)
        ((Isotopy.abs_snd_le_of_mem_cutPeriods (hP y hy)).trans_lt hθ1) e
      exact ⟨k - m, by simp only [comp_apply]; push_cast; linarith⟩
    · refine eq_of_mapsTo_countable hs ((continuous_fst.comp_continuousOn hw).sub
        (hC.continuous.comp_continuousOn (continuous_snd.comp_continuousOn hw)))
        (countable_range fun k : ℤ => (k : ℝ) * (2 * π)) (fun y hy => ?_) hz hz'
      obtain ⟨k, hk⟩ := hmidOnly _ (Isotopy.abs_snd_le_of_mem_cutPeriods (hP y hy)) (hB y hy)
      exact ⟨k, by simp only [comp_apply, Pi.sub_apply]; linarith⟩
  have hsm : ∀ c (j : Fin (t + 1)),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun u : ℝ => F.families hε hε' c j (Circle.exp u) := fun c j =>
    ((F.quadruple h hS hc).isCurveFamily_curve c).contMDiff j
  have hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1
      fun u : ℝ => F.lower (τ.symm (Fin.last t)) (Circle.exp u) := hsm 0 _
  have hβ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1
      fun u : ℝ => F.meridianSystem (Fin.last t) (Circle.exp u) := hsm 1 _
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1
      fun u : ℝ => F.middleSystem hε hε' (Fin.last t) (Circle.exp u) := hsm 2 _
  obtain ⟨Φ, hΦc, hbij, hΦs, hΦd, hfac, hturns⟩ :=
    exists_risingTriangle hG hpos hC hmono hθ
    hd hθ0 hθ1 hsides hα hβ hγ hrun
    (fun s _ => ⟨Circle.exp (s - a), 1, one_ne_zero, hmer s, by
      rw [Complex.ofReal_one, one_mul]
      have hv := hG.velocity_eq hβ (θ := s - a) (q := fun u => (u + a, (0 : ℝ)))
        (((hasDerivAt_id (s - a)).add_const a).prodMk (hasDerivAt_const _ (0 : ℝ)))
        (Eventually.of_forall fun u => by
          have := hmer (u + a)
          rwa [add_sub_cancel_right] at this)
      simpa using hv⟩)
    fun r hr => by
      have hr1 : |r| < 1 := lt_of_le_of_lt (by simpa using abs_sub_left_of_mem_uIcc hr) hθ1
      have hev : ∀ᶠ u in 𝓝 (b * r), F.middleSystem hε hε' (Fin.last t) (Circle.exp u) =
          G (C (u / b), u / b) := by
        have hlim : ∀ᶠ u in 𝓝 (b * r), |u / b| < 1 :=
          ((continuous_id.div_const b).abs.tendsto (b * r)).eventually
            (eventually_lt_nhds (by simpa [mul_div_cancel_left₀ _ hb] using hr1))
        filter_upwards [hlim] with u hu
        rw [← hmid _ hu, mul_div_cancel₀ u hb]
      refine ⟨Circle.exp (b * r), 1 / b, one_div_ne_zero hb, hmid r hr1, ?_⟩
      have h1 : HasDerivAt (fun u => u / b) (1 / b) (b * r) := (hasDerivAt_id _).div_const b
      have hq : HasDerivAt (fun u => (C (u / b), u / b)) (deriv C r * (1 / b), 1 / b) (b * r) :=
        (((hC.differentiable (by simp) r).hasDerivAt).comp_of_eq _ h1
          (mul_div_cancel_left₀ r hb).symm).prodMk h1
      rw [hG.velocity_eq hγ hq hev, mul_div_cancel_left₀ r hb,
        show (deriv C r * (1 / b), 1 / b) = (1 / b) • ((deriv C r, 1) : ℝ × ℝ) from
          Prod.ext (by simp [mul_comm]) (by simp), map_smul, Complex.real_smul]
  obtain ⟨hΦx, hΦy, hΦv, -⟩ := id hΦs
  have himg : (G ∘ Φ) '' closedBall 0 1 = G '' cutTriangle C L θ := by
    rw [image_comp, hbij.image_eq]
  -- the first set may be all lower circles
  have hfac' : IsTriangleFactor (circleSet F.lower) (circleSet F.meridianSystem)
      (circleSet (F.middleSystem hε hε')) (G ∘ Φ) := by
    refine isTriangleFactor_widen hfac ?_ (himg ▸ hrest)
      ⟨(L, 0), ⟨by simp, 0, by simp⟩, (congrArg G hΦx).symm⟩
      fun z hz hre => mem_iUnion.2 ⟨_, (hturns.mem hz).1 hre⟩
    have hcpt : IsCompact (G '' cutTriangle C L θ) :=
      himg ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hfac.continuousOn
    have hR : G '' R ∩ G '' cutTriangle C L θ =
        G '' (cutTriangle C L θ ∩ {p | ∃ k : ℤ, p.1 = L + k * (2 * π)}) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨r, ⟨hr, k, hk⟩, rfl⟩, p, hp, e⟩
        obtain ⟨-, m, hm⟩ := hG.injective p r ((hheight p hp).trans_lt hθ1) (hr.trans_lt hθ1) e
        exact ⟨p, ⟨hp, k + m, by push_cast; linarith⟩, e⟩
      · rintro _ ⟨p, ⟨hp, hk⟩, rfl⟩
        exact ⟨⟨p, ⟨hheight p hp, hk⟩, rfl⟩, p, hp, rfl⟩
    rw [himg, hR]
    have hclosed : IsClosed {p : ℝ × ℝ | ∃ k : ℤ, p.1 = L + k * (2 * π)} := by
      have he : {p : ℝ × ℝ | ∃ k : ℤ, p.1 = L + k * (2 * π)} =
          (fun p : ℝ × ℝ => (p.1 - L) / (2 * π)) ⁻¹' range ((↑) : ℤ → ℝ) := by
        ext p
        exact exists_congr fun k => by
          rw [eq_div_iff Real.two_pi_pos.ne']
          constructor <;> intro hk <;> linarith
      rw [he]
      exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)
    have hT : IsCompact (cutTriangle C L θ) :=
      hbij.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hΦc
    exact ((hT.inter_right hclosed).image hG.contMDiff.continuous).isClosed
  obtain ⟨ψ, hind, hw, hout, hphase, hmult, ⟨u, Ψ, hu, hu', hΨ₀, hΨp, hΨs⟩,
      hodd⟩ :=
    exists_spiralTriangle hS hc h hε3 hεr hK hadm hx hv
    hfac' hturns ((congrArg G hΦx).trans hxL) ((congrArg G hΦy).trans hy₀)
    ((congrArg G hΦv).trans hvL)
    (fun i => by rw [himg]; exact disjoint_left.2 fun _ ⟨p, hp, e⟩ hb => hdisj p hp i (e ▸ hb))
    (by rw [himg]; exact fun ⟨p, hp, e⟩ => hbase p hp e) hloc
  refine ⟨ψ, hind, hw, fun p hp => hout p (himg ▸ hp), hphase, fun p hp hpp hl hm hdl => ?_,
    ⟨u, Ψ, Φ, hu, hu', hΨ₀, hΨp, hΦc, hbij, hΦs, hΨs⟩, hodd⟩
  set N : Set ℤ := {k | (p.1 + k * (2 * π), p.2) ∈ cutTriangle C L θ} with hN
  have hinj : Injective fun k : ℤ => ((p.1 + k * (2 * π), p.2) : ℝ × ℝ) := fun k k' e => by
    simpa [Real.pi_ne_zero] using congrArg Prod.fst e
  have hfin : N.Finite := by
    obtain ⟨lo', hlo⟩ := exists_int_lt ((min L (C p.2) - p.1) / (2 * π))
    obtain ⟨hi', hhi⟩ := exists_int_gt ((max L (C p.2) - p.1) / (2 * π))
    refine (Set.finite_Icc lo' hi').subset fun k hk => ?_
    obtain ⟨-, h1, h2⟩ := hk
    have a1 : (lo' : ℝ) < k := hlo.trans_le ((div_le_iff₀ Real.two_pi_pos).2 (by
      linarith [show min L (C p.2) ≤ p.1 + k * (2 * π) from h1]))
    have a2 : (k : ℝ) < hi' := ((le_div_iff₀ Real.two_pi_pos).2 (by
      linarith [show p.1 + k * (2 * π) ≤ max L (C p.2) from h2])).trans_lt hhi
    exact ⟨(by exact_mod_cast a1.le), by exact_mod_cast a2.le⟩
  have hpre : ∀ k : ℤ, k ∈ N → invFunOn Φ (closedBall 0 1) (p.1 + k * (2 * π), p.2) ∈
      closedBall (0 : ℂ) 1 ∧
      Φ (invFunOn Φ (closedBall 0 1) (p.1 + k * (2 * π), p.2)) = (p.1 + k * (2 * π), p.2) :=
    fun k hk => ⟨invFunOn_mem (hbij.surjOn hk), invFunOn_eq (hbij.surjOn hk)⟩
  set s : Finset ℂ :=
    hfin.toFinset.image fun k : ℤ => invFunOn Φ (closedBall 0 1) (p.1 + k * (2 * π), p.2)
  have hs : ∀ z, z ∈ s ↔ z ∈ closedBall (0 : ℂ) 1 ∧ (G ∘ Φ) z = G p := fun z => by
    simp only [s, Finset.mem_image, Set.Finite.mem_toFinset, comp_apply]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(hpre k hk).1, ?_⟩
      rw [(hpre k hk).2]
      exact hG.periodic_int k p.1 p.2
    · rintro ⟨hz, e⟩
      obtain ⟨h2, k, hk⟩ := hG.injective (Φ z) p
        ((hheight _ (hbij.mapsTo hz)).trans_lt hθ1) hp e
      have hp' : Φ z = (p.1 + k * (2 * π), p.2) := Prod.ext (by linarith) h2
      have hkN : k ∈ N := by rw [hN, mem_ofPred_eq, ← hp']; exact hbij.mapsTo hz
      exact ⟨k, hkN, hbij.injOn (hpre k hkN).1 hz ((hpre k hkN).2.trans hp'.symm)⟩
  have hder : ∀ z ∈ s, deriv (fun w => chartAt ℂ (G p) ((G ∘ Φ) w)) z ≠ 0 := fun z hz => by
    obtain ⟨hzb, hzp⟩ := (hs z).1 hz
    have hzi : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hzb).lt_of_ne fun hn => by
        obtain ⟨h1, h2, h3⟩ := hturns.mem (z := z) hn
        rw [comp_apply] at h1 h2 h3 hzp
        rw [hzp] at h1 h2 h3
        rcases le_total 0 z.re with hre | hre
        · exact hl (mem_iUnion.2 ⟨_, h1 hre⟩)
        rcases le_total z.im 0 with him | him
        · exact hm (mem_iUnion.2 ⟨_, h2 hre him⟩)
        · exact hdl (mem_iUnion.2 ⟨_, h3 hre him⟩))
    rw [comp_apply] at hzp
    rw [← hzp]
    exact hΦd z hzi
  have hcard : s.card = N.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    refine Finset.card_image_of_injOn fun k hk k' hk' e => hinj ?_
    simp only [Set.Finite.coe_toFinset] at hk hk'
    show ((p.1 + k * (2 * π), p.2) : ℝ × ℝ) = (p.1 + k' * (2 * π), p.2)
    rw [← (hpre k hk).2, ← (hpre k' hk').2]
    exact congrArg Φ e
  rw [← hcard]
  exact hmult _ hpp hl hm hdl s hs hder

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
