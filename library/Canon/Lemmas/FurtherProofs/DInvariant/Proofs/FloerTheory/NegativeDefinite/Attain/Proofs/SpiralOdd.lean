import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralProduct
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralRegion
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleSmallRegions

/-!
# The odd count at a spiral

A factor in the place of the meridian, which may wind round it several times, and the local
triangles in the tunnels make one triangle at a generator of the lower circles and the meridian
family, the first top and one of the lower circles and the middle family.  Its index is zero, it
vanishes outside the factor and the thin set, off the tunnels it has the multiplicities of the
factor, and the
classes that vanish where it does have eventually oddly many triangles.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSpiralFactors`: what the factors satisfy.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_spiralTriangle`: the triangle and
  its count. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
  Manifold3 FloerAnalysis FloerAnalysis.Surgery FurtherProofs.DInvariant.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ}
  {hε : 0 < ε} {hε' : ε ≤ 1} (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

/-- The factors of a spiral triangle, one on each lower circle `k` and the upper circles `τ k`:
in a tunnel the factor lies over less than a turn about the first top and meets the core beside
its right side only at the ends. -/
def IsSpiralFactors (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (τ : Equiv.Perm (Fin (t + 1))) (Ψ : Fin (t + 1) → ℂ → S) : Prop :=
  (∀ k, ContinuousOn (Ψ k) (closedBall 0 1)) ∧
    (∀ k, HasFactorTurns (F.lower k) (F.meridianSystem (τ k)) (F.middleSystem hε hε' (τ k))
      (Ψ k)) ∧
    ∀ k (i : Fin t), τ k = i.castSucc → Ψ k (-1) = F.band i (0, 0) ∧
      (∃ L R : ℝ, -π < L ∧ R < π ∧
        Ψ k '' closedBall 0 1 ⊆ F.band i '' (Icc L R ×ˢ Icc (-(3 * ε)) (3 * ε))) ∧
      ∀ z : ℂ, ‖z‖ = 1 → 0 < z.re → Ψ k z ∉ range (F.meridianSystem i.castSucc)

/-- **The spiral triangle.**  A factor at the meridian and local triangles in the tunnels give a
class of index zero whose multiplicity at a point off the tunnels is the number of times the factor
takes it, zero off it and the thin bands and next to the phase opposite the
vertices in the tunnels, represented by the product, and whose vanishing points see eventually
oddly many triangles. -/
theorem exists_spiralTriangle (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε3 : 3 * ε < 1)
    (hεr : 2 * ε ≤ F.radius) (hK : Disjoint (F.thinSet (3 * ε) (2 * ε)) K)
    (hadm : (F.quadruple h hS hc).IsAdmissible)
    {x : (F.quadruple h hS hc).Generator 0 1} {v : (F.quadruple h hS hc).Generator 0 2}
    {τ : Equiv.Perm (Fin (t + 1))} {P V : Fin (t + 1) → S}
    (hx : x.1 = SymmetricProductSpace.mk P) (hv : v.1 = SymmetricProductSpace.mk V)
    {Ψ₀ : ℂ → S}
    (hF₀ : IsTriangleFactor (circleSet F.lower) (circleSet F.meridianSystem)
      (circleSet (F.middleSystem hε hε')) Ψ₀)
    (hT₀ : HasFactorTurns (F.lower (τ.symm (Fin.last t))) (F.meridianSystem (Fin.last t))
      (F.middleSystem hε hε' (Fin.last t)) Ψ₀)
    (hx₀ : Ψ₀ (-Complex.I) = P (τ.symm (Fin.last t)))
    (hy₀ : Ψ₀ (-1) = F.torus (0, 3 / 10 * ε))
    (hv₀ : Ψ₀ Complex.I = V (τ.symm (Fin.last t)))
    (hdisj : ∀ i : Fin t, Disjoint (Ψ₀ '' closedBall 0 1) (F.band i '' {p | |p.2| < 1}))
    (hb₀ : F.base ∉ Ψ₀ '' closedBall 0 1)
    (hloc : ∀ k (i : Fin t), τ k = i.castSucc →
      F.HasLocalTriangle F.meridianSystem (F.middleSystem hε hε') ε k i.castSucc (P k)
        (F.band i (0, 0)) (V k)) :
    ∃ ψ : (F.quadruple h hS hc).TriClass x (h.topFirst hS hc) v,
      IsTriangleIndex (range ∘ (F.quadruple h hS hc).curve 0)
        (range ∘ (F.quadruple h hS hc).curve 1) (range ∘ (F.quadruple h hS hc).curve 2) ψ 0 ∧
      IsTriangleMultiplicity (show (F.quadruple h hS hc).Surface from F.base) ψ 0 ∧
      (∀ p, p ∉ Ψ₀ '' closedBall 0 1 → (∀ i : Fin t, p ∉ F.band i '' {p | |p.2| ≤ 3 * ε}) →
        IsTriangleMultiplicity (show (F.quadruple h hS hc).Surface from p) ψ 0) ∧
      (∀ i : Fin t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y : ℝ, |y| < 1 → ∀ s : ℝ, s = π - δ ∨ s = π + δ →
        IsTriangleMultiplicity (show (F.quadruple h hS hc).Surface from F.band i (s, y)) ψ 0) ∧
      (∀ p, (∀ i : Fin t, p ∉ F.band i '' {p | |p.2| < 1}) → p ∉ circleSet F.lower →
        p ∉ circleSet F.meridianSystem →
        p ∉ circleSet (F.middleSystem hε hε') → ∀ s : Finset ℂ,
        (∀ z, z ∈ s ↔ z ∈ closedBall (0 : ℂ) 1 ∧ Ψ₀ z = p) →
        (∀ z ∈ s, deriv (fun w => chartAt ℂ p (Ψ₀ w)) z ≠ 0) →
        IsTriangleMultiplicity (show (F.quadruple h hS hc).Surface from p) ψ s.card) ∧
      (∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (F.quadruple h hS hc).Surface
          (F.quadruple h hS hc).d)) (Ψ : Fin (t + 1) → ℂ → S),
        u ∈ triangleModuli 𝓘(ℝ, Fin (F.quadruple h hS hc).d → ℂ)
          (fun _ => StandardDisk.smulI 0) ψ ∧
        (∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z) ∧
        Ψ (τ.symm (Fin.last t)) = Ψ₀ ∧
        (∀ k, τ k ≠ Fin.last t → Ψ k '' closedBall 0 1 ⊆ F.piece (τ k)) ∧
        IsSpiralFactors F hε hε' τ Ψ) ∧
      ∀ Δ : MultiAnalyticData (F.quadruple h hS hc),
        Surgery.HasOddCountAt Δ 0 1 2 x.1 (h.topFirst hS hc).1 v.1
          {p | (∀ m, p ∉ circleSet ((F.quadruple h hS hc).curve m)) ∧
            IsTriangleMultiplicity p ψ 0} := by
  classical
  set T : Fin (t + 1) → S :=
    Fin.snoc (α := fun _ => S) (fun i => F.band i (0, 0)) (F.torus (0, 3 / 10 * ε)) with hT
  -- one factor for each lower circle
  have hex : ∀ k, ∃ Ψ : ℂ → S,
      IsTriangleFactor (circleSet F.lower) (circleSet F.meridianSystem)
        (circleSet (F.middleSystem hε hε')) Ψ ∧
      HasFactorTurns (F.lower k) (F.meridianSystem (τ k)) (F.middleSystem hε hε' (τ k)) Ψ ∧
      Ψ (-Complex.I) = P k ∧ Ψ (-1) = T (τ k) ∧ Ψ Complex.I = V k ∧
      (τ k ≠ Fin.last t → Ψ '' closedBall 0 1 ⊆ F.piece (τ k)) ∧ F.base ∉ Ψ '' closedBall 0 1 ∧
      (∀ i : Fin t, τ k = i.castSucc → ∃ L R : ℝ, -π < L ∧ R < π ∧
        Ψ '' closedBall 0 1 ⊆ F.band i '' (Icc L R ×ˢ Icc (-(3 * ε)) (3 * ε))) ∧
      (τ k = Fin.last t → Ψ = Ψ₀) ∧
      ∀ i : Fin t, τ k = i.castSucc → ∀ z : ℂ, ‖z‖ = 1 → 0 < z.re →
        Ψ z ∉ range (F.meridianSystem i.castSucc) := by
    intro k
    cases e : τ k using Fin.lastCases with
    | last =>
      obtain rfl : k = τ.symm (Fin.last t) := by rw [← e, τ.symm_apply_apply]
      exact ⟨Ψ₀, hF₀, hT₀, hx₀, by simp [hT, hy₀], hv₀, fun g => absurd rfl g, hb₀,
        fun i g => absurd g.symm (Fin.castSucc_ne_last i), fun _ => rfl,
        fun i g => absurd g.symm (Fin.castSucc_ne_last i)⟩
    | cast i =>
      obtain ⟨W, E, Φ, Ψ, φ, hreg, h1, h2, h3, hW⟩ := hloc k i e
      have hp := hW.subset_piece hε3 hεr
      have himg : Ψ '' closedBall 0 1 = W := hreg.region.image_eq
      have hin : ∀ {a : Fin 4}, a ≠ 0 →
          circleSet (F.families hε hε' a) ∩ W ⊆ range (F.families hε hε' a i.castSucc) := by
        intro a ha p hpm
        obtain ⟨c, hc'⟩ := mem_iUnion.1 hpm.1
        obtain rfl := F.eq_of_mem_piece (hp hpm.2)
          (TriangleFrame.range_families_subset_piece h.lt_half h.le_radius ha c hc')
        exact hc'
      have hfin : (range (F.meridianSystem i.castSucc) ∩
          range (F.middleSystem hε hε' i.castSucc)).Finite :=
        (finite_curves_inter ((F.quadruple h hS hc).isCurveFamily_curve 1)
          ((F.quadruple h hS hc).isCurveFamily_curve 2) (h.crosses 1 2 (by decide))).subset
          fun p hp => ⟨mem_iUnion.2 ⟨_, hp.1⟩, mem_iUnion.2 ⟨_, hp.2⟩⟩
      refine ⟨Ψ, isTriangleFactor_region hreg (subset_iUnion (fun k => range (F.lower k)) k)
          (hin (a := 1) (by decide)) (hin (a := 2) (by decide)) hfin,
        hreg.hasFactorTurns, h1, by simp [hT, h2], h3, fun _ => himg ▸ hp,
        fun hm => disjoint_left.1 hK (hW.subset_thinSet (himg ▸ hm))
          (h.isFarData.subset h.base_mem),
        ?_, fun g => absurd g (Fin.castSucc_ne_last i), fun i' e' z hz hre hm => ?_⟩
      -- the right side meets the core only at its ends
      swap
      · obtain rfl := Fin.castSucc_injective _ e'
        have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
        have h := (hreg.region.side_left _ (hreg.region.inv_mapsTo hzb) (Or.inl hm)).2
        rw [hreg.region.right_inv z hzb] at h
        exact hre.not_ge h
      -- the arc of a local triangle is shorter than a half turn and holds the phase zero
      intro i' e'
      obtain rfl := Fin.castSucc_injective _ e'
      obtain ⟨L, R, hLR, hK'⟩ := hW.1 i rfl
      obtain ⟨⟨s₀, y₀⟩, ⟨⟨hs₁, hs₂⟩, hy⟩, he⟩ :=
        hK' (himg ▸ mem_image_of_mem Ψ (by simp : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1))
      rw [h2] at he
      obtain ⟨-, m, hm⟩ := (F.isBand i).injective (s₀, y₀) (0, 0)
        (show |y₀| < 1 from abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) (by simp) he
      simp only [sub_zero] at hm
      refine ⟨L - m * (2 * π), R - m * (2 * π), by linarith, by linarith,
        himg ▸ hK'.trans ?_⟩
      rintro _ ⟨⟨s, y⟩, ⟨hs, hy'⟩, rfl⟩
      exact ⟨(s - m * (2 * π), y), ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hy'⟩, by
        simpa [sub_eq_add_neg] using ((F.isBand i).periodic_int (-m) s y)⟩
  choose Ψ hF hturn hxk hyk hvk hpk hbk hthin hlast hside using hex
  obtain ⟨ψ, u, hu, huψ, hind, hzero, hodd⟩ := exists_permuted_oddCount (M := F.quadruple h hS hc)
    (i := 0) (j := 1) (l := 2) 1 τ τ hF hturn
    (fun k k' hne => by
      show Disjoint (Ψ k '' closedBall 0 1) (Ψ k' '' closedBall 0 1)
      have hne' : τ k ≠ τ k' := τ.injective.ne hne
      -- the factor in the place of the meridian misses the tunnels
      have hmix : ∀ {a b : Fin (t + 1)}, τ a = Fin.last t → τ b ≠ Fin.last t →
          Disjoint (Ψ a '' closedBall 0 1) (Ψ b '' closedBall 0 1) := fun {a b} ea eb => by
        obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 eb
        rw [hlast a ea]
        refine (hdisj i).mono_right ((hpk b eb).trans (le_of_eq ?_))
        rw [← hi, TriangleFrame.piece, Fin.snoc_castSucc]
      by_cases ek : τ k = Fin.last t
      · exact hmix ek (ek ▸ hne'.symm)
      by_cases ek' : τ k' = Fin.last t
      · exact (hmix ek' ek).symm
      · exact disjoint_left.2 fun p hp hp' =>
          hne' (F.eq_of_mem_piece (hpk k ek hp) (hpk k' ek' hp')))
    (x := x) (y := h.topFirst hS hc) (v := v)
    (hx.trans (congrArg _ (funext fun k => (hxk k).symm)))
    ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨τ, funext fun k => hyk k⟩)
    (hv.trans (congrArg _ (funext fun k => (hvk k).symm)))
    (fun _ k => hbk k) (by decide) (by decide) (by decide) hadm
  refine ⟨ψ, hind, hzero _ hbk, fun p hp hp' => hzero _ fun k hk => ?_, fun i => ?_,
    fun p hp hl hm hd s hs hder => ?_,
    ⟨u, Ψ, huψ, hu, hlast _ (τ.apply_symm_apply _), hpk, fun k => (hF k).continuousOn, hturn,
      fun k i e => ⟨by rw [hyk k, e, hT, Fin.snoc_castSucc], hthin k i e, hside k i e⟩⟩, hodd⟩
  · by_cases e : τ k = Fin.last t
    · exact hp (hlast k e ▸ hk)
    · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 e
      obtain ⟨L, R, -, -, hsub'⟩ := hthin k i hi.symm
      obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hsub' hk
      exact hp' i ⟨q, abs_le.2 ⟨hq.1, hq.2⟩, rfl⟩
  · -- next to the opposite phase no factor passes
    obtain ⟨L, R, hL, hR, hsub'⟩ := hthin (τ.symm i.castSucc) i (τ.apply_symm_apply _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds (show (0 : ℝ) < π - R by
      linarith)),
      mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds (show (0 : ℝ) < L + π by linarith)),
      self_mem_nhdsWithin] with δ hδR hδL hδ0 y hy s hs
    refine hzero _ fun k hk => ?_
    by_cases e : τ k = Fin.last t
    · exact disjoint_left.1 (hdisj i) (hlast k e ▸ hk) ⟨(s, y), hy, rfl⟩
    have hpi : F.band i (s, y) ∈ F.piece i.castSucc := by
      rw [TriangleFrame.piece, Fin.snoc_castSucc]; exact ⟨(s, y), hy, rfl⟩
    obtain rfl : k = τ.symm i.castSucc :=
      τ.eq_symm_apply.2 (F.eq_of_mem_piece (hpk k e hk) hpi)
    obtain ⟨⟨s', y'⟩, ⟨hs', hy'⟩, he⟩ := hsub' hk
    obtain ⟨-, m, hm⟩ := (F.isBand i).injective (s', y') (s, y)
      (show |y'| < 1 from abs_lt.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩) hy he
    have hδ0' : (0 : ℝ) < δ := hδ0
    have hπ := Real.pi_pos
    have h1 : (m : ℝ) * (2 * π) < 0 := by
      rcases hs with rfl | rfl <;> linarith [hs'.2]
    have h2 : (-1 : ℝ) * (2 * π) < m * (2 * π) := by
      rcases hs with rfl | rfl <;> linarith [hs'.1]
    have h1' : (m : ℝ) < 0 := by nlinarith
    have h2' : (-1 : ℝ) < m := lt_of_mul_lt_mul_right h2 (by positivity)
    have h1'' : m < 0 := by exact_mod_cast h1'
    have h2'' : (-1 : ℤ) < m := by exact_mod_cast h2'
    omega
  obtain ⟨hW, hclass, -⟩ := id huψ
  have e₀ : Ψ (τ.symm (Fin.last t)) = Ψ₀ := hlast _ (τ.apply_symm_apply _)
  refine ⟨u, hW, hclass, hasMultiplicity_factors hF hu hW hl hm hd (τ.symm (Fin.last t)) s
    (by rw [e₀]; exact hs) (by rw [e₀]; exact hder) fun m hm' hmem =>
      hm' (τ.injective ((?_ : τ m = Fin.last t).trans (τ.apply_symm_apply _).symm))⟩
  by_contra em
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 em
  have hm := hpk m em hmem
  rw [← hi, TriangleFrame.piece, Fin.snoc_castSucc] at hm
  exact hp i hm

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
