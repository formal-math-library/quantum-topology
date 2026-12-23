/-
The regions of the small triangles of the move of the basepoint.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.FrameTransport
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingTheta
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductCurves
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductStrands
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductWaves

/-!
# The regions of the products

Over the core of a tunnel three families of waves bound the triangle of three waves.  At the
meridian the translated curve is a straight strand beside the radius opposite to that of the
longitude, and it bounds with the core and the first curve of the move, or with the two curves of
the move, the triangle between two graphs up to their next crossing.  These regions are disjoint
and each meets only its own circles of the two later families.

## Main definitions

* `KnotFloer.SurgeryFormula.MoveRegions`: a region of a translate for every index.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_moveRegions`: the tunnels joined to a region at
  the meridian.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_dipRegion`, `exists_lowRegion`: the regions at
  the meridian of the first two steps.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Real Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.HS HeegaardFloer
open FloerAnalysis.Isotopy (IsBand wave contDiff_wave periodic_wave abs_wave_le waveArg topPoint)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv_of_periodic {f : ℝ → ℝ} {P : ℝ} (h : Periodic f P) : Periodic (deriv f) P :=
  fun x => by rw [← deriv_comp_add_const, funext h]

/-- Two independent waves are somewhere positive together. -/
theorem exists_wave_pos {v w : ℝ × ℝ} (h : v.1 * w.2 - v.2 * w.1 ≠ 0) :
    ∃ x, 0 < wave v x ∧ 0 < wave w x := by
  set Δ := v.1 * w.2 - v.2 * w.1
  set z : ℂ := ⟨(v.1 - w.1) / Δ, (w.2 - v.2) / Δ⟩
  have key : ∀ d : ℝ × ℝ, d.1 * (w.2 - v.2) + d.2 * (v.1 - w.1) = Δ →
      0 < wave d z.arg := fun d hd => by
    have h1 : ‖z‖ * wave d z.arg = 1 := by
      rw [wave, mul_add, mul_left_comm, mul_left_comm ‖z‖ d.2, Complex.norm_mul_sin_arg,
        Complex.norm_mul_cos_arg]
      simp only [z]
      field_simp
      linarith
    exact pos_of_mul_pos_right (h1 ▸ one_pos) (norm_nonneg z)
  exact ⟨z.arg, key v (by simp only [Δ]; ring), key w (by simp only [Δ]; ring)⟩

/-- Regions of small translates for the circles of each index of three families, disjoint and
each meeting only its own circles of the last two. -/
structure MoveRegions (a b c : Fin d → Circle → S) where
  /-- The regions. -/
  K : Fin d → Set S
  /-- Their sides. -/
  E : Fin d → Set S
  /-- The conformal maps. -/
  Φ : Fin d → S → ℂ
  /-- The inverse maps. -/
  Ψ : Fin d → ℂ → S
  /-- The charts. -/
  φ : Fin d → OpenPartialHomeomorph S ℂ
  /-- They are regions of translates. -/
  region : ∀ k, IsTranslateRegion (circleSet a) (a k) (b k) (c k) (K k) (E k) (Φ k) (Ψ k) (φ k)
  /-- They are disjoint. -/
  disjoint : Pairwise (onFun Disjoint K)
  /-- Each meets only its own circles of the last two families. -/
  other : ∀ k, ∀ p ∈ K k, p ∈ circleSet b ∪ circleSet c → p ∈ range (b k) ∪ range (c k)

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A narrower upright strand. -/
theorem IsUprightStrand.mono {G : ℝ × ℝ → S} {a : Fin d → Circle → S} {k : Fin d} {x η η' r : ℝ}
    (h : IsUprightStrand G a k x η r) (hη : 0 < η') (hle : η' ≤ η) :
    IsUprightStrand G a k x η' r :=
  { h with width_pos := hη, only := fun p hp hp' => h.only p (hp.trans_le hle) hp' }

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- An upright strand stays upright in the image of the band under an injection that fixes its
family pointwise. -/
theorem IsUprightStrand.comp_of_fixed {G : ℝ × ℝ → S} {a : Fin d → Circle → S} {k : Fin d}
    {x η r : ℝ} (h : IsUprightStrand G a k x η r) {e : S → S} (he : Injective e)
    (hfix : ∀ p ∈ circleSet a, e p = p) : IsUprightStrand (e ∘ G) a k x η r where
  width_pos := h.width_pos
  height_pos := h.height_pos
  mem t ht := by
    rw [comp_apply, hfix _ (mem_iUnion.2 ⟨k, h.mem t ht⟩)]
    exact h.mem t ht
  only p hp hp' hmem := h.only p hp hp' (he (hfix _ hmem) ▸ hmem)
  velocity t ht u hu := by
    rw [comp_apply, hfix _ (mem_iUnion.2 ⟨k, h.mem t ht⟩)] at hu
    obtain ⟨q, μ, hμ, hq, hq0, hev⟩ := h.velocity t ht u hu
    refine ⟨q, μ, hμ, hq, hq0, hev.mono fun φ hφ => ?_⟩
    simp only [comp_apply] at hφ ⊢
    rw [← hφ, hfix _ (mem_iUnion.2 ⟨k, mem_range_self _⟩)]

variable [RiemannSurface S] {t : ℕ} {F : WindingFrame S (t + 1)}

omit [RiemannSurface S] in
/-- A wave family meets the middle half of a tunnel only in its wave there. -/
theorem eq_wave_of_mem_waveFamily {v : ℝ × ℝ} {γ : Circle → S} (hv : |v.1| + |v.2| ≤ 1 / 2)
    (hγ : MissesTunnels F γ) {k : Fin (t + 1)} (hk : k ≠ F.μ) {p : ℝ × ℝ} (hp : |p.2| ≤ 1 / 2)
    {i : Fin (t + 1)} (h : F.band k p ∈ range (waveFamily F v γ i)) :
    i = k ∧ p.2 = wave v p.1 := by
  obtain ⟨u, hu⟩ := h
  rcases eq_or_ne i F.μ with rfl | hi
  · rw [waveFamily_self] at hu
    exact absurd hu.symm (hγ k hk p hp u)
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  rw [waveFamily_exp v γ hi] at hu
  have hs : |wave v s| < 1 := (abs_wave_le v s).trans_lt (by linarith)
  have hp1 : |p.2| < 1 := hp.trans_lt (by norm_num)
  obtain rfl := F.band_disjoint i k _ _ hs hp1 hu
  exact ⟨rfl, eq_apply_of_band_eq (F.isBand i) (periodic_wave v) hp1 hs hu.symm⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ}
  {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

namespace IsTwistedSystem

variable [PreconnectedSpace S] (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

/-- **The regions of all indices**: those of the waves of the tunnels and one at the meridian out
of the middle halves of the tunnels. -/
theorem exists_moveRegions {vb vc : ℝ × ℝ} (hvb : |vb.1| + |vb.2| ≤ 1 / 4)
    (hvc : |vc.1| + |vc.2| ≤ 1 / 4)
    (hab : |(vb - (1 / 4, 0)).1| + |(vb - (1 / 4, 0)).2| < 1 / 3)
    (hac : |(vc - (1 / 4, 0)).1| + |(vc - (1 / 4, 0)).2| < 1 / 3)
    (hind : (vb - (1 / 4, 0)).1 * (vc - (1 / 4, 0)).2 -
      (vb - (1 / 4, 0)).2 * (vc - (1 / 4, 0)).1 ≠ 0)
    {γb γc : Circle → S} (hγb : MissesTunnels F γb) (hγc : MissesTunnels F γc)
    {K₀ E₀ : Set S} {Φ₀ : S → ℂ} {Ψ₀ : ℂ → S} {φ₀ : OpenPartialHomeomorph S ℂ}
    (hreg : IsTranslateRegion (circleSet (fractionalFamily F δ)) δ γb γc K₀ E₀ Φ₀ Ψ₀ φ₀)
    (hK : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → F.band k p ∉ K₀) :
    ∃ R : MoveRegions (fractionalFamily F δ) (waveFamily F vb γb) (waveFamily F vc γc),
      R.K F.μ = K₀ ∧ R.Ψ F.μ = Ψ₀ ∧ ∀ k, k ≠ F.μ →
        R.K k ⊆ F.band k '' {p | |p.2| ≤ 1 / 4 ∧
          p.2 ∈ uIcc (wave (1 / 4, 0) p.1) (wave vb p.1) ∧
          p.2 ∈ uIcc (wave vb p.1) (wave vc p.1)} ∧
        R.Ψ k (-Complex.I) = topPoint F.band (1 / 4, 0) vb k ∧
        R.Ψ k (-1) = topPoint F.band vb vc k ∧
        R.Ψ k Complex.I = topPoint F.band (1 / 4, 0) vc k := by
  classical
  have hδ := D.second.missesTunnels
  have hva : |((1 / 4 : ℝ), (0 : ℝ)).1| + |((1 / 4 : ℝ), (0 : ℝ)).2| ≤ 1 / 4 := by norm_num
  have htop : ∀ k v v', topPoint F.band v v' k = F.band k (waveArg v v', wave v (waveArg v v')) :=
    fun k v v' => by simp [topPoint, Isotopy.topAngle, F.isPositiveAt_band k]
  choose K E Φ Ψ φ hT hsub hx hy hv using fun k : {k // k ≠ F.μ} =>
    exists_waveRegion (F.isBand k) (F.isPositiveAt_band k) (A := circleSet (fractionalFamily F δ))
      hva hvb hab hac hind
      (fun p hp hmem => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
        rw [← waveFamily_translate] at hi
        exact (eq_wave_of_mem_waveFamily (hva.trans (by norm_num)) hδ k.2
          (hp.trans (by norm_num)) hi).2)
      (fun p hp => mem_iUnion.2 ⟨k, by
        rwa [← waveFamily_translate, waveFamily_of_ne _ _ k.2]⟩)
  set K' : Fin (t + 1) → Set S := fun k => if h : k ≠ F.μ then K ⟨k, h⟩ else K₀
  have hband : ∀ k, k ≠ F.μ → ∀ p ∈ K' k, ∃ x : ℝ × ℝ, |x.2| ≤ 1 / 4 ∧ F.band k x = p :=
    fun k hk p hp => by
      simp only [K', dif_pos hk] at hp
      exact image_mono (fun _ h => h.1) (hsub _ hp)
  refine ⟨{
    K := K'
    E := fun k => if h : k ≠ F.μ then E ⟨k, h⟩ else E₀
    Φ := fun k => if h : k ≠ F.μ then Φ ⟨k, h⟩ else Φ₀
    Ψ := fun k => if h : k ≠ F.μ then Ψ ⟨k, h⟩ else Ψ₀
    φ := fun k => if h : k ≠ F.μ then φ ⟨k, h⟩ else φ₀
    region := fun k => ?_
    disjoint := fun i j hij => ?_
    other := fun k p hp hmem => ?_ }, ?_, ?_, fun k hk => ?_⟩
  · rcases eq_or_ne k F.μ with rfl | hk
    · simpa [K', waveFamily_self, fractionalFamily_self] using hreg
    · simp only [K', dif_pos hk]
      conv => arg 2; rw [← waveFamily_translate, waveFamily_of_ne _ _ hk]
      rw [waveFamily_of_ne _ _ hk, waveFamily_of_ne _ _ hk]
      exact hT ⟨k, hk⟩
  · refine disjoint_left.2 fun p hp hp' => ?_
    rcases eq_or_ne i F.μ with rfl | hi
    · obtain ⟨x, hx', rfl⟩ := hband j (Ne.symm hij) p hp'
      exact hK j (Ne.symm hij) x (hx'.trans (by norm_num)) (by simpa [K'] using hp)
    obtain ⟨x, hx', rfl⟩ := hband i hi p hp
    rcases eq_or_ne j F.μ with rfl | hj
    · exact hK i hi x (hx'.trans (by norm_num)) (by simpa [K'] using hp')
    obtain ⟨y, hy', e⟩ := hband j hj _ hp'
    exact hij (F.band_disjoint j i y x (hy'.trans_lt (by norm_num)) (hx'.trans_lt (by norm_num))
      e).symm
  · rcases eq_or_ne k F.μ with rfl | hk
    · have hp' : p ∈ K₀ := by simpa [K'] using hp
      rcases hmem with h | h <;> obtain ⟨i, u, rfl⟩ := mem_iUnion.1 h <;>
        rcases eq_or_ne i F.μ with rfl | hi
      · exact Or.inl ⟨u, rfl⟩
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        rw [waveFamily_exp _ _ hi] at hp'
        exact absurd hp' (hK i hi _ ((abs_wave_le vb s).trans (hvb.trans (by norm_num))))
      · exact Or.inr ⟨u, rfl⟩
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        rw [waveFamily_exp _ _ hi] at hp'
        exact absurd hp' (hK i hi _ ((abs_wave_le vc s).trans (hvc.trans (by norm_num))))
    · obtain ⟨x, hx', rfl⟩ := hband k hk p hp
      rcases hmem with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
      · obtain ⟨rfl, -⟩ := eq_wave_of_mem_waveFamily (hvb.trans (by norm_num)) hγb hk
          (hx'.trans (by norm_num)) hi
        exact Or.inl hi
      · obtain ⟨rfl, -⟩ := eq_wave_of_mem_waveFamily (hvc.trans (by norm_num)) hγc hk
          (hx'.trans (by norm_num)) hi
        exact Or.inr hi
  · simp [K']
  · simp
  · simp only [K', dif_pos hk, htop]
    exact ⟨hsub _, hx _, hy _, hv _⟩

/-- **The region of the first step at the meridian**, for the strand `j`: over the offsets from
`-1` to the rising zero of the first height, up to the height `1 / 4`. -/
theorem exists_dipRegion (hb8 : b + ε * q ≤ F.s₀ + 1 / 8) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκ' : κ < 1 / 8) (j : ℤ) :
    ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ) (Z : ℝ),
      Z ∈ Ioo (8 / 5 : ℝ) 2 ∧ dippedHeight κ Z = 0 ∧
      IsTranslateRegion (circleSet (fractionalFamily F δ)) δ (F.core F.μ)
        (graphCircle (F.band F.μ) (dipHeight κ F.s₀)) K E Φ Ψ φ ∧
      K ⊆ F.band F.μ '' {p | p.1 - (F.s₀ + π) ∈ Icc (-1) 2 ∧ |p.2| ≤ 1 / 8} ∧
      Ψ (-Complex.I) = F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j, 0) ∧
      Ψ (-1) = F.band F.μ (F.s₀ + π + Z, 0) ∧
      Ψ Complex.I = F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j,
        dipHeight κ F.s₀ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j)) := by
  have hfam : CurveFamily.IsCurveFamily (fractionalFamily F δ) := by
    rw [← waveFamily_translate]
    exact isCurveFamily_waveFamily (by norm_num) D.second.curve.isSmoothEmbedding
      D.second.missesTunnels
  obtain ⟨Z, hZ, hZ0, hZd, hZsign⟩ := exists_dippedHeight_zero κ
  obtain ⟨⟨hsm, hper⟩, -⟩ := moveHeight_spec κ 0 F.s₀
  obtain ⟨hu0, hu8⟩ := D.strandOffset_mem j
  set x := F.s₀ + π + strandOffset q ε (b + c) F.s₀ j with hx
  set K₁ : ℝ := ((j / q - a - 1 : ℤ) : ℝ) * (2 * π) with hK₁
  have hlev : twistLevel q n m a ε (b + c) j 0 = x + K₁ := by
    rw [twistLevel_offset (n := n) (m := m) (a := a) (b + c) F.s₀ j (by norm_num), hx, hK₁]
  set η' := min ε (1 / 4) with hη'
  have hη0 : 0 < η' := lt_min D.width_pos (by norm_num)
  have hσ := (D.isUprightStrand j).mono hη0 (min_le_left _ _)
  rw [hlev] at hσ
  have hη4 : η' ≤ 1 / 4 := min_le_right _ _
  set L := x + K₁ - η'
  set R := F.s₀ + π + Z + K₁
  set g : ℝ → ℝ := dipHeight κ F.s₀
  have hoff : ∀ s ∈ Icc L R, s - (F.s₀ + π) - K₁ ∈ Icc (-1) Z := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hval : ∀ s, g s = dippedHeight κ (s - (F.s₀ + π) - K₁) := fun s => by
    rw [hK₁, (productHeight_spec κ 0).1.2.sub_int_mul_eq]
    rfl
  have hsign : ∀ s ∈ Icc L R, s ≠ F.s₀ + π + Z + K₁ →
      0 < (s - (F.s₀ + π + Z + K₁)) * (g s - 0) := fun s hs hne => by
    have := hZsign _ ⟨(hoff s hs).1, by linarith [(hoff s hs).2, hZ.2]⟩
      fun e => hne (by linarith)
    rw [sub_zero, hval]
    linarith
  have hsmall : ∀ s ∈ Icc L R, |g s| ≤ 1 / 8 := fun s hs => by
    rw [hval]
    set u := s - (F.s₀ + π) - K₁
    have hu := hoff s hs
    have hup : dippedHeight κ u ≤ 0 := by
      rcases eq_or_ne u Z with e | e
      · rw [e, hZ0]
      · exact le_of_lt (neg_of_mul_pos_right
          (hZsign u ⟨hu.1, by linarith [hu.2, hZ.2]⟩ e) (by linarith [hu.2]))
    refine abs_le.2 ⟨?_, by linarith⟩
    rw [dippedHeight, cosineHump_eq_zero (w := 1 / 4) (p := π) (by norm_num)
      (by rw [abs_of_neg (by linarith [hu.2, hZ.2, Real.pi_gt_three])]
          linarith [hu.2, hZ.2, Real.pi_gt_three])
      (by rw [abs_of_neg (by linarith [hu.2, hZ.2, Real.pi_gt_three])]
          linarith [hu.1, Real.pi_gt_three])]
    linarith [((cosineHump_spec (2 / 5) 2).2.2 u).1]
  have hgb : ∀ s, |g s| < 1 := fun s => by
    linarith [(moveHeight_mem hκ le_rfl (by linarith) F.s₀ s).1]
  have hcore : F.core F.μ = graphCircle (F.band F.μ) (fun _ => (0 : ℝ)) := rfl
  obtain ⟨K, E, Φ, Ψ, φ, hreg, hsub, hm, hI, h1⟩ := exists_uprightRegion (F.isBand F.μ)
    (F.isPositiveAt_band F.μ) hfam (lo := L - 1 / 2) (hi := R + 1 / 2)
    (by linarith [hZ.2, Real.pi_gt_three]) (by linarith) (by linarith) hσ
    (fun s hs => ⟨hs.1, by linarith [hs.2, hZ.1]⟩) (θ := F.s₀ + π + Z + K₁)
    ⟨by linarith [hZ.1], le_rfl⟩
    (by rw [abs_of_neg (by linarith [hZ.1])]; linarith [hZ.1])
    (f := fun _ => 0) (g := g) contDiff_const hsm (fun _ => rfl) (fun _ => by norm_num)
    (r' := 1 / 3) ⟨by norm_num, by norm_num⟩ (fun _ _ => by norm_num)
    (fun s hs => by rw [sub_zero]; linarith [hsmall s hs])
    (by rw [hval, show F.s₀ + π + Z + K₁ - (F.s₀ + π) - K₁ = Z by ring, hZ0])
    (by
      rw [deriv_const, (deriv_moveHeight κ 0 F.s₀ _).1]
      have e : deriv (dippedHeight κ) (F.s₀ + π + Z + K₁ - (F.s₀ + π)) =
          deriv (dippedHeight κ) Z := by
        rw [show F.s₀ + π + Z + K₁ - (F.s₀ + π) = Z + ((j / q - a - 1 : ℤ) : ℝ) * (2 * π) by
          rw [hK₁]; ring]
        exact (periodic_deriv_of_periodic (productHeight_spec κ 0).1.2).int_mul _ _
      rw [e]
      exact hZd)
    hsign (β := F.core F.μ) (γ := graphCircle (F.band F.μ) g)
    (fun s _ => by
      simpa [hcore] using (F.isBand F.μ).runsAlong_graphCircle (f := fun _ => (0 : ℝ))
        (fun _ => rfl) (differentiable_const 0) s)
    (fun s _ => (F.isBand F.μ).runsAlong_graphCircle hper (hsm.differentiable (by simp)) s)
    (fun p _ hp hmem => ((F.isBand F.μ).mem_range_graphCircle_iff (f := fun _ => (0 : ℝ))
      (fun _ => rfl) (fun _ => by norm_num) (by simp at hp; linarith)).1 hmem)
    (fun p _ hp hmem => ((F.isBand F.μ).mem_range_graphCircle_iff hper hgb
      (by simp at hp; linarith)).1 hmem)
  rw [fractionalFamily_self] at hreg
  have hshift : ∀ s θ, F.band F.μ (s + K₁, θ) = F.band F.μ (s, θ) := fun s θ => by
    rw [hK₁, (F.isBand F.μ).periodic_int]
  refine ⟨K, E, Φ, Ψ, φ, Z, hZ, hZ0, hreg, ?_, ?_, ?_, ?_⟩
  · rintro _ hp
    obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := hsub hp
    refine ⟨(p.1 - K₁, p.2), ⟨?_, ?_⟩, by rw [← hshift (p.1 - K₁), sub_add_cancel]⟩
    · simp only
      constructor <;> linarith [(hoff _ hp1).1, (hoff _ hp1).2, hZ.2]
    · simp only [sub_zero] at hp2
      linarith [hsmall _ hp1]
  · rw [hm, hshift]
  · rw [h1, hshift]
  · rw [hI, hshift, hval]
    simp [g, dipHeight, add_sub_right_comm]

/-- **The region of the second step at the meridian**: up to the crossing of the two heights,
with the second curve pushed by a diffeomorphism that fixes the translates and the first curve. -/
theorem exists_lowRegion (hb8 : b + ε * q ≤ F.s₀ + 1 / 8) {κ ν : ℝ} (hκ : 0 ≤ κ) (hν : 0 < ν)
    (hκν : κ + ν < 1 / 16) (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p : ℂ →L[ℝ] ℂ).det)
    (hfix : ∀ p ∈ circleSet (fractionalFamily F δ) ∪
      range (graphCircle (F.band F.μ) (dipHeight κ F.s₀)), e p = p) (j : ℤ) :
    ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ) (Z : ℝ),
      Z ∈ Ioo (1 / 2 : ℝ) (3 / 4) ∧ loweredHeight κ ν Z = dippedHeight κ Z ∧
      IsTranslateRegion (circleSet (fractionalFamily F δ)) δ
        (graphCircle (F.band F.μ) (dipHeight κ F.s₀))
        (e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) K E Φ Ψ φ ∧
      K ⊆ e '' (F.band F.μ '' {p | p.1 - (F.s₀ + π) ∈ Icc (-1) (3 / 4) ∧ |p.2 + 1 / 8| ≤ ν}) ∧
      Ψ (-Complex.I) = F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j,
        dipHeight κ F.s₀ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j)) ∧
      Ψ (-1) = F.band F.μ (F.s₀ + π + Z, -(1 / 8)) ∧
      Ψ Complex.I = F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j,
        lowHeight κ ν F.s₀ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j)) := by
  have hfam : CurveFamily.IsCurveFamily (fractionalFamily F δ) := by
    rw [← waveFamily_translate]
    exact isCurveFamily_waveFamily (by norm_num) D.second.curve.isSmoothEmbedding
      D.second.missesTunnels
  obtain ⟨Z, hZ, hZ0, hZd, hZsign⟩ := exists_loweredHeight_crossing κ hν
  obtain ⟨⟨hfs, hfp⟩, hgs, hgp⟩ := moveHeight_spec κ ν F.s₀
  obtain ⟨hu0, hu8⟩ := D.strandOffset_mem j
  set x := F.s₀ + π + strandOffset q ε (b + c) F.s₀ j with hx
  set K₁ : ℝ := ((j / q - a - 1 : ℤ) : ℝ) * (2 * π) with hK₁
  have hlev : twistLevel q n m a ε (b + c) j 0 = x + K₁ := by
    rw [twistLevel_offset (n := n) (m := m) (a := a) (b + c) F.s₀ j (by norm_num), hx, hK₁]
  set η' := min ε (1 / 8) with hη'
  have hη0 : 0 < η' := lt_min D.width_pos (by norm_num)
  have hσ₀ := (D.isUprightStrand j).mono hη0 (min_le_left _ _)
  rw [hlev] at hσ₀
  have hσ := hσ₀.comp_of_fixed e.injective fun p hp => hfix p (Or.inl hp)
  have hη8 : η' ≤ 1 / 8 := min_le_right _ _
  set L := x + K₁ - η'
  set R := F.s₀ + π + Z + K₁
  set f : ℝ → ℝ := dipHeight κ F.s₀
  set g : ℝ → ℝ := lowHeight κ ν F.s₀
  have hfv : ∀ s, f s = dippedHeight κ (s - (F.s₀ + π) - K₁) := fun s => by
    rw [hK₁, (productHeight_spec κ ν).1.2.sub_int_mul_eq]
    rfl
  have hgv : ∀ s, g s = loweredHeight κ ν (s - (F.s₀ + π) - K₁) := fun s => by
    rw [hK₁, (productHeight_spec κ ν).2.2.sub_int_mul_eq]
    rfl
  have hflat : ∀ s, s - (F.s₀ + π) - K₁ ∈ Icc (-1) (3 / 4 : ℝ) →
      f s = -(1 / 8) ∧ |g s + 1 / 8| ≤ ν := fun s hs => by
    obtain ⟨e1, e2⟩ := productHeight_of_le (κ := κ) (δ := ν) hs.1 (by linarith [hs.2])
    obtain ⟨c0, c1⟩ := (cosineHump_spec (1 / 4) (3 / 4)).2.2 (s - (F.s₀ + π) - K₁)
    rw [hfv, hgv, e1, e2]
    exact ⟨rfl, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  have hoff : ∀ s ∈ Icc L R, s - (F.s₀ + π) - K₁ ∈ Icc (-1) (3 / 4 : ℝ) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2, hZ.2]⟩
  have hshift : ∀ s θ, F.band F.μ (s + K₁, θ) = F.band F.μ (s, θ) := fun s θ => by
    rw [hK₁, (F.isBand F.μ).periodic_int]
  have hfb : ∀ s, |f s| < 1 / 2 := fun s => (moveHeight_mem hκ hν.le (by linarith) F.s₀ s).1
  have hdip : graphCircle (F.band F.μ) f = graphCircle (e ∘ F.band F.μ) f :=
    funext fun u => (hfix _ (Or.inr (mem_range_self u))).symm
  have hG : IsBand (e ∘ F.band F.μ) := ((F.transport e hdet).isBand F.μ)
  obtain ⟨K, E, Φ, Ψ, φ, hreg, hsub, hm, hI, h1⟩ := exists_uprightRegion hG
    ((F.transport e hdet).isPositiveAt_band F.μ) hfam (lo := L - 1 / 2) (hi := R + 1 / 2)
    (by linarith [hZ.2, Real.pi_gt_three]) (by linarith) (by linarith) hσ
    (fun s hs => ⟨hs.1, by linarith [hs.2, hZ.1]⟩) (θ := F.s₀ + π + Z + K₁)
    ⟨by linarith [hZ.1], le_rfl⟩
    (by rw [abs_of_neg (by linarith [hZ.1])]; linarith [hZ.1])
    (f := f) (g := g) hfs hgs hfp (fun s => by linarith [hfb s])
    (r' := 1 / 5) ⟨by norm_num, by norm_num⟩
    (fun s hs => by
      obtain ⟨h1, h2⟩ := abs_lt.1 hs
      rw [(hflat s ⟨by linarith, by linarith⟩).1]
      norm_num)
    (fun s hs => by
      rw [(hflat s (hoff s hs)).1, sub_neg_eq_add]
      linarith [(hflat s (hoff s hs)).2])
    (by rw [hfv, hgv, show F.s₀ + π + Z + K₁ - (F.s₀ + π) - K₁ = Z by ring, hZ0])
    (by
      rw [← sub_pos, (deriv_moveHeight κ ν F.s₀ _).2,
        show F.s₀ + π + Z + K₁ - (F.s₀ + π) = Z + ((j / q - a - 1 : ℤ) : ℝ) * (2 * π) by
          rw [hK₁]; ring]
      exact hZd.trans_le ((periodic_deriv_of_periodic ((productHeight_spec κ ν).2.2.sub
        (productHeight_spec κ ν).1.2)).int_mul _ Z).ge)
    (fun s hs hne => by
      have := hZsign _ (hoff s hs) fun e => hne (by linarith)
      rw [hfv, hgv]
      linarith)
    (β := graphCircle (F.band F.μ) f) (γ := e ∘ graphCircle (F.band F.μ) g)
    (fun s _ => hdip ▸ hG.runsAlong_graphCircle hfp (hfs.differentiable (by simp)) s)
    (fun s _ => hG.runsAlong_graphCircle hgp (hgs.differentiable (by simp)) s)
    (fun p hp hpt hmem => (hG.mem_range_graphCircle_iff hfp
      (fun s => by linarith [hfb s]) (by
        rw [(hflat _ (hoff _ hp)).1, abs_lt] at hpt
        rw [abs_lt]; constructor <;> linarith [hpt.1, hpt.2])).1 (hdip ▸ hmem))
    (fun p hp hpt hmem => (hG.mem_range_graphCircle_iff hgp
      (fun s => by linarith [(moveHeight_mem hκ hν.le (by linarith) F.s₀ s).2.1]) (by
        rw [(hflat _ (hoff _ hp)).1, abs_lt] at hpt
        rw [abs_lt]; constructor <;> linarith [hpt.1, hpt.2])).1 hmem)
  rw [fractionalFamily_self] at hreg
  refine ⟨K, E, Φ, Ψ, φ, Z, hZ, hZ0, hreg, ?_, ?_, ?_, ?_⟩
  · rintro _ hp
    obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := hsub hp
    refine ⟨_, ⟨(p.1 - K₁, p.2), ⟨?_, ?_⟩, rfl⟩, by rw [← hshift (p.1 - K₁), sub_add_cancel]; rfl⟩
    · simp only
      constructor <;> linarith [(hoff _ hp1).1, (hoff _ hp1).2]
    · rw [(hflat _ (hoff _ hp1)).1, sub_neg_eq_add, sub_neg_eq_add] at hp2
      exact hp2.trans (hflat _ (hoff _ hp1)).2
  · rw [hm, comp_apply, hfix _ (Or.inr (((F.isBand F.μ).mem_range_graphCircle_iff hfp
      (fun s => by linarith [hfb s]) (by simpa using (hfb _).trans (by norm_num))).2 rfl)),
      hshift, hfv]
    simp [f, dipHeight, add_sub_right_comm]
  · rw [h1, comp_apply, hfix _ (Or.inr (((F.isBand F.μ).mem_range_graphCircle_iff hfp
      (fun s => by linarith [hfb s]) (by simpa using (hfb _).trans (by norm_num))).2 rfl)),
      hshift, (hflat _ (hoff _ ⟨by linarith [hZ.1], le_rfl⟩)).1]
  · obtain ⟨hg1, hg2⟩ := abs_le.1 (hflat (x + K₁) ⟨by linarith, by linarith⟩).2
    have hmem : F.band F.μ (x + K₁, g (x + K₁)) ∈ range (fractionalFamily F δ F.μ) :=
      hσ₀.mem _ ⟨by linarith, by linarith⟩
    rw [hI, comp_apply, hfix _ (Or.inl (mem_iUnion.2 ⟨_, hmem⟩)), hshift, hgv]
    simp [g, lowHeight, add_sub_right_comm]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
