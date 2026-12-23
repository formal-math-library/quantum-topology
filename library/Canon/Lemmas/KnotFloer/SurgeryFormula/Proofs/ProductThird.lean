/-
The third step of the move of the basepoint: from the finger to the meridian.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.ProductConnected
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.ProductFingerRegion
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.ProductRegular
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.ProductSteps

/-!
# The third step

The third family of the move has the finger at the meridian and the last one is that of the cores.
The finger crosses the meridian twice, and the second curve meets it only where it met the second
height.  So the product of the corner at the foot of the finger with the crossing of the finger and
the meridian nearer the second curve is the corner of the second curve in the window after that of
the foot, at points off the band of the finger.  The triangle lies on the positive side of the
curve, so with two points of the band beside the curve, one on either side between the two
corners, the product has the label one.

## Main results

* `KnotFloer.SurgeryFormula.IsFingerPush.mem_families_iff`: the three families in the band of the
  push.
* `KnotFloer.SurgeryFormula.IsFingerPush.mem_tripleOutside`: points of the band of the push off
  the three curves.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isMoveTriple_third`: the three pairs.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_thirdProduct`: the products.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Weighted HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave periodic_wave abs_wave_le topPoint)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace KnotFloer.SurgeryFormula

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : WindingFrame S (t + 1)} {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ κ ν : ℝ} {γ δ : Circle → S}
  {i : ℤ} {Z : Set S} {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}

/-- A point of a region off the three families is inside it. -/
private theorem MoveRegions.exists_ball {f g h : Fin (t + 1) → Circle → S}
    (R : MoveRegions f g h) (k : Fin (t + 1)) {p : S} (hp : p ∈ R.K k)
    (hpf : p ∉ circleSet f ∪ circleSet g ∪ circleSet h) : ∃ u : ℂ, ‖u‖ < 1 ∧ R.Ψ k u = p := by
  have hR := R.region k
  have hle : ‖R.Φ k p‖ ≤ 1 := mem_closedBall_zero_iff.1 (hR.region.mapsTo hp)
  have hΨ : R.Ψ k (R.Φ k p) = p := hR.region.left_inv p hp
  refine ⟨R.Φ k p, lt_of_le_of_ne hle fun h1 => hpf ?_, hΨ⟩
  obtain ⟨σa, σb, σc, -, -, -, ha, hc, hb, -⟩ := hR.directions
  have hz : Complex.exp (((R.Φ k p).arg : ℂ) * Complex.I) = R.Φ k p := by
    have h2 := Complex.norm_mul_exp_arg_mul_I (R.Φ k p)
    rwa [h1, Complex.ofReal_one, one_mul] at h2
  rcases le_or_gt (R.Φ k p).arg (π / 2) with h2 | h2
  · rcases le_or_gt (-(π / 2)) (R.Φ k p).arg with h3 | h3
    · exact Or.inl (Or.inl (mem_iUnion.2 ⟨k, σa (R.Φ k p).arg,
        (ha (R.Φ k p).arg ⟨h3, h2⟩).trans (by rw [hz, hΨ])⟩))
    · have hz' : Complex.exp ((((R.Φ k p).arg + 2 * π : ℝ) : ℂ) * Complex.I) = R.Φ k p := by
        refine Eq.trans ?_ hz
        push_cast
        rw [add_mul]
        exact Complex.exp_periodic _
      exact Or.inl (Or.inr (mem_iUnion.2 ⟨k, σb ((R.Φ k p).arg + 2 * π),
        (hb ((R.Φ k p).arg + 2 * π) ⟨by linarith [Complex.neg_pi_lt_arg (R.Φ k p)],
          by linarith⟩).trans (by rw [hz', hΨ])⟩))
  · exact Or.inr (mem_iUnion.2 ⟨k, σc (R.Φ k p).arg,
      (hc (R.Φ k p).arg ⟨h2.le, Complex.arg_le_pi _⟩).trans (by rw [hz, hΨ])⟩)

/-- The regions are closed. -/
private theorem MoveRegions.isClosed_region {f g h : Fin (t + 1) → Circle → S}
    (R : MoveRegions f g h) (k : Fin (t + 1)) : IsClosed (R.K k) := by
  have hR := (R.region k).region
  have hK : R.K k = R.Ψ k '' Metric.closedBall 0 1 :=
    Subset.antisymm (fun p hp => ⟨R.Φ k p, hR.mapsTo hp, hR.left_inv p hp⟩)
      hR.inv_mapsTo.image_subset
  rw [hK]
  exact ((isCompact_closedBall _ _).image_of_continuousOn hR.inv_continuousOn).isClosed

/-- A connected set off the three families which meets a region is inside it. -/
private theorem MoveRegions.exists_ball_of_isPreconnected {f g h : Fin (t + 1) → Circle → S}
    (R : MoveRegions f g h) (k : Fin (t + 1)) {C : Set S} (hC : IsPreconnected C)
    (hoff : ∀ p ∈ C, p ∉ circleSet f ∪ circleSet g ∪ circleSet h) {p : S} (hp : p ∈ C)
    (hpK : p ∈ R.K k) : ∀ x ∈ C, ∃ u : ℂ, ‖u‖ < 1 ∧ R.Ψ k u = x := by
  have hint : ∀ x ∈ C, x ∈ R.K k → x ∈ interior (R.K k) := fun x hx hxK => by
    obtain ⟨u, hu, rfl⟩ := R.exists_ball k hxK (hoff x hx)
    exact ((R.region k).region.mem_interior_of_ball (z := u) (by simpa using hu)).1
  have hsub : C ⊆ interior (R.K k) :=
    hC.subset_left_of_subset_union isOpen_interior (R.isClosed_region k).isOpen_compl
      (disjoint_compl_right.mono_left interior_subset)
      (fun x hx => (em (x ∈ R.K k)).imp (hint x hx) id) ⟨p, hp, hint p hp hpK⟩
  exact fun x hx => R.exists_ball k (interior_subset (hsub hx)) (hoff x hx)

omit [RiemannSurface S] in
/-- **In the band of the push the translates are the axis.** -/
theorem IsFingerPush.mem_translates_iff (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) {p : ℝ × ℝ}
    (hp : |p.2| < 1) : G p ∈ circleSet (fractionalFamily F δ) ↔ p.2 = 0 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨F.μ, Circle.exp p.1, ?_⟩⟩
  · obtain ⟨j, v, hv⟩ := mem_iUnion.1 h
    obtain ⟨y, rfl⟩ := Circle.exp_surjective v
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [fractionalFamily_self, P.apply_zero] at hv
      exact (P.isBand.injective (y, 0) p (by simp) hp hv).1.symm
    · rw [fractionalFamily_exp δ hj] at hv
      exact absurd (hv ▸ band_mem_halfBands hj (p := (y, translateHeight y))
        ((translateHeight_spec.2.2 y).trans (by norm_num))) (P.tunnels p hp)
  · rw [fractionalFamily_self, P.apply_zero, ← h]

omit [RiemannSurface S] in
/-- **The three families of the third step in the band of the push**: over the span the translates
are the axis, the pushed family is the pushed segment and the cores are the upright line of the
meridian. -/
theorem IsFingerPush.mem_families_iff (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hq : 0 < q)
    (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hν : 0 < ν) (hν' : ν < 1 / 8) {p : ℝ × ℝ}
    (hp : p.1 ∈ fingerSpan a₀ δ₀ q i ν) (hp' : |p.2| < 1) :
    (G p ∈ circleSet (fractionalFamily F δ) ↔ p.2 = 0) ∧
      (G p ∈ circleSet (waveFamily F (0, 1 / 16)
          (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) ↔
        p.1 = fingerEdge a₀ δ₀ q i ν p.2) ∧
      (G p ∈ circleSet F.core ↔ p.1 = windowParam a₀ δ₀ q (i + 1) 0) := by
  refine ⟨P.mem_translates_iff hp',
    ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨F.μ, ?_⟩⟩,
    ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨F.μ, (P.core_iff p hp hp').2 h⟩⟩⟩
  · obtain ⟨j, hj'⟩ := mem_iUnion.1 h
    rcases eq_or_ne j F.μ with rfl | hj
    · rwa [waveFamily_self, P.mem_range_pushed_iff hq hδ hδ1 hν hν' hp hp'] at hj'
    · obtain ⟨v, hv⟩ := hj'
      obtain ⟨y, rfl⟩ := Circle.exp_surjective v
      rw [waveFamily_exp _ _ hj] at hv
      exact absurd (hv ▸ band_mem_halfBands hj (p := (y, wave (0, 1 / 16) y))
        ((abs_wave_le _ y).trans (by norm_num))) (P.tunnels p hp')
  · rw [waveFamily_self, P.mem_range_pushed_iff hq hδ hδ1 hν hν' hp hp']
    exact h
  · obtain ⟨j, hj'⟩ := mem_iUnion.1 h
    rcases eq_or_ne j F.μ with rfl | hj
    · exact (P.core_iff p hp hp').1 hj'
    · obtain ⟨v, hv⟩ := hj'
      obtain ⟨y, rfl⟩ := Circle.exp_surjective v
      rw [F.core_exp] at hv
      exact absurd (hv ▸ band_mem_halfBands hj (p := (y, 0)) (by norm_num)) (P.tunnels p hp')

omit [RiemannSurface S] in
/-- **Points of the band of the push off the three curves** are off the three families of the
third step and out of the tunnels. -/
theorem IsFingerPush.mem_tripleOutside (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hq : 0 < q)
    (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hν : 0 < ν) (hν' : ν < 1 / 8) {p : ℝ × ℝ}
    (hp : p.1 ∈ fingerSpan a₀ δ₀ q i ν) (hp' : |p.2| < 1) (h0 : p.2 ≠ 0)
    (hg : p.1 ≠ fingerEdge a₀ δ₀ q i ν p.2) (hB : p.1 ≠ windowParam a₀ δ₀ q (i + 1) 0) :
    G p ∈ tripleOutside F (fractionalFamily F δ)
      (waveFamily F (0, 1 / 16) (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) F.core := by
  obtain ⟨h₁, h₂, h₃⟩ := P.mem_families_iff hq hδ hδ1 hν hν' hp hp'
  refine ⟨fun h => h.elim (fun h => h.elim (h0 ∘ h₁.1) (hg ∘ h₂.1)) (hB ∘ h₃.1),
    fun j hj x hx h => P.tunnels p hp' (h ▸ band_mem_halfBands hj (p := (x.1, x.2 / 2)) ?_)⟩
  rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 8)
  (hclear : ∀ s, |lowHeight κ ν F.s₀ s| ≤ 1 / 4 ∨
    F.band F.μ (s, lowHeight κ ν F.s₀ s) ∉ circleSet (fractionalFamily F δ))

include D P hκ hν hκν hclear

/-- **The three pairs of the third step.** -/
theorem isMoveTriple_third :
    IsMoveTriple F (1 / 4, 0) (0, 1 / 16) 0 δ
      (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) (F.core F.μ) := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨-, hs, hp⟩ := moveHeight_spec κ ν F.s₀
  have hb : ∀ s, |lowHeight κ ν F.s₀ s| < 1 / 2 := fun s =>
    (moveHeight_mem hκ hν.le hκν F.s₀ s).2.1
  have hb1 : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s => (hb s).trans (by norm_num)
  have hc1 : ∀ s : ℝ, |(fun _ : ℝ => (0 : ℝ)) s| < 1 := fun _ => by norm_num
  have hneg : ∀ s, lowHeight κ ν F.s₀ s ≠ 0 := fun s =>
    (moveHeight_mem hκ hν.le hκν F.s₀ s).2.2.ne
  have hcore : F.core F.μ = graphCircle (F.band F.μ) (fun _ => (0 : ℝ)) := rfl
  have hq : 0 < q := D.second.strands.pos
  have hν8 : ν < 1 / 8 := by linarith
  have hδ := D.second.preconnected
  rw [← waveFamily_translate] at hδ
  have sδ : |((1 / 4 : ℝ), (0 : ℝ)).1| + |((1 / 4 : ℝ), (0 : ℝ)).2| ≤ 1 / 4 := by norm_num
  have s0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| ≤ 1 / 4 := by norm_num
  have sv : |((0 : ℝ), (1 / 16 : ℝ)).1| + |((0 : ℝ), (1 / 16 : ℝ)).2| ≤ 1 / 4 := by norm_num
  have mcore : MissesTunnels F (F.core F.μ) := hcore ▸ missesTunnels_graphCircle hc1
  have ecore : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.core F.μ) :=
    hcore ▸ (F.isBand F.μ).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) hc1
  have elow := (F.isBand F.μ).isSmoothEmbedding_graph hs hp hb1
  have plow : IsPreconnected (circleSet (waveFamily F (0, 1 / 16)
      (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))))ᶜ := by
    have h := (isPreconnected_waveFamily_graph (F := F) (v := ((0 : ℝ), (1 / 16 : ℝ))) (by norm_num)
      hp
      fun s => (hb s).trans (by norm_num)).image e e.continuous.continuousOn
    rw [image_compl_eq (f := ⇑e) e.bijective, circleSet, image_iUnion] at h
    simp only [← range_comp] at h
    rwa [show (fun j => range (⇑e ∘ waveFamily F (0, 1 / 16)
        (graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) j)) = fun j => range (waveFamily F
        (0, 1 / 16) (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) j) from
      funext fun j => congrArg range (congrFun (P.comp_waveFamily (v := ((0 : ℝ), (1 / 16 : ℝ)))
        (by norm_num) _) j)] at h
  have pcore : IsPreconnected (circleSet (waveFamily F 0 (F.core F.μ)))ᶜ := by
    rw [waveFamily_core]
    exact F.core_isPreconnected
  exact {
    first := {
      small := sδ
      small' := sv
      ne := by simp
      smooth := D.second.curve.isSmoothEmbedding
      smooth' := elow.diffeomorph_comp e
      misses := D.second.missesTunnels
      misses' := P.missesTunnels_pushed hb1
      crosses := fun u w he => by
        have hfix : ∀ v, e (δ v) = δ v := fun v => P.apply_eq_self (Or.inl (Or.inl ⟨v, rfl⟩))
        have he' : δ u = graphCircle (F.band F.μ) (lowHeight κ ν F.s₀) w :=
          e.injective ((hfix u).trans he)
        rw [show velocity δ u = velocity (⇑e ∘ δ) u by
            rw [show ⇑e ∘ δ = δ from funext hfix],
          MOV.velocity_comp D.second.curve.isSmoothEmbedding.contMDiff e.contMDiff,
          MOV.velocity_comp elow.contMDiff e.contMDiff, ← he']
        exact (MOV.im_conj_mul_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (δ u) : ℂ →L[ℝ] ℂ) _ _).trans_ne
          (mul_ne_zero (P.det_pos _).ne' (D.im_graph_ne_zero hs hp hb1 hclear u w he'))
      preconnected := hδ
      preconnected' := plow }
    second := {
      small := sv
      small' := s0
      ne := by simp
      smooth := elow.diffeomorph_comp e
      smooth' := ecore
      misses := P.missesTunnels_pushed hb1
      misses' := mcore
      crosses := fun u w he => P.im_pushed_core_ne_zero hq D.second.frame.pos
        D.second.frame.le_one hν hν8 hneg hb1 u w he
      preconnected := plow
      preconnected' := pcore }
    third := {
      small := sδ
      small' := s0
      ne := by simp
      smooth := D.second.curve.isSmoothEmbedding
      smooth' := ecore
      misses := D.second.missesTunnels
      misses' := mcore
      crosses := fun u w he => D.im_graph_ne_zero contDiff_const (fun _ => rfl) hc1
        (fun _ => Or.inl (by norm_num)) u w he
      preconnected := hδ
      preconnected' := pcore }
    det := by norm_num
    connected := pcore }

variable [Nonempty S] [PreconnectedSpace S]

/-- **The products of the third step.**  With the first point on the radius of the longitude,
missed by the band of the finger, and the other two beside the second curve, one on either side,
between the foot and the meridian of the next window, or both away from the span of the finger,
the product of the corner at the foot of the finger with the crossing nearer the second curve is
the corner of the second curve in that window, with the label one in the first case and zero in
the second, once the classes of the finger and the meridian are given. -/
theorem exists_thirdProduct :
    ∃ (u₁ : ℝ) (x : Gen (fractionalFamily F δ)
        (waveFamily F (0, 1 / 16) (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))))
      (θ : Gen (waveFamily F (0, 1 / 16) (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
        F.core) (z₀ : Gen (fractionalFamily F δ) F.core)
      (R : MoveRegions (fractionalFamily F δ)
        (waveFamily F (0, 1 / 16) (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) F.core),
      u₁ ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧
      fingerEdge a₀ δ₀ q i ν u₁ = windowParam a₀ δ₀ q (i + 1) 0 ∧
      x.1 = moveTuple F (1 / 4, 0) (0, 1 / 16)
        (δ (Circle.exp (windowParam a₀ δ₀ q i (-(1 / 8) - ν)))) ∧
      θ.1 = moveTuple F (0, 1 / 16) 0 (G (windowParam a₀ δ₀ q (i + 1) 0, u₁)) ∧
      z₀.1 = moveTuple F (1 / 4, 0) 0 (δ (Circle.exp (windowParam a₀ δ₀ q (i + 1) 0))) ∧
      R.IsReference x θ z₀ ∧
      ∀ (N m' : ℕ) (w : Fin 3 → S) (r₁ : ℝ) (ℓ : ℤ),
        (∃ r, |r| < 1 / 2 ∧ r ≠ 0 ∧ r ≠ lowHeight κ ν F.s₀ F.s₀ ∧ w 0 = F.band F.μ (F.s₀, r) ∧
          w 0 ∈ Z ∧ w 0 ∉ circleSet (fractionalFamily F δ)) →
        ((ℓ = 1 ∧ ∃ y₀ ρ : ℝ,
            y₀ ∈ Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν)) (windowParam a₀ δ₀ q (i + 1) 0) ∧
            ρ ∈ Ioo (0 : ℝ) (1 / 4) ∧ w 1 = G (y₀, -ρ) ∧ w 2 = G (y₀, ρ)) ∨
          (ℓ = 0 ∧ ∀ k, k ≠ 0 → w k ∈ tripleOutside F (fractionalFamily F δ)
              (waveFamily F (0, 1 / 16) (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
              F.core ∧
            w k ∉ G '' (fingerSpan a₀ δ₀ q i ν ×ˢ Ioo (-(1 / 4)) (1 / 2)))) →
        r₁ ∈ Ioo (0 : ℝ) (1 / 2) → F.band F.μ (F.s₀, r₁) ∈ Z →
        F.band F.μ (F.s₀, r₁) ∉ circleSet (fractionalFamily F δ) →
        HasMeridianClasses F
          (waveFamily F (0, 1 / 16) (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) F.core
          (w 0) {G ((windowParam a₀ δ₀ q (i + 1) 0 + fingerTip a₀ δ₀ q i) / 2, 1 / 2),
            F.band F.μ (F.s₀, r₁)} θ →
        (∀ k, w 0 ∉ R.K k) ∧
        ∀ (L : ℂ → ∀ p : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p),
        (∀ z (s : Triangle (fractionalFamily F δ) (waveFamily F (0, 1 / 16)
            (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) F.core L x θ z) (p : S),
          p ∉ circleSet (fractionalFamily F δ) ∪ circleSet (waveFamily F (0, 1 / 16)
              (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) ∪ circleSet F.core →
            ∀ k, IsTriangleMultiplicity p s.1.1 k → 0 ≤ k) →
        Odd (Nat.card {s : Triangle (fractionalFamily F δ) (waveFamily F (0, 1 / 16)
            (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) F.core L x θ z₀ //
          ∀ p ∈ R.testSet, IsTriangleMultiplicity p s.1.1 0}) →
        ∀ z [Decidable (z = z₀)], triangleSum (twistedValue N m') (fractionalFamily F δ)
          (waveFamily F (0, 1 / 16) (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) F.core
          w L x θ z = if z = z₀ then AddMonoidAlgebra.single (ℓ : ZMod m') 1 else 0 := by
  classical
  have htri := D.isMoveTriple_third P hκ hν hκν hclear
  set γb := ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀) with hγb
  obtain ⟨-, hs, hp⟩ := moveHeight_spec κ ν F.s₀
  have hb1 : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s =>
    ((moveHeight_mem hκ hν.le hκν F.s₀ s).2.1).trans (by norm_num)
  have hq : 0 < q := D.second.strands.pos
  have hδ₀ := D.second.frame.pos
  have hδ₁ := D.second.frame.le_one
  have hν8 : ν < 1 / 8 := by linarith
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ₀ hδ₁ hν hν8
  obtain ⟨-, -, htip, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ₀ hδ₁ hν hν8
  have hA : fractionalFamily F δ = waveFamily F (1 / 4, 0) δ := (waveFamily_translate δ).symm
  have hC : F.core = waveFamily F 0 (F.core F.μ) := waveFamily_core.symm
  have hfam : IsCurveFamily (fractionalFamily F δ) := hA ▸ htri.first.isCurveFamily
  obtain ⟨u₁, K₀, E₀, Φ₀, Ψ₀, φ₀, hu₁, hgu, hreg, hK₀, hm, hI, h1⟩ :=
    P.exists_fingerRegion hq hδ₀ hδ₁ hν hν8 hfam hb1
  have hK₀' : ∀ p ∈ K₀, ∃ x : ℝ × ℝ, G x = p ∧ x.1 ∈ fingerSpan a₀ δ₀ q i ν ∧
      x.1 ≤ windowParam a₀ δ₀ q (i + 1) 0 ∧ |x.2| < 1 := fun p hp => by
    obtain ⟨x, ⟨h1, h2⟩, rfl⟩ := hK₀ hp
    exact ⟨x, rfl, ⟨h1.1.le, by linarith [h1.2]⟩, h1.2,
      abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  have hoff : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → F.band k p ∉ K₀ := fun k hk p hp h => by
    obtain ⟨x, hx, -, -, hx2⟩ := hK₀' _ h
    exact P.tunnels x hx2 (hx ▸ band_mem_halfBands hk hp)
  obtain ⟨R, hRμ, hRΨ, hRk⟩ := D.exists_moveRegions (vb := (0, 1 / 16)) (vc := 0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) htri.second.misses
    htri.second.misses' hreg hoff
  revert R
  rw [waveFamily_core]
  intro R hRμ hRΨ hRk
  have hBf : IsCurveFamily (waveFamily F (0, 1 / 16) γb) := htri.second.isCurveFamily
  have hCf : IsCurveFamily F.core := hC ▸ htri.second.isCurveFamily'
  obtain ⟨x, θ, z₀, -, -, ex, eθ, ez, -⟩ := R.exists_reference hfam hBf hCf
  have hmk : ∀ (c : ℂ) (va vb : ℝ × ℝ), (∀ k, k ≠ F.μ → R.Ψ k c = topPoint F.band va vb k) →
      (SymmetricProductSpace.mk fun k => R.Ψ k c) = moveTuple F va vb (Ψ₀ c) := fun c va vb h => by
    refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [hRΨ, update_self]
    · rw [update_of_ne hk, h k hk]
  have hK₁ : ∀ y v, y ∈ fingerSpan a₀ δ₀ q i ν → |v| < 1 → G (y, v) ∈ R.K F.μ →
      windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2) < y ∧ y ≤ windowParam a₀ δ₀ q (i + 1) 0 ∧
        -(1 / 4) < v ∧ v < 1 / 2 := fun y v hy hv h => by
    rw [hRμ] at h
    obtain ⟨u, ⟨hu1, hu2⟩, he⟩ := hK₀ h
    obtain rfl := P.eq_of_span hq hδ₀ hδ₁ hν hν8 (p := u) (p' := (y, v))
      ⟨hu1.1.le, by linarith [hu1.2]⟩ (abs_lt.2 ⟨by linarith [hu2.1], by linarith [hu2.2]⟩) hy hv he
    exact ⟨hu1.1, hu1.2, hu2.1, hu2.2⟩
  have hout : ∀ y v, y ∈ fingerSpan a₀ δ₀ q i ν → |v| < 1 →
      (y = windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2) ∨ windowParam a₀ δ₀ q (i + 1) 0 < y) →
      G (y, v) ∉ ⋃ k, R.K k := fun y v hy hv hyout h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    rcases eq_or_ne k F.μ with rfl | hkμ
    · obtain ⟨h1, h2, -⟩ := hK₁ y v hy hv hk
      rcases hyout with rfl | h'
      exacts [lt_irrefl _ h1, h'.not_ge h2]
    · obtain ⟨u, ⟨hu, -⟩, he⟩ := (hRk k hkμ).1 hk
      exact P.tunnels (y, v) hv (he ▸ band_mem_halfBands hkμ (hu.trans (by norm_num)))
  have hfams := fun {y v : ℝ} (hy : y ∈ fingerSpan a₀ δ₀ q i ν) (hv : |v| < 1) =>
    P.mem_families_iff hq hδ₀ hδ₁ hν hν8 (p := (y, v)) hy hv
  have hexit : ∀ {f : Fin (t + 1) → Circle → S} (c : ℝ → ℝ), IsCurveFamily f →
      (∀ y v, y ∈ fingerSpan a₀ δ₀ q i ν → |v| < 1 → (G (y, v) ∈ circleSet f ↔ y = c v)) →
      ∀ p ∈ R.K F.μ, p ∉ circleSet (fractionalFamily F δ) ∪ circleSet f →
        ¬ connectedComponentIn (circleSet (fractionalFamily F δ) ∪ circleSet f)ᶜ p ⊆
          ⋃ k, R.K k := fun {f} c _ hiff p hp hp' => by
    rw [hRμ] at hp
    obtain ⟨⟨x', v⟩, rfl, hx, hxB, hv⟩ := hK₀' p hp
    simp only at hx hxB hv
    have hv0 : v ≠ 0 := fun e => hp' (Or.inl ((hfams hx hv).1.2 e))
    have hne : x' ≠ c v := fun e => hp' (Or.inr ((hiff x' v hx hv).2 e))
    have key : ∀ y₁ y₂, y₁ ∈ fingerSpan a₀ δ₀ q i ν → y₂ ∈ fingerSpan a₀ δ₀ q i ν →
        x' ∈ Icc y₁ y₂ → (∀ y ∈ Icc y₁ y₂, y ≠ c v) → ∀ y ∈ Icc y₁ y₂,
        G (y, v) ∉ ⋃ k, R.K k →
        ¬ connectedComponentIn (circleSet (fractionalFamily F δ) ∪ circleSet f)ᶜ (G (x', v)) ⊆
          ⋃ k, R.K k := fun y₁ y₂ h₁ h₂ hx' hc y hy hyK => by
      have hpre : IsPreconnected ((fun u : ℝ => G (u, v)) '' Icc y₁ y₂) :=
        isPreconnected_Icc.image _ (P.isBand.contMDiff.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousOn
      have hsub : (fun u : ℝ => G (u, v)) '' Icc y₁ y₂ ⊆
          (circleSet (fractionalFamily F δ) ∪ circleSet f)ᶜ := by
        rintro _ ⟨u, hu, rfl⟩ hm
        have hu' : u ∈ fingerSpan a₀ δ₀ q i ν := ⟨h₁.1.trans hu.1, hu.2.trans h₂.2⟩
        exact hm.elim (fun h => hv0 ((hfams hu' hv).1.1 h)) fun h =>
          hc u hu ((hiff u v hu' hv).1 h)
      exact fun h => hyK (h (hpre.subset_connectedComponentIn ⟨x', hx', rfl⟩ hsub ⟨y, hy, rfl⟩))
    rcases hne.lt_or_gt with hlt | hlt
    · exact key _ x' ⟨le_rfl, by linarith⟩ hx ⟨hx.1, le_rfl⟩
        (fun y hy e => by linarith [hy.2]) _ ⟨le_rfl, hx.1⟩
        (hout _ v ⟨le_rfl, by linarith⟩ hv (Or.inl rfl))
    · exact key x' _ hx ⟨by linarith, le_rfl⟩ ⟨le_rfl, hx.2⟩
        (fun y hy e => by linarith [hy.1]) _ ⟨hx.2, le_rfl⟩
        (hout _ v ⟨by linarith, le_rfl⟩ hv (Or.inr (by linarith)))
  have href : R.IsReference x θ z₀ :=
    R.isReference_of_exits hA rfl hC hfam hBf hCf (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) D.second.missesTunnels htri.second.misses htri.second.misses'
      (fun k hk => (hRk k hk).1) (hRμ.symm ▸ hoff)
      (hexit (fingerEdge a₀ δ₀ q i ν) hBf fun y v hy hv => (hfams hy hv).2.1)
      (hexit (fun _ => windowParam a₀ δ₀ q (i + 1) 0) hCf fun y v hy hv => (hfams hy hv).2.2)
      ex eθ ez
  refine ⟨u₁, x, θ, z₀, R, hu₁, hgu, ?_, ?_, ?_, href,
    fun N m' w r₁ ℓ hw hlab hr₁ hr₁Z hr₁A hcls => ?_⟩
  · rw [ex, hmk _ _ _ fun k hk => (hRk k hk).2.1, hm, ← P.apply_zero]
  · rw [eθ, hmk _ _ _ fun k hk => (hRk k hk).2.2.1, h1]
  · rw [ez, hmk _ _ _ fun k hk => (hRk k hk).2.2.2, hI, ← P.apply_zero]
  -- the discs from the third top are flat
  have hcore0 : ∀ {s r : ℝ}, |r| < 1 → F.band F.μ (s, r) ∈ circleSet F.core → r = 0 := by
    intro s r hr h
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    obtain ⟨s', rfl⟩ := Circle.exp_surjective u
    rw [F.core_exp] at hu
    obtain rfl := F.band_disjoint j F.μ _ _ (by simp) hr hu
    exact (((F.isBand F.μ).injective (s', 0) (s, r) (by simp) hr hu).1).symm
  have hflat : HasFlatDiscs F (fractionalFamily F δ) F.core z₀ := by
    have key : ∀ A, waveFamily F (1 / 4, 0) δ = A → ∀ z, HasFlatDiscs F A F.core z := by
      rintro _ rfl z
      exact D.second.hasFlatDiscs_core (by norm_num) z
    exact key _ (waveFamily_translate δ) z₀
  -- the points off the families and the triangle
  have hpt : ∀ {r : ℝ}, |r| < 1 → r ≠ 0 → r ≠ lowHeight κ ν F.s₀ F.s₀ →
      F.band F.μ (F.s₀, r) ∈ Z → F.band F.μ (F.s₀, r) ∉ circleSet (fractionalFamily F δ) →
      F.band F.μ (F.s₀, r) ∈
          tripleOutside F (fractionalFamily F δ) (waveFamily F (0, 1 / 16) γb) F.core ∧
        F.band F.μ (F.s₀, r) ∉ R.K F.μ := by
    intro r hr h0 hlow hZ hA'
    refine ⟨⟨?_, fun j hj x hx h => ?_⟩, fun h => ?_⟩
    · rintro ((h | h) | h)
      · exact hA' h
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        rcases eq_or_ne j F.μ with rfl | hjμ
        · rw [waveFamily_self, hγb, range_comp] at hj
          obtain ⟨p, hp', he⟩ := hj
          rw [← P.apply_eq_self (x := F.band F.μ (F.s₀, r)) (Or.inr hZ)] at he
          rw [e.injective he] at hp'
          exact hlow (((F.isBand F.μ).mem_range_graphCircle_iff hp hb1 hr).1 hp')
        · exact band_notMem_wave (by norm_num) _ hjμ (p := (F.s₀, r)) hr hj
      · exact h0 (hcore0 hr h)
    · refine hj (F.band_disjoint j F.μ _ _ ?_ hr h)
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith [abs_nonneg x.2]
    · rw [hRμ] at h
      obtain ⟨x', hx', hspan, -, hx2⟩ := hK₀' _ h
      exact P.misses x' hspan hx2 (hx' ▸ hZ)
  obtain ⟨hw₀, hw₀K⟩ : w 0 ∈ tripleOutside F (fractionalFamily F δ)
      (waveFamily F (0, 1 / 16) γb) F.core ∧ w 0 ∉ R.K F.μ := by
    obtain ⟨r, hr, h0, hl, e', hZ, hA'⟩ := hw
    rw [e'] at hZ hA' ⊢
    exact hpt (hr.trans (by norm_num)) h0 hl hZ hA'
  refine ⟨fun k => ?_, fun L hnn hodd z _ => ?_⟩
  · rcases eq_or_ne k F.μ with rfl | hk
    · exact hw₀K
    · obtain ⟨r, hr, -, -, e', -⟩ := hw
      intro h
      rw [e'] at h
      obtain ⟨u, ⟨hu, -⟩, he⟩ := (hRk k hk).1 h
      exact hk (F.band_disjoint k F.μ _ _ (hu.trans_lt (by norm_num)) (hr.trans (by norm_num)) he)
  -- the points beside the second curve
  obtain ⟨houtA, hmem, -, u₁', hu₁', hgu', -, -, -, hgsign, -⟩ :=
    fingerEdge_spec (a₀ := a₀) (i := i) hq hδ₀ hδ₁ hν hν8
  have hflat₀ : ∀ v : ℝ, |v| ≤ 1 / 4 →
      fingerEdge a₀ δ₀ q i ν v = windowParam a₀ δ₀ q i (-(1 / 8) - ν) := fun v hv =>
    houtA v (hv.trans_lt (by norm_num)) fun h => by linarith [h.1, (abs_le.1 hv).2]
  have hyspan : ∀ {y : ℝ}, windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2) ≤ y →
      y ≤ windowParam a₀ δ₀ q (i + 1) 0 → y ∈ fingerSpan a₀ δ₀ q i ν := fun h h' =>
    ⟨h, by linarith⟩
  have hGc : Continuous G := P.isBand.contMDiff.continuous
  -- below the curve the points are out of the region
  have hbelow : ∀ y v, y ∈ fingerSpan a₀ δ₀ q i ν → y ≠ windowParam a₀ δ₀ q (i + 1) 0 →
      y ≠ windowParam a₀ δ₀ q i (-(1 / 8) - ν) → -(1 / 4) ≤ v → v < 0 →
      G (y, v) ∉ R.K F.μ := fun y v hy hB hA' hv hv0 h => by
    obtain ⟨u, hu, e⟩ := R.exists_ball_of_isPreconnected F.μ
      (C := (fun u => G (y, u)) '' Icc (-(1 / 4)) v)
      (isPreconnected_Icc.image _ (hGc.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (by
        rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
        have hu4 : |u| ≤ 1 / 4 := abs_le.2 ⟨hu1, by linarith⟩
        exact (P.mem_tripleOutside hq hδ₀ hδ₁ hν hν8 (p := (y, u)) hy (hu4.trans_lt (by norm_num))
          (hu2.trans_lt hv0).ne ((hflat₀ u hu4).symm ▸ hA') hB).1)
      ⟨v, ⟨hv, le_rfl⟩, rfl⟩ h _ ⟨_, ⟨le_rfl, hv⟩, rfl⟩
    have := (hK₁ y (-(1 / 4)) hy (by norm_num)
      (e.subst (motive := (· ∈ R.K F.μ))
        ((R.region F.μ).region.inv_mapsTo (mem_closedBall_zero_iff.2 hu.le)))).2.2.1
    linarith
  have hin : ∀ y₀ ρ : ℝ,
      y₀ ∈ Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν)) (windowParam a₀ δ₀ q (i + 1) 0) →
      ρ ∈ Ioo (0 : ℝ) (1 / 4) → ∃ u : ℂ, ‖u‖ < 1 ∧ R.Ψ F.μ u = G (y₀, ρ) := by
    intro y₀ ρ hy₀ hρ
    have hρ4 : |ρ| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hρ.1], hρ.2.le⟩
    obtain ⟨p, hp, hpf⟩ := (dense_compl_three hfam hBf hCf).inter_open_nonempty
      (interior (R.K F.μ)) isOpen_interior
      ⟨_, ((R.region F.μ).region.mem_interior_of_ball (z := 0) (by simp)).1⟩
    have hpK := interior_subset hp
    rw [hRμ] at hpK
    obtain ⟨⟨x', v⟩, rfl, hx, hxB, hv⟩ := hK₀' p hpK
    rw [← hRμ] at hpK
    obtain ⟨hx0, -, hv1, hv2⟩ := hK₁ x' v hx hv hpK
    simp only [mem_compl_iff, mem_union, not_or] at hpf hx hxB hv
    have hv0 : v ≠ 0 := fun e => hpf.1.1 ((hfams hx hv).1.2 e)
    have hne : x' ≠ fingerEdge a₀ δ₀ q i ν v := fun e => hpf.1.2 ((hfams hx hv).2.1.2 e)
    have hxlt : x' < windowParam a₀ δ₀ q (i + 1) 0 := lt_of_le_of_ne hxB fun e =>
      hpf.2 ((hfams hx hv).2.2.2 e)
    have hgx : fingerEdge a₀ δ₀ q i ν v < x' := by
      refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) hne.symm
      obtain ⟨u, hu, e⟩ := R.exists_ball_of_isPreconnected F.μ
        (C := (fun y => G (y, v)) '' Icc (windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)) x')
        (isPreconnected_Icc.image _
          (hGc.comp (continuous_id.prodMk continuous_const)).continuousOn)
        (by
          rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
          exact (P.mem_tripleOutside hq hδ₀ hδ₁ hν hν8 (p := (y, v))
            (hyspan hy1 (hy2.trans hxB)) hv hv0 (hy2.trans_lt hlt).ne
            (hy2.trans_lt hxlt).ne).1)
        ⟨x', ⟨hx0.le, le_rfl⟩, rfl⟩ hpK _ ⟨_, ⟨le_rfl, hx0.le⟩, rfl⟩
      exact lt_irrefl _ (hK₁ _ v (hyspan le_rfl (by linarith)) hv
        (e.subst (motive := (· ∈ R.K F.μ))
        ((R.region F.μ).region.inv_mapsTo (mem_closedBall_zero_iff.2 hu.le)))).1
    have hv_pos : 0 < v := by
      refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) hv0.symm
      refine hbelow x' v hx hxlt.ne ?_ hv1.le hlt hpK
      rw [← hflat₀ v (abs_le.2 ⟨hv1.le, by linarith⟩)]
      exact hne
    have hlt : ∀ {v : ℝ}, 0 < v → v < u₁' →
        fingerEdge a₀ δ₀ q i ν v < windowParam a₀ δ₀ q (i + 1) 0 := fun {v} h h' => by
      by_contra hle
      exact (hgsign v ⟨by linarith, by linarith [hu₁'.2]⟩ h'.ne).not_ge
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have hvu : v < u₁' := by
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with e | e
      · rw [← e, hgu'] at hgx
        linarith
      · exact (hgsign v ⟨by linarith, hv2.le⟩ e.ne').not_ge
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    set g := fingerEdge a₀ δ₀ q i ν
    set B := windowParam a₀ δ₀ q (i + 1) 0
    have hgs : Continuous g :=
      (contDiff_const.add (contDiff_const.mul (cosineHump_spec (1 / 4) (1 / 2)).1)).continuous
    -- the whole triangle between the finger and the meridian above the curve
    set C := (fun u : ℝ × ℝ => G (g u.1 + u.2 * (B - g u.1), u.1)) '' (Ioo 0 u₁' ×ˢ Ioo 0 1)
    have hmemC : ∀ {y v}, 0 < v → v < u₁' → g v < y → y < B → G (y, v) ∈ C :=
      fun {y v} h h' hy hy' => ⟨(v, (y - g v) / (B - g v)), ⟨⟨h, h'⟩,
        div_pos (by linarith) (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩, by
          simp only
          rw [div_mul_cancel₀ _ (by linarith : B - g v ≠ 0), add_sub_cancel]⟩
    refine R.exists_ball_of_isPreconnected F.μ (C := C) (((convex_Ioo _ _).prod
      (convex_Ioo _ _)).isPreconnected.image _ (hGc.comp (((hgs.comp continuous_fst).add
        (continuous_snd.mul (continuous_const.sub (hgs.comp continuous_fst)))).prodMk
          continuous_fst)).continuousOn) ?_ (hmemC hv_pos hvu hgx hxlt) hpK _
      (hmemC hρ.1 (by linarith [hρ.2, hu₁'.1]) ((hflat₀ ρ hρ4).symm ▸ hy₀.1) hy₀.2)
    rintro _ ⟨⟨v', l⟩, ⟨hv', hl⟩, rfl⟩
    have hgl := hlt hv'.1 hv'.2
    have h1 : g v' < g v' + l * (B - g v') := by nlinarith [hl.1]
    have h2 : g v' + l * (B - g v') < B := by nlinarith [hl.2]
    have hlo : windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2) ≤ g v' := h01.le.trans (hmem v').1
    exact (P.mem_tripleOutside hq hδ₀ hδ₁ hν hν8 (p := (_, v')) (hyspan (by linarith) h2.le)
      (abs_lt.2 ⟨by linarith [hv'.1], by linarith [hv'.2, hu₁'.2]⟩) hv'.1.ne' h1.ne' h2.ne).1
  obtain ⟨⟨hw₁, h₁⟩, hw₂, h₂⟩ :
      (w 1 ∈ tripleOutside F (fractionalFamily F δ) (waveFamily F (0, 1 / 16) γb) F.core ∧
        w 1 ∉ R.K F.μ) ∧
      w 2 ∈ tripleOutside F (fractionalFamily F δ) (waveFamily F (0, 1 / 16) γb) F.core ∧
        ((ℓ = 0 ∧ w 2 ∉ R.K F.μ) ∨
          (ℓ = 1 ∧ ∃ u : ℂ, ‖u‖ < 1 ∧ R.Ψ F.μ u = w 2)) := by
    rcases hlab with ⟨rfl, y₀, ρ, hy₀, hρ, e₁, e₂⟩ | ⟨rfl, hk⟩
    · have hy₀s : y₀ ∈ fingerSpan a₀ δ₀ q i ν := hyspan (by linarith [hy₀.1]) hy₀.2.le
      have hρ4 : |ρ| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hρ.1], hρ.2.le⟩
      have hcut : ∀ v : ℝ, |v| ≤ 1 / 4 → v ≠ 0 → G (y₀, v) ∈
          tripleOutside F (fractionalFamily F δ) (waveFamily F (0, 1 / 16) γb) F.core :=
        fun v hv hv0 => P.mem_tripleOutside hq hδ₀ hδ₁ hν hν8 (p := (y₀, v)) hy₀s
          (hv.trans_lt (by norm_num)) hv0 ((hflat₀ v hv).symm ▸ hy₀.1.ne') hy₀.2.ne
      rw [e₁, e₂]
      exact ⟨⟨hcut (-ρ) (by rwa [abs_neg]) (neg_ne_zero.2 hρ.1.ne'),
        hbelow y₀ (-ρ) hy₀s hy₀.2.ne hy₀.1.ne' (by linarith [hρ.2]) (by linarith [hρ.1])⟩,
        hcut ρ hρ4 hρ.1.ne', Or.inr ⟨rfl, hin y₀ ρ hy₀ hρ⟩⟩
    · have hK : ∀ k : Fin 3, k ≠ 0 → w k ∉ R.K F.μ := fun k hk' h => (hk k hk').2 (by
        rw [hRμ] at h
        obtain ⟨u, ⟨hu1, hu2⟩, he⟩ := hK₀ h
        exact ⟨u, ⟨⟨hu1.1.le, by linarith [hu1.2]⟩, hu2⟩, he⟩)
      exact ⟨⟨(hk 1 (by decide)).1, hK 1 (by decide)⟩, (hk 2 (by decide)).1,
        Or.inl ⟨rfl, hK 2 (by decide)⟩⟩
  rw [R.triangleSum_eq_single htri hA rfl hC (fun k hk => (hRk k hk).1)
    (hRμ.symm ▸ hoff) (fun k hk => (hRk k hk).2.2.2) ex eθ ez hflat (ℓ := ![0, 0, ℓ]) ?_ hw₀K ?_
    (fun p h => ?_) hcls hnn hodd z]
  · simp
  · intro k
    fin_cases k
    exacts [hw₀, hw₁, hw₂]
  · intro k hk
    fin_cases k
    · exact absurd rfl hk
    · exact Or.inl ⟨rfl, h₁⟩
    · exact h₂
  rcases h with rfl | rfl
  swap
  · refine hpt (abs_lt.2 ⟨by linarith [hr₁.1], by linarith [hr₁.2]⟩) hr₁.1.ne' ?_ hr₁Z hr₁A
    exact fun h => by linarith [(moveHeight_mem hκ hν.le hκν F.s₀ F.s₀).2.2, hr₁.1]
  -- the point in the tip
  set tp : ℝ × ℝ := ((windowParam a₀ δ₀ q (i + 1) 0 + fingerTip a₀ δ₀ q i) / 2, 1 / 2) with htp
  have htp2 : |tp.2| < 1 := by norm_num [htp]
  have htp1 : tp.1 ∈ fingerSpan a₀ δ₀ q i ν := by
    constructor <;> simp only [htp] <;> linarith
  refine ⟨P.mem_tripleOutside hq hδ₀ hδ₁ hν hν8 htp1 htp2 (by norm_num [htp]) ?_ ?_, fun h => ?_⟩
  · simp only [htp]
    rw [htip]
    intro h
    linarith
  · simp only [htp]
    intro h
    linarith
  · rw [hRμ] at h
    obtain ⟨x', hx', hspan, hle, hx2⟩ := hK₀' _ h
    have := congrArg Prod.fst (P.eq_of_span hq hδ₀ hδ₁ hν hν8 hspan hx2 htp1 htp2 hx')
    simp only [htp] at this
    linarith

end IsTwistedSystem

end KnotFloer.SurgeryFormula

end
