/-
The windows of the far picture along the lower circles of a twisted system.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleGenerators
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedLevels

/-!
# Windows in a twisted system

An arc of a lower circle that misses the compact set of a far picture lies in the window of a
crossing with the picture on it.  Such arcs are the radii in the middle of the bands, about the
crossings with the cores, and the places between the windows, about the crossings with the
longitude.  So two angles in the same windows are at one level of one band or at one place.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.sameWindows`: domains that are zero at the far points.
* `KnotFloer.SurgeryFormula.IsFarPicture.level_of_sameWindows`,
  `place_of_sameWindows`, `level_place_of_sameWindows`: the levels and places.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {L : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube L} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Q K C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {R : Set ℝ}

/-- **A domain that is zero at the far points has the ends of its lower boundary in the same
windows.** -/
theorem IsTwistedSystem.sameWindows [RiemannSurface S]
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
    (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R) (G : IsFarGap T φT ι F σ (K ∪ C) R η)
    {f : S → ℤ}
    (hconst : ∀ u ∈ (⋃ i, circleSet (IsTwistedSystem.families F φ γ δ i))ᶜ,
      ∀ v ∈ connectedComponentIn (⋃ i, circleSet (IsTwistedSystem.families F φ γ δ i))ᶜ u,
        f v = f u)
    (hfar : ∀ u ∈ Q, f u = 0) {s s' : Fin (t + 1) → ℝ}
    (hjump : ∀ k θ, F.lower k (Circle.exp θ) ∉
        (⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (IsTwistedSystem.families F φ γ δ i)) →
      F.lower k (Circle.exp θ) ∉ circleSet cs →
        HasJump f (F.lower k) θ (crossCount θ (s k) (s' k))) :
    SameWindows (circleSet F.lower ∩ circleSet cs) circ lo hi s s' :=
  have hc : IsClosed (⋃ i ∈ {i : Fin 4 | i ≠ 0},
      circleSet (IsTwistedSystem.families F φ γ δ i)) :=
    (Set.toFinite _).isClosed_biUnion fun i _ => isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((D.isCurveFamily i).continuous k)).isClosed
  windowCount_eq_of_eq_zero P.far hc
    (disjoint_iUnion₂_left.2 fun _ hi =>
      (D.disjoint_compact P G hi).mono_right subset_union_left)
    (apply_eq_of_mem_picture hconst) hjump hfar

namespace IsFarPicture

variable (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R)

include P

/-- **Two arcs in the same windows are about one crossing.** -/
theorem eq_of_windowCount {i : Fin (t + 1)} {x x' : ℝ} {p₁ p₂ : S} {A A' : Set S}
    (hA : IsPreconnected A) (hA' : IsPreconnected A') (hAi : A ⊆ range (F.lower i))
    (hA'i : A' ⊆ range (F.lower i)) (hAK : Disjoint A K) (hA'K : Disjoint A' K)
    (hx : F.lower i (Circle.exp x) ∈ A) (hx' : F.lower i (Circle.exp x') ∈ A') (hp₁ : p₁ ∈ A)
    (hp₂ : p₂ ∈ A') (hc₁ : p₁ ∈ circleSet cs) (hc₂ : p₂ ∈ circleSet cs)
    (hwin : ∀ r ∈ circleSet F.lower ∩ circleSet cs, circ r = i →
      HS.windowCount (lo r) (hi r) x = HS.windowCount (lo r) (hi r) x') :
    p₁ = p₂ := by
  have hmem : ∀ {r B}, B ⊆ range (F.lower i) → r ∈ B → r ∈ circleSet cs →
      r ∈ circleSet F.lower ∩ circleSet cs ∧ circ r = i := fun hB hr hc =>
    ⟨⟨mem_iUnion.2 ⟨i, hB hr⟩, hc⟩,
      by_contra fun hne => by
        obtain ⟨-, θ, -, hθ⟩ := P.far.window _ ⟨mem_iUnion.2 ⟨i, hB hr⟩, hc⟩
        exact disjoint_left.1 (F.lower_disjoint hne) ⟨_, hθ⟩ (hB hr)⟩
  obtain ⟨h₁, e₁⟩ := hmem hAi hp₁ hc₁
  obtain ⟨h₂, e₂⟩ := hmem hA'i hp₂ hc₂
  obtain ⟨hlen₁, θ₁, hθ₁, hθp₁⟩ := P.far.window p₁ h₁
  obtain ⟨-, θ₂, hθ₂, hθp₂⟩ := P.far.window p₂ h₂
  rw [e₁] at hθp₁
  rw [e₂] at hθp₂
  -- the arcs miss the ends of the window of the first point
  have key : ∀ {B : Set S} {u v : ℝ}, IsPreconnected B → B ⊆ range (F.lower i) → Disjoint B K →
      F.lower i (Circle.exp u) ∈ B → F.lower i (Circle.exp v) ∈ B →
        HS.windowCount (lo p₁) (hi p₁) u = HS.windowCount (lo p₁) (hi p₁) v := by
    intro B u v hB hBi hBK hu hv
    obtain ⟨hl, hh⟩ := P.far.ends p₁ h₁
    rw [e₁] at hl hh
    refine windowCount_eq_of_isPreconnected
      (P := F.lower i ⁻¹' B) ?_ (fun h => disjoint_left.1 hBK h hl)
      (fun h => disjoint_left.1 hBK h hh) hu hv
    refine (F.lower_isSmoothEmbedding i).isEmbedding.isInducing.isPreconnected_image.1 ?_
    rwa [image_preimage_eq_of_subset hBi]
  have h1 : HS.windowCount (lo p₁) (hi p₁) θ₂ = 1 := by
    rw [key hA' hA'i hA'K (hθp₂.symm ▸ hp₂) hx', ← hwin p₁ h₁ e₁,
      key hA hAi hAK hx (hθp₁.symm ▸ hp₁)]
    exact HS.windowCount_eq_one hlen₁ (Ioo_subset_Ico_self hθ₁)
  obtain ⟨l, hl⟩ := exists_turn_of_windowCount_ne_zero (hθ₁.1.trans hθ₁.2).le
    (h1.trans_ne one_ne_zero)
  exact P.far.separated p₁ h₁ p₂ h₂ (e₁.trans e₂.symm) _ (Ico_subset_Icc_self hl) θ₂
    (Ioo_subset_Icc_self hθ₂) (Circle.exp_eq_exp.2 ⟨l, rfl⟩)

/-- **The radius of a level in the middle of a band** as an arc about its crossing with the
core. -/
theorem exists_levelArc {i j : Fin (t + 1)} {x w θ : ℝ} (hθ : |θ| ≤ 7 / 8)
    (hx : F.lower i (Circle.exp x) = F.band j (w, θ)) :
    ∃ A : Set S, IsPreconnected A ∧ A ⊆ range (F.lower i) ∧ Disjoint A K ∧
      F.lower i (Circle.exp x) ∈ A ∧ F.band j (w, 0) ∈ A ∧ F.band j (w, 0) ∈ circleSet cs := by
  refine ⟨(fun v => F.band j (w, v)) '' Icc (-(7 / 8)) (7 / 8), isPreconnected_Icc.image _
    ((F.isBand j).contMDiff.continuous.comp (by fun_prop)).continuousOn, ?_, ?_,
    ⟨θ, abs_le.1 hθ, hx.symm⟩, ⟨0, by norm_num, rfl⟩, ?_⟩
  · have hw : w ∈ F.level j i :=
      ((F.isRadial j).mem_iff i (w, θ) (hθ.trans_lt (by norm_num))).1 ⟨_, hx⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ((F.isRadial j).mem_iff i (w, v) ((abs_le.2 hv).trans_lt (by norm_num))).2 hw
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ hK
    exact P.strip j (w, v) (abs_le.2 hv) (Or.inl hK)
  · rw [P.picture]
    exact Or.inl (mem_iUnion.2 ⟨j, Circle.exp w, F.core_exp j w⟩)

/-- **Levels in the same windows**: one band and one level. -/
theorem level_of_sameWindows {i j j' : Fin (t + 1)} {x x' w w' θ θ' : ℝ} (hθ : |θ| ≤ 7 / 8)
    (hθ' : |θ'| ≤ 7 / 8) (hx : F.lower i (Circle.exp x) = F.band j (w, θ))
    (hx' : F.lower i (Circle.exp x') = F.band j' (w', θ'))
    (hwin : ∀ r ∈ circleSet F.lower ∩ circleSet cs, circ r = i →
      HS.windowCount (lo r) (hi r) x = HS.windowCount (lo r) (hi r) x') :
    j = j' ∧ ∃ k : ℤ, w - w' = k * (2 * π) := by
  obtain ⟨A, hA, hAi, hAK, hxA, hpA, hpc⟩ := P.exists_levelArc hθ hx
  obtain ⟨A', hA', hA'i, hA'K, hxA', hpA', hpc'⟩ := P.exists_levelArc hθ' hx'
  have e := P.eq_of_windowCount hA hA' hAi hA'i hAK hA'K hxA hxA' hpA hpA' hpc hpc' hwin
  obtain rfl := F.band_disjoint j j' (w, 0) (w', 0) (by simp) (by simp) e
  exact ⟨rfl, ((F.isBand j).injective (w, 0) (w', 0) (by simp) (by simp) e).2⟩

variable {Pl : Type*} {cP : Pl → Fin (t + 1)} {Xp : Pl → ℝ → ℝ}
  (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP Xp) (W : IsTubeFrame T φT ι F a₀ δ₀ σ)
  (G : IsFarGap T φT ι F σ (K ∪ C) R η) (hι : Topology.IsEmbedding ι)

include W G hι in
/-- The parallels between the windows miss the compact set. -/
theorem gap_notMem {x u : ℝ} (hx : x ∈ gapInterval a₀ δ₀) (hu : |u| < η) {y : S}
    (hy : ι y = torusPoint T x (gapAngle a₀ δ₀ σ (F.s₀ + u) x)) : y ∉ K := by
  intro hK
  have hδ := W.pos
  have hδ1 := W.le_one
  have hπ := Real.pi_gt_three
  have hwin : ∀ k : ℤ, |x - a₀ - k * (2 * π)| ≤ δ₀ * (7 / 8) → False := by
    intro k hk
    set θ := -(x - a₀ - k * (2 * π)) / δ₀ with hθd
    have hθ : |θ| ≤ 7 / 8 := by
      rw [hθd, abs_div, abs_neg, abs_of_pos hδ, div_le_iff₀ hδ]
      linarith
    have hθ1 : |θ| < 1 := hθ.trans_lt (by norm_num)
    obtain ⟨z, hz⟩ := FloerAnalysis.Isotopy.surjective_of_add_period
      (h := fun z => σ (z, θ)) (W.contDiff_angle.continuous.comp (by fun_prop))
      (fun z => W.angle_add_two_pi z θ) (gapAngle a₀ δ₀ σ (F.s₀ + u) x)
    simp only at hz
    obtain rfl : y = F.band F.μ (z, θ) := hι.injective (by
      rw [hy, W.level_band _ hθ1, hz]
      refine torusPoint_eq_iff.2 ⟨⟨k, ?_⟩, 0, by simp⟩
      rw [hθd, mul_div_cancel₀ _ hδ.ne']
      ring)
    exact P.strip F.μ (z, θ) hθ (Or.inl hK)
  rcases le_or_gt (x - a₀) (δ₀ * (7 / 8)) with h0 | h0
  · exact hwin 0 (by rw [Int.cast_zero, zero_mul, sub_zero, abs_of_nonneg (by nlinarith [hx.1])]
                     exact h0)
  rcases le_or_gt (a₀ + 2 * π - δ₀ * (7 / 8)) x with h1 | h1
  · exact hwin 1 (by rw [Int.cast_one, one_mul, abs_of_nonpos (by nlinarith [hx.2])]
                     linarith)
  rw [gapAngle_of_mem hδ σ _ ⟨by linarith, h1⟩] at hy
  exact G.avoid x _ (by rwa [add_sub_cancel_left]) y (Or.inl hK) hy

include W G hι hX in
/-- **The graph of a place** as an arc about its crossing with the longitude. -/
theorem exists_placeArc {i : Fin (t + 1)} {x u : ℝ} {pl : Pl} (hu : |u| ≤ η / 2)
    (hx : ι (F.lower i (Circle.exp x)) =
      torusPoint T (Xp pl u) (gapAngle a₀ δ₀ σ (F.s₀ + u) (Xp pl u))) :
    ∃ (A : Set S) (p₀ : S), IsPreconnected A ∧ A ⊆ range (F.lower i) ∧ Disjoint A K ∧
      F.lower i (Circle.exp x) ∈ A ∧ p₀ ∈ A ∧ p₀ ∈ circleSet cs ∧
      ι p₀ = torusPoint T (Xp pl 0) F.s₀ := by
  set g : ℝ → Y := fun v => torusPoint T (Xp pl v) (gapAngle a₀ δ₀ σ (F.s₀ + v) (Xp pl v))
  have hη : (0 : ℝ) ∈ Icc (-(η / 2)) (η / 2) := ⟨by linarith [G.pos], by linarith [G.pos]⟩
  have hc : cP pl = i := by
    by_contra hne
    exact disjoint_left.1 (F.lower_disjoint hne) (hX.lower pl u _ hu hx) ⟨_, rfl⟩
  have hg : g '' Icc (-(η / 2)) (η / 2) ⊆ range ι := by
    rintro _ ⟨v, hv, rfl⟩
    exact torusPoint_gapAngle_mem_range W G.toIsFamilyGap
      (by rw [add_sub_cancel_left]; exact (abs_le.2 hv).trans_lt (by linarith [G.pos])) _
  have hgc : ContinuousOn g (Icc (-(η / 2)) (η / 2)) := by
    have h := (hX.continuous pl)
    exact continuous_torusPoint.comp_continuousOn (h.prodMk
      ((continuous_gapAngle a₀ δ₀ W.contDiff_angle.continuous).comp_continuousOn
        ((continuousOn_const.add continuousOn_id).prodMk h)))
  obtain ⟨p₀, hp₀⟩ := hg ⟨0, hη, rfl⟩
  have hang : g 0 = torusPoint T (Xp pl 0) F.s₀ := by
    simp only [g, add_zero, gapAngle, transitionAngle, angleStrands,
      angle_radius W (abs_clampedHeight_lt _)]
    ring_nf
  refine ⟨ι ⁻¹' (g '' Icc (-(η / 2)) (η / 2)), p₀, ?_, ?_, ?_, ⟨u, abs_le.1 hu, hx.symm⟩,
    ⟨0, hη, hp₀.symm⟩, ?_, hp₀.trans hang⟩
  · refine hι.isInducing.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset hg]
    exact isPreconnected_Icc.image g hgc
  · rintro y ⟨v, hv, hy⟩
    exact hc ▸ hX.lower pl v y (abs_le.2 hv) hy.symm
  · refine disjoint_left.2 ?_
    rintro y ⟨v, hv, hy⟩
    exact P.gap_notMem W G hι (hX.mem pl v (abs_le.2 hv))
      ((abs_le.2 hv).trans_lt (by linarith [G.pos])) hy.symm
  · rw [P.picture]
    refine Or.inr ?_
    obtain ⟨w, hw⟩ : ι p₀ ∈ range fun w => ι (F.long w) := by
      rw [W.level_long, hp₀.trans hang]
      exact ⟨_, rfl⟩
    exact ⟨w, hι.injective hw⟩

include W G hι hX

/-- **Places in the same windows are one.** -/
theorem place_of_sameWindows {i : Fin (t + 1)} {x x' u u' : ℝ} {pl pl' : Pl}
    (hu : |u| ≤ η / 2) (hu' : |u'| ≤ η / 2)
    (hx : ι (F.lower i (Circle.exp x)) =
      torusPoint T (Xp pl u) (gapAngle a₀ δ₀ σ (F.s₀ + u) (Xp pl u)))
    (hx' : ι (F.lower i (Circle.exp x')) =
      torusPoint T (Xp pl' u') (gapAngle a₀ δ₀ σ (F.s₀ + u') (Xp pl' u')))
    (hwin : ∀ r ∈ circleSet F.lower ∩ circleSet cs, circ r = i →
      HS.windowCount (lo r) (hi r) x = HS.windowCount (lo r) (hi r) x') :
    pl = pl' := by
  obtain ⟨A, p₁, hA, hAi, hAK, hxA, hpA, hpc, hp⟩ := P.exists_placeArc hX W G hι hu hx
  obtain ⟨A', p₂, hA', hA'i, hA'K, hxA', hpA', hpc', hp'⟩ :=
    P.exists_placeArc hX W G hι hu' hx'
  have e := P.eq_of_windowCount hA hA' hAi hA'i hAK hA'K hxA hxA' hpA hpA' hpc hpc' hwin
  obtain ⟨⟨k, hk⟩, -⟩ := torusPoint_eq_iff.1 (hp.symm.trans ((congrArg ι e).trans hp'))
  have h0 : |(0 : ℝ)| ≤ η / 2 := by rw [abs_zero]; linarith [G.pos]
  have h1 := hX.mem pl 0 h0
  have h2 := hX.mem pl' 0 h0
  have hd : 0 < δ₀ * (3 / 4) := mul_pos W.pos (by norm_num)
  obtain rfl : k = 0 := by
    have e1 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith [h1.1, h2.2, Real.pi_pos]
    have e2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [h1.2, h2.1, Real.pi_pos]
    have e1' : (-1 : ℤ) < k := by exact_mod_cast e1
    have e2' : k < (1 : ℤ) := by exact_mod_cast e2
    omega
  exact hX.injective pl pl' 0 h0 (by push_cast at hk; linarith)

/-- **A level and a place are never in the same windows.** -/
theorem level_place_of_sameWindows {i j : Fin (t + 1)} {x x' w θ u : ℝ} {pl : Pl}
    (hθ : |θ| ≤ 7 / 8) (hu : |u| ≤ η / 2) (hx : F.lower i (Circle.exp x) = F.band j (w, θ))
    (hx' : ι (F.lower i (Circle.exp x')) =
      torusPoint T (Xp pl u) (gapAngle a₀ δ₀ σ (F.s₀ + u) (Xp pl u)))
    (hwin : ∀ r ∈ circleSet F.lower ∩ circleSet cs, circ r = i →
      HS.windowCount (lo r) (hi r) x = HS.windowCount (lo r) (hi r) x') :
    False := by
  obtain ⟨A, hA, hAi, hAK, hxA, hpA, hpc⟩ := P.exists_levelArc hθ hx
  obtain ⟨A', p₂, hA', hA'i, hA'K, hxA', hpA', hpc', hp'⟩ :=
    P.exists_placeArc hX W G hι hu hx'
  obtain rfl := (P.eq_of_windowCount hA hA' hAi hA'i hAK hA'K hxA hxA' hpA hpA' hpc hpc' hwin).symm
  obtain ⟨v, hv⟩ : ι (F.band j (w, 0)) ∈ range fun v => ι (F.long v) := by
    rw [W.level_long, hp']
    exact ⟨_, rfl⟩
  obtain rfl : j = F.μ := by
    by_contra hj
    exact F.long_notMem_band j (w, 0) v hj (by simp) (hι.injective hv)
  rw [W.level_band _ (by simp)] at hp'
  obtain ⟨⟨k, hk⟩, -⟩ := torusPoint_eq_iff.1 hp'
  have h0 : |(0 : ℝ)| ≤ η / 2 := by rw [abs_zero]; linarith [G.pos]
  have h1 := hX.mem pl 0 h0
  simp only [mul_zero, sub_zero] at hk
  have hd : 0 < δ₀ * (3 / 4) := mul_pos W.pos (by norm_num)
  have e1 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith [h1.2, Real.pi_pos]
  have e2 : (k : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; nlinarith [h1.1, Real.pi_pos]
  have e1' : (-1 : ℤ) < k := by exact_mod_cast e1
  have e2' : k < (0 : ℤ) := by exact_mod_cast e2
  omega

end IsFarPicture

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
