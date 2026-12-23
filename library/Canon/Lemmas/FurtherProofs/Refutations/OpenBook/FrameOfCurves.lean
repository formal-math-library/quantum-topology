/-
The frame of a surgery triangle from its curves.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.CoreBands
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.DualBands
import Canon.Lemmas.FloerAnalysis.SURG.TriangleComplements
import Canon.Lemmas.FloerAnalysis.SURG.TriangleNear
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.CrossedComplement
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.CrossCoordinates

/-!
# Frames from curves

A pointed Heegaard diagram and a circle that crosses one upper circle once, misses the others, and
is in general position with the lower ones belong to a frame for the surgery triangle: the upper
circle that is crossed is its meridian, the circle its longitude.

## Main results

* `FurtherProofs.OpenBook.exists_frame_of_curves`: the frame.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {t : ℕ} {a b : Fin (t + 1) → Circle → S} {z : S}

omit [RiemannSurface S] [CompactSpace S] in
/-- Some rotation moves the points at the twelve phases off the lower circles. -/
theorem exists_phase {G : Fin t → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i)) {D : Set S}
    (hD : ∀ i, (D ∩ range fun s => G i (s, 0)).Finite) :
    ∃ θ : ℝ, ∀ i s, Real.sin s = 0 ∨ Real.cos s = 0 ∨ Real.sin (s - π / 3) = 0 →
      G i (s + θ, 0) ∉ D := by
  have hZ : ∀ i, {s | G i (s, 0) ∈ D}.Countable := fun i => by
    refine Countable.mono (s₂ := ⋃ y ∈ D ∩ range fun s => G i (s, 0), {s | G i (s, 0) = y})
      (fun s hs => mem_biUnion (x := G i (s, 0)) ⟨hs, s, rfl⟩ rfl)
        ((hD i).countable.biUnion fun y _ => ?_)
    rcases eq_empty_or_nonempty {s | G i (s, 0) = y} with h | ⟨s₀, h₀⟩
    · rw [h]
      exact countable_empty
    · refine (countable_range fun k : ℤ => s₀ + k * (2 * π)).mono fun s hs => ?_
      obtain ⟨-, k, hk⟩ := (hG i).injective (s, 0) (s₀, 0) (by simp) (by simp)
        (Eq.trans hs (Eq.symm h₀))
      exact ⟨k, by simp only at hk ⊢; linarith⟩
  have hE : {s : ℝ | Real.sin s = 0 ∨ Real.cos s = 0 ∨ Real.sin (s - π / 3) = 0}.Countable := by
    refine (countable_range fun j : ℤ => (j : ℝ) * (π / 6)).mono ?_
    rintro s (hs | hs | hs)
    · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
      exact ⟨6 * n, by simp only [← hn]; push_cast; ring⟩
    · obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 hs
      exact ⟨3 * (2 * n + 1), by simp only [hn]; push_cast; ring⟩
    · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
      exact ⟨6 * n + 2, by push_cast; linarith⟩
  obtain ⟨θ, hθ⟩ := ((countable_iUnion fun i => hE.biUnion fun s _ =>
    (hZ i).image fun y => y - s).dense_compl ℝ).nonempty
  exact ⟨θ, fun i s hs hm => hθ (mem_iUnion.2 ⟨i, mem_biUnion hs ⟨s + θ, hm, by simp⟩⟩)⟩

/-- **A frame from curves.** -/
theorem exists_frame_of_curves (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
    (hab : IsTransversePair a b) {i₀ : Fin (t + 1)} {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hcz : z ∉ range c)
    (hcb : ∀ i ≠ i₀, Disjoint (range (b i)) (range c)) {x : S}
    (hx : range c ∩ range (b i₀) = {x}) (hxa : x ∉ circleSet a)
    (hbc : ∀ u v, c u = b i₀ v → (conj (velocity c u) * velocity (b i₀) v).im ≠ 0)
    (hac : ∀ k u v, a k u = c v → (conj (velocity (a k) u) * velocity c v).im ≠ 0) :
    ∃ F : TriangleFrame S t, F.lower = a ∧ F.base = z ∧
      (∀ i, range (graphCircle (F.band i) 0) = range (b (i₀.succAbove i))) ∧
      range (graphCircle F.meridianChart 0) = range (b i₀) ∧
      range (graphCircle F.longitudeChart 0) = range c := by
  have hcl : ∀ {f : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ f →
      IsClosed (range f) := fun hf => (isCompact_range hf.isEmbedding.continuous).isClosed
  have hbz : ∀ i, z ∉ range (b i) := fun i h => hb.2.2.2 (mem_iUnion.2 ⟨i, h⟩)
  -- the bands of the tunnels
  obtain ⟨G, hG, hG0, hGK, hGd⟩ := FloerTheory.TorsionNonvanishing.exists_familyBands hb
    (idx := i₀.succAboveEmb) (K := {z} ∪ (range c ∪ range (b i₀)))
    (isClosed_singleton.union ((hcl hc).union (hcl (hb.1 i₀)))) fun i => by
      refine disjoint_union_right.2 ⟨disjoint_singleton_right.2 (hbz _), disjoint_union_right.2
        ⟨hcb _ (i₀.succAbove_ne i), hb.2.1 (i₀.succAbove_ne i)⟩⟩
  obtain ⟨θ, hθ⟩ := exists_phase hG (D := circleSet a) fun i =>
    (finite_curves_inter ha.isCurveFamily hb.isCurveFamily hab.crosses).subset
      (inter_subset_inter_right _ (range_subset_iff.2 fun s =>
        mem_iUnion.2 ⟨i₀.succAbove i, Circle.exp s, (hG0 i s).symm⟩))
  choose B hB hBpos hB0 hBG using fun i =>
    FloerTheory.TorsionNonvanishing.exists_positive_sameCore (INV.isBand_shift
      (isBand_scale (hG i) (c := 1 / 2) (by norm_num) (by norm_num)) θ)
  have hcore : ∀ i s, B i (s, 0) = G i (s + θ, 0) := fun i s => by simpa using hB0 i s
  have hrB : ∀ i, (range fun s => B i (s, 0)) = range (b (i₀.succAbove i)) := fun i => by
    rw [← Circle.exp_surjective.range_comp (b _),
      ← (Equiv.addRight θ).surjective.range_comp (b _ ∘ Circle.exp)]
    exact congrArg range (funext fun s => (hcore i s).trans (hG0 i _))
  set W : Set S := {z} ∪ ⋃ i, G i '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2)) with hWdef
  have hBG' : ∀ i (p : ℝ × ℝ), |p.2| < 1 → ∃ q : ℝ × ℝ, |q.2| ≤ 1 / 2 ∧ B i p = G i q :=
    fun i p hp => by
    obtain ⟨q, hq, e⟩ := hBG i p
    refine ⟨_, ?_, e⟩
    rw [abs_mul, hq]
    norm_num
    linarith
  have hBW : ∀ i (p : ℝ × ℝ), |p.2| < 1 → B i p ∈ W := fun i p hp => by
    obtain ⟨q, hq, e⟩ := hBG' i p hp
    exact Or.inr (mem_iUnion.2 ⟨i, q, ⟨trivial, abs_le.1 hq⟩, e.symm⟩)
  have hBK : ∀ i (p : ℝ × ℝ), |p.2| < 1 → B i p ∉ {z} ∪ (range c ∪ range (b i₀)) := fun i p hp => by
    obtain ⟨q, hq, e⟩ := hBG' i p hp
    exact e ▸ hGK i q (hq.trans_lt (by norm_num))
  have hW : IsClosed W := isClosed_singleton.union
    (isClosed_iUnion_of_finite fun i => (hG i).isClosed_image_middle)
  have hWd : ∀ f : Circle → S, z ∉ range f → range f ⊆ range c ∪ range (b i₀) →
      Disjoint (range f) W := fun f hz hf => by
    refine disjoint_union_right.2 ⟨disjoint_singleton_right.2 hz, disjoint_iUnion_right.2 fun i =>
      disjoint_right.2 ?_⟩
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ h
    exact hGK i p ((abs_le.2 hp).trans_lt (by norm_num)) (Or.inr (hf h))
  -- the coordinates of the torus
  obtain ⟨A, R, hR, hR2, hper, hloc, hinj, hpos, hAW, hAc, hAb⟩ :=
    exists_positive_plumbing hc (hb.1 i₀) hx hbc hW (hWd c hcz subset_union_left)
      (hWd _ (hbz i₀) subset_union_right)
  have hline : ∀ u : ℝ, (u, (0 : ℝ)) ∈ cross R ∧ ((0 : ℝ), u) ∈ cross R := fun u =>
    ⟨mem_cross.2 (Or.inr ⟨0, by simpa using hR⟩), mem_cross.2 (Or.inl ⟨0, by simpa using hR⟩)⟩
  -- the square at the crossing
  have hAx : A 0 = x := hx.subset ⟨hAc ▸ ⟨0, rfl⟩, hAb ▸ ⟨0, rfl⟩⟩
  have haC : IsClosed (circleSet a) := isClosed_iUnion_of_finite fun k => hcl (ha.1 k)
  obtain ⟨r₀, hr₀, hsq⟩ : ∃ r₀ > 0, ∀ p : ℝ × ℝ, dist p 0 < r₀ → A p ∉ circleSet a :=
    Metric.eventually_nhds_iff.1 ((hloc 0 (hline 0).1).contMDiffAt.continuousAt.tendsto.eventually
      (haC.isOpen_compl.mem_nhds (hAx.symm ▸ hxa)))
  set r : ℝ := min R (r₀ / 2)
  have hr : 0 < r := lt_min hR (by linarith)
  have hrR : r ≤ R := min_le_left _ _
  have hsub : ∀ {s : ℝ}, s ≤ R → cross s ⊆ cross R := fun hs p hp => mem_cross.2
    ((mem_cross.1 hp).imp (fun ⟨m, hm⟩ => ⟨m, hm.trans_le hs⟩) fun ⟨m, hm⟩ => ⟨m, hm.trans_le hs⟩)
  have hBd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → B i p = B j q → i = j :=
    fun i j p q hp hq e => by
    obtain ⟨p', hp', ep⟩ := hBG' i p hp
    obtain ⟨q', hq', eq⟩ := hBG' j q hq
    exact hGd i j p' q' (hp'.trans_lt (by norm_num)) (hq'.trans_lt (by norm_num))
      (ep.symm.trans (e.trans eq))
  have hBA : ∀ i (p : ℝ × ℝ), |p.2| < 1 → ∀ q ∈ cross R, B i p ≠ A q := fun i p hp q hq e =>
    hAW q hq (e ▸ hBW i p hp)
  -- the outside
  have haxes : A '' {p | (∃ m : ℤ, p.1 = m) ∨ ∃ m : ℤ, p.2 = m} = range (b i₀) ∪ range c := by
    rw [← hAb, ← hAc]
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨p, ⟨m, hm⟩ | ⟨m, hm⟩, rfl⟩
      · exact Or.inl ⟨p.2, by simpa [← hm] using (hper (0, p.2) m 0).symm⟩
      · exact Or.inr ⟨p.1, by simpa [← hm] using (hper (p.1, 0) 0 m).symm⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨(0, v), Or.inl ⟨0, by simp⟩, rfl⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨(u, 0), Or.inr ⟨0, by simp⟩, rfl⟩
  have hout : IsPreconnected ((⋃ i, B i '' {p | |p.2| < 1 / 2}) ∪ A '' cross (r / 2))ᶜ := by
    refine isPreconnected_diff_cross hper hloc hinj (fun q hq h => ?_) (half_pos hr)
      (by linarith) hR2.le ?_
    · obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 h
      exact hBA i p (lt_trans hp (by norm_num)) q hq e
    · rw [haxes]
      refine isPreconnected_diff_strips hB hBd (fun i p hp h => hBK i p hp (Or.inr h.symm))
        (by norm_num) (by norm_num) ?_
      simp only [hrB]
      refine ContactClass.isPreconnected_compl_union_crossing (hb.1 i₀) hc
        (by rw [inter_comm, hx, ncard_singleton]) (fun u v e h0 => hbc v u e.symm ?_)
        (isClosed_iUnion_of_finite fun i => hcl (hb.1 _))
        (disjoint_iUnion_right.2 fun i => hb.2.1 (i₀.succAbove_ne i).symm)
        (disjoint_iUnion_right.2 fun i => (hcb _ (i₀.succAbove_ne i)).symm) ?_
      · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
        linarith
      · convert hb.2.2.1 using 2
        ext y
        simp only [circleSet, mem_union, mem_iUnion, Fin.exists_iff_succAbove i₀]
        exact or_comm
  have h10 : ∀ u : ℝ, u • ((1 : ℝ), (0 : ℝ)) = (u, 0) := fun u => by simp
  have h01 : ∀ u : ℝ, u • ((0 : ℝ), (1 : ℝ)) = (0, u) := fun u => by simp
  let F : TriangleFrame S t :=
    { lower := a, band := B, torus := A, radius := r, base := z
      radius_pos := hr, radius_lt := by linarith
      lower_isSmoothEmbedding := ha.1, lower_disjoint := ha.2.1
      isBand := hB, band_pos := hBpos, band_disjoint := hBd
      torus_periodic := hper
      torus_isLocalDiffeomorphAt := fun p hp => hloc p (hsub hrR hp)
      torus_injective := fun p hp q hq => hinj p (hsub hrR hp) q (hsub hrR hq)
      torus_pos := fun p hp => hpos p (hsub hrR hp)
      band_ne_torus := fun i p hp q hq => hBA i p hp q (hsub hrR hq)
      lower_transverse_core := fun k φ i s e => by
        have h := signedArea_line_ne_zero (A := B i) (w := ((1 : ℝ), (0 : ℝ))) (by simp)
          Real.two_pi_pos (fun u => (hB i).isLocalDiffeomorphAt _ (by simp))
          (fun u => by simp only [h10, (hB i).periodic]) (fun u v e => by
            rw [h10, h10] at e
            exact ((hB i).injective (u, 0) (v, 0) (by simp) (by simp) e).2) (ha.1 k)
          (hb.1 (i₀.succAbove i)) (by simp only [h10, hrB]) (hab.crosses k _) (s := s)
          (by rw [h10]; exact e)
        rwa [h10] at h
      lower_transverse_meridian := fun k φ v e => by
        have h := signedArea_line_ne_zero (A := A) (w := ((0 : ℝ), (1 : ℝ))) (by simp)
          one_pos (fun u => by rw [h01]; exact hloc _ (hline u).2)
          (fun u => by simpa [h01] using hper (0, u) 0 1) (fun u v e => by
            rw [h01, h01] at e
            obtain ⟨n, hn⟩ := (hinj _ (hline u).2 _ (hline v).2 e).2
            exact ⟨n, by simpa using hn⟩) (ha.1 k)
          (hb.1 i₀) (by simp only [h01, hAb]) (hab.crosses k _) (s := v)
          (by rw [h01]; exact e)
        rwa [h01] at h
      lower_transverse_longitude := fun k φ u e => by
        have h := signedArea_line_ne_zero (A := A) (w := ((1 : ℝ), (0 : ℝ))) (by simp)
          one_pos (fun u => by rw [h10]; exact hloc _ (hline u).1)
          (fun u => by simpa [h10] using hper (u, 0) 1 0) (fun u v e => by
            rw [h10, h10] at e
            obtain ⟨n, hn⟩ := (hinj _ (hline u).1 _ (hline v).1 e).1
            exact ⟨n, by simpa using hn⟩) (ha.1 k) hc (by simp only [h10, hAc]) (hac k) (s := u)
          (by rw [h10]; exact e)
        rwa [h10] at h
      lower_avoids := fun p h1 h2 => by
        refine hsq p ?_
        rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact (max_le h1 h2).trans_lt ((min_le_right _ _).trans_lt (by linarith))
      lower_avoids_phases := fun i s hs => hcore i s ▸ hθ i s hs
      lower_isPreconnected := ha.2.2.1
      base_notMem := ha.2.2.2
      base_outside := by
        rintro (h | ⟨q, hq, e⟩)
        · obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 h
          exact hBK i p (lt_trans hp (by norm_num)) (Or.inl e)
        · exact hAW q (hsub (by linarith) hq) (Or.inl e)
      outside_isPreconnected := hout }
  exact ⟨F, rfl, rfl, fun i => (F.range_band_graph i fun _ => rfl).trans (hrB i),
    F.range_meridian.trans hAb, F.range_longitude.trans hAc⟩

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
