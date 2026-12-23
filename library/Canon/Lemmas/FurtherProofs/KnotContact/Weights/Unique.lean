/-
A half disc has one word.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Coordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.FrameTurn

/-!
# A half disc has one word

The word of a half disc is read with coordinates for frames that are free inside the half disc.  For
another choice of frames the third coordinate changes by the angle between them.  This angle is zero
at the two ends of the boundary; at a puncture it consists of whole turns, whose class commutes with
the letter of the puncture.  So the words that have been read agree all along the boundary.

## Main results

* `KnotContact.forall_of_eventually_iff`: induction along an interval with marked points.
* `KnotContact.LinkCoordinates.HasCoordinates.add_third`: coordinates for another frame.
* `KnotContact.LinkCoordinates.Carries.eq`: a half disc has one word.
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion

noncomputable section

namespace KnotContact

/-- Near a point there is no other one of finitely many points. -/
theorem eventually_forall_ne {ι : Type*} [Finite ι] (x : ι → ℝ) (t : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, ∀ i, s ≠ x i :=
  eventually_all.2 fun i => (eq_or_ne t (x i)).elim (fun h => h ▸ self_mem_nhdsWithin)
    eventually_ne_nhdsWithin

/-- **Induction from the left to the right** over an interval with finitely many marked points. -/
theorem forall_of_eventually_iff {ι : Type*} [Finite ι] {x : ι → ℝ} {a b : ℝ}
    {B : ℝ → Prop} (ha : ∀ i, a ≠ x i) (h0 : B a)
    (h : ∀ t ∈ Icc a b, (∀ i, t ≠ x i) → ∀ᶠ s in 𝓝[Icc a b] t, (B s ↔ B t))
    (hx : ∀ i, x i ∈ Icc a b → (∃ᶠ s in 𝓝[<] x i, B s) → ∀ᶠ s in 𝓝[>] x i, B s) :
    ∀ t ∈ Icc a b, (∀ i, t ≠ x i) → B t := by
  let S : Set ℝ := {t | ∀ s ∈ Icc a t, (∀ i, s ≠ x i) → B s}
  have hS : Icc a b ⊆ S := by
    refine IsClosed.Icc_subset_of_forall_exists_gt (isClosed_of_closure_subset fun t ht => ?_) ?_ ?_
    · have htI : t ∈ Icc a b := isClosed_Icc.closure_subset_iff.2 inter_subset_right ht
      refine ⟨fun s hs hsx => ?_, htI⟩
      obtain hst | rfl := hs.2.lt_or_eq
      · obtain ⟨t', ht', hS, -⟩ := mem_closure_iff_nhds.1 ht _ (Ioi_mem_nhds hst)
        exact hS s ⟨hs.1, le_of_lt ht'⟩ hsx
      · have h1 := eventually_nhdsWithin_iff.1 (h s htI hsx)
        have h2 : ∀ᶠ t in 𝓝 s, ∀ i, t ≠ x i := eventually_all.2 fun i => eventually_ne_nhds (hsx i)
        obtain ⟨t', ⟨h3, h4⟩, h5, h6⟩ := mem_closure_iff_nhds.1 ht _ (h1.and h2)
        exact (h3 h6).1 (h5 t' ⟨h6.1, le_rfl⟩ h4)
    · rintro s ⟨hs, hs'⟩ -
      rwa [le_antisymm hs' hs]
    · rintro t ⟨ht, hat, htb⟩ y hy
      have h1 : ∀ᶠ s in 𝓝[>] t, B s := by
        by_cases htx : ∀ i, t ≠ x i
        · have h2 : 𝓝[>] t ≤ 𝓝[Icc a b] t := nhdsWithin_le_iff.2
            (mem_of_superset (Ioo_mem_nhdsGT htb) fun s hs => ⟨hat.trans hs.1.le, hs.2.le⟩)
          filter_upwards [h2 (h t ⟨hat, htb.le⟩ htx)] with s hs using hs.2 (ht t ⟨hat, le_rfl⟩ htx)
        · push Not at htx
          obtain ⟨i, rfl⟩ := htx
          refine hx i ⟨hat, htb.le⟩ (Eventually.frequently ?_)
          filter_upwards [Ioo_mem_nhdsLT (hat.lt_of_ne (ha i)), (eventually_forall_ne x
            (x i)).filter_mono (nhdsWithin_mono _ fun s hs => ne_of_lt hs)] with s hs hs' using
            ht s ⟨hs.1.le, hs.2.le⟩ hs'
      obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h1
      refine ⟨min y u, fun s hs hsx => ?_, lt_min hy hu, min_le_left _ _⟩
      obtain hst | hst := le_or_gt s t
      · exact ht s ⟨hs.1, hst⟩ hsx
      · exact hu' ⟨hst, hs.2.trans (min_le_right _ _)⟩
  exact fun t ht htx => hS ht t ⟨ht.1, le_rfl⟩ htx

/-- Directions are imaginary units. -/
theorem mul_self_imQuat_direction {x : Phase} (hx : x.2 ≠ 0) :
    imQuat (direction x) * imQuat (direction x) = -1 := by
  have h0 : imQuat 0 = 0 := by ext <;> rfl
  have h := Quaternion.sq_eq_neg_normSq.2 (rfl : (imQuat (direction x)).re = 0)
  rw [sq, normSq_eq_norm_mul_self, isometry_imQuat.norm_map_of_map_zero h0, direction, norm_smul,
    norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)] at h
  simpa [direction] using h

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- **Coordinates for another frame** differ by the angle between the nearest frames. -/
theorem HasCoordinates.add_third {x : Phase} {g g' : sphere (0 : ℍ[ℝ]) 1} {v : Fin 3 → ℝ} {φ : ℝ}
    (h : S.HasCoordinates x g v) (hx : x.1 ≠ p) (hg : (adPair g).1 ≠ -imQuat (direction x))
    (hg' : (adPair g').1 ≠ -imQuat (direction x))
    (hφ : nearestFrame (imQuat (direction x)) g' =
      nearestFrame (imQuat (direction x)) g * halfTurn (2 * φ)) :
    S.HasCoordinates x g' (v + ![0, 0, φ]) := by
  obtain ⟨h1, h2⟩ := (hasCoordinates_iff hx hg).1 h
  refine (hasCoordinates_iff hx hg').2 ⟨by simpa using h1, ?_⟩
  rw [hφ, ← h2, frameAt_eq, frameAt_eq, mul_assoc _ (halfTurn (2 * v 2)), ← halfTurn_add]
  simp [mul_add]

theorem hasCoordinates_iff_of_fst_eq {x : Phase} {g : sphere (0 : ℍ[ℝ]) 1} {v : Fin 3 → ℝ}
    (hx : x.1 = p) : S.HasCoordinates x g v ↔ v = 0 :=
  ⟨fun h => h.elim (·.2) fun h => (S.ne _ ((congrArg Prod.fst h.1).trans hx)).elim,
    fun h => .inl ⟨hx, h⟩⟩

variable {ι : Type*} {u : ℂ → Phase} {x : ι → ℝ} {e : ι → S.FramedChord} {c₀ : S.FramedChord}

/-- Points of the boundary near one over the fibre are over the fibre, and likewise for the
torus. -/
theorem IsFramedDisc.eventually_fst_eq_iff [Finite ι] (hu : S.IsFramedDisc u x e c₀) {t : ℝ}
    (ht : ∀ i, t ≠ x i) : ∀ᶠ s : ℝ in 𝓝 t, ((u s).1 = p ↔ (u t).1 = p) := by
  have hc : Tendsto (fun s : ℝ => (u s).1) (𝓝 t) (𝓝 (u t).1) := by
    have ht' : (t : ℂ) ∈ {z : ℂ | z ∈ upperHalf ∧ ∀ i, z ≠ x i} :=
      ⟨by simp [upperHalf], fun i hi => ht i (by exact_mod_cast hi)⟩
    refine (continuous_fst.tendsto _).comp (Tendsto.comp (hu.continuousOn t ht')
      (tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.tendsto t, ?_⟩))
    filter_upwards [eventually_all.2 fun i => eventually_ne_nhds (ht i)] with s hs using
      ⟨by simp [upperHalf], fun i hi => hs i (by exact_mod_cast hi)⟩
  by_cases h : (u t).1 = p
  · have hK : IsClosed (range (K 0)) := ((K.periodic 0).compact_of_continuous (by positivity)
      (K.contDiff 0).continuous).isClosed
    have hp : (u t).1 ∈ (range (K 0))ᶜ := fun ⟨s, hs⟩ => S.ne s (hs.trans h)
    filter_upwards [hc.eventually (hK.isOpen_compl.mem_nhds hp),
      eventually_all.2 fun i => eventually_ne_nhds (ht i)] with s hs hs'
    refine iff_of_true ?_ h
    obtain ⟨-, s', hs'', -⟩ | h' := hu.boundary s hs'
    exacts [(hs ⟨s', hs''⟩).elim, h'.1]
  · filter_upwards [hc.eventually_ne h] with s hs using iff_of_false hs h

/-- **A half disc has one word**, if the class of a fibre sphere is central, and trivial when the
boundary meets the fibre. -/
theorem Carries.eq {W : Type*} [Monoid W] [Finite ι] {κ : Multiplicative (Fin 3 → ℤ) →* W}
    {letter : ι → W} {m r : ℝ} {c : S.FramedChord} {w w' : W} (hr : 0 ≤ r)
    (hu : S.IsFramedDisc u x e c₀)
    (hκ : ∀ (n : ℤ) (w : W), Commute (κ (Multiplicative.ofAdd ![0, 0, n])) w)
    (hp : (∀ n : ℤ, κ (Multiplicative.ofAdd ![0, 0, n]) = 1) ∨
      ∀ t : ℝ, (∀ i, t ≠ x i) → (u t).1 ≠ p)
    (h : S.Carries κ u x e letter m r c w) (h' : S.Carries κ u x e letter m r c w') : w = w' := by
  classical
  obtain ⟨G, F, hG, hGn, hGc, hGx, hF, ⟨v₀, hv₀, hd₀, hF₀⟩, v₁, hv₁, hd₁, hF₁⟩ := h
  obtain ⟨G', F', hG', hGn', hGc', hGx', hF', ⟨v₀', hv₀', hd₀', hF₀'⟩, v₁', hv₁', hd₁', hF₁'⟩ := h'
  have hGG (i) (hi : |x i - m| ≤ r) : ∀ᶠ z in 𝓝 (x i : ℂ), G z = G' z := by
    filter_upwards [(hGx i hi).2, (hGx' i hi).2] with z h h' using h.trans h'.symm
  have hP : ContinuousOn (fun z => imQuat (direction (u z)))
      {z | z ∈ upperHalf ∧ ∀ i, z ≠ x i} := by
    have h2 := continuous_snd.comp_continuousOn hu.continuousOn
    exact continuous_imQuat.comp_continuousOn
      ((h2.norm.inv₀ fun z hz => norm_ne_zero_iff.2 (hu.fibre_ne_zero z hz.1 hz.2)).smul h2)
  obtain ⟨φ, hφ, hφ₀, hφ₁, hφG, hφx⟩ := exists_angle_nearestFrame hr hG hG' hP
    (fun z hz hz' => mul_self_imQuat_direction (hu.fibre_ne_zero z hz hz')) hGn hGn'
    (fun z hz => (hGc z hz).trans (hGc' z hz).symm) fun i hi => ⟨(hGx i hi).1, hGG i hi⟩
  -- the coordinates for the second frame
  let Φ : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun t v => if (u t).1 = p then v else v + ![0, 0, φ t]
  have hΦ {t : ℝ} (ht : t ∈ Icc (m - r) (m + r)) (htx : ∀ i, t ≠ x i) {v : Fin 3 → ℝ}
      (hv : S.HasCoordinates (u t) (G t) v) : S.HasCoordinates (u t) (G' t) (Φ t v) := by
    by_cases hpt : (u t).1 = p
    · simpa only [Φ, if_pos hpt, hasCoordinates_iff_of_fst_eq hpt] using hv
    · have htx' : ∀ i, (t : ℂ) ≠ x i := fun i e => htx i (by exact_mod_cast e)
      have ht' : ‖(t : ℂ) - m‖ ≤ r := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp only [Φ, if_neg hpt]
      exact hv.add_third hpt (hGn _ (by simp [upperHalf]) ht' htx')
        (hGn' _ (by simp [upperHalf]) ht' htx') (hφG t ht htx)
  have hΦn (t : ℝ) (v : Fin 3 → ℝ) (n : Fin 3 → ℤ) : Φ t (v + turns n) = Φ t v + turns n := by
    by_cases hpt : (u t).1 = p
    · simp only [Φ, if_pos hpt]
    · simp only [Φ, if_neg hpt]
      exact add_right_comm _ _ _
  -- the readings agree at a point if they agree for one triple of coordinates
  let B : ℝ → Prop := fun t => ∀ v, S.HasCoordinates (u t) (G t) v → F t v = F' t (Φ t v)
  have hone {t : ℝ} (ht : t ∈ Icc (m - r) (m + r)) (htx : ∀ i, t ≠ x i) {v : Fin 3 → ℝ}
      (hv : S.HasCoordinates (u t) (G t) v) : B t ↔ F t v = F' t (Φ t v) := by
    refine ⟨fun h => h v hv, fun h v₂ hv₂ => ?_⟩
    obtain ⟨n, rfl⟩ := hv.exists_turns hv₂
    have h1 := hΦ ht htx hv₂
    rw [hΦn] at h1 ⊢
    refine ((Group.isUnit (Multiplicative.ofAdd n)).map κ).mul_right_cancel ?_
    rw [hF.turn t ht htx v n hv hv₂, hF'.turn t ht htx _ n (hΦ ht htx hv) h1, h]
  have hreg : ∀ t ∈ Icc (m - r) (m + r), (∀ i, t ≠ x i) →
      ∀ᶠ s in 𝓝[Icc (m - r) (m + r)] t, (B s ↔ B t) := fun t ht htx => by
    obtain ⟨v, hv⟩ := hF.exists_mem t ht htx
    filter_upwards [hF.arc t ht htx v hv, hF'.arc t ht htx _ (hΦ ht htx hv),
      (hφ t ht).eventually (ball_mem_nhds _ one_pos), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_all.2 fun i => eventually_ne_nhds (htx i)),
      nhdsWithin_le_nhds (hu.eventually_fst_eq_iff htx)] with s ⟨v₁, hv₁, hd₁, hF₁⟩
      ⟨w₁, hw₁, hdw, hFw⟩ hφs hs hsx hsp
    have hd : dist (Φ t v) (Φ s v₁) ≤ 2 := by
      rw [dist_comm] at hd₁ hφs
      by_cases hpt : (u t).1 = p
      · simp only [Φ, if_pos hpt, if_pos (hsp.2 hpt)]
        exact hd₁.trans one_le_two
      · have h2 : dist ![0, 0, φ t] ![0, 0, φ s] ≤ 1 := (dist_pi_le_iff zero_le_one).2 fun j => by
          fin_cases j <;> simp [hφs.le]
        simp only [Φ, if_neg hpt, if_neg (mt hsp.1 hpt)]
        exact (dist_add_add_le _ _ _ _).trans ((add_le_add hd₁ h2).trans_eq (by norm_num))
    have h1 : w₁ = Φ s v₁ := hw₁.eq_of_dist_le (hΦ hs hsx hv₁)
      ((dist_triangle _ _ _).trans ((add_le_add hdw hd).trans (by norm_num)))
    rw [hone hs hsx hv₁, hone ht htx hv, hF₁, ← h1, hFw]
  have hpunct : ∀ i, x i ∈ Icc (m - r) (m + r) → (∃ᶠ s in 𝓝[<] x i, B s) →
      ∀ᶠ s in 𝓝[>] x i, B s := fun i hi hB => by
    have hi' : |x i - m| ≤ r := abs_le.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hlt := abs_lt.1 (hGx i hi').1
    obtain ⟨w, hwl, hwr⟩ := hF.puncture i hi
    obtain ⟨w', hwl', hwr'⟩ := hF'.puncture i hi
    obtain ⟨n, hn⟩ := hφx i hi
    have hnear : ∀ᶠ s in 𝓝[≠] x i, s ∈ Icc (m - r) (m + r) ∧ (∀ j, s ≠ x j) ∧ G s = G' s ∧
        φ s = 2 * Real.pi * n := by
      filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (a := m - r) (b := m + r) (by linarith)
        (by linarith)), eventually_forall_ne x (x i), nhdsWithin_le_nhds
          (Complex.continuous_ofReal.continuousAt.eventually (hGG i hi')),
        nhdsWithin_le_nhds hn] with s h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
    have key {s : ℝ} (hs : s ∈ Icc (m - r) (m + r) ∧ (∀ j, s ≠ x j) ∧ G s = G' s ∧
        φ s = 2 * Real.pi * n) {q v v' : Fin 3 → ℝ} (hv : S.HasCoordinates (u s) (G s) v)
        (hv' : S.HasCoordinates (u s) (G' s) v') (hd : dist v q ≤ 1) (hd' : dist v' q ≤ 1) :
        B s ↔ F s v * κ (Multiplicative.ofAdd ![0, 0, n]) = F' s v' := by
      obtain ⟨hs, hsx, hG, hφs⟩ := hs
      obtain rfl : v = v' := (hG ▸ hv).eq_of_dist_le hv' ((dist_triangle_right _ _ q).trans
        ((add_le_add hd hd').trans (by norm_num)))
      rw [hone hs hsx hv]
      by_cases hps : (u s).1 = p
      · rw [(hp.resolve_right fun h => h s hsx hps) n, mul_one]
        simp only [Φ, if_pos hps]
      · have h1 : Φ s v = v + turns ![0, 0, n] := by
          simp only [Φ, if_neg hps, hφs]
          congr 1
          ext j
          fin_cases j <;> simp [turns]
        have h2 := hΦ hs hsx hv
        rw [h1] at h2 ⊢
        rw [← hF'.turn s hs hsx v _ hv' h2]
        exact (((Group.isUnit (Multiplicative.ofAdd ![0, 0, n])).map κ).mul_left_inj).symm
    have hw : w * κ (Multiplicative.ofAdd ![0, 0, n]) = w' := by
      obtain ⟨s, hs, hs', ⟨v, hv, hd, rfl⟩, v', hv', hd', rfl⟩ := (hB.and_eventually
        ((hnear.filter_mono (nhdsWithin_mono _ fun s hs => ne_of_lt hs)).and (hwl.and hwl'))).exists
      exact (key hs' hv hv' hd hd').1 hs
    filter_upwards [hnear.filter_mono (nhdsWithin_mono _ fun s hs => ne_of_gt hs), hwr, hwr'] with s
      hs ⟨v, hv, hd, hFv⟩ ⟨v', hv', hd', hFv'⟩
    rw [key hs hv hv' hd hd', hFv, hFv', ← hw, mul_assoc, mul_assoc, (hκ n (letter i)).eq]
  have hend {t : ℝ} (ht : |t - m| = r) : ∀ i, t ≠ x i := fun i e =>
    (hGx i (e ▸ ht.le)).1.ne (e ▸ ht)
  have ha : |m - r - m| = r := by simp [abs_of_nonneg hr]
  have hb : |m + r - m| = r := by simp [abs_of_nonneg hr]
  have hIa : m - r ∈ Icc (m - r) (m + r) := ⟨le_rfl, by linarith⟩
  have hIb : m + r ∈ Icc (m - r) (m + r) := ⟨by linarith, le_rfl⟩
  have hGa : G ↑(m - r) = c.frame := hGc _ (by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ha])
  have hGb : G ↑(m + r) = c.frame := hGc _ (by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hb])
  have hΦ0 {t : ℝ} (h0 : φ t = 0) (v : Fin 3 → ℝ) : Φ t v = v := by
    have h1 : ![0, 0, φ t] = (0 : Fin 3 → ℝ) := by simp [h0]
    simp only [Φ, h1, add_zero, ite_self]
  obtain rfl : v₀ = v₀' := hv₀.eq_of_dist_le hv₀' ((dist_triangle_right _ _ c.left).trans
    ((add_le_add hd₀ hd₀').trans (by norm_num)))
  obtain rfl : v₁ = v₁' := hv₁.eq_of_dist_le hv₁' ((dist_triangle_right _ _ c.right).trans
    ((add_le_add hd₁ hd₁').trans (by norm_num)))
  have hB := forall_of_eventually_iff (hend ha) ((hone hIa (hend ha) (by rwa [hGa])).2
    (by rw [hΦ0 hφ₀, hF₀, hF₀'])) hreg hpunct _ hIb (hend hb) v₁ (by rwa [hGb])
  rw [← hF₁, hB, hΦ0 hφ₁, hF₁']

end LinkCoordinates

end KnotContact
