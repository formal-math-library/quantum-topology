/-
Words are put into words.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Letter
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Reading
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Room

/-!
# Words are put into words

A map that is near a disc, except in small half discs about the punctures of the disc, has on large
half discs the word of the disc with the words of the small half discs instead of its letters.  For
the disc itself these are the letters.

## Main results

* `KnotContact.LinkCoordinates.HasClasses.exists_carries`: the word of a map near a disc.
* `KnotContact.LinkCoordinates.HasClasses.eventually_carries`: the word of a disc.
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion

noncomputable section

namespace KnotContact

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- A map near a disc has the word of the disc with the words of small half discs. -/
theorem HasRoom.carries {D : ℂ → Phase} {k : ℕ} {x : Fin k → ℝ} {e : Fin k → S.FramedChord}
    {c : S.FramedChord} {A : Fin (k + 1) → Fin 3 → ℤ} {G : ℂ → sphere (0 : ℍ[ℝ]) 1}
    {lift : ℝ → Fin 3 → ℝ} {η s₀ R₀ : ℝ} (h : S.HasRoom D x e c A G lift η s₀ R₀)
    {W : Type*} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W) {ι : Type*} {u : ℂ → Phase}
    {y : ι → ℝ} {e' : ι → S.FramedChord} {letter : ι → W} {s : Fin k → ℝ} {w : Fin k → W} {m r : ℝ}
    (hs : ∀ i, 0 < s i ∧ s i ≤ s₀) (hr : |m| + R₀ ≤ r)
    (hu : ∀ t : ℝ, (∀ j, t ≠ y j) → u t ∈ conormalCone K ∪ fibreCone p)
    (hy : ∀ j, |y j - m| ≤ r → ∃ i, |y j - x i| < s i)
    (hd : ∀ z ∈ upperHalf, ‖z - m‖ ≤ r → (∀ i, s i ≤ ‖z - x i‖) →
      dist (unitCovector (u z)) (unitCovector (D z)) ≤ η)
    (hw : ∀ i, S.Carries κ u y e' letter (x i) (s i) (e i) (w i)) :
    S.Carries κ u y e' letter m r c (arcWord κ A w) := by
  choose Gh Fh hGh hne hout hpt hread hstart hend using hw
  have hm := abs_nonneg m
  have hm1 := neg_abs_le m
  have hm2 := le_abs_self m
  have hR := h.nonneg
  have hS : IsSpread x s (m - r) (m + r) := by
    refine ⟨fun i => (hs i).1, fun i j hij => ?_, fun i => ?_, fun i => ?_, by linarith⟩
    · linarith [h.sep i j hij, (hs i).2, (hs j).2]
    · linarith [h.lt i, neg_abs_le (x i), (hs i).2]
    · linarith [h.lt i, le_abs_self (x i), (hs i).2]
  have hE : ∀ (z : ℂ) i j, ‖z - x i‖ ≤ s i → ‖z - x j‖ ≤ s j → i = j := fun z i j hi hj =>
    hS.eq_of_le (t := z.re) (by simpa using (Complex.abs_re_le_norm (z - x i)).trans hi)
      (by simpa using (Complex.abs_re_le_norm (z - x j)).trans hj)
  obtain ⟨G', h1, h2⟩ : ∃ G' : ℂ → sphere (0 : ℍ[ℝ]) 1, (∀ i (z : ℂ), ‖z - x i‖ ≤ s i →
      G' z = Gh i z) ∧ ∀ z : ℂ, (∀ i, s i ≤ ‖z - x i‖) → G' z = G z := by
    classical
    refine ⟨fun z => if h : ∃ i, ‖z - x i‖ ≤ s i then Gh h.choose z else G z, fun i z hi => ?_,
      fun z hz => ?_⟩
    · have h3 : ∃ i, ‖z - x i‖ ≤ s i := ⟨i, hi⟩
      refine (dif_pos h3).trans ?_
      rw [hE z _ _ h3.choose_spec hi]
    · by_cases h3 : ∃ i, ‖z - x i‖ ≤ s i
      · refine (dif_pos h3).trans ?_
        rw [hout _ z (hz _), h.frame_eq _ z (h3.choose_spec.trans (hs _).2)]
      · exact dif_neg h3
  have hG' : Continuous G' := by
    refine continuous_iff_continuousAt.2 fun z V hV => ?_
    change ∀ᶠ q in 𝓝 z, G' q ∈ V
    rw [← nhdsWithin_univ]
    refine eventually_nhdsWithin_of_cover (U := {z : ℂ | ∀ i, s i ≤ ‖z - x i‖})
      (E := fun i => {z : ℂ | ‖z - x i‖ ≤ s i}) ?_
      (fun i => isClosed_le (by fun_prop) continuous_const)
      (fun q _ => ?_) (fun hz => ?_) fun i hi => ?_
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
    · by_cases hq : ∀ i, s i ≤ ‖q - x i‖
      · exact Or.inl hq
      push Not at hq
      exact Or.inr (mem_iUnion.2 (hq.imp fun i hi => hi.le))
    · rw [h2 z hz] at hV
      filter_upwards [nhdsWithin_le_nhds (h.continuous.continuousAt hV), self_mem_nhdsWithin] with
        q hq hq'
      rwa [h2 q hq']
    · rw [h1 i z hi] at hV
      filter_upwards [nhdsWithin_le_nhds ((hGh i).continuousAt hV), self_mem_nhdsWithin] with
        q hq hq'
      rwa [h1 i q hq']
  have hreal : ∀ t : ℝ, (t : ℂ) ∈ upperHalf := fun t => (Complex.ofReal_im t).ge
  have hnorm : ∀ t b : ℝ, ‖(t : ℂ) - b‖ = |t - b| := fun t b => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hmr : ∀ t ∈ Icc (m - r) (m + r), |t - m| ≤ r := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hyt : ∀ t ∈ Icc (m - r) (m + r), (∀ i, s i ≤ |t - x i|) → ∀ j, t ≠ y j := by
    rintro t ht hi j rfl
    obtain ⟨i, hj⟩ := hy j (hmr _ ht)
    exact (hi i).not_gt hj
  have hxt : ∀ t, (∀ i, s i ≤ |t - x i|) → ∀ i, t ≠ x i := by
    rintro t hi i rfl
    have h3 := hi i
    rw [sub_self, abs_zero] at h3
    exact h3.not_gt (hs i).1
  have hdt : ∀ t ∈ Icc (m - r) (m + r), (∀ i, s i ≤ |t - x i|) →
      dist (unitCovector (u t)) (unitCovector (D t)) ≤ η := fun t ht hi =>
    hd t (hreal t) (by rw [hnorm]; exact hmr t ht) fun i => by rw [hnorm]; exact hi i
  have hGt : ∀ t : ℝ, (∀ i, s i ≤ |t - x i|) → G' t = G t := fun t hi =>
    h2 t fun i => by rw [hnorm]; exact hi i
  have hx : ∀ i, G' ↑(x i - s i) = (e i).frame ∧ G' ↑(x i + s i) = (e i).frame := fun i => by
    have h3 : ‖((x i - s i : ℝ) : ℂ) - x i‖ = s i := by
      rw [hnorm, sub_sub_cancel_left, abs_neg, abs_of_pos (hs i).1]
    have h4 : ‖((x i + s i : ℝ) : ℂ) - x i‖ = s i := by
      rw [hnorm, add_sub_cancel_left, abs_of_pos (hs i).1]
    exact ⟨(h1 i _ h3.le).trans (hout i _ h3.ge), (h1 i _ h4.le).trans (hout i _ h4.ge)⟩
  have hmem : ∀ t ∈ Icc (m - r) (m + r), (∀ i, s i ≤ |t - x i|) →
      ∃ v, S.HasCoordinates (u t) (G' t) v ∧ dist v (lift t) ≤ 1 / 2 := fun t ht hi => by
    rw [hGt t hi]
    exact h.near t (hxt t hi) (u t) (hu t (hyt t ht hi)) (hdt t ht hi)
  obtain ⟨F', hF, ha, hb⟩ := exists_isReading (C := fun t => S.HasCoordinates (u t) (G' t))
    (T := fun t v => nearTurns v (lift t)) (A := A) (w := w) hS
    (fun t v v' => HasCoordinates.exists_turns) (fun j hj => hy j (hmr _ hj))
    (fun t v n => nearTurns_add_turns v _ n) (fun t ht hi => (hmem t ht hi).imp fun v hv => hv.1)
    (by
      intro t ht hi v hv
      obtain ⟨v₀, hv₀, hd₀⟩ := hmem t ht hi
      obtain ⟨n, rfl⟩ := hv₀.exists_turns hv
      rw [hGt t hi] at hv
      filter_upwards [nhdsWithin_le_nhds (h.arc t (hxt t hi) (u t) _ hv (hdt t ht hi)),
        self_mem_nhdsWithin] with q hq hq'
      obtain ⟨v', hv', hd'⟩ := hq.2 (u q) (hu q (hyt q hq'.1 hq'.2)) (hdt q hq'.1 hq'.2)
      exact ⟨v', by rwa [hGt q hq'.2], hd', nearTurns_eq_nearTurns (by linarith) hd' hq.1⟩)
    (fun i => (hread i).congr (fun t ht => by
      rw [h1 i t]
      rw [hnorm]
      exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun j hj => by
      have h3 := abs_lt.1 (hpt i j (abs_le.2 ⟨by linarith [hj.1], by linarith [hj.2]⟩)).1
      exact ⟨by linarith, by linarith⟩)
    (fun i => by
      obtain ⟨v, hv, hd', h3⟩ := hstart i
      refine ⟨v, by rwa [(hx i).1], nearTurns_eq ((dist_triangle _ _ _).trans
        (add_le_add ((dist_add_right _ _ _).trans_le hd') ((dist_comm _ _).trans_le
          (h.left i (x i - s i) (by linarith [hs i]) ?_)) |>.trans (by norm_num))), h3⟩
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (hs i).1]
      exact (hs i).2)
    (fun i => by
      obtain ⟨v, hv, hd', h3⟩ := hend i
      refine ⟨v, by rwa [(hx i).2], nearTurns_eq_zero ((dist_triangle _ _ _).trans
        (add_le_add hd' ((dist_comm _ _).trans_le
          (h.right i (x i + s i) (by linarith [hs i]) ?_)) |>.trans (by norm_num))), h3⟩
      rw [add_sub_cancel_left, abs_of_pos (hs i).1]
      exact (hs i).2)
  have htop : ∀ z : ℂ, r ≤ ‖z - m‖ → (∀ i, s i ≤ ‖z - x i‖) ∧ G' z = c.frame := fun z hz => by
    have h3 : ‖z - m‖ ≤ ‖z‖ + |m| := (norm_sub_le _ _).trans_eq (by simp)
    have h4 : ∀ i, s i ≤ ‖z - x i‖ := fun i => by
      have h5 : ‖z‖ - |x i| ≤ ‖z - x i‖ := (norm_sub_norm_le z (x i)).trans_eq' (by simp)
      linarith [h.lt i, hs i]
    exact ⟨h4, (h2 z h4).trans (h.frame_top z (by linarith))⟩
  have hends : ∀ t, |t - m| = r → (∀ i, s i ≤ |t - x i|) ∧ G' t = c.frame := fun t ht => by
    simpa only [hnorm] using htop t (by rw [hnorm, ht])
  have hr0 : 0 ≤ r := by linarith
  have hl : |m - r - m| = r := by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hr0]
  have hr' : |m + r - m| = r := by rw [add_sub_cancel_left, abs_of_nonneg hr0]
  refine ⟨G', F', hG', fun z hz hzm hzy => ?_, fun z hz => (htop z hz).2, fun j hj => ?_, hF, ?_,
    ?_⟩
  · by_cases hi : ∀ i, s i ≤ ‖z - x i‖
    · rw [h2 z hi]
      refine h.ne z hz ?_ (u z) (hd z hz hzm hi)
      rintro i rfl
      have h3 := hi i
      rw [sub_self, norm_zero] at h3
      exact h3.not_gt (hs i).1
    · push Not at hi
      obtain ⟨i, hi⟩ := hi
      rw [h1 i z hi.le]
      exact hne i z hz hi.le hzy
  · obtain ⟨i, hi⟩ := hy j hj
    refine ⟨?_, ?_⟩
    · have h3 := abs_lt.1 hi
      exact abs_lt.2 ⟨by linarith [h.lt i, neg_abs_le (x i), hs i],
        by linarith [h.lt i, le_abs_self (x i), hs i]⟩
    · have h3 : ∀ᶠ z : ℂ in 𝓝 (y j : ℂ), ‖z - x i‖ < s i :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by rwa [hnorm])
      filter_upwards [(hpt i j hi.le).2, h3] with z hz hz'
      rw [h1 i z hz'.le, hz]
  · obtain ⟨v, hv, hvd⟩ := hmem (m - r) ⟨le_rfl, hS.le⟩ (hends _ hl).1
    have h3 := h.bot (m - r) (by linarith)
    refine ⟨v, by rwa [← (hends _ hl).2], (dist_triangle _ _ _).trans (by linarith), ?_⟩
    rw [ha, nearTurns_eq_zero (by linarith), ofAdd_zero, map_one]
  · obtain ⟨h3, h4⟩ := h.top (m + r) (by linarith)
    have h5 : m + r ∈ Icc (m - r) (m + r) := ⟨hS.le, le_rfl⟩
    obtain ⟨v, hv, hvd⟩ := h4 (u ↑(m + r)) (hu _ (hyt _ h5 (hends _ hr').1))
      (hdt _ h5 (hends _ hr').1)
    refine ⟨v, hv, hvd, ?_⟩
    rw [hb, arcWord, prod_ofFn_mul fun i => κ (Multiplicative.ofAdd (A i))]
    congr 3
    refine nearTurns_eq ((dist_triangle _ (c.right + turns (A (Fin.last k))) _).trans ?_)
    rw [dist_add_right, dist_comm _ (lift _)]
    linarith

/-- **Words are put into words.** Near a disc with the classes `A`, except in small half discs about
its punctures that carry the words `v`, a half disc carries the word of `A` and `v`. -/
theorem HasClasses.exists_carries {D : ℂ → Phase} {k : ℕ} {x : Fin k → ℝ}
    {e : Fin k → S.FramedChord} {c : S.FramedChord} {A : Fin (k + 1) → Fin 3 → ℤ}
    (hx : StrictMono x) (hD : S.IsFramedDisc D x e c) (hA : S.HasClasses D x e c A) :
    ∃ η > 0, ∃ s₀ > 0, ∃ R₀ : ℝ, ∀ {W : Type} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W)
      {ι : Type} (u : ℂ → Phase) (y : ι → ℝ) (e' : ι → S.FramedChord) (letter : ι → W)
      (s : Fin k → ℝ) (v : Fin k → W) (m r : ℝ), (∀ i, 0 < s i ∧ s i ≤ s₀) → |m| + R₀ ≤ r →
      (∀ t : ℝ, (∀ j, t ≠ y j) → u t ∈ conormalCone K ∪ fibreCone p) →
      (∀ j, |y j - m| ≤ r → ∃ i, |y j - x i| < s i) →
      (∀ z ∈ upperHalf, ‖z - m‖ ≤ r → (∀ i, s i ≤ ‖z - x i‖) →
        dist (unitCovector (u z)) (unitCovector (D z)) ≤ η) →
      (∀ i, S.Carries κ u y e' letter (x i) (s i) (e i) (v i)) →
        S.Carries κ u y e' letter m r c (arcWord κ A v) := by
  obtain ⟨G, lift, η, hη, s₀, hs₀, R₀, h⟩ := hA.exists_hasRoom hx hD
  exact ⟨η, hη, s₀, hs₀, R₀, fun κ _ u y e' letter s v m r hs hr hu hy hd hw =>
    h.carries κ hs hr hu hy hd hw⟩

/-- A disc with the classes `A` carries on large half discs the word of `A` and its letters. -/
theorem HasClasses.eventually_carries {u : ℂ → Phase} {k : ℕ} {x : Fin k → ℝ}
    {e : Fin k → S.FramedChord} {c : S.FramedChord} {A : Fin (k + 1) → Fin 3 → ℤ}
    (hx : StrictMono x) (hu : S.IsFramedDisc u x e c) (hA : S.HasClasses u x e c A) {W : Type}
    [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W) (letter : Fin k → W) :
    ∀ᶠ r in atTop, S.Carries κ u x e letter 0 r c (arcWord κ A letter) := by
  obtain ⟨η, hη, s₀, hs₀, R₀, h⟩ := hA.exists_carries hx hu
  have h1 : ∀ i, ∃ s, (0 < s ∧ s ≤ s₀) ∧ S.Carries κ u x e letter (x i) s (e i) (letter i) := by
    intro i
    obtain ⟨η', hη', h1⟩ := (e i).exists_carries
    have h2 : ∀ᶠ s : ℝ in 𝓝 0, ∀ j, j ≠ i → s < |x j - x i| := eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact Eventually.of_forall fun s h => absurd hj h
      · exact (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 (hx.injective.ne hj)))).mono
          fun s hs _ => hs
    obtain ⟨s, ⟨h2, h3, h4⟩, hs⟩ := (((h2.and ((eventually_le_nhds hs₀).and
      (eventually_forall_norm_le (eventually_nhdsWithin_iff.1
        ((hu.tendsto i).eventually (ge_mem_nhds hη')))))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    exact ⟨s, ⟨hs, h3⟩, h1 κ u x e letter i (x i) s rfl (by simpa using hs) h2 hu.boundary
      fun z hz hzs hzi => h4 z hzs ⟨hz, hzi⟩⟩
  choose s hs hw using h1
  filter_upwards [eventually_ge_atTop R₀] with r hr
  exact h κ u x e letter s letter 0 r hs (by simpa using hr) hu.boundary
    (fun j _ => ⟨j, by simpa using (hs j).1⟩) (fun z _ _ _ => by simpa using hη.le) hw

end LinkCoordinates

end KnotContact
