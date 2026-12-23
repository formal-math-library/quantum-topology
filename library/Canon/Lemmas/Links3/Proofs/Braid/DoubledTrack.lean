import Canon.Lemmas.Links3.Proofs.Braid.StrandBundle
import Canon.Lemmas.Links3.Proofs.Braid.TrackClass
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.DoubledTracks

/-!
# Doubling one strand of a track

`Canon.StrandSystem.Track.doubled` adds to a spread track a parallel of one of its strands.  The
official notion is about words: `KnotsQuivers.labelledCableWord` replaces the strands of a braid
word by parallel strands.  The geometric braids of the tracks belong to the braids of the words.

The proof doubles one strand of any geometric braid, at a distance that leaves room for it at every
time, so that the class of the doubled braid only depends on that of the braid.

## Main results

In the namespace `Published3.Links.DoubledTrack`:

* `mk_trackBraid_doubled`: doubling a strand of a track is the official cabling with the label `2`
  on this strand and the label `1` on the others.
-/

open Braid Canon.PlaneMotion Canon.StrandSystem Function Set unitInterval
open KnotsQuivers (labelledCableWord)

noncomputable section

namespace Published3.Links.DoubledTrack

variable {n : ℕ} (q : Fin n)

/-- Moving points with one more point at the distance `δ` to the right of the point `q`; the plane
is opened there to make room for it. -/
def doubleAt (δ : ℝ) (z : Fin n → ℂ) (m : Fin (n + 1)) : ℂ :=
  ⟨widen (z q).re ((z (q.predAbove m)).re + if m = q.succ then δ else 0),
    (z (q.predAbove m)).im⟩

/-- The points stay apart if the new one is put at a free place. -/
theorem doubleAt_injective {δ : ℝ} {z : Fin n → ℂ} (hz : Injective z)
    (h : ∀ j, z j ≠ z q + δ) : Injective (doubleAt q δ z) := by
  intro m m' e
  obtain ⟨hr, hi⟩ := Complex.ext_iff.1 e
  replace hr := (strictMono_widen _).injective hr
  simp only [doubleAt] at hi
  rcases Fin.eq_self_or_eq_succAbove q.succ m with rfl | ⟨j, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove q.succ m' with rfl | ⟨j', rfl⟩
  · rfl
  · rw [Fin.predAbove_succ_self, predAbove_succ_succAbove, if_pos rfl,
      if_neg (Fin.succAbove_ne _ _)] at hr
    rw [Fin.predAbove_succ_self, predAbove_succ_succAbove] at hi
    exact absurd (Complex.ext (by simpa using hr.symm) (by simpa using hi.symm)) (h j')
  · rw [Fin.predAbove_succ_self, predAbove_succ_succAbove, if_pos rfl,
      if_neg (Fin.succAbove_ne _ _)] at hr
    rw [Fin.predAbove_succ_self, predAbove_succ_succAbove] at hi
    exact absurd (Complex.ext (by simpa using hr) (by simpa using hi)) (h j)
  · rw [predAbove_succ_succAbove, predAbove_succ_succAbove, if_neg (Fin.succAbove_ne _ _),
      if_neg (Fin.succAbove_ne _ _), add_zero, add_zero] at hr
    rw [predAbove_succ_succAbove, predAbove_succ_succAbove] at hi
    rw [hz (Complex.ext hr hi)]

/-- Standard positions with one strand doubled are standard positions. -/
theorem range_doubleAt {z : Fin n → ℂ} (hz : Injective z) (h : range z = braidEnds n) :
    range (doubleAt q (1 / 2) z) = braidEnds (n + 1) := by
  have he : ∀ k, ∃ j : Fin n, ((j : ℕ) : ℂ) + 1 = z k := fun k => h.subset ⟨k, rfl⟩
  choose e he using he
  have hinj : Injective e := fun a b hab => hz (by rw [← he, ← he, hab])
  set τ := Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj) 
  have key : ∀ m, doubleAt q (1 / 2) z m = ((Track.doubledPerm τ q m : ℕ) : ℂ) + 1 := fun m => by
    have h₁ := Track.predAbove_doubledPerm τ q m
    have h₂ := Track.doubleShift_doubledPerm τ q m
    have h₃ := widen_slot (τ q) (Track.doubledPerm τ q m)
    rw [h₁, h₂] at h₃
    refine Complex.ext ?_ ?_
    · simpa [doubleAt, ← he, doubleShift, τ] using h₃
    · simp [doubleAt, ← he]
  rw [funext key]
  exact (Track.doubledPerm τ q).surjective.range_comp fun k : Fin (n + 1) => ((k : ℕ) : ℂ) + 1

/-- A distance at which there is room for one more point to the right of the point `q`. -/
def gap (z : Fin n → ℂ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨q⟩)
    (fun j => if j = q then 1 else min 1 ‖z j - z q‖) / 2

/-- The distance is positive. -/
theorem gap_pos {z : Fin n → ℂ} (hz : Injective z) : 0 < gap q z := by
  refine half_pos ((Finset.lt_inf'_iff _).2 fun j _ => ?_)
  split_ifs with h
  exacts [one_pos, lt_min one_pos (norm_pos_iff.2 (sub_ne_zero.2 (hz.ne h)))]

/-- The distance is at most `1 / 2`. -/
theorem gap_le_half (z : Fin n → ℂ) : gap q z ≤ 1 / 2 :=
  div_le_div_of_nonneg_right ((Finset.inf'_le _ (Finset.mem_univ q)).trans_eq (if_pos rfl))
    zero_le_two

/-- There is no other point at this distance to the right of the point `q`. -/
theorem ne_add_gap {z : Fin n → ℂ} (hz : Injective z) (j : Fin n) : z j ≠ z q + gap q z := by
  intro e
  have h0 := gap_pos q hz
  have hj : ‖z j - z q‖ = gap q z := by
    rw [e, add_sub_cancel_left, Complex.norm_of_nonneg h0.le]
  have hq : j ≠ q := by
    rintro rfl
    rw [sub_self, norm_zero] at hj
    exact h0.ne hj
  have : 2 * gap q z ≤ ‖z j - z q‖ := by
    rw [gap, mul_div_cancel₀ _ two_ne_zero]
    exact (Finset.inf'_le _ (Finset.mem_univ j)).trans ((if_neg hq).trans_le (min_le_right _ _))
  linarith

/-- For the standard positions the distance is `1 / 2`. -/
theorem gap_ends {z : Fin n → ℂ} (hz : Injective z) (h : range z = braidEnds n) :
    gap q z = 1 / 2 := by
  rw [gap, Finset.inf'_congr _ rfl (g := fun _ => (1 : ℝ)) fun j _ => ?_, Finset.inf'_const]
  split_ifs with hj
  · rfl
  refine min_eq_left ?_
  obtain ⟨a, ha⟩ : z j ∈ braidEnds n := h ▸ ⟨j, rfl⟩
  obtain ⟨b, hb⟩ : z q ∈ braidEnds n := h ▸ ⟨q, rfl⟩
  have hab : ((a : ℕ) : ℤ) - (b : ℕ) ≠ 0 := fun e => hj (hz (by
    rw [← ha, ← hb]
    exact congrArg (· + (1 : ℂ)) (congrArg Nat.cast (Int.natCast_inj.1 (sub_eq_zero.1 e)))))
  rw [← ha, ← hb, add_sub_add_right_eq_sub,
    show ((a : ℕ) : ℂ) - (b : ℕ) = (((a : ℕ) - (b : ℕ) : ℤ) : ℂ) by push_cast; rfl,
    Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hab

/-- The distance depends continuously on the points. -/
theorem continuous_gap {X : Type*} [TopologicalSpace X] {f : Fin n → X → ℂ}
    (hf : ∀ k, Continuous (f k)) : Continuous fun x => gap q fun k => f k x := by
  refine (Continuous.finset_inf'_apply _ fun j _ => ?_).div_const 2
  split_ifs <;> fun_prop

/-- The doubled points depend continuously on the distance and on the points. -/
theorem continuous_doubleAt {X : Type*} [TopologicalSpace X] {d : X → ℝ} {f : Fin n → X → ℂ}
    (hd : Continuous d) (hf : ∀ k, Continuous (f k)) (m : Fin (n + 1)) :
    Continuous fun x => doubleAt q (d x) (fun k => f k x) m := by
  have hr : ∀ k, Continuous fun x => (f k x).re := fun k => Complex.continuous_re.comp (hf k)
  have hi : ∀ k, Continuous fun x => (f k x).im := fun k => Complex.continuous_im.comp (hf k)
  have hs := Real.smoothTransition.continuous
  have h : Continuous fun x => (f (q.predAbove m) x).re + if m = q.succ then d x else 0 := by
    split_ifs <;> fun_prop
  refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ (hi _))
  exact h.add (hs.comp (h.sub (hr q)))

/-- The strands of a braid with one of them doubled are the strands of a braid. -/
theorem isStrandFamily_doubleAt {f : Fin n → I → ℂ} (hf : IsStrandFamily f) {d : I → ℝ}
    (hd : Continuous d) (h0 : d 0 = 1 / 2) (h1 : d 1 = 1 / 2)
    (h : ∀ t j, f j t ≠ f q t + d t) :
    IsStrandFamily fun m t => doubleAt q (d t) (fun k => f k t) m where
  continuous := continuous_doubleAt q hd hf.continuous
  injective t := doubleAt_injective q (hf.injective t) (h t)
  range_zero := by rw [h0]; exact range_doubleAt q (hf.injective 0) hf.range_zero
  range_one := by rw [h1]; exact range_doubleAt q (hf.injective 1) hf.range_one

/-- One strand of any braid may be doubled, at the distance `gap`. -/
theorem isStrandFamily_double {f : Fin n → I → ℂ} (hf : IsStrandFamily f) :
    IsStrandFamily fun m t => doubleAt q (gap q fun k => f k t) (fun k => f k t) m :=
  isStrandFamily_doubleAt q hf (continuous_gap q hf.continuous)
    (gap_ends q (hf.injective 0) hf.range_zero) (gap_ends q (hf.injective 1) hf.range_one)
    fun t => ne_add_gap q (hf.injective t)

/-- The class of the braid with one strand doubled only depends on the class of the braid. -/
theorem homotopic_double {f g : Fin n → I → ℂ} {hf : IsStrandFamily f} {hg : IsStrandFamily g}
    (h : (PlaneBraid.ofStrands hf).Homotopic (.ofStrands hg)) (hfg : ∀ k, f k 0 = g k 0) :
    (PlaneBraid.ofStrands (isStrandFamily_double q hf)).Homotopic
      (.ofStrands (isStrandFamily_double q hg)) := by
  obtain ⟨G, hc, hG, h0, h1⟩ := h
  obtain ⟨e, he⟩ := PlaneBraid.exists_perm_of_strandGraph_eq hf (hG 0) h0.symm
  obtain ⟨e', he'⟩ := PlaneBraid.exists_perm_of_strandGraph_eq hg (hG 1) h1.symm
  have hconst : ∀ k, G k (1, 0) = G k (0, 0) := fun k =>
    (isPreconnected_univ (α := I)).constant_of_mapsTo (T := braidEnds n)
      (f := fun s => G k (s, 0)) (Set.finite_range _).isDiscrete
      ((hc k).comp (by fun_prop)).continuousOn
      (fun s _ => (hG s).range_zero ▸ ⟨k, rfl⟩) (mem_univ _) (mem_univ _)
  have hee : ∀ k, e' k = e k := fun k => (hG 0).injective 0 (by
    show G (e' k) (0, 0) = G (e k) (0, 0)
    rw [← hconst, ← congrFun (he' k) 0, ← hfg, congrFun (he k) 0])
  have hf' : ∀ k t, f k t = G (e k) (0, t) := fun k t => congrFun (he k) t
  have hg' : ∀ k t, g k t = G (e k) (1, t) := fun k t => (hee k) ▸ congrFun (he' k) t
  refine ⟨fun m p => doubleAt q (gap q fun k => G (e k) p) (fun k => G (e k) p) m,
    continuous_doubleAt q (continuous_gap q fun k => hc _) fun k => hc _, fun s =>
      isStrandFamily_double q (f := fun k t => G (e k) (s, t)) ⟨fun k => (hG s).continuous _,
        fun t => ((hG s).injective t).comp e.injective,
        (e.surjective.range_comp fun k => G k (s, 0)).trans (hG s).range_zero,
        (e.surjective.range_comp fun k => G k (s, 1)).trans (hG s).range_one⟩, ?_, ?_⟩
  · simp only [← hf']
    rfl
  · simp only [← hg']
    rfl

variable {T S : Track n} {L L' : ℝ}

/-- The doubled track may be deformed by moving the parallel closer to the strand. -/
theorem homotopic_doubled_double (hT : T.IsSpread) (h : T.len ≤ L) :
    (trackBraid (T.doubled hT q) L h).Homotopic
      (.ofStrands (isStrandFamily_double q (isStrandFamily_trackStrand T h))) := by
  have hf := isStrandFamily_trackStrand T h
  have hg := continuous_gap q hf.continuous
  refine ⟨fun m p => doubleAt q ((1 - p.1) * (1 / 2) + p.1 * gap q fun k => trackStrand T L k p.2)
    (fun k => trackStrand T L k p.2) m, continuous_doubleAt q ?_
      fun k => (hf.continuous k).comp continuous_snd, fun s =>
        isStrandFamily_doubleAt q hf (d := fun t => (1 - s) * (1 / 2) +
          s * gap q fun k => trackStrand T L k t) ?_ ?_ ?_ ?_, ?_, ?_⟩
  · have : Continuous fun p : I × I => gap q fun k => trackStrand T L k p.2 :=
      hg.comp continuous_snd
    fun_prop
  · fun_prop
  · simp only [gap_ends q (hf.injective 0) hf.range_zero]
    ring
  · simp only [gap_ends q (hf.injective 1) hf.range_one]
    ring
  · intro t j e
    have h0 := gap_pos q (hf.injective t)
    have h1 := gap_le_half q fun k => trackStrand T L k t
    have hs := s.2
    set d : ℝ := (1 - s) * (1 / 2) + s * gap q fun k => trackStrand T L k t with hd
    have hd0 : 0 < d := by
      rcases hs.1.eq_or_lt with h' | h'
      · rw [hd, ← h']
        norm_num
      · have := mul_pos h' h0
        nlinarith [hs.2]
    have hd1 : d ≤ 1 / 2 := by nlinarith [hs.1]
    have hr : (T.point j (t * L)).1 = (T.point q (t * L)).1 + d := by
      simpa [trackStrand] using congrArg Complex.re e
    have hi : (T.point j (t * L)).2 = (T.point q (t * L)).2 := by
      simpa [trackStrand] using congrArg Complex.im e
    refine hT (t * L) j q ?_ ?_ hi
    · rintro rfl
      linarith
    · rw [hr, add_sub_cancel_left, abs_of_pos hd0]
      linarith
  · refine congrArg strandGraph (funext fun m => funext fun t => ?_)
    apply Complex.ext <;> simp [trackStrand, doubleAt, Track.doubled, doubleShift]
  · simp only [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    rfl

/-- Tracks of one class have doubled tracks of one class. -/
theorem mk_trackBraid_doubled_eq (hT : T.IsSpread) (hS : S.IsSpread) (h : T.len ≤ L)
    (h' : S.len ≤ L')
    (H : PlaneBraidGroup.mk (trackBraid T L h) = PlaneBraidGroup.mk (trackBraid S L' h')) :
    PlaneBraidGroup.mk (trackBraid (T.doubled hT q) L h) =
      PlaneBraidGroup.mk (trackBraid (S.doubled hS q) L' h') := by
  refine PlaneBraidGroup.mk_eq_mk_iff.2 ((homotopic_doubled_double q hT h).trans
    ((homotopic_double q (PlaneBraidGroup.mk_eq_mk_iff.1 H) fun k => ?_).trans
      (homotopic_doubled_double q hS h').symm))
  simp [trackStrand, T.before k 0 le_rfl, S.before k 0 le_rfl]

/-! ### The track of a word with one strand doubled -/

open Canon.BraidWord (isSpread_track)
open Canon.SlicedTangle (cableWord)

/-- The track of a word with one strand doubled is deformed into the track of the word with that
strand doubled. -/
theorem mk_trackBraid_doubled_track (w : Canon.BraidWord n) :
    PlaneBraidGroup.mk (trackBraid (w.track.doubled (isSpread_track w) q) w.length le_rfl) =
      PlaneBraidGroup.mk (trackBraid (Canon.BraidWord.track
        (cableWord (c := 2) (rfl : n + 1 + 1 = n + 2) (w.track.perm q) w)) _ le_rfl) := by
  obtain ⟨hperm, φ, H, hφ, hφ₀, hφb, hφa, hH, hHb, hHa, hHi, hH₀, hH₁⟩ :=
    Canon.BraidWord.exists_family_doubled rfl (w.track.perm q) w q rfl
  set W := cableWord (c := 2) (rfl : n + 1 + 1 = n + 2) (w.track.perm q) w
  set D := w.track.doubled (isSpread_track w) q
  have hsym := Complex.equivRealProdCLM.symm.continuous
  have hbase : ∀ k : Fin (n + 1), Complex.equivRealProdCLM.symm (base k) = ((k : ℕ) : ℂ) + 1 :=
    fun k => by apply Complex.ext <;> simp [base]
  have hrange : ∀ τ : Equiv.Perm (Fin (n + 1)),
      range (fun m => Complex.equivRealProdCLM.symm (base (τ m))) = braidEnds (n + 1) := fun τ => by
    simp only [hbase]
    exact τ.surjective.range_comp fun k : Fin (n + 1) => ((k : ℕ) : ℂ) + 1
  have hc : ∀ m, Continuous fun p : I × I => Complex.equivRealProdCLM.symm
      (H p.1 m (p.2 * W.length)) := fun m => hsym.comp ((hH m).continuous.comp
    (by fun_prop : Continuous fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ) * W.length)))
  have hfam : ∀ s : I, IsStrandFamily fun m t => Complex.equivRealProdCLM.symm
      (H s m (t * W.length)) := fun s =>
    ⟨fun m => (hc m).comp (Continuous.prodMk_right s),
      fun t => Complex.equivRealProdCLM.symm.injective.comp (hHi s s.2 _),
      by simpa [hHb s s.2 _ 0 le_rfl] using hrange 1,
      by simpa [hHa s s.2 _ _ le_rfl] using hrange _⟩
  have h1 : (trackBraid W.track W.length le_rfl).Homotopic (.ofStrands (hfam 1)) := by
    refine ⟨_, hc, hfam, ?_, rfl⟩
    simp only [Icc.coe_zero, hH₀]
    rfl
  refine PlaneBraidGroup.mk_eq_mk_iff.2 (h1.trans ?_).symm
  have hc' : ∀ m, Continuous fun p : I × I => Complex.equivRealProdCLM.symm (D.point m
      ((1 - p.1) * φ (p.2 * W.length) + p.1 * (p.2 * w.length))) := fun m => by
    have := hφ.continuous
    exact hsym.comp ((D.contDiff m).continuous.comp (by fun_prop))
  refine ⟨_, hc', fun s => ⟨fun m => (hc' m).comp (Continuous.prodMk_right s),
      fun t => Complex.equivRealProdCLM.symm.injective.comp (D.injective _), ?_, ?_⟩, ?_, ?_⟩
  · simpa [hφb, D.before _ 0 le_rfl] using hrange 1
  · have : ∀ m, D.point m ((1 - s) * φ W.length + s * w.length) = base (D.perm m) :=
      fun m => D.after m _ (by
        rw [hφa _ le_rfl]
        exact le_of_eq (by ring_nf; rfl))
    simpa [this] using hrange D.perm
  · simp only [Icc.coe_zero, Icc.coe_one, sub_zero, one_mul, zero_mul, add_zero, hH₁]
    rfl
  · simp only [Icc.coe_one, sub_self, one_mul, zero_mul, zero_add]
    rfl

/-- **Doubling a strand.**  If a spread track sweeps out a geometric braid of the class of a word,
then the track with the strand `q` doubled sweeps out a geometric braid of the class of the official
cabled word, with the label `2` on the strand `q` and the label `1` on the others.  The classes are
compared by the homomorphisms `φ` of Artin's theorem, which send the generators to the half twists,
and those that send the loops of configurations to their geometric braids. -/
theorem mk_trackBraid_doubled {φ : ∀ n, BraidGroup n →* ConfigBraidGroup n}
    (hφ : ∀ n j, φ n (BraidGroup.σ j) = halfTwistClass j) (hT : T.IsSpread) (h : T.len ≤ L)
    {w : List (Fin (n - 1) × Bool)} (hw : PlaneBraidGroup.mk (trackBraid T L h) =
      loopBraidHom n (φ n (BraidGroup.mk n (FreeGroup.mk w)))) :
    PlaneBraidGroup.mk (trackBraid (T.doubled hT q) L h) =
      loopBraidHom (n + 1) (φ (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk
        ((labelledCableWord (Function.update 1 q 2) w).map fun x =>
          (Fin.cast (congrArg (· - 1) (StrandBundle.sum_update (N := n) (c := 2) rfl q)) x.1,
            x.2))))) := by
  rw [← mk_trackBraid_track (hφ n) w (le_refl (w.length : ℝ))] at hw
  refine (mk_trackBraid_doubled_eq q hT (isSpread_track w) h le_rfl hw).trans
    ((mk_trackBraid_doubled_track q w).trans ?_)
  have hq : Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w)
      ((Canon.BraidWord.track w).perm q) = q := Equiv.apply_symm_apply _ q
  rw [mk_trackBraid_track (hφ (n + 1)), StrandBundle.cableWord_eq_map_cast, hq]

end Published3.Links.DoubledTrack
