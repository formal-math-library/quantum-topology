/-
The flat pictures of the nested caps over and under the strands of a cable.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Nets
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.OddSticks

/-!
# Cups and caps of a cable

A matching of the strands of a cable is drawn by nested caps over the strands, or upside down
under them.  With the lines to the edge of the strip this makes a flat picture between the cable
and no strands, which turns back over any two neighbours that are joined.

## Main definitions

* `FurtherNotions.PointAction.cupSet`: the nested caps over the strands.

## Main results

* `FurtherNotions.PointAction.exists_flatPicture_of_even`: the picture along a web.
* `FurtherNotions.PointAction.exists_cupPicture`, `FurtherNotions.PointAction.exists_capPicture`: the
  pictures of a matching.
-/

noncomputable section

open Set Function
open scoped ContDiff
open GilmerMasbaum
open Canon (PlanarMatching)
open Canon.PlanarMatching (rowMap)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.Encircling (capCurve capDepth capSet)

namespace FurtherNotions.PointAction

/-! ### The picture along a web -/

/-- **The picture along a web between two even cables**: with the lines to both edges it makes a
flat picture, which keeps away from the edges to any neighbourhood of it. -/
theorem exists_flatPicture_of_even {m n : ℕ} (hm : Even m) (hn : Even n) {lo hi : ℝ}
    (hlo : -21 < lo) (hlh : lo < hi) (hhi : hi < 21) {T : Set (ℝ × ℝ)}
    (hT : HasWeb (range fun r => strandPlace m r 0) (range fun r => strandPlace n r 0) lo hi T)
    (hwin : ∀ z ∈ T, |z.1 - 3| < 3 / 2) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hS : T ∪ strandLines m (Icc (-24) lo) ∪ strandLines n (Icc hi 24) ⊆ U) :
    ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture m n (T ∪ strandLines m (Icc (-24) lo) ∪ strandLines n (Icc hi 24)) b a ∧
        Skein.bandSet b ∪ Skein.arcSet a ⊆
          U ∪ strandBands m (Icc (-24) (-22)) ∪ strandBands n (Icc 22 24) := by
  have hlev : ∀ p ∈ T, p.2 ∈ Icc lo hi := fun p hp => hT.snd_mem hlh.le hp
  obtain ⟨bot, L, hbot, hL, hLeq⟩ := exists_web_below hm (strandPlace_spec m).1 (a := lo)
    ⟨by linarith, by linarith⟩
  obtain ⟨top, L', htop, hL', hLeq'⟩ := exists_web_above hn (strandPlace_spec n).1 (a := hi)
    ⟨by linarith, by linarith⟩
  have hlines : L ∩ {p | -24 ≤ p.2} = strandLines m (Icc (-24) lo) := hLeq
  have hlines' : L' ∩ {p | p.2 ≤ 24} = strandLines n (Icc hi 24) := hLeq'
  have htrack : ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (δ : ι → ℝ → ℝ × ℝ),
      IsPictureTrack m n (T ∪ strandLines m (Icc (-24) lo) ∪ strandLines n (Icc hi 24)) succ δ := by
    refine ((hL.stack hT (by linarith) hlh).stack hL' (by linarith)
      (by linarith)).exists_isPictureTrack ?_ ?_ ?_ ?_
    · ext p
      constructor
      · rintro ⟨(hp | hp) | hp, hreg⟩
        exacts [.inl (.inr (hlines ▸ ⟨hp, hreg.1⟩)), .inl (.inl hp),
          .inr (hlines' ▸ ⟨hp, hreg.2⟩)]
      · rintro ((hp | hp) | hp)
        · exact ⟨.inl (.inr hp), by linarith [(hlev p hp).1], by linarith [(hlev p hp).2]⟩
        · exact ⟨.inl (.inl (hlines.symm ▸ hp : p ∈ L ∩ _).1), hp.1.1, by linarith [hp.1.2]⟩
        · exact ⟨.inr (hlines'.symm ▸ hp : p ∈ L' ∩ _).1, by linarith [hp.1.1], hp.1.2⟩
    · rintro z ((hz | ⟨-, r, hr⟩) | ⟨-, r, hr⟩)
      · exact hwin z hz
      all_goals exact hr ▸ (strandPlace_spec _).2 r
    · ext p
      constructor
      · rintro ⟨(hp | hp) | hp, h⟩ <;> simp only [mem_ofPred_eq] at h
        · linarith [(hlev p hp).1]
        · exact ⟨⟨hp.1.1, h⟩, hp.2⟩
        · linarith [hp.1.1]
      · rintro ⟨⟨h₁, h₂⟩, hr⟩
        exact ⟨.inl (.inr ⟨⟨h₁, h₂.trans hlo.le⟩, hr⟩), h₂⟩
    · ext p
      constructor
      · rintro ⟨(hp | hp) | hp, h⟩ <;> simp only [mem_ofPred_eq] at h
        · linarith [(hlev p hp).2]
        · linarith [hp.1.2]
        · exact ⟨⟨h, hp.1.2⟩, hp.2⟩
      · rintro ⟨⟨h₁, h₂⟩, hr⟩
        exact ⟨.inr ⟨⟨hhi.le.trans h₁, h₂⟩, hr⟩, h₁⟩
  obtain ⟨ι, _, succ, δ, hδ⟩ := htrack
  exact hδ.exists_isFlatPicture hU hS

/-! ### The nested caps -/

variable {N : ℕ}

/-- The levels from `-2` to `1` of the heights of the caps over a row of `N` places. -/
def cupLevel (N : ℕ) (h : ℝ) : ℝ := -2 + 3 / (5 * N + 4) * h

/-- The nested caps of a matching over the strands of a cable, at the levels from `-2` to `1`. -/
def cupSet (m : PlanarMatching 0 N) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.1, cupLevel N p.2)) '' capSet (fun r => strandPlace N r 0) 1 0 (rowMap m)

/-- The levels increase with the heights, smoothly, from `-2` to `1`. -/
theorem cupLevel_spec (N : ℕ) : ContDiff ℝ ∞ (cupLevel N) ∧ (∀ h, 0 < deriv (cupLevel N) h) ∧
    cupLevel N 0 = -2 ∧ cupLevel N (5 * N + 4) = 1 := by
  have hN : (0 : ℝ) < 5 * N + 4 := by positivity
  refine ⟨contDiff_const.add (contDiff_const.mul contDiff_id), fun h => ?_, by simp [cupLevel], ?_⟩
  · have hd : HasDerivAt (cupLevel N) (3 / (5 * N + 4) * 1) h :=
      ((hasDerivAt_id h).const_mul _).const_add _
    rw [hd.deriv]
    positivity
  · rw [cupLevel, div_mul_cancel₀ _ hN.ne']
    norm_num

/-- The nested caps are a tangle from the strands to no points. -/
theorem isPlanarTangle_cupSet (m : PlanarMatching 0 N) :
    IsPlanarTangle (fun r => strandPlace N r 0) Fin.elim0 (-2) 1 (cupSet m) m.reflect 0 := by
  obtain ⟨hg, hg', h0, h1⟩ := cupLevel_spec N
  have h := (Canon.Skein.Encircling.isPlanarTangle_capSet_above (strandPlace_spec N).1 m (u := 0)
    (by norm_num)).image_levels hg.continuous (strictMono_of_deriv_pos hg')
  rwa [mul_zero, h0, h1] at h

/-- The nested caps are filled by a web over the strands. -/
theorem hasWeb_cupSet (m : PlanarMatching 0 N) :
    HasWeb (range fun r => strandPlace N r 0) ∅ (-2) 1 (cupSet m) := by
  obtain ⟨hg, hg', h0, h1⟩ := cupLevel_spec N
  have h := hasWeb_caps (strandPlace_spec N).1 m hg hg' (u := 0) (by norm_num) fun v hv e => by
    rw [mul_zero, h0, h1] at hv
    rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  rwa [mul_zero, h0, h1] at h

/-- A cap lies over every convex set which contains the places of its ends. -/
theorem fst_capCurve_mem {I : Set ℝ} (hI : Convex ℝ I) {x : Fin N → ℝ} {i j : Fin N}
    (hi : x i ∈ I) (hj : x j ∈ I) (ν t : ℝ) : (capCurve x ν i j t).1 ∈ I := by
  have h := hI.add_smul_sub_mem hi hj (Canon.Skein.Encircling.capTurn_spec t).1
  rwa [smul_eq_mul, mul_comm] at h

/-- The nested caps lie over the interval. -/
theorem abs_fst_lt_of_mem_cupSet {m : PlanarMatching 0 N} {z : ℝ × ℝ} (hz : z ∈ cupSet m) :
    |z.1 - 3| < 3 / 2 := by
  obtain ⟨_, hp, rfl⟩ := hz
  obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
  have h : ∀ r, strandPlace N r 0 ∈ Ioo (3 / 2 : ℝ) (9 / 2) := fun r => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 ((strandPlace_spec N).2 r)
    exact ⟨by linarith, by linarith⟩
  have := fst_capCurve_mem (x := fun r => strandPlace N r 0) (convex_Ioo _ _) (h i)
    (h (rowMap m i)) 1 t
  exact abs_lt.2 ⟨by linarith [this.1], by linarith [this.2]⟩

/-! ### A cap between neighbours -/

/-- The order of the places of two strands. -/
theorem strandPlace_lt_iff (r s : Fin N) (t u : ℝ) :
    strandPlace N r t < strandPlace N s u ↔ 4 * (r : ℝ) + t < 4 * s + u := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 r.pos
  rw [strandPlace_eq, strandPlace_eq, add_lt_add_iff_left,
    mul_lt_mul_iff_of_pos_left (by positivity : (0 : ℝ) < 3 / (4 * N))]
  constructor <;> intro h <;> linarith

/-- A set with a connected part in the column over two strands, whose other points are above the
level or outside the share of the two strands, keeps the column apart and is connected there. -/
theorem isConnected_columnShare {k k' : Fin N} {v : ℝ} {S C : Set (ℝ × ℝ)} (hC : IsConnected C)
    (hCS : C ⊆ S)
    (hin : ∀ p ∈ C, p.2 < v ∧ p.1 ∈ Ioo (strandPlace N k (-1)) (strandPlace N k' 1))
    (hout : ∀ p ∈ S, p ∈ C ∨
      (p.1 ∉ Icc (strandPlace N k (-2)) (strandPlace N k' 2) ∨ v < p.2)) :
    IsConnected (S ∩ columnShare N k k' v) ∧ S ⊆ columnGuard N k k' v := by
  refine ⟨?_, fun p hp => (hout p hp).imp_left (hin p)⟩
  have hset : S ∩ columnShare N k k' v = C := by
    ext p
    constructor
    · rintro ⟨hp, hv, hx⟩
      rcases hout p hp with h | h | h
      exacts [h, absurd (Ioo_subset_Icc_self hx) h, absurd hv h.not_gt]
    · intro hp
      obtain ⟨hv, h₁, h₂⟩ := hin p hp
      exact ⟨hCS hp, hv, ((strandPlace_lt_iff _ _ _ _).2 (by linarith)).trans h₁,
        h₂.trans ((strandPlace_lt_iff _ _ _ _).2 (by linarith))⟩
  rwa [hset]

/-- **A cap between neighbours**: the nested caps of a matching which joins two neighbours, with
the lines below them, keep the column over the two strands apart up to a level over their cap and
under the next one, and are connected there. -/
theorem cupSet_turnback (m : PlanarMatching 0 N) {k k' : Fin N} (hk : (k : ℕ) + 1 = k')
    (hm : rowMap m k = k') {v : ℝ} (hv : v ∈ Ioo (cupLevel N 9) (cupLevel N 17)) :
    IsConnected ((cupSet m ∪ strandLines N (Icc (-24) (-2))) ∩ columnShare N k k' v) ∧
      cupSet m ∪ strandLines N (Icc (-24) (-2)) ⊆ columnGuard N k k' v := by
  obtain ⟨hg, hg', h0, -⟩ := cupLevel_spec N
  have hmono := strictMono_of_deriv_pos hg'
  have hkr : (k : ℝ) + 1 = k' := by exact_mod_cast hk
  have hm' : rowMap m k' = k := hm ▸ Canon.PlanarMatching.rowMap_involutive m k
  set x : Fin N → ℝ := fun r => strandPlace N r 0
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, cupLevel N p.2)
  set line : Fin N → Set (ℝ × ℝ) := fun r => {x r} ×ˢ Icc (-24 : ℝ) (-2)
  have hcol : ∀ r, r = k ∨ r = k' →
      x r ∈ Ioo (strandPlace N k (-1)) (strandPlace N k' 1) := by
    rintro r (rfl | rfl) <;> constructor <;> exact (strandPlace_lt_iff _ _ _ _).2 (by linarith)
  -- the other strands are on both sides of the share
  have hside : ∀ r, r ≠ k → r ≠ k' → ((r : ℝ) + 1 ≤ k ∧ x r < strandPlace N k (-2)) ∨
      ((k' : ℝ) + 1 ≤ r ∧ strandPlace N k' 2 < x r) := fun r h h' => by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h₁ | h₁
    · have : (r : ℝ) + 1 ≤ k := by exact_mod_cast h₁
      exact .inl ⟨this, (strandPlace_lt_iff _ _ _ _).2 (by linarith)⟩
    · have : (k' : ℝ) + 1 ≤ r := by
        have := Fin.val_ne_of_ne h'
        exact_mod_cast (by omega : (k' : ℕ) + 1 ≤ r)
      exact .inr ⟨this, (strandPlace_lt_iff _ _ _ _).2 (by linarith)⟩
  have hout : ∀ r, r ≠ k → r ≠ k' → x r ∉ Icc (strandPlace N k (-2)) (strandPlace N k' 2) :=
    fun r h h' hr => (hside r h h').elim (fun h => h.2.not_ge hr.1) fun h => h.2.not_ge hr.2
  have hcap : ∀ r, r = k ∨ r = k' → ∀ t ∈ Icc (0 : ℝ) 1, F (capCurve x 1 r (rowMap m r) t) ∈
      F '' (capCurve x 1 k k' '' Icc 0 1) := by
    rintro r (rfl | rfl) t ht
    · exact ⟨_, ⟨t, ht, rfl⟩, by rw [hm]⟩
    · refine ⟨_, ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩, ?_⟩
      rw [hm', Canon.Skein.Encircling.capCurve_symm]
  refine isConnected_columnShare (C := F '' (capCurve x 1 k k' '' Icc 0 1) ∪ line k ∪ line k')
    ?_ ?_ ?_ ?_
  · have hc : IsConnected (F '' (capCurve x 1 k k' '' Icc 0 1)) :=
      ((isConnected_Icc zero_le_one).image _
        (Canon.Skein.Encircling.contDiff_capCurve x 1 k k').continuous.continuousOn).image _
          (continuous_fst.prodMk (hg.continuous.comp continuous_snd)).continuousOn
    have hl : ∀ r, IsConnected (line r) := fun r =>
      isConnected_singleton.prod (isConnected_Icc (by norm_num))
    have hend : ∀ r, r = k ∨ r = k' → (x r, -2) ∈ F '' (capCurve x 1 k k' '' Icc 0 1) :=
      fun r hr => by
        have := hcap r hr 0 (left_mem_Icc.2 zero_le_one)
        rwa [(Canon.Skein.Encircling.capCurve_cut x 1 r _ (by norm_num)).1,
          show F (x r, 1 * (6 * 0)) = (x r, -2) from Prod.ext rfl (by simp [F, h0])] at this
    have hl' : ∀ r, (x r, (-2 : ℝ)) ∈ line r := fun r => ⟨rfl, right_mem_Icc.2 (by norm_num)⟩
    exact (hc.union ⟨_, hend k (.inl rfl), hl' k⟩ (hl k)).union
      ⟨_, .inl (hend k' (.inr rfl)), hl' k'⟩ (hl k')
  · rintro _ ((⟨_, ⟨t, ht, rfl⟩, rfl⟩ | ⟨h, h'⟩) | ⟨h, h'⟩)
    · exact .inl ⟨_, mem_iUnion.2 ⟨k, t, by rwa [sub_zero], by rw [hm]⟩, rfl⟩
    · exact .inr ⟨h', k, h⟩
    · exact .inr ⟨h', k', h⟩
  · have h9 : -2 < cupLevel N 9 := h0 ▸ hmono (by norm_num)
    rintro _ ((⟨_, ⟨t, ht, rfl⟩, rfl⟩ | ⟨h, h'⟩) | ⟨h, h'⟩)
    · refine ⟨lt_trans (hmono ?_) hv.1,
        fst_capCurve_mem (convex_Ioo _ _) (hcol k (.inl rfl)) (hcol k' (.inr rfl)) 1 t⟩
      have hd : capDepth k k' = 5 := by
        rw [capDepth, ← hkr]
        norm_num
      have := Canon.Skein.Encircling.capHeight_le (hd ▸ by norm_num : 0 ≤ capDepth k k') t
      simp only [capCurve, one_mul]
      linarith
    · exact ⟨by linarith [h'.2, hv.1], h ▸ hcol k (.inl rfl)⟩
    · exact ⟨by linarith [h'.2, hv.1], h ▸ hcol k' (.inr rfl)⟩
  · rintro _ (⟨_, hp, rfl⟩ | ⟨hp, r, hr⟩)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      rw [sub_zero] at ht
      by_cases hi : i = k ∨ i = k'
      · exact .inl (.inl (.inl (hcap i hi t ht)))
      obtain ⟨hi, hi'⟩ := not_or.1 hi
      have hj : rowMap m i ≠ k := fun h => hi' (by
        rw [← hm, ← h, Canon.PlanarMatching.rowMap_involutive])
      have hj' : rowMap m i ≠ k' := fun h => hi (by
        rw [← hm', ← h, Canon.PlanarMatching.rowMap_involutive])
      -- a cap over the two strands crosses their share higher up
      have hfar : 3 ≤ |(i : ℝ) - rowMap m i| → (capCurve x 1 i (rowMap m i) t).1 ∉
          Icc (strandPlace N k (-2)) (strandPlace N k' 2) ∨
            v < cupLevel N (capCurve x 1 i (rowMap m i) t).2 := fun h3 => by
        obtain ⟨-, hl, hr, -⟩ := Canon.Skein.Encircling.capTurn_spec t
        rcases le_or_gt t (4 / 9) with h | h
        · refine .inl ?_
          simpa only [capCurve, hl h, mul_zero, add_zero] using hout i hi hi'
        rcases le_or_gt (5 / 9) t with h' | h'
        · refine .inl ?_
          simpa only [capCurve, hr h', mul_one, add_sub_cancel] using hout _ hj hj'
        · have := (Canon.Skein.Encircling.capHeight_mem_band (capDepth i (rowMap m i)) h.le h'.le).1
          refine .inr (hv.2.trans (hmono ?_))
          simp only [capCurve, capDepth, one_mul] at this ⊢
          linarith
      refine .inr ?_
      rcases hside i hi hi' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        rcases hside _ hj hj' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
      · exact .inl fun h => (fst_capCurve_mem (convex_Iio _) h₂ h₄ 1 t).not_ge h.1
      · exact hfar (le_abs.2 (.inr (by linarith)))
      · exact hfar (le_abs.2 (.inl (by linarith)))
      · exact .inl fun h => (fst_capCurve_mem (convex_Ioi _) h₂ h₄ 1 t).not_ge h.2
    · by_cases h : r = k ∨ r = k'
      · rcases h with rfl | rfl
        exacts [.inl (.inl (.inr ⟨hr, hp⟩)), .inl (.inr ⟨hr, hp⟩)]
      · exact .inr (.inl (hr ▸ hout r (not_or.1 h).1 (not_or.1 h).2))

/-! ### The pictures -/

/-- **The picture of a matching over a cable**: nested caps over the strands with the lines to the
lower edge, which turn back over any two neighbours that are joined. -/
theorem exists_cupPicture (N : ℕ) (m : PlanarMatching 0 N) :
    ∃ (T : Set (ℝ × ℝ)) (n k : ℕ) (b : Fin n → ℝ × ℝ → ℝ × ℝ) (a : Fin k → ℝ × ℝ → ℝ × ℝ) (v : ℝ),
      IsPlanarTangle (fun r => strandPlace N r 0) Fin.elim0 (-2) 1 T m.reflect 0 ∧
      (∀ z ∈ T, |z.1 - 3| < 3 / 2) ∧
      IsFlatPicture N 0 (T ∪ strandLines N (Icc (-24) (-2))) b a ∧
      (∀ z ∈ Skein.bandSet b ∪ Skein.arcSet a, z.2 < 5 / 4) ∧ v ∈ Ioo (-2 : ℝ) 2 ∧
      ∀ r r' : Fin N, (r : ℕ) + 1 = r' → rowMap m r = r' →
        IsConnected ((Skein.bandSet b ∪ Skein.arcSet a) ∩ columnBox N r r' v) ∧
          (Skein.bandSet b ∪ Skein.arcSet a) ∩ columnShare N r r' v =
            (Skein.bandSet b ∪ Skein.arcSet a) ∩ columnBox N r r' v := by
  have hN : Even N := by simpa using Canon.TL.even_add_of_planarMatching m
  obtain ⟨v, hv, hv'⟩ : ∃ v ∈ Ioo (-2 : ℝ) 2, N ≠ 0 → v ∈ Ioo (cupLevel N 9) (cupLevel N 17) := by
    rcases eq_or_ne N 0 with rfl | h
    · exact ⟨0, by norm_num, fun h => absurd rfl h⟩
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    have h0 : (0 : ℝ) < 3 / (5 * N + 4) := by positivity
    have h3 : 3 / (5 * N + 4 : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    refine ⟨cupLevel N 10, ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> simp only [cupLevel] <;> linarith
  have hturn := fun (r r' : Fin N) (h : (r : ℕ) + 1 = r') (h' : rowMap m r = r') =>
    cupSet_turnback m h h' (hv' r.pos.ne')
  -- below the edge of the window the columns of all neighbours that are joined are kept apart
  set U : Set (ℝ × ℝ) := {z | z.2 < 5 / 4} ∩ ⋂ (r : Fin N) (r' : Fin N)
    (_ : (r : ℕ) + 1 = r' ∧ rowMap m r = r'), columnGuard N r r' v
  have hU : IsOpen U := (isOpen_lt continuous_snd continuous_const).inter
    (isOpen_iInter_of_finite fun r => isOpen_iInter_of_finite fun r' =>
      isOpen_iInter_of_finite fun _ => isOpen_columnGuard N r r' v)
  have hweb := hasWeb_cupSet m
  have hS : cupSet m ∪ strandLines N (Icc (-24) (-2)) ∪ strandLines 0 (Icc 1 24) ⊆ U := by
    rw [strandLines_zero, union_empty]
    refine subset_inter ?_ (subset_iInter fun r => subset_iInter fun r' => subset_iInter fun h =>
      (hturn r r' h.1 h.2).2)
    rintro z (hz | hz)
    · exact (hweb.snd_mem (by norm_num) hz).2.trans_lt (by norm_num)
    · exact hz.1.2.trans_lt (by norm_num)
  rw [← range_eq_empty fun r : Fin 0 => strandPlace 0 r 0] at hweb
  obtain ⟨n, k, b, a, hp, hsub⟩ := exists_flatPicture_of_even hN ⟨0, rfl⟩ (by norm_num)
    (by norm_num) (by norm_num) hweb (fun z => abs_fst_lt_of_mem_cupSet) hU hS
  rw [strandLines_zero, union_empty] at hp
  refine ⟨cupSet m, n, k, b, a, v, isPlanarTangle_cupSet m, fun z => abs_fst_lt_of_mem_cupSet, hp,
    fun z hz => ?_, hv, fun r r' h h' => hp.turnback h ⟨by linarith [hv.1], by linarith [hv.2]⟩
      (hsub.trans (union_subset_union_left _ (union_subset_union_left _ fun z hz => ?_)))
      (hturn r r' h h').1⟩
  · rcases hsub hz with (h | h) | ⟨-, r, -⟩
    exacts [h.1, h.1.2.trans_lt (by norm_num), r.elim0]
  · exact mem_iInter.1 (mem_iInter₂.1 hz.2 r r') ⟨h, h'⟩

/-- **The picture of a matching under a cable**: nested caps upside down under the strands with the
lines to the upper edge. -/
theorem exists_capPicture (N : ℕ) (m : PlanarMatching 0 N) :
    ∃ (T : Set (ℝ × ℝ)) (n k : ℕ) (b : Fin n → ℝ × ℝ → ℝ × ℝ) (a : Fin k → ℝ × ℝ → ℝ × ℝ),
      IsPlanarTangle Fin.elim0 (fun r => strandPlace N r 0) 6 9 T m 0 ∧
      (∀ z ∈ T, |z.1 - 3| < 3 / 2) ∧
      IsFlatPicture 0 N (T ∪ strandLines N (Icc 9 24)) b a ∧
      ∀ z ∈ Skein.bandSet b ∪ Skein.arcSet a, 23 / 4 < z.2 := by
  have hN : Even N := by simpa using Canon.TL.even_add_of_planarMatching m
  have e₁ : (7 : ℝ) - 1 = 6 := by norm_num
  have e₂ : (7 : ℝ) - -2 = 9 := by norm_num
  have htangle := Canon.BHMVPlanar.IsPlanarTangle.mirror (isPlanarTangle_cupSet m) 7
  have hweb := (hasWeb_cupSet m).mirror (by norm_num) 7 fun v hv e => by
    rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  rw [e₁, e₂] at htangle hweb
  have hwin : ∀ z ∈ Canon.BHMVPlanar.mirror 7 '' cupSet m, |z.1 - 3| < 3 / 2 := by
    rintro _ ⟨z, hz, rfl⟩
    exact abs_fst_lt_of_mem_cupSet (z := z) hz
  have hS : Canon.BHMVPlanar.mirror 7 '' cupSet m ∪ strandLines 0 (Icc (-24) 6) ∪
      strandLines N (Icc 9 24) ⊆ {z | 23 / 4 < z.2} := by
    rw [strandLines_zero, union_empty]
    rintro z (hz | hz)
    · exact lt_of_lt_of_le (by norm_num) (hweb.snd_mem (by norm_num) hz).1
    · exact lt_of_lt_of_le (by norm_num) hz.1.1
  rw [← range_eq_empty fun r : Fin 0 => strandPlace 0 r 0] at hweb
  obtain ⟨n, k, b, a, hp, hsub⟩ := exists_flatPicture_of_even ⟨0, rfl⟩ hN (by norm_num)
    (by norm_num) (by norm_num) hweb hwin (isOpen_lt continuous_const continuous_snd) hS
  rw [strandLines_zero, union_empty] at hp
  rw [Canon.PlanarMatching.reflect_reflect] at htangle
  refine ⟨_, n, k, b, a, htangle, hwin, hp, fun z hz => ?_⟩
  rcases hsub hz with (h | ⟨-, r, -⟩) | h
  exacts [h, r.elim0, lt_of_lt_of_le (by norm_num) h.1.1]

end FurtherNotions.PointAction

end
