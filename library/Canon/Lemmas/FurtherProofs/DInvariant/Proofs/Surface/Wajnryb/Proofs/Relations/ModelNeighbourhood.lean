import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.ChainsRigidity
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.ModelRelations

/-!
# The chain neighbourhood of the standard configuration

The circle round the first two holes of the upper sheet and the one of the lower sheet each miss
the chain but for one crossing with the oval over the gap after these holes, on either side of the
plane of the holes.  So they cross it in the two gaps between the rims and are, up to isotopy, the
two boundary circles of a neighbourhood of the first three curves.

## Main results

* `FurtherProofs.DInvariant.Canon.StandardSurface.exists_isChainNeighbourhood_stdCurve`
-/

noncomputable section

open Set Function

open scoped Manifold ContDiff Real

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

/-- The two boundary circles of a chain neighbourhood may be exchanged. -/
theorem IsWajnrybNeighbourhood.swap {X : Type*} [TopologicalSpace X] {g : ℕ} {c : ℕ → Set X}
    {d N : Set X} (h : IsWajnrybNeighbourhood g c d N) :
    IsWajnrybNeighbourhood g (update c 0 d) (c 0) N where
  isCurveChain := by simpa using h.isCurveChain
  isRegularNeighbourhood := by simpa using h.isRegularNeighbourhood
  isOfType := h.isOfType
  isSimpleClosedCurve_fst := by simpa using h.isSimpleClosedCurve_snd
  isSimpleClosedCurve_snd := h.isSimpleClosedCurve_fst
  disjoint_boundary := by simpa using h.disjoint_boundary.symm
  frontier_eq := by simpa [union_comm] using h.frontier_eq
  disjoint_later i h5 hi := by
    rw [update_of_ne (by omega)]
    exact h.disjoint_later i h5 hi
  arc := by
    rw [update_of_ne (by norm_num)]
    exact h.arc
  crossOnce_arc := by simpa using h.crossOnce_arc
  crossOnce_zero := by simpa using h.crossOnce_other
  crossOnce_other := by simpa using h.crossOnce_zero

end FurtherProofs.DInvariant.Surface

namespace FurtherProofs.DInvariant.Canon.StandardSurface

open _root_.Canon.StandardSurface

open FurtherProofs.DInvariant

open Canon.HandlebodyProfile Canon.RegularFunction

open _root_.Surface (IsWajnrybNeighbourhood IsotopicWithCompactSupport)

variable {g k : ℕ}

/-- The half turn reverses the height. -/
theorem incl_halfTurn_two (p : Surface g) : incl (halfTurn g p) 2 = -incl p 2 := by
  simp [incl_halfTurn, axisTurn_apply]

/-- The half turn keeps each oval. -/
theorem halfTurn_image_gapOval (g k : ℕ) : halfTurn g '' gapOval g k = gapOval g k := by
  have key : ∀ p ∈ gapOval g k, halfTurn g p ∈ gapOval g k := by
    rintro p ⟨⟨-, h2, h3⟩, (hy : incl p 1 = 0)⟩
    have e0 : incl (halfTurn g p) 0 = incl p 0 := by simp [incl_halfTurn, axisTurn_apply]
    have e1 : incl (halfTurn g p) 1 = 0 := by simp [incl_halfTurn, axisTurn_apply, hy]
    exact ⟨⟨by rw [e1]; norm_num, by rwa [e0], by rwa [e0]⟩, e1⟩
  exact Subset.antisymm (image_subset_iff.2 key)
    fun p hp => ⟨_, key p hp, (halfTurn g).left_inv p⟩

/-- The circle round the first two holes on the lower sheet is a simple closed curve. -/
theorem isSimpleClosedCurve_otherCurve (hg : 2 ≤ g) :
    _root_.Surface.IsSimpleClosedCurve (otherCurve g) :=
  (isSimpleClosedCurve_roundCircle (by norm_num) hg).image (halfTurn g).isEmbedding

/-- On the circle of the lower sheet the height is negative. -/
theorem otherCurve_height_neg (hg : 2 ≤ g) {p : Surface g} (hp : p ∈ otherCurve g) :
    incl p 2 < 0 := by
  obtain ⟨q, hq, rfl⟩ := hp
  rw [show halfTurnDiffeo g q = halfTurn g q from rfl, incl_halfTurn_two]
  linarith [roundCircle_height_pos (show 0 < 2 by norm_num) hg hq]

/-- The circle of the lower sheet crosses once the fourth curve. -/
theorem crossOnce_otherCurve (hg : 2 ≤ g) :
    _root_.Surface.CrossOnce (otherCurve g) (stdCurve g 4) := by
  have h := (_root_.Surface.crossOnce_image_homeomorph (halfTurn g)).2
    (crossOnce_stdCurve_zero hg)
  rw [show 4 = 2 * 2 from rfl, stdCurve_even g (by norm_num), halfTurn_image_gapOval] at h
  rw [show 4 = 2 * 2 from rfl, stdCurve_even g (by norm_num)]
  exact h

/-- The circle of the lower sheet misses the other curves of the chain. -/
theorem disjoint_otherCurve (hg : 2 ≤ g) {n : ℕ} (hn : 1 ≤ n) (h4 : n ≠ 4) (hn' : n ≤ 2 * g) :
    Disjoint (otherCurve g) (stdCurve g n) := by
  rcases stdCurve_cases g hn with ⟨l, rfl, e⟩ | ⟨l, hl, rfl, e⟩ <;> rw [e]
  · exact disjoint_left.2 fun p hp hr => (otherCurve_height_neg hg hp).ne hr.1
  · rw [← halfTurn_image_gapOval g l]
    exact (disjoint_image_iff (halfTurn g).injective).2
      (disjoint_roundCircle_gapOval (by norm_num) hg (by omega) (by omega) (by omega))

/-- An oval has at most two points of height zero. -/
theorem exists_height_zero_subset_pair (hk : k ≤ g) (hk0 : 0 < k) :
    ∃ a b : Surface g, ∀ p ∈ gapOval g k, incl p 2 = 0 → p = a ∨ p = b := by
  obtain ⟨e, he, -, hcore, hs, -⟩ := exists_gapBand hk hk0
  refine ⟨e (0, 0), e (1 / 2, 0), fun p hp hz => ?_⟩
  obtain ⟨u, rfl⟩ : p ∈ range fun u : ℝ => e (u, 0) := hcore ▸ hp
  have h := (hs u 0).2.1
  rw [hz, sign_zero, eq_comm, sign_eq_zero_iff, Real.sin_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  have hu : (m : ℝ) = 2 * u := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have hper : ∀ (x : ℝ) (l : ℤ), e (x + l, 0) = e (x, 0) := fun x l => by
    have h1 : Periodic (fun y : ℝ => e (y, 0)) 1 := fun y => he.periodic y 0
    simpa using (h1.int_mul l) x
  rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
  · refine .inl ?_
    rw [← hper 0 l]
    congr 2
    push_cast at hu
    linarith
  · refine .inr ?_
    rw [← hper (1 / 2) l]
    congr 2
    push_cast at hu
    linarith

/-- A continuous function without zeros on an interval does not change its sign there. -/
theorem not_pos_and_neg_of_forall_ne_zero {f : ℝ → ℝ} (hf : Continuous f) {lo hi s t : ℝ}
    (h : ∀ u ∈ Ioo lo hi, f u ≠ 0) (hs : s ∈ Ioo lo hi) (ht : t ∈ Ioo lo hi) :
    ¬ (0 < f s ∧ f t < 0) := by
  rintro ⟨hp, hn⟩
  obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hf.continuousOn
    (show (0 : ℝ) ∈ uIcc (f s) (f t) from mem_uIcc.2 (.inr ⟨hn.le, hp.le⟩))
  refine h u ?_ hu0
  rcases mem_uIcc.1 hu with ⟨a, b⟩ | ⟨a, b⟩ <;>
    exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩

/-- **The neighbourhood.** The circle round the first two holes and the one of the lower sheet
are, up to isotopy, the two boundary circles of a neighbourhood of the first three curves. -/
theorem exists_isChainNeighbourhood_stdCurve (hg : 3 ≤ g) :
    ∃ C D N : Set (Surface g), IsWajnrybNeighbourhood g (update (stdCurve g) 0 C) D N ∧
      IsotopicWithCompactSupport C (stdCurve g 0) ∧
      IsotopicWithCompactSupport D (otherCurve g) := by
  have hchain := isCurveChain_stdCurve (g := g) (by omega)
  obtain ⟨c, d, N, hagree, hN⟩ := hchain.exists_isChainNeighbourhood (closedOriented g) (by omega)
  have hc : _root_.Surface.IsCurveChain fun i : Fin (2 * g) => c (i + 1) := by
    simpa only [hagree _ (Nat.succ_ne_zero _)] using hchain
  have hupd : ∀ C, update c 0 C = update (stdCurve g) 0 C := fun C => funext fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [update_of_ne hi, update_of_ne hi, hagree i hi]
  obtain ⟨P⟩ := hc.exists_chainPlumbing (leftOrientation g) (by omega)
  obtain ⟨Q, x, y, hx, hy, hxc, hyd⟩ := hN.exists_crossings P (by omega)
  rw [if_pos (show 5 ≤ 2 * g by omega)] at hx hy
  have hn : 4 ≤ 2 * g := by omega
  have hw := Q.width_pos
  set f : ℝ → ℝ := fun t => incl (Q.strip 4 (t : ℂ)) 2 with hfdef
  have hf : Continuous f := ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp
    isEmbedding_incl.continuous).comp ((Q.continuous 4).comp Complex.continuous_ofReal)
  -- the height vanishes at the crossings with the rims
  have hz0 : f 0 = 0 := by
    have h : Q.strip 4 ((0 : ℝ) : ℂ) ∈ c 3 :=
      (Q.strip_four_mem_three hn (by simpa using hw) (by simpa using hw)).2 (by simp)
    rw [hagree 3 (by norm_num), show 3 = 2 * 1 + 1 from rfl, stdCurve_odd] at h
    exact h.1
  have hper : ∀ (t : ℝ) (l : ℤ), Q.strip 4 ((t + l : ℝ) : ℂ) = Q.strip 4 (t : ℂ) := fun t l => by
    push_cast
    exact Q.periodic 4 _ l
  have hzhalf : f (1 / 2) = 0 := by
    have h : Q.strip 4 ((1 / 2 : ℝ) : ℂ) ∈ c 5 := by
      rw [← Q.range_core 5 (by norm_num) (by omega)]
      refine ⟨0, ?_⟩
      show Q.strip 5 _ = _
      rw [Q.cross 4 (by norm_num) (by omega) ((0 : ℝ) : ℂ) (by simpa using hw) (by simpa using hw)]
      simp
    rw [hagree 5 (by norm_num), show 5 = 2 * 2 + 1 from rfl, stdCurve_odd] at h
    exact h.1
  have hinj : ∀ s t : ℝ, Q.strip 4 (s : ℂ) = Q.strip 4 (t : ℂ) → ∃ l : ℤ, t = s + l :=
    fun s t h => by
      obtain ⟨l, hl⟩ := Q.injective_mod 4 s t (by simp) (by simp) h
      exact ⟨l, by simpa using congrArg Complex.re hl⟩
  have hne : ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), t ≠ 0 → f t ≠ 0 := by
    intro t ht ht0 hft
    obtain ⟨a, b, hab⟩ := exists_height_zero_subset_pair (g := g) (k := 2) (by omega) (by norm_num)
    have hab' : ∀ s : ℝ, f s = 0 → Q.strip 4 (s : ℂ) = a ∨ Q.strip 4 (s : ℂ) = b := fun s hs => by
      refine hab _ ?_ hs
      rw [← stdCurve_even g (show 0 < 2 by norm_num), show 2 * 2 = 4 from rfl,
        ← hagree 4 (by norm_num)]
      exact (Q.strip_four_mem_four hn (by simp)).2 (by simp)
    have h01 : Q.strip 4 ((0 : ℝ) : ℂ) ≠ Q.strip 4 ((1 / 2 : ℝ) : ℂ) := fun e => by
      obtain ⟨l, hl⟩ := hinj _ _ e
      have h1 : (2 * l : ℤ) = 1 := by
        exact_mod_cast (by push_cast; linarith : ((2 * l : ℤ) : ℝ) = 1)
      omega
    have hcases : Q.strip 4 (t : ℂ) = Q.strip 4 ((0 : ℝ) : ℂ) ∨
        Q.strip 4 (t : ℂ) = Q.strip 4 ((1 / 2 : ℝ) : ℂ) := by
      rcases hab' t hft with e | e <;> rcases hab' 0 hz0 with e' | e' <;>
        rcases hab' _ hzhalf with e'' | e'' <;> simp_all
    rcases hcases with e | e <;> obtain ⟨l, hl⟩ := hinj _ _ e
    · have h1 : |(l : ℝ)| < 1 := abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
      obtain rfl : l = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      exact ht0 (by simpa using hl.symm)
    · have h1 : (0 : ℝ) < (l : ℝ) := by linarith [ht.2]
      have h2 : (l : ℝ) < 1 := by linarith [ht.1]
      norm_cast at h1 h2
      omega
  -- where a curve off the plane of the holes crosses
  have hcross : ∀ C : Set (Surface g), _root_.Surface.CrossOnce C (stdCurve g 4) →
      (∀ p ∈ C, incl p 2 ≠ 0) → ∃ t : ℝ, (t ∈ Ioo (0 : ℝ) (1 / 2) ∨ t ∈ Ioo (-(1 / 2) : ℝ) 0) ∧
        Q.strip 4 (t : ℂ) ∈ C := by
    rintro C ⟨φ, -, hφ, -⟩ hC
    obtain ⟨hp, hp4⟩ := hφ.symm.subset (mem_singleton (φ (0, 0)))
    rw [← hagree 4 (by norm_num), ← Q.range_core 4 (by norm_num) hn] at hp4
    obtain ⟨s, hs⟩ := hp4
    set t : ℝ := s - round s
    have hts : Q.strip 4 (t : ℂ) = φ (0, 0) := by
      rw [← hper t (round s), show t + (round s : ℤ) = s by simp [t]]
      exact hs
    have htC : Q.strip 4 (t : ℂ) ∈ C := hts ▸ hp
    obtain ⟨hl, hu⟩ := abs_le.1 (abs_sub_round s : |t| ≤ 1 / 2)
    have hne' : ∀ r : ℝ, f r = 0 → t ≠ r := fun r hr e => hC _ htC (by rw [e]; exact hr)
    have hm : f (-(1 / 2)) = 0 := by
      show incl (Q.strip 4 ((-(1 / 2) : ℝ) : ℂ)) 2 = 0
      rw [← hper (-(1 / 2)) 1, show (-(1 / 2) : ℝ) + ((1 : ℤ) : ℝ) = 1 / 2 by norm_num]
      exact hzhalf
    refine ⟨t, ?_, htC⟩
    rcases lt_or_gt_of_ne (hne' 0 hz0) with h | h
    · exact .inr ⟨hl.lt_of_ne (hne' _ hm).symm, h⟩
    · exact .inl ⟨h, hu.lt_of_ne (hne' _ hzhalf)⟩
  obtain ⟨r, hr, hrC⟩ := hcross _ (crossOnce_stdCurve_zero (by omega))
    fun p hp => (roundCircle_height_pos (by norm_num) (by omega) hp).ne'
  obtain ⟨s, hs, hsC⟩ := hcross _ (crossOnce_otherCurve (by omega))
    fun p hp => (otherCurve_height_neg (by omega) hp).ne
  have hfrs : 0 < f r ∧ f s < 0 :=
    ⟨roundCircle_height_pos (by norm_num) (by omega) hrC, otherCurve_height_neg (by omega) hsC⟩
  have hgap : ∀ lo : ℝ, lo = 0 ∨ lo = -(1 / 2) → Q.IsGap lo (lo + 1 / 2) := by
    intro lo hlo t ht l
    refine ⟨fun e => ?_, fun _ e => ?_⟩
    all_goals
      have h1 : ((-1 : ℤ) : ℝ) < l := by
        rcases hlo with rfl | rfl <;> push_cast <;> linarith [ht.1]
      have h2 : (l : ℝ) < ((1 : ℤ) : ℝ) := by
        rcases hlo with rfl | rfl <;> push_cast <;> linarith [ht.2]
      norm_cast at h1 h2
      obtain rfl : l = 0 := by omega
      rcases hlo with rfl | rfl <;> push_cast at e <;> linarith [ht.1, ht.2]
  -- two curves that cross in one gap
  have hiso : ∀ (lo : ℝ), (lo = 0 ∨ lo = -(1 / 2)) → ∀ {A B : Set (Surface g)} {a b : ℝ},
      _root_.Surface.IsSimpleClosedCurve A → _root_.Surface.IsSimpleClosedCurve B →
      (∀ i, 1 ≤ i → i ≤ 2 * g → i ≠ 4 → Disjoint A (c i)) →
      (∀ i, 1 ≤ i → i ≤ 2 * g → i ≠ 4 → Disjoint B (c i)) →
      _root_.Surface.CrossOnce A (c 4) → _root_.Surface.CrossOnce B (c 4) →
      a ∈ Ioo lo (lo + 1 / 2) → b ∈ Ioo lo (lo + 1 / 2) →
      Q.strip 4 (a : ℂ) ∈ A → Q.strip 4 (b : ℂ) ∈ B → IsotopicWithCompactSupport A B :=
    fun lo hlo _ _ _ _ hA hB hAd hBd hA4 hB4 ha hb haA hbB =>
      Q.isotopicWithCompactSupport_of_gap (closedOriented g) (by omega) hc (hgap lo hlo) hA hB hAd
        hBd hA4 hB4 ha hb haA hbB
  have d0 : ∀ i, 1 ≤ i → i ≤ 2 * g → i ≠ 4 → Disjoint (c 0) (c i) :=
    fun i h1 hi h4' => hN.disjoint_zero (by omega) h4' hi
  have dd : ∀ i, 1 ≤ i → i ≤ 2 * g → i ≠ 4 → Disjoint d (c i) :=
    fun i h1 hi h4' => hN.disjoint_other h1 h4' hi
  have dR : ∀ i, 1 ≤ i → i ≤ 2 * g → i ≠ 4 → Disjoint (stdCurve g 0) (c i) :=
    fun i h1 hi h4' => by
      rw [hagree i (by omega)]
      exact disjoint_stdCurve_zero (by omega) h1 h4' hi
  have dO : ∀ i, 1 ≤ i → i ≤ 2 * g → i ≠ 4 → Disjoint (otherCurve g) (c i) :=
    fun i h1 hi h4' => by
      rw [hagree i (by omega)]
      exact disjoint_otherCurve (by omega) h1 h4' hi
  have xR : _root_.Surface.CrossOnce (stdCurve g 0) (c 4) :=
    (hagree 4 (by norm_num)).symm ▸ crossOnce_stdCurve_zero (by omega)
  have xO : _root_.Surface.CrossOnce (otherCurve g) (c 4) :=
    (hagree 4 (by norm_num)).symm ▸ crossOnce_otherCurve (by omega)
  have sR := isSimpleClosedCurve_stdCurve (g := g) (by omega) (Nat.zero_le _)
  have sO := isSimpleClosedCurve_otherCurve (g := g) (by omega)
  rcases hr with hr | hr
  · have hs' : s ∈ Ioo (-(1 / 2) : ℝ) 0 := hs.resolve_left fun h =>
      not_pos_and_neg_of_forall_ne_zero hf
        (fun u hu => hne u ⟨by linarith [hu.1], hu.2⟩ hu.1.ne') hr h hfrs
    refine ⟨c 0, d, N, ?_, ?_, ?_⟩
    · rw [← hupd, update_eq_self]
      exact hN
    · exact hiso 0 (.inl rfl) hN.isSimpleClosedCurve_fst sR d0 dR hN.crossOnce_zero xR
        (by rwa [zero_add]) (by rwa [zero_add]) hxc hrC
    · exact hiso _ (.inr rfl) hN.isSimpleClosedCurve_snd sO dd dO hN.crossOnce_other xO
        (by rwa [neg_add_cancel]) (by rwa [neg_add_cancel]) hyd hsC
  · have hs' : s ∈ Ioo (0 : ℝ) (1 / 2) := hs.resolve_right fun h =>
      not_pos_and_neg_of_forall_ne_zero hf
        (fun u hu => hne u ⟨hu.1, by linarith [hu.2]⟩ hu.2.ne) hr h hfrs
    refine ⟨d, c 0, N, ?_, ?_, ?_⟩
    · rw [← hupd]
      exact hN.swap
    · exact hiso _ (.inr rfl) hN.isSimpleClosedCurve_snd sR dd dR hN.crossOnce_other xR
        (by rwa [neg_add_cancel]) (by rwa [neg_add_cancel]) hyd hrC
    · exact hiso 0 (.inl rfl) hN.isSimpleClosedCurve_fst sO d0 dO hN.crossOnce_zero xO
        (by rwa [zero_add]) (by rwa [zero_add]) hxc hsC

end FurtherProofs.DInvariant.Canon.StandardSurface

end
