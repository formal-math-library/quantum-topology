/-
The class of the nested cups in a tube.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.CupTangle
import Canon.Lemmas.FurtherTheorems.SLnInjective.NestedCups
import Canon.Lemmas.Tangle.MorseWordStandard
import Canon.Lemmas.Tangle.Ribbon.WordClassBlackboard

/-!
# The class of the nested cups in a tube

The diagram of the nested cups has one minimum for each strand, and the strands on one side of the
middle have the same direction.  So its word is that of nested cups.

## Main results

* `FurtherTheorems.SLnInjective.wordClass_map_cupSlab`: the class of the word of nested cups.
* `FurtherTheorems.SLnInjective.exists_isMorseWord_cupTangle`: the word of the framed tangle.
* `FurtherTheorems.SLnInjective.exists_nestedCups`: the class and the picture of the framed tangle.
-/

open scoped Manifold ContDiff
open Set Skein WebPicture TangleB Autonomous.WordCat CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherTheorems.SLnInjective

/-! ### The word of nested cups -/

/-- The slab of a cup beside `k` strands on both sides. -/
def cupSlab (s : Bool) (k : ℕ) : Slab RibbonCat.sig :=
  ⟨List.replicate k s, .cup s, List.replicate k (!s)⟩

/-- A word of cups beside strands of one direction on each side is determined by its length. -/
theorem eq_map_cupSlab_of_isPath (s : Bool) : ∀ (W : List (Slab RibbonCat.sig)) (k : ℕ)
    {Y : List Bool}, (∀ t ∈ W, ∃ p q, t = ⟨List.replicate p s, .cup s, List.replicate q (!s)⟩) →
      IsPath (List.replicate k s ++ List.replicate k (!s)) W Y →
        W = (List.range' k W.length).map (cupSlab s)
  | [], _, _, _, _ => rfl
  | t :: W, k, Y, hW, h => by
    obtain ⟨p, q, rfl⟩ := hW t List.mem_cons_self
    obtain ⟨h1, h2⟩ := h
    have hp := congrArg (List.count s) h1
    have hq := congrArg (List.count (!s)) h1
    simp [Slab.src, Gen.dom, List.count_replicate] at hp hq
    obtain rfl : k = p := hp
    obtain rfl : k = q := hq
    have h3 : Slab.tgt (S := RibbonCat.sig) ⟨List.replicate k s, .cup s, List.replicate k (!s)⟩ =
        List.replicate (k + 1) s ++ List.replicate (k + 1) (!s) := by
      rw [List.replicate_succ' (a := s), List.replicate_succ (a := !s), List.append_assoc]
      rfl
    rw [h3] at h2
    rw [List.length_cons, List.range'_succ, List.map_cons, ← eq_map_cupSlab_of_isPath s W (k + 1)
      (fun t ht => hW t (List.mem_cons_of_mem _ ht)) h2]
    rfl

/-- Nested cups are one cup with the other ones inside it. -/
theorem map_cupSlab_succ (s : Bool) (n : ℕ) : (List.range (n + 1)).map (cupSlab s) =
    cupSlab s 0 :: (((List.range n).map (cupSlab s)).map (Slab.addRight [!s])).map
      (Slab.addLeft [s]) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun k _ => ?_)
  show (⟨_, _, _⟩ : Slab RibbonCat.sig) = ⟨[s] ++ _, _, _ ++ [!s]⟩
  rw [List.replicate_succ, List.replicate_succ' (a := !s)]
  rfl

/-- The word of nested cups is a path. -/
theorem isPath_map_cupSlab (s : Bool) : ∀ n : ℕ, IsPath (S := RibbonCat.sig) []
    ((List.range n).map (cupSlab s)) (List.replicate n s ++ List.replicate n (!s))
  | 0 => rfl
  | n + 1 => by
    have h := ((isPath_map_cupSlab s n).addRight [!s]).addLeft [s]
    rw [map_cupSlab_succ, List.replicate_succ, List.replicate_succ' (a := !s), ← List.append_assoc]
    exact ⟨rfl, h⟩

/-- The word of nested cups has their class. -/
theorem wordClass_map_cupSlab (s : Bool) : ∀ n : ℕ,
    FramedHom.stacking.wordClass _ (isPath_map_cupSlab s n) = nestedCups s n
  | 0 => rfl
  | n + 1 => by
    set P := FramedHom.stacking.model
    have h1 := ((isPath_map_cupSlab s n).addRight [!s]).addLeft [s]
    have h2 : P.path _ h1 = P.tensor (P.id [s]) (P.tensor (nestedCups s n) (P.id [!s])) := by
      rw [P.path_addLeft [s] ((isPath_map_cupSlab s n).addRight [!s]),
        P.path_addRight [!s] (isPath_map_cupSlab s n)]
      exact congrArg (fun f => P.tensor (P.id [s]) (P.tensor f (P.id [!s])))
        (wordClass_map_cupSlab s n)
    have h3 : HEq (P.slab (cupSlab s 0)) (FramedHom.cup s) := by
      refine (heq_of_eq (P.id_nil_tensor _)).trans (P.tensor_id_nil _)
    have h4 : HEq (nestedCups s (n + 1)) (P.comp (FramedHom.cup s)
        (P.tensor (P.id [s]) (P.tensor (nestedCups s n) (P.id [!s])))) :=
      (heq_of_eq (Category.assoc _ _ _).symm).trans (comp_eqToHom_heq _ _)
    refine eq_of_heq (HEq.trans ?_ h4.symm)
    refine (P.path_heq (map_cupSlab_succ s n) rfl ?_ _ ⟨rfl, h1⟩).trans
      ((P.path_cons_heq _ _ _).trans (P.comp_heq rfl rfl rfl h3 (heq_of_eq h2)))
    rw [List.replicate_succ, List.replicate_succ' (a := !s), ← List.append_assoc]
    rfl

variable {n : ℕ}

/-! ### The word of the framed tangle -/

/-- The second derivative of the height of a cup at its minimum is positive. -/
theorem iteratedDeriv_two_height_cupArc (b : Bool) (i : Fin n) :
    0 < iteratedDeriv 2 (fun t => (cupArc b i t).2.2) (1 / 2) := by
  set u := cupRadius n i
  have h0 : 0 < deriv tubeSide 0 := SLnCounit.deriv_bendSide_pos (by norm_num)
  have h1 : deriv (fun t => (cupArc b i t).2.2) = fun t => (fun s => (tubeSide s +
      s * deriv tubeSide s + 2 * u * tubeSide s * deriv tubeSide s) / 4) (4 * t - 2) := by
    funext t
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_cupArc b i t))
    refine h.deriv.trans ?_
    rw [(hasDerivAt_cupCurve _ _ _).deriv]
    show 4 * ((_ : ℝ) / 16) = _ / 4
    ring
  have h2 : HasDerivAt (deriv tubeSide) (deriv (deriv tubeSide) 0) 0 :=
    ((contDiff_infty_iff_deriv.1 contDiff_tubeSide).2.differentiable (by simp) 0).hasDerivAt
  have h3 : HasDerivAt (fun s => (tubeSide s + s * deriv tubeSide s +
      2 * u * tubeSide s * deriv tubeSide s) / 4)
      ((2 * deriv tubeSide 0 + 2 * u * deriv tubeSide 0 ^ 2) / 4) (4 * (1 / 2) - 2) := by
    rw [show (4 : ℝ) * (1 / 2) - 2 = 0 by norm_num]
    have h := hasDerivAt_tubeSide 0
    refine (((h.add ((hasDerivAt_id 0).mul h2)).add ((h.const_mul (2 * u)).mul h2)).div_const
      4).congr_deriv ?_
    simp [tubeSide_sign.1]
    ring
  have h4 : HasDerivAt (fun t : ℝ => 4 * t - 2) 4 (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 4).sub_const 2
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  refine lt_of_lt_of_eq ?_ (h3.comp (h := fun t : ℝ => 4 * t - 2) (1 / 2) h4).deriv.symm
  have := cupRadius_pos i
  positivity

/-- An arc is horizontal only at its minimum. -/
theorem height_deriv_cupArc (b : Bool) (i : Fin n) (t : ℝ) :
    (t < 1 / 2 → (deriv (cupArc b i) t).2.2 < 0) ∧
      (1 / 2 < t → 0 < (deriv (cupArc b i) t).2.2) := by
  rw [(hasDerivAt_cupArc b i t).deriv]
  have key := fun h => mul_height_cupCurve_pos (dirSign b) (cupRadius_pos i) (t := 4 * t - 2) h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := neg_of_mul_pos_right (key (by linarith)) (by linarith)
    show 4 * (deriv (cupCurve (dirSign b) (cupRadius n i)) (4 * t - 2)).2.2 < 0
    linarith
  · have h1 := pos_of_mul_pos_right (key (by linarith)) (by linarith)
    show 0 < 4 * (deriv (cupCurve (dirSign b) (cupRadius n i)) (4 * t - 2)).2.2
    linarith

/-- The direction of the cups on the two sides of the middle of the tube. -/
theorem cupArc_side (b : Bool) (i : Fin n) (t : ℝ) :
    ((cupArc b i t).1 = 2 ↔ t = 1 / 2) ∧
      ((cupArc b i t).1 < 2 → decide ((deriv (cupArc b i) t).2.2 < 0) = !b) ∧
      (2 < (cupArc b i t).1 → decide ((deriv (cupArc b i) t).2.2 < 0) = b) := by
  have hu := cupRadius_pos i
  obtain ⟨h1, h2⟩ := height_deriv_cupArc b i t
  have e : (cupArc b i t).1 = 2 - dirSign b * (cupRadius n i * tubeSide (4 * t - 2)) := by
    rw [← mul_assoc]
    rfl
  rw [e]
  have hd := dirSign_ne_zero b
  rcases lt_trichotomy t (1 / 2) with h | rfl | h
  · have h3 := mul_neg_of_pos_of_neg hu (tubeSide_sign.2.2 (4 * t - 2) (by linarith))
    rw [decide_eq_true (h1 h)]
    refine ⟨iff_of_false (fun h' => mul_ne_zero hd h3.ne (by linarith)) h.ne, ?_, ?_⟩ <;>
      cases b <;> simp [dirSign] <;> linarith
  · simp [show (4 : ℝ) * 2⁻¹ - 2 = 0 by norm_num, tubeSide_sign.1]
  · have h3 := mul_pos hu (tubeSide_sign.2.1 (4 * t - 2) (by linarith))
    rw [decide_eq_false (h2 h).not_gt]
    refine ⟨iff_of_false (fun h' => mul_ne_zero hd h3.ne' (by linarith)) h.ne', ?_, ?_⟩ <;>
      cases b <;> simp [dirSign] <;> linarith

/-- **The word of the nested cups** consists of one cup for each strand, beside strands of one
direction on each side. -/
theorem exists_isMorseWord_cupTangle (b : Bool) : ∃ W : List (Slab RibbonCat.sig),
    (cupTangle n b).toTangleB.IsMorseWord W ∧ W.length = n ∧ ∀ s ∈ W, ∃ p q,
      s = ⟨List.replicate p (!b), .cup (!b), List.replicate q b⟩ := by
  set T := (cupTangle n b).toTangleB with hT
  have hjets : ∀ j ∈ T.jets, ∃ i : Fin n, ∃ t ∈ Icc (0 : ℝ) 1,
      j = (cupArc b i t, deriv (cupArc b i) t) := by
    rintro j (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
    · exact ⟨i, t, ht, rfl⟩
    · exact k.elim0
  have hmid : ∀ i : Fin n, cupArc b i (1 / 2) = (2, 0, 1 / 2 - cupRadius n i / 16) := fun i => by
    rw [cupArc, show (4 : ℝ) * (1 / 2) - 2 = 0 by norm_num, cupCurve, tubeSide_sign.1]
    norm_num
    ring
  have halone : ∀ j ∈ T.jets, ∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1 :=
    fun j hj j' hj' hp => by
      obtain ⟨i, t, -, rfl⟩ := hjets j hj
      obtain ⟨i', t', -, rfl⟩ := hjets j' hj'
      exact eq_of_proj_eq_of_depth_eq hp rfl
  have hregular : ∀ j ∈ T.jets, (j.1.1 ≠ 2 ∨ ∀ k : Fin n, j.1.2.2 ≠ 1 / 2 - cupRadius n k / 16) →
      j.2.2.2 ≠ 0 := by
    rintro j hj hor
    obtain ⟨i, t, -, rfl⟩ := hjets j hj
    have ht : t ≠ 1 / 2 := by
      rintro rfl
      rw [hmid] at hor
      exact hor.elim (fun h => h rfl) fun h => h i rfl
    exact (lt_or_gt_of_ne ht).elim (fun h => ((height_deriv_cupArc b i t).1 h).ne)
      fun h => ((height_deriv_cupArc b i t).2 h).ne'
  have hfin : ∀ z, {j | j ∈ T.jets ∧ j.1.2.2 = z}.Finite := fun z => by
    refine T.finite_jets_height_eq_of_nondegenerate fun κ t _ _ e0 => ?_
    rcases κ with i | j
    · change (deriv (cupArc b i) t).2.2 = 0 at e0
      obtain rfl : t = 1 / 2 := by
        by_contra ht
        exact (lt_or_gt_of_ne ht).elim (fun h => ((height_deriv_cupArc b i t).1 h).ne e0)
          fun h => ((height_deriv_cupArc b i t).2 h).ne' e0
      exact (iteratedDeriv_two_height_cupArc b i).ne'
    · exact j.elim0
  -- the strands beside a cup
  have hsides : ∀ (x₀ x₁ z : ℝ) (l : List Bool), T.IsStrandWord x₀ x₁ z l →
      (x₁ ≤ 2 → l = List.replicate l.length (!b)) ∧ (2 ≤ x₀ → l = List.replicate l.length b) := by
    rintro x₀ x₁ z _ ⟨js, hm, -, -, rfl⟩
    have key : ∀ j ∈ js, ∃ i t, j = (cupArc b i t, deriv (cupArc b i) t) := fun j hj => by
      obtain ⟨i, t, -, h⟩ := hjets j ((hm j).1 hj).1
      exact ⟨i, t, h⟩
    refine ⟨fun h => List.eq_replicate_of_mem fun c hc => ?_,
      fun h => List.eq_replicate_of_mem fun c hc => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
      have hx := ((hm j).1 hj).2.2.2
      obtain ⟨i, t, rfl⟩ := key j hj
      exact (cupArc_side b i t).2.1 (hx.trans_le h)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
      have hx := ((hm j).1 hj).2.2.1
      obtain ⟨i, t, rfl⟩ := key j hj
      exact (cupArc_side b i t).2.2 (h.trans_lt hx)
  -- the layers
  have hlayer : ∀ k : Fin n, ∃ s : Slab RibbonCat.sig, (∃ p q,
      s = ⟨List.replicate p (!b), .cup (!b), List.replicate q b⟩) ∧
        T.IsLayerAt 0 T.width (1 / 2 - cupRadius n k / 16) s := by
    intro k
    have hturn : T.IsTurn (2, 1 / 2 - cupRadius n k / 16) false (!b) := by
      have hd : deriv (cupArc b k) (1 / 2) =
          (-dirSign b * (4 * (cupRadius n k * deriv tubeSide 0)), 0, 0) := by
        rw [(hasDerivAt_cupArc b k _).deriv, (hasDerivAt_cupCurve _ _ _).deriv,
          show (4 : ℝ) * (1 / 2) - 2 = 0 by norm_num, tubeSide_sign.1]
        ext <;> simp
        ring
      have h0 : 0 < 4 * (cupRadius n k * deriv tubeSide 0) := mul_pos (by norm_num)
        (mul_pos (cupRadius_pos k) (SLnCounit.deriv_bendSide_pos (by norm_num)))
      refine ⟨Sum.inl k, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, fun j hj hp => ?_⟩
      · exact congrArg proj (hmid k)
      · exact congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hd
      · exact iteratedDeriv_two_height_cupArc b k
      · change (deriv (cupArc b k) (1 / 2)).1 ≠ 0
        rw [hd]
        exact mul_ne_zero (neg_ne_zero.2 (dirSign_ne_zero b)) h0.ne'
      · change (!b) = true ↔ 0 < (deriv (cupArc b k) (1 / 2)).1
        rw [hd]
        cases b
        · exact iff_of_true rfl (by simpa [dirSign] using h0)
        · exact iff_of_false Bool.false_ne_true (by simpa [dirSign] using h0.le)
      · obtain ⟨i, t, -, rfl⟩ := hjets j hj
        have hx : (cupArc b i t).1 = 2 := congrArg Prod.fst hp
        obtain rfl := (cupArc_side b i t).1.1 hx
        have hz : (cupArc b i (1 / 2)).2.2 = 1 / 2 - cupRadius n k / 16 := congrArg Prod.snd hp
        rw [hmid] at hz
        obtain rfl : i = k := (strictMono_cupRadius n).injective (by
          have : (1 : ℝ) / 2 - cupRadius n i / 16 = 1 / 2 - cupRadius n k / 16 := hz
          linarith)
        rfl
    obtain ⟨L, hL⟩ := T.exists_isStrandWord_of_alone (x₀ := 0) (x₁ := 2) (hfin _)
      fun j hj => ⟨hregular j hj.1 (Or.inl hj.2.2.2.ne), halone j hj.1⟩
    obtain ⟨R, hR⟩ := T.exists_isStrandWord_of_alone (x₀ := 2) (x₁ := T.width) (hfin _)
      fun j hj => ⟨hregular j hj.1 (Or.inl hj.2.2.1.ne'), halone j hj.1⟩
    refine ⟨⟨L, .cup (!b), R⟩, ⟨L.length, R.length, ?_⟩, T.isClearLevel_zero_width _, 2, two_pos,
      show (2 : ℝ) < 4 by norm_num, hturn, hL, hR⟩
    rw [← (hsides _ _ _ _ hL).1 le_rfl, ← (hsides _ _ _ _ hR).2 le_rfl]
  choose sl hsl hlay using hlayer
  refine ⟨(List.finRange n).reverse.map sl,
    ⟨(List.finRange n).reverse.map fun k => 1 / 2 - cupRadius n k / 16,
      (List.finRange n).reverse.map fun k => [sl k], ?_, ?_, ?_, ?_, ?_⟩, by simp, ?_⟩
  · rw [List.pairwise_map, List.pairwise_reverse]
    exact (List.pairwise_lt_finRange _).imp fun hij => by
      linarith [strictMono_cupRadius n hij]
  · intro z hz'
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz'
    have hk := cupRadius_mem k
    exact ⟨by linarith [hk.2], show _ < (5 / 8 : ℝ) by linarith [hk.1]⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun k _ => Or.inl ⟨by simp, sl k, hlay k, rfl⟩
  · rw [List.flatten_eq_flatMap, List.flatMap_map, List.map_eq_flatMap]
    rfl
  · intro z _ hz'
    refine ⟨T.exists_isLevelWord_of_alone fun j hj hjz =>
      ⟨hregular j hj (Or.inr fun k hk => hz' ?_), halone j hj⟩, by simp⟩
    exact List.mem_map.2 ⟨k, List.mem_reverse.2 (List.mem_finRange k), hk.symm.trans hjz⟩
  · intro s hs
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hs
    exact hsl k

/-- **Nested cups in a tube**: the part of the parallel strands below `5/8` is the picture of a
framed tangle in the class of nested cups. -/
theorem exists_nestedCups (b : Bool) : ∃ (a c : ℕ) (N : FramedTangleB a c), N.width = 4 ∧
    N.height = 5 / 8 ∧ IsPlain N ∧ FT.IsMember (nestedCups (!b) n) N ∧
      tanglePicture N = tangentPairMap (J' := 𝓡 3) (fun q => q - !₂[0, 2, 0]) ''
        (tangentPairMap (J' := 𝓡 3) (tubeMap b) ''
          (⋃ i, framedPoints (spaceCurve fun t => !₂[t, strandPos n i, 0]) univ) ∩
            pairsOver {q | q 0 ≤ 5 / 8}) := by
  refine ⟨n, 0, cupTangle n b, rfl, rfl, isPlain_cupTangle b, ?_, tanglePicture_cupTangle b⟩
  have hbot : (cupTangle n b).botWord = [] := by
    refine faceWord_eq_map _ false (L := []) (fun e => ?_) List.Pairwise.nil
    have h : (cupTangle n b).IsTopEnd e := by
      obtain ⟨i, c⟩ := e
      cases c
      · show (cupArc b i 0).2.2 = 5 / 8
        rw [(cupArc_ends b i).1 0 (by norm_num)]
        norm_num
      · show (cupArc b i 1).2.2 = 5 / 8
        rw [(cupArc_ends b i).2 1 (by norm_num)]
        norm_num
    simp [h]
  obtain ⟨W, hW, hl, hs⟩ := exists_isMorseWord_cupTangle (n := n) b
  have hp := hW.isPath
  rw [hbot] at hp
  have h1 := eq_map_cupSlab_of_isPath (!b) W 0 (by rwa [Bool.not_not]) hp
  rw [hl, ← List.range_eq_range'] at h1
  subst h1
  have h := FramedHom.stacking.isClassOf_wordClass_of_botWord_eq _ (cupTangle n b)
    (isBlackboard_cupTangle b) (isPlain_cupTangle b).vertical hW (isPath_map_cupSlab (!b) n) hbot
  rwa [wordClass_map_cupSlab] at h

end FurtherTheorems.SLnInjective
