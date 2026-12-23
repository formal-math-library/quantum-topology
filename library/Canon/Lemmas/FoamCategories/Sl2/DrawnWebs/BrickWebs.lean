/-
The brick web of a word is a web between two sequences of labels.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.WordWebs
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.BoundedBricks
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.StraightWebs

/-!
# Brick webs of words are webs between sequences of labels

Every web drawn with straight segments between two sequences of labels is a 1-morphism, up to a
homeomorphism of the plane: `FoamCat.Sl2.ThickSegments.IsWebBetween.exists_hom`. Conversely the
brick web of a 1-morphism is such a web.

* `FoamCat.Sl2.hasEnds_brickSegments`: the uprights of a brick web.
* `FoamCat.Sl2.isWebBetween_brickSegments`: **the brick web of a word is a web** between two
  sequences of labels.
-/

open Set Filter Topology GlFoam.Brick PresentedBicategory

namespace FoamCat.Sl2

open AllWebs

variable {m : ℕ} {ℓ ℓ₁ : Labels m}

namespace ThickSegments

variable {S : ThickSegments} {A : Set ℝ}

/-- Uprights are known by their points, and by the labels and directions of the segments. -/
theorem IsEmbedded.hasEnds (hS : S.IsEmbedded) (hA : A.OrdConnected)
    (h₁ : ∀ z : ℝ × ℝ, z.2 ∈ A → ∀ s : Fin m, ℓ s ≠ 0 → z.1 = s + 1 → z ∈ S.support)
    (h₂ : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ≤ v → (S.point e u).2 ∈ A →
      (S.point e v).2 ∈ A → (S.point e v).2 ≤ (S.point e u).2 ∧ ∃ s : Fin m, ℓ s ≠ 0 ∧
        (ℓ s : ℕ) = S.thickness e ∧ (S.point e u).1 = s + 1 ∧ (S.point e v).1 = s + 1) :
    S.HasEnds ℓ A := by
  intro k p q
  constructor
  · have key {p q : ℝ × ℝ} (h : S.Runs k {z | z.2 ∈ A} p q) : p.2 ∈ A ∧ q.2 ∈ A ∧ q.2 ≤ p.2 ∧
        ∃ s : Fin m, ℓ s ≠ 0 ∧ (ℓ s : ℕ) = k ∧ p.1 = s + 1 ∧ q.1 = s + 1 := by
      obtain ⟨e, u, v, rfl, h0, huv, h1, rfl, rfl, hU⟩ := h
      have hu := hU u ⟨le_rfl, huv⟩
      have hv := hU v ⟨huv, le_rfl⟩
      exact ⟨hu, hv, h₂ e u ⟨h0, huv.trans h1⟩ v ⟨h0.trans huv, h1⟩ huv hu hv⟩
    intro h
    induction h with
    | single h => exact key h
    | tail _ h ih =>
      obtain ⟨hp, -, hqp, s, hs, hk, hp₁, hq₁⟩ := ih
      obtain ⟨-, hr, hrq, _, -, -, hq₂, hr₁⟩ := key h
      exact ⟨hp, hr, hrq.trans hqp, s, hs, hk, hp₁, hr₁.trans (hq₂.symm.trans hq₁)⟩
  rintro ⟨hp, hq, hqp, s, hs, rfl, hp₁, hq₁⟩
  -- the label of a segment through a point of the upright
  have hlab {e : S.Index} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hA : (S.point e u).2 ∈ A)
      (h : (S.point e u).1 = s + 1) : S.thickness e = ℓ s := by
    obtain ⟨-, s', -, h', h₃, -⟩ := h₂ e u hu u hu le_rfl hA hA
    rw [← h', Fin.ext (by exact_mod_cast add_right_cancel (h.symm.trans h₃) : (s : ℕ) = s')]
  rcases hqp.eq_or_lt with h | h
  · obtain rfl : q = p := Prod.ext (hq₁.trans hp₁.symm) h
    obtain ⟨e, he⟩ := mem_iUnion.1 (h₁ q hq s hs hq₁)
    obtain ⟨u, hu, rfl⟩ := mem_carrier.1 he
    exact .single ⟨e, u, u, hlab hu hq hq₁, hu.1, le_rfl, hu.2, rfl, rfl,
      fun w hw => by rwa [le_antisymm hw.2 hw.1]⟩
  have hγ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (AffineMap.lineMap p q u).2 ∈ A := by
    rw [AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring']
    exact hA.out hq hp ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
  have hγ₁ (u : ℝ) : (AffineMap.lineMap p q u).1 = s + 1 := by
    rw [AffineMap.fst_lineMap, hp₁, hq₁, AffineMap.lineMap_same_apply]
  have hk (f : S.Index) (σ : Bool) (c d : ℝ) (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1)
      (hf : S.Follows (AffineMap.lineMap p q) f σ c d) : S.thickness f = ℓ s ∧ σ = true := by
    obtain ⟨τ, _, hτ, hσ⟩ := hf
    have hc' : c ∈ Icc c d := ⟨le_rfl, hcd.le⟩
    have hd' : d ∈ Icc c d := ⟨hcd.le, le_rfl⟩
    obtain ⟨h₃, h₄⟩ := hτ c hc'
    obtain ⟨h₅, h₆⟩ := hτ d hd'
    have hcA := hγ c ⟨hc, hcd.le.trans hd⟩
    have hdA := hγ d ⟨hc.trans hcd.le, hd⟩
    rw [← h₄] at hcA
    rw [← h₆] at hdA
    refine ⟨hlab h₃ hcA (h₄ ▸ hγ₁ c), ?_⟩
    cases σ
    · have := (h₂ f _ h₅ _ h₃ ((show StrictAntiOn τ _ from hσ) hc' hd' hcd).le hdA hcA).1
      rw [h₄, h₆, AffineMap.snd_lineMap, AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring',
        AffineMap.lineMap_apply_ring'] at this
      nlinarith
    · rfl
  have := hS.leads AffineMap.lineMap_continuous.continuousOn
    (AffineMap.lineMap_injective ℝ fun h' => h.ne (congrArg Prod.snd h').symm).injOn
    (fun u hu => h₁ _ (hγ u hu) s hs (hγ₁ u)) hk le_rfl zero_le_one le_rfl
  rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at this
  exact Relation.TransGen.mono (fun _ _ h => h.mono (by
    rintro _ ⟨u, hu, rfl⟩
    exact hγ u hu)) _ _ this

end ThickSegments

variable {W : ℤ × ℤ → ℤ}

/-- Two or three segments of a brick web meet at every end. -/
theorem ncard_brickSegments_eq {z : ℝ × ℝ}
    (hz : z ∈ range (brickSegments W).tail ∪ range (brickSegments W).head) :
    {e | (brickSegments W).tail e = z ∨ (brickSegments W).head e = z}.ncard = 2 ∨
      {e | (brickSegments W).tail e = z ∨ (brickSegments W).head e = z}.ncard = 3 := by
  obtain ⟨c, rfl⟩ : ∃ c, z = point c := by
    obtain ⟨e, rfl⟩ | ⟨e, rfl⟩ := hz
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  obtain ⟨s, w, -, hs, -, h₁, h₂⟩ := exists_heights W c
  have hval : Function.Injective fun e : (brickSegments W).Index => e.1 := Subtype.val_injective
  have h₃ : (fun e : (brickSegments W).Index => e.1) '' {e | (brickSegments W).tail e = point c ∨
      (brickSegments W).head e = point c} = s '' {k | w k ≠ w (k + 1)} := by
    refine (image_union ..).trans ((congrArg₂ _ h₁ h₂).trans ((image_union ..).symm.trans ?_))
    exact congrArg _ (by ext k; simp)
  rw [← ncard_image_of_injective _ hval, h₃, ncard_image_of_injective _ hs]
  have h₄ : ∃ k, w k ≠ w (k + 1) := by
    obtain ⟨e, he⟩ | ⟨e, he⟩ := hz
    · obtain ⟨k, hk, -⟩ := h₃.subset ⟨e, .inl he, rfl⟩
      exact ⟨k, hk⟩
    · obtain ⟨k, hk, -⟩ := h₃.subset ⟨e, .inr he, rfl⟩
      exact ⟨k, hk⟩
  rw [ncard_eq_toFinset_card', toFinset_ofPred, Finset.card_filter, Fin.sum_univ_three]
  rw [Fin.exists_fin_succ, Fin.exists_fin_two] at h₄
  change w 0 ≠ w 1 ∨ w 1 ≠ w 2 ∨ w 2 ≠ w 0 at h₄
  change ite (w 0 ≠ w 1) 1 0 + ite (w 1 ≠ w 2) 1 0 + ite (w 2 ≠ w 0) 1 0 = 2 ∨
    ite (w 0 ≠ w 1) 1 0 + ite (w 1 ≠ w 2) 1 0 + ite (w 2 ≠ w 0) 1 0 = 3
  split_ifs <;> omega

/-- What comes in at a point of a brick web goes out. -/
theorem finsum_thickness_brickSegments (W : ℤ × ℤ → ℤ) (z : ℝ × ℝ) :
    ∑ᶠ e ∈ {e | (brickSegments W).head e = z}, (brickSegments W).thickness e =
      ∑ᶠ e ∈ {e | (brickSegments W).tail e = z}, (brickSegments W).thickness e := by
  by_cases hz : ∃ c, z = point c
  · obtain ⟨c, rfl⟩ := hz
    obtain ⟨s, w, -, hs, hw, h₁, h₂⟩ := exists_heights W c
    have key (A : Set (brickSegments W).Index) (K : Set (Fin 3)) [DecidablePred (· ∈ K)]
        (h : (fun e : (brickSegments W).Index => e.1) '' A = s '' K) :
        ∑ᶠ e ∈ A, (brickSegments W).thickness e =
          ∑ k, if k ∈ K then (w (k + 1) - w k).natAbs else 0 := by
      refine (finsum_mem_image (g := fun e : (brickSegments W).Index => e.1)
        (f := fun t => (W (leftBrick t) - W (rightBrick t)).natAbs)
        Subtype.val_injective.injOn).symm.trans ?_
      rw [h, finsum_mem_image hs.injOn, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun k _ => by rw [finsum_eq_if, hw]
    rw [key _ _ h₂, key _ _ h₁, Fin.sum_univ_three, Fin.sum_univ_three]
    change ite (w 1 < w 0) (w 1 - w 0).natAbs 0 + ite (w 2 < w 1) (w 2 - w 1).natAbs 0 +
      ite (w 0 < w 2) (w 0 - w 2).natAbs 0 = ite (w 0 < w 1) (w 1 - w 0).natAbs 0 +
        ite (w 1 < w 2) (w 2 - w 1).natAbs 0 + ite (w 2 < w 0) (w 0 - w 2).natAbs 0
    split_ifs <;> omega
  · have h₁ : {e | (brickSegments W).head e = z} = ∅ :=
      eq_empty_of_forall_notMem fun e he => hz ⟨_, he.symm⟩
    have h₂ : {e | (brickSegments W).tail e = z} = ∅ :=
      eq_empty_of_forall_notMem fun e he => hz ⟨_, he.symm⟩
    rw [h₁, h₂]

/-- **The ends of a brick web.** Where the heights are those of a sequence of labels there are the
uprights of the sequence. -/
theorem hasEnds_brickSegments {A : Set ℝ} (hA : A.OrdConnected) {M : ℝ} (hM : m ≤ M)
    (hb : ∀ z ∈ (brickSegments W).support, |z.1| ≤ M)
    (h : ∀ p : ℤ × ℤ, |(p.1 : ℝ)| ≤ M + 1 → ∀ y ∈ A, |y - (p.1 + 2 * p.2)| ≤ 1 →
      W p = labelLevel ℓ p.1) : (brickSegments W).HasEnds ℓ A := by
  -- the heights on both sides of a segment
  have hW (t : Segment) (z : ℝ × ℝ) (hz : z ∈ segment ℝ (point (start t)) (point (finish t)))
      (hzA : z.2 ∈ A) (hzM : |z.1| ≤ M) : W (leftBrick t) = labelLevel ℓ (leftBrick t).1 ∧
        W (rightBrick t) = labelLevel ℓ (rightBrick t).1 := by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := mem_segment_bounds hz
    obtain ⟨h₅, h₆⟩ := abs_le.1 hzM
    obtain ⟨⟨i, j⟩, k⟩ := t
    constructor <;> refine h _ ?_ _ hzA ?_ <;> refine abs_le.2 ?_ <;> fin_cases k <;>
      simp [start, finish, leftBrick, rightBrick] at h₁ h₂ h₃ h₄ ⊢ <;> constructor <;> linarith
  have hstep (s : Fin m) (i : ℤ) (hi : i - 1 = (s : ℕ)) :
      labelLevel ℓ i = labelLevel ℓ (i - 1) + (ℓ s : ℕ) := by
    have := labelLevel_succ ℓ s
    rwa [← hi, sub_add_cancel] at this
  -- the segments of the uprights
  have key (e : (brickSegments W).Index) (h₁ : W (leftBrick e.1) = labelLevel ℓ (leftBrick e.1).1)
      (h₂ : W (rightBrick e.1) = labelLevel ℓ (rightBrick e.1).1) :
      ∃ s : Fin m, ℓ s ≠ 0 ∧ (ℓ s : ℕ) = (brickSegments W).thickness e ∧
        ((brickSegments W).tail e).1 = s + 1 ∧ ((brickSegments W).head e).1 = s + 1 ∧
        ((brickSegments W).head e).2 ≤ ((brickSegments W).tail e).2 := by
    obtain ⟨t, ht⟩ := e
    change W (leftBrick t) = labelLevel ℓ (leftBrick t).1 at h₁
    change W (rightBrick t) = labelLevel ℓ (rightBrick t).1 at h₂
    have hne : (leftBrick t).1 ≠ (rightBrick t).1 := fun h => ht (by rw [h₁, h₂, h])
    obtain ⟨h₃, h₄, h₅, h₆⟩ : (leftBrick t).1 = (rightBrick t).1 - 1 ∧
        (start t).1 = (rightBrick t).1 ∧ (finish t).1 = (rightBrick t).1 ∧
        (start t).2 ≤ (finish t).2 := by
      obtain ⟨⟨i, j⟩, k⟩ := t
      fin_cases k <;> simp [leftBrick, rightBrick, start, finish] at hne ⊢
    rw [h₃] at h₁
    rcases upright_cases m ((rightBrick t).1 - 1) with ⟨s, hs⟩ | hs
    · have h₇ := hstep s _ hs
      have hlt : ¬W (rightBrick t) < W (leftBrick t) := by omega
      have h₈ : ((rightBrick t).1 : ℝ) = s + 1 := by exact_mod_cast (by omega)
      refine ⟨s, fun h => ht ?_, ?_, ?_, ?_, ?_⟩
      · rw [h₁, h₂, h₇, h]
        simp
      · change _ = (W (leftBrick t) - W (rightBrick t)).natAbs
        omega
      all_goals
        simp only [brickSegments, if_neg hlt, point]
      · rw [h₅, h₈]
      · rw [h₄, h₈]
      · exact_mod_cast h₆
    · have := labelLevel_succ_of_notMem ℓ hs
      rw [sub_add_cancel] at this
      exact absurd (h₁.trans (this.symm.trans h₂.symm)) ht
  refine (isEmbedded_brickSegments W).hasEnds hA (fun z hz s hs hzs => ?_)
    fun e u hu v hv huv huA hvA => ?_
  · have hs' : (s : ℝ) + 1 ≤ M := le_trans (by exact_mod_cast s.2) hM
    have hzM : |z.1| ≤ M := by rwa [hzs, abs_of_nonneg (by positivity)]
    obtain ⟨t, ht, h₁, h₂⟩ : ∃ t : Segment, z ∈ segment ℝ (point (start t)) (point (finish t)) ∧
        (leftBrick t).1 = (s : ℕ) ∧ (rightBrick t).1 = (s : ℕ) + 1 := by
      have hy (y : ℤ) (hy : ⌊z.2⌋ = y) :
          z ∈ segment ℝ (point ((s : ℕ) + 1, y)) (point ((s : ℕ) + 1, y + 1)) := by
        subst hy
        have := mem_segment_right (x := (s : ℕ) + 1) (p := z)
          (a := ⌊z.2⌋) (b := ⌊z.2⌋ + 1) (by linarith)
        simpa [point] using this.2 ⟨hzs, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
      obtain ⟨j, hj | hj⟩ := exists_eq_middle_or_corner ((s : ℕ) + 1) ⌊z.2⌋
      · exact ⟨(((s : ℕ) + 1, j), 2), hy _ hj, add_sub_cancel_right _ _, rfl⟩
      · refine ⟨(((s : ℕ) + 1, j), 1), ?_, add_sub_cancel_right _ _, rfl⟩
        simpa [start, finish] using hy _ hj
    obtain ⟨h₃, h₄⟩ := hW t z ht hz hzM
    refine mem_iUnion.2 ⟨⟨t, ?_⟩, ?_⟩
    · rw [h₃, h₄, h₁, h₂, labelLevel_succ]
      have : (ℓ s : ℕ) ≠ 0 := fun h => hs (Fin.ext h)
      omega
    · exact (carrier_brickSegments _).superset ht
  · have hz : (brickSegments W).point e u ∈ (brickSegments W).carrier e :=
      ThickSegments.mem_carrier.2 ⟨u, hu, rfl⟩
    have hzM := hb _ (mem_iUnion.2 ⟨e, hz⟩)
    rw [carrier_brickSegments] at hz
    obtain ⟨h₁, h₂⟩ := hW e.1 _ hz huA hzM
    obtain ⟨s, h₃, h₄, h₅, h₆, h₇⟩ := key e h₁ h₂
    have h₈ (w : ℝ) : ((brickSegments W).point e w).1 = s + 1 := by
      rw [ThickSegments.point, AffineMap.fst_lineMap, h₅, h₆, AffineMap.lineMap_same_apply]
    refine ⟨?_, s, h₃, h₄, h₈ u, h₈ v⟩
    rw [ThickSegments.point, ThickSegments.point, AffineMap.snd_lineMap, AffineMap.snd_lineMap,
      AffineMap.lineMap_apply_ring', AffineMap.lineMap_apply_ring']
    nlinarith

/-- **The brick web of a word is a web** drawn with straight segments between two sequences of
labels. -/
theorem isWebBetween_brickSegments {u : List Row}
    (hu : wordAct Row.act u (some (labelLevel ℓ)) = some (labelLevel ℓ₁)) :
    (brickSegments (height (labelLevel ℓ) u)).IsWebBetween ℓ ℓ₁ where
  isEmbedded := isEmbedded_brickSegments _
  thickness_eq e := by
    have hlab (ℓ : Labels m) (i : ℤ) : (labelLevel ℓ i - labelLevel ℓ (i - 1)).natAbs ≤ 2 := by
      have := labelLevel_succ_le ℓ (i - 1)
      rw [sub_add_cancel] at this
      omega
    have h₁ := isPlaneWeb_height hu (hlab ℓ) (hlab ℓ₁) e.1
    have h₂ := e.2
    change Int.natAbs _ = 1 ∨ Int.natAbs _ = 2
    omega
  degree _ := ncard_brickSegments_eq
  flow := finsum_thickness_brickSegments _
  bounded := exists_forall_abs_fst_le ℓ u
  above := by
    obtain ⟨M, hM⟩ := exists_forall_abs_fst_le ℓ u
    refine ⟨max M m + 2 * u.length + 3, hasEnds_brickSegments ordConnected_Ici (le_max_right M m)
      (fun z hz => (hM z hz).trans (le_max_left M m)) fun p hp y hy hpy => ?_⟩
    refine height_of_length_le _ _ ?_
    have h₁ := abs_le.1 hp
    have h₂ := abs_le.1 hpy
    have h₃ := mem_Ici.1 hy
    have : (u.length : ℝ) ≤ p.2 := by linarith
    exact_mod_cast this
  below := by
    obtain ⟨M, hM⟩ := exists_forall_abs_fst_le ℓ u
    refine ⟨-(max M m + 2), hasEnds_brickSegments ordConnected_Iic (le_max_right M m)
      (fun z hz => (hM z hz).trans (le_max_left M m)) fun p hp y hy hpy => ?_⟩
    refine (height_of_nonpos _ _ _ ?_).trans (eq_of_wordAct_eq hu _).symm
    have h₁ := abs_le.1 hp
    have h₂ := abs_le.1 hpy
    have h₃ := mem_Iic.1 hy
    have : (p.2 : ℝ) ≤ 0 := by linarith
    exact_mod_cast this

end FoamCat.Sl2
