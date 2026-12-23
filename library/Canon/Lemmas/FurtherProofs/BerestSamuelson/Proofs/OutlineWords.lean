/-
The two outlines between the caps agree modulo the meridian.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.LinearClass
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.OutlineSlide
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.TwoCuffs
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.WordSpan

/-!
# The two outlines between the caps agree modulo the meridian

Before any twists the outlines with the top edge over the feet `x = -1` and over the feet `x = 1`
have the same cuffed class modulo the image of `x - A - A⁻¹`, where `x` adds a meridian, beside
every link of the two regions off the caps. For the part above the top edges may be taken to be a
word, that is cuffs and loops round two feet; a cuff acts on both cuffed classes as the factor
`A + A⁻¹`, and beside loops alone the top edge slides over the sheet.

## Main results

* `Canon.PlatModel.exists_cuffedClass_cuff`: a cuff beside an outline.
* `Canon.PlatModel.exists_cuffedClass_sub`: the two outlines.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

variable {R : Type*} [CommRing R] {K : Canon.Knot} {f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}
  {S : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))} {m n k : ℕ}

/-! ### A cuff beside an outline -/

/-- The cuffs of a word are above the top edges. -/
theorem sin_inv_lt_mul_sin {φ ρ : ℝ} (hφ : φ ∈ Icc (1 / 2) 1) (hρ : ρ ∈ Icc (0 : ℝ) (1 / 50))
    (t : ℝ) : sin (1 / 32) < (1 + ρ * cos t) * sin φ := by
  have h1 := mul_le_sin (x := φ) (by linarith [hφ.1]) (by linarith [hφ.2, pi_gt_three])
  rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at h1
  have h2 : 1 / 4 < sin φ := by nlinarith [hφ.1, pi_pos, pi_lt_four]
  have h3 : -(1 / 50) ≤ ρ * cos t := by nlinarith [neg_one_le_cos t, hρ.1, hρ.2]
  nlinarith [sin_le (x := 1 / 32) (by norm_num)]

/-- The outline with the top edge over the feet `x = -1` is below the height of that edge. -/
theorem proj_two_le_of_mem_outline {v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hv : v ∈ outline f g (topAngle true)) : v.proj 2 ≤ sin (1 / 32) := by
  rw [outline_eq] at hv
  obtain ⟨t, rfl⟩ := hv
  obtain ⟨h1, h2⟩ := rectangleAngle_mem (topAngle_mem true |>.2.trans (by linarith)) t
  refine (outlinePoint_apply_two _ t).trans_le ?_
  rw [← sin_pi_sub]
  change π - 1 / 32 ≤ _ at h1
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three]) (by linarith [pi_gt_three])
    (by linarith)

/-- **A cuff beside an outline** acts on the cuffed class as the factor `A + A⁻¹` modulo the
meridian. -/
theorem exists_cuffedClass_cuff (A : Rˣ) (hf : IsFootFixing f) (hg : IsFootFixing g)
    (hK : K.1.image = platSet (quarterTurn.trans f))
    {x : Module.End R (SkeinModule K.complementOrientation R A)}
    (hx : ∀ L U, K.IsMeridianExtension L U →
      x (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U)
    (hS : IsLinkIn (lowerRegion ∪ upperRegion) S) {y₀ φ : ℝ} (hy : y₀ ^ 2 = 1)
    (hφ : φ ∈ Icc (1 / 2) 1) (hS' : IsLinkIn (lowerRegion ∪ upperRegion) (S ∪ cuff y₀ φ (1 / 50)))
    (hd : ∀ ρ ∈ Icc (0 : ℝ) (1 / 50), IsOffCircle y₀ S (φ, ρ)) (c : Bool) :
    ∃ y, x y - ((A : R) + (↑A⁻¹ : R)) • y = cuffedClass K A f g c (S ∪ cuff y₀ φ (1 / 50)) -
      ((A : R) + (↑A⁻¹ : R)) • cuffedClass K A f g c S := by
  cases c
  · -- the cuff slides down and meets the base cuff
    have hb : ∀ {T}, IsLinkIn (lowerRegion ∪ upperRegion) T →
        spaceClass K R A (outline f g (topAngle false) ∪ baseCuff ∪ T) =
          spaceClass K R A (outline f g (topAngle false) ∪ cuff y₀ (π + 1 / 16) (1 / 100) ∪ T) := by
      intro T hT
      rcases sq_eq_one_iff.1 hy with rfl | rfl
      · exact spaceClass_baseCuff_eq A hf hg hK false hT
      · rfl
    have h3 := spaceClass_union_cuff_eq A hf hg hK hS hy hφ hd
    have h4 := spaceClass_two_cuffs A hf hg hK hx hS hy hφ hd
    rw [← hb hS] at h3 h4
    rw [← hb hS'] at h4
    refine ⟨x (spaceClass K R A (outline f g (topAngle false) ∪ S)) +
      ((A : R) + (↑A⁻¹ : R)) • spaceClass K R A (outline f g (topAngle false) ∪ S) -
      ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) •
        spaceClass K R A (outline f g (topAngle false) ∪ baseCuff ∪ S), ?_⟩
    have h1 : (A : R) * (↑A⁻¹ : R) = 1 := by simp
    simp only [cuffedClass, h3, map_sub, map_add, map_smul]
    generalize spaceClass K R A (outline f g (topAngle false) ∪ S) = a at *
    generalize spaceClass K R A (outline f g (topAngle false) ∪ baseCuff ∪ S) = b at *
    linear_combination (norm := module)
      h4 + h1 • (((A : R) + (↑A⁻¹ : R)) • b + ((A : R) + (↑A⁻¹ : R)) ^ 2 • a)
  · -- the cuff is a meridian
    have key : ∀ {T}, IsLinkIn (K.1.image ∪ (lowerRegion ∪ upperRegion))ᶜ T →
        (∀ v ∈ T, v.proj 2 ≤ sin (1 / 32)) →
        spaceClass K R A (T ∪ (S ∪ cuff y₀ φ (1 / 50))) = x (spaceClass K R A (T ∪ S)) := by
      intro T hT hle
      rw [← union_assoc]
      refine (apply_spaceClass_eq_union_cuff A hf hK hx ((hT.union hS
        (disjoint_left.2 fun q h h' => h (.inr h'))).mono (union_subset (fun q h h' => h (.inl h'))
          fun q h h' => disjoint_left.1 (disjoint_platSet hf.image_quarterTurn_trans) (hK ▸ h') h))
        hy ⟨by linarith [hφ.1], by linarith [hφ.2, pi_gt_three]⟩ (by norm_num) ?_).symm
      rintro σ hσ t v (hv | hv) e
      · have h := hle v hv
        rw [e] at h
        exact absurd h (not_le.2 (sin_inv_lt_mul_sin hφ hσ t))
      · exact hd σ hσ t v hv e
    obtain ⟨h₁, h₂⟩ := isLinkIn_outline hf hg hK true
    refine ⟨cuffedClass K A f g true S, congrArg (· - _) ?_⟩
    rw [cuffedClass, cuffedClass, map_sub, map_smul,
      key h₁ fun v hv => proj_two_le_of_mem_outline hv, key h₂]
    rintro v (hv | ⟨t, rfl⟩)
    · exact proj_two_le_of_mem_outline hv
    · exact (baseCuffPoint_apply_two t).2.le.trans sin_inv_pos.le

/-! ### Words -/

/-- A word is off the discs of the next cuffs. -/
theorem isOffCircle_wordSet {y₀ ρ : ℝ} {i : ℕ} (h : y₀ = -1 ∧ i = m ∨ y₀ = 1 ∧ i = n)
    (hρ : ρ ∈ Icc (0 : ℝ) (1 / 50)) : IsOffCircle y₀ (wordSet m n k) (1 / 2 + 1 / (i + 2), ρ) := by
  rcases hρ.1.eq_or_lt with rfl | h0
  · exact isOffCircle_of_isLinkIn ((isLinkIn_wordSet m n k).mono subset_union_right)
      (by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num) (by norm_num)
  · intro t v hv e
    have h' : y₀ = -1 ∧ (1 / 2 + 1 / (i + 2) : ℝ) ≤ 1 / 2 + 1 / (m + 2) ∨
        y₀ = 1 ∧ (1 / 2 + 1 / (i + 2) : ℝ) ≤ 1 / 2 + 1 / (n + 2) := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    refine ringPoint_ne hv (by positivity) ⟨h0, by linarith [hρ.2]⟩ h' (t / (2 * π))
      (e.trans (congrArg straighten ?_))
    rw [ringPoint, mul_div_cancel₀ t two_pi_pos.ne']
    ext j
    fin_cases j <;> simp [axialPoint] <;> ring

/-- The loops of a word are off the sheet. -/
theorem proj_ne_of_mem_feetLoops {v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hv : v ∈ wordSet 0 0 k) {φ y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    v.proj ≠ straighten (axialPoint φ 1 y) := by
  obtain ⟨_, _, _, h, -⟩ | ⟨j, u, -, h⟩ := exists_proj_eq hv
  · simp at h
  rw [h]
  intro e
  have h0 : 1 + 8 / 5 * cos (2 * π * u) = verticalStretch (1 * sin φ) * (1 * cos φ) :=
    congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) e
  have h1 : 8 / 5 * sin (2 * π * u) = y := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) e
  have h2 : (1 / 8 + 1 / (16 * (j + 1)) : ℝ) = 1 * sin φ :=
    congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) e
  have h6 := feetHeight_mem j
  rw [h2] at h6
  have h8 := verticalStretch_sq (z := 1 * sin φ) (abs_le.2 ⟨by linarith [h6.1], by linarith [h6.2]⟩)
  have h10 := sin_sq_add_cos_sq (2 * π * u)
  have h11 : (1 + 8 / 5 * cos (2 * π * u)) ^ 2 = 1 := by
    rw [h0]
    linear_combination h8 + verticalStretch (1 * sin φ) ^ 2 * sin_sq_add_cos_sq φ
  have h12 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  rw [← h1] at h12
  have h13 : cos (2 * π * u) * (16 / 5 + 64 / 25 * cos (2 * π * u)) = 0 := by linarith
  rcases mul_eq_zero.1 h13 with h | h
  · rw [h] at h10
    nlinarith
  · nlinarith [neg_one_le_cos (2 * π * u)]

theorem wordSet_succ_left (m n k : ℕ) :
    wordSet (m + 1) n k = wordSet m n k ∪ cuff (-1) (1 / 2 + 1 / (m + 2)) (1 / 50) := by
  simp only [wordSet, Finset.range_add_one, Finset.set_biUnion_insert]
  ac_rfl

theorem wordSet_succ_right (m n k : ℕ) :
    wordSet m (n + 1) k = wordSet m n k ∪ cuff 1 (1 / 2 + 1 / (n + 2)) (1 / 50) := by
  simp only [wordSet, Finset.range_add_one, Finset.set_biUnion_insert]
  ac_rfl

theorem sub_eq_of_cuff {V : Type*} [AddCommGroup V] [Module R V] (x : Module.End R V) (k : R)
    {a a' b b' u v w : V} (h : x v - k • v = a' - k • a) (h' : x w - k • w = b' - k • b)
    (h'' : x u - k • u = a - b) : ∃ y, x y - k • y = a' - b' := by
  refine ⟨k • u + v - w, ?_⟩
  simp only [map_sub, map_add, map_smul]
  linear_combination (norm := module) k • h'' + h - h'

/-- **Words beside an outline.** -/
theorem exists_cuffedClass_wordSet (A : Rˣ) (hf : IsFootFixing f)
    (hK : K.1.image = platSet (quarterTurn.trans f))
    {x : Module.End R (SkeinModule K.complementOrientation R A)}
    (hx : ∀ L U, K.IsMeridianExtension L U →
      x (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U)
    (hS : IsLinkIn lowerRegion S) (m n k : ℕ) :
    ∃ y, x y - ((A : R) + (↑A⁻¹ : R)) • y =
      cuffedClass K A f (Diffeomorph.refl _ _ _) true (S ∪ wordSet m n k) -
        cuffedClass K A f (Diffeomorph.refl _ _ _) false (S ∪ wordSet m n k) := by
  have hw (m n k) : IsLinkIn (lowerRegion ∪ upperRegion) (S ∪ wordSet m n k) :=
    hS.union (isLinkIn_wordSet m n k) disjoint_lowerRegion_upperRegion
  have hlow {φ r y : ℝ} (h : sin (1 / 32) ≤ r * sin φ) :
      ∀ v ∈ S, v.proj ≠ straighten (axialPoint φ r y) := fun v hv e => by
    have h1 := (hS.proj_mem hv).2.1
    rw [e] at h1
    exact h1.not_ge h
  have hstep {m n i : ℕ} {y₀ : ℝ} (h : y₀ = -1 ∧ i = m ∨ y₀ = 1 ∧ i = n)
      (hT : IsLinkIn (lowerRegion ∪ upperRegion)
        (S ∪ (wordSet m n k ∪ cuff y₀ (1 / 2 + 1 / (i + 2)) (1 / 50))))
      (ih : ∃ y, x y - ((A : R) + (↑A⁻¹ : R)) • y =
        cuffedClass K A f (Diffeomorph.refl _ _ _) true (S ∪ wordSet m n k) -
          cuffedClass K A f (Diffeomorph.refl _ _ _) false (S ∪ wordSet m n k)) :
      ∃ y, x y - ((A : R) + (↑A⁻¹ : R)) • y =
        cuffedClass K A f (Diffeomorph.refl _ _ _) true
            (S ∪ (wordSet m n k ∪ cuff y₀ (1 / 2 + 1 / (i + 2)) (1 / 50))) -
          cuffedClass K A f (Diffeomorph.refl _ _ _) false
            (S ∪ (wordSet m n k ∪ cuff y₀ (1 / 2 + 1 / (i + 2)) (1 / 50))) := by
    have hi := Ioc_subset_Icc_self (cuffAngle_mem i)
    have key := exists_cuffedClass_cuff A hf isFootFixing_refl hK hx (hw m n k) (y₀ := y₀)
      (by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num) hi (by rwa [union_assoc])
      fun ρ hρ t v hv => hv.elim (hlow (sin_inv_lt_mul_sin hi hρ t).le v)
        (isOffCircle_wordSet h hρ t v)
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := key true
    obtain ⟨w, hw⟩ := key false
    rw [← union_assoc]
    exact sub_eq_of_cuff x _ hv hw hu
  induction m with
  | succ m ih =>
    rw [wordSet_succ_left]
    exact hstep (.inl ⟨rfl, rfl⟩) (wordSet_succ_left m n k ▸ hw (m + 1) n k) ih
  | zero =>
  induction n with
  | succ n ih =>
    rw [wordSet_succ_right]
    exact hstep (.inr ⟨rfl, rfl⟩) (wordSet_succ_right 0 n k ▸ hw 0 (n + 1) k) ih
  | zero =>
    refine ⟨0, ?_⟩
    rw [cuffedClass_eq A hf hK (hw 0 0 k), sub_self, map_zero, smul_zero, sub_zero]
    rintro φ hφ y hy v (hv | hv)
    · refine hlow ?_ v hv
      rw [one_mul]
      rcases le_total φ (π / 2) with h | h
      · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three]) h hφ.1
      · rw [← sin_pi_sub φ]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three]) (by linarith)
          (by linarith [hφ.2])
    · exact proj_ne_of_mem_feetLoops hv hy

/-- **The two outlines between the caps.** -/
theorem exists_cuffedClass_sub (A : Rˣ) (hf : IsFootFixing f)
    (hK : K.1.image = platSet (quarterTurn.trans f))
    {x : Module.End R (SkeinModule K.complementOrientation R A)}
    (hx : ∀ L U, K.IsMeridianExtension L U →
      x (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U)
    (hS : IsLinkIn (lowerRegion ∪ upperRegion) S) :
    ∃ y, x y - ((A : R) + (↑A⁻¹ : R)) • y =
      cuffedClass K A f (Diffeomorph.refl _ _ _) true S -
        cuffedClass K A f (Diffeomorph.refl _ _ _) false S := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hS.exists_union isOpen_lowerRegion isOpen_upperRegion
    disjoint_lowerRegion_upperRegion
  have hq := hf.image_quarterTurn_trans
  have hlin {T : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
      (hT : IsLinkIn (K.1.image ∪ (lowerRegion ∪ upperRegion))ᶜ T) :
      ∃ Φ : SkeinModule upperOrientation R A →ₗ[R] SkeinModule K.complementOrientation R A,
        ∀ V : FramedLink (𝓡 3) upperHandlebody,
          (∀ p ∈ V.image, (p : EuclideanSpace ℝ (Fin 3)) ∈ upperRegion) →
          Φ (SkeinModule.mk _ R A V) = spaceClass K R A
            (T ∪ (U ∪ tangentMap (𝓡 3) (𝓡 3) Subtype.val '' V.support)) := by
    have h : IsLinkIn (K.1.image ∪ upperRegion)ᶜ (T ∪ U) := by
      refine (hT.union hU (disjoint_left.2 fun q h h' => h (.inr (.inl h')))).mono ?_
      rintro q (h | h) (h' | h')
      · exact h (.inl h')
      · exact h (.inr (.inr h'))
      · exact disjoint_left.1 (disjoint_platSet hq) (hK ▸ h') (.inl h)
      · exact disjoint_left.1 disjoint_lowerRegion_upperRegion h h'
    obtain ⟨Φ, hΦ⟩ := exists_linear_spaceClass A hq hK h
    exact ⟨Φ, fun V hV => by rw [hΦ V hV, union_assoc]⟩
  have hc (c) : ∃ Φ : SkeinModule upperOrientation R A →ₗ[R]
      SkeinModule K.complementOrientation R A, ∀ V : FramedLink (𝓡 3) upperHandlebody,
        (∀ p ∈ V.image, (p : EuclideanSpace ℝ (Fin 3)) ∈ upperRegion) →
        Φ (SkeinModule.mk _ R A V) = cuffedClass K A f (Diffeomorph.refl _ _ _) c
          (U ∪ tangentMap (𝓡 3) (𝓡 3) Subtype.val '' V.support) := by
    obtain ⟨h₁, h₂⟩ := isLinkIn_outline hf isFootFixing_refl hK c
    obtain ⟨Φ₁, hΦ₁⟩ := hlin h₁
    obtain ⟨Φ₂, hΦ₂⟩ := hlin h₂
    exact ⟨((A : R) ^ 3 + (↑A⁻¹ : R) ^ 3) • Φ₁ - Φ₂, fun V hV => by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, hΦ₁ V hV, hΦ₂ V hV, cuffedClass]⟩
  obtain ⟨Φ, hΦ⟩ := hc true
  obtain ⟨Ψ, hΨ⟩ := hc false
  have key (v) : ∃ y, x y - ((A : R) + (↑A⁻¹ : R)) • y = Φ v - Ψ v := by
    have hv : v ∈ Submodule.span R {v | ∃ (m n k : ℕ) (V : FramedLink (𝓡 3) upperHandlebody),
        tangentMap (𝓡 3) (𝓡 3) Subtype.val '' V.support = wordSet m n k ∧
          v = SkeinModule.mk upperOrientation R A V} := by
      rw [span_wordSet]
      trivial
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨m, n, k, V, hV, rfl⟩ := hv
      have hV' : ∀ p ∈ V.image, (p : EuclideanSpace ℝ (Fin 3)) ∈ upperRegion := by
        rintro _ ⟨u, hu, rfl⟩
        exact (isLinkIn_wordSet m n k).proj_mem (hV ▸ mem_image_of_mem _ hu)
      rw [hΦ V hV', hΨ V hV', hV]
      exact exists_cuffedClass_wordSet A hf hK hx hU m n k
    | zero => exact ⟨0, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨y, hy⟩ := hv
      obtain ⟨z, hz⟩ := hw
      refine ⟨y + z, ?_⟩
      rw [map_add, map_add, map_add, add_sub_add_comm, ← hy, ← hz, smul_add, add_sub_add_comm]
    | smul a v _ hv =>
      obtain ⟨y, hy⟩ := hv
      exact ⟨a • y, by rw [map_smul, map_smul, map_smul, ← smul_sub, ← hy, smul_sub, smul_comm]⟩
  obtain ⟨V, rfl⟩ := (hZ.mono (subset_union_right.trans
    lowerRegion_union_upperRegion_subset)).exists_opens
  have hV : ∀ p ∈ V.image, (p : EuclideanSpace ℝ (Fin 3)) ∈ upperRegion := by
    rintro _ ⟨u, hu, rfl⟩
    exact hZ.proj_mem (mem_image_of_mem _ hu)
  rw [← hΦ V hV, ← hΨ V hV]
  exact key _

end Canon.PlatModel

end
