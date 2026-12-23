/-
Kirby tangles side by side are unique up to isotopy.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Strands
import Canon.Lemmas.StatementNotions.Manifold.InverseFamily

/-!
# Uniqueness of horizontal juxtapositions

The horizontal juxtaposition of two Kirby tangles in the cube depends on a change of the first
coordinate.  Up to isotopy it does not.

## Main results

* `Kirby.CubeTangle.isIsotopic_of_xShearMap`: horizontal shears of the cube.
* `Kirby.CubeTangle.IsBeside.isIsotopic`: two juxtapositions of the same Kirby tangles.
-/

open Function Set TangleB TangleB.Curve
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {X Y X₁ Y₁ X₂ Y₂ : Finset ℝ} {K K' : CubeTangle X Y}

/-- **Horizontal shears** of the cube that are the identity near the bottom and the top carry a
Kirby tangle to an isotopic one. -/
theorem isIsotopic_of_xShearMap {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h0 : ∀ z, χ (0, z) = 0 ∧ χ (1, z) = 1)
    (hpos : ∀ z, ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (fun x => χ (x, z)) x) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x, ∀ z ∉ Icc δ (1 - δ), χ (x, z) = x) (hu : K'.undotted = xShearMap χ '' K.undotted)
    (hd : K'.disks = (xShearMap χ '' ·) '' K.disks) : K.IsIsotopic K' := by
  let g : ℝ → ℝ × ℝ → ℝ := fun s p => p.1 + s * (χ p - p.1)
  have hg : ContDiff ℝ ∞ (uncurry g) :=
    contDiff_snd.fst.add (contDiff_fst.mul ((hχ.comp contDiff_snd).sub contDiff_snd.fst))
  have hgs : ∀ s, ContDiff ℝ ∞ (g s) := fun s => hg.comp (contDiff_const.prodMk contDiff_id)
  have hg1 : g 1 = χ := by
    ext1 p
    simp [g]
  have hline : ∀ z, ContDiff ℝ ∞ fun x : ℝ => χ (x, z) := fun z =>
    hχ.comp (contDiff_id.prodMk contDiff_const)
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, ∀ x ∈ Icc (0 : ℝ) 1,
      0 < deriv (fun x => g s (x, z)) x := by
    intro s hs z x hx
    have h1 := ((hline z).differentiable (by simp) x).hasDerivAt
    have h2 := (hasDerivAt_id x).add ((h1.sub (hasDerivAt_id x)).const_mul s)
    rw [show deriv (fun x => g s (x, z)) x = _ from h2.deriv]
    exact (convex_Ioi (0 : ℝ)).add_smul_sub_mem (mem_Ioi.2 one_pos) (hpos z x hx) hs
  have hmono : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, StrictMonoOn (fun x => g s (x, z)) (Icc 0 1) :=
    fun s hs z => strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((hgs s).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun x hx => hderiv s hs z x (interior_subset hx)
  refine isIsotopic_of_family (f := fun s => xShearMap (g s)) ?_
    (fun p => by simp [g, xShearMap]) hδ (fun s p hp => by simp [g, xShearMap, h _ _ hp])
    (fun s hs p hp q hq e => ?_) (fun s hs p hp => ?_) (fun s hs p hp => ?_) (hg1 ▸ hu) (hg1 ▸ hd)
    fun p _ => ⟨1, one_pos, by rw [hg1, fderiv_xShearMap hχ, xShearVec_zero_neg_one_zero, one_smul]⟩
  · exact (hg.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.snd))).prodMk
      (contDiff_snd.snd.fst.prodMk contDiff_snd.snd.snd)
  · simp only [xShearMap, Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    rw [e3] at e1
    exact Prod.ext ((hmono s hs _).injOn hp.1 hq.1 e1) (Prod.ext e2 e3)
  · have hi : Injective (fderiv ℝ (xShearMap (g s)) p) :=
      (injective_iff_map_eq_zero _).2 fun v hv => by
        rw [fderiv_xShearMap (hgs s)] at hv
        simp only [xShearVec, Prod.mk_eq_zero] at hv
        obtain ⟨e1, e2, e3⟩ := hv
        rw [e3, fderiv_apply_fst_zero (hgs s), mul_eq_zero] at e1
        exact Prod.ext (e1.resolve_right (hderiv s hs _ _ hp.1).ne') (Prod.ext e2 e3)
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    have h7 := hmono s hs p.2.2 (left_mem_Icc.2 zero_le_one) ⟨h1.le, h2.le⟩ h1
    have h8 := hmono s hs p.2.2 ⟨h1.le, h2.le⟩ (right_mem_Icc.2 zero_le_one) h2
    simp only [g, (h0 _).1, (h0 _).2, sub_self, mul_zero, add_zero] at h7 h8
    exact ⟨h7, h8, h3, h4, h5, h6⟩

/-- Near the bottom and near the top a Kirby tangle in the cube consists of vertical strands over
its ends. -/
theorem exists_forall_mem_undotted_iff_mem (K : CubeTangle X Y) :
    ∃ ε > 0, ∀ z ∈ Icc (0 : ℝ) 1, z ∉ Icc ε (1 - ε) → ∀ x y,
      (x, y, z) ∈ K.undotted ↔ x ∈ (if z < 1 / 2 then X else Y) ∧ y = 0 := by
  obtain ⟨ε, hε, h0⟩ := K.isSeam_zero.1
  obtain ⟨ε', hε', h1⟩ := K.isSeam_one.1
  have key : ∀ {x y z : ℝ}, z = 0 ∨ z = 1 → (x, y, z) ∈ K.undotted → y = 0 := fun {x y z} hz h => by
    have h' := K.toKirbyTangle.mem_openBox_or_mem_endLines h
    rw [K.width_eq, K.height_eq] at h'
    rcases h' with ⟨-, -, -, -, h2, h3⟩ | ⟨-, -, h2, -⟩
    · rcases hz with rfl | rfl
      exacts [(lt_irrefl _ h2).elim, (lt_irrefl _ h3).elim]
    · exact h2
  refine ⟨min (1 / 2) (min ε ε'), by positivity, fun z hz hz' x y => ?_⟩
  have hz' : z < min (1 / 2) (min ε ε') ∨ 1 - min (1 / 2) (min ε ε') < z := by
    rw [← not_le, ← not_le, ← not_and_or]
    exact hz'
  rcases hz' with hz' | hz'
  · obtain ⟨h2, h3⟩ := lt_min_iff.1 hz'
    rw [if_pos h2, h0 z hz (by rw [sub_zero, abs_of_nonneg hz.1]; exact (lt_min_iff.1 h3).1),
      K.mem_source_iff]
    refine ⟨fun h => ?_, ?_⟩
    · obtain rfl := key (Or.inl rfl) h
      exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact h
  · have h2 := (min_le_left (1 / 2) (min ε ε'))
    have h3 := (min_le_right (1 / 2) (min ε ε')).trans (min_le_right ε ε')
    rw [if_neg (by linarith), h1 z hz (by rw [abs_sub_comm, abs_of_nonneg] <;> linarith [hz.2]),
      K.mem_target_iff]
    refine ⟨fun h => ?_, ?_⟩
    · obtain rfl := key (Or.inr rfl) h
      exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact h

/-- The disks of a Kirby tangle in the cube keep away from the bottom and the top. -/
theorem exists_forall_mem_Icc_of_mem_disks (K : CubeTangle X Y) :
    ∃ ε > 0, ∀ Δ ∈ K.disks, ∀ p ∈ Δ, p.2.2 ∈ Icc ε (1 - ε) := by
  obtain ⟨ε, hε, -, h⟩ := K.isSeam_zero.exists_forall
  obtain ⟨ε', hε', -, h'⟩ := K.isSeam_one.exists_forall
  refine ⟨min ε ε', lt_min hε hε', fun Δ hΔ p hp => ?_⟩
  obtain ⟨h1, h2⟩ := (subset_openBox_of_mem_disks hΔ hp).2.2.2.2
  have h3 := h Δ hΔ p hp
  have h4 := h' Δ hΔ p hp
  rw [sub_zero, abs_of_pos h1] at h3
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 h2)] at h4
  exact ⟨(min_le_left _ _).trans h3, by linarith [min_le_right ε ε']⟩

/-- **Horizontal juxtapositions are unique** up to isotopy. -/
theorem IsBeside.isIsotopic {K : CubeTangle X₁ Y₁} {K' : CubeTangle X₂ Y₂} {L L' : CubeTangle X Y}
    (h : K.IsBeside K' L) (h' : K.IsBeside K' L') : L.IsIsotopic L' := by
  obtain ⟨r, hr, hr1, hu, hd⟩ := h
  obtain ⟨r', hr', hr1', hu', hd'⟩ := h'
  -- the two Kirby tangles in a box of width 2
  let V : Set (ℝ × ℝ × ℝ) := K.undotted ∪ (fun q => (q.1 + 1, q.2)) '' K'.undotted
  let 𝒱 : Set (Set (ℝ × ℝ × ℝ)) := K.disks ∪ ((fun q => (q.1 + 1, q.2)) '' ·) '' K'.disks
  let Ψ (r : ℝ → ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (r q.2.2 q.1, q.2)
  have hV : ∀ q ∈ V, q.1 ∈ Icc (0 : ℝ) 2 ∧ q.2.2 ∈ Icc (0 : ℝ) 1 := by
    rintro _ (hq | ⟨q, hq, rfl⟩)
    · have h := K.fst_mem_Ioo hq
      exact ⟨⟨h.1.le, by linarith [h.2]⟩, mem_Icc_of_mem_undotted hq⟩
    · have h := K'.fst_mem_Ioo hq
      exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩,
        show q.2.2 ∈ Icc (0 : ℝ) 1 from mem_Icc_of_mem_undotted hq⟩
  replace hu : L.undotted = Ψ r '' V := by
    rw [hu, image_union, image_image]
  replace hu' : L'.undotted = Ψ r' '' V := by
    rw [hu', image_union, image_image]
  replace hd : L.disks = (Ψ r '' ·) '' 𝒱 := by
    rw [hd, image_union, image_image]
    simp only [image_image]
    rfl
  replace hd' : L'.disks = (Ψ r' '' ·) '' 𝒱 := by
    rw [hd', image_union, image_image]
    simp only [image_image]
    rfl
  -- the margin
  obtain ⟨ε₁, hε₁, h1⟩ := L.exists_forall_mem_undotted_iff_mem
  obtain ⟨ε₂, hε₂, h2⟩ := L'.exists_forall_mem_undotted_iff_mem
  obtain ⟨ε₃, hε₃, h3⟩ := K.exists_forall_mem_Icc_of_mem_disks
  obtain ⟨ε₄, hε₄, h4⟩ := K'.exists_forall_mem_Icc_of_mem_disks
  obtain ⟨ε, ⟨hε, hε'⟩, hε₁', hε₂', hε₃', hε₄'⟩ : ∃ ε : ℝ, (0 < ε ∧ ε ≤ 1) ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧
      ε ≤ ε₃ ∧ ε ≤ ε₄ :=
    ⟨min 1 (min (min ε₁ ε₂) (min ε₃ ε₄)), ⟨by positivity, min_le_left _ _⟩, by simp, by simp,
      by simp, by simp⟩
  have hsub {δ : ℝ} (hδ : ε ≤ δ) : Icc δ (1 - δ) ⊆ Icc ε (1 - ε) :=
    Icc_subset_Icc hδ (by linarith)
  have h𝒱 : ∀ Δ ∈ 𝒱, ∀ q ∈ Δ, q.1 ∈ Icc (0 : ℝ) 2 ∧ q.2.2 ∈ Icc ε (1 - ε) := by
    rintro _ (hΔ | ⟨Δ, hΔ, rfl⟩) q hq
    · have h := subset_openBox_of_mem_disks hΔ hq
      exact ⟨⟨h.1.le, by linarith [h.2.1]⟩, hsub hε₃' (h3 _ hΔ q hq)⟩
    · obtain ⟨q, hq, rfl⟩ := hq
      have h := subset_openBox_of_mem_disks hΔ hq
      exact ⟨⟨by linarith [h.1], by linarith [h.2.1]⟩, hsub hε₄' (h4 _ hΔ q hq)⟩
  -- the change of the first coordinate
  let c : ℝ → ℝ := ramp (ε / 2)
  have hc : ∀ z, c z ∈ Icc (0 : ℝ) 1 := fun z => by
    by_cases hz : z ∈ Icc (0 : ℝ) 1
    · exact ramp_mem _ hz
    rcases not_and_or.1 hz with hz | hz
    · rw [show c z = 0 from ramp_of_le (by positivity) (by linarith) (by linarith)]
      exact left_mem_Icc.2 zero_le_one
    · rw [show c z = 1 from ramp_of_ge (by positivity) (by linarith)]
      exact right_mem_Icc.2 zero_le_one
  have hcz : ∀ z ∈ Icc (ε / 3) (1 - ε / 3), c z = z := fun z hz =>
    ramp_of_mem (by positivity) ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hline {r : ℝ → ℝ → ℝ} (hr : ContDiff ℝ ∞ (uncurry r)) (z : ℝ) : ContDiff ℝ ∞ (r z) :=
    hr.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨w, hw, hw'⟩ := StatementNotions.exists_contDiff_inverse_family (P := ℝ)
    (f := fun q => 2 * r (c q.1) (q.2 + 1) - 1)
    ((contDiff_const.mul (hr.comp (((ramp_contDiff _).comp contDiff_fst).prodMk
      (contDiff_snd.add contDiff_const)))).sub contDiff_const)
    (fun z v hv => by
      have h5 := (((hline hr (c z)).differentiable (by simp) (v + 1)).hasDerivAt.comp_add_const v 1)
      rw [((h5.const_mul 2).sub_const 1).deriv]
      have := (hr1 _ (hc z)).2.2 (v + 1) ⟨by linarith [hv.1], by linarith [hv.2]⟩
      positivity)
    (fun z => by
      have := (hr1 _ (hc z)).1
      simp [this])
    (fun z => by
      have := (hr1 _ (hc z)).2.1
      norm_num [this])
  let G : ℝ × ℝ → ℝ := fun p => r' (c p.2) (w (p.2, 2 * p.1 - 1) + 1)
  have hGr : ∀ z, ∀ v ∈ Icc (0 : ℝ) 2, G (r (c z) v, z) = r' (c z) v := fun z v hv => by
    have h5 := hw' z (v - 1) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    simp only [sub_add_cancel] at h5
    simp only [G, h5, sub_add_cancel]
  have hG : ContDiff ℝ ∞ G := hr'.comp (((ramp_contDiff _).comp contDiff_snd).prodMk
    ((hw.comp (contDiff_snd.prodMk ((contDiff_const.mul contDiff_fst).sub contDiff_const))).add
      contDiff_const))
  have hGline : ∀ z, ContDiff ℝ ∞ fun x => G (x, z) := fun z =>
    hG.comp (contDiff_id.prodMk contDiff_const)
  have hGpos : ∀ z, ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (fun x => G (x, z)) x := by
    intro z x hx
    obtain ⟨h5, h6, h7⟩ := hr1 _ (hc z)
    obtain ⟨v, hv, rfl⟩ : x ∈ r (c z) '' Icc 0 2 :=
      intermediate_value_Icc zero_le_two (hline hr _).continuous.continuousOn (by rwa [h5, h6])
    have h8 := ((hGline z).differentiable (by simp) (r (c z) v)).hasDerivAt.comp v
      ((hline hr (c z)).differentiable (by simp) v).hasDerivAt
    have h9 := ((hline hr' (c z)).differentiable (by simp) v).hasDerivAt
    have h10 := (uniqueDiffOn_Icc zero_lt_two v hv).eq_deriv _ h8.hasDerivWithinAt
      (h9.hasDerivWithinAt.congr (hGr z) (hGr z v hv))
    exact (mul_pos_iff_of_pos_right (h7 v hv)).1 (h10 ▸ (hr1' _ (hc z)).2.2 v hv)
  have hGmono : ∀ z, StrictMonoOn (fun x => G (x, z)) (Icc 0 1) := fun z =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hGline z).continuous.continuousOn
      fun x hx => hGpos z x (interior_subset hx)
  let χ : ℝ × ℝ → ℝ := fun p => p.1 + shelf ε p.2 * (G p - p.1)
  -- it is right between the margins, and there is nothing to do elsewhere
  have hmid : ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 2 → q.2.2 ∈ Icc ε (1 - ε) →
      xShearMap χ (Ψ r q) = Ψ r' q := fun q hq hz => by
    have h5 := hGr q.2.2 q.1 hq
    rw [hcz _ ⟨by linarith [hz.1], by linarith [hz.2]⟩] at h5
    have h6 : shelf ε q.2.2 = 1 := shelf_of_mem hε ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact Prod.ext (by simp [xShearMap, Ψ, χ, h5, h6]) rfl
  have hlevel : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc (0 : ℝ) 1 → p.2.2 ∉ Icc ε (1 - ε) →
      (p ∈ L.undotted ↔ p ∈ L'.undotted) := fun p hp hp' =>
    (h1 _ hp (fun h => hp' (hsub hε₁' h)) _ _).trans (h2 _ hp (fun h => hp' (hsub hε₂' h)) _ _).symm
  have hend : ∀ p ∈ L.undotted, p.2.2 ∉ Icc ε (1 - ε) → xShearMap χ p = p := by
    rintro ⟨x, y, z⟩ hp hz'
    have hz := mem_Icc_of_mem_undotted hp
    refine Prod.ext ?_ rfl
    by_cases h5 : z ∈ Icc (ε / 3) (1 - ε / 3)
    · let S : Finset ℝ := if z < 1 / 2 then X else Y
      have hL : ∀ x y, (x, y, z) ∈ L.undotted ↔ x ∈ S ∧ y = 0 :=
        h1 z hz fun h => hz' (hsub hε₁' h)
      have hL' : ∀ x y, (x, y, z) ∈ L'.undotted ↔ x ∈ S ∧ y = 0 :=
        h2 z hz fun h => hz' (hsub hε₂' h)
      have hm : MapsTo (fun x => G (x, z)) S S := fun x hx => by
        have h6 := (hL x 0).2 ⟨hx, rfl⟩
        rw [hu] at h6
        obtain ⟨⟨v, w, z'⟩, hq, e⟩ := h6
        simp only [Ψ, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have h7 := hGr z' v (hV _ hq).1
        rw [hcz _ h5] at h7
        have h8 : Ψ r' (v, 0, z') ∈ L'.undotted := hu' ▸ mem_image_of_mem _ hq
        beta_reduce
        rw [h7]
        exact ((hL' _ _).1 h8).1
      have hS : StrictMono (hm.restrict _ _ _) := fun a b hab =>
        hGmono z ⟨(L.fst_mem_Ioo ((hL _ 0).2 ⟨a.2, rfl⟩)).1.le,
          (L.fst_mem_Ioo ((hL _ 0).2 ⟨a.2, rfl⟩)).2.le⟩
          ⟨(L.fst_mem_Ioo ((hL _ 0).2 ⟨b.2, rfl⟩)).1.le,
          (L.fst_mem_Ioo ((hL _ 0).2 ⟨b.2, rfl⟩)).2.le⟩ hab
      have h6 : G (x, z) = x := congrArg Subtype.val
        (le_antisymm (hS.apply_le (x := ⟨x, ((hL x y).1 hp).1⟩)) hS.le_apply)
      simp [xShearMap, χ, h6]
    · have h6 : shelf ε z = 0 := by
        rcases not_and_or.1 h5 with h5 | h5
        exacts [shelf_of_le hε (not_le.1 h5).le, shelf_of_ge hε (not_le.1 h5).le]
      simp [xShearMap, χ, h6]
  refine isIsotopic_of_xShearMap (χ := χ) (δ := ε / 3) ?_ (fun z => ?_) (fun z x hx => ?_)
    (by positivity) (fun x z hz => ?_) ?_ ?_
  · exact contDiff_fst.add (((shelf_contDiff ε).comp contDiff_snd).mul (hG.sub contDiff_fst))
  · have h5 := hGr z 0 (left_mem_Icc.2 zero_le_two)
    have h6 := hGr z 2 (right_mem_Icc.2 zero_le_two)
    rw [(hr1 _ (hc z)).1, (hr1' _ (hc z)).1] at h5
    rw [(hr1 _ (hc z)).2.1, (hr1' _ (hc z)).2.1] at h6
    simp [χ, h5, h6]
  · have h5 := ((hGline z).differentiable (by simp) x).hasDerivAt
    have h6 := (hasDerivAt_id x).add ((h5.sub (hasDerivAt_id x)).const_mul (shelf ε z))
    rw [show deriv (fun x => χ (x, z)) x = _ from h6.deriv]
    exact (convex_Ioi (0 : ℝ)).add_smul_sub_mem (mem_Ioi.2 one_pos) (hGpos z x hx)
      ⟨shelf_nonneg ε z, shelf_le_one ε z⟩
  · have h6 : shelf ε z = 0 := by
      rcases not_and_or.1 hz with h5 | h5
      exacts [shelf_of_le hε (not_le.1 h5).le, shelf_of_ge hε (not_le.1 h5).le]
    simp [χ, h6]
  · refine Subset.antisymm (fun p hp => ?_) ?_
    · by_cases hz : p.2.2 ∈ Icc ε (1 - ε)
      · rw [hu'] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        exact ⟨Ψ r q, hu ▸ mem_image_of_mem _ hq, hmid q (hV q hq).1 hz⟩
      · have hp' := (hlevel p (mem_Icc_of_mem_undotted hp) hz).2 hp
        exact ⟨p, hp', hend p hp' hz⟩
    · rintro _ ⟨p, hp, rfl⟩
      by_cases hz : p.2.2 ∈ Icc ε (1 - ε)
      · rw [hu] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        rw [hmid q (hV q hq).1 hz, hu']
        exact mem_image_of_mem _ hq
      · rw [hend p hp hz]
        exact (hlevel p (mem_Icc_of_mem_undotted hp) hz).1 hp
  · rw [hd', hd, image_image]
    exact image_congr fun Δ hΔ => by
      rw [image_image]
      exact image_congr fun q hq => (hmid q (h𝒱 Δ hΔ q hq).1 (h𝒱 Δ hΔ q hq).2).symm

end Kirby.CubeTangle

end
