/-
Isomorphisms over the standard cobordism which lift to determinant one off the hypersurfaces.
-/
import Canon.Lemmas.FurtherProofs.Excision.TwistedSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MovedParts

/-!
# Lifts over the standard cobordism

The complement of the hypersurfaces of the standard cobordism of an excision has two parts: the line
times the complement of closed collars of the tori, and a part of the neck.  Both can be moved into
the complement of the tori for a short time.  So an isomorphism of marked bundles lifts to
determinant one off the hypersurfaces if it does so there.

## Main definitions

* `firstPart`, `neckPart`: the two pieces of the standard cobordism, as open parts.

## Main results

* `FarTopology.Excision.IsCollarPair.exists_push`: the complement of two collared tori is pushed off
  their closed collars.
* `FarTopology.Excision.isCompatible_slices_iff`: lifts off the hypersurfaces.
-/

open scoped Manifold
open Set Topology InstantonWeb FurtherProofs.Orbifold.Official
open GaugeAnalysis.BifoldConnection (isCompatible_mono)

noncomputable section

namespace FarTopology.Excision

variable {X X' : TwistedLink}

/-- In the collars link and curve are the lines over the feet. -/
theorem IsCollarPair.mem_union_iff {F : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → X.Y}
    (hc : IsCollarPair X F c) (k : Fin 2) (θ : Circle × Circle) (s : ℝ) :
    c k (θ, s) ∈ X.link ∪ X.curve ↔ θ ∈ F :=
  (or_iff_right (disjoint_left.1 (hc.1 k).2.2.2.1 ⟨_, rfl⟩)).trans (hc.mem_curve_iff k θ s)

/-- **The complement of two collared tori** is pushed off the closed collars, along the collars. -/
theorem IsCollarPair.exists_push {F : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → X.Y}
    (hc : IsCollarPair X F c) : ∃ f : ℝ × X.Y → X.Y, ContinuousOn f (Icc 0 1 ×ˢ (coreTori c)ᶜ) ∧
      (∀ y, f (0, y) = y) ∧ (∀ y ∉ coreTori c, f (1, y) ∉ ⋃ k, c k '' (univ ×ˢ Icc (-1) 1)) ∧
        MapsTo f (Icc 0 1 ×ˢ ((univ \ (X.link ∪ X.curve)) \ coreTori c))
          ((univ \ (X.link ∪ X.curve)) \ coreTori c) := by
  let C : Fin 2 × TorusLine → X.Y := fun p => c p.1 p.2
  have hC : IsOpenEmbedding C := .of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 fun k => (hc.1 k).1.continuous) hc.injective
    (isOpenMap_prod_of_discrete_left.2 fun k => (hc.1 k).1.isOpenMap)
  -- heights are moved outwards to at least two
  let r : ℝ → ℝ → ℝ := fun u s => s * (1 + u * max 0 (2 / |s| - 1))
  have hr0 (s : ℝ) : r 0 s = s := by simp [r]
  have hr2 (u : ℝ) {s : ℝ} (hs : 2 ≤ |s|) : r u s = s := by
    have : 2 / |s| ≤ 1 := div_le_one_of_le₀ hs (abs_nonneg s)
    simp [r, max_eq_left (sub_nonpos.2 this)]
  let f : ℝ × X.Y → X.Y := fun q =>
    Function.extend C (fun p => C (p.1, (p.2.1, r q.1 p.2.2))) id q.2
  have hf (u : ℝ) (p : Fin 2 × TorusLine) : f (u, C p) = C (p.1, (p.2.1, r u p.2.2)) :=
    hC.injective.extend_apply _ _ _
  have hf' (u : ℝ) {y : X.Y} (hy : y ∉ ⋃ k, c k '' (univ ×ˢ Icc (-2) 2)) : f (u, y) = y := by
    by_cases h : y ∈ range C
    · obtain ⟨p, rfl⟩ := h
      rw [hf, hr2 u (le_of_not_ge fun h =>
        hy (mem_iUnion.2 ⟨p.1, p.2, ⟨trivial, abs_le.1 h⟩, rfl⟩))]
    · exact Function.extend_apply' _ _ _ h
  have hr {u s : ℝ} (hu : 0 ≤ u) (hs : s ≠ 0) : r u s ≠ 0 :=
    mul_ne_zero hs (by positivity)
  have hr1 {s : ℝ} (hs : s ≠ 0) : 2 ≤ |r 1 s| := by
    have h := abs_pos.2 hs
    rw [abs_mul, abs_of_nonneg (a := 1 + _) (by positivity), ← div_le_iff₀' h]
    linarith [le_max_right 0 (2 / |s| - 1)]
  have hp {p : Fin 2 × TorusLine} (h : C p ∉ coreTori c) : p.2.2 ≠ 0 := fun h0 =>
    h (mem_iUnion.2 ⟨p.1, p.2.1, by rw [← h0]⟩)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, y⟩ ⟨-, hy⟩
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : y ∈ range C
    · obtain ⟨p, rfl⟩ := h
      refine (IsOpenEmbedding.id.prodMap hC).continuousAt_iff (x := (u, p)) |>.1 ?_
      have h1 := abs_ne_zero.2 (hp hy)
      refine ContinuousAt.congr (f := fun q : ℝ × (Fin 2 × TorusLine) =>
        C (q.2.1, (q.2.2.1, r q.1 q.2.2.2))) (hC.continuous.continuousAt.comp ?_)
          (.of_forall fun q => (hf q.1 q.2).symm)
      fun_prop (disch := exact h1)
    · refine continuousAt_snd.congr ?_
      have h1 : y ∉ ⋃ k, c k '' (univ ×ˢ Icc (-2) 2) := fun h1 => by
        obtain ⟨k, p, -, rfl⟩ := mem_iUnion.1 h1
        exact h ⟨(k, p), rfl⟩
      filter_upwards [continuousAt_snd.eventually ((hc.isClosed_thick 2).isOpen_compl.mem_nhds h1)]
        with q hq using (hf' q.1 hq).symm
  · intro y
    by_cases h : y ∈ range C
    · obtain ⟨p, rfl⟩ := h
      rw [hf, hr0]
    · exact Function.extend_apply' _ _ _ h
  · intro y hy h1
    obtain ⟨k, q, ⟨-, hq⟩, h2⟩ := mem_iUnion.1 h1
    by_cases h : y ∈ range C
    · obtain ⟨p, rfl⟩ := h
      rw [hf] at h2
      obtain rfl : q = (p.2.1, r 1 p.2.2) := congrArg Prod.snd (hC.injective (a₁ := (k, q)) h2)
      exact absurd (abs_le.2 hq) (by linarith [hr1 (hp hy)])
    · exact h ⟨(k, q), h2.trans (Function.extend_apply' _ _ _ h)⟩
  · rintro ⟨u, y⟩ ⟨hu, hy⟩
    by_cases h : y ∈ range C
    · obtain ⟨p, rfl⟩ := h
      rw [hf]
      exact ⟨⟨trivial, fun h => hy.1.2 ((hc.mem_union_iff _ _ _).2 ((hc.mem_union_iff _ _ _).1 h))⟩,
        hc.notMem_coreTori p.1 p.2.1 (hr hu.1 (hp hy.2))⟩
    · rwa [show f (u, y) = y from Function.extend_apply' _ _ _ h]

variable {D : TorusExcision X X'} (S : D.StandardCobordism)

namespace TorusExcision.StandardCobordism

/-- The first piece of the standard cobordism, as a part of it. -/
def firstPart : OpenPartialHomeomorph (ℝ × X.Y) S.W :=
  have : Nonempty X.Y := ⟨D.collar 0 (1, 0)⟩
  have h : IsOpen ((univ : Set ℝ) ×ˢ D.toriᶜ) := isOpen_univ.prod (isClosed_tori D).isOpen_compl
  OpenPartialHomeomorph.ofContinuousOpenRestrict (S.injOn_body.toPartialEquiv S.body _)
    S.isLocalDiffeomorphOn_body.isLocalHomeomorphOn.continuousOn (fun V hV => by
      rw [domRestrict_eq, image_comp]
      exact S.isOpen_image_body (h.isOpenMap_subtype_val V hV) (Subtype.coe_image_subset _ _)) h

/-- The neck, as a part of the standard cobordism. -/
def neckPart : OpenPartialHomeomorph ((Circle × Circle) × ℂ) S.W :=
  (S.isLocalDiffeomorph_neck.isLocalHomeomorph.isOpenEmbedding_of_injective
    S.injective_neck).toOpenPartialHomeomorph S.neck

variable {t : ℝ} {y : X.Y} {θ : Circle × Circle} {z : ℂ}

/-- Over the first piece surface and curve are the line times link and curve. -/
theorem body_mem_union_iff (hy : y ∉ D.tori) :
    S.body (t, y) ∈ S.surface ∪ S.curve ↔ y ∈ X.link ∪ X.curve :=
  or_congr (body_mem_surface_iff S hy) (S.body_mem_curve_iff t hy)

/-- Over the neck surface and curve are the planes over the feet. -/
theorem neck_mem_union_iff : S.neck (θ, z) ∈ S.surface ∪ S.curve ↔ θ ∈ D.feet := by
  by_cases hz : (z ^ 2).im = 0
  · exact (or_iff_right (neck_notMem_surface S _)).trans (S.neck_mem_curve_iff θ hz)
  · rw [S.neck_eq θ z hz, S.body_mem_union_iff (D.isCollarPair.notMem_coreTori _ θ hz)]
    exact D.isCollarPair.mem_union_iff _ _ _

/-- The complement of the hypersurfaces has two parts: at all times the complement of the closed
collars, and the part of the neck between the hypersurfaces. -/
theorem sdiff_slices_subset : (univ \ (S.surface ∪ S.curve)) \ S.slices ⊆
    S.body '' (univ ×ˢ (((univ \ (X.link ∪ X.curve)) \ D.tori) \
      ⋃ k, D.collar k '' (univ ×ˢ Icc (-1) 1))) ∪
    S.neck '' ((D.feet : Set (Circle × Circle))ᶜ ×ˢ {z | |(z ^ 2).im| < 1}) := by
  rintro w ⟨⟨-, hw⟩, hws⟩
  by_cases h3 : w ∈ range S.neck
  · obtain ⟨⟨θ, z⟩, rfl⟩ := h3
    have hθ : θ ∉ D.feet := fun h => hw (S.neck_mem_union_iff.2 h)
    by_cases hz : |(z ^ 2).im| < 1
    · exact .inr ⟨(θ, z), ⟨hθ, hz⟩, rfl⟩
    · have hz' : (z ^ 2).im ≠ 0 := fun h0 => hz (by rw [h0]; norm_num)
      refine .inl ⟨(_, _), ⟨trivial, ⟨⟨trivial, mt (D.isCollarPair.mem_union_iff _ _ _).1 hθ⟩,
        D.isCollarPair.notMem_coreTori _ θ hz'⟩, fun h4 => hws ?_⟩, (S.neck_eq θ z hz').symm⟩
      obtain ⟨k, q, ⟨-, hq⟩, h5⟩ := mem_iUnion.1 h4
      obtain rfl : q = (θ, (z ^ 2).im) := congrArg Prod.snd
        (D.isCollarPair.injective (a₁ := (k, q)) (a₂ := (_, θ, (z ^ 2).im)) h5)
      have h6 := eq_or_eq_neg_of_abs_eq (le_antisymm (abs_le.2 hq) (not_lt.1 hz))
      rw [S.neck_eq θ z hz']
      exact mem_iUnion.2 ⟨_, (_, _), ⟨trivial, (θ, _), ⟨trivial, h6.symm⟩, rfl⟩, rfl⟩
  · obtain ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := (S.cover ▸ mem_univ w :
      w ∈ S.body '' (univ ×ˢ D.toriᶜ) ∪ range S.neck).resolve_right h3
    refine .inl ⟨(t, y), ⟨trivial, ⟨⟨trivial, fun h => hw ((S.body_mem_union_iff hy).2 h)⟩, hy⟩,
      fun h4 => ?_⟩, rfl⟩
    obtain ⟨k, ⟨θ, s⟩, -, rfl⟩ := mem_iUnion.1 h4
    have hs : s ≠ 0 := fun h0 => hy (mem_iUnion.2 ⟨k, θ, by rw [← h0]⟩)
    obtain ⟨z, hz, hk⟩ := exists_root_side (w := ⟨t, s⟩) hs k
    exact h3 ⟨(θ, z), by rw [S.neck_eq θ z (by rwa [hz]), hz, hk]⟩

/-- The two parts are disjoint. -/
theorem disjoint_parts : Disjoint
    (S.body '' (univ ×ˢ (((univ \ (X.link ∪ X.curve)) \ D.tori) \
      ⋃ k, D.collar k '' (univ ×ˢ Icc (-1) 1))))
    (S.neck '' ((D.feet : Set (Circle × Circle))ᶜ ×ˢ {z | |(z ^ 2).im| < 1})) := by
  rw [disjoint_left]
  rintro _ ⟨⟨t, y⟩, ⟨-, hy, hyB⟩, rfl⟩ ⟨⟨θ, z⟩, ⟨-, hz⟩, e⟩
  have hz' : (z ^ 2).im ≠ 0 := fun h0 => neck_ne_body S h0 hy.2 e
  rw [S.neck_eq θ z hz', body_eq_body_iff S (D.isCollarPair.notMem_coreTori _ θ hz') hy.2] at e
  exact hyB (mem_iUnion.2 ⟨_, _, ⟨trivial, abs_le.1 hz.le⟩, e.2⟩)

end TorusExcision.StandardCobordism

/-- The part of the plane between the hyperbolas is contracted to any of its points. -/
private theorem exists_contraction {z₀ : ℂ} (h₀ : |(z₀ ^ 2).im| < 1) : ∃ f : ℝ × ℂ → ℂ,
    Continuous f ∧ (∀ z, f (0, z) = z) ∧ (∀ z, f (1, z) = z₀) ∧
      MapsTo f (Icc 0 1 ×ˢ {z | |(z ^ 2).im| < 1}) {z | |(z ^ 2).im| < 1} := by
  have h1 {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : |(z ^ 2).im| < 1) :
      |((a • z) ^ 2).im| < 1 := by
    rw [smul_pow, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg (pow_nonneg ha.1 2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha.1 ha.2)).trans_lt hz
  refine ⟨fun q => (max 0 (1 - 2 * q.1)) • q.2 + (max 0 (2 * q.1 - 1)) • z₀, by fun_prop, by simp,
    fun z => by norm_num, fun ⟨u, z⟩ ⟨hu, hz⟩ => ?_⟩
  rcases le_total u (1 / 2) with h | h
  · simp only [mem_ofPred_eq]
    rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_smul, add_zero]
    exact h1 ⟨by linarith, by linarith [hu.1]⟩ hz
  · simp only [mem_ofPred_eq]
    rw [max_eq_left (by linarith), max_eq_right (by linarith), zero_smul, zero_add]
    exact h1 ⟨by linarith, by linarith [hu.2]⟩ h₀

/-- **Isomorphisms of marked bundles over the standard cobordism** lift off the hypersurfaces if
they lift off the tori for a short time. -/
theorem isCompatible_slices_iff {A : BifoldAtlas 4 (𝓡 4) S.W S.surface} {P Q : BifoldBundle A}
    (L : SpinLift P (univ \ (S.surface ∪ S.curve))) (L' : SpinLift Q (univ \ (S.surface ∪ S.curve)))
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ) {r r' : ℝ} (hr : r < r') :
    L.IsCompatible L' ((univ \ (S.surface ∪ S.curve)) \ S.slices) τ ↔
      L.IsCompatible L' (S.body '' (Ioo r r' ×ˢ ((univ \ (X.link ∪ X.curve)) \ D.tori))) τ := by
  set O := (univ \ (X.link ∪ X.curve)) \ D.tori with hO'
  have hbO {t : ℝ} {y : X.Y} (hy : y ∈ O) : S.body (t, y) ∈ univ \ (S.surface ∪ S.curve) :=
    ⟨trivial, fun h => hy.1.2 ((S.body_mem_union_iff hy.2).1 h)⟩
  have hO : IsOpen O := by
    have h1 : ContinuousOn (fun y => S.body ((0 : ℝ), y)) D.toriᶜ :=
      S.isLocalDiffeomorphOn_body.isLocalHomeomorphOn.continuousOn.comp (by fun_prop)
        fun y hy => ⟨trivial, hy⟩
    convert h1.isOpen_inter_preimage (isClosed_tori D).isOpen_compl (isOpen_of_spinLift L) using 1
    ext y
    exact ⟨fun hy => ⟨hy.2, hbO hy⟩, fun hy =>
      ⟨⟨trivial, fun h => hy.2.2 ((S.body_mem_union_iff hy.1).2 h)⟩, hy.1⟩⟩
  constructor <;> intro h
  · obtain ⟨f, hf, hf0, hf1, hfO⟩ := D.isCollarPair.exists_push
    refine isCompatible_image_of_homotopy S.firstPart hτ (isOpen_Ioo.prod hO)
      (prod_mono (subset_univ _) fun y hy => hy.2) ?_ h (f := fun q => (q.2.1, f (q.1, q.2.2)))
      (continuousOn_fst.comp continuousOn_snd (mapsTo_univ _ _) |>.prodMk (hf.comp
        (f := fun q : ℝ × ℝ × X.Y => (q.1, q.2.2)) (by fun_prop) fun q hq => ⟨hq.1, hq.2.2.2⟩))
      (fun q hq => ⟨hq.2.1, hfO ⟨hq.1, hq.2.2⟩⟩) (fun q _ => Prod.ext rfl (hf0 q.2)) fun q hq => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨hbO hp.2, hbO hp.2⟩
    · have h1 : f (1, q.2) ∈ O := hfO ⟨⟨zero_le_one, le_rfl⟩, hq.2⟩
      refine ⟨hbO h1, fun h2 => hf1 _ hq.2.2 ?_⟩
      obtain ⟨k, ⟨t, _⟩, ⟨-, ⟨θ, e⟩, ⟨-, he⟩, rfl⟩, h3⟩ := mem_iUnion.1 h2
      have he' : e ∈ Icc (-1 : ℝ) 1 ∧ e ≠ 0 := by
        rcases he with rfl | rfl <;> norm_num
      rw [← ((body_eq_body_iff S (D.isCollarPair.notMem_coreTori k θ he'.2) h1.2).1 h3).2]
      exact mem_iUnion.2 ⟨k, _, ⟨trivial, he'.1⟩, rfl⟩
  · have ht : (r + r') / 2 ∈ Ioo r r' := ⟨by linarith, by linarith⟩
    have hB := hO.sdiff (D.isCollarPair.isClosed_thick 1)
    have h1 : L.IsCompatible L' (S.firstPart '' (univ ×ˢ
        (O \ ⋃ k, D.collar k '' (univ ×ˢ Icc (-1) 1)))) τ :=
      isCompatible_image_of_homotopy S.firstPart hτ (isOpen_univ.prod hB)
        (prod_mono_right fun y hy => hy.1.2) (by
          rintro _ ⟨p, hp, rfl⟩
          exact ⟨hbO hp.2.1, hbO hp.2.1⟩) h
        (f := fun q => ((1 - q.1) * q.2.1 + q.1 * ((r + r') / 2), q.2.2))
        (by fun_prop) (fun q hq => ⟨trivial, hq.2.2⟩) (by simp)
        fun q hq => ⟨((r + r') / 2, q.2), ⟨ht, hq.2.1⟩, congrArg S.body (Prod.ext (by simp) rfl)⟩
    have hU : IsOpen ((D.feet : Set (Circle × Circle))ᶜ ×ˢ {z : ℂ | |(z ^ 2).im| < 1}) :=
      D.feet.finite_toSet.isClosed.isOpen_compl.prod (isOpen_lt (by fun_prop) continuous_const)
    obtain ⟨z₀, hz₀, -⟩ := exists_root_side (w := ⟨(r + r') / 2, 1 / 2⟩) (by norm_num) 0
    have hz₀' : (z₀ ^ 2).im ≠ 0 := by rw [hz₀]; norm_num
    obtain ⟨f, hf, hf0, hf1, hfU⟩ := exists_contraction (z₀ := z₀) (by
      rw [hz₀]
      norm_num [abs_of_pos])
    have h2 : L.IsCompatible L' (S.neckPart ''
        ((D.feet : Set (Circle × Circle))ᶜ ×ˢ {z | |(z ^ 2).im| < 1})) τ := by
      refine isCompatible_image_of_homotopy S.neckPart hτ hU (subset_univ _) ?_ h
        (f := fun q => (q.2.1, f (q.1, q.2.2))) (by fun_prop)
        (fun q hq => ⟨hq.2.1, hfU ⟨hq.1, hq.2.2⟩⟩) (fun q _ => Prod.ext rfl (hf0 q.2))
        fun q hq => ?_
      · rintro _ ⟨q, hq, rfl⟩
        exact ⟨⟨trivial, mt S.neck_mem_union_iff.1 hq.1⟩, trivial, mt S.neck_mem_union_iff.1 hq.1⟩
      · rw [show S.neckPart (q.1, f (1, q.2)) = S.neck (q.1, z₀) from
          congrArg _ (Prod.ext rfl (hf1 q.2)), S.neck_eq _ _ hz₀', hz₀]
        exact ⟨(_, _), ⟨ht, ⟨trivial, mt (D.isCollarPair.mem_union_iff _ _ _).1 hq.1⟩,
          D.isCollarPair.notMem_coreTori _ _ (by norm_num)⟩, rfl⟩
    exact isCompatible_mono S.sdiff_slices_subset (isCompatible_union
      (S.firstPart.isOpen_image_of_subset_source (isOpen_univ.prod hB)
        (prod_mono_right fun y hy => hy.1.2)) (S.isLocalDiffeomorph_neck.isOpenMap _ hU)
          S.disjoint_parts h1 h2)

end FarTopology.Excision
