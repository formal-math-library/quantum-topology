/-
Closed cells of an arrangement of affine functions as polyhedra: bounded ones are spanned by their
vertices.
-/
import Canon.Lemmas.Links2.Arrangement.Chain
import Canon.Published2.Arrangement.Cells
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact

/-!
# Closed cells of an arrangement

A ray that starts in a bounded cell leaves it through a proper face.  It follows by induction that a
bounded closed cell is the convex hull of its vertices, and that the centroid of the vertices lies
in the interior of the cell.
-/

open Set Filter Topology

namespace Published2.Arrangement

variable {ι E : Type*}

section Module

variable [AddCommGroup E] [Module ℝ E] {f : ι → E →ᵃ[ℝ] ℝ} {x y : E}

/-- A closed cell is cut out by weak inequalities. -/
theorem mem_closedCell_iff :
    y ∈ closedCell f x ↔ ∀ i, (f i x ≤ 0 → f i y ≤ 0) ∧ (0 ≤ f i x → 0 ≤ f i y) := by
  refine forall_congr' fun i => ?_
  simp only [signVector, ← sign_nonpos_iff (a := f i _), ← sign_nonneg_iff (a := f i _)]
  generalize SignType.sign (f i x) = s
  generalize SignType.sign (f i y) = t
  revert s t
  decide

/-- A point lies in its own closed cell. -/
theorem self_mem_closedCell (f : ι → E →ᵃ[ℝ] ℝ) (x : E) : x ∈ closedCell f x := IsFace.refl _

/-- The cell of a point lies in its closed cell. -/
theorem mem_closedCell_of_eq (h : signVector f y = signVector f x) : y ∈ closedCell f x :=
  fun i _ => congrFun h i

/-- The closed cells of the points of a closed cell lie in it. -/
theorem closedCell_subset (h : y ∈ closedCell f x) : closedCell f y ⊆ closedCell f x :=
  fun _ hz => IsFace.trans hz h

/-- Closed cells are convex. -/
theorem convex_closedCell (f : ι → E →ᵃ[ℝ] ℝ) (x : E) : Convex ℝ (closedCell f x) := by
  intro y hy z hz a b ha hb hab
  rw [mem_closedCell_iff] at hy hz ⊢
  intro i
  have key : f i (a • y + b • z) = a * f i y + b * f i z := by
    simpa using Convex.combo_affine_apply (f := f i) (x := y) (y := z) hab
  rw [key]
  exact ⟨fun h => add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha ((hy i).1 h))
      (mul_nonpos_of_nonneg_of_nonpos hb ((hz i).1 h)),
    fun h => add_nonneg (mul_nonneg ha ((hy i).2 h)) (mul_nonneg hb ((hz i).2 h))⟩

/-- The vertices of a face of a closed cell are vertices of the cell. -/
theorem vertices_subset (h : y ∈ closedCell f x) : vertices f y ⊆ vertices f x :=
  fun _ hv => ⟨closedCell_subset h hv.1, hv.2⟩

/-- A closed cell of finitely many functions has finitely many vertices. -/
theorem finite_vertices [Finite ι] (f : ι → E →ᵃ[ℝ] ℝ) (x : E) : (vertices f x).Finite := by
  refine Finite.of_finite_image (toFinite (signVector f '' vertices f x)) fun v hv w hw h => ?_
  exact (hv.2.subset h.symm).symm

/-- The chains of cells are the images of the chains of sign vectors under the choice of points, if
every point is chosen in its cell. -/
theorem isCellChain_iff_exists_image [DecidableEq E] {U : Set E} {c : (ι → SignType) → E}
    (hc : ∀ x ∈ U, signVector f (c (signVector f x)) = signVector f x) (s : Finset E) :
    IsCellChain f U c s ↔
      ∃ K : Finset (ι → SignType), (∀ σ ∈ K, ∃ x ∈ U, signVector f x = σ) ∧
        IsChain IsFace (K : Set (ι → SignType)) ∧ s = K.image c := by
  classical
  have hcs : ∀ {p}, (∃ x ∈ U, c (signVector f x) = p) → c (signVector f p) = p := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hc x hx]
  constructor
  · rintro ⟨h, hchain⟩
    refine ⟨s.image (signVector f), ?_, ?_, ?_⟩
    · simp only [Finset.forall_mem_image]
      intro p hp
      obtain ⟨x, hx, rfl⟩ := h p hp
      exact ⟨x, hx, (hc x hx).symm⟩
    · rw [Finset.coe_image]
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
      exact hchain hp hq fun e => hne (e ▸ rfl)
    · rw [Finset.image_image]
      exact ((Finset.image_congr fun p hp => hcs (h p hp)).trans Finset.image_id).symm
  · rintro ⟨K, hKU, hchain, rfl⟩
    have hσ : ∀ σ ∈ K, signVector f (c σ) = σ := fun σ hσ => by
      obtain ⟨x, hx, rfl⟩ := hKU σ hσ
      exact hc x hx
    refine ⟨?_, ?_⟩
    · simp only [Finset.forall_mem_image]
      intro σ hσ
      obtain ⟨x, hx, rfl⟩ := hKU σ hσ
      exact ⟨x, hx, rfl⟩
    · rw [Finset.coe_image]
      rintro _ ⟨σ, hσK, rfl⟩ _ ⟨τ, hτK, rfl⟩ hne
      simpa only [hσ σ hσK, hσ τ hτK] using hchain hσK hτK fun e => hne (e ▸ rfl)

/-- Induction on the faces: a property that every point inherits from the points of the proper faces
of its cell holds at every point. -/
theorem face_induction [Finite ι] {P : E → Prop}
    (h : ∀ x, (∀ y ∈ closedCell f x, signVector f y ≠ signVector f x → P y) → P x) (x : E) :
    P x := by
  induction hn : {i | signVector f x i ≠ 0}.ncard using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    refine h x fun y hy hne => ih _
      (Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, ?_⟩)) y rfl
    · exact fun h₀ => hi ((hy i hi).trans h₀)
    · refine fun heq => hne (funext fun i => ?_)
      by_cases hi : signVector f y i = 0
      · by_contra h₀
        exact (heq.superset (fun h₁ => h₀ (hi.trans h₁.symm)) : i ∈ {i | signVector f y i ≠ 0}) hi
      · exact hy i hi

/-- The open segment from a point of a closed cell to an interior point lies in the interior. -/
theorem signVector_lineMap (h : y ∈ closedCell f x) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    signVector f (AffineMap.lineMap y x t) = signVector f x := by
  funext i
  have hi := mem_closedCell_iff.1 h i
  have key : f i (AffineMap.lineMap y x t) = (1 - t) * f i y + t * f i x := by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
  simp only [signVector, key]
  rcases lt_trichotomy (f i x) 0 with hx | hx | hx
  · rw [sign_neg hx, sign_eq_neg_one_iff]
    exact add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht') (hi.1 hx.le)) (mul_neg_of_pos_of_neg ht hx)
  · rw [hx, (hi.1 hx.le).antisymm (hi.2 hx.ge), mul_zero, mul_zero, add_zero]
  · rw [sign_pos hx, sign_eq_one_iff]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht') (hi.2 hx.le)) (mul_pos ht hx)

/-- A cell is relatively open in the lines that join its points. -/
theorem eventually_signVector_lineMap [Finite ι] (h : signVector f y = signVector f x) {t : ℝ}
    (ht : signVector f (AffineMap.lineMap y x t) = signVector f x) :
    ∀ᶠ u in 𝓝 t, signVector f (AffineMap.lineMap y x u) = signVector f x := by
  simp only [funext_iff]
  refine eventually_all.2 fun i => ?_
  by_cases h₀ : f i x = 0
  · have h₁ : f i y = 0 := by
      have := congrFun h i
      simpa [signVector, h₀] using this
    exact Eventually.of_forall fun u => by simp [signVector, AffineMap.apply_lineMap, h₀, h₁]
  · have h₁ : f i (AffineMap.lineMap y x t) ≠ 0 := by
      rw [← sign_ne_zero]
      exact (congrFun ht i).trans_ne (sign_ne_zero.2 h₀)
    have hcont : Continuous fun u : ℝ => f i (AffineMap.lineMap y x u) := by
      simp only [AffineMap.apply_lineMap]
      exact AffineMap.lineMap_continuous
    have h₂ : ContinuousAt (fun u => signVector f (AffineMap.lineMap y x u) i) t :=
      (continuousAt_sign_of_ne_zero h₁).comp (f := fun u : ℝ => f i (AffineMap.lineMap y x u))
        hcont.continuousAt
    rw [ContinuousAt, nhds_discrete SignType, tendsto_pure] at h₂
    exact h₂.mono fun u hu => hu.trans (congrFun ht i)

/-- The vertices of a closed cell are its extreme points. -/
theorem vertices_eq_extremePoints [Finite ι] (f : ι → E →ᵃ[ℝ] ℝ) (x : E) :
    vertices f x = (closedCell f x).extremePoints ℝ := by
  ext v
  constructor
  · rintro ⟨hv, hv'⟩
    refine ⟨hv, fun y hy z hz hvyz => ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hvyz
    have hy' : y ∈ closedCell f (a • y + b • z) := by
      rw [mem_closedCell_iff] at hy hz ⊢
      intro i
      have key : f i (a • y + b • z) = a * f i y + b * f i z := by
        simpa using Convex.combo_affine_apply (f := f i) (x := y) (y := z) hab
      rw [key]
      constructor <;> intro h <;> by_contra! h' <;> rcases le_total (f i x) 0 with hx | hx
      · exact h'.not_ge ((hy i).1 hx)
      · exact h.not_gt (add_pos_of_pos_of_nonneg (mul_pos ha h') (mul_nonneg hb.le ((hz i).2 hx)))
      · exact h.not_gt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha h')
          (mul_nonpos_of_nonneg_of_nonpos hb.le ((hz i).1 hx)))
      · exact h'.not_ge ((hy i).2 hx)
    exact (AffineMap.lineMap_eq_right_iff.1 (hv'.subset
      (signVector_lineMap hy' (t := 1 / 2) (by norm_num) (by norm_num)))).resolve_right
        (by norm_num)
  · rintro ⟨hv, hext⟩
    refine ⟨hv, Set.eq_singleton_iff_unique_mem.2 ⟨rfl, fun y hy => ?_⟩⟩
    obtain ⟨u, hu, hu'⟩ := (eventually_signVector_lineMap (f := f) (t := 1) hy (by simp)).exists_gt
    refine hext (closedCell_subset hv (mem_closedCell_of_eq hy))
      (closedCell_subset hv (mem_closedCell_of_eq hu'))
      ⟨1 - u⁻¹, u⁻¹, sub_pos.2 (inv_lt_one_of_one_lt₀ hu), by positivity, by ring, ?_⟩
    have : u ≠ 0 := by positivity
    rw [AffineMap.lineMap_apply_module]
    match_scalars
    · field_simp
      ring
    · field_simp

end Module

/-- The closed cell of a point is the closure of its cell. -/
theorem closedCell_eq_closure [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {f : ι → E →ᵃ[ℝ] ℝ}
    (hf : ∀ i, Continuous (f i)) (x : E) :
    closedCell f x = closure {y | signVector f y = signVector f x} := by
  apply Subset.antisymm
  · intro y hy
    have hlim : Tendsto (AffineMap.lineMap y x : ℝ → E) (𝓝[>] 0) (𝓝 y) := by
      have : Continuous (AffineMap.lineMap y x : ℝ → E) := AffineMap.lineMap_continuous
      simpa using this.continuousAt.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    exact signVector_lineMap hy ht.1 ht.2
  · refine closure_minimal (fun y hy => mem_closedCell_of_eq hy) ?_
    · have : closedCell f x = {y | ∀ i, (f i x ≤ 0 → f i y ≤ 0) ∧ (0 ≤ f i x → 0 ≤ f i y)} :=
        Set.ext fun y => mem_closedCell_iff
      simp only [this, ofPred_and, ofPred_forall]
      exact isClosed_iInter fun i =>
        (isClosed_iInter fun _ => isClosed_le (hf i) continuous_const).inter
          (isClosed_iInter fun _ => isClosed_le continuous_const (hf i))

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι] {f : ι → E →ᵃ[ℝ] ℝ} {c x : E}

/-- The line through two points of a bounded cell leaves the cell behind the second point, and it
does so in a proper face of the cell. -/
theorem exists_exit (hne : c ≠ x) (h : signVector f c = signVector f x)
    (hb : Bornology.IsBounded (closedCell f x)) :
    ∃ t : ℝ, 1 ≤ t ∧ AffineMap.lineMap c x t ∈ closedCell f x ∧
      signVector f (AffineMap.lineMap c x t) ≠ signVector f x := by
  have hf : ∀ i t, f i (AffineMap.lineMap c x t) = AffineMap.lineMap (f i c) (f i x) t :=
    fun i t => AffineMap.apply_lineMap _ _ _ _
  have hcont : ∀ i, Continuous fun t : ℝ => f i (AffineMap.lineMap c x t) := fun i => by
    simp only [hf]
    exact AffineMap.lineMap_continuous
  obtain ⟨t, ht, hmax⟩ :
      ∃ t, IsGreatest {t : ℝ | 1 ≤ t ∧ AffineMap.lineMap c x t ∈ closedCell f x} t := by
    refine IsCompact.exists_isGreatest (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
      ⟨1, le_rfl, by simpa using self_mem_closedCell f x⟩
    · simp only [mem_closedCell_iff, ofPred_and, ofPred_forall]
      refine isClosed_Ici.inter (isClosed_iInter fun i => ?_)
      exact (isClosed_iInter fun _ => isClosed_le (hcont i) continuous_const).inter
        (isClosed_iInter fun _ => isClosed_le continuous_const (hcont i))
    · obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hb
      refine Metric.isBounded_iff.2 ⟨C / dist c x, fun a ha b hb => ?_⟩
      rw [le_div_iff₀ (dist_pos.2 hne), ← dist_lineMap_lineMap]
      exact hC ha.2 hb.2
  refine ⟨t, ht.1, ht.2, fun heq => ?_⟩
  obtain ⟨u, hu, hu'⟩ := (eventually_signVector_lineMap h heq).exists_gt
  exact (hmax ⟨ht.1.trans hu.le, mem_closedCell_of_eq hu'⟩).not_gt hu

/-- A point of a bounded closed cell is a convex combination of vertices of its own cell. -/
theorem mem_convexHull_vertices (hb : Bornology.IsBounded (closedCell f x)) :
    x ∈ convexHull ℝ (vertices f x) := by
  induction x using face_induction (f := f) with
  | _ x ih =>
    by_cases hx : {y | signVector f y = signVector f x} = {x}
    · exact subset_convexHull ℝ _ ⟨self_mem_closedCell f x, hx⟩
    obtain ⟨y, hy, hne⟩ : ∃ y, signVector f y = signVector f x ∧ y ≠ x := by
      by_contra! h
      exact hx (Set.eq_singleton_iff_unique_mem.2 ⟨rfl, h⟩)
    -- a proper face has its vertices among those of the cell
    have face : ∀ z ∈ closedCell f x, signVector f z ≠ signVector f x →
        z ∈ convexHull ℝ (vertices f x) := fun z hz hz' =>
      convexHull_mono (vertices_subset hz) (ih z hz hz' (hb.subset (closedCell_subset hz)))
    have hxy : closedCell f y = closedCell f x := by simp only [closedCell, hy]
    obtain ⟨s, hs, hs', hs''⟩ := exists_exit hne hy hb
    obtain ⟨t, ht, ht', ht''⟩ := exists_exit hne.symm hy.symm (hxy ▸ hb)
    rw [hxy] at ht'
    rw [hy] at ht''
    have hst : 0 < s - 1 + t := by linarith
    refine (convex_convexHull ℝ _).segment_subset (face _ hs' hs'') (face _ ht' ht'')
      ⟨t / (s - 1 + t), (s - 1) / (s - 1 + t), by positivity, div_nonneg (by linarith) hst.le,
        by field_simp; ring, ?_⟩
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    match_scalars <;> field_simp <;> ring

/-- A bounded closed cell is the convex hull of its vertices. -/
theorem convexHull_vertices (hb : Bornology.IsBounded (closedCell f x)) :
    convexHull ℝ (vertices f x) = closedCell f x :=
  (convexHull_min (fun _ hv => hv.1) (convex_closedCell f x)).antisymm fun _ hy =>
    convexHull_mono (vertices_subset hy)
      (mem_convexHull_vertices (hb.subset (closedCell_subset hy)))

/-- A mean of all vertices of a bounded closed cell, with positive weights, lies in the interior of
the cell.  For equal weights it is the barycentre of the vertices. -/
theorem signVector_sum_vertices (hb : Bornology.IsBounded (closedCell f x)) {w : E → ℝ}
    (hw : ∀ v ∈ vertices f x, 0 < w v) (h₁ : ∑ v ∈ (finite_vertices f x).toFinset, w v = 1) :
    signVector f (∑ v ∈ (finite_vertices f x).toFinset, w v • v) = signVector f x := by
  set s := (finite_vertices f x).toFinset with hs
  have hmem : ∀ {v}, v ∈ s ↔ v ∈ vertices f x := by simp [hs]
  funext i
  have hsum : f i (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v * f i v := by
    rw [sum_mul_apply, h₁, one_mul]
    exact congrFun (f i).decomp _
  have hv : ∀ v ∈ s, (f i x ≤ 0 → f i v ≤ 0) ∧ (0 ≤ f i x → 0 ≤ f i v) := fun v hv =>
    mem_closedCell_iff.1 (hmem.1 hv).1 i
  -- a function that is not zero at `x` is not zero at all vertices
  have hne : f i x ≠ 0 → ∃ v ∈ s, f i v ≠ 0 := by
    intro h
    by_contra! h₀
    refine h ?_
    have hsub : convexHull ℝ (vertices f x) ⊆ f i ⁻¹' {0} :=
      convexHull_min (fun v hv => h₀ v (hmem.2 hv)) ((convex_singleton 0).affine_preimage _)
    exact hsub (mem_convexHull_vertices hb)
  simp only [signVector, hsum]
  rcases lt_trichotomy (f i x) 0 with h | h | h
  · obtain ⟨v, hvs, hv₀⟩ := hne h.ne
    rw [sign_neg h, sign_eq_neg_one_iff]
    exact Finset.sum_neg' (fun v h' => mul_nonpos_of_nonneg_of_nonpos (hw v (hmem.1 h')).le
      ((hv v h').1 h.le)) ⟨v, hvs, mul_neg_of_pos_of_neg (hw v (hmem.1 hvs))
        (((hv v hvs).1 h.le).lt_of_ne hv₀)⟩
  · rw [h, Finset.sum_eq_zero fun v h' => ?_]
    rw [((hv v h').1 h.le).antisymm ((hv v h').2 h.ge), mul_zero]
  · obtain ⟨v, hvs, hv₀⟩ := hne h.ne'
    rw [sign_pos h, sign_eq_one_iff]
    exact Finset.sum_pos' (fun v h' => mul_nonneg (hw v (hmem.1 h')).le
      ((hv v h').2 h.le)) ⟨v, hvs, mul_pos (hw v (hmem.1 hvs))
        (((hv v hvs).2 h.le).lt_of_ne' hv₀)⟩

end Normed

end Published2.Arrangement
