/-
The common form of the maps of the ends, over the large triangle without its corners.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Identification
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.PlanarFields

/-!
# The product of the large triangle and the surface in the four-manifold of a triple

A four-manifold glued from three open handlebodies contains the product of their boundary surface
and the large triangle without its corners.

## Main results

* `FloerAnalysis.TripleManifold.IsGluing.contMDiffOn`: the map of this product is smooth.
* `FloerAnalysis.TripleManifold.IsGluing.mfderivWithin_toPlane`: its differential.
-/

open Set Topology Function Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

/-- A point other than the corners has polar coordinates at one of them. -/
theorem exists_coord_mem_Ioo_of_offCorners {t : ℂ} (ht : t ∈ offCorners) :
    ∃ i, coord i t ∈ Ioo (-1) 1 := by
  by_cases h : coord 0 t < 1
  · exact ⟨0, ht.2 0, h⟩
  · have h1 : coord 0 t + coord 1 t + coord 2 t = 1 := coord_add_coord_add_coord 0 t
    exact ⟨1, ht.2 1, by linarith [ht.2 2]⟩

/-- The points of the ends lie off the corners. -/
theorem toPlane_mem_offCorners {S : Type} (i : Fin 3) (q : unitInterval × S × ℝ) :
    (toPlane i q).1 ∈ offCorners := by
  refine ⟨toPlane_mem_largeTriangle i q, fun l => ?_⟩
  have h := coord_toPlane_mem_Ioo i q
  have h' := toPlane_mem_largeTriangle i q
  have h0 := coord_add_coord_add_coord i (toPlane i q).1
  rcases eq_or_eq_add l i with rfl | rfl | rfl
  · exact h.1
  · linarith [h' (i + 2), h.2]
  · linarith [h' (i + 1), h.2]

/-- The differentials are unique on the large triangle without its corners. -/
theorem uniqueDiffOn_offCorners : UniqueDiffOn ℝ offCorners := by
  have h1 : Convex ℝ largeTriangle := fun x hx y hy a b ha hb hab i => by
    have h : coord i (a • x + b • y) = a * coord i x + b * coord i y := by
      fin_cases i
      · simp [coord]
        linear_combination -hab
      all_goals simp [coord]
    rw [h]
    nlinarith [hx i, hy i]
  have h2 : (interior largeTriangle).Nonempty := by
    refine ⟨⟨1 / 3, 1 / 3⟩, mem_interior.2 ⟨⋂ i, {t | coord i t < 1}, fun t ht i =>
      (mem_iInter.1 ht i).le, isOpen_iInter_of_finite fun i =>
        isOpen_lt (contDiff_coord i).continuous continuous_const, mem_iInter.2 fun i => ?_⟩⟩
    fin_cases i <;> norm_num [coord]
  have h3 : offCorners = largeTriangle ∩ ⋂ i, {t | -1 < coord i t} := by
    ext t
    simp [offCorners]
  rw [h3]
  exact (uniqueDiffOn_convex h1 h2).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (contDiff_coord i).continuous)

variable {S : Type} {V : Fin 3 → Type} [∀ i, TopologicalSpace (V i)] {k : ∀ i, S × ℝ → V i}
  {X : Type} [TopologicalSpace X] {j : ∀ i, unitInterval × V i → X} {f : ℂ × S → X}

/-- The map is injective on the product of the large triangle without its corners and the
surface. -/
theorem IsGluing.injOn_offCorners (h : IsGluing k j f) (hk : ∀ i, Injective (k i)) :
    InjOn f (offCorners ×ˢ univ) := fun p hp p' hp' hpp => by
  obtain ⟨i, hi⟩ := exists_coord_mem_Ioo_of_offCorners hp.1
  obtain ⟨l, hl⟩ := exists_coord_mem_Ioo_of_offCorners hp'.1
  rw [← toPlane_ofPlane hp.1.1 hi, ← toPlane_ofPlane hp'.1.1 hl] at hpp ⊢
  rw [← h.apply_end i] at hpp
  obtain ⟨q, hq, hq'⟩ := h.exists_toPlane_eq_of_eq hk hpp.symm
  rw [← hq', injective_id.prodMap (hk i) hq]

open Classical in
/-- A function on the four-manifold is given by functions on the product of the large triangle and
the surface and on the cores of the handlebodies. -/
theorem IsGluing.exists_apply_eq (h : IsGluing k j f) (hk : ∀ i, Injective (k i)) {E : Type*}
    [Zero E] (α : ℂ × S → E) (β : ∀ i, unitInterval × V i → E) :
    ∃ T : X → E, (∀ q : ℂ × S, q.1 ∈ offCorners → T (f q) = α q) ∧
      ∀ i (y : unitInterval × V i), y.2 ∉ range (k i) → T (j i y) = β i y := by
  let C := {s : Σ i, unitInterval × V i // s.2.2 ∉ range (k s.1)}
  let c (s : C) : X := j s.1.1 s.1.2
  have hc : Injective c := by
    rintro ⟨⟨i, y⟩, hy⟩ ⟨⟨l, y'⟩, hy'⟩ hyy
    by_cases hil : i = l
    · subst hil
      obtain rfl := (h.isOpenEmbedding i).injective hyy
      rfl
    · obtain ⟨q, -, hq, -⟩ := h.exists_toPlane_eq i l y y' hyy hil
      exact absurd ⟨q.2, congrArg Prod.snd hq⟩ hy
  refine ⟨fun x => if hx : ∃ q : ℂ × S, q.1 ∈ offCorners ∧ f q = x then α hx.choose else
    extend c (fun s => β s.1.1 s.1.2) 0 x, fun q hq => ?_, fun i y hy => ?_⟩
  · have hx : ∃ q' : ℂ × S, q'.1 ∈ offCorners ∧ f q' = f q := ⟨q, hq, rfl⟩
    beta_reduce
    rw [dif_pos hx, h.injOn_offCorners hk ⟨hx.choose_spec.1, trivial⟩ ⟨hq, trivial⟩
      hx.choose_spec.2]
  · have hx : ¬∃ q : ℂ × S, q.1 ∈ offCorners ∧ f q = j i y := by
      rintro ⟨q, hq, hqy⟩
      obtain ⟨l, hl⟩ := exists_coord_mem_Ioo_of_offCorners hq
      rw [← toPlane_ofPlane hq.1 hl] at hqy
      obtain ⟨q', hq', -⟩ := h.exists_toPlane_eq_of_eq hk hqy
      exact hy ⟨q'.2, congrArg Prod.snd hq'⟩
    beta_reduce
    rw [dif_neg hx]
    exact hc.extend_apply _ _ ⟨⟨i, y⟩, hy⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)] [∀ i, IsManifold (𝓡 3) ∞ (V i)]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] [∀ i, IsManifold (𝓡 3) ∞ (V i)] [IsManifold (𝓡∂ 4) ∞ X] in
/-- The map of the product of the large triangle without its corners and the surface is smooth. -/
theorem IsGluing.contMDiffOn (h : IsGluing k j f)
    (hj : ∀ i, ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hk : ∀ i, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i)) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 4) ∞ f (offCorners ×ˢ univ) := fun q hq => by
  obtain ⟨i, hi⟩ := exists_coord_mem_Ioo_of_offCorners hq.1
  have h1 : ContMDiffWithinAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 4) ∞
      (j i ∘ Prod.map id (k i) ∘ ofPlane i) (offCorners ×ˢ univ) q :=
    ((hj i).comp (contMDiff_id.prodMap (hk i))).contMDiffAt.comp_contMDiffWithinAt q
      ((contMDiffWithinAt_ofPlane hq.1.1 hi).mono (prod_mono_left fun t ht => ht.1))
  refine h1.congr_of_eventuallyEq_of_mem ?_ hq
  have h2 : Continuous fun p : ℂ × S => coord i p.1 :=
    (contDiff_coord i).continuous.comp continuous_fst
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (h2.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hi))] with p hp hp'
  rw [comp_apply, comp_apply, h.apply_end, toPlane_ofPlane hp.1.1 hp']

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] [∀ i, IsManifold (𝓡 3) ∞ (V i)] [IsManifold (𝓡∂ 4) ∞ X] in
/-- **The differential of the map** of the product of the large triangle and the surface, at a point
of an end. -/
theorem IsGluing.mfderivWithin_toPlane (h : IsGluing k j f)
    (hj : ∀ i, ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hk : ∀ i, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i)) (i : Fin 3)
    (q : unitInterval × S × ℝ) (v : TangentSpace ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))) q) :
    mfderivWithin (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 4) f (offCorners ×ˢ univ) (toPlane i q)
        (mfderiv ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (toPlane i) q v) =
      mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (j i) (q.1, k i q.2)
        (v.1, mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k i) q.2 v.2) := by
  have h1 := mfderivWithin_comp q ((h.contMDiffOn hj hk _
      ⟨toPlane_mem_offCorners i q, trivial⟩).mdifferentiableWithinAt (by simp))
    ((contMDiff_toPlane i).mdifferentiable (by simp) q).mdifferentiableWithinAt
    (fun q _ => ⟨toPlane_mem_offCorners i q, trivial⟩) (uniqueMDiffWithinAt_univ _)
  have h2 : f ∘ toPlane i = j i ∘ Prod.map id (k i) := funext fun q => (h.apply_end i q).symm
  rw [h2, mfderivWithin_univ, mfderivWithin_univ,
    mfderiv_comp q ((hj i).mdifferentiable (by simp) _)
      ((contMDiff_id.prodMap (hk i)).mdifferentiable (by simp) q),
    mfderiv_prodMap mdifferentiableAt_id ((hk i).mdifferentiable (by simp) _), mfderiv_id] at h1
  exact (DFunLike.congr_fun h1 v).symm

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] [∀ i, IsManifold (𝓡 3) ∞ (V i)] [IsManifold (𝓡∂ 4) ∞ X] in
/-- The differential of the map is injective. -/
theorem IsGluing.injective_mfderivWithin (h : IsGluing k j f)
    (hj : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i)) {q : ℂ × S}
    (hq : q.1 ∈ offCorners) :
    Injective (mfderivWithin (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 4) f (offCorners ×ˢ univ) q) := by
  obtain ⟨i, hi⟩ := exists_coord_mem_Ioo_of_offCorners hq
  obtain ⟨p, rfl⟩ : ∃ p, toPlane i p = q := ⟨_, toPlane_ofPlane hq.1 hi⟩
  intro v w hvw
  obtain ⟨v, rfl⟩ := (bijective_mfderiv_toPlane i p).2 v
  obtain ⟨w, rfl⟩ := (bijective_mfderiv_toPlane i p).2 w
  rw [h.mfderivWithin_toPlane (fun i => (hj i).contMDiff) (fun i => (hk i).contMDiff),
    h.mfderivWithin_toPlane (fun i => (hj i).contMDiff) fun i => (hk i).contMDiff] at hvw
  have h1 := ((hj i (p.1, k i p.2)).mfderivToContinuousLinearEquiv (by simp)).injective hvw
  have h2 := ((hk i p.2).mfderivToContinuousLinearEquiv (by simp)).injective
    (Prod.ext_iff.1 h1).2
  exact congrArg _ (Prod.ext (Prod.ext_iff.1 h1).1 h2 : v = w)

/-- **Continuous fields of the four-manifold** are given by continuous fields of the product of the
large triangle and the surface and of open parts of the handlebodies. -/
theorem IsGluing.continuous_field (h : IsGluing k j f)
    (hj : ∀ i, ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hk : ∀ i, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i)) (hko : ∀ i, IsOpenEmbedding (k i))
    {P : Type*} [TopologicalSpace P] {w : P → ∀ x : X, TangentSpace (𝓡∂ 4) x}
    {α : P → ∀ q : ℂ × S, TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) q}
    (hα : ContinuousOn (fun q : P × ℂ × S =>
      (⟨q.2, α q.1 q.2⟩ : TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × S)))
      {q | q.2.1 ∈ offCorners})
    (hw : ∀ s, ∀ q : ℂ × S, q.1 ∈ offCorners → w s (f q) =
      mfderivWithin (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 4) f (offCorners ×ˢ univ) q (α s q))
    {O : ∀ i, Set (V i)} (hO : ∀ i, IsOpen (O i)) (hOk : ∀ i, (range (k i))ᶜ ⊆ O i)
    {β : ∀ i, P → ∀ y : unitInterval × V i, TangentSpace ((𝓡∂ 1).prod (𝓡 3)) y}
    (hβ : ∀ i, ContinuousOn (fun q : P × unitInterval × V i =>
      (⟨q.2, β i q.1 q.2⟩ : TangentBundle ((𝓡∂ 1).prod (𝓡 3)) (unitInterval × V i)))
      {q | q.2.2 ∈ O i})
    (hw' : ∀ i s, ∀ y : unitInterval × V i, y.2 ∈ O i →
      w s (j i y) = mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (j i) y (β i s y)) :
    Continuous fun q : P × X => (⟨q.2, w q.1 q.2⟩ : TangentBundle (𝓡∂ 4) X) := by
  refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
  obtain ⟨i, ⟨r, y⟩, rfl⟩ := h.exists_eq x
  by_cases hy : y ∈ O i
  · have h1 : IsOpenEmbedding (Prod.map id (j i) : P × unitInterval × V i → P × X) :=
      IsOpenEmbedding.id.prodMap (h.isOpenEmbedding i)
    refine (h1.continuousAt_iff (x := (s, r, y))).1 ?_
    have h2 : {q : P × unitInterval × V i | q.2.2 ∈ O i} ∈ 𝓝 (s, r, y) :=
      ((hO i).preimage (continuous_snd.comp continuous_snd)).mem_nhds hy
    refine (((hj i).continuous_tangentMap (by simp)).continuousAt.comp
      ((hβ i).continuousAt h2)).congr_of_eventuallyEq ?_
    filter_upwards [h2] with q hq
    exact congrArg (Bundle.TotalSpace.mk _) (hw' i q.1 q.2 hq)
  · obtain ⟨q, rfl⟩ : y ∈ range (k i) := not_not.1 fun h' => hy (hOk i h')
    have h1 : IsOpenEmbedding (Prod.map id (j i ∘ Prod.map id (k i)) :
        P × unitInterval × S × ℝ → P × X) :=
      IsOpenEmbedding.id.prodMap ((h.isOpenEmbedding i).comp (IsOpenEmbedding.id.prodMap (hko i)))
    refine (h1.continuousAt_iff (x := (s, r, q))).1 (Continuous.continuousAt ?_)
    have h2 := ((h.contMDiffOn hj hk).continuousOn_tangentMapWithin (by simp)
      (uniqueDiffOn_offCorners.uniqueMDiffOn.prod uniqueMDiffOn_univ)).comp_continuous
      (hα.comp_continuous (continuous_fst.prodMk ((contMDiff_toPlane i).continuous.comp
        continuous_snd)) fun q => toPlane_mem_offCorners i q.2)
      fun q => ⟨toPlane_mem_offCorners i q.2, trivial⟩
    refine h2.congr fun q => ?_
    show _ = (⟨j i (Prod.map id (k i) q.2), w q.1 (j i (Prod.map id (k i) q.2))⟩ :
      TangentBundle (𝓡∂ 4) X)
    rw [h.apply_end, hw q.1 _ (toPlane_mem_offCorners i q.2)]
    rfl

end FloerAnalysis.TripleManifold
