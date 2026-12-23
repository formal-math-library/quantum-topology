/-
Coordinates at the boundary tori of a hyperbolic 3-manifold give collars at the cusps.
-/
import Canon.Models.InvarianceOfDomain.Final
import Canon.Published3.Hyperbolic.CuspCollar
import Canon.ThreeDIndex.Invariance.Proofs.Holonomy.CuspCover
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Collars at the cusps

`SpineCalculus.CuspCover` has coordinates near the boundary tori of a compact manifold with
hyperbolic interior and lifts of them to hyperbolic space.  By invariance of domain the coordinates
are a homeomorphism onto an open subset of the torus times a half-open interval.  So they restrict
to a collar of each boundary torus, which with the lifts is a collar at the cusp in the sense of
`Published3.CuspCollar`.  The converse is `Published3.Links.CuspCollars.exists_cuspCover`.

## Main results

* `Published3.Links.CuspCollars.isOpenMap_of_charts`: a continuous injection of manifolds with
  boundary that respects the boundaries is open.
* `Published3.Links.CuspCollars.exists_cuspCollar`: the collar at a cusp.
-/

open Hyperbolic Set Topology

open scoped Manifold MatrixGroups

open Canon.UpperHalfSpace3 (Gaussian.torusExp Gaussian.isOpenQuotientMap_torusExp)

open InvarianceOfDomain (halfSpaceInterior)

namespace Published3.Links.CuspCollars

section

variable {n : ℕ} [NeZero n] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {Y N : Type*} [TopologicalSpace Y] [TopologicalSpace N]
  [ChartedSpace F N] {c : ℝ} {f : Y → N × Iic c}

/-- A continuous injection of manifolds with boundary that carries the boundary to the boundary and
the interior to the interior is open. -/
theorem isOpenMap_of_charts (hF : Module.finrank ℝ F + 1 = n) (hf : Continuous f)
    (hi : Function.Injective f)
    (he : ∀ y, ∃ e : OpenPartialHomeomorph Y (EuclideanHalfSpace n), y ∈ e.source ∧
      ∀ z ∈ e.source, 0 < (e z).val 0 ↔ ((f z).2 : ℝ) < c) : IsOpenMap f := by
  refine fun W hW => isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨e, hye, hez⟩ := he y
  set φ := chartAt F (f y).1
  set W' : Set Y := e.source ∩ (W ∩ {z | (f z).1 ∈ φ.source})
  have hW'o : IsOpen W' := e.open_source.inter
    (hW.inter (φ.open_source.preimage (continuous_fst.comp hf)))
  obtain ⟨U, hU, hUW⟩ := isOpen_induced_iff.1
    (e.isOpen_image_of_subset_source hW'o inter_subset_left)
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hℓ : ℓ ≠ 0 := fun h0 =>
    one_ne_zero (α := ℝ) (congrArg (fun φ => φ (WithLp.toLp 2 fun _ => (1 : ℝ))) h0)
  let μ : F × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ F ℝ
  have hμ : μ ≠ 0 := fun h0 => one_ne_zero (α := ℝ) (congrArg (fun φ => φ ((0 : F), (1 : ℝ))) h0)
  let r : EuclideanSpace ℝ (Fin n) → Y := fun x => e.symm ((𝓡∂ n).symm x)
  let F' : Y → F × ℝ := fun z => (φ (f z).1, c - (f z).2)
  have hc0 : ∀ q : N × Iic c, 0 ≤ c - (q.2 : ℝ) := fun q => sub_nonneg.2 q.2.2
  have hr : ∀ x ∈ U ∩ {x | 0 ≤ ℓ x}, r x ∈ W' ∧ e (r x) = (𝓡∂ n).symm x ∧ (e (r x)).val = x := by
    rintro x ⟨hx, hx0⟩
    have hsym : ((𝓡∂ n).symm x).val = x :=
      (𝓡∂ n).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hx0)
    obtain ⟨z, hz, hzx⟩ : (𝓡∂ n).symm x ∈ e '' W' := by
      rw [← hUW, mem_preimage, hsym]
      exact hx
    have hrz : r x = z := (congrArg e.symm hzx.symm).trans (e.left_inv hz.1)
    rw [hrz, hzx]
    exact ⟨hz, rfl, hsym⟩
  have hFr : ContinuousOn F' W' := by
    refine ContinuousOn.prodMk (φ.continuousOn.comp (continuous_fst.comp hf).continuousOn
      fun z hz => hz.2.2) (Continuous.continuousOn ?_)
    exact continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp hf))
  have hinj : InjOn F' W' := fun z hz z' hz' h => hi <| Prod.ext
    (φ.injOn hz.2.2 hz'.2.2 (congrArg Prod.fst h))
    (Subtype.ext (sub_right_injective (congrArg Prod.snd h)))
  have hrc : ContinuousOn r (U ∩ {x | 0 ≤ ℓ x}) :=
    e.continuousOn_symm.comp (𝓡∂ n).continuous_symm.continuousOn fun x hx =>
      (hr x hx).2.1 ▸ e.map_source (hr x hx).1.1
  obtain ⟨V, hV, hVU⟩ := ((halfSpaceInterior n) (EuclideanSpace ℝ (Fin n)) (F × ℝ)
    finrank_euclideanSpace_fin (by rw [Module.finrank_prod, Module.finrank_self, hF]) ℓ μ U
    (F' ∘ r) hℓ hμ hU (hFr.comp hrc fun x hx => (hr x hx).1)
    (fun x hx x' hx' h => by
      rw [← (hr x hx).2.2, ← (hr x' hx').2.2, hinj (hr x hx).1 (hr x' hx').1 h])
    fun x _ => hc0 (f (r x))).2 fun x hx => by
      have hx' := hr x ⟨hx.1, (show ℓ x = 0 from hx.2).ge⟩
      have h := (hez (r x) hx'.1.1).not
      rw [hx'.2.2, show x 0 = 0 from hx.2] at h
      exact sub_eq_zero.2 ((f (r x)).2.2.eq_of_not_lt (h.1 (lt_irrefl 0))).symm
  refine ⟨{q | q.1 ∈ φ.source} ∩ {q | (φ q.1, c - q.2) ∈ V}, ?_, ?_, ?_⟩
  · rintro q ⟨hq, hqV⟩
    have : (φ q.1, c - q.2) ∈ F' ∘ r '' (U ∩ {x | 0 ≤ ℓ x}) :=
      hVU ▸ ⟨hqV, hc0 q⟩
    obtain ⟨x, hx, hxq⟩ := this
    have hx' := (hr x hx).1
    exact ⟨r x, hx'.2.1, Prod.ext (φ.injOn hx'.2.2 hq (congrArg Prod.fst hxq))
      (Subtype.ext (sub_right_injective (congrArg Prod.snd hxq)))⟩
  · refine ContinuousOn.isOpen_inter_preimage (f := fun q : N × Iic c => (φ q.1, c - (q.2 : ℝ)))
      ?_ (φ.open_source.preimage continuous_fst) hV
    exact ContinuousOn.prodMk (φ.continuousOn.comp continuous_fst.continuousOn fun _ h => h)
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).continuousOn
  · refine ⟨mem_chart_source F (f y).1, ?_⟩
    have hyW : y ∈ W' := ⟨hye, hy, mem_chart_source F (f y).1⟩
    have hey : (e y).val ∈ U := by
      have : e y ∈ Subtype.val ⁻¹' U := hUW ▸ mem_image_of_mem e hyW
      exact this
    have hry : r (e y).val = y :=
      (congrArg e.symm ((𝓡∂ n).left_inv (e y))).trans (e.left_inv hye)
    have : F' y ∈ F' ∘ r '' (U ∩ {x | 0 ≤ ℓ x}) := ⟨(e y).val, ⟨hey, (e y).2⟩, congrArg F' hry⟩
    rw [hVU] at this
    exact this.1

end

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : CompleteStructure ((𝓡∂ 3).interior M)} {k : ℕ} {g : Fin k → SL(2, ℂ)}
  (C : SpineCalculus.CuspCover S g) (i : Fin k)

/-- The height is less than that of the boundary torus exactly at the interior points. -/
theorem coord_lt_iff (y : C.band i) :
    (C.coord i y).2 < C.top i ↔ (y : M) ∈ (𝓡∂ 3).interior M := by
  refine ⟨fun h => ?_, C.coord_lt i y⟩
  obtain ⟨v, hv⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective (C.coord i y).1
  exact C.proj_lift i y v h hv ▸ Subtype.coe_prop _

/-- The coordinates are injective. -/
theorem coord_injective : Function.Injective (C.coord i) := by
  intro y y' h
  rcases (C.coord_mem i y).2.lt_or_eq with h' | h'
  · obtain ⟨v, hv⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective (C.coord i y).1
    refine Subtype.ext ((C.proj_lift i y v h' hv).symm.trans ?_)
    rw [h] at h' hv ⊢
    exact C.proj_lift i y' v h' hv
  · refine Subtype.ext ((C.torus_coord i y h').trans ?_)
    rw [h] at h' ⊢
    exact (C.torus_coord i y' h').symm

/-- The torus is at the top. -/
theorem coord_torus (z : Circle × Circle) (h : C.torus i z ∈ C.band i) :
    C.coord i ⟨C.torus i z, h⟩ = (z, C.top i) := by
  have hb : C.torus i z ∈ (𝓡∂ 3).boundary M :=
    C.iUnion_torus ▸ mem_iUnion.2 ⟨i, mem_range_self z⟩
  have ht : (C.coord i ⟨C.torus i z, h⟩).2 = C.top i :=
    (C.coord_mem i _).2.eq_of_not_lt fun hlt => by
      rw [← ModelWithCorners.compl_interior] at hb
      exact hb ((coord_lt_iff C i _).1 hlt)
  exact Prod.ext ((C.isEmbedding_torus i).injective (C.torus_coord i _ ht)).symm ht

/-- The coordinates as a map to the product of the torus and a closed half-line. -/
noncomputable def coordMap (y : C.band i) : (Circle × Circle) × Iic (C.top i) :=
  ((C.coord i y).1, ⟨(C.coord i y).2, (C.coord_mem i y).2⟩)

/-- The coordinates are a homeomorphism onto an open subset of the product of the torus and a closed
half-line. -/
theorem isOpenEmbedding_coordMap : IsOpenEmbedding (coordMap C i) := by
  have hc : Continuous (coordMap C i) := (continuous_fst.comp (C.coord i).continuous).prodMk
    ((continuous_snd.comp (C.coord i).continuous).subtype_mk _)
  have hi : Function.Injective (coordMap C i) := fun y y' h => coord_injective C i <|
    congrArg (fun q : (Circle × Circle) × Iic (C.top i) => (q.1, (q.2 : ℝ))) h
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle) :=
    inferInstanceAs (ChartedSpace (ModelProd _ _) (Circle × Circle))
  refine .of_continuous_injective_isOpenMap hc hi (isOpenMap_of_charts (n := 3)
    (F := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (by simp) hc hi fun y => ?_)
  have : Nonempty (C.band i) := ⟨y⟩
  refine ⟨((C.isOpen_band i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans
    (chartAt (EuclideanHalfSpace 3) (y : M)), by simp, fun z hz => ?_⟩
  exact (InvarianceOfDomain.isInteriorPoint_iff_of_mem_source (n := 3)
    (chartAt (EuclideanHalfSpace 3) (y : M)) (by simpa using hz)).symm.trans
    (coord_lt_iff C i z).symm

/-- The torus is at the top. -/
theorem coordMap_torus (z : Circle × Circle) (h : C.torus i z ∈ C.band i) :
    coordMap C i ⟨C.torus i z, h⟩ = (z, ⟨C.top i, self_mem_Iic⟩) :=
  Prod.ext (congrArg (fun q => q.1) (coord_torus C i z h))
    (Subtype.ext (congrArg (fun q => q.2) (coord_torus C i z h)))

/-- Near the boundary torus all values of the coordinates are attained. -/
theorem exists_forall_mem_range : ∃ δ : ℝ, C.low i ≤ δ ∧ δ < C.top i ∧
    ∀ q : (Circle × Circle) × Iic (C.top i), δ < q.2 → q ∈ range (coordMap C i) := by
  have hb : ∀ z, C.torus i z ∈ C.band i := fun z => C.range_torus_subset i (mem_range_self z)
  have hR : IsClosed (Prod.snd '' (range (coordMap C i))ᶜ) :=
    isClosedMap_snd_of_compactSpace _ (isOpenEmbedding_coordMap C i).isOpen_range.isClosed_compl
  have htop : (⟨C.top i, self_mem_Iic⟩ : Iic (C.top i)) ∈
      (Prod.snd '' (range (coordMap C i))ᶜ)ᶜ := by
    rintro ⟨⟨z, _⟩, hz, rfl⟩
    exact hz ⟨_, coordMap_torus C i z (hb z)⟩
  have hlow : C.low i < C.top i :=
    (C.coord_mem i ⟨_, hb 1⟩).1.trans_le (C.coord_mem i ⟨_, hb 1⟩).2
  obtain ⟨δ, hδ, hsub⟩ := exists_Ioc_subset_of_mem_nhds (hR.isOpen_compl.mem_nhds htop)
    ⟨⟨C.low i, hlow.le⟩, hlow⟩
  refine ⟨max (C.low i) δ, le_max_left _ _, max_lt hlow hδ, fun q hq => ?_⟩
  by_contra h
  exact hsub ⟨show (δ : ℝ) < q.2 from (le_max_right _ _).trans_lt hq, q.2.2⟩ ⟨q, h, rfl⟩

/-- The interval below the top as an open subset of the closed half-line. -/
theorem isOpenEmbedding_height {w : ℝ} (hw : 0 < w) (c : ℝ) :
    IsOpenEmbedding fun s : Ico (0 : ℝ) 1 =>
      (⟨c - s * w, sub_le_self c (mul_nonneg s.2.1 hw.le)⟩ : Iic c) := by
  have hr : IsEmbedding fun s : ℝ => c - s * w :=
    ((Homeomorph.mulRight₀ w hw.ne').trans (Homeomorph.subLeft c)).isEmbedding
  refine ⟨(IsEmbedding.subtypeVal.of_comp_iff).1 (hr.comp IsEmbedding.subtypeVal), ?_⟩
  convert isOpen_lt (continuous_const (y := c - w)) (continuous_subtype_val (p := (· ∈ Iic c)))
    using 1
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    have := mul_lt_mul_of_pos_right s.2.2 hw
    exact show c - w < c - s * w by linarith
  · intro ht
    have h1 : (t : ℝ) ≤ c := t.2
    have h2 : c - w < t := ht
    refine ⟨⟨(c - t) / w, div_nonneg (sub_nonneg.2 h1) hw.le, (div_lt_one hw).2 (by linarith)⟩,
      Subtype.ext ?_⟩
    simp only
    rw [div_mul_cancel₀ _ hw.ne']
    ring

/-- **The coordinates at a boundary torus give a collar at the cusp.** -/
theorem exists_cuspCollar (hg : S.IsCuspHoroball (g i)) :
    ∃ w > 0, ∃ D : CuspCollar hg (range (C.torus i)),
      (∀ z, (D.torus z : M) = C.torus i z) ∧
      (∀ z s, ∃ h : D.toFun (D.torus z, s) ∈ C.band i,
        C.coord i ⟨D.toFun (D.torus z, s), h⟩ = (z, C.top i - s * w)) ∧
      ∀ x y s, D.lift (x, y, s) = (g i)⁻¹ • C.lift i ((x, y), C.top i - s * w) := by
  obtain ⟨δ, hlow, hδ, hsub⟩ := exists_forall_mem_range C i
  have hw : 0 < C.top i - δ := sub_pos.2 hδ
  set w := C.top i - δ
  have hs : ∀ s : ℝ, s < 1 → δ < C.top i - s * w := fun s hs => by
    have := mul_lt_mul_of_pos_right hs hw
    linarith
  have hs' : ∀ s : ℝ, 0 < s → C.top i - s * w < C.top i := fun s hs =>
    sub_lt_self _ (mul_pos hs hw)
  choose F hF using fun q : (Circle × Circle) × Ico (0 : ℝ) 1 =>
    hsub (q.1, ⟨C.top i - q.2 * w, sub_le_self _ (mul_nonneg q.2.2.1 hw.le)⟩) (hs q.2 q.2.2.2)
  have hFc : ∀ q, C.coord i (F q) = (q.1, C.top i - q.2 * w) := fun q =>
    congrArg (fun q : (Circle × Circle) × Iic (C.top i) => (q.1, (q.2 : ℝ))) (hF q)
  have hFo : IsOpenEmbedding F := .of_comp F (isOpenEmbedding_coordMap C i) <| by
    rw [show coordMap C i ∘ F = _ from funext hF]
    exact IsOpenEmbedding.id.prodMap (isOpenEmbedding_height hw _)
  let t := (C.isEmbedding_torus i).toHomeomorph
  have hF0 : ∀ z, (F (z, ⟨0, le_rfl, one_pos⟩) : M) = C.torus i z := fun z => by
    rw [C.torus_coord i (F (z, ⟨0, le_rfl, one_pos⟩)) (by rw [hFc]; simp), hFc]
  refine ⟨w, hw, {
    toFun := fun q => F (t.symm q.1, q.2)
    pos := one_pos
    isOpenEmbedding := (C.isOpen_band i).isOpenEmbedding_subtypeVal.comp
      (hFo.comp (t.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding)
    apply_zero := fun x => (hF0 _).trans (congrArg Subtype.val (t.apply_symm_apply x))
    torus := t
    lift := ⟨fun p => (g i)⁻¹ • C.lift i ((p.1, p.2.1), C.top i - p.2.2 * w), ?_⟩
    proj_lift := fun x y s => ?_
    exists_forall_lt := fun h => ?_ }, fun z => rfl, fun z s => ?_, fun x y s => rfl⟩
  · exact (continuous_const_smul (g i)⁻¹).comp ((C.continuousOn_lift i).comp_continuous
      (by fun_prop) fun p => ⟨hlow.trans_lt (hs _ p.2.2.2.2), hs' _ p.2.2.2.1⟩)
  · have h := C.proj_lift i (F (Gaussian.torusExp (x, y), ⟨s, s.2.1.le, s.2.2⟩)) (x, y)
    rw [hFc] at h
    show (S.proj (g i • (g i)⁻¹ • C.lift i ((x, y), C.top i - s * w)) : M) = F (t.symm (t _), _)
    rw [smul_inv_smul, t.symm_apply_apply]
    exact h (hs' _ s.2.1) rfl
  · obtain ⟨δ', hδ', hh⟩ := C.eventually_high i h
    refine ⟨(C.top i - δ') / w, div_pos (sub_pos.2 hδ') hw, fun x y s hsε => ?_⟩
    have := (lt_div_iff₀ hw).1 hsε
    exact hh (x, y) _ (hlow.trans_lt (hs _ s.2.2)) (by linarith) (hs' _ s.2.1)
  · refine ⟨Subtype.coe_prop _, ?_⟩
    show C.coord i (F (t.symm (t z), s)) = _
    rw [t.symm_apply_apply, hFc]

end Published3.Links.CuspCollars
