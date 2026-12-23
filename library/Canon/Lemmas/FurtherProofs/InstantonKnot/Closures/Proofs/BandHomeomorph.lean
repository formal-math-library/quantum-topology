/-
Homeomorphisms of closed oriented surfaces that carry one band to another.
-/
import Canon.Bridge.Proofs.Manifold.HomeomorphPreservesOrNeg
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.Manifold.Orientation.BoundaryFixed
import Canon.Lemmas.Manifold.Orientation.LocalSignPush
import Canon.Lemmas.Port.Topology.HomeomorphPaste
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SurfaceDomain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.RimHomeomorph
import Canon.Lemmas.Surface.PlanarSubset.Basic
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.SphereDegree

/-!
# Change of coordinates for bands

A band in a closed oriented surface whose core does not separate it can be carried to every other
such band by a homeomorphism that keeps the orientation, if both bands keep or both reverse the
orientation.

Route: outside of the two bands lie surfaces of one type with two boundary circles, which run
round the surfaces in one direction; they are homeomorphic, circle to circle, and the map between
the bands extends the homeomorphism.

## Main result

* `InstantonKnot.exists_homeomorph_of_bands`
-/

open Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {g : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {b : Circle × ℝ → S}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- A band read on the plane is injective near each point. -/
theorem exists_injOn_band (hb : IsOpenEmbedding b) (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ U, IsOpen U ∧ z ∈ U ∧
      InjOn (fun x : EuclideanSpace ℝ (Fin 2) => b (Circle.exp (x 0), x 1)) U := by
  refine ⟨{w | |w 0 - z 0| < Real.pi}, isOpen_lt (by fun_prop) continuous_const, by
    simp [Real.pi_pos], fun v hv w hw h => ?_⟩
  obtain ⟨h0, h1⟩ := Prod.ext_iff.1 (hb.injective h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h0
  have hm0 : m = 0 := by
    have hv' := abs_lt.1 (show |v 0 - z 0| < Real.pi from hv)
    have hw' := abs_lt.1 (show |w 0 - z 0| < Real.pi from hw)
    have h2 : |(m : ℝ) * (2 * Real.pi)| < 1 * (2 * Real.pi) := by
      rw [abs_lt]
      constructor <;> linarith [hv'.1, hv'.2, hw'.1, hw'.2]
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le)
  ext i
  fin_cases i
  · simpa [hm0] using hm
  · exact h1

/-- The local sign of a band, read on the plane, is the same everywhere. -/
private theorem hasLocalSign_band (hb : IsOpenEmbedding b) {x : EuclideanSpace ℝ (Fin 2)} {s : ℤ}
    (hs : o.HasLocalSign (fun x => b (Circle.exp (x 0), x 1)) x s)
    (y : EuclideanSpace ℝ (Fin 2)) :
    o.HasLocalSign (fun x => b (Circle.exp (x 0), x 1)) y s := by
  have hF : Continuous fun x : EuclideanSpace ℝ (Fin 2) => b (Circle.exp (x 0), x 1) :=
    hb.continuous.comp (by fun_prop)
  have h : IsClopen {y | o.HasLocalSign (fun x => b (Circle.exp (x 0), x 1)) y s} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_),
      isOpen_iff_mem_nhds.2 fun z hz => ?_⟩
    · obtain ⟨U, hU, hzU, hi⟩ := exists_injOn_band hb z
      obtain ⟨s', hs'⟩ := Manifold.Orientation.exists_hasLocalSign le_rfl o hU hF.continuousOn hi
        hzU
      filter_upwards [hs'.eventually hU hF.continuousOn hi hzU, hU.mem_nhds hzU] with w hw hwU h
      exact hz ((Manifold.Orientation.HasLocalSign.unique hU hF.continuousOn hi hwU h hw) ▸ hs')
    · obtain ⟨U, hU, hzU, hi⟩ := exists_injOn_band hb z
      exact hz.eventually hU hF.continuousOn hi hzU
  exact (h.eq_univ ⟨x, hs⟩).ge (mem_univ y)

/-- The upper half of a band that reverses the orientation keeps it when it is read downwards. -/
private theorem hasLocalSign_half (hb : IsOpenEmbedding b) {x : EuclideanSpace ℝ (Fin 2)}
    (hs : o.HasLocalSign (fun x => b (Circle.exp (x 0), x 1)) x (-1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    o.HasLocalSign (fun x => b (Circle.exp (x 0), Real.exp (-x 1))) y 1 := by
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => !₂[x 0, Real.exp (x 1)]
  let R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    SphereDegree.coordReflection 1
  have hR : ∀ x, R x 0 = x 0 ∧ R x 1 = -x 1 := fun x => by
    simp [R, SphereDegree.coordReflection_apply]
  have hT : IsOrientationPreservingAt T (R y) := by
    refine isOrientationPreservingAt_of_segment one_pos ?_ fun t ht z hz h0 => hz.2 ?_
    · refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).continuousOn
      fin_cases i
      · exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0)
      · exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) => Real.exp (x 1))
    · have h : ∀ i, ((1 - t) • (T z - T (R y)) + t • (z - R y)) i = 0 := fun i => by rw [h0]; rfl
      have h1 := h 0
      have h2 := h 1
      simp only [T, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      have h3 : z 1 = R y 1 := by
        rcases lt_trichotomy (z 1) (R y 1) with h | h | h
        · exact absurd h2 (convex_Iio (0 : ℝ) (sub_neg.2 (Real.exp_lt_exp.2 h)) (sub_neg.2 h)
            (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)).ne
        · exact h
        · exact absurd h2 (convex_Ioi (0 : ℝ) (sub_pos.2 (Real.exp_lt_exp.2 h)) (sub_pos.2 h)
            (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)).ne'
      ext i
      fin_cases i
      · show z 0 = R y 0
        linarith
      · exact h3
  have h := ((hasLocalSign_band hb hs (T (R y))).comp_isOrientationPreservingAt hT)
  rw [← add_zero (R y)] at h
  have h' := h.comp_linear_add R.toContinuousLinearEquiv 0 (d := -1) (Or.inr ⟨rfl, by
    have := SphereDegree.det_coordReflection (1 : Fin 2)
    show LinearMap.det (R.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) < 0
    rw [this]
    norm_num⟩)
  simpa [T, hR, comp_def] using h'

/-- The band `Circle × ℝ` as it is, and turned by half a turn. -/
private def turn : Fin 2 → Circle × ℝ ≃ₜ Circle × ℝ :=
  ![.refl _, (Homeomorph.inv Circle).prodCongr (Homeomorph.neg ℝ)]

private theorem turn_snd (i : Fin 2) (p : Circle × ℝ) : |(turn i p).2| = |p.2| := by
  fin_cases i
  · rfl
  · exact abs_neg _

/-- The points of the closed band that are not in the open band are the ends of the band and of
the turned band. -/
private theorem mem_ends_iff {p : Circle × ℝ} :
    p ∈ univ ×ˢ Icc (-1 : ℝ) 1 \ univ ×ˢ Ioo (-1) 1 ↔ ∃ i z, turn i (z, 1) = p := by
  have h : p ∈ univ ×ˢ Icc (-1 : ℝ) 1 \ univ ×ˢ Ioo (-1) 1 ↔ |p.2| = 1 := by
    simp only [mem_sdiff, mem_prod, mem_univ, true_and, mem_Icc, mem_Ioo, ← abs_le, ← abs_lt,
      not_lt]
    exact le_antisymm_iff.symm
  rw [h]
  constructor
  · intro hp
    rcases eq_or_eq_neg_of_abs_eq hp with h | h
    · exact ⟨0, p.1, Prod.ext rfl h.symm⟩
    · exact ⟨1, p.1⁻¹, Prod.ext (inv_inv _) h.symm⟩
  · rintro ⟨i, z, rfl⟩
    simp [turn_snd]

/-- Outside of a band that reverses the orientation lie two rims, the ends of the band. -/
private theorem exists_hasRims (hb : IsOpenEmbedding b) {x : EuclideanSpace ℝ (Fin 2)}
    (hs : o.HasLocalSign (fun x => b (Circle.exp (x 0), x 1)) x (-1)) :
    ∃ (e : Fin 2 → C(Circle, ↥(b '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ)) (κ : Fin 2 → Circle × ℝ → S),
      HasRims o Subtype.val e κ ∧ ∀ i z, (e i z : S) = b (turn i (z, 1)) := by
  have hmem : ∀ p, b p ∈ b '' (univ ×ˢ Ioo (-1 : ℝ) 1) ↔ |p.2| < 1 := fun p => by
    simp [hb.injective.mem_set_image, abs_lt]
  have hc : ∀ i, Continuous fun p : Circle × ℝ => b (turn i (p.1, Real.exp (-p.2))) := fun i =>
    hb.continuous.comp ((turn i).continuous.comp (by fun_prop))
  refine ⟨fun i => ⟨fun z => ⟨b (turn i (z, 1)), fun h => ?_⟩,
      (hb.continuous.comp ((turn i).continuous.comp (by fun_prop))).subtype_mk _⟩,
    fun i p => b (turn i (p.1, Real.exp (-p.2))),
    { continuous := continuous_subtype_val
      exists_injOn := fun y => ⟨univ, Filter.univ_mem, Subtype.val_injective.injOn⟩
      continuousOn := fun i => (hc i).continuousOn
      injOn := fun i p _ q _ h => ?_
      apply_zero := fun i z => by simp
      eventually_ne := fun i z => .of_forall fun y p hp h => y.2 (h ▸ (hmem _).2 ?_)
      hasLocalSign := fun i x _ => ?_ }, fun i z => rfl⟩
  · rw [hmem, turn_snd] at h
    simp at h
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((turn i).injective (hb.injective h))
    exact Prod.ext h1 (neg_injective (Real.exp_injective h2))
  · rw [turn_snd, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hp)
  · refine hasLocalSign_half (hb.comp (turn i).isOpenEmbedding) (x := -x) ?_ x
    fin_cases i
    · exact hasLocalSign_band hb hs _
    · have h := (hasLocalSign_band hb hs (ContinuousLinearEquiv.neg ℝ (-x) + 0)).comp_linear_add
        (ContinuousLinearEquiv.neg ℝ) 0 (d := 1) (Or.inl ⟨rfl, by
          have : (ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 2))
              ).toLinearEquiv.toLinearMap = (-1 : ℝ) • LinearMap.id := by
            ext v
            simp
          rw [this, LinearMap.det_smul]
          simp⟩)
      refine h.congr (.of_forall fun v => ?_)
      simp [turn, Circle.exp_neg]

omit [IsManifold (𝓡 2) ∞ S] in
/-- The boundary of the outside of a band consists of the ends of the band. -/
private theorem boundary_compl_band [T2Space S] (hb : IsOpenEmbedding b) {k : ℕ}
    (hQ : Surface.IsOfType ↥(b '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ k 2 0)
    {e : Fin 2 → C(Circle, ↥(b '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ)}
    (he : ∀ i z, (e i z : S) = b (turn i (z, 1))) :
    TopManifold.boundary 2 ↥(b '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ = ⋃ i, range (e i) := by
  have hU : IsOpen (b '' (univ ×ˢ Ioo (-1 : ℝ) 1)) := hb.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hcl : closure (b '' (univ ×ˢ Ioo (-1 : ℝ) 1)) = b '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
    refine Subset.antisymm (closure_minimal (image_mono (prod_mono_right Ioo_subset_Icc_self))
      ((isCompact_univ.prod isCompact_Icc).image hb.continuous).isClosed) ?_
    have := image_closure_subset_closure_image hb.continuous (s := univ ×ˢ Ioo (-1 : ℝ) 1)
    rwa [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)] at this
  have hfr := Surface.image_not_isPlanarAt_eq_frontier hU.isClosed_compl fun x _ =>
    (⟨chartAt (EuclideanSpace ℝ (Fin 2)) x, mem_chart_source _ x⟩ : Surface.IsPlanarAt x)
  rw [frontier_compl, hU.frontier_eq, hcl, ← image_sdiff hb.injective] at hfr
  rw [hQ.topManifold_boundary_eq_setOf_not_isPlanarAt]
  refine Subtype.val_injective.image_injective (hfr.trans ?_)
  ext y
  simp only [image_iUnion, mem_iUnion, mem_image, mem_range, exists_exists_eq_and, he,
    mem_ends_iff]
  exact ⟨fun ⟨_, ⟨i, z, h⟩, hy⟩ => ⟨i, z, h ▸ hy⟩, fun ⟨i, z, h⟩ => ⟨_, ⟨i, z, rfl⟩, h⟩⟩

/-- **Change of coordinates for bands.** Two bands in a closed oriented surface which do not
separate it, and which keep or both reverse the orientation, are carried one to the other by a
homeomorphism that keeps the orientation. -/
theorem exists_homeomorph_of_bands (hS : Surface.IsOfType S g 0 0) {b b' : Circle × ℝ → S}
    (hb : IsOpenEmbedding b) (hb' : IsOpenEmbedding b')
    (hc : IsConnected (range fun z => b (z, 0))ᶜ) (hc' : IsConnected (range fun z => b' (z, 0))ᶜ)
    {x : EuclideanSpace ℝ (Fin 2)} {s : ℤ}
    (hs : o.HasLocalSign (fun x => b (Circle.exp (x 0), x 1)) x s)
    (hs' : o.HasLocalSign (fun x => b' (Circle.exp (x 0), x 1)) x s) :
    ∃ φ : S ≃ₜ S, o.HomeomorphPreserves o φ ∧
      ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, φ (b (z, t)) = b' (z, t) := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.connectedSpace
  obtain ⟨k, hk, hQ⟩ := isOfType_compl_band hS hb hc
  obtain ⟨k', hk', hQ'⟩ := isOfType_compl_band hS hb' hc'
  obtain rfl : k = k' := by omega
  have hemb : ∀ {b : Circle × ℝ → S} (hb : IsOpenEmbedding b)
      {e : Fin 2 → C(Circle, ↥(b '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ)}
      (he : ∀ i z, (e i z : S) = b (turn i (z, 1))),
      (∀ i, IsEmbedding (e i)) ∧ Pairwise fun i j => Disjoint (range (e i)) (range (e j)) := by
    intro b hb e he
    refine ⟨fun i => ((e i).continuous.isClosedEmbedding fun z w h => ?_).isEmbedding, ?_⟩
    · have h' := congrArg Subtype.val h
      rw [he, he] at h'
      exact (Prod.ext_iff.1 ((turn i).injective (hb.injective h'))).1
    · intro i j hij
      refine disjoint_left.2 ?_
      rintro _ ⟨z, rfl⟩ ⟨w, h⟩
      have h' := congrArg Subtype.val h
      rw [he, he] at h'
      have h2 := congrArg Prod.snd (hb.injective h')
      fin_cases i <;> fin_cases j <;> first | exact hij rfl | norm_num [turn] at h2
  -- the outsides are homeomorphic, circle to circle
  obtain ⟨e, e', he, he', τ, hτ⟩ : ∃ (e : Fin 2 → C(Circle, ↥(b '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ))
      (e' : Fin 2 → C(Circle, ↥(b' '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ)),
      (∀ i z, (e i z : S) = b (turn i (z, 1))) ∧ (∀ i z, (e' i z : S) = b' (turn i (z, 1))) ∧
      ∃ τ : ↥(b '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ≃ₜ ↥(b' '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ,
        ∀ i z, τ (e i z) = e' i z := by
    obtain ⟨o₁, h₁, h₁'⟩ : ∃ o₁ : Manifold.Orientation (𝓡 2) S,
        o₁.HasLocalSign (fun x => b (Circle.exp (x 0), x 1)) x (-1) ∧
        o₁.HasLocalSign (fun x => b' (Circle.exp (x 0), x 1)) x (-1) := by
      rcases hs.eq_one_or_neg_one with rfl | rfl
      · exact ⟨-o, hs.neg, hs'.neg⟩
      · exact ⟨o, hs, hs'⟩
    obtain ⟨e, κ, hκ, he⟩ := exists_hasRims hb h₁
    obtain ⟨e', κ', hκ', he'⟩ := exists_hasRims hb' h₁'
    exact ⟨e, e', he, he', hκ.exists_homeomorph hQ hQ' (hemb hb he).1 (hemb hb he).2
      (boundary_compl_band hb hQ he) (hemb hb' he').1 (hemb hb' he').2
      (boundary_compl_band hb' hQ' he') hκ'⟩
  let f : ↥(b '' (univ ×ˢ Icc (-1 : ℝ) 1)) ≃ₜ ↥(b' '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
    (hb.isEmbedding.homeomorphImage _).symm.trans (hb'.isEmbedding.homeomorphImage _)
  have hf : ∀ p (hp : b p ∈ b '' (univ ×ˢ Icc (-1 : ℝ) 1)), (f ⟨b p, hp⟩ : S) = b' p := by
    intro p hp
    have hp' : p ∈ univ ×ˢ Icc (-1 : ℝ) 1 := (hb.injective.mem_set_image).1 hp
    have : (hb.isEmbedding.homeomorphImage (univ ×ˢ Icc (-1 : ℝ) 1)).symm ⟨b p, hp⟩ = ⟨p, hp'⟩ :=
      (Homeomorph.symm_apply_eq _).2 rfl
    simp only [f, Homeomorph.trans_apply, this]
    rfl
  have hcov : ∀ b : Circle × ℝ → S,
      (b '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ∪ b '' (univ ×ˢ Icc (-1 : ℝ) 1) = univ := fun b =>
    eq_univ_of_forall fun y => or_iff_not_imp_left.2 fun h =>
      image_mono (prod_mono_right Ioo_subset_Icc_self) (not_not.1 h)
  obtain ⟨φ, -, hφ⟩ := Port.exists_homeomorph_paste
    (hb.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl
    ((isCompact_univ.prod isCompact_Icc).image hb.continuous).isClosed (hcov b) (hcov b') τ f
    (by
      rintro _ hy ⟨p, hp, rfl⟩
      obtain ⟨i, z, rfl⟩ := mem_ends_iff.1 ⟨hp, fun h => hy (mem_image_of_mem b h)⟩
      refine (congrArg (fun y => (τ y : S)) (Subtype.ext (he i z).symm)).trans ?_
      rw [hτ, he']
      exact (hf _ _).symm)
    (by
      rintro y ⟨p, hp, hy⟩
      obtain ⟨i, z, rfl⟩ := mem_ends_iff.1 ⟨hp, fun h => (τ y).2 (hy ▸ mem_image_of_mem b' h)⟩
      rw [← he', ← hτ] at hy
      rw [← τ.injective (Subtype.ext hy), he]
      exact mem_image_of_mem b (mem_ends_iff.2 ⟨i, z, rfl⟩).1)
  have hφb : ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, φ (b (z, t)) = b' (z, t) := fun z t ht =>
    (hφ ⟨_, mem_image_of_mem b ⟨mem_univ z, ht⟩⟩).trans (hf _ _)
  refine ⟨φ, (o.homeomorphPreserves_or_neg o φ).resolve_right fun h => ?_, hφb⟩
  -- a homeomorphism that reverses the orientation changes the sign of the band
  have h1 := ((hasLocalSign_band hb hs 0).comp_homeomorphPreserves
    (hb.continuous.comp (by fun_prop)).continuousAt
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 2)) h).congr
    (g := fun x => b' (Circle.exp (x 0), x 1)) (by
      have h : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) => x 1) 0 := by fun_prop
      filter_upwards [h.preimage_mem_nhds (Icc_mem_nhds (a := -1) (b := 1) (by simp) (by simp))]
        with x hx using hφb _ _ hx)
  obtain ⟨U, hU, hzU, hi⟩ := exists_injOn_band hb' 0
  have h2 := h1.unique hU (hb'.continuous.comp (by fun_prop)).continuousOn hi hzU
    (hasLocalSign_band hb' hs' 0).neg
  rcases hs.eq_one_or_neg_one with rfl | rfl <;> norm_num at h2

end FurtherProofs.InstantonKnot
