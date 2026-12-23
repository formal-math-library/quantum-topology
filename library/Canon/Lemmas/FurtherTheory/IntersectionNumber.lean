/-
Intersection numbers of transverse submanifolds, point by point and through bases.
-/
import Canon.Lemmas.Manifold.Intersection
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq

/-!
# Intersection numbers of transverse submanifolds

The sign of a crossing is the sign of the determinant of the matrix that expresses the image of
a positive basis of the first tangent space followed by the image of a positive basis of the
second one in a positive basis of the ambient tangent space.  For injective maps the pairs of
points with one image are the common points of the two images.  If all these pairs are interior
points and the sources are compact, a transverse pair of complementary dimensions has finitely
many of them, also when the sources have a boundary.

## Main results

* `FurtherTheory.intersectionSign_eq_sign_det`: the sign through bases.
* `FurtherTheory.finite_setOf_eq_of_interior`: finiteness for interior crossings.
* `FurtherTheory.exists_points_intersectionNumber`: the sum over the common points.
* `FurtherTheory.intersectionNumber_subspaces`: two complementary subspaces.
-/

open scoped Manifold Topology
open Module Set Function

noncomputable section

namespace FurtherTheory

open Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]

variable (IA IB IN) in
/-- The images of a family of vectors of the tangent space at `a` followed by the images of a
family of vectors of the tangent space at `b`, as one family indexed by the dimension of the
ambient space. -/
def imageFamily (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) (f : A → N) (g : B → N)
    (a : A) (b : B) (u : Fin (finrank ℝ EA) → EA) (v : Fin (finrank ℝ EB) → EB) :
    Fin (finrank ℝ EN) → EN :=
  fun k => Fin.append (fun i => (show EN from mfderiv IA IN f a (u i)))
    (fun j => (show EN from mfderiv IB IN g b (v j))) (k.cast hdim.symm)

omit [FiniteDimensional ℝ EN] [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IN 1 N] in
/-- The image family is the image of the concatenated basis under the sum of the
differentials. -/
theorem imageFamily_eq (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) (f : A → N)
    (g : B → N) (a : A) (b : B) (bA : Basis (Fin (finrank ℝ EA)) ℝ EA)
    (bB : Basis (Fin (finrank ℝ EB)) ℝ EB) (k : Fin (finrank ℝ EN)) :
    imageFamily IA IB IN hdim f g a b bA bB k =
      sumDeriv IA IB IN f g a b
        (((bA.prod bB).reindex (_root_.Orientation.finSumFinrankEquiv ℝ EA EB))
          (k.cast (by rw [Module.finrank_prod, hdim]))) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k'.cast hdim := ⟨k.cast hdim.symm, by simp⟩
  unfold imageFamily
  induction k using Fin.addCases with
  | left i =>
    rw [Basis.reindex_apply, show (_root_.Orientation.finSumFinrankEquiv ℝ EA EB).symm
        (((Fin.castAdd _ i).cast hdim).cast (by rw [Module.finrank_prod, hdim])) = Sum.inl i from
      (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv]))]
    simp only [Fin.cast_cast, Fin.cast_eq_self, Basis.prod_apply, Sum.elim_inl, comp_apply,
      LinearMap.coe_inl]
    refine (Fin.append_left _ _ i).trans ?_
    rw [sumDeriv_apply]
    exact ((congrArg ((show EN from mfderiv IA IN f a (bA i)) + ·)
      (map_zero (show EB →L[ℝ] EN from mfderiv IB IN g b))).trans (add_zero _)).symm
  | right j =>
    rw [Basis.reindex_apply, show (_root_.Orientation.finSumFinrankEquiv ℝ EA EB).symm
        (((Fin.natAdd _ j).cast hdim).cast (by rw [Module.finrank_prod, hdim])) = Sum.inr j from
      (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv]))]
    simp only [Fin.cast_cast, Fin.cast_eq_self, Basis.prod_apply, Sum.elim_inr, comp_apply,
      LinearMap.coe_inr]
    refine (Fin.append_right _ _ j).trans ?_
    rw [sumDeriv_apply]
    exact ((congrArg (· + (show EN from mfderiv IB IN g b (bB j)))
      (map_zero (show EA →L[ℝ] EN from mfderiv IA IN f a))).trans (zero_add _)).symm

/-- The sign of a pair with one image is the sign of the determinant of the change of basis from
the image of positive bases of the two tangent spaces, first map first, to a positive basis of
the ambient tangent space. -/
theorem intersectionSign_eq_sign_det (oA : Manifold.Orientation IA A)
    (oB : Manifold.Orientation IB B) (oN : Manifold.Orientation IN N)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) {f : A → N} {g : B → N} {a : A} {b : B}
    (hab : f a = g b) {bA : Basis (Fin (finrank ℝ EA)) ℝ EA}
    (hA : bA.orientation = oA.toFun a) {bB : Basis (Fin (finrank ℝ EB)) ℝ EB}
    (hB : bB.orientation = oB.toFun b) {bN : Basis (Fin (finrank ℝ EN)) ℝ EN}
    (hN : bN.orientation = oN.toFun (f a)) :
    intersectionSign oA oB oN f g a b =
      SignType.sign (bN.toMatrix (imageFamily IA IB IN hdim f g a b bA bB)).det := by
  classical
  rw [← Basis.det_apply]
  have hfin : finrank ℝ (EA × EB) = finrank ℝ EN := by rw [Module.finrank_prod, hdim]
  set P := (bA.prod bB).reindex (_root_.Orientation.finSumFinrankEquiv ℝ EA EB) with hP
  have hv : imageFamily IA IB IN hdim f g a b bA bB =
      fun k => sumDeriv IA IB IN f g a b (P (k.cast hfin.symm)) :=
    funext fun k => imageFamily_eq hdim f g a b bA bB k
  by_cases hb : Bijective (sumDeriv IA IB IN f g a b)
  · set L := LinearEquiv.ofBijective _ hb with hL
    set C := (P.map L).reindex (finCongr L.finrank_eq) with hC
    have hCv : (C : Fin (finrank ℝ EN) → EN) = imageFamily IA IB IN hdim f g a b bA bB := by
      rw [hv]
      funext k
      rw [hC, Basis.reindex_apply, Basis.map_apply]
      rfl
    have hkey : _root_.Orientation.congr L
        (_root_.Orientation.prod
          (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a)
          (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b)) = C.orientation := by
      rw [← hA, ← hB, _root_.Orientation.prod_basis_orientation,
        _root_.Orientation.congr_basis_orientation]
    unfold intersectionSign
    rw [dif_pos ⟨hab, hb⟩]
    change (if _root_.Orientation.congr L
        (_root_.Orientation.prod
          (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a)
          (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b)) =
        (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f a))
          then (1 : ℤ) else -1) = _
    rw [hkey, ← hN, ← hCv]
    have hne : bN.det C ≠ 0 := (bN.isUnit_det C).ne_zero
    by_cases hpos : 0 < bN.det C
    · rw [if_pos ((Basis.orientation_eq_iff_det_pos bN C).2 hpos).symm, sign_pos hpos]
      rfl
    · rw [if_neg fun h => hpos ((Basis.orientation_eq_iff_det_pos bN C).1 h.symm),
        sign_neg (lt_of_le_of_ne (not_lt.1 hpos) hne)]
      rfl
  · have hz : bN.det (imageFamily IA IB IN hdim f g a b bA bB) = 0 := by
      by_contra hne
      obtain ⟨-, hspan⟩ := (bN.is_basis_iff_det).2 (Ne.isUnit hne)
      refine hb ?_
      have hsurj : Surjective (sumDeriv IA IB IN f g a b) := by
        rw [← LinearMap.range_eq_top, ← top_le_iff, ← hspan, Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        rw [imageFamily_eq]
        exact ⟨_, rfl⟩
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hsurj, hsurj⟩
    rw [intersectionSign_of_not_bijective hb, hz, sign_zero]
    rfl

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EN]
  [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IN 1 N] in
/-- Transversality through the images of the differentials: they span at every common point. -/
theorem transverse_iff_range_sup_eq_top (f : A → N) (g : B → N) :
    Transverse IA IB IN f g ↔ ∀ a b, f a = g b →
      LinearMap.range (show EA →L[ℝ] EN from mfderiv IA IN f a).toLinearMap ⊔
        LinearMap.range (show EB →L[ℝ] EN from mfderiv IB IN g b).toLinearMap = ⊤ := by
  refine forall₂_congr fun a b => imp_congr_right fun _ => ?_
  rw [← LinearMap.range_coprod, LinearMap.range_eq_top]
  rfl

omit [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IN 1 N] in
/-- For two immersions of complementary dimensions transversality says that the two tangent
subspaces meet in zero only. -/
theorem transverse_iff_range_inf_eq_bot (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN)
    {f : A → N} {g : B → N} (hf : ∀ a, Injective (mfderiv IA IN f a))
    (hg : ∀ b, Injective (mfderiv IB IN g b)) :
    Transverse IA IB IN f g ↔ ∀ a b, f a = g b →
      LinearMap.range (show EA →L[ℝ] EN from mfderiv IA IN f a).toLinearMap ⊓
        LinearMap.range (show EB →L[ℝ] EN from mfderiv IB IN g b).toLinearMap = ⊥ := by
  rw [transverse_iff_range_sup_eq_top]
  refine forall₂_congr fun a b => imp_congr_right fun _ => ?_
  set V := LinearMap.range (show EA →L[ℝ] EN from mfderiv IA IN f a).toLinearMap with hV
  set W := LinearMap.range (show EB →L[ℝ] EN from mfderiv IB IN g b).toLinearMap with hW
  have hVd : finrank ℝ V = finrank ℝ EA := LinearMap.finrank_range_of_inj (hf a)
  have hWd : finrank ℝ W = finrank ℝ EB := LinearMap.finrank_range_of_inj (hg b)
  have h := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [← Submodule.finrank_eq_zero]
  refine ⟨fun htop => ?_, fun hbot => Submodule.eq_top_of_finrank_eq ?_⟩
  · rw [htop, finrank_top] at h
    omega
  · omega

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EN] [IsManifold IA 1 A] [IsManifold IN 1 N] in
/-- At an interior point a map of class `C¹`, written in the charts, is strictly
differentiable. -/
theorem hasStrictFDerivAt_of_interior {f : A → N} (hf : ContMDiff IA IN 1 f) {a : A}
    (ha : IA.IsInteriorPoint a) :
    HasStrictFDerivAt (writtenInExtChartAt IA IN a f)
      (show EA →L[ℝ] EN from mfderiv IA IN f a) (extChartAt IA a a) := by
  have hnhds : range IA ∈ 𝓝 (extChartAt IA a a) := mem_interior_iff_mem_nhds.1 ha
  have h1 : HasStrictFDerivAt (writtenInExtChartAt IA IN a f)
      (fderiv ℝ (writtenInExtChartAt IA IN a f) (extChartAt IA a a)) (extChartAt IA a a) :=
    (((contMDiffAt_iff.1 (hf a)).2).contDiffAt hnhds).hasStrictFDerivAt (by simp)
  have h3 : HasFDerivAt (writtenInExtChartAt IA IN a f)
      (show EA →L[ℝ] EN from mfderiv IA IN f a) (extChartAt IA a a) :=
    (((hf a).mdifferentiableAt (by simp)).hasMFDerivAt.2).hasFDerivAt hnhds
  rwa [h3.fderiv] at h1

omit [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IN 1 N] in
/-- A transverse crossing of interior points is isolated. -/
theorem eventually_eq_of_interior {f : A → N} {g : B → N} (hf : ContMDiff IA IN 1 f)
    (hg : ContMDiff IB IN 1 g) (h : Transverse IA IB IN f g)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) {a : A} {b : B} (hab : f a = g b)
    (ha : IA.IsInteriorPoint a) (hb : IB.IsInteriorPoint b) :
    ∀ᶠ p in 𝓝 (a, b), f p.1 = g p.2 → p = (a, b) := by
  set x : EA × EB := (extChartAt IA a a, extChartAt IB b b) with hx
  set D : EA × EB →L[ℝ] EN :=
    (show EA →L[ℝ] EN from mfderiv IA IN f a).comp (ContinuousLinearMap.fst ℝ EA EB) -
      (show EB →L[ℝ] EN from mfderiv IB IN g b).comp (ContinuousLinearMap.snd ℝ EA EB) with hD
  set F : EA × EB → EN := fun p =>
    writtenInExtChartAt IA IN a f p.1 - writtenInExtChartAt IB IN b g p.2 with hF
  have hFD : HasStrictFDerivAt F D x := by
    exact (HasStrictFDerivAt.comp x (f := Prod.fst) (hasStrictFDerivAt_of_interior hf ha)
      hasStrictFDerivAt_fst).sub (HasStrictFDerivAt.comp x (f := Prod.snd)
        (hasStrictFDerivAt_of_interior hg hb) hasStrictFDerivAt_snd)
  have hsurj : Surjective D := fun w => by
    obtain ⟨⟨u, v⟩, huv⟩ := h a b hab w
    refine ⟨(u, -v), ?_⟩
    rw [sumDeriv_apply] at huv
    show (show EA →L[ℝ] EN from mfderiv IA IN f a) u -
      (show EB →L[ℝ] EN from mfderiv IB IN g b) (-v) = w
    rw [map_neg, sub_neg_eq_add]
    exact huv
  have hfin : finrank ℝ (EA × EB) = finrank ℝ EN := by rw [Module.finrank_prod, hdim]
  let e : (EA × EB) ≃L[ℝ] EN := (LinearEquiv.ofBijective D.toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) hfin).2
      hsurj, hsurj⟩).toContinuousLinearEquiv
  have : CompleteSpace (EA × EB) := FiniteDimensional.complete ℝ (EA × EB)
  have hFe : HasStrictFDerivAt F (e : EA × EB →L[ℝ] EN) x := by
    rw [show (e : EA × EB →L[ℝ] EN) = D from ContinuousLinearMap.ext fun p => rfl]
    exact hFD
  have hinv := hFe.eventually_left_inverse
  have hcont : Filter.Tendsto (fun p : A × B => (extChartAt IA a p.1, extChartAt IB b p.2))
      (𝓝 (a, b)) (𝓝 x) :=
    ((continuousAt_extChartAt a).comp (f := Prod.fst) (x := (a, b)) continuousAt_fst).prodMk
      ((continuousAt_extChartAt b).comp (f := Prod.snd) (x := (a, b)) continuousAt_snd)
  filter_upwards [hcont.eventually hinv,
    prod_mem_nhds (extChartAt_source_mem_nhds (I := IA) a)
      (extChartAt_source_mem_nhds (I := IB) b)] with p hp hps hpab
  have hx0 : F x = 0 := by
    simp only [hF, hx, writtenInExtChartAt, comp_apply, (extChartAt IA a).left_inv
      (mem_extChartAt_source a), (extChartAt IB b).left_inv (mem_extChartAt_source b)]
    rw [hab, sub_self]
  have hp0 : F (extChartAt IA a p.1, extChartAt IB b p.2) = 0 := by
    simp only [hF, writtenInExtChartAt, comp_apply, (extChartAt IA a).left_inv hps.1,
      (extChartAt IB b).left_inv hps.2]
    rw [hab, hpab, sub_self]
  have hxi := hinv.self_of_nhds
  rw [hp0] at hp
  rw [hx0] at hxi
  have hpx := hp.symm.trans hxi
  exact Prod.ext ((extChartAt IA a).injOn hps.1 (mem_extChartAt_source a) (congrArg Prod.fst hpx))
    ((extChartAt IB b).injOn hps.2 (mem_extChartAt_source b) (congrArg Prod.snd hpx))

omit [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IN 1 N] in
/-- Transverse maps of complementary dimensions with compact sources, all of whose crossings are
interior points, have finitely many crossings. -/
theorem finite_setOf_eq_of_interior [CompactSpace A] [CompactSpace B] [T2Space N] {f : A → N}
    {g : B → N} (hf : ContMDiff IA IN 1 f) (hg : ContMDiff IB IN 1 g)
    (h : Transverse IA IB IN f g) (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN)
    (hint : ∀ a b, f a = g b → IA.IsInteriorPoint a ∧ IB.IsInteriorPoint b) :
    {p : A × B | f p.1 = g p.2}.Finite := by
  have hclosed : IsClosed {p : A × B | f p.1 = g p.2} :=
    isClosed_eq (hf.continuous.comp continuous_fst) (hg.continuous.comp continuous_snd)
  refine hclosed.isCompact.finite ⟨discreteTopology_iff_singleton_mem_nhds.2 fun p => ?_⟩
  obtain ⟨⟨a, b⟩, hab⟩ := p
  have h' := eventually_eq_of_interior hf hg h hdim hab (hint a b hab).1 (hint a b hab).2
  filter_upwards [continuous_subtype_val.continuousAt.eventually h'] with q hq
  exact Subtype.ext (hq q.2)

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EN]
  [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IN 1 N] in
/-- If the boundary of the first manifold goes to the boundary and the second manifold, without
boundary, to the interior, all crossings are interior points. -/
theorem interior_of_proper [BoundarylessManifold IB B] {f : A → N} {g : B → N}
    (hfbd : ∀ a, IA.IsBoundaryPoint a → IN.IsBoundaryPoint (f a))
    (hgint : ∀ b, IN.IsInteriorPoint (g b)) (a : A) (b : B) (hab : f a = g b) :
    IA.IsInteriorPoint a ∧ IB.IsInteriorPoint b := by
  refine ⟨?_, BoundarylessManifold.isInteriorPoint⟩
  rw [IA.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hbd
  have h1 := hfbd a hbd
  rw [hab] at h1
  exact (IN.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hgint b) h1

/-- A sum of signs is congruent modulo two to the number of its terms. -/
theorem sum_modEq_card {ι : Type*} (s : Finset ι) (ε : ι → ℤ)
    (h : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) : ∑ i ∈ s, ε i ≡ (s.card : ℤ) [ZMOD 2] := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Int.ModEq, Finset.sum_int_mod,
    Finset.sum_int_mod s 2 fun i => ((1 : ℕ) : ℤ)]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rcases h i hi with h' | h' <;> simp [h']

/-- For two injective transverse maps of complementary dimensions all of whose crossings are
interior points of compact sources, the common points of the two images are finitely many, each
has a sign `1` or `-1` given through bases, the intersection number is the sum of these signs,
and it is congruent modulo two to the number of common points. -/
theorem exists_points_intersectionNumber [CompactSpace A] [CompactSpace B] [T2Space N]
    (oA : Manifold.Orientation IA A) (oB : Manifold.Orientation IB B)
    (oN : Manifold.Orientation IN N) {f : A → N} {g : B → N} (hf : ContMDiff IA IN 1 f)
    (hg : ContMDiff IB IN 1 g) (hfi : Injective f) (hgi : Injective g)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) (h : Transverse IA IB IN f g)
    (hint : ∀ a b, f a = g b → IA.IsInteriorPoint a ∧ IB.IsInteriorPoint b) :
    ∃ (s : Finset N) (ε : N → ℤ), (s : Set N) = range f ∩ range g ∧
      (∀ p ∈ s, ε p = 1 ∨ ε p = -1) ∧
      (∀ a b, f a = g b → ∀ (bA : Basis (Fin (finrank ℝ EA)) ℝ EA)
        (bB : Basis (Fin (finrank ℝ EB)) ℝ EB) (bN : Basis (Fin (finrank ℝ EN)) ℝ EN),
        bA.orientation = oA.toFun a → bB.orientation = oB.toFun b →
        bN.orientation = oN.toFun (f a) →
        ε (f a) = SignType.sign (bN.toMatrix (imageFamily IA IB IN hdim f g a b bA bB)).det) ∧
      intersectionNumber oA oB oN f g = ∑ p ∈ s, ε p ∧
      intersectionNumber oA oB oN f g ≡ (s.card : ℤ) [ZMOD 2] := by
  classical
  have hfin := finite_setOf_eq_of_interior hf hg h hdim hint
  set S := {p : A × B | f p.1 = g p.2} with hS
  have hinj : Injective fun q : S => f q.1.1 := fun q q' hqq => by
    have h1 : q.1.1 = q'.1.1 := hfi hqq
    have h2 : q.1.2 = q'.1.2 := hgi ((q.2.symm.trans hqq).trans q'.2)
    exact Subtype.ext (Prod.ext h1 h2)
  set ε : N → ℤ := Function.extend (β := N) (fun q : S => f q.1.1)
    (fun q : S => intersectionSign oA oB oN f g q.1.1 q.1.2) (fun _ => 0) with hε
  have hεval : ∀ a b, f a = g b → ε (f a) = intersectionSign oA oB oN f g a b := fun a b hab =>
    hinj.extend_apply _ (fun _ => 0) ⟨(a, b), hab⟩
  set s : Finset N := hfin.toFinset.image fun p => f p.1 with hs
  have hmem : ∀ p, p ∈ s ↔ p ∈ range f ∩ range g := fun p => by
    simp only [hs, Finset.mem_image, Set.Finite.mem_toFinset, Prod.exists, mem_inter_iff,
      mem_range, hS, mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨⟨a, rfl⟩, b, hab.symm⟩
    · rintro ⟨⟨a, rfl⟩, b, hb⟩
      exact ⟨a, b, hb.symm, rfl⟩
  have hone : ∀ p ∈ s, ε p = 1 ∨ ε p = -1 := fun p hp => by
    obtain ⟨⟨a, rfl⟩, b, hb⟩ := (hmem p).1 hp
    rw [hεval a b hb.symm]
    exact h.intersectionSign_eq_one_or oA oB oN hdim hb.symm
  have hsum : intersectionNumber oA oB oN f g = ∑ p ∈ s, ε p := by
    rw [intersectionNumber_eq_sum oA oB oN f g hfin.toFinset fun p hp =>
      intersectionSign_of_ne fun hpe => hp (hfin.mem_toFinset.2 hpe), hs, Finset.sum_image]
    · exact Finset.sum_congr rfl fun p hp => (hεval p.1 p.2 (hfin.mem_toFinset.1 hp)).symm
    · intro p hp q hq hpq
      have hp' : f p.1 = g p.2 := hfin.mem_toFinset.1 hp
      have hq' : f q.1 = g q.2 := hfin.mem_toFinset.1 hq
      exact congrArg Subtype.val (@hinj ⟨p, hp'⟩ ⟨q, hq'⟩ hpq)
  refine ⟨s, ε, Set.ext fun p => hmem p, hone, fun a b hab bA bB bN hA hB hN => ?_, hsum, ?_⟩
  · rw [hεval a b hab]
    exact intersectionSign_eq_sign_det oA oB oN hdim hab hA hB hN
  · rw [hsum]
    exact sum_modEq_card s ε hone

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EN] in
/-- The intersection number of the inclusions of two complementary subspaces of a
finite-dimensional oriented space is `1` or `-1`: the sign of the determinant of the change of
basis from positive bases of the two subspaces to a positive basis of the space. -/
theorem intersectionNumber_subspaces {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (V W : Submodule ℝ Z)
    (hdim : finrank ℝ V + finrank ℝ W = finrank ℝ Z) (hVW : V ⊓ W = ⊥)
    (bV : Basis (Fin (finrank ℝ V)) ℝ V) (bW : Basis (Fin (finrank ℝ W)) ℝ W)
    (bZ : Basis (Fin (finrank ℝ Z)) ℝ Z) :
    let m := bZ.toMatrix fun k =>
      Fin.append (fun i => (bV i : Z)) (fun j => (bW j : Z)) (k.cast hdim.symm)
    intersectionNumber (Manifold.Orientation.ofModel 𝓘(ℝ, V) bV.orientation)
        (Manifold.Orientation.ofModel 𝓘(ℝ, W) bW.orientation)
        (Manifold.Orientation.ofModel 𝓘(ℝ, Z) bZ.orientation) V.subtypeL W.subtypeL =
      SignType.sign m.det ∧ m.det ≠ 0 := by
  intro m
  have hdV : ∀ v, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Z) V.subtypeL v = V.subtypeL := fun v => by
    rw [mfderiv_eq_fderiv, V.subtypeL.fderiv]
  have hdW : ∀ w, mfderiv 𝓘(ℝ, W) 𝓘(ℝ, Z) W.subtypeL w = W.subtypeL := fun w => by
    rw [mfderiv_eq_fderiv, W.subtypeL.fderiv]
  have hfam : imageFamily 𝓘(ℝ, V) 𝓘(ℝ, W) 𝓘(ℝ, Z) hdim V.subtypeL W.subtypeL 0 0 bV bW =
      fun k => Fin.append (fun i => (bV i : Z)) (fun j => (bW j : Z)) (k.cast hdim.symm) := by
    funext k
    unfold imageFamily
    simp only [hdV, hdW]
    rfl
  have hone : ∀ (v : V) (w : W), V.subtypeL v = W.subtypeL w → v = 0 ∧ w = 0 := fun v w hvw => by
    have hvw' : (v : Z) = (w : Z) := hvw
    have hv : (v : Z) ∈ V ⊓ W := ⟨v.2, hvw' ▸ w.2⟩
    rw [hVW, Submodule.mem_bot] at hv
    exact ⟨Subtype.ext hv, Subtype.ext (hvw'.symm.trans hv)⟩
  have hsign : intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, V) bV.orientation)
      (Manifold.Orientation.ofModel 𝓘(ℝ, W) bW.orientation)
      (Manifold.Orientation.ofModel 𝓘(ℝ, Z) bZ.orientation) V.subtypeL W.subtypeL 0 0 =
        SignType.sign m.det := by
    rw [intersectionSign_eq_sign_det _ _ _ hdim (by simp) (bA := bV) rfl (bB := bW) rfl
      (bN := bZ) rfl, hfam]
  refine ⟨?_, fun hzero => ?_⟩
  · rw [intersectionNumber_eq_single _ _ _ 0 0 hone, hsign]
  · have htr : Transverse 𝓘(ℝ, V) 𝓘(ℝ, W) 𝓘(ℝ, Z) V.subtypeL W.subtypeL := by
      rw [transverse_linear_iff]
      have h := Submodule.finrank_sup_add_finrank_inf_eq V W
      rw [hVW, finrank_bot] at h
      simpa using Submodule.eq_top_of_finrank_eq (show finrank ℝ ↥(V ⊔ W) = finrank ℝ Z by omega)
    rcases htr.intersectionSign_eq_one_or (Manifold.Orientation.ofModel 𝓘(ℝ, V) bV.orientation)
      (Manifold.Orientation.ofModel 𝓘(ℝ, W) bW.orientation)
      (Manifold.Orientation.ofModel 𝓘(ℝ, Z) bZ.orientation) hdim (a := 0) (b := 0) (by simp)
      with h | h <;>
    · rw [hsign, hzero, sign_zero] at h
      simp at h

end FurtherTheory
