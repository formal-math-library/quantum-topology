/-
The curves of the fibres of genus one as knots on the surface of the splitting of genus two.
-/
import Canon.Lemmas.FloerLinks.Greene.Fibre.Interior
import Canon.Lemmas.FloerLinks.Greene.Fibre.Plumbing
import Canon.Lemmas.FloerLinks.Greene.Fibre.Readings
import Canon.Lemmas.FloerLinks.Greene.Fibre.Shear
import Canon.Lemmas.FloerLinks.Greene.Recognition.LinkingSides
import Canon.Lemmas.Manifold3.SmoothHeegaard

/-!
# Knots on the fibres of genus one

A punctured torus of the standard surface which misses the two side circles gives, by its first
circle, a knot on the surface of the splitting of the sphere of genus two.  Its surface off the
knot carries both fundamental groups, by the side circles.  If the two circles of the torus come
from the two arms by a change of coordinates, their classes form a free basis on either side, so
the knot is primitive, and their windings are the combinations of those of the arms.

## Main definitions

* `FloerLinks.Greene.Fibre.torusKnot`: the knot.

## Main results

* `FloerLinks.Greene.Fibre.exists_knot_classes`: for every pair of vectors of determinant one, a
  knot with these classes, primitive on both sides, whose complement in the surface carries both
  groups.
-/

open Set Metric Function Manifold3 Manifold3.TunnelOne
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FloerLinks.Greene.Fibre

attribute [local instance] Knot.SphereTunnel.fact_finrank

open Knot.SphereTunnel (S3)

variable {sa sb : ℤ} {Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {C : Set (EuclideanSpace ℝ (Fin 3))}

/-- A periodic immersion of the punctured plane into the standard surface off `C`, injective
modulo the lattice and based at `(1, 0, 0)`. -/
structure IsPuncturedTorus (C : Set (EuclideanSpace ℝ (Fin 3)))
    (Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ Q puncturedPlane
  periodic : ∀ m n p, Q (latticeShift m n p) = Q p
  mem : ∀ p ∈ puncturedPlane, Q p ∈ Surface.standard 2 ∧ Q p ∉ C
  injective_fderiv : ∀ p ∈ puncturedPlane, Injective (fderiv ℝ Q p)
  injective : ∀ p ∈ puncturedPlane, ∀ q ∈ puncturedPlane, Q p = Q q →
    ∃ m n, p = latticeShift m n q
  base : Q 0 = !₂[1, 0, 0]

/-- A punctured torus stays one after a change of coordinates. -/
theorem IsPuncturedTorus.comp (hQ : IsPuncturedTorus C Q) {T : ℝ × ℝ → ℝ × ℝ}
    (hT : IsPlaneChange T) : IsPuncturedTorus C (Q ∘ T) where
  contDiffOn := hQ.contDiffOn.comp hT.contDiff.contDiffOn fun p hp => (hT.mem_iff p).2 hp
  periodic m n p := by
    obtain ⟨a, b, h⟩ := (hT.lattice_iff (latticeShift m n p) p).2 ⟨m, n, rfl⟩
    rw [comp_apply, comp_apply, h, hQ.periodic]
  mem p hp := hQ.mem _ ((hT.mem_iff p).2 hp)
  injective_fderiv p hp := by
    rw [fderiv_comp p ((hQ.contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds
      ((hT.mem_iff p).2 hp))).differentiableAt (by simp))
      (hT.contDiff.differentiable (by simp) p)]
    exact (hQ.injective_fderiv _ ((hT.mem_iff p).2 hp)).comp (hT.injective_fderiv p)
  injective p hp q hq h :=
    (hT.lattice_iff p q).1 (hQ.injective _ ((hT.mem_iff p).2 hp) _ ((hT.mem_iff q).2 hq) h)
  base := by rw [comp_apply, hT.map_zero, hQ.base]

/-- The first axis is in the punctured plane. -/
theorem mk_zero_mem (t : ℝ) : ((t, 0) : ℝ × ℝ) ∈ puncturedPlane := by
  norm_num [puncturedPlane]

/-- The second axis is in the punctured plane. -/
theorem zero_mk_mem (t : ℝ) : ((0, t) : ℝ × ℝ) ∈ puncturedPlane := by
  norm_num [puncturedPlane]

/-- The curve of the first circle, on the sphere. -/
def torusKnot (hQ : IsPuncturedTorus C Q) : Knot.Link (𝓡 3) S3 1 where
  toFun _ t := exteriorMap (Q (t, 0))
  contMDiff' _ t := by
    refine ((isLocalDiffeomorphAt_exteriorMap (smoothHandlebody_subset_exteriorDomain
      (le_of_eq (hQ.mem _ (mk_zero_mem t)).1))).contMDiffAt).comp
        (g := exteriorMap) (f := fun u : ℝ => Q (u, 0)) t ?_
    exact ((hQ.contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds (mk_zero_mem t))).comp t
      (contDiff_id.prodMk contDiff_const).contDiffAt).contMDiffAt
  periodic' _ t := by
    show exteriorMap (Q (t + 2 * π, 0)) = exteriorMap (Q (t, 0))
    rw [show (t + 2 * π, (0 : ℝ)) = latticeShift 1 0 (t, 0) by simp [latticeShift], hQ.periodic]
  mfderiv_ne_zero' _ t := by
    have hd := isLocalDiffeomorphAt_exteriorMap (smoothHandlebody_subset_exteriorDomain
      (le_of_eq (hQ.mem _ (mk_zero_mem t)).1))
    have hc : HasDerivAt (fun u => Q (u, 0)) (fderiv ℝ Q (t, 0) (1, 0)) t :=
      (((hQ.contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds (mk_zero_mem t))
        ).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
    have hcomp := (hd.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      hc.hasFDerivAt.hasMFDerivAt
    intro h
    replace h : mfderiv 𝓘(ℝ) (𝓡 3) (exteriorMap ∘ fun u => Q (u, 0)) t = 0 := h
    rw [hcomp.mfderiv] at h
    have h1 := DFunLike.congr_fun h (1 : ℝ)
    have he := (hd.mfderivToContinuousLinearEquiv (by simp)).injective
    have h0 : ((1 : ℝ) • fderiv ℝ Q (t, 0) (1, 0)) = 0 := he (h1.trans (map_zero _).symm)
    rw [one_smul] at h0
    have := hQ.injective_fderiv _ (mk_zero_mem t) (h0.trans (map_zero _).symm)
    simp at this
  injective' i j s t h := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    have hdom : ∀ u, Q (u, 0) ∈ exteriorDomain := fun u =>
      smoothHandlebody_subset_exteriorDomain (le_of_eq (hQ.mem _ (mk_zero_mem u)).1)
    obtain ⟨m, n, hmn⟩ := hQ.injective _ (mk_zero_mem s) _ (mk_zero_mem t)
      (injOn_exteriorMap (hdom s) (hdom t) h)
    simp only [latticeShift, Prod.mk.injEq] at hmn
    exact ⟨m, by linarith [hmn.1]⟩

/-- The knot is the image of the first circle. -/
theorem torusKnot_apply (hQ : IsPuncturedTorus C Q) (t : ℝ) :
    torusKnot hQ 0 t = exteriorMap (Q (t, 0)) := rfl

/-- The knot lies on the surface of the splitting. -/
theorem torusKnot_mem (hQ : IsPuncturedTorus C Q) (t : ℝ) :
    torusKnot hQ 0 t ∈ sideOne ∧ torusKnot hQ 0 t ∈ sideTwo :=
  exteriorMap_mem_inter (hQ.mem _ (mk_zero_mem t)).1

/-- The knot misses the image of the avoided set. -/
theorem notMem_torusKnot (hQ : IsPuncturedTorus C Q) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ Surface.standard 2) (hqC : q ∈ C) : exteriorMap q ∉ (torusKnot hQ).carrier := by
  intro h
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
  rw [Subsingleton.elim i 0, torusKnot_apply] at ht
  exact (hQ.mem _ (mk_zero_mem t)).2 (injOn_exteriorMap
    (smoothHandlebody_subset_exteriorDomain (le_of_eq (hQ.mem _ (mk_zero_mem t)).1))
    (smoothHandlebody_subset_exteriorDomain (le_of_eq hq)) ht ▸ hqC)

/-! ### The torus in one side -/

variable {H : Set S3} (hH : ∀ q ∈ Surface.standard 2, exteriorMap q ∈ H)

/-- The torus as a map into a side. -/
def sideMap (Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ) : H :=
  open Classical in
  if h : Q p ∈ Surface.standard 2 then ⟨exteriorMap (Q p), hH _ h⟩
  else ⟨exteriorMap !₂[1, 0, 0], hH _ (crossing_mem 1 (.inl rfl))⟩

/-- On the punctured plane the map into a side is the torus followed by the exterior map. -/
theorem coe_sideMap (hQ : IsPuncturedTorus C Q) {p : ℝ × ℝ} (hp : p ∈ puncturedPlane) :
    (sideMap hH Q p : S3) = exteriorMap (Q p) := by
  rw [sideMap, dif_pos (hQ.mem p hp).1]

/-- The torus gives a map of the punctured torus into a side. -/
theorem isTorusMap_sideMap (hQ : IsPuncturedTorus C Q) :
    IsTorusMap (sideMap hH Q) ⟨exteriorMap !₂[1, 0, 0], hH _ (crossing_mem 1 (.inl rfl))⟩ := by
  refine ⟨?_, fun m n p => ?_, ?_⟩
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := fun p => exteriorMap (Q p)) (fun p hp => ?_)
      fun p hp => coe_sideMap hH hQ hp
    exact ((isLocalDiffeomorphAt_exteriorMap (smoothHandlebody_subset_exteriorDomain
      (le_of_eq (hQ.mem p hp).1))).contMDiffAt.continuousAt).comp_continuousWithinAt
        (hQ.contDiffOn.continuousOn p hp)
  · unfold sideMap
    split_ifs with h1 h2 h2 <;> rw [hQ.periodic] at h1 <;>
      first | (exact Subtype.ext (congrArg exteriorMap (hQ.periodic m n p))) | contradiction
  · refine Subtype.ext ?_
    rw [coe_sideMap hH hQ (show (0 : ℝ × ℝ) ∈ puncturedPlane by norm_num [puncturedPlane]),
      hQ.base]

/-- The first circle is the knot. -/
theorem isPrimitiveCurve_torusKnot (hQ : IsPuncturedTorus C Q)
    (h : IsFreeGroup.IsPrimitiveElement (axisClass (isTorusMap_sideMap hH hQ) 0)) :
    IsPrimitiveCurve H (torusKnot hQ) := by
  have key : ∀ {y : H} (p : Path y y) (hk : ∀ t, torusKnot hQ 0 t ∈ H),
      (∀ s : I, (p s : S3) = torusKnot hQ 0 (2 * π * s)) →
      IsFreeGroup.IsPrimitiveElement
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) →
      IsPrimitiveCurve H (torusKnot hQ) := by
    intro y p hk hp hprim
    have hy : y = ⟨torusKnot hQ 0 0, hk 0⟩ := Subtype.ext (by
      rw [← p.source, hp]
      simp)
    subst hy
    refine ⟨hk, ?_⟩
    have e : curveLoop H (torusKnot hQ) hk = p := Path.ext (funext fun s => Subtype.ext (hp s).symm)
    rw [e]
    exact hprim
  refine key (axisLoop (isTorusMap_sideMap hH hQ) 0) (fun t => hH _ (hQ.mem _ (mk_zero_mem t)).1)
    (fun s => ?_) h
  show (sideMap hH Q (axisPoint 0 s) : S3) = _
  rw [coe_sideMap hH hQ (axisPoint_mem 0 s)]
  rfl

/-- A free basis on the arms, read as classes of circles. -/
theorem exists_equiv_axisClass {Y : Type} [TopologicalSpace Y] {F : ℝ × ℝ → Y} {y : Y}
    (hF : IsTorusMap F y) (A B : C(ℝ, Y)) (hA : ∀ t, A t = F (t, 0)) (hB : ∀ t, B t = F (0, t))
    (h : ∀ (pA : Periodic A (2 * π)) (pB : Periodic B (2 * π)) (hAB : A 0 = B 0),
      ∃ e : FreeGroup (Fin 2) ≃* FundamentalGroup Y (A 0),
        e (FreeGroup.of 0) =
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodLoop A pA)) ∧
          e (FreeGroup.of 1) = FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((periodLoop B pB).cast hAB hAB))) :
    ∃ e : FreeGroup (Fin 2) ≃* FundamentalGroup Y y, ∀ i, e (FreeGroup.of i) = axisClass hF i := by
  obtain rfl : y = A 0 := by rw [hA, ← hF.base]; rfl
  have pA : Periodic A (2 * π) := fun t => by
    rw [hA, hA, show (t + 2 * π, (0 : ℝ)) = latticeShift 1 0 (t, 0) by simp [latticeShift],
      hF.periodic]
  have pB : Periodic B (2 * π) := fun t => by
    rw [hB, hB, show ((0 : ℝ), t + 2 * π) = latticeShift 0 1 (0, t) by simp [latticeShift],
      hF.periodic]
  obtain ⟨e, e0, e1⟩ := h pA pB (by rw [hA, hB])
  refine ⟨e, fun i => ?_⟩
  fin_cases i
  · exact e0.trans (congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (Path.ext (funext fun s => hA _)))
  · exact e1.trans (congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (Path.ext (funext fun s => hB _)))

/-- The classes of changed circles in a free basis on the arms: the first is primitive. -/
theorem isPrimitiveElement_axisClass_comp {Y : Type} [TopologicalSpace Y] {F : ℝ × ℝ → Y} {y : Y}
    (hF : IsTorusMap F y) {T : ℝ × ℝ → ℝ × ℝ} (hT : IsPlaneChange T)
    (φ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2))
    (hφ : ∀ i, axisClass (hF.comp hT) i = FreeGroup.lift (axisClass hF) (φ (FreeGroup.of i)))
    (he : ∃ e : FreeGroup (Fin 2) ≃* FundamentalGroup Y y,
      ∀ i, e (FreeGroup.of i) = axisClass hF i) :
    IsFreeGroup.IsPrimitiveElement (axisClass (hF.comp hT) 0) := by
  obtain ⟨e, he⟩ := he
  have hl : FreeGroup.lift (axisClass hF) = e.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun i => by simp [he]
  exact ⟨Fin 2, .ofRepr (φ.trans e).symm, 0, by rw [hφ, hl]; rfl⟩

/-- The windings of changed circles are the combinations of those of the arms. -/
theorem hasWinding_comp {Y : Type} [TopologicalSpace Y] {F : ℝ × ℝ → Y} {y : Y}
    (hF : IsTorusMap F y) {T : ℝ × ℝ → ℝ × ℝ} (hT : IsPlaneChange T)
    {φ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)} {v : ℤ × ℤ}
    (hφ : axisClass (hF.comp hT) 0 = FreeGroup.lift (axisClass hF) (φ (FreeGroup.of 0)))
    (hv : exponentSums (φ (FreeGroup.of 0)) = Multiplicative.ofAdd v) (Θ : C(Y, Circle)) {a b : ℤ}
    (ha : HasWinding (fun t => Θ (F (t, 0))) a) (hb : HasWinding (fun t => Θ (F (0, t))) b) :
    HasWinding (fun t => Θ (F (T (t, 0)))) (v.1 * a + v.2 * b) := by
  have key : ∀ {G : ℝ × ℝ → Y} (hG : IsTorusMap G y) (i : Fin 2) (c : ℝ → ℝ × ℝ)
      (_ : Continuous c) (_ : ∀ t, c t ∈ puncturedPlane) (_ : ∀ s, c (2 * π * s) = axisPoint i s)
      (d : ℤ), HasWinding (fun t => Θ (G (c t))) d ↔
        windingHom Θ y (axisClass hG i) = Multiplicative.ofAdd d := by
    intro G hG i c hc hcm hcs d
    exact hasWinding_iff_fundamentalGroupEquiv
      (Θ.continuous.comp (hG.continuousOn.comp_continuous hc hcm))
      ((axisLoop hG i).map Θ.continuous) (fun s => by
        show Θ (G (axisPoint i s)) = Θ (G (c (2 * π * s))); rw [hcs]) d
  have k0 := key hF 0 (fun t => (t, 0)) (by fun_prop) mk_zero_mem
    (fun s => by simp [axisPoint]) a
  have k1 := key hF 1 (fun t => (0, t)) (by fun_prop) zero_mk_mem
    (fun s => by simp [axisPoint]) b
  have k := key (hF.comp hT) 0 (fun t => (t, 0)) (by fun_prop) mk_zero_mem
    (fun s => by simp [axisPoint]) (v.1 * a + v.2 * b)
  let f : ℤ × ℤ →+ ℤ :=
    AddMonoidHom.mk' (fun p => p.1 * a + p.2 * b) fun p q => by simp; ring
  have h : (windingHom Θ y).comp (FreeGroup.lift (axisClass hF)) =
      (AddMonoidHom.toMultiplicative f).comp exponentSums := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    fin_cases i
    · simpa [f] using k0.1 ha
    · simpa [f] using k1.1 hb
  refine k.2 ?_
  rw [hφ]
  exact (DFunLike.congr_fun h _).trans (by simp [hv, f])

/-! ### The surface off the knot -/

/-- The side circles lie off the knot, so its complement in the surface carries the group of a
side on which they generate. -/
theorem surjective_of_sides (hQ : IsPuncturedTorus C Q)
    (hfr : ∀ q ∈ Surface.standard 2, exteriorMap q ∈ frontier H)
    (hHcl : frontier H ⊆ H) {c d : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Continuous c)
    (hd : Continuous d) (hcm : ∀ t, c t ∈ Surface.standard 2 ∧ c t ∈ C)
    (hdm : ∀ t, d t ∈ Surface.standard 2 ∧ d t ∈ C) (hcp : Periodic c (2 * π))
    (hdp : Periodic d (2 * π)) (hcd : c 0 = d 0)
    (h : ∀ (A B : C(ℝ, H)), (∀ t, (A t : S3) = exteriorMap (c t)) →
      (∀ t, (B t : S3) = exteriorMap (d t)) →
      ∀ (pA : Periodic A (2 * π)) (pB : Periodic B (2 * π)) (hAB : A 0 = B 0),
      ∃ e : FreeGroup (Fin 2) ≃* FundamentalGroup H (A 0),
        e (FreeGroup.of 0) =
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodLoop A pA)) ∧
          e (FreeGroup.of 1) = FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((periodLoop B pB).cast hAB hAB))) :
    ∃ (hsub : frontier H \ (torusKnot hQ).carrier ⊆ H)
      (x : ↥(frontier H \ (torusKnot hQ).carrier)),
      Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
          C(↥(frontier H \ (torusKnot hQ).carrier), H)) x) := by
  have hsub : frontier H \ (torusKnot hQ).carrier ⊆ H := sdiff_subset.trans hHcl
  have lift : ∀ {e : ℝ → EuclideanSpace ℝ (Fin 3)}, Continuous e →
      (∀ t, e t ∈ Surface.standard 2 ∧ e t ∈ C) → Periodic e (2 * π) →
      ∃ A : C(ℝ, ↥(frontier H \ (torusKnot hQ).carrier)),
        Periodic A (2 * π) ∧ ∀ t, (A t : S3) = exteriorMap (e t) := fun {e} he hem hep =>
    ⟨⟨fun t => ⟨exteriorMap (e t), hfr _ (hem t).1, notMem_torusKnot hQ (hem t).1 (hem t).2⟩,
      (continuous_iff_continuousAt.2 fun t =>
        (isLocalDiffeomorphAt_exteriorMap (smoothHandlebody_subset_exteriorDomain
          (le_of_eq (hem t).1))).contMDiffAt.continuousAt.comp he.continuousAt).subtype_mk _⟩,
      fun t => Subtype.ext (congrArg exteriorMap (hep t)), fun _ => rfl⟩
  obtain ⟨A, pA, hA⟩ := lift hc hcm hcp
  obtain ⟨B, pB, hB⟩ := lift hd hdm hdp
  have hAB : A 0 = B 0 := Subtype.ext (by rw [hA, hB, hcd])
  set incl : C(↥(frontier H \ (torusKnot hQ).carrier), H) :=
    ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  obtain ⟨e, e0, e1⟩ := h (incl.comp A) (incl.comp B) hA hB (fun t => congrArg incl (pA t))
    (fun t => congrArg incl (pB t)) (congrArg incl hAB)
  refine ⟨hsub, A 0, ?_⟩
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← Subgroup.map_top_of_surjective e.toMonoidHom
    e.surjective, ← FreeGroup.closure_range_of, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  fin_cases i
  · exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodLoop A pA)), e0.symm⟩
  · exact ⟨FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((periodLoop B pB).cast hAB hAB)), e1.symm⟩

/-! ### Knots of all classes -/

/-- **A knot for every primitive class of the fibre.**  It is primitive on both sides, its
complement in the surface carries both groups, and every circle map of a side winds on it the
combination of its windings on the arms. -/
theorem exists_knot_classes (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1) {v w : ℤ × ℤ}
    (hvw : v.1 * w.2 - v.2 * w.1 = 1) :
    ∃ k : Knot.Link (𝓡 3) S3 1, (∀ t, k 0 t ∈ sideOne ∧ k 0 t ∈ sideTwo) ∧
      IsPrimitiveCurve sideTwo k ∧ IsPrimitiveCurve sideOne k ∧
      (∃ (hsub : frontier sideTwo \ k.carrier ⊆ sideTwo) (x : ↥(frontier sideTwo \ k.carrier)),
        Surjective (FundamentalGroup.map
          (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
            C(↥(frontier sideTwo \ k.carrier), sideTwo)) x)) ∧
      (∃ (hsub : frontier sideOne \ k.carrier ⊆ sideOne) (x : ↥(frontier sideOne \ k.carrier)),
        Surjective (FundamentalGroup.map
          (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
            C(↥(frontier sideOne \ k.carrier), sideOne)) x)) ∧
      ∀ (H : Set S3), (∀ q ∈ Surface.standard 2, exteriorMap q ∈ H) → ∀ (Θ : C(H, Circle))
        (A B : C(ℝ, H)), (∀ t, (A t : S3) = exteriorMap (armA sa t)) →
        (∀ t, (B t : S3) = exteriorMap (armB sb t)) → ∀ {a b : ℤ},
        HasWinding (fun t => Θ (A t)) a → HasWinding (fun t => Θ (B t)) b →
        ∀ hk : ∀ t, k 0 t ∈ H, HasWinding (fun t => Θ ⟨k 0 t, hk t⟩) (v.1 * a + v.2 * b) := by
  obtain ⟨Q, hs, hp, hm, hd, hi, hax⟩ :=
    exists_fibre_plumbing (sq_cast_eq_one ha).1 (sq_cast_eq_one hb).1
  have hQ : IsPuncturedTorus (range (sideA (-(sa : ℝ))) ∪ range (sideB (-(sb : ℝ)))) Q :=
    ⟨hs, hp, hm, hd, hi, ((hax 0).1.trans (arm_zero (sa : ℝ) (sb : ℝ)).1)⟩
  obtain ⟨T, hT, φ, hv, -, hφ⟩ := exists_planeChange hvw
  have hQ' := hQ.comp hT
  have hA : ∀ {H : Set S3} (hH : ∀ q ∈ Surface.standard 2, exteriorMap q ∈ H) (t : ℝ),
      (sideMap hH Q (t, 0) : S3) = exteriorMap (armA sa t) ∧
        (sideMap hH Q (0, t) : S3) = exteriorMap (armB sb t) := fun hH t =>
    ⟨by rw [coe_sideMap hH hQ (mk_zero_mem t), (hax t).1],
      by rw [coe_sideMap hH hQ (zero_mk_mem t), (hax t).2]⟩
  have hcont : ∀ {H : Set S3} (hH : ∀ q ∈ Surface.standard 2, exteriorMap q ∈ H),
      (Continuous fun t => sideMap hH Q (t, 0)) ∧ Continuous fun t => sideMap hH Q (0, t) :=
    fun hH => ⟨(isTorusMap_sideMap hH hQ).continuousOn.comp_continuous (by fun_prop) mk_zero_mem,
      (isTorusMap_sideMap hH hQ).continuousOn.comp_continuous (by fun_prop) zero_mk_mem⟩
  have prim : ∀ {H : Set S3} (hH : ∀ q ∈ Surface.standard 2, exteriorMap q ∈ H),
      (∀ (A B : C(ℝ, H)), (∀ t, (A t : S3) = exteriorMap (armA sa t)) →
        (∀ t, (B t : S3) = exteriorMap (armB sb t)) →
        ∀ (pA : Periodic A (2 * π)) (pB : Periodic B (2 * π)) (hAB : A 0 = B 0),
        ∃ e : FreeGroup (Fin 2) ≃* FundamentalGroup H (A 0),
          e (FreeGroup.of 0) =
              FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodLoop A pA)) ∧
            e (FreeGroup.of 1) = FundamentalGroup.fromPath
              (Path.Homotopic.Quotient.mk ((periodLoop B pB).cast hAB hAB))) →
      IsPrimitiveCurve H (torusKnot hQ') := fun hH hbasis =>
    isPrimitiveCurve_torusKnot hH hQ' (isPrimitiveElement_axisClass_comp
      (isTorusMap_sideMap hH hQ) hT φ (hφ _)
      (exists_equiv_axisClass _ ⟨_, (hcont hH).1⟩ ⟨_, (hcont hH).2⟩ (fun _ => rfl) (fun _ => rfl)
        (hbasis _ _ (fun t => (hA hH t).1) fun t => (hA hH t).2)))
  have h1 : ∀ q ∈ Surface.standard 2, exteriorMap q ∈ sideOne :=
    fun q hq => (exteriorMap_mem_inter hq).1
  have h2 : ∀ q ∈ Surface.standard 2, exteriorMap q ∈ sideTwo :=
    fun q hq => (exteriorMap_mem_inter hq).2
  have hspl := isSmoothHeegaardSplitting_sides.symm
  have hfr2 : ∀ q ∈ Surface.standard 2, exteriorMap q ∈ frontier sideTwo :=
    fun q hq => hspl.inter_eq_frontier_fst ▸ ⟨h2 q hq, h1 q hq⟩
  have hfr1 : ∀ q ∈ Surface.standard 2, exteriorMap q ∈ frontier sideOne :=
    fun q hq => hspl.inter_eq_frontier_snd ▸ ⟨h2 q hq, h1 q hq⟩
  have hcA : Continuous (sideA (-(sa : ℝ))) :=
    (contDiff_liftedCircle _ _ _ _ (by norm_num)).continuous
  have hcB : Continuous fun t => sideB (-(sb : ℝ)) (t + π) :=
    (contDiff_liftedCircle _ _ _ _ (by norm_num)).continuous.comp (by fun_prop)
  have hmA : ∀ t, sideA (-(sa : ℝ)) t ∈ Surface.standard 2 ∧
      sideA (-(sa : ℝ)) t ∈ range (sideA (-(sa : ℝ))) ∪ range (sideB (-(sb : ℝ))) :=
    fun t => ⟨sideA_mem (sq_cast_eq_one ha).2 t, .inl ⟨t, rfl⟩⟩
  have hmB : ∀ t, sideB (-(sb : ℝ)) (t + π) ∈ Surface.standard 2 ∧
      sideB (-(sb : ℝ)) (t + π) ∈ range (sideA (-(sa : ℝ))) ∪ range (sideB (-(sb : ℝ))) :=
    fun t => ⟨sideB_mem (sq_cast_eq_one hb).2 _, .inr ⟨_, rfl⟩⟩
  have hpB : Periodic (fun t => sideB (-(sb : ℝ)) (t + π)) (2 * π) := fun t => by
    show sideB _ (t + 2 * π + π) = sideB _ (t + π)
    rw [add_right_comm, sideB, periodic_liftedCircle]
  have hjoin : sideA (-(sa : ℝ)) 0 = (fun t => sideB (-(sb : ℝ)) (t + π)) 0 := by
    simpa using sideA_zero_eq (-(sa : ℝ)) (-(sb : ℝ))
  refine ⟨torusKnot hQ', torusKnot_mem hQ', prim h2 (exists_basis_arms_two ha hb),
    prim h1 (exists_basis_arms_one ha hb),
    surjective_of_sides hQ' hfr2 (hspl.inter_eq_frontier_fst ▸ inter_subset_left) hcA hcB hmA hmB
      (periodic_liftedCircle _ _ _ _ _ _) hpB hjoin (exists_basis_sides_two ha hb),
    surjective_of_sides hQ' hfr1 (hspl.inter_eq_frontier_snd ▸ inter_subset_right) hcA hcB hmA hmB
      (periodic_liftedCircle _ _ _ _ _ _) hpB hjoin (exists_basis_sides_one ha hb),
    fun H hH Θ A B hAe hBe a b hwa hwb hk => ?_⟩
  have eA : ∀ t, sideMap hH Q (t, 0) = A t := fun t =>
    Subtype.ext ((hA hH t).1.trans (hAe t).symm)
  have eB : ∀ t, sideMap hH Q (0, t) = B t := fun t =>
    Subtype.ext ((hA hH t).2.trans (hBe t).symm)
  have := hasWinding_comp (isTorusMap_sideMap hH hQ) hT (hφ _ 0) hv Θ (a := a) (b := b)
    (by simpa only [eA] using hwa) (by simpa only [eB] using hwb)
  have ek : ∀ t, sideMap hH Q (T (t, 0)) = ⟨torusKnot hQ' 0 t, hk t⟩ := fun t => Subtype.ext (by
    rw [coe_sideMap hH hQ ((hT.mem_iff _).2 (mk_zero_mem t))]
    rfl)
  simpa only [ek] using this

end FloerLinks.Greene.Fibre

end
