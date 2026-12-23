/-
Spin structures as reductions of the structure group of the tangent bundle to the spin group.
-/
import Canon.Lemmas.FurtherNotions.SpinReduction.MetricFree

/-!
# Reductions of the structure group to the spin group

Let `M` be an oriented manifold of dimension `n`.  A reduction of the structure group of its tangent
bundle to the spin group, as Davis and Kirk define it, is a principal `Spin(n)`-bundle `P → M` with
an isomorphism of the vector bundle `P ×_{Spin(n)} ℝⁿ` with the tangent bundle.  Such an isomorphism
is the same thing as an equivariant map from `P` to the positive frames of `M`: a point `p` of `P`
goes to the image of the standard basis of `ℝⁿ`.

The isomorphism is taken up to homotopy.  With a Riemannian metric it can be taken isometric, and
then reductions are compared by isomorphisms alone.

## Main definitions

* `FurtherNotions.SpinReduction.AssociatedBundle n P`: the bundle `P ×_{Spin(n)} ℝⁿ`.
* `FurtherNotions.SpinReduction.IsOrientedIsomorphism o q Φ`: the map `Φ` from it to the tangent bundle
  is an isomorphism of oriented vector spaces on every fibre.
* `FurtherNotions.SpinReduction.TangentReduction o`: the reductions of the structure group.
* `FurtherNotions.SpinReduction.TangentReduction.Equivalent`: isomorphism up to homotopy.

## Main results

* `FurtherNotions.SpinReduction.TangentReduction.equivReduction`: isomorphisms with the tangent bundle
  are equivariant maps to the positive frames.
* `FurtherNotions.SpinReduction.TangentReduction.equivSpinStructure`: for a Riemannian manifold the spin
  structures are the isometric reductions up to isomorphism.
* `FurtherNotions.SpinReduction.exists_equiv_tangentReduction`: the classes of reductions are the spin
  structures as homomorphisms from the fundamental group of the frame bundle.
-/

open scoped Manifold ContDiff Topology
open Module MulOpposite InnerProductSpace Bundle Manifold

noncomputable section

universe u

namespace FurtherNotions.SpinReduction

attribute [local instance high] SemigroupAction.toSMul MulAction.toSemigroupAction

local instance spinOppositeMonoid (n : ℕ) : Monoid (spin (EuclideanSpace ℝ (Fin n)))ᵐᵒᵖ :=
  inferInstance

/-- The bundle `P ×_{Spin(n)} ℝⁿ`: the pairs of a point of `P` and a vector, the pair of `p · g` and
`v` being the same as that of `p` and `g v g⁻¹`. -/
def AssociatedBundle (n : ℕ) (P : Type*) [MulAction (spin (EuclideanSpace ℝ (Fin n)))ᵐᵒᵖ P] :
    Type _ :=
  Quot fun a b : P × EuclideanSpace ℝ (Fin n) =>
    ∃ g : spin (EuclideanSpace ℝ (Fin n)), a.1 = op g • b.1 ∧ b.2 = spinAd g a.2

instance (n : ℕ) (P : Type*) [TopologicalSpace P]
    [MulAction (spin (EuclideanSpace ℝ (Fin n)))ᵐᵒᵖ P] : TopologicalSpace (AssociatedBundle n P) :=
  instTopologicalSpaceQuot

/-- The point of `P ×_{Spin(n)} ℝⁿ` given by a point of `P` and a vector. -/
def AssociatedBundle.mk {n : ℕ} {P : Type*} [MulAction (spin (EuclideanSpace ℝ (Fin n)))ᵐᵒᵖ P]
    (p : P) (v : EuclideanSpace ℝ (Fin n)) : AssociatedBundle n P :=
  Quot.mk _ (p, v)

/-- Turning the point of `P` by an element of the spin group is turning the vector. -/
theorem AssociatedBundle.mk_smul {n : ℕ} {P : Type*}
    [MulAction (spin (EuclideanSpace ℝ (Fin n)))ᵐᵒᵖ P] (g : spin (EuclideanSpace ℝ (Fin n)))
    (p : P) (v : EuclideanSpace ℝ (Fin n)) :
    AssociatedBundle.mk (op g • p) v = AssociatedBundle.mk p (spinAd g v) :=
  Quot.sound ⟨g, rfl, rfl⟩

/-- A vector is the combination of the standard basis with its coordinates. -/
theorem sum_smul_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, v i • EuclideanSpace.single i (1 : ℝ) = v := by
  simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- The tangent vector with the coordinates `v` in the frame `q`. -/
def tangentVector (q : OrientedFrameBundle o) (v : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    TangentBundle I M :=
  ⟨q.1.1, ∑ i, v i • q.vec i⟩

/-- A linear map that sends the standard basis to the frame gives the tangent vectors. -/
theorem tangentVector_eq_mk {q : OrientedFrameBundle o}
    {L : EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗ[ℝ] TangentSpace I q.1.1}
    (hL : ∀ j, q.1.2 j = ⟨q.1.1, L (EuclideanSpace.single j 1)⟩)
    (v : EuclideanSpace ℝ (Fin (finrank ℝ E))) : tangentVector q v = ⟨q.1.1, L v⟩ := by
  have h (j) : q.vec j = L (EuclideanSpace.single j 1) :=
    TotalSpace.mk_inj.1 ((OrientedFrameBundle.totalSpaceMk_vec q j).trans (hL j))
  refine congrArg (TotalSpace.mk q.1.1) ?_
  conv_rhs => rw [← sum_smul_single v]
  simp only [map_sum, map_smul, h]

/-- Coordinates in a positive frame are an isomorphism of oriented vector spaces. -/
theorem exists_linearEquiv (q : OrientedFrameBundle o) :
    ∃ L : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₗ[ℝ] TangentSpace I q.1.1,
      (∀ v, tangentVector q v = ⟨q.1.1, L v⟩) ∧
      ((EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis.map L).orientation =
        o.toFun q.1.1 := by
  obtain ⟨b, hb, hv⟩ := q.2
  let L := (EuclideanSpace.basisFun _ ℝ).toBasis.equiv b (Equiv.refl _)
  have hL (i) : L (EuclideanSpace.single i 1) = b i := by
    rw [← EuclideanSpace.basisFun_apply, ← OrthonormalBasis.coe_toBasis]
    exact Basis.equiv_apply _ i _ _
  refine ⟨L, tangentVector_eq_mk (L := L.toLinearMap) fun j => ?_, ?_⟩
  · rw [hv]
    exact congrArg (TotalSpace.mk q.1.1) (hL j).symm
  · rw [Basis.map_equiv]
    simpa using hb

/-- The vectors of the standard basis give the vectors of the frame. -/
theorem tangentVector_single (q : OrientedFrameBundle o) (j : Fin (finrank ℝ E)) :
    tangentVector q (EuclideanSpace.single j 1) = q.1.2 j := by
  refine (congrArg (TotalSpace.mk q.1.1) ?_).trans (OrientedFrameBundle.totalSpaceMk_vec q j)
  simp

/-- The tangent vector depends continuously on the frame and the coordinates. -/
theorem continuous_tangentVector :
    Continuous fun a : OrientedFrameBundle o × EuclideanSpace ℝ (Fin (finrank ℝ E)) =>
      tangentVector a.1 a.2 := by
  have hf : Continuous fun a : OrientedFrameBundle o × EuclideanSpace ℝ (Fin (finrank ℝ E)) =>
      a.1.1 := continuous_subtype_val.comp continuous_fst
  refine continuous_totalSpace_sum_smul _ (continuous_fst.comp hf) (fun i _ => by fun_prop)
    fun i _ => ?_
  exact ((continuous_apply i).comp (continuous_snd.comp hf)).congr fun a =>
    (OrientedFrameBundle.totalSpaceMk_vec a.1 i).symm

/-- Near a tangent vector the coordinates in a continuous family of frames are continuous. -/
theorem exists_coordinates {σ : M → OrientedFrameBundle o} {x₀ : M} (hσ : ContinuousAt σ x₀)
    (hσx : ∀ᶠ x in 𝓝 x₀, (σ x).1.1 = x) (v₀ : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    ∃ c : TangentBundle I M → EuclideanSpace ℝ (Fin (finrank ℝ E)),
      ContinuousAt c (tangentVector (σ x₀) v₀) ∧ c (tangentVector (σ x₀) v₀) = v₀ ∧
      ∀ᶠ t in 𝓝 (tangentVector (σ x₀) v₀), tangentVector (σ t.1) (c t) = t := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let B : M → (EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) := fun x =>
    ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] ℝ).smulRight
      (e ((σ x).1.2 i)).2
  have hB (x) (hx : x ∈ e.baseSet) (hσ : (σ x).1.1 = x) :
      ∃ A : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E,
        (A : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) = B x ∧
        ∀ v, A v = (e (tangentVector (σ x) v)).2 := by
    obtain ⟨L, hL, -⟩ := exists_linearEquiv (σ x)
    let L' : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E :=
      LinearEquiv.toContinuousLinearEquiv (F := E) L
    let A := L'.trans (e.continuousLinearEquivAt ℝ (σ x).1.1 (hσ.symm ▸ hx))
    have hA (v) : A v = (e (tangentVector (σ x) v)).2 := by
      rw [hL]
      rfl
    refine ⟨A, ContinuousLinearMap.ext fun v => ?_, hA⟩
    conv_lhs => rw [← sum_smul_single v]
    simp [B, map_sum, hA, tangentVector_single]
  have h₀ : (σ x₀).1.1 = x₀ := hσx.self_of_nhds
  have hx₀' : (σ x₀).1.1 ∈ e.baseSet := by rwa [h₀]
  obtain ⟨A₀, hA₀, hv₀⟩ := hB x₀ hx₀ h₀
  have hproj : Continuous fun t : TangentBundle I M => t.1 :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hBc : ContinuousAt B x₀ := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have h1 : ContinuousAt (fun x => (σ x).1.2 i) x₀ :=
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).continuousAt.comp hσ
    have h2 : (σ x₀).1.2 i ∈ e.source := by
      rw [← OrientedFrameBundle.totalSpaceMk_vec, e.mem_source]
      exact hx₀'
    exact (ContinuousLinearMap.smulRightL ℝ _ E _).continuous.continuousAt.comp
      (continuous_snd.continuousAt.comp ((e.continuousAt h2).comp_of_eq h1 rfl))
  refine ⟨fun t => (B t.1).inverse (e t).2, ?_, ?_, ?_⟩
  · have h1 : ContinuousAt (fun t : TangentBundle I M => (B t.1).inverse)
        (tangentVector (σ x₀) v₀) :=
      ContinuousAt.comp_of_eq (g := ContinuousLinearMap.inverse)
        (f := fun t : TangentBundle I M => B t.1)
        (hA₀ ▸ (contDiffAt_map_inverse (n := 0) A₀).continuousAt)
        (hBc.comp_of_eq hproj.continuousAt h₀) (congrArg B h₀)
    exact h1.clm_apply
      (continuous_snd.continuousAt.comp (e.continuousAt (e.mem_source.2 hx₀')))
  · change (B (σ x₀).1.1).inverse _ = _
    rw [h₀, ← hA₀, ContinuousLinearMap.inverse_equiv, ← hv₀]
    exact A₀.symm_apply_apply v₀
  · filter_upwards [(hproj.tendsto' _ _ h₀).eventually hσx,
      (hproj.tendsto' _ _ h₀).eventually (e.open_baseSet.mem_nhds hx₀)] with t ht hte
    obtain ⟨A, hA, hv⟩ := hB t.1 hte ht
    have hts : (σ t.1).1.1 ∈ e.baseSet := by rwa [ht]
    refine e.injOn (e.mem_source.2 hts) (e.mem_source.2 hte) (Prod.ext ?_ ?_)
    · exact (e.coe_fst' hts).trans (ht.trans (e.coe_fst' hte).symm)
    · refine (hv _).symm.trans ?_
      rw [← hA, ContinuousLinearMap.inverse_equiv]
      exact A.apply_symm_apply _

/-- The tangent vectors given by a frame that is turned by an element of the spin group. -/
theorem tangentVector_frameOfMatrix (q : OrientedFrameBundle o)
    (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (v : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    tangentVector (OrientedFrameBundle.frameOfMatrix q (toDetPos _ (rotation _ g))) v =
      tangentVector q (spinAd g v) := by
  obtain ⟨L, hL, -⟩ := exists_linearEquiv q
  rw [hL]
  exact tangentVector_eq_mk (q := OrientedFrameBundle.frameOfMatrix q (toDetPos _ (rotation _ g)))
    (L := L.toLinearMap ∘ₗ spinAd g) (fun j => hL _) v

/-- A map is open if through every point there is a local section of it. -/
theorem isOpenMap_of_exists_section {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (h : ∀ x, ∃ s : Y → X,
      ContinuousAt s (f x) ∧ s (f x) = x ∧ ∀ᶠ y in 𝓝 (f x), f (s y) = y) : IsOpenMap f := by
  refine IsOpenMap.of_nhds_le fun x => ?_
  obtain ⟨s, hs, hx, hf⟩ := h x
  have hid : Filter.map (f ∘ s) (𝓝 (f x)) = 𝓝 (f x) :=
    (Filter.map_congr hf).trans Filter.map_id
  rw [← hid, ← Filter.map_map]
  exact Filter.map_mono (le_of_le_of_eq hs (congrArg 𝓝 hx))

/-- Points of a principal bundle over one point of the base differ by an element of the group. -/
theorem exists_smul_eq_of_isRightPrincipalBundle {S P B : Type*} [TopologicalSpace S] [Group S]
    [TopologicalSpace P] [TopologicalSpace B] [MulAction Sᵐᵒᵖ P] {q : P → B}
    (h : IsRightPrincipalBundle S q) {p p' : P} (hp : q p = q p') : ∃ g : S, op g • p = p' := by
  obtain ⟨U, t, a, -, hU, -, -, -, ha, -⟩ := exists_section_of_isRightPrincipalBundle h (q p)
  have h1 := ha p hU
  have h2 := ha p' (hp ▸ hU)
  simp only [← hp] at h2
  refine ⟨(a p)⁻¹ * a p', ?_⟩
  rw [op_mul, mul_smul, op_inv, inv_smul_eq_iff.2 h1.symm]
  exact h2

variable (ξ : Reduction.{u} o)

/-- Turning the point of `P` by an element of the spin group is turning the coordinates. -/
theorem tangentVector_smul (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : ξ.TotalSpace)
    (v : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    tangentVector (ξ.toFrame (op g • p)) v = tangentVector (ξ.toFrame p) (spinAd g v) := by
  rw [ξ.toFrame_smul, tangentVector_frameOfMatrix]

/-- Two pairs that give the same tangent vector differ by an element of the spin group. -/
theorem exists_smul_of_tangentVector_eq {p q : ξ.TotalSpace}
    {v w : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (h : tangentVector (ξ.toFrame p) v = tangentVector (ξ.toFrame q) w) :
    ∃ g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E))), p = op g • q ∧ w = spinAd g v := by
  obtain ⟨g, rfl⟩ := exists_smul_eq_of_isRightPrincipalBundle ξ.isRightPrincipalBundle
    (congrArg TotalSpace.proj h.symm)
  obtain ⟨L, hL, -⟩ := exists_linearEquiv (ξ.toFrame q)
  rw [tangentVector_smul, hL, hL] at h
  exact ⟨g, rfl, L.injective (TotalSpace.mk_inj.1 h.symm)⟩

/-- Every tangent vector has coordinates in the frame of some point of `P`. -/
theorem exists_tangentVector_eq (t : TangentBundle I M) :
    ∃ a : ξ.TotalSpace × EuclideanSpace ℝ (Fin (finrank ℝ E)),
      tangentVector (ξ.toFrame a.1) a.2 = t := by
  obtain ⟨x, w⟩ := t
  obtain ⟨p, rfl⟩ : ∃ p, OrientedFrameBundle.proj (ξ.toFrame p) = x := by
    obtain ⟨U, s, -, -, hU, -, hs, -⟩ :=
      exists_section_of_isRightPrincipalBundle ξ.isRightPrincipalBundle x
    exact ⟨_, hs ⟨x, hU⟩⟩
  obtain ⟨L, hL, -⟩ := exists_linearEquiv (ξ.toFrame p)
  obtain ⟨v, rfl⟩ := L.surjective w
  exact ⟨(p, v), hL v⟩

/-- The map from `P × ℝⁿ` to the tangent bundle is open. -/
theorem isOpenMap_tangentVector :
    IsOpenMap fun a : ξ.TotalSpace × EuclideanSpace ℝ (Fin (finrank ℝ E)) =>
      tangentVector (ξ.toFrame a.1) a.2 := by
  refine isOpenMap_of_exists_section fun ⟨p, v⟩ => ?_
  obtain ⟨e, hb, -⟩ := ξ.isRightPrincipalBundle (ξ.toFrame p).1.1
  have hp : p ∈ e.source := e.mem_source.2 hb
  let σ : M → ξ.TotalSpace := fun x => e.toOpenPartialHomeomorph.symm (x, (e p).2)
  have hσp : σ (ξ.toFrame p).1.1 = p := e.symm_apply_mk_proj hp
  have hσ : ContinuousAt σ (ξ.toFrame p).1.1 :=
    (e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.2 hb)).comp (by fun_prop)
  have hσx : ∀ᶠ x in 𝓝 (ξ.toFrame p).1.1, (ξ.toFrame (σ x)).1.1 = x :=
    Filter.mem_of_superset (e.open_baseSet.mem_nhds hb) fun x hx => e.proj_symm_apply' hx
  have hφσ : ContinuousAt (fun x => ξ.toFrame (σ x)) (ξ.toFrame p).1.1 :=
    (map_continuous ξ.toFrame).continuousAt.comp hσ
  obtain ⟨c, hc, hcv, hct⟩ := exists_coordinates hφσ hσx v
  rw [hσp] at hc hcv hct
  refine ⟨fun t => (σ t.1, c t), ContinuousAt.prodMk ?_ hc, Prod.ext hσp hcv, hct⟩
  exact hσ.comp_of_eq (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt rfl

/-- The isomorphism of `P ×_{Spin(n)} ℝⁿ` with the tangent bundle given by the map from `P` to the
positive frames: a point of `P` and a vector `v` give the tangent vector with the coordinates `v` in
the frame. -/
def Reduction.toTangent : AssociatedBundle (finrank ℝ E) ξ.TotalSpace ≃ₜ TangentBundle I M :=
  (Equiv.ofBijective
    (Quot.lift (fun a : ξ.TotalSpace × EuclideanSpace ℝ (Fin (finrank ℝ E)) =>
      tangentVector (ξ.toFrame a.1) a.2) fun a b ⟨g, hp, hw⟩ => by
        rw [hp, hw, tangentVector_smul])
    ⟨by
      rintro ⟨a⟩ ⟨b⟩ h
      exact Quot.sound (exists_smul_of_tangentVector_eq ξ h),
    fun t =>
      let ⟨a, ha⟩ := exists_tangentVector_eq ξ t
      ⟨Quot.mk _ a, ha⟩⟩).toHomeomorphOfContinuousOpen
    (continuous_quot_lift _ (continuous_tangentVector.comp
      (((map_continuous ξ.toFrame).comp continuous_fst).prodMk continuous_snd))) fun U hU => by
      rw [← Set.image_preimage_eq U Quot.mk_surjective, ← Set.image_comp]
      exact isOpenMap_tangentVector ξ _ (hU.preimage continuous_quot_mk)

/-- The map from `P × ℝⁿ` to `P ×_{Spin(n)} ℝⁿ` is an open quotient map. -/
theorem isOpenQuotientMap_mk :
    IsOpenQuotientMap fun a : ξ.TotalSpace × EuclideanSpace ℝ (Fin (finrank ℝ E)) =>
      AssociatedBundle.mk a.1 a.2 where
  surjective := Quot.mk_surjective
  continuous := continuous_quot_mk
  isOpenMap := by
    have h : ξ.toTangent.symm ∘ (fun a : ξ.TotalSpace × EuclideanSpace ℝ (Fin (finrank ℝ E)) =>
        tangentVector (ξ.toFrame a.1) a.2) = fun a => AssociatedBundle.mk a.1 a.2 :=
      funext fun a => ξ.toTangent.symm_apply_apply (.mk a.1 a.2)
    exact h ▸ ξ.toTangent.symm.isOpenMap.comp (isOpenMap_tangentVector ξ)

variable (o) in
/-- The map `Φ` from `P ×_{Spin(n)} ℝⁿ` to the tangent bundle of `M` lies over the map `q` from `P`
to `M` and is an isomorphism of oriented vector spaces on every fibre: at a point `p` of `P` it is a
linear isomorphism of `ℝⁿ` with the tangent space at `q p` that carries the standard orientation to
that of `M`. -/
def IsOrientedIsomorphism {P : Type*}
    [MulAction (spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))ᵐᵒᵖ P] (q : P → M)
    (Φ : AssociatedBundle (finrank ℝ E) P → TangentBundle I M) : Prop :=
  ∀ p, ∃ L : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₗ[ℝ] TangentSpace I (q p),
    (∀ v, Φ (.mk p v) = ⟨q p, L v⟩) ∧
    ((EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis.map L).orientation = o.toFun (q p)

namespace IsOrientedIsomorphism

variable {P : Type*} [MulAction (spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))ᵐᵒᵖ P] {q : P → M}
  {Φ : AssociatedBundle (finrank ℝ E) P → TangentBundle I M} (hΦ : IsOrientedIsomorphism o q Φ)

/-- The frame of a point of `P`: the image of the standard basis of `ℝⁿ`. -/
def frame (p : P) : OrientedFrameBundle o :=
  ⟨(q p, fun j => Φ (.mk p (EuclideanSpace.single j 1))), by
    obtain ⟨L, hL, ho⟩ := hΦ p
    exact ⟨_, ho, fun i => by simp [hL]⟩⟩

/-- The map to the tangent bundle is given by coordinates in the frames. -/
theorem tangentVector_frame (p : P) (v : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    tangentVector (hΦ.frame p) v = Φ (.mk p v) := by
  obtain ⟨L, hL, -⟩ := hΦ p
  rw [hL]
  exact tangentVector_eq_mk (L := L.toLinearMap) (fun j => hL _) v

/-- The frame of a point of `P` turns with the point. -/
theorem frame_smul (hq : ∀ (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : P),
    q (op g • p) = q p) (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : P) :
    hΦ.frame (op g • p) =
      OrientedFrameBundle.frameOfMatrix (hΦ.frame p) (toDetPos _ (rotation _ g)) := by
  refine Subtype.ext (Prod.ext (hq g p) (funext fun j => ?_))
  exact (congrArg Φ (AssociatedBundle.mk_smul g p _)).trans (hΦ.tangentVector_frame p _).symm

end IsOrientedIsomorphism

variable (o) in
/-- A **reduction of the structure group** of the tangent bundle of the oriented manifold `M` of
dimension `n` to the spin group, in the form of Davis and Kirk: a principal `Spin(n)`-bundle `P → M`
with an isomorphism of the oriented vector bundle `P ×_{Spin(n)} ℝⁿ` with the tangent bundle. -/
structure TangentReduction where
  /-- The total space `P` of the principal bundle. -/
  TotalSpace : Type u
  /-- The topology of the total space. -/
  [topologicalSpace : TopologicalSpace TotalSpace]
  /-- The right action of the spin group on the total space. -/
  [mulAction : MulAction (spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))ᵐᵒᵖ TotalSpace]
  /-- The projection of the total space to the manifold. -/
  proj : TotalSpace → M
  /-- The projection is a principal bundle for the spin group. -/
  isRightPrincipalBundle :
    IsRightPrincipalBundle (spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) proj
  /-- The isomorphism of `P ×_{Spin(n)} ℝⁿ` with the tangent bundle. -/
  toTangent : AssociatedBundle (finrank ℝ E) TotalSpace ≃ₜ TangentBundle I M
  /-- On every fibre it is an isomorphism of oriented vector spaces. -/
  isOrientedIsomorphism : IsOrientedIsomorphism o proj toTangent

namespace TangentReduction

instance (R : TangentReduction.{u} o) : TopologicalSpace R.TotalSpace := R.topologicalSpace

instance (R : TangentReduction.{u} o) :
    MulAction (spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))ᵐᵒᵖ R.TotalSpace := R.mulAction

/-- The projection of the principal bundle is invariant. -/
theorem proj_smul (R : TangentReduction.{u} o)
    (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : R.TotalSpace) :
    R.proj (op g • p) = R.proj p := by
  obtain ⟨U, t, a, -, hU, -, -, -, -, ha⟩ :=
    exists_section_of_isRightPrincipalBundle R.isRightPrincipalBundle (R.proj p)
  exact (ha p hU g).1

/-- The equivariant map from `P` to the positive frames given by the isomorphism with the tangent
bundle. -/
def toReduction (R : TangentReduction.{u} o) : Reduction.{u} o where
  TotalSpace := R.TotalSpace
  toFrame := ⟨R.isOrientedIsomorphism.frame,
    ((continuous_of_isRightPrincipalBundle R.isRightPrincipalBundle).prodMk
      (continuous_pi fun j => R.toTangent.continuous.comp
        (continuous_quot_mk.comp (by fun_prop)))).subtype_mk _⟩
  isRightPrincipalBundle := R.isRightPrincipalBundle
  toFrame_smul := R.isOrientedIsomorphism.frame_smul R.proj_smul

/-- The isomorphism with the tangent bundle given by an equivariant map from `P` to the positive
frames. -/
def ofReduction (ξ : Reduction.{u} o) : TangentReduction.{u} o where
  TotalSpace := ξ.TotalSpace
  proj p := OrientedFrameBundle.proj (ξ.toFrame p)
  isRightPrincipalBundle := ξ.isRightPrincipalBundle
  toTangent := ξ.toTangent
  isOrientedIsomorphism p := exists_linearEquiv (ξ.toFrame p)

/-- The frames of the isomorphism given by a map to the positive frames are the values of the
map. -/
theorem toFrame_ofReduction (ξ : Reduction.{u} o) (p : ξ.TotalSpace) :
    (ofReduction ξ).toReduction.toFrame p = ξ.toFrame p :=
  Subtype.ext (Prod.ext rfl (funext fun j => tangentVector_single (ξ.toFrame p) j))

variable (o) in
/-- An isomorphism of `P ×_{Spin(n)} ℝⁿ` with the tangent bundle is the same thing as an equivariant
map from `P` to the positive frames. -/
def equivReduction : TangentReduction.{u} o ≃ Reduction.{u} o where
  toFun := toReduction
  invFun := ofReduction
  left_inv R := by
    have h : R.toReduction.toTangent = R.toTangent := Homeomorph.ext fun a => by
      obtain ⟨p, v⟩ := a
      exact R.isOrientedIsomorphism.tangentVector_frame p v
    exact congrArg (fun Φ : {Φ : AssociatedBundle (finrank ℝ E) R.TotalSpace ≃ₜ TangentBundle I M //
      IsOrientedIsomorphism o R.proj Φ} =>
        (⟨R.TotalSpace, R.proj, R.isRightPrincipalBundle, Φ.1, Φ.2⟩ : TangentReduction.{u} o))
      (Subtype.ext h : ⟨_, (ofReduction R.toReduction).isOrientedIsomorphism⟩ =
        ⟨R.toTangent, R.isOrientedIsomorphism⟩)
  right_inv ξ := by
    have h : (ofReduction ξ).toReduction.toFrame = ξ.toFrame :=
      ContinuousMap.ext (toFrame_ofReduction ξ)
    exact congrArg (fun φ : {φ : C(ξ.TotalSpace, OrientedFrameBundle o) //
      IsRightPrincipalBundle (spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))
        (fun p => OrientedFrameBundle.proj (φ p)) ∧
      ∀ g p, φ (op g • p) = OrientedFrameBundle.frameOfMatrix (φ p) (toDetPos _ (rotation _ g))} =>
        (⟨ξ.TotalSpace, φ.1, φ.2.1, φ.2.2⟩ : Reduction.{u} o))
      (Subtype.ext h : ⟨_, (ofReduction ξ).toReduction.isRightPrincipalBundle,
        (ofReduction ξ).toReduction.toFrame_smul⟩ =
          ⟨ξ.toFrame, ξ.isRightPrincipalBundle, ξ.toFrame_smul⟩)

/-- Two reductions are equivalent if an isomorphism of the principal bundles carries the isomorphism
with the tangent bundle of the one to that of the other, up to a homotopy through isomorphisms of
oriented vector bundles. -/
def Equivalent (R R' : TangentReduction.{u} o) : Prop :=
  ∃ ψ : R.TotalSpace ≃ₜ R'.TotalSpace,
    (∀ (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : R.TotalSpace),
      ψ (op g • p) = op g • ψ p) ∧
    ∃ F : C(unitInterval × AssociatedBundle (finrank ℝ E) R.TotalSpace, TangentBundle I M),
      (∀ t, IsOrientedIsomorphism o R.proj fun a => F (t, a)) ∧
      (∀ p v, F (0, .mk p v) = R'.toTangent (.mk (ψ p) v)) ∧ ∀ a, F (1, a) = R.toTangent a

/-- Equivalence is the same for the isomorphisms with the tangent bundle and for the maps to the
positive frames. -/
theorem equivalent_iff (R R' : TangentReduction.{u} o) :
    R.Equivalent R' ↔ R.toReduction.Equivalent R'.toReduction := by
  constructor
  · rintro ⟨ψ, hψ, F, hF, h0, h1⟩
    have hproj (p) : R.proj p = R'.proj (ψ p) := by
      obtain ⟨L, hL, -⟩ := hF 0 p
      obtain ⟨L', hL', -⟩ := R'.isOrientedIsomorphism (ψ p)
      exact congrArg TotalSpace.proj ((hL 0).symm.trans ((h0 p 0).trans (hL' 0)))
    refine ⟨ψ, hψ, ⟨⟨fun a => (hF a.1).frame a.2, ?_⟩, fun p => ?_, fun p => ?_⟩, fun _ _ => rfl,
      fun t => (hF t).frame_smul R.proj_smul⟩
    · exact (((continuous_of_isRightPrincipalBundle R.isRightPrincipalBundle).comp
        continuous_snd).prodMk (continuous_pi fun j => F.continuous.comp (continuous_fst.prodMk
          (continuous_quot_mk.comp (continuous_snd.prodMk continuous_const))))).subtype_mk _
    · exact Subtype.ext (Prod.ext (hproj p) (funext fun j => h0 p _))
    · exact Subtype.ext (Prod.ext rfl (funext fun j => h1 _))
  · rintro ⟨ψ, hψ, F, hF, hFS⟩
    let G (a : unitInterval × AssociatedBundle (finrank ℝ E) R.TotalSpace) : TangentBundle I M :=
      Quot.lift (fun b : R.TotalSpace × EuclideanSpace ℝ (Fin (finrank ℝ E)) =>
        tangentVector (F (a.1, b.1)) b.2) (fun b c ⟨g, hp, hw⟩ => by
          rw [hp, hw]
          exact (congrArg (tangentVector · b.2) (hFS a.1 g c.1)).trans
            (tangentVector_frameOfMatrix _ _ _)) a.2
    have hG : Continuous G := by
      refine (IsOpenQuotientMap.id.prodMap
        (isOpenQuotientMap_mk R.toReduction)).isQuotientMap.continuous_iff.2 ?_
      exact continuous_tangentVector.comp ((F.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
    refine ⟨ψ, hψ, ⟨G, hG⟩, fun t p => ?_, fun p v => ?_, ?_⟩
    · have hb : (F (t, p)).1.1 = R.proj p := hF t p
      have h := exists_linearEquiv (F (t, p))
      generalize R.proj p = x at hb ⊢
      subst hb
      exact h
    · exact (congrArg (tangentVector · v) (F.apply_zero p)).trans
        (R'.isOrientedIsomorphism.tangentVector_frame (ψ p) v)
    · rintro ⟨p, v⟩
      exact (congrArg (tangentVector · v) (F.apply_one p)).trans
        (R.isOrientedIsomorphism.tangentVector_frame p v)

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The isomorphism with the tangent bundle preserves the lengths of vectors. -/
def IsIsometric (R : TangentReduction.{u} o) : Prop :=
  ∀ p v, ‖(R.toTangent (.mk p v)).2‖ = ‖v‖

/-- The isomorphism with the tangent bundle is isometric exactly when the frames are orthonormal. -/
theorem isIsometric_iff (R : TangentReduction.{u} o) :
    R.IsIsometric ↔ ∀ p, Orthonormal ℝ (R.toReduction.toFrame p).vec := by
  refine forall_congr' fun p => ⟨fun h => ?_, fun h v => ?_⟩
  · obtain ⟨L, hL, -⟩ := R.isOrientedIsomorphism p
    have hn (v) : ‖L v‖ = ‖v‖ := by
      rw [← h v, hL]
    have hv : (R.isOrientedIsomorphism.frame p).vec =
        L ∘ EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ := funext fun j => by
      rw [Function.comp_apply, EuclideanSpace.basisFun_apply]
      exact TotalSpace.mk_inj.1 ((OrientedFrameBundle.totalSpaceMk_vec _ j).trans (hL _))
    exact hv ▸ (EuclideanSpace.basisFun _ ℝ).orthonormal.comp_linearIsometryEquiv ⟨L, hn⟩
  · rw [← R.isOrientedIsomorphism.tangentVector_frame]
    change ‖∑ i, v i • (R.isOrientedIsomorphism.frame p).vec i‖ = _
    have h' : Orthonormal ℝ (R.isOrientedIsomorphism.frame p).vec := h
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, h'.inner_sum]
    rfl

/-- Two reductions are isomorphic if an isomorphism of the principal bundles carries the isomorphism
with the tangent bundle of the one to that of the other. -/
def Isomorphic (R R' : TangentReduction.{u} o) : Prop :=
  ∃ ψ : R.TotalSpace ≃ₜ R'.TotalSpace, (∀ p, R'.proj (ψ p) = R.proj p) ∧
    (∀ (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : R.TotalSpace),
      ψ (op g • p) = op g • ψ p) ∧
    ∀ p v, R'.toTangent (.mk (ψ p) v) = R.toTangent (.mk p v)

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The pair `(P, φ)` given by an isometric reduction of the structure group. -/
def toPair (R : TangentReduction.{u} o) (hR : R.IsIsometric) :
    Manifold.Orientation.SpinStructure.Pair.{u} o where
  TotalSpace := R.TotalSpace
  toFrame := ⟨fun p => ⟨R.toReduction.toFrame p, R.isIsometric_iff.1 hR p⟩,
    (map_continuous R.toReduction.toFrame).subtype_mk _⟩
  isRightPrincipalBundle := R.isRightPrincipalBundle
  toFrame_smul g p j := congrArg (fun q : OrientedFrameBundle o => q.1.2 j)
    (R.toReduction.toFrame_smul g p)

/-- The reduction given by a pair `(P, φ)` is isometric. -/
theorem isIsometric_ofPair (ξ : Manifold.Orientation.SpinStructure.Pair.{u} o) :
    (ofReduction (Reduction.ofPair ξ)).IsIsometric :=
  (isIsometric_iff _).2 fun p => by
    rw [show (ofReduction (Reduction.ofPair ξ)).toReduction.toFrame p = (ξ.toFrame p).1 from
      toFrame_ofReduction (Reduction.ofPair ξ) p]
    exact (ξ.toFrame p).2

variable (o) in
/-- **The spin structures of an oriented Riemannian manifold are the isometric reductions of the
structure group of its tangent bundle to the spin group**, up to isomorphism. -/
def equivSpinStructure : Manifold.Orientation.SpinStructure.{u} o ≃
    Quot fun R R' : {R : TangentReduction.{u} o // R.IsIsometric} => R.1.Isomorphic R'.1 where
  toFun := Quot.map (fun ξ => ⟨ofReduction (Reduction.ofPair ξ), isIsometric_ofPair ξ⟩)
    fun ξ ξ' ⟨ψ, h₁, h₂, h₃⟩ => ⟨ψ, h₁, h₂, fun p v =>
      congrArg (fun q : OrientedOrthonormalFrameBundle o => tangentVector q.1 v) (h₃ p)⟩
  invFun := Quot.map (fun R => toPair R.1 R.2) fun R R' ⟨ψ, h₁, h₂, h₃⟩ => ⟨ψ, h₁, h₂, fun p =>
    Subtype.ext (Subtype.ext (Prod.ext (h₁ p) (funext fun j => h₃ p _)))⟩
  left_inv := by
    rintro ⟨ξ⟩
    exact Quot.sound ⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl, fun p =>
      Subtype.ext (toFrame_ofReduction (Reduction.ofPair ξ) p).symm⟩
  right_inv := by
    rintro ⟨R⟩
    exact Quot.sound ⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl, fun p v =>
      (R.1.isOrientedIsomorphism.tangentVector_frame p v).symm⟩

end Riemannian

end TangentReduction

section Main

universe v w u'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} [ConnectedSpace M] [T2Space M] [SigmaCompactSpace M]

/-- **Spin structures are reductions of the structure group, as Davis and Kirk define them.**  Let
`M` be a connected smooth manifold of dimension `n` with an orientation.  The homomorphisms from the
fundamental group of the bundle of positively oriented frames to `{1, -1}` that take the value `-1`
on the loops that turn a plane of a frame once around correspond one to one to the principal
`Spin(n)`-bundles `P → M` with an isomorphism of `P ×_{Spin(n)} ℝⁿ` with the tangent bundle, up to
equivalence.  A homomorphism corresponds to the class of `P` when its value on a loop of frames is
`1` exactly for the loops that can be deformed to the image of a loop of `P`. -/
theorem exists_equiv_tangentReduction (p₀ : OrientedFrameBundle o) :
    ∃ Φ : SpinStructureB o p₀ ≃ Quot (TangentReduction.Equivalent.{max u v u'} (o := o)),
      ∀ (σ : SpinStructureB o p₀) (R : TangentReduction.{max u v u'} o),
        Φ σ = Quot.mk _ R ↔ R.toReduction.IsCharacter σ := by
  obtain ⟨Φ, hΦ⟩ := exists_equiv_reduction.{u, v, w, u'} p₀
  refine ⟨Φ.trans (Quot.congr (TangentReduction.equivReduction o)
    TangentReduction.equivalent_iff).symm, fun σ R => ?_⟩
  rw [Equiv.trans_apply, Equiv.symm_apply_eq, ← hΦ]
  exact Iff.rfl

end Main

end FurtherNotions.SpinReduction

end
