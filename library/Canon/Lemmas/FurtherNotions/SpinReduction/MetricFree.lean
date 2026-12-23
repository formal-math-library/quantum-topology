/-
Reductions of the structure group of the tangent bundle to the spin group, without a metric.
-/
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FurtherNotions.SpinReduction.EquivariantDeformation
import Canon.Lemmas.FurtherNotions.SpinReduction.SpinStructures

/-!
# Spin structures without a metric

Let `M` be an oriented manifold of dimension `n`.  A reduction of the structure group of its tangent
bundle to the spin group is a principal `Spin(n)`-bundle `P → M` with an equivariant map from `P` to
the bundle of all positively oriented frames of `M`: the frame at `p` identifies `ℝⁿ` with the
tangent space, and together these maps are an isomorphism of the bundle associated to `P` with the
tangent bundle.  Such an isomorphism is taken up to isomorphisms of `P` and homotopy.

With a Riemannian metric the map can be deformed to the orthonormal frames, because the frames have
a deformation onto the orthonormal ones that commutes with rotations.  And two equivariant maps to
the orthonormal frames that are homotopic differ by an isomorphism of `P`, because they are double
coverings.  So the reductions up to equivalence are the spin structures for the metric.

## Main definitions

* `FurtherNotions.SpinReduction.Reduction o`: the reductions to the spin group.
* `FurtherNotions.SpinReduction.Reduction.Equivalent`: isomorphism up to homotopy.

## Main results

* `FurtherNotions.SpinReduction.exists_homeomorph_of_homotopy`: homotopic equivariant double coverings.
* `FurtherNotions.SpinReduction.Reduction.classEquiv`: the classes of reductions are the spin structures
  for any metric.
* `FurtherNotions.SpinReduction.exists_equiv_reduction`: the classes of reductions are the spin
  structures as homomorphisms from the fundamental group of the frame bundle.
-/

open scoped Manifold ContDiff
open Module MulOpposite InnerProductSpace Bundle Manifold

universe u

noncomputable section

namespace FurtherNotions.SpinReduction

section Homotopy

variable {P X S : Type*} [TopologicalSpace P] [TopologicalSpace X] [Group S]
  [MulAction Sᵐᵒᵖ P] [MulAction Sᵐᵒᵖ X] [ContinuousConstSMul Sᵐᵒᵖ P] [MulAction ℤˣ P]
  {κ : ℤˣ →* S}

/-- Let two equivariant double coverings `φ` and `φ'` of `X` by one space `P` be homotopic through
equivariant maps.  Then they differ by an equivariant homeomorphism of `P`. -/
theorem exists_homeomorph_of_homotopy (hP : ∀ (ε : ℤˣ) (p : P), ε • p = op (κ ε) • p)
    {φ φ' : C(P, X)} (hφ : IsQuotientCoveringMap φ ℤˣ) (hφ' : IsQuotientCoveringMap φ' ℤˣ)
    (F : φ'.Homotopy φ)
    (hF : ∀ (t : unitInterval) (g : S) (p : P), F (t, op g • p) = op g • F (t, p)) :
    ∃ ψ : P ≃ₜ P, (∀ p, φ' (ψ p) = φ p) ∧ ∀ (g : S) (p : P), ψ (op g • p) = op g • ψ p := by
  have hcov := hφ'.isCoveringMap
  have h0 : ∀ p, F.toContinuousMap (0, p) = φ' (ContinuousMap.id P p) := F.apply_zero
  let L := hcov.liftHomotopy F.toContinuousMap (ContinuousMap.id P) h0
  have hL : ∀ t p, φ' (L (t, p)) = F (t, p) := fun t p =>
    congrFun (hcov.liftHomotopy_lifts F.toContinuousMap (ContinuousMap.id P) h0) (t, p)
  have hL0 : ∀ p, L (0, p) = p := hcov.liftHomotopy_zero F.toContinuousMap (ContinuousMap.id P) h0
  have hφS : ∀ (g : S) (p : P), φ' (op g • p) = op g • φ' p := fun g p => by
    rw [← F.apply_zero, ← F.apply_zero, hF]
  have hLS : ∀ (g : S) (p : P) (t : unitInterval), L (t, op g • p) = op g • L (t, p) := fun g p =>
    congrFun (hcov.eq_of_comp_eq (by fun_prop) (by fun_prop)
      (funext fun t => by simp only [Function.comp_apply, hL, hF, hφS]) 0 (by simp only [hL0]))
  let f : C(P, P) := L.comp ((ContinuousMap.const P 1).prodMk (ContinuousMap.id P))
  have hf : ∀ p, φ' (f p) = φ p := fun p => (hL 1 p).trans (F.apply_one p)
  have hfS : ∀ (g : S) (p : P), f (op g • p) = op g • f p := fun g p => hLS g p 1
  have hfε : ∀ (ε : ℤˣ) (p : P), f (ε • p) = ε • f p := fun ε p => by rw [hP, hP, hfS]
  have hbij : Function.Bijective f := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨ε, rfl⟩ := hφ.apply_eq_iff_mem_orbit.1 (show φ p = φ q by rw [← hf, ← hf, h])
      have := hφ'.isCancelSMul
      have h1 : ε = 1 := IsCancelSMul.right_cancel ε 1 (f q) (by rw [one_smul, ← hfε, ← h])
      exact (congrArg (· • q) h1).trans (one_smul _ q)
    · obtain ⟨p, hp⟩ := hφ.surjective (φ' q)
      obtain ⟨ε, hε⟩ := hφ'.apply_eq_iff_mem_orbit.1 (show φ' q = φ' (f p) by rw [hf, hp])
      exact ⟨ε • p, (hfε ε p).trans hε⟩
  have hloc : IsLocalHomeomorph f := IsLocalHomeomorph.of_comp
    (by rw [show (φ' ∘ f : P → X) = φ from funext hf]; exact hφ.isCoveringMap.isLocalHomeomorph)
    hcov.isLocalHomeomorph f.continuous
  exact ⟨hloc.toHomeomorphOfBijective hbij, hf, hfS⟩

end Homotopy

section Reduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A reduction of the structure group of the tangent bundle of an oriented manifold `M` to the spin
group: a principal `Spin(n)`-bundle `P → M` with an equivariant map over `M` to the bundle of all
positively oriented frames, where the spin group acts on frames through its double covering of the
special orthogonal group.  No metric is used. -/
structure Reduction (o : Manifold.Orientation I M) where
  /-- The total space `P` of the principal bundle. -/
  TotalSpace : Type u
  /-- The topology of the total space. -/
  [topologicalSpace : TopologicalSpace TotalSpace]
  /-- The right action of the spin group on the total space. -/
  [mulAction : MulAction (spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))ᵐᵒᵖ TotalSpace]
  /-- The map to the bundle of positively oriented frames. -/
  toFrame : C(TotalSpace, OrientedFrameBundle o)
  /-- The projection of the total space to the manifold is a principal bundle. -/
  isRightPrincipalBundle :
    IsRightPrincipalBundle (spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))
      fun p : TotalSpace => OrientedFrameBundle.proj (toFrame p)
  /-- The map to the frames is equivariant. -/
  toFrame_smul : ∀ (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : TotalSpace),
    toFrame (op g • p) =
      OrientedFrameBundle.frameOfMatrix (toFrame p) (toDetPos _ (rotation _ g))

namespace Reduction

variable {o : Manifold.Orientation I M}

instance (ξ : Reduction.{u} o) : TopologicalSpace ξ.TotalSpace := ξ.topologicalSpace

instance (ξ : Reduction.{u} o) :
    MulAction (spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))ᵐᵒᵖ ξ.TotalSpace := ξ.mulAction

/-- Two reductions are equivalent if an equivariant homeomorphism of the total spaces carries the
map of the one to the frames to the map of the other, up to a homotopy through equivariant maps over
the manifold. -/
def Equivalent (ξ ξ' : Reduction.{u} o) : Prop :=
  ∃ ψ : ξ.TotalSpace ≃ₜ ξ'.TotalSpace,
    (∀ (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : ξ.TotalSpace),
      ψ (op g • p) = op g • ψ p) ∧
    ∃ F : (ξ'.toFrame.comp (ψ : C(ξ.TotalSpace, ξ'.TotalSpace))).Homotopy ξ.toFrame,
      (∀ t p, OrientedFrameBundle.proj (F (t, p)) = OrientedFrameBundle.proj (ξ.toFrame p)) ∧
      ∀ (t : unitInterval) (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : ξ.TotalSpace),
        F (t, op g • p) =
          OrientedFrameBundle.frameOfMatrix (F (t, p)) (toDetPos _ (rotation _ g))

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A spin structure for a metric is a reduction of the structure group. -/
def ofPair (ξ : Manifold.Orientation.SpinStructure.Pair.{u} o) : Reduction.{u} o where
  TotalSpace := ξ.TotalSpace
  toFrame := (orthonormalInclusion o).comp ξ.toFrame
  isRightPrincipalBundle := ξ.isRightPrincipalBundle
  toFrame_smul g p := congrArg Subtype.val (toFrame_smul_eq g p)

variable (o) in
/-- A deformation of the positively oriented frames onto the orthonormal ones that commutes with
rotations. -/
def deformation : C(OrientedFrameBundle o × unitInterval, OrientedFrameBundle o) :=
  have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
  (exists_equivariant_deformation o).choose

/-- The deformation begins at the given frame. -/
theorem deformation_zero (p : OrientedFrameBundle o) : deformation o (p, 0) = p :=
  have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
  (exists_equivariant_deformation o).choose_spec.1 p

/-- The deformation does not move the point at which a frame is based. -/
theorem proj_deformation (p : OrientedFrameBundle o) (t : unitInterval) :
    OrientedFrameBundle.proj (deformation o (p, t)) = OrientedFrameBundle.proj p :=
  have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
  (exists_equivariant_deformation o).choose_spec.2.1 p t

/-- The deformation commutes with rotations. -/
theorem deformation_frameOfMatrix (p : OrientedFrameBundle o)
    (A : Matrix.specialOrthogonalGroup (Fin (finrank ℝ E)) ℝ) (t : unitInterval) :
    deformation o (OrientedFrameBundle.frameOfMatrix p (toDetPos _ A), t) =
      OrientedFrameBundle.frameOfMatrix (deformation o (p, t)) (toDetPos _ A) :=
  have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
  (exists_equivariant_deformation o).choose_spec.2.2.2.2 (toDetPos _ A)
    (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).1 p t

variable (o) in
/-- The orthonormal frame at the end of the deformation. -/
def polarFrame : C(OrientedFrameBundle o, OrientedOrthonormalFrameBundle o) where
  toFun p := ⟨deformation o (p, 1),
    have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
    (exists_equivariant_deformation o).choose_spec.2.2.1 p⟩
  continuous_toFun := ((map_continuous _).comp (Continuous.prodMk_left 1)).subtype_mk _

/-- The deformation does not move orthonormal frames. -/
theorem polarFrame_coe (p : OrientedOrthonormalFrameBundle o) : polarFrame o p.1 = p :=
  have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
  Subtype.ext ((exists_equivariant_deformation o).choose_spec.2.2.2.1 p.1 p.2 1)

/-- The orthonormal frame is based at the same point. -/
theorem proj_polarFrame (p : OrientedFrameBundle o) :
    OrientedFrameBundle.proj (polarFrame o p).1 = OrientedFrameBundle.proj p :=
  proj_deformation p 1

/-- The orthonormal frame of a turned frame. -/
theorem polarFrame_frameOfMatrix (p : OrientedFrameBundle o)
    (A : Matrix.specialOrthogonalGroup (Fin (finrank ℝ E)) ℝ) :
    polarFrame o (OrientedFrameBundle.frameOfMatrix p (toDetPos _ A)) = turn (polarFrame o p) A :=
  Subtype.ext (deformation_frameOfMatrix p A 1)

/-- A reduction of the structure group gives a spin structure for any metric. -/
def toPair (ξ : Reduction.{u} o) : Manifold.Orientation.SpinStructure.Pair.{u} o where
  TotalSpace := ξ.TotalSpace
  toFrame := (polarFrame o).comp ξ.toFrame
  isRightPrincipalBundle := by
    simpa only [ContinuousMap.comp_apply, proj_polarFrame] using ξ.isRightPrincipalBundle
  toFrame_smul g p j := by
    have h := congrArg (polarFrame o) (ξ.toFrame_smul g p)
    rw [polarFrame_frameOfMatrix] at h
    exact congrArg (fun q : OrientedOrthonormalFrameBundle o => q.1.1.2 j) h

attribute [local instance] isTopologicalGroup_spin

/-- Equivalent reductions give the same spin structure. -/
theorem Equivalent.toPair {ξ ξ' : Reduction.{u} o} (h : ξ.Equivalent ξ') :
    ξ.toPair.Equivalent ξ'.toPair := by
  obtain ⟨ψ, hψ, F, hF, hFS⟩ := h
  let _ := spinAction o
  let _ : MulAction ℤˣ ξ.TotalSpace := MulAction.compHom ξ.TotalSpace
    ((spinSign (finrank ℝ E)).toOpposite fun x y => commute_spinSign x _)
  have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
  have := continuousSMul_of_isRightPrincipalBundle ξ.isRightPrincipalBundle
  have := t2Space_spin (finrank ℝ E)
  have hε : ∀ (ε : ℤˣ) (p : ξ.TotalSpace), ε • p = op (spinSign (finrank ℝ E) ε) • p :=
    fun _ _ => rfl
  have hq : ∀ φ : C(ξ.TotalSpace, OrientedOrthonormalFrameBundle o),
      (∀ (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : ξ.TotalSpace),
        φ (op g • p) = op g • φ p) →
      (∀ p, OrientedFrameBundle.proj (φ p).1 = OrientedFrameBundle.proj (ξ.toFrame p)) →
        IsQuotientCoveringMap φ ℤˣ := fun φ hφ hφp =>
    isCentralQuotient_proj.isQuotientCoveringMap hε φ.continuous hφ
      (by simpa only [hφp] using ξ.isRightPrincipalBundle)
  let G := (ContinuousMap.Homotopy.refl (polarFrame o)).comp F
  have hG : ∀ (t : unitInterval) (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))
      (p : ξ.TotalSpace), G (t, op g • p) = op g • G (t, p) := fun t g p =>
    (congrArg (polarFrame o) (hFS t g p)).trans (polarFrame_frameOfMatrix _ _)
  have hGp : ∀ t p, OrientedFrameBundle.proj (G (t, p)).1 =
      OrientedFrameBundle.proj (ξ.toFrame p) := fun t p =>
    (proj_polarFrame _).trans (hF t p)
  obtain ⟨χ, hχ, hχS⟩ := exists_homeomorph_of_homotopy hε
    (hq _ (fun g p => by rw [← G.apply_one, ← G.apply_one, hG])
      fun p => by rw [← G.apply_one, hGp])
    (hq _ (fun g p => by rw [← G.apply_zero, ← G.apply_zero, hG])
      fun p => by rw [← G.apply_zero, hGp]) G hG
  refine ⟨χ.trans ψ, fun p => ?_, fun g p => ?_, fun p => hχ p⟩
  · exact congrArg (fun q : OrientedOrthonormalFrameBundle o => OrientedFrameBundle.proj q.1) (hχ p)
  · exact (congrArg ψ (hχS g p)).trans (hψ g _)

/-- Two spin structures that are the same are equivalent as reductions. -/
theorem equivalent_ofPair {ξ ξ' : Manifold.Orientation.SpinStructure.Pair.{u} o}
    (h : ξ.Equivalent ξ') : (ofPair ξ).Equivalent (ofPair ξ') := by
  obtain ⟨ψ, -, hψ, h⟩ := h
  have h1 : (ofPair ξ').toFrame.comp (ψ : C(ξ.TotalSpace, ξ'.TotalSpace)) = (ofPair ξ).toFrame :=
    ContinuousMap.ext fun p => congrArg Subtype.val (h p)
  refine ⟨ψ, hψ, (ContinuousMap.Homotopy.refl _).cast h1.symm rfl,
    fun _ _ => rfl, fun t g p => ?_⟩
  exact (ofPair ξ).toFrame_smul g p

/-- The reduction of a spin structure for a metric gives the spin structure back. -/
theorem toPair_ofPair (ξ : Manifold.Orientation.SpinStructure.Pair.{u} o) :
    (ofPair ξ).toPair.Equivalent ξ :=
  ⟨Homeomorph.refl _, fun _ => (proj_polarFrame _).symm, fun _ _ => rfl,
    fun _ => (polarFrame_coe _).symm⟩

/-- A reduction is equivalent to that of its spin structure. -/
theorem equivalent_ofPair_toPair (ξ : Reduction.{u} o) : (ofPair ξ.toPair).Equivalent ξ := by
  have h : ∀ (t : unitInterval) (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))
      (p : ξ.TotalSpace), deformation o (ξ.toFrame (op g • p), t) =
        OrientedFrameBundle.frameOfMatrix (deformation o (ξ.toFrame p, t))
          (toDetPos _ (rotation _ g)) := fun t g p => by
    rw [ξ.toFrame_smul, deformation_frameOfMatrix]
  exact ⟨Homeomorph.refl _, fun _ _ => rfl,
    { toFun := fun z => deformation o (ξ.toFrame z.2, z.1)
      continuous_toFun := (map_continuous _).comp
        (((map_continuous ξ.toFrame).comp continuous_snd).prodMk continuous_fst)
      map_zero_left := fun p => deformation_zero _
      map_one_left := fun p => rfl },
    fun t p => (proj_deformation _ t).trans (proj_polarFrame _).symm, h⟩

variable (o) in
/-- **Spin structures do not depend on the metric.**  The reductions of the structure group of the
tangent bundle to the spin group, up to equivalence, are the spin structures for any Riemannian
metric. -/
def classEquiv : Quot (Equivalent (o := o)) ≃ Manifold.Orientation.SpinStructure.{u} o where
  toFun := Quot.map toPair fun _ _ h => h.toPair
  invFun := Quot.map ofPair fun _ _ h => equivalent_ofPair h
  left_inv := by
    rintro ⟨ξ⟩
    exact Quot.sound (equivalent_ofPair_toPair ξ)
  right_inv := by
    rintro ⟨ξ⟩
    exact Quot.sound (toPair_ofPair ξ)

section Character

variable [ConnectedSpace M] {p₀ : OrientedFrameBundle o}

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The homomorphism `σ` from the fundamental group of the bundle of positively oriented frames is
the character of a reduction `P`: it is `1` on a loop of frames exactly when the loop can be
deformed to the image of a loop of `P`. -/
def IsCharacter (ξ : Reduction.{u} o) (σ : SpinStructureB o p₀) : Prop :=
  ∀ (ℓ : C(Circle, OrientedFrameBundle o)) (g : FundamentalGroup (OrientedFrameBundle o) p₀),
    FundamentalGroup.RepresentsLoop g ℓ →
      (σ.1 g = 1 ↔ ∃ m : C(Circle, ξ.TotalSpace), (ξ.toFrame.comp m).Homotopic ℓ)

variable (o) in
omit [ConnectedSpace M] in
/-- The map that makes a frame orthonormal is homotopic to the identity. -/
theorem homotopic_polarFrame :
    (ContinuousMap.id (OrientedFrameBundle o)).Homotopic
      ((orthonormalInclusion o).comp (polarFrame o)) :=
  ⟨{ toFun := fun z => deformation o z.swap
     continuous_toFun := (map_continuous _).comp continuous_swap
     map_zero_left := deformation_zero
     map_one_left := fun _ => rfl }⟩

omit [ConnectedSpace M] in
/-- A loop of frames can be deformed to the image of a loop of the total space exactly when the loop
of the orthonormal frames made of it lifts to the total space. -/
theorem exists_lift_polarFrame_iff (ξ : Reduction.{u} o) (ℓ : C(Circle, OrientedFrameBundle o)) :
    (∃ m : C(Circle, ξ.TotalSpace), ∀ z, ξ.toPair.toFrame (m z) = polarFrame o (ℓ z)) ↔
      ∃ m : C(Circle, ξ.TotalSpace), (ξ.toFrame.comp m).Homotopic ℓ := by
  have h : ∀ ℓ' : C(Circle, OrientedFrameBundle o),
      ℓ'.Homotopic (((orthonormalInclusion o).comp (polarFrame o)).comp ℓ') := fun ℓ' =>
    ContinuousMap.Homotopic.comp (homotopic_polarFrame o) (ContinuousMap.Homotopic.refl ℓ')
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, (h _).trans ?_⟩
    have h1 : ((orthonormalInclusion o).comp (polarFrame o)).comp (ξ.toFrame.comp m) =
        ((orthonormalInclusion o).comp (polarFrame o)).comp ℓ :=
      ContinuousMap.ext fun z => congrArg Subtype.val (hm z)
    rw [h1]
    exact (h ℓ).symm
  · rintro ⟨m, hm⟩
    let _ := signSMul ξ.toPair
    exact exists_lift_of_homotopic (isQuotientCoveringMap_toFrame ξ.toPair).isCoveringMap
      (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl (polarFrame o)) hm)
      ⟨m, fun _ => rfl⟩

/-- The character of a reduction is that of its spin structure for a metric. -/
theorem isCharacter_toPair_iff (ξ : Reduction.{u} o) (σ : SpinStructureB o p₀) :
    SpinReduction.IsCharacter ξ.toPair σ ↔ ξ.IsCharacter σ := by
  constructor
  · intro h ℓ g hg
    rw [← exists_lift_polarFrame_iff]
    exact h ((polarFrame o).comp ℓ) g (hg.of_homotopic (ContinuousMap.Homotopic.comp
      (homotopic_polarFrame o) (ContinuousMap.Homotopic.refl ℓ)))
  · intro h ℓ g hg
    rw [h _ g hg, ← exists_lift_polarFrame_iff]
    simp only [ContinuousMap.comp_apply, orthonormalInclusion, ContinuousMap.coe_mk, polarFrame_coe]
    exact Iff.rfl

end Character

end Reduction

end Reduction

section Main

universe v w u'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} [ConnectedSpace M] [T2Space M] [SigmaCompactSpace M]

/-- **Spin structures are reductions of the structure group.**  Let `M` be a connected smooth
manifold with an orientation.  The homomorphisms from the fundamental group of the bundle of
positively oriented frames to `{1, -1}` that take the value `-1` on the loops that turn a plane of a
frame once around correspond one to one to the reductions of the structure group of the tangent
bundle to the spin group, up to equivalence.  A homomorphism corresponds to the class of `P` when
its value on a loop of frames is `1` exactly for the loops that can be deformed to the image of a
loop of `P`. -/
theorem exists_equiv_reduction (p₀ : OrientedFrameBundle o) :
    ∃ Φ : SpinStructureB o p₀ ≃ Quot (Reduction.Equivalent.{max u v u'} (o := o)),
      ∀ (σ : SpinStructureB o p₀) (ξ : Reduction.{max u v u'} o),
        Φ σ = Quot.mk _ ξ ↔ ξ.IsCharacter σ := by
  have : FiniteDimensional ℝ E := by
    obtain ⟨b, -⟩ := p₀.2
    exact b.finiteDimensional_of_finite
  obtain ⟨g⟩ := FloerAnalysis.exists_riemannianMetric_of_modelWithCorners (I := I) (M := M)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Φ, hΦ⟩ := exists_equiv_isCharacter.{u, v, w, u'} p₀
  refine ⟨Φ.trans (Reduction.classEquiv o).symm, fun σ ξ => ?_⟩
  rw [Equiv.trans_apply, Equiv.symm_apply_eq, ← Reduction.isCharacter_toPair_iff, ← hΦ]
  exact Iff.rfl

end Main

end FurtherNotions.SpinReduction
