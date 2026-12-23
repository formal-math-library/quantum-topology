/-
Spin structures in rigid form as lifts of the bundle of oriented orthonormal frames.
-/
import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.FurtherNotions.SpinReduction.SpinStructures
import Canon.Lemmas.SpinTQFT.Rigid.HomotopicCircleLoops
import Canon.Lemmas.SpinTQFT.Rigid.Transport

/-!
# Spin structures in rigid form are lifts of the frame bundle

Let `M` be a smooth manifold of positive dimension `n`, connected or not, with an orientation and a
Riemannian metric.  A spin structure in rigid form on `M` is a transport with values `1` and `-1`
along the paths of positively oriented frames (`Manifold.RigidSpinStructure`).  A lift of the
bundle `P_SO(M)` of positively oriented orthonormal frames is a principal `Spin(n)`-bundle `P` over
`M` with an equivariant map to `P_SO(M)`.  This file proves that the isomorphism classes of the
first correspond to the isomorphism classes of the second: the transport around a loop of
orthonormal frames is `1` exactly when the loop lifts to `P`.

## Main definitions

* `FurtherNotions.SpinReduction.IsTransport ξ q`: the spin structure `q` in rigid form is the transport
  of the principal bundle `ξ` with its map to `P_SO(M)`.

## Main statements

* `FurtherNotions.SpinReduction.exists_equiv_isTransport`: the isomorphism classes correspond.
* `FurtherNotions.SpinReduction.IsTransport.isPullback_iff`: the structures in rigid form of one
  principal bundle are an isomorphism class.
-/

open scoped Manifold ContDiff
open Module MulOpposite InnerProductSpace Bundle Manifold FundamentalGroup

noncomputable section

universe u v w u' v'

namespace FurtherNotions.SpinReduction

section Loops

variable {X : Type*} [TopologicalSpace X]

/-- Two path transports with values `1` and `-1` that agree around every free loop differ by a
change of signs at the points. -/
theorem exists_gauge_eq_of_circleLoop {τ τ' : PathTransport X ℤˣ}
    (h : ∀ ℓ : C(Circle, X), τ.toFun (circleLoop ℓ) = τ'.toFun (circleLoop ℓ)) :
    ∃ f : X → ℤˣ, τ.gauge f = τ' := by
  refine τ.exists_gauge_eq_of_conj τ' fun x => ⟨x, .refl x, 1, fun p => ?_⟩
  obtain ⟨ℓ, hℓ⟩ := exists_circleMap p
  have h1 : ∀ t, p t = circleLoop ℓ t := fun t => (hℓ t).symm
  rw [inv_one, one_mul, mul_one, toFun_congr τ p _ h1, toFun_congr τ' p _ h1, h]

variable {P : Type*} [TopologicalSpace P] [MulAction ℤˣ P] {φ : P → X}

/-- The transport of a double covering around a free loop is `1` exactly when the loop lifts. -/
theorem pathTransport_circleLoop_eq_one_iff (hφ : IsQuotientCoveringMap φ ℤˣ)
    (S : ∀ x, φ ⁻¹' {x}) (ℓ : C(Circle, X)) :
    (hφ.pathTransport S).toFun (circleLoop ℓ) = 1 ↔ ∃ m : C(Circle, P), ∀ z, φ (m z) = ℓ z := by
  have h1 := representsLoop_fromPath (circleLoop ℓ) ℓ fun _ => rfl
  rw [← holonomy_eq_one_iff_exists_lift hφ (S (ℓ 1)) h1,
    hφ.fundamentalGroupToMulOpposite_eq_one_iff]
  change hφ.fiberEquivGroup _ _ = 1 ↔ _
  rw [hφ.fiberEquivGroup_eq_iff, one_smul]
  exact Subtype.ext_iff.symm

end Loops

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {o : Manifold.Orientation I M}
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] isTopologicalGroup_spin t2Space_spin

/-- The spin structure `q` in rigid form is the transport of the pair `ξ`, a principal
`Spin(n)`-bundle `P` with an equivariant map to `P_SO(M)`: the transport around a loop of
orthonormal frames is `1` exactly when the loop lifts to `P`. -/
def IsTransport (ξ : Orientation.SpinStructure.Pair.{u'} o) (q : RigidSpinStructure o) : Prop :=
  ∀ ℓ : C(Circle, OrientedOrthonormalFrameBundle o),
    q.toFun (circleLoop ((orthonormalInclusion o).comp ℓ)) = 1 ↔
      ∃ m : C(Circle, ξ.TotalSpace), ∀ z, ξ.toFrame (m z) = ℓ z

/-- Every pair has a transport. -/
theorem exists_isTransport (ξ : Orientation.SpinStructure.Pair.{u'} o) :
    ∃ q : RigidSpinStructure o, IsTransport ξ q := by
  let _ := signSMul ξ
  let _ := spinAction o
  have := continuousSMul_of_isRightPrincipalBundle ξ.isRightPrincipalBundle
  have hφ := isQuotientCoveringMap_toFrame ξ
  let S x : ξ.toFrame ⁻¹' {x} := ⟨_, (hφ.surjective x).choose_spec⟩
  let τ := (hφ.pathTransport S).comap (orthonormalFrame o)
  have hτ : ∀ ℓ : C(Circle, OrientedOrthonormalFrameBundle o),
      τ.toFun (circleLoop ((orthonormalInclusion o).comp ℓ)) = 1 ↔
        ∃ m : C(Circle, ξ.TotalSpace), ∀ z, ξ.toFrame (m z) = ℓ z := fun ℓ => by
    have h1 : (orthonormalFrame o).comp ((orthonormalInclusion o).comp ℓ) = ℓ :=
      ContinuousMap.ext fun z => orthonormalFrame_coe o (ℓ z)
    rw [← pathTransport_circleLoop_eq_one_iff hφ S ℓ]
    change (hφ.pathTransport S).toFun (circleLoop ((orthonormalFrame o).comp _)) = 1 ↔ _
    rw [h1]
  refine ⟨.ofTransport τ fun p i j h => (Int.units_eq_one_or _).resolve_left ?_, hτ⟩
  obtain ⟨δ, ℓ, hℓ, hℓr⟩ := exists_comp_eq_rotationLoop (orthonormalFrame o p) h
  obtain ⟨F⟩ := rotationLoop_homotopic_orthonormalFrame p h
  rw [τ.toFun_circleLoop_eq_of_homotopic F, ← hℓr, hτ]
  exact not_exists_lift_orbit (fun _ _ => rfl) hφ toFrame_smul_eq δ hℓ

/-- In positive dimension every spin structure in rigid form is the transport of a pair. -/
theorem exists_pair_isTransport (hE : 0 < finrank ℝ E) (q : RigidSpinStructure o) :
    ∃ ξ : Orientation.SpinStructure.Pair.{max u v} o, IsTransport ξ q := by
  let _ := spinAction o
  have := continuousSMul_spinAction (o := o)
  have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
  have := locallyPathConnectedSpace_spin (finrank ℝ E)
  have := locallyPathConnectedSpace_orthonormalFrames o
  have hX := semilocallySimplyConnected_orthonormalFrames o
  have hτ := isSpinTransport (τ := q.transport) q.map_rotationLoop
  let ξ : Orientation.SpinStructure.Pair.{max u v} o :=
    { TotalSpace := (q.transport.comap (orthonormalInclusion o)).Cover
      mulAction := hτ.mulAction
      toFrame := ⟨PathTransport.Cover.base, PathTransport.Cover.continuous_base⟩
      isRightPrincipalBundle := hτ.isRightPrincipalBundle hX isCentralQuotient_proj fun b =>
        let ⟨p, hp⟩ := OrientedFrameBundle.exists_proj_eq o hE b
        exists_section_of_frame p hp
      toFrame_smul := fun g p j => rfl }
  exact ⟨ξ, fun ℓ => (exists_lift_cover_iff hX (q.transport.comap (orthonormalInclusion o)) ℓ).symm⟩

/-- Pairs that are the same spin structure have the same transports. -/
theorem isTransport_congr {ξ : Orientation.SpinStructure.Pair.{u'} o}
    {ξ' : Orientation.SpinStructure.Pair.{v'} o} (hξ : ξ.Equivalent ξ') (q : RigidSpinStructure o) :
    IsTransport ξ q ↔ IsTransport ξ' q := by
  obtain ⟨ψ, -, -, hψ⟩ := hξ
  refine forall_congr' fun ℓ => iff_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩
    exact ⟨(ψ : C(ξ.TotalSpace, ξ'.TotalSpace)).comp m, fun z => (hψ _).trans (hm z)⟩
  · rintro ⟨m, hm⟩
    exact ⟨(ψ.symm : C(ξ'.TotalSpace, ξ.TotalSpace)).comp m, fun z => by rw [← hm z, ← hψ]; simp⟩

/-- Pairs with the same transport are the same spin structure. -/
theorem IsTransport.equivalent {ξ : Orientation.SpinStructure.Pair.{u'} o}
    {ξ' : Orientation.SpinStructure.Pair.{v'} o} {q : RigidSpinStructure o} (h : IsTransport ξ q)
    (h' : IsTransport ξ' q) : ξ.Equivalent ξ' := by
  let _ := signSMul ξ
  let _ := signSMul ξ'
  let _ := spinAction o
  have := continuousSMul_of_isRightPrincipalBundle ξ.isRightPrincipalBundle
  have := continuousSMul_of_isRightPrincipalBundle ξ'.isRightPrincipalBundle
  have hφ := isQuotientCoveringMap_toFrame ξ
  have hφ' := isQuotientCoveringMap_toFrame ξ'
  have := locallyPathConnectedSpace_orthonormalFrames o
  let S x : ξ.toFrame ⁻¹' {x} := ⟨_, (hφ.surjective x).choose_spec⟩
  let S' x : ξ'.toFrame ⁻¹' {x} := ⟨_, (hφ'.surjective x).choose_spec⟩
  obtain ⟨f, hf⟩ := exists_gauge_eq_of_circleLoop (τ := hφ.pathTransport S)
    (τ' := hφ'.pathTransport S') fun ℓ => units_eq_of_eq_one_iff (by
      rw [pathTransport_circleLoop_eq_one_iff, pathTransport_circleLoop_eq_one_iff, ← h ℓ, ← h' ℓ])
  -- the marked points of the first covering, changed so that the transports are equal
  let S₁ x : ξ.toFrame ⁻¹' {x} :=
    ⟨(f x)⁻¹ • (S x : ξ.TotalSpace), (hφ.map_smul _).trans (S x).2⟩
  have hS₁ : hφ.pathTransport S₁ = hφ'.pathTransport S' := by
    rw [← hf, hφ.pathTransport_eq_gauge S S₁]
    congr 1
    funext x
    rw [inv_eq_iff_eq_inv, hφ.fiberEquivGroup_eq_iff]
  obtain ⟨ψ, hψ, hψφ, hψε, -⟩ := hφ.exists_isHomeomorph_of_pathTransport_eq hφ' S₁ S'
    fun x y γ => by rw [hS₁]
  exact ⟨hψ.homeomorph, fun p => congrArg (fun x => OrientedFrameBundle.proj x.1) (hψφ p),
    map_op_smul (exists_joined_spinSign (n := finrank ℝ E)) (fun _ _ => rfl) (fun _ _ => rfl)
      hφ'.isCoveringMap toFrame_smul_eq toFrame_smul_eq hψ.continuous hψφ hψε, hψφ⟩

/-- The transports of one pair are the spin structures in rigid form that are isomorphic to one of
them. -/
theorem IsTransport.isPullback_iff {ξ : Orientation.SpinStructure.Pair.{u'} o}
    {q q' : RigidSpinStructure o} (h : IsTransport ξ q) :
    q.IsPullback id q' ∅ ↔ IsTransport ξ q' := by
  have hid : OrientedFrameBundle.push (Orientation.Preserves.id o) contMDiff_id =
      ContinuousMap.id (OrientedFrameBundle o) := ContinuousMap.ext fun p =>
    (OrientedFrameBundle.isImageFrame_push _ _ p).eq ⟨rfl, fun i => by rw [tangentMap_id]; rfl⟩
  rw [RigidSpinStructure.isPullback_iff (Orientation.Preserves.id o) contMDiff_id, hid]
  constructor
  · rintro ⟨k, -, hk⟩ ℓ
    have h1 : q.toFun (circleLoop ((orthonormalInclusion o).comp ℓ)) =
        q'.toFun (circleLoop ((orthonormalInclusion o).comp ℓ)) := by
      rw [← q.transport_toFun, hk, PathTransport.gauge_toFun, mul_comm, mul_inv_cancel_left]
      rfl
    rw [← h1, h ℓ]
  · intro h'
    obtain ⟨k, hk⟩ := exists_gauge_eq_of_circleLoop (τ := q'.transport) (τ' := q.transport)
      fun ℓ => by
        let F : ℓ.Homotopy ((orthonormalInclusion o).comp ((orthonormalFrame o).comp ℓ)) :=
          (orthonormalDeformation o).comp (.refl ℓ)
        rw [PathTransport.toFun_circleLoop_eq_of_homotopic _ F,
          PathTransport.toFun_circleLoop_eq_of_homotopic _ F]
        exact units_eq_of_eq_one_iff ((h' _).trans (h _).symm)
    exact ⟨k, fun _ h => h.elim, hk.symm⟩

/-- **Spin structures in rigid form are the lifts of the oriented orthonormal frame bundle.**  Let
`M` be a smooth manifold of positive dimension `n`, connected or not, with an orientation and a
Riemannian metric.  The isomorphism classes of spin structures in rigid form on `M` correspond one
to one to the isomorphism classes of principal `Spin(n)`-bundles `P` over `M` with an equivariant
map to the bundle `P_SO(M)` of positively oriented orthonormal frames.  The class of `q` corresponds
to the class of `P` when the transport of `q` around a loop of orthonormal frames is `1` exactly for
the loops that lift to `P`. -/
theorem exists_equiv_isTransport (hE : 0 < finrank ℝ E) :
    ∃ Φ : Quot (fun q q' : RigidSpinStructure o => q.IsPullback id q' ∅) ≃
        Orientation.SpinStructure.{max u v u'} o,
      ∀ (q : RigidSpinStructure o) (ξ : Orientation.SpinStructure.Pair.{max u v u'} o),
        Φ (Quot.mk _ q) = Orientation.SpinStructure.mk ξ ↔ IsTransport ξ q := by
  have hP : ∀ q : RigidSpinStructure o,
      ∃ ξ : Orientation.SpinStructure.Pair.{max u v u'} o, IsTransport ξ q := fun q =>
    let ⟨ξ, hξ⟩ := exists_pair_isTransport hE q
    ⟨uliftPair.{u, v, w, max u v, u'} ξ, (isTransport_congr (equivalent_uliftPair ξ) q).1 hξ⟩
  choose P hP using hP
  let Φ : Quot (fun q q' : RigidSpinStructure o => q.IsPullback id q' ∅) →
      Orientation.SpinStructure.{max u v u'} o :=
    Quot.lift (fun q => Orientation.SpinStructure.mk (P q)) fun q q' h =>
      Quot.sound (((hP q).isPullback_iff.1 h).equivalent (hP q'))
  have hΦ : ∀ (q : RigidSpinStructure o) (ξ : Orientation.SpinStructure.Pair.{max u v u'} o),
      Φ (Quot.mk _ q) = Orientation.SpinStructure.mk ξ ↔ IsTransport ξ q := fun q ξ =>
    ⟨fun h => (congrArg (Quot.lift (fun ξ' => IsTransport ξ' q) fun _ _ h =>
      propext (isTransport_congr h q)) h).mp (hP q), fun h => Quot.sound ((hP q).equivalent h)⟩
  have hb : Function.Bijective Φ := by
    constructor
    · rintro ⟨q⟩ ⟨q'⟩ h
      exact Quot.sound (((hΦ q (P q')).1 (h.trans ((hΦ q' _).2 (hP q')))).isPullback_iff.2 (hP q'))
    · rintro ⟨ξ⟩
      obtain ⟨q, hq⟩ := exists_isTransport ξ
      exact ⟨Quot.mk _ q, (hΦ q ξ).2 hq⟩
  exact ⟨Equiv.ofBijective Φ hb, hΦ⟩

end FurtherNotions.SpinReduction
