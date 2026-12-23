/-
Spin structures as classes on the frame bundle and as lifts of the orthonormal frame bundle.
-/
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.FrameRotation
import Canon.Lemmas.FurtherNotions.SpinReduction.Holonomy
import Canon.Lemmas.FurtherNotions.SpinReduction.FrameAction
import Canon.Lemmas.FurtherNotions.SpinReduction.Frames
import Canon.Lemmas.StatementNotions.NullType.Twist

/-!
# Two definitions of spin structures agree

Let `M` be a connected smooth manifold with an orientation `o` and a Riemannian metric.  A spin
structure on `M` is a homomorphism from the fundamental group of the bundle of positively oriented
frames to `{1, -1}` with the value `-1` on the loops that turn a plane of a frame once around
(`Manifold.SpinStructureB`), or a principal `Spin(n)`-bundle over `M` with an equivariant map to the
bundle `P_SO(M)` of positively oriented orthonormal frames, up to isomorphism
(`Manifold.Orientation.SpinStructure`).  This file proves that the two sets of spin structures
correspond: the homomorphism has the value `1` on a loop of orthonormal frames exactly when the loop
lifts to the principal bundle.

## Main definitions

* `FurtherNotions.SpinReduction.IsCharacter ξ σ`: the homomorphism `σ` is the character of the principal
  bundle `ξ` with its map to `P_SO(M)`.

## Main statements

* `FurtherNotions.SpinReduction.exists_equiv_isCharacter`: the two sets of spin structures correspond.
-/

open scoped Manifold ContDiff
open Module MulOpposite InnerProductSpace Bundle Manifold FundamentalGroup

noncomputable section

universe u v w u' v'

namespace FurtherNotions.SpinReduction

/-- A free loop lifts to the double covering of a path transport exactly when the transport around
the loop is trivial. -/
theorem exists_lift_cover_iff {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (τ : PathTransport X ℤˣ) (ℓ : C(Circle, X)) :
    (∃ m : C(Circle, τ.Cover), ∀ z, (m z).base = ℓ z) ↔ τ.toFun (circleLoop ℓ) = 1 := by
  constructor
  · rintro ⟨m, hm⟩
    have hcov := (PathTransport.Cover.isQuotientCoveringMap_base (τ := τ) hX).isCoveringMap
    have h1 := PathTransport.Cover.monodromy_mk (τ := τ) hX (circleLoop ℓ) ⟨m 1, hm 1⟩
    rw [hcov.monodromy_mk_eq_of_lift (circleLoop ℓ) ⟨m 1, hm 1⟩
      (Γ := fun t => m (Circle.exp (2 * Real.pi * t))) (by fun_prop) (fun t => hm _)
      (by simp)] at h1
    simp only [Set.Icc.coe_one, mul_one, Circle.exp_two_pi] at h1
    exact left_eq_mul.1 (congrArg PathTransport.Cover.fiber h1)
  · intro h
    let Γ : Path (⟨ℓ 1, 1⟩ : τ.Cover) ⟨ℓ 1, 1⟩ :=
      { toFun := PathTransport.Cover.liftFun τ (circleLoop ℓ) 1
        continuous_toFun := PathTransport.Cover.continuous_liftFun _ _
        source' := PathTransport.Cover.liftFun_zero _ _
        target' := by rw [PathTransport.Cover.liftFun_one, h, mul_one] }
    obtain ⟨m, hm⟩ := exists_circleMap Γ
    refine ⟨m, fun z => ?_⟩
    obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    rw [hm]
    rfl

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {o : Manifold.Orientation I M}
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The spin group is a Hausdorff space: its double covering of the special orthogonal group is a
separated map. -/
theorem t2Space_spin (n : ℕ) : T2Space (spin (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases h : rotation n x = rotation n y
  · exact (isCoveringMap_rotation n).isSeparatedMap x y h hxy
  · obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation h
    exact ⟨_, _, hA.preimage (continuous_rotation n), hB.preimage (continuous_rotation n), hxA, hyB,
      hAB.preimage _⟩

attribute [local instance] isTopologicalGroup_spin t2Space_spin

section Pair

variable {ξ : Orientation.SpinStructure.Pair.{u'} o}

/-- The action of `{1, -1}` on the total space of a pair. -/
@[reducible]
def signSMul (ξ : Orientation.SpinStructure.Pair.{u'} o) : MulAction ℤˣ ξ.TotalSpace where
  smul ε p := op (spinSign (finrank ℝ E) ε) • p
  one_smul p := by
    change op (spinSign (finrank ℝ E) 1) • p = p
    rw [map_one, op_one, one_smul]
  mul_smul ε ε' p := by
    change op (spinSign (finrank ℝ E) (ε * ε')) • p =
      op (spinSign (finrank ℝ E) ε) • op (spinSign (finrank ℝ E) ε') • p
    rw [mul_comm, map_mul, op_mul, mul_smul]

/-- The map of a pair to the frames is equivariant for the action of the spin group on frames. -/
theorem toFrame_smul_eq (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : ξ.TotalSpace) :
    letI := spinAction o
    ξ.toFrame (op g • p) = op g • ξ.toFrame p := by
  let _ := spinAction o
  obtain ⟨e, hb, he⟩ := ξ.isRightPrincipalBundle (OrientedFrameBundle.proj (ξ.toFrame p).1)
  have h1 := he p (e.mem_source.2 hb) g
  have h2 : OrientedFrameBundle.proj (ξ.toFrame (op g • p)).1 =
      OrientedFrameBundle.proj (ξ.toFrame p).1 := by
    rw [← e.coe_fst h1.1, h1.2, e.coe_fst (e.mem_source.2 hb)]
  exact Subtype.ext (Subtype.ext (Prod.ext h2 (funext fun j => ξ.toFrame_smul g p j)))

/-- The map of a pair to the frames is a double covering. -/
theorem isQuotientCoveringMap_toFrame (ξ : Orientation.SpinStructure.Pair.{u'} o) :
    letI := signSMul ξ
    IsQuotientCoveringMap ξ.toFrame ℤˣ := by
  let _ := signSMul ξ
  let _ := spinAction o
  have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
  exact isCentralQuotient_proj.isQuotientCoveringMap (fun _ _ => rfl) (map_continuous ξ.toFrame)
    toFrame_smul_eq ξ.isRightPrincipalBundle

/-- A pair with its total space moved to a larger universe. -/
def uliftPair (ξ : Orientation.SpinStructure.Pair.{u'} o) :
    Orientation.SpinStructure.Pair.{max u' v'} o where
  TotalSpace := ULift.{v'} ξ.TotalSpace
  toFrame := ξ.toFrame.comp ⟨ULift.down, continuous_uliftDown⟩
  isRightPrincipalBundle b := by
    obtain ⟨e, hb, he⟩ := ξ.isRightPrincipalBundle b
    exact ⟨e.compHomeomorph Homeomorph.ulift, hb, fun p hp g => he p.down hp g⟩
  toFrame_smul g p j := ξ.toFrame_smul g p.down j

/-- A pair is the same spin structure in a larger universe. -/
theorem equivalent_uliftPair (ξ : Orientation.SpinStructure.Pair.{u'} o) :
    ξ.Equivalent (uliftPair.{u, v, w, u', v'} ξ) :=
  ⟨Homeomorph.ulift.symm, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

end Pair

section Frames

/-- The loop that turns a plane of an orthonormal frame once around is the loop of translates of the
frame by a path of the spin group from `1` to `-1`. -/
theorem exists_comp_eq_rotationLoop (x : OrientedOrthonormalFrameBundle o)
    {i j : Fin (finrank ℝ E)} (h : i ≠ j) :
    letI := spinAction o
    ∃ (δ : Path (1 : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (spinSign (finrank ℝ E) (-1)))
      (ℓ : C(Circle, OrientedOrthonormalFrameBundle o)),
      (∀ t : unitInterval, ℓ (Circle.exp (2 * Real.pi * t)) = op (δ t) • x) ∧
        (orthonormalInclusion o).comp ℓ = OrientedFrameBundle.rotationLoop x.1 i j h := by
  let _ := spinAction o
  have := continuousSMul_spinAction (o := o)
  have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
  obtain ⟨δ, hδ⟩ := exists_path_planeRotation i j h
  obtain ⟨ℓ, hℓ⟩ := exists_circleMap ((orbitPath x δ).cast (by simp)
    (isCentralQuotient_proj.smul_centre _ x).symm)
  refine ⟨δ, ℓ, hℓ, ContinuousMap.ext fun z => ?_⟩
  obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
  rw [← OrientedFrameBundle.frameOfMatrix_rotationLoop]
  refine (congrArg Subtype.val (hℓ t)).trans ?_
  exact congrArg (OrientedFrameBundle.frameOfMatrix x.1) (Subtype.ext (hδ t))

/-- The loop that turns a plane of a frame once around is homotopic to the one of the orthonormal
frame that the Gram–Schmidt process makes of it. -/
theorem rotationLoop_homotopic_orthonormalFrame (p : OrientedFrameBundle o)
    {i j : Fin (finrank ℝ E)} (h : i ≠ j) :
    (OrientedFrameBundle.rotationLoop p i j h).Homotopic
      (OrientedFrameBundle.rotationLoop (orthonormalFrame o p).1 i j h) :=
  ⟨{ toFun := fun z => OrientedFrameBundle.rotateMap i j h (orthonormalDeformation o (z.1, p), z.2)
     continuous_toFun := by fun_prop
     map_zero_left := fun z => by simp
     map_one_left := fun z => by
       rw [ContinuousMap.Homotopy.apply_one]
       rfl }⟩

/-- Every element of the fundamental group of the bundle of positively oriented frames represents a
loop of orthonormal frames. -/
theorem exists_representsLoop_orthonormal {p₀ : OrientedFrameBundle o}
    (g : FundamentalGroup (OrientedFrameBundle o) p₀) :
    ∃ ℓ : C(Circle, OrientedOrthonormalFrameBundle o),
      RepresentsLoop g ((orthonormalInclusion o).comp ℓ) := by
  obtain ⟨ℓ, hℓ⟩ := exists_representsLoop_self g
  exact ⟨(orthonormalFrame o).comp ℓ, hℓ.of_homotopic
    (ContinuousMap.Homotopic.comp ⟨orthonormalDeformation o⟩ (ContinuousMap.Homotopic.refl ℓ))⟩

/-- Two signs that are `1` under the same condition are equal. -/
theorem units_eq_of_eq_one_iff {a b : ℤˣ} (h : a = 1 ↔ b = 1) : a = b := by
  rcases Int.units_eq_one_or a with rfl | rfl
  · exact (h.1 rfl).symm
  · exact ((Int.units_eq_one_or b).resolve_left fun h1 => absurd (h.2 h1) (by decide)).symm

/-- The restriction to `P_SO(M)` of a path transport with the value `-1` on the loops that turn a
plane of a frame once around satisfies the condition under which the action of the spin group lifts
to the double covering. -/
theorem isSpinTransport {τ : PathTransport (OrientedFrameBundle o) ℤˣ}
    (hτ : ∀ (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (h : i ≠ j),
      τ.toFun (circleLoop (OrientedFrameBundle.rotationLoop p i j h)) = -1) :
    letI := spinAction o
    haveI := continuousSMul_spinAction (o := o)
    IsSpinTransport (spinSign (finrank ℝ E)) (τ.comap (orthonormalInclusion o)) := by
  let _ := spinAction o
  have := continuousSMul_spinAction (o := o)
  have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
  refine ⟨fun ε g => commute_spinSign ε g, isCentralQuotient_proj.smul_centre,
    exists_joined_spinSign, fun ε ε' δ x => ?_⟩
  let δ' : Path (1 : spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))
      (spinSign (finrank ℝ E) (ε * ε')) :=
    (δ.map (f := fun g => spinSign (finrank ℝ E) ε * g) (by fun_prop)).cast
      (by rw [← map_mul, Int.units_mul_self, map_one]) (by rw [map_mul])
  have hδ' : ∀ t, rotation _ (δ' t) = rotation _ (δ t) := fun t => by
    change rotation _ (spinSign (finrank ℝ E) ε * δ t) = _
    rw [map_mul, rotation_spinSign, one_mul]
  -- the loop of matrices and the character of the fundamental group of the matrices
  let ℓ : Path (1 : ↥(Matrix.DetPos (Fin (finrank ℝ E)))) 1 :=
    { toFun := fun t => toDetPos _ (rotation _ (δ' t))
      continuous_toFun := (map_continuous _).comp ((continuous_rotation _).comp δ'.continuous)
      source' := by
        rw [δ'.source, map_one]
        rfl
      target' := by
        rw [δ'.target, rotation_spinSign]
        rfl }
  let χ : FundamentalGroup ↥(Matrix.DetPos (Fin (finrank ℝ E))) 1 →* ℤˣ :=
    (τ.holonomyHom x.1).comp (FundamentalGroup.mapOfEq (OrientedFrameBundle.frameOfMatrix x.1)
      (OrientedFrameBundle.frameOfMatrix_one x.1))
  have hχ : ∀ m : Path (1 : ↥(Matrix.DetPos (Fin (finrank ℝ E)))) 1,
      χ (fromPath (Path.Homotopic.Quotient.mk m)) =
        τ.toFun (m.map (map_continuous (OrientedFrameBundle.frameOfMatrix x.1))) := fun m => by
    rw [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply]
    change τ.holonomyHom x.1 ((Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk m)
      (OrientedFrameBundle.frameOfMatrix x.1)).cast _ _) = _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    refine (τ.holonomyHom_mk _).trans ?_
    rw [τ.map_cast, Int.units_inv_eq_self]
  have hrot : ∀ (i j : Fin (finrank ℝ E)) (h : i ≠ j), χ (Matrix.rotationClass i j h) = -1 :=
    fun i j h => by
      refine (hχ _).trans (.trans ?_ (hτ x.1 i j h))
      exact τ.toFun_congr _ _ fun t => OrientedFrameBundle.frameOfMatrix_rotationLoop x.1 i j h _
  rw [← monoidHom_eq_of_path χ hrot (ε * ε') δ' ℓ fun t => rfl, hχ]
  exact τ.toFun_congr _ _ fun t => congrArg (OrientedFrameBundle.frameOfMatrix x.1)
    (congrArg (toDetPos _) (hδ' t).symm)

/-- `P_SO(M)` has a section near each point that carries a positively oriented frame. -/
theorem exists_section_of_frame (q : OrientedFrameBundle o) {b : M}
    (hq : OrientedFrameBundle.proj q = b) :
    ∃ (U : Set M) (s : U → OrientedOrthonormalFrameBundle o), IsOpen U ∧ b ∈ U ∧ Continuous s ∧
      ∀ y, OrientedFrameBundle.proj (s y).1 = y := by
  have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
  obtain ⟨K, -, hK, hK1, -⟩ :=
    OrientedFrameBundle.exists_orthonormal_deformation_of_riemannianBundle o
  obtain ⟨U, hU, hb, T, hT, hTU, -⟩ := OrientedFrameBundle.exists_isOpen_transport o b
  refine ⟨U, fun y => ⟨K (T q y, 1), hK1 _⟩, hU, hb, ?_, fun y => ?_⟩
  · have h1 : Continuous fun y : U => T q y :=
      hT.comp_continuous (f := fun y : U => (q, (y : M))) (by fun_prop)
        fun y => ⟨hq ▸ hb, y.2⟩
    exact Continuous.subtype_mk ((map_continuous K).comp (h1.prodMk continuous_const)) _
  · exact (hK _ _).trans (hTU _ _ (hq ▸ hb) y.2)

end Frames

section Character

variable [ConnectedSpace M] {p₀ : OrientedFrameBundle o}

/-- The homomorphism `σ` is the character of the pair `ξ`, a principal `Spin(n)`-bundle `P` with an
equivariant map to `P_SO(M)`: its value on a loop of orthonormal frames is `1` exactly when the loop
lifts to `P`. -/
def IsCharacter (ξ : Orientation.SpinStructure.Pair.{u'} o) (σ : SpinStructureB o p₀) : Prop :=
  ∀ (ℓ : C(Circle, OrientedOrthonormalFrameBundle o))
    (g : FundamentalGroup (OrientedFrameBundle o) p₀),
    RepresentsLoop g ((orthonormalInclusion o).comp ℓ) →
      (σ.1 g = 1 ↔ ∃ m : C(Circle, ξ.TotalSpace), ∀ z, ξ.toFrame (m z) = ℓ z)

variable (p₀) in
/-- Every pair has a character. -/
theorem exists_isCharacter (ξ : Orientation.SpinStructure.Pair.{u'} o) :
    ∃ σ : SpinStructureB o p₀, IsCharacter ξ σ := by
  let _ := signSMul ξ
  let _ := spinAction o
  have := continuousSMul_of_isRightPrincipalBundle ξ.isRightPrincipalBundle
  have hφ := isQuotientCoveringMap_toFrame ξ
  obtain ⟨e, he⟩ := hφ.surjective (orthonormalFrame o p₀)
  let χ : FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ :=
    (MulOpposite.opMulEquiv (M := ℤˣ)).symm.toMonoidHom.comp
      ((hφ.fundamentalGroupToMulOpposite ⟨e, he⟩).comp
        (FundamentalGroup.map (orthonormalFrame o) p₀))
  have hχ : ∀ (ℓ : C(Circle, OrientedOrthonormalFrameBundle o))
      (g : FundamentalGroup (OrientedFrameBundle o) p₀),
      RepresentsLoop g ((orthonormalInclusion o).comp ℓ) →
        (χ g = 1 ↔ ∃ m : C(Circle, ξ.TotalSpace), ∀ z, ξ.toFrame (m z) = ℓ z) := by
    intro ℓ g hg
    have h1 : (orthonormalFrame o).comp ((orthonormalInclusion o).comp ℓ) = ℓ :=
      ContinuousMap.ext fun z => orthonormalFrame_coe o (ℓ z)
    have h2 := hg.map (orthonormalFrame o)
    rw [h1] at h2
    rw [← holonomy_eq_one_iff_exists_lift hφ ⟨e, he⟩ h2]
    exact (MulOpposite.opMulEquiv (M := ℤˣ)).symm.map_eq_one_iff
  refine ⟨⟨χ, fun p i j h g hg => ?_⟩, hχ⟩
  obtain ⟨δ, ℓ, hℓ, hℓr⟩ := exists_comp_eq_rotationLoop (orthonormalFrame o p) h
  have h1 := (hχ ℓ g (hℓr ▸ hg.of_homotopic (rotationLoop_homotopic_orthonormalFrame p h))).not.2
    (not_exists_lift_orbit (fun _ _ => rfl) hφ toFrame_smul_eq δ hℓ)
  exact (Int.units_eq_one_or _).resolve_left h1

/-- A pair has at most one character. -/
theorem IsCharacter.eq {ξ : Orientation.SpinStructure.Pair.{u'} o} {σ σ' : SpinStructureB o p₀}
    (h : IsCharacter ξ σ) (h' : IsCharacter ξ σ') : σ = σ' := by
  refine Subtype.ext (MonoidHom.ext fun g => ?_)
  obtain ⟨ℓ, hℓ⟩ := exists_representsLoop_orthonormal g
  exact units_eq_of_eq_one_iff ((h ℓ g hℓ).trans (h' ℓ g hℓ).symm)

/-- Pairs that are the same spin structure have the same character. -/
theorem IsCharacter.of_equivalent {ξ : Orientation.SpinStructure.Pair.{u'} o}
    {ξ' : Orientation.SpinStructure.Pair.{v'} o} {σ : SpinStructureB o p₀} (h : IsCharacter ξ σ)
    (hξ : ξ.Equivalent ξ') : IsCharacter ξ' σ := by
  obtain ⟨ψ, -, -, hψ⟩ := hξ
  intro ℓ g hg
  rw [h ℓ g hg]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨(ψ : C(ξ.TotalSpace, ξ'.TotalSpace)).comp m, fun z => (hψ _).trans (hm z)⟩
  · rintro ⟨m, hm⟩
    exact ⟨(ψ.symm : C(ξ'.TotalSpace, ξ.TotalSpace)).comp m, fun z => by rw [← hm z, ← hψ]; simp⟩

/-- Pairs with the same character are the same spin structure. -/
theorem IsCharacter.equivalent {ξ : Orientation.SpinStructure.Pair.{u'} o}
    {ξ' : Orientation.SpinStructure.Pair.{v'} o} {σ : SpinStructureB o p₀} (h : IsCharacter ξ σ)
    (h' : IsCharacter ξ' σ) : ξ.Equivalent ξ' := by
  let _ := signSMul ξ
  let _ := signSMul ξ'
  let _ := spinAction o
  have := continuousSMul_of_isRightPrincipalBundle ξ.isRightPrincipalBundle
  have := continuousSMul_of_isRightPrincipalBundle ξ'.isRightPrincipalBundle
  have hφ := isQuotientCoveringMap_toFrame ξ
  have hφ' := isQuotientCoveringMap_toFrame ξ'
  have : Nonempty (OrientedFrameBundle o) := ⟨p₀⟩
  have : PathConnectedSpace (OrientedFrameBundle o) := ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  have := pathConnectedSpace_orthonormalFrames o
  have := locallyPathConnectedSpace_orthonormalFrames o
  obtain ⟨e, he⟩ := hφ.surjective (orthonormalFrame o p₀)
  obtain ⟨e', he'⟩ := hφ'.surjective (orthonormalFrame o p₀)
  have hhol : hφ.fundamentalGroupToMulOpposite ⟨e, he⟩ =
      hφ'.fundamentalGroupToMulOpposite ⟨e', he'⟩ := by
    refine MonoidHom.ext fun c => MulOpposite.unop_injective (units_eq_of_eq_one_iff ?_)
    obtain ⟨ℓ, hℓ⟩ := exists_representsLoop_self c
    obtain ⟨g, hg⟩ := exists_representsLoop p₀ ((orthonormalInclusion o).comp ℓ)
    rw [unop_eq_one_iff, unop_eq_one_iff, holonomy_eq_one_iff_exists_lift hφ _ hℓ,
      holonomy_eq_one_iff_exists_lift hφ' _ hℓ, ← h ℓ g hg, ← h' ℓ g hg]
  obtain ⟨ψ, hψ, hψS⟩ := exists_homeomorph_of_holonomy_eq
    (exists_joined_spinSign (n := finrank ℝ E)) (fun _ _ => rfl) (fun _ _ => rfl) hφ hφ'
    toFrame_smul_eq toFrame_smul_eq ⟨e, he⟩ ⟨e', he'⟩ hhol
  exact ⟨ψ, fun p => congrArg (fun x => OrientedFrameBundle.proj x.1) (hψ p), hψS, hψ⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A path transport on the bundle of positively oriented frames whose holonomy is a spin structure
takes the value `-1` on the loops that turn a plane of a frame once around. -/
theorem toFun_rotationLoop (σ : SpinStructureB o p₀) {τ : PathTransport (OrientedFrameBundle o) ℤˣ}
    (hτ : τ.holonomyHom p₀ = σ.1) (p : OrientedFrameBundle o) {i j : Fin (finrank ℝ E)}
    (h : i ≠ j) : τ.toFun (circleLoop (OrientedFrameBundle.rotationLoop p i j h)) = -1 := by
  have : PathConnectedSpace (OrientedFrameBundle o) := ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  obtain ⟨g, hg⟩ := exists_representsLoop p₀ (OrientedFrameBundle.rotationLoop p i j h)
  obtain ⟨a, ha⟩ := StatementNotions.NullType.exists_holonomyHom_eq_of_representsLoop τ hg
  rw [hτ, σ.2 p i j h g hg, mul_comm a, mul_inv_cancel_right, Int.units_inv_eq_self] at ha
  exact ha.symm

/-- On a connected manifold with a positively oriented frame, `P_SO(M)` has a section near each
point. -/
theorem exists_section (p₀ : OrientedFrameBundle o) (b : M) :
    ∃ (U : Set M) (s : U → OrientedOrthonormalFrameBundle o), IsOpen U ∧ b ∈ U ∧ Continuous s ∧
      ∀ y, OrientedFrameBundle.proj (s y).1 = y := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  obtain ⟨γ⟩ := PathConnectedSpace.joined (OrientedFrameBundle.proj p₀) b
  obtain ⟨ℓ, -, hℓ⟩ := OrientedFrameBundle.exists_lift o γ.toContinuousMap p₀ γ.source.symm
  exact exists_section_of_frame (ℓ 1) ((hℓ 1).trans γ.target)

/-- Every spin structure, as a homomorphism from the fundamental group of the bundle of positively
oriented frames, is the character of a pair. -/
theorem exists_pair_isCharacter (σ : SpinStructureB o p₀) :
    ∃ ξ : Orientation.SpinStructure.Pair.{max u v} o, IsCharacter ξ σ := by
  let _ := spinAction o
  have := continuousSMul_spinAction (o := o)
  have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
  have := locallyPathConnectedSpace_spin (finrank ℝ E)
  have := locallyPathConnectedSpace_orthonormalFrames o
  have hX := semilocallySimplyConnected_orthonormalFrames o
  have : PathConnectedSpace (OrientedFrameBundle o) := ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  obtain ⟨τ, hτ⟩ := PathTransport.exists_holonomyHom_eq p₀ σ.1
  have hτ' := isSpinTransport fun p _ _ h => toFun_rotationLoop σ hτ p h
  let ξ : Orientation.SpinStructure.Pair.{max u v} o :=
    { TotalSpace := (τ.comap (orthonormalInclusion o)).Cover
      mulAction := hτ'.mulAction
      toFrame := ⟨PathTransport.Cover.base, PathTransport.Cover.continuous_base⟩
      isRightPrincipalBundle :=
        hτ'.isRightPrincipalBundle hX isCentralQuotient_proj (exists_section p₀)
      toFrame_smul := fun g p j => rfl }
  refine ⟨ξ, fun ℓ g hg => ?_⟩
  obtain ⟨a, ha⟩ := StatementNotions.NullType.exists_holonomyHom_eq_of_representsLoop τ hg
  rw [hτ, mul_comm a, mul_inv_cancel_right, Int.units_inv_eq_self] at ha
  rw [ha]
  exact (exists_lift_cover_iff hX (τ.comap (orthonormalInclusion o)) ℓ).symm

variable (p₀) in
/-- **The two definitions of spin structures agree.**  Let `M` be a connected smooth manifold with
an orientation and a Riemannian metric.  The homomorphisms from the fundamental group of the bundle
of positively oriented frames to `{1, -1}` that take the value `-1` on the loops that turn a plane
of a frame once around correspond one to one to the classes of principal `Spin(n)`-bundles `P` over
`M` with an equivariant map to `P_SO(M)`.  A homomorphism corresponds to the class of `P` when its
value on a loop of orthonormal frames is `1` exactly for the loops that lift to `P`. -/
theorem exists_equiv_isCharacter :
    ∃ Φ : SpinStructureB o p₀ ≃ Orientation.SpinStructure.{max u v u'} o,
      ∀ (σ : SpinStructureB o p₀) (ξ : Orientation.SpinStructure.Pair.{max u v u'} o),
        Φ σ = Orientation.SpinStructure.mk ξ ↔ IsCharacter ξ σ := by
  let Ψ : Orientation.SpinStructure.{max u v u'} o → SpinStructureB o p₀ :=
    Quot.lift (fun ξ => (exists_isCharacter p₀ ξ).choose) fun ξ ξ' h =>
      ((exists_isCharacter p₀ ξ).choose_spec.of_equivalent h).eq
        (exists_isCharacter p₀ ξ').choose_spec
  have hΨ : ∀ ξ : Orientation.SpinStructure.Pair.{max u v u'} o,
      IsCharacter ξ (Ψ (Orientation.SpinStructure.mk ξ)) :=
    fun ξ => (exists_isCharacter p₀ ξ).choose_spec
  have hb : Function.Bijective Ψ := by
    constructor
    · rintro ⟨ξ⟩ ⟨ξ'⟩ h
      exact Quot.sound ((hΨ ξ).equivalent ((congrArg (IsCharacter ξ') h).mpr (hΨ ξ')))
    · intro σ
      obtain ⟨ξ, hξ⟩ := exists_pair_isCharacter σ
      exact ⟨Orientation.SpinStructure.mk (uliftPair.{u, v, w, max u v, u'} ξ),
        (hΨ _).eq (hξ.of_equivalent (equivalent_uliftPair ξ))⟩
  refine ⟨(Equiv.ofBijective Ψ hb).symm, fun σ ξ => ?_⟩
  rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply]
  exact ⟨fun h => h ▸ hΨ ξ, fun h => h.eq (hΨ ξ)⟩

end Character

end FurtherNotions.SpinReduction
