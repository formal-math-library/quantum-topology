/-
The quotient of the three-torus as a place for the changes of a crossing.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Conformal
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Factor
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Scaled
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Host
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusSliceFrame
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusTongue

/-!
# The quotient of the three-torus is a host

The product of a circle and a sphere, with the cone angle `π` along four fibres, is the quotient of
the flat three-torus by a half turn.  It contains a ball which shows the picture of a crossing and a
solid torus round the fourth fibre.  The flat bundle of the quotient is that of the two coordinates
in the solid torus, and that of the functions and one-forms in the ball.

## Main result

* `FurtherProofs.SkeinTriangle.exists_isHost_torusSlice`
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set Filter

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold OrbifoldSpace

/-- The coordinates of the solid torus. -/
private theorem isHopfMap_torus :
    IsHopfMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun x : Circle × ℂ => (x.2, (x.1 : ℂ)) where
  contMDiff := contMDiff_snd.prodMk_space (contMDiff_circle_coe.comp contMDiff_fst)
  ne_zero x h := Circle.coe_ne_zero x.1 (congrArg Prod.snd h)
  surjective_fst {x} _ := by
    rw [mfderiv_snd]
    exact fun z => ⟨(0, z), rfl⟩
  surjective_snd h := (Circle.coe_ne_zero _ h).elim

variable {Ψ : Circle × ℂ → CircleSphere} {σ : ℂ →ₐ[ℝ] ℂ}

/-- The orbifold near the fourth fibre in the coordinates of the solid torus. -/
private theorem isHopfSpace_lastQuarter (σ : ℂ →ₐ[ℝ] ℂ) : IsHopfSpace (𝓡 3)
    fun y : lastQuarter => ((2 : ℝ) • torusEquation y.1, σ (y.1 : CircleSphere).1) :=
  (isHopfSpace_torusSlice.onPart lastQuarter).of_isConformalAt
    (fun _ => ⟨fun _ => 2, .of_forall fun _ => contMDiffAt_const, two_ne_zero,
      .inl (.of_forall fun _ => by simp)⟩)
    fun _ => ⟨fun _ => 1, .of_forall fun _ => contMDiffAt_const, one_ne_zero,
      (Complex.real_algHom_eq_id_or_conj σ).imp (fun h => .of_forall fun _ => by simp [h])
        fun h => .of_forall fun _ => by simp [h]⟩

/-- The bundle near the fourth fibre in the coordinates of the solid torus. -/
private theorem exists_isHopfBy_lastQuarter (σ : ℂ →ₐ[ℝ] ℂ) :
    ∃ U, (torusSlice.bundle.onPart lastQuarter).IsHopfBy
      (fun y : lastQuarter => ((2 : ℝ) • torusEquation y.1, σ (y.1 : CircleSphere).1)) U := by
  obtain ⟨U, hU⟩ := exists_isHopfBy_torusSlice
  obtain ⟨U', hU'⟩ := hU.exists_of_algHom (.id ℝ ℂ) σ
  have h := hU'.smul (c := fun _ => (2, 1)) contMDiff_const fun _ => ⟨two_pos, one_pos⟩
  simp only [one_smul] at h
  exact ⟨U', h⟩

/-- The frames of the slice belong to the orientation. -/
private theorem isOver_torusSlice : torusSlice.frame.IsOver torusOrientation := by
  obtain ⟨s, m, hm, h1⟩ := exists_isInvolution_torusSlice
  obtain ⟨hn, h2⟩ := isOriented_torusSlice
  exact ⟨hn, fun y hy => (frameSign_mfderiv_of_preservesAt
    (preservesAt_torusFold fun h => hm.move_ne hy ((h1 y).trans h)) rfl _).trans (h2 y)⟩

/-- **The solid torus** as a piece of the slice. -/
private theorem exists_isHopfAlong (hΨ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ)
    (hi : Injective Ψ)
    (ho : (Orientation.euclidean 3).Preserves torusOrientation fun p => Ψ (tonguePoint 1 p))
    (h : ∀ᶠ x in 𝓝ˢ {x : Circle × ℂ | ‖x.2‖ ≤ 1}, Ψ x ∈ lastQuarter ∧ ((Ψ x).1 : ℂ) = σ x.1 ∧
      (2 : ℝ) • torusEquation (Ψ x) = x.2) :
    ∃ j : OpenPartialHomeomorph (Circle × ℂ) torusSlice.Slice,
      (∀ x, ‖x.2‖ ≤ 1 → x ∈ j.source) ∧ (∀ x ∈ j.source, j x = Ψ x) ∧
        ∀ o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
          (Orientation.euclidean 3).Preserves o (tonguePoint 1) →
            torusSlice.bundle.IsHopfAlong o (fun x => (x.2, x.1)) j := by
  obtain ⟨N, hN, hN1, hNΨ⟩ := mem_nhdsSet_iff_exists.1 h
  let j := (hΨ.isLocalHomeomorph.isOpenEmbedding_of_injective hi).toOpenPartialHomeomorph
  obtain ⟨U, hU⟩ := exists_isHopfBy_lastQuarter σ
  refine ⟨j.restrOpen N hN, fun x hx => ⟨mem_univ x, hN1 hx⟩, fun _ _ => rfl, fun o hoT =>
    hU.isHopfAlong (isHopfSpace_lastQuarter σ) isOver_torusSlice
      (fun y _ => contMDiff_torusFold.mdifferentiable (by simp) y) isHopfMap_torus
      hΨ.contMDiff.contMDiffOn (contMDiffOn_symm_of_isLocalDiffeomorphAt fun x _ => hΨ x)
      (fun x hx => ?_) (fun x _ => ?_) ?_ three_pos⟩
  · obtain ⟨h1, h2, h3⟩ := hNΨ hx.2
    refine ⟨h1, Prod.ext h3 ((congrArg σ h2).trans ?_)⟩
    obtain h4 | h4 := Complex.real_algHom_eq_id_or_conj σ <;> simp [h4]
  · have h1 := Orientation.PreservesAt.of_comp_right (hoT 0) (ho 0)
      (hΨ.contMDiff.mdifferentiable (by simp) _) (contMDiff_tonguePoint.mdifferentiable (by simp) 0)
    exact h1.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun x _ => hΨ x) (mem_univ _) (mem_univ x)
  · simp

/-- **The quotient of the three-torus** is a host for the changes of a crossing in the ball `B`,
which may be turned. -/
theorem exists_isHost_torusSlice {B : EuclideanSpace ℝ (Fin 3) → CircleSphere} (hB : IsTorusBall B)
    {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} (hS : S.IsOriented torusOrientation)
    {C : ConeStructure (𝓡 3) CircleSphere}
    (hC : ∀ k, ∀ y ∈ C.source k, IsConformalAt (𝓡 3) (C.equation k) torusEquation y) (c : ZMod 3)
    {m : ℝ} (hm : 5 ≤ m) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ Ψ r,
      IsHost (X := torusSlice.Slice) torusSlice.bundle S C (.refl CircleSphere) ε m Ψ ∧
        IsTongueEnd (B ∘ Knot.saddleTurn c) ε m Ψ r := by
  obtain ⟨ε₀, hε₀, H⟩ := exists_torusTongue hB c hm
  refine ⟨ε₀, hε₀, fun ε hε hε' => ?_⟩
  obtain ⟨Ψ, r, σ, hΨ, hΨi, hΨo, hr, hΨ0, hΨσ⟩ := H ε hε hε'
  refine ⟨Ψ, r, ⟨fun x => ?_, fun {y} hy => det_derivMatrix_torusSlice_pos hS hy, hΨ, hΨi,
    ⟨_, hS, hΨo⟩, fun {x} hx hx0 => hΨ0 x hx ?_, exists_isHopfAlong hΨ hΨi hΨo hΨσ, ?_⟩, hr⟩
  · obtain ⟨k, hk⟩ := C.exists_mem_source (torusFold (lift (I := 𝓡 3) x))
    obtain ⟨w, hw⟩ := (isRootAt_torusFold (lift (I := 𝓡 3) x)).exists_of_isConformalAt (hC k _ hk)
    exact C.isLocalDiffeomorphAt (Y := ConeManifold C) isSharp_torusSlice ConeManifold.isSharp
      (j := (Homeomorph.refl CircleSphere).toOpenPartialHomeomorph) (mem_univ x) (π := id)
      (π' := id) (fun _ _ => rfl) (injOn_id _) ⟨k, w, hk, hw⟩ (ConeManifold.isCoverAt _) rfl rfl
  · obtain ⟨k, hk⟩ := C.exists_mem_source (Ψ x)
    exact (hC k _ hk).eq_zero_iff.1 ((C.isEquationSystem.eq_zero_iff hk).2 hx0)
  · have hO : IsOpen {y : CircleSphere | y.1 ≠ -1} := isOpen_ne.preimage continuous_fst
    refine ⟨_, hO, fun p hp => ?_, agreesAlong_torusSlice hO fun _ h => h⟩
    have h1 := hr.eventually_eq.self_of_nhdsSet p (mem_closedBall_zero_iff.2 hp)
    show (Ψ (tonguePoint ε p)).1 ≠ -1
    rw [h1]
    exact hB.fst_ne _

end FurtherProofs.SkeinTriangle
