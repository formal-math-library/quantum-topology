/-
The loop group spaces over the points of the circle.
-/
import Canon.Lemmas.Analysis.SobolevCircle.ValuedConst
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceFibre
import Canon.Lemmas.Geometry.Manifold.LoopGroup.OneParameter
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Comap

/-!
# Points of the circle and their loop group spaces

For the circle a point with any moment value is quasi-Hamiltonian, every value is the holonomy of
a constant connection, and gauge transformations commute with translations of the connections.

* `LieGroup.isQuasiHamiltonian_of_central`, `LieGroup.circleInner_pos`,
  `LieGroup.exists_const_holonomy`.
* `LieGroup.exists_pointLoopSpace`, `LieGroup.circle_gaugeAction_add`,
  `LieGroup.IsHamiltonianLoopSpace.add_const`.
-/

open Set Function SobolevCircle
open scoped Manifold ContDiff

universe u v w

noncomputable section

attribute [local instance 2000] chartedSpaceSelf

namespace LieGroup

section Central

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] (m : OrthogonalStructure I G)
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  (J : ModelWithCorners ℝ F K) [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
  [MulAction G M]

/-- A manifold of dimension zero with trivial action and a constant central moment map is
quasi-Hamiltonian. -/
theorem isQuasiHamiltonian_of_central [Subsingleton F] {a : G} (ha : ∀ g : G, g * a * g⁻¹ = a)
    (htriv : ∀ (g : G) (p : M), g • p = p) : IsQuasiHamiltonian J m 0 (fun _ : M => a) := by
  have h3 : ∀ (x : M) (s : TangentSpace J x [⋀^Fin 3]→L[ℝ] ℝ), s = 0 := fun x s => by
    ext v
    exact s.map_coord_zero 0 (Subsingleton.elim (α := F) _ _)
  constructor
  · exact ⟨(contMDiff_snd (I := I) (J := J) : ContMDiff _ _ ∞ (Prod.snd : G × M → M)).congr
      fun p => htriv _ _⟩
  · exact Manifold.isSmoothForm_zero
  · exact contMDiff_const
  · exact fun g _ => (ha g).symm
  · exact fun k => Manifold.pullback_zero _
  · exact funext fun x => (h3 x _).trans (h3 x _).symm
  · intro ξ x v
    rw [show v = 0 from Subsingleton.elim (α := F) _ _]
    have h1 : ∀ s : TangentSpace J x [⋀^Fin 1]→L[ℝ] E, s ![0] = 0 := fun s =>
      s.map_coord_zero 0 rfl
    refine (((0 : TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ).map_coord_zero 1 rfl).trans ?_)
    rw [h1]
    exact ((congrArg (fun z : ℝ => 1 / 2 * z)
      (LinearMap.map_zero₂ m.bilin ξ)).trans (mul_zero _)).symm
  · refine fun x v => iff_of_true (fun w => rfl) ⟨0, ?_, Subsingleton.elim (α := F) _ _⟩
    exact (map_zero _).trans neg_zero.symm

end Central

theorem circleInner_pos (X : GroupLieAlgebra (𝓡 1) Circle) (hX : X ≠ 0) :
    0 < circleInner.form X X :=
  (real_inner_self_pos (F := EuclideanSpace ℝ (Fin 1))).2 hX

variable {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- Every point of the circle is the holonomy of a constant connection. -/
theorem exists_const_holonomy (a : Circle) :
    ∃ A : LoopConnection (EuclideanSpace ℝ (Fin 1)) s, loopHolonomy A 1 = a := by
  obtain ⟨r, rfl⟩ := Circle.exp_surjective a
  let c : ℝ → Circle := fun t => Circle.exp (r * t)
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ c :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have h : ∀ t u, c (t + u) = c t * c u := fun t u => by simp [c, mul_add, Circle.exp_add]
  refine ⟨Vec.const (1 : ℝ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c 0 (1 : ℝ)),
    ((existsUnique_isHolonomy.choose_spec.1).apply_const hc h rfl 1).trans ?_⟩
  simp [c]

/-- Gauge transformations of the circle commute with translations of the connections. -/
theorem circle_gaugeAction_add (γ : SobolevLoop (EuclideanSpace ℝ (Fin 1)) Circle s)
    (A B : LoopConnection (EuclideanSpace ℝ (Fin 1)) s) :
    γ.gaugeAction (A + B) = γ.gaugeAction A + B := by
  let E := EuclideanSpace ℝ (Fin 1)
  have had : ∀ (g : Circle) (v : E), adjointMap E g v = v := fun g v => by
    have hid : (fun b : Circle => g * b * g⁻¹) = id := funext fun b => by
      rw [mul_comm g b, mul_inv_cancel_right]; rfl
    show adjointRep (𝓡 1) g v = v
    unfold adjointRep
    rw [hid, mfderiv_id]
    rfl
  have hid : Vec.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hs.out
      (LoopGauge.abs_sub_one_le hs.out) (γ.comp (adjointMap E) contMDiff_adjointMap) B = B := by
    refine congrFun (Vec.eq_of_forall_incl (ContinuousLinearMap.continuous _) continuous_id
      (sub_le_self s zero_le_one) fun b => ?_) B
    rw [← Vec.incl_bilin _ hs.out (LoopGauge.abs_sub_one_le hs.out) (LoopGauge.abs_self_le hs.out)]
    exact congrArg _ (Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by simp [had])
  rw [SobolevLoop.gaugeAction, SobolevLoop.gaugeAction, map_add, hid]
  abel

/-- The trivial action on a space. -/
abbrev trivialAction (G M : Type*) [Monoid G] : MulAction G M where
  smul _ p := p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The loop group space over a point of the circle, as a fibre product and with the point as
holonomy manifold. -/
theorem exists_pointLoopSpace (a : Circle) :
    letI := trivialAction Circle (EuclideanSpace ℝ (Fin 0))
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : CompleteSpace F)
      (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : ChartedSpace F N)
      (_ : IsManifold 𝓘(ℝ, F) ∞ N)
      (_ : MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 1)) Circle s) N)
      (σ : (x : N) → TangentSpace 𝓘(ℝ, F) x [⋀^Fin 2]→L[ℝ] ℝ)
      (Ψ : N → LoopConnection (EuclideanSpace ℝ (Fin 1)) s) (q : N → EuclideanSpace ℝ (Fin 0)),
      IsHamiltonianLoopSpace 𝓘(ℝ, F) circleInner σ Ψ ∧ IsProperMap Ψ ∧ Nonempty N ∧
      (IsHolonomyManifold 𝓘(ℝ, F) (𝓡 0) circleInner σ Ψ (fun _ => a) q ∧
        Manifold.pullback 𝓘(ℝ, F) (𝓡 0) q 0 = σ + Manifold.pullback 𝓘(ℝ, F)
          𝓘(ℝ, LoopConnection (EuclideanSpace ℝ (Fin 1)) s) Ψ (loopConnectionForm circleInner)) ∧
      Injective (fun x => (q x, Ψ x)) ∧
      (∀ p, p ∈ Set.range (fun x => (q x, Ψ x)) ↔ a = loopHolonomy p.2 1) ∧
      ∀ (x : N) (v : TangentSpace (𝓡 0) (q x)) (α : LoopConnection (EuclideanSpace ℝ (Fin 1)) s),
        (∃! u : TangentSpace 𝓘(ℝ, F) x, mfderiv 𝓘(ℝ, F) (𝓡 0) q x u = v ∧
          mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection (EuclideanSpace ℝ (Fin 1)) s) Ψ x u = α) ↔
        mfderiv (𝓡 0) (𝓡 1) (fun _ : EuclideanSpace ℝ (Fin 0) => a) (q x) v =
          mfderiv 𝓘(ℝ, LoopConnection (EuclideanSpace ℝ (Fin 1)) s) (𝓡 1)
            (fun A : LoopConnection (EuclideanSpace ℝ (Fin 1)) s => (loopHolonomy A 1 : Circle))
            (Ψ x) α := by
  let := trivialAction Circle (EuclideanSpace ℝ (Fin 0))
  obtain ⟨F, i₁, i₂, i₃, ch, mf, act, -, hinj, htan, -, hN, hp, hH⟩ :=
    (isQuasiHamiltonian_of_central circleInner (𝓡 0) (M := EuclideanSpace ℝ (Fin 0)) (a := a)
      (fun g => by rw [mul_comm g a, mul_inv_cancel_right]) fun _ _ => rfl).exists_loopSpace
        (s := s) circleInner_pos
  refine ⟨F, i₁, i₂, i₃, _, inferInstance, inferInstance, ch, mf, act, _, _, _, hN, hp, ?_, hH,
    fun x y e => Subtype.ext e, fun p => ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨p, h⟩, rfl⟩⟩,
    fun x v α => ?_⟩
  · obtain ⟨A, hA⟩ := exists_const_holonomy (s := s) a
    exact ⟨⟨(0, A), hA.symm⟩⟩
  · have hd : ∀ u, mfderiv 𝓘(ℝ, F)
        ((𝓡 0).prod 𝓘(ℝ, LoopConnection (EuclideanSpace ℝ (Fin 1)) s)) Subtype.val x u =
        (mfderiv 𝓘(ℝ, F) (𝓡 0) (fun z => z.1.1) x u,
          mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection (EuclideanSpace ℝ (Fin 1)) s)
            (fun z => z.1.2) x u) := fun u =>
      DFunLike.congr_fun (mfderiv_prodMk
        ((hH.1.contMDiff x).mdifferentiableAt (by simp))
        ((hN.contMDiff_momentMap x).mdifferentiableAt (by simp))) u
    rw [← htan x v α]
    refine ⟨fun ⟨u, hu, _⟩ => ⟨u, (hd u).trans (Prod.ext hu.1 hu.2)⟩, fun ⟨u, hu⟩ => ?_⟩
    rw [hd] at hu
    refine ⟨u, ⟨congrArg Prod.fst hu, congrArg Prod.snd hu⟩, fun u' hu' => hinj x ?_⟩
    rw [hd, hd, hu]
    exact Prod.ext hu'.1 hu'.2

section Shift

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {m : OrthogonalStructure 𝓘(ℝ, E) G}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type v} [TopologicalSpace N]
  [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [MulAction (SobolevLoop E G s) N]
  {σ : (x : N) → TangentSpace 𝓘(ℝ, F) x [⋀^Fin 2]→L[ℝ] ℝ} {Ψ : N → LoopConnection E s}

/-- A moment map may be translated by a connection that the gauge action carries along. -/
theorem IsHamiltonianLoopSpace.add_const (h : IsHamiltonianLoopSpace 𝓘(ℝ, F) m σ Ψ)
    {C : LoopConnection E s}
    (hC : ∀ (γ : SobolevLoop E G s) A, γ.gaugeAction (A + C) = γ.gaugeAction A + C) :
    IsHamiltonianLoopSpace 𝓘(ℝ, F) m σ (fun x => Ψ x + C) := by
  refine ⟨h.completeSpace, h.boundarylessManifold, h.contMDiffSMul, h.isSmoothForm,
    h.contMDiff_momentMap.add contMDiff_const, fun γ x => ?_, h.pullback_smul, h.extDeriv_eq_zero,
    fun ξ x v => ?_, h.eq_zero_of_forall⟩
  · rw [h.momentMap_smul, hC]
  · rw [h.apply_generatingVectorField]
    have hd : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) (fun y => Ψ y + C) x =
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) Ψ x :=
      ((mfderiv_add ((h.contMDiff_momentMap x).mdifferentiableAt (by simp))
        (mdifferentiableAt_const (c := C))).trans
          (by rw [mfderiv_const]; exact add_zero _))
    exact congrArg (fun L => loopPairing m L (SobolevLoop.velocity ξ))
      (DFunLike.congr_fun hd v).symm

end Shift

end LieGroup
