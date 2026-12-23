/-
Developing maps of boundary-unipotent representations, constant in cosets over a collar.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.Gauge.CheegerChernSimons.BoundaryUnipotence
import Canon.Lemmas.Gauge.CheegerChernSimons.FlagConnection
import Canon.Lemmas.Gauge.CheegerChernSimons.FlatConnectionValue
import Canon.Ptolemy.BoundaryUnipotent

/-!
# Developing maps

For a representation of the fundamental group of a compact three-manifold in `SL(n, ℂ)` and
cosets of the unitriangular group on the boundary of the universal cover, equivariant and
constant along paths in the boundary, there is an equivariant map of the universal cover to
`SL(n, ℂ)` whose coset is locally constant over a collar and prescribed on the boundary, smooth
in every sheet, with derivative a flat connection that gives the Cheeger–Chern–Simons invariant.
Such cosets exist for a representation that is unipotent on the boundary.

## Main results

* `Gauge.exists_boundaryDecoration`: cosets for a boundary-unipotent representation.
* `Gauge.exists_developingMap`: the developing map and the connection.
* `Gauge.exists_isFlatConnectionValue_of_isUnipotentOn`: boundary-unipotent representations
  are holonomies of flat connections that are unipotent on the boundary.
-/

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator
open Set Filter Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace PathTransport

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] (τ : PathTransport X G)

/-- The transport of a class of paths. -/
def onClass {x y : X} (c : Path.Homotopic.Quotient x y) : G :=
  Quotient.liftOn c τ.toFun fun _ _ h => τ.map_homotopic h

/-- The transport of the class of a path. -/
theorem onClass_mk {x y : X} (γ : Path x y) :
    τ.onClass (Path.Homotopic.Quotient.mk γ) = τ.toFun γ :=
  rfl

/-- The transport of classes is multiplicative. -/
theorem onClass_trans {x y z : X} (c : Path.Homotopic.Quotient x y)
    (d : Path.Homotopic.Quotient y z) : τ.onClass (c.trans d) = τ.onClass c * τ.onClass d := by
  induction c using Path.Homotopic.Quotient.ind with | mk γ =>
  induction d using Path.Homotopic.Quotient.ind with | mk δ =>
  rw [← Path.Homotopic.Quotient.mk_trans, onClass_mk, onClass_mk, onClass_mk, τ.map_trans]

/-- The transport of a loop put first is the value of the holonomy on the inverse loop. -/
theorem onClass_toPath_inv {x : X} (p : FundamentalGroup X x) :
    τ.onClass (FundamentalGroup.toPath p⁻¹) = τ.holonomyHom x p := by
  have h : τ.holonomyHom x p⁻¹ = (τ.onClass (FundamentalGroup.toPath p⁻¹))⁻¹ := by
    generalize p⁻¹ = q
    induction q using Quotient.inductionOn with | _ γ => rfl
  rw [map_inv] at h
  exact (inv_injective h).symm

end PathTransport

namespace Gauge

universe u

variable {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {n : ℕ} (x₀ : M)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- **Cosets on the boundary of the universal cover.** A boundary-unipotent representation has
cosets of the unitriangular group on the boundary points of the universal cover that are
equivariant and constant along paths in the boundary. -/
theorem exists_boundaryDecoration
    (ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ)
    (hρ : FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ρ) :
    ∃ D : UniversalCover M x₀ → SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n,
      (∀ (p : FundamentalGroup M x₀) (a : M) (c : Path.Homotopic.Quotient x₀ a),
        a ∈ (𝓡∂ 3).boundary M →
          D ⟨a, (FundamentalGroup.toPath p⁻¹).trans c⟩ = ρ p • D ⟨a, c⟩) ∧
      ∀ (a b : M) (c : Path.Homotopic.Quotient x₀ a) (γ : Path a b),
        (∀ t, γ t ∈ (𝓡∂ 3).boundary M) →
          D ⟨b, c.trans (Path.Homotopic.Quotient.mk γ)⟩ = D ⟨a, c⟩ := by
  classical
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  obtain ⟨τ, rfl⟩ := PathTransport.exists_holonomyHom_eq x₀ ρ
  set B := (𝓡∂ 3).boundary M with hB
  -- a coset fixed by the loops of the boundary at each of its points
  have hfix : ∀ a ∈ B, ∃ e : SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n,
      ∀ ℓ : Path a a, (∀ t, ℓ t ∈ B) → τ.toFun ℓ • e = e := by
    intro a ha
    let γ := PathConnectedSpace.somePath a x₀
    obtain ⟨P, hP⟩ := hρ ⟨a, ha⟩ γ
    refine ⟨((τ.toFun γ * P : SpecialLinearGroup (Fin n) ℂ) : _ ⧸ _), fun ℓ hℓ => ?_⟩
    have hz : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.symm.trans (ℓ.trans γ))) ∈
        FundamentalGroup.peripheralSubgroupB B ⟨a, ha⟩ γ :=
      ⟨_, ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ.subtypeMk hℓ)), rfl⟩, rfl⟩
    have h := hP _ hz
    rw [PathTransport.holonomyHom_mk, τ.map_trans, τ.map_trans, PathTransport.toFun_symm] at h
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
    convert h using 1
    group
  choose! e he using hfix
  let rep : Set M → M := fun C => if h : C.Nonempty then h.some else x₀
  let g : M → SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n := fun x =>
    if h : JoinedIn B (rep (pathComponentIn B x)) x then
      (τ.toFun h.somePath)⁻¹ • e (rep (pathComponentIn B x)) else QuotientGroup.mk 1
  have hrep : ∀ x ∈ B, JoinedIn B (rep (pathComponentIn B x)) x := fun x hx => by
    have hne : (pathComponentIn B x).Nonempty := ⟨x, mem_pathComponentIn_self hx⟩
    simp only [rep, dif_pos hne]
    exact JoinedIn.symm hne.some_mem
  have hg : ∀ (a b : M) (γ : Path a b), (∀ t, γ t ∈ B) → τ.toFun γ • g b = g a := by
    intro a b γ hγ
    have ha : a ∈ B := by simpa using hγ 0
    have hb : b ∈ B := by simpa using hγ 1
    have hC : pathComponentIn B b = pathComponentIn B a := pathComponentIn_congr ⟨γ, hγ⟩
    have hjb : JoinedIn B (rep (pathComponentIn B a)) b := hC ▸ hrep b hb
    set r := rep (pathComponentIn B a) with hr
    have hgb : g b = (τ.toFun hjb.somePath)⁻¹ • e r := by
      have key : ∀ r' (h : JoinedIn B r' b), r' = r →
          (τ.toFun h.somePath)⁻¹ • e r' = (τ.toFun hjb.somePath)⁻¹ • e r := by
        rintro _ h rfl
        rfl
      simp only [g, dif_pos (hrep b hb)]
      exact key _ _ (by rw [hC])
    have hga : g a = (τ.toFun (hrep a ha).somePath)⁻¹ • e r := by
      simp only [g, dif_pos (hrep a ha), ← hr]
    have h := he r (hrep a ha).source_mem
      (((hrep a ha).somePath.trans γ).trans hjb.somePath.symm)
      (Path.trans_mem (Path.trans_mem (hrep a ha).somePath_mem hγ) fun t => hjb.somePath_mem _)
    rw [τ.map_trans, τ.map_trans, PathTransport.toFun_symm, mul_smul, mul_smul] at h
    rw [hga, hgb, eq_inv_smul_iff]
    exact h
  refine ⟨fun z => τ.onClass z.2 • g z.1, fun p a c _ => ?_, fun a b c γ hγ => ?_⟩
  · show τ.onClass (_ : Path.Homotopic.Quotient x₀ a) • g a = _
    rw [τ.onClass_trans, τ.onClass_toPath_inv, mul_smul]
  · show τ.onClass (_ : Path.Homotopic.Quotient x₀ b) • g b = _
    rw [τ.onClass_trans, mul_smul, τ.onClass_mk, hg a b γ hγ]

variable [T2Space M] [CompactSpace M]

/-- **The developing map.** For cosets on the boundary of the universal cover that are equivariant
for `ρ` and constant along paths in the boundary there are an open neighbourhood `U` of the
boundary, a flat connection `A`, strictly upper triangular on `U` and giving the
Cheeger–Chern–Simons invariant of `ρ`, and an equivariant map of the universal cover to
`SL(n, ℂ)` that is a primitive of `A` in every sheet, has locally constant coset over `U` and the
given coset on the boundary. -/
theorem exists_developingMap (ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ)
    (D : UniversalCover M x₀ → SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n)
    (hDρ : ∀ (p : FundamentalGroup M x₀) (a : M) (c : Path.Homotopic.Quotient x₀ a),
      a ∈ (𝓡∂ 3).boundary M →
        D ⟨a, (FundamentalGroup.toPath p⁻¹).trans c⟩ = ρ p • D ⟨a, c⟩)
    (hDB : ∀ (a b : M) (c : Path.Homotopic.Quotient x₀ a) (γ : Path a b),
      (∀ t, γ t ∈ (𝓡∂ 3).boundary M) →
        D ⟨b, c.trans (Path.Homotopic.Quotient.mk γ)⟩ = D ⟨a, c⟩) :
    ∃ (U : Set M) (A : Connection (𝓡∂ 3) M (specialLinearMker n))
      (F : C(UniversalCover M x₀, SpecialLinearGroup (Fin n) ℂ)),
      IsOpen U ∧ (𝓡∂ 3).boundary M ⊆ U ∧ A.IsFlat ∧
      (∀ x ∈ U, ∀ (v : TangentSpace (𝓡∂ 3) x) (i j : Fin n), j ≤ i → A x ![v] i j = 0) ∧
      (∀ o : Manifold.Orientation (𝓡∂ 3) M,
        IsFlatConnectionValue o ρ (cheegerChernSimons o A)) ∧
      (∀ (p : FundamentalGroup M x₀) (z : UniversalCover M x₀),
        F ⟨z.1, (FundamentalGroup.toPath p⁻¹).trans z.2⟩ = ρ p * F z) ∧
      IsLocallyConstant (fun z : UniversalCover.proj ⁻¹' U =>
        ((F z.1 : SpecialLinearGroup (Fin n) ℂ) : _ ⧸ Ptolemy.unipotentSubgroup n)) ∧
      (∀ z : UniversalCover M x₀, z.proj ∈ (𝓡∂ 3).boundary M →
        ((F z : SpecialLinearGroup (Fin n) ℂ) : _ ⧸ Ptolemy.unipotentSubgroup n) = D z) ∧
      ∀ (W : Set M) (s : M → UniversalCover M x₀), IsOpen W → ContinuousOn s W →
        (∀ y ∈ W, (s y).proj = y) →
          IsUnitPrimitiveOn A W fun y => SpecialLinearGroup.toGL (F (s y)) := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have hX := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M
  obtain ⟨τ, rfl⟩ := PathTransport.exists_holonomyHom_eq x₀ ρ
  -- the cosets at the points of the boundary
  let ξ : ∀ a : M, Path.Homotopic.Quotient x₀ a := fun a =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ a)
  let g : M → SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n := fun a =>
    (τ.onClass (ξ a))⁻¹ • D ⟨a, ξ a⟩
  have hDg : ∀ (a : M) (c : Path.Homotopic.Quotient x₀ a), a ∈ (𝓡∂ 3).boundary M →
      D ⟨a, c⟩ = τ.onClass c • g a := by
    intro a c ha
    obtain ⟨p, hp⟩ : ∃ p : FundamentalGroup M x₀,
        (FundamentalGroup.toPath p⁻¹).trans (ξ a) = c :=
      ⟨(FundamentalGroup.fromPath (c.trans (ξ a).symm))⁻¹, by
        rw [inv_inv]
        show (c.trans (ξ a).symm).trans (ξ a) = c
        rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]⟩
    rw [← hp, hDρ p a _ ha, τ.onClass_trans, τ.onClass_toPath_inv, mul_smul]
    simp only [g, smul_inv_smul]
  choose f hf using fun a => QuotientGroup.mk_surjective (g a)
  have hfB : ∀ (a b : M) (γ : Path a b), (∀ t, γ t ∈ (𝓡∂ 3).boundary M) →
      (f a)⁻¹ * τ.toFun γ * f b ∈ Ptolemy.unipotentSubgroup n := by
    intro a b γ hγ
    have ha : a ∈ (𝓡∂ 3).boundary M := by simpa using hγ 0
    have hb : b ∈ (𝓡∂ 3).boundary M := by simpa using hγ 1
    have h := hDB a b (ξ a) γ hγ
    rw [hDg b _ hb, hDg a _ ha, τ.onClass_trans, mul_smul, smul_left_cancel_iff, τ.onClass_mk,
      ← hf a, ← hf b, MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq] at h
    rwa [mul_assoc]
  obtain ⟨U, k, A, hUo, hBU, hA, hAU, hkf, hkU, hprim, hhol⟩ :=
    exists_connection_of_parallel_flag τ hfB x₀
  -- the map and its formula near a point
  let F : UniversalCover M x₀ → SpecialLinearGroup (Fin n) ℂ := fun z =>
    τ.onClass z.2 * k z.1
  have hex := τ.exists_isPotentialOn_nhds hX
  have hloc : ∀ (z : UniversalCover M x₀) (S : Set M), S ∈ 𝓝 z.1 →
      ∃ (V : Set M) (u : M → SpecialLinearGroup (Fin n) ℂ), IsOpen V ∧ z.1 ∈ V ∧ V ⊆ S ∧
        τ.IsPotentialOn V u ∧ UniversalCover.basicSet V z.2 ∈ 𝓝 z ∧
        ∀ w ∈ UniversalCover.basicSet V z.2,
          F w = τ.onClass z.2 * (u z.1)⁻¹ * (u w.1 * k w.1) := by
    intro z S hS
    obtain ⟨W, u, hW, hzW, hu⟩ := hex z.1
    obtain ⟨V, hV, hzV, hVS, hVpc, hVsc⟩ :=
      hX.exists_isOpen_isPathConnected (inter_mem hS (hW.mem_nhds hzW))
    refine ⟨V, u, hV, hzV, fun y hy => (hVS hy).1, hu.mono fun y hy => (hVS hy).2, ?_, fun w hw => ?_⟩
    · exact IsOpen.mem_nhds (TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨V, z.1, z.2, UniversalCover.isBasicOpen_of_isRelSimplyConnected hV hVpc hVsc, hzV, rfl⟩)
        ⟨Path.refl _, fun _ => hzV, (Path.Homotopic.Quotient.trans_refl _).symm⟩
    · obtain ⟨η, hη, hw⟩ := hw
      show τ.onClass w.2 * k w.1 = _
      rw [hw, τ.onClass_trans, τ.onClass_mk, hu η fun t => (hVS (hη t)).2]
      simp only [mul_assoc]
  have hcov := UniversalCover.isCoveringMap_proj (x₀ := x₀) hX
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨V, u, hV, hzV, -, hu, hVn, hFV⟩ := hloc z univ univ_mem
    have h1 : ContinuousAt (fun y => (u y * k y : SpecialLinearGroup (Fin n) ℂ)) z.1 :=
      (Topology.IsInducing.subtypeVal.continuousAt_iff).2
        (((hprim V u hV hu).contMDiffAt z.1 hzV).continuousAt)
    have h2 : ContinuousAt (fun w : UniversalCover M x₀ =>
        τ.onClass z.2 * (u z.1)⁻¹ * (u w.1 * k w.1)) z :=
      continuousAt_const.mul (h1.comp (f := UniversalCover.proj) hcov.continuous.continuousAt)
    exact h2.congr (Filter.mem_of_superset hVn fun w hw => (hFV w hw).symm)
  refine ⟨U, A, ⟨F, hFc⟩, hUo, hBU, hA, hAU, fun o => ?_, fun p z => ?_, ?_, fun z hz => ?_,
    fun W s hW hs hproj => ?_⟩
  · let j : SpecialLinearGroup (Fin n) ℂ →* specialLinearMker n :=
      { toFun := fun g => ⟨g.1, g.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hu : A.IsUnipotentOnBoundary := fun x hx v _ => hAU x (hBU hx) v
    have hσ : A.HasHolonomy x₀
        (j.comp ((MulAut.conj (k x₀)⁻¹).toMonoidHom.comp (τ.holonomyHom x₀))) := by
      refine hhol _ fun p => ?_
      show ((k x₀)⁻¹ * τ.holonomyHom x₀ p * (k x₀)⁻¹⁻¹).1 = _
      rw [inv_inv]
    exact ⟨hu.isUnipotentOn_of_hasHolonomy hA hσ _ fun p => rfl, A, _, (k x₀)⁻¹, hA, hu, hσ,
      fun p => rfl, rfl⟩
  · show τ.onClass (_ : Path.Homotopic.Quotient x₀ z.1) * k z.1 = _ * (τ.onClass z.2 * k z.1)
    rw [τ.onClass_trans, τ.onClass_toPath_inv, mul_assoc]
  · refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun z => ?_
    obtain ⟨V, u, hV, hzV, hVU, hu, hVn, hFV⟩ := hloc z.1 U (hUo.mem_nhds z.2)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hVn] with w hw
    obtain ⟨η, hη, hw'⟩ := hw
    refine (QuotientGroup.eq.2 ?_).symm
    show (τ.onClass z.1.2 * k z.1.1)⁻¹ * (τ.onClass w.1.2 * k w.1.1) ∈ _
    rw [hw', τ.onClass_trans, τ.onClass_mk]
    convert hkU _ _ η fun t => hVU (hη t) using 1
    group
  · have h := hDg z.1 z.2 hz
    rw [← hf z.1, MulAction.Quotient.smul_coe, smul_eq_mul] at h
    refine Eq.trans ?_ h.symm
    refine (QuotientGroup.eq.2 ?_).symm
    show (τ.onClass z.2 * f z.1)⁻¹ * (τ.onClass z.2 * k z.1) ∈ _
    convert hkf z.1 hz using 1
    group
  · have hev : ∀ x ∈ W, ∃ (V : Set M) (u : M → SpecialLinearGroup (Fin n) ℂ)
        (c : (Matrix (Fin n) (Fin n) ℂ)ˣ), x ∈ V ∧
          IsUnitPrimitiveOn A V (fun y => c * SpecialLinearGroup.toGL (u y * k y)) ∧
            ∀ᶠ y in 𝓝 x, SpecialLinearGroup.toGL (F (s y)) =
              c * SpecialLinearGroup.toGL (u y * k y) := by
      intro x hx
      obtain ⟨V, u, hV, hxV, -, hu, hVn, hFV⟩ := hloc (s x) univ univ_mem
      refine ⟨V, u, SpecialLinearGroup.toGL (τ.onClass (s x).2 * (u (s x).1)⁻¹), ?_,
        (hprim V u hV hu).const_mul _, ?_⟩
      · rw [← hproj x hx]
        exact hxV
      · filter_upwards [(hs.continuousAt (hW.mem_nhds hx)).preimage_mem_nhds hVn,
          hW.mem_nhds hx] with y hy hyW
        rw [hFV _ hy, map_mul, show (s y).1 = y from hproj y hyW]
    refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
    · obtain ⟨V, u, c, hxV, hc, he⟩ := hev x hx
      exact (hc.contMDiffAt x hxV).congr_of_eventuallyEq
        (he.mono fun y hy => congrArg Units.val hy)
    · obtain ⟨V, u, c, hxV, hc, he⟩ := hev x hx
      have he' := he.mono fun y hy => congrArg Units.val hy
      show NormedSpace.fromTangentSpace _ (mfderiv (𝓡∂ 3) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
        (fun y => ((SpecialLinearGroup.toGL (F (s y)) : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
          Matrix (Fin n) (Fin n) ℂ)) x v) = _
      rw [Filter.EventuallyEq.mfderiv_eq he', congrArg Units.val he.self_of_nhds]
      exact (hc.deriv_eq x hxV v).trans
        (congrArg (· * A x ![v]) (congrArg Units.val he.self_of_nhds).symm)

/-- **Existence of the connection.** A representation in `SL(n, ℂ)` of the fundamental group of a
compact three-manifold that is unipotent on the boundary is the holonomy of a flat connection that
is unipotent on the boundary. -/
theorem exists_isFlatConnectionValue_of_isUnipotentOn
    (o : Manifold.Orientation (𝓡∂ 3) M) (x₀ : M)
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin n) ℂ)
    (hρ : FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ρ) :
    ∃ v, IsFlatConnectionValue o ρ v := by
  obtain ⟨D, hDρ, hDB⟩ := exists_boundaryDecoration x₀ ρ hρ
  obtain ⟨U, A, F, -, -, -, -, hv, -⟩ := exists_developingMap x₀ ρ D hDρ hDB
  exact ⟨_, hv o⟩

end Gauge

end
