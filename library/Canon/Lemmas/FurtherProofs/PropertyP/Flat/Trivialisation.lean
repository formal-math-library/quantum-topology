/-
Flat connections on manifolds covered by a product are trivial as connections of rotations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.FrameDerivative
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.LocalPotentials
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ProductCover
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ProductHolonomy
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.PureGauge

/-!
# Flat connections on products

Let the product of two connected spaces cover an invariant part of a twisted manifold, so that the
group acts on both factors.  A twisted connection which is flat there is trivial as a connection of
rotations: there are rotations of the quaternions which carry its covariant derivatives to the
derivatives and twisted functions to twisted functions.

## Main result

* `FurtherProofs.PropertyP.IsProductCover.exists_isTrivialisation`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]} {O V : Set M}

section Rotation

variable {h : M → unitary ℍ[ℝ]}

/-- The conjugations with a pure gauge times a constant. -/
theorem IsPureGauge.contMDiffOn_rotation (hh : IsPureGauge I e A V h) (c : unitary ℍ[ℝ]) :
    ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (fun x => rotation (c * h x)) V := by
  have h1 : ContDiff ℝ ∞ fun v : ℍ[ℝ] =>
      ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (c * v) (conjugation (c * v)) := by fun_prop
  exact h1.contMDiff.comp_contMDiffOn hh.contMDiffOn

/-- The derivatives of the conjugations with a pure gauge. -/
theorem IsPureGauge.frameDeriv_rotation (hh : IsPureGauge I e A V h) (hV : IsOpen V)
    (hA : ∀ i x, (A i x).re = 0) (c : unitary ℍ[ℝ]) (i : ι) {x : M} (hx : x ∈ V) (v : ℍ[ℝ]) :
    frameDeriv e i (fun y => rotation (c * h y) v) x = rotation (c * h x) ⁅A i x, v⁆ := by
  have h1 := hh.mdifferentiableAt hV hx
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => star (h y : ℍ[ℝ])) x :=
    conjugation.mdifferentiableAt.comp (I' := 𝓘(ℝ, ℍ[ℝ])) x h1
  have h0 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (h y : ℍ[ℝ]) * v) x :=
    h1.mul mdifferentiableAt_const
  have h3 := frameDeriv_clm_apply e i (rotation c)
    (f := fun y => (h y : ℍ[ℝ]) * v * star (h y : ℍ[ℝ])) (h0.mul h2)
  have h4 : (fun y => rotation (c * h y) v) =
      fun y => rotation c ((h y : ℍ[ℝ]) * v * star (h y : ℍ[ℝ])) := by
    funext y
    rw [map_mul]
    rfl
  rw [h4, h3, map_mul, frameDeriv_fun_mul e i h0 h2,
    frameDeriv_fun_mul e i h1 mdifferentiableAt_const, frameDeriv_fun_const,
    hh.frameDeriv_eq i x hx, hh.frameDeriv_star hV hA i hx]
  refine congrArg (rotation c) ?_
  show _ = (h x : ℍ[ℝ]) * ⁅A i x, v⁆ * star (h x : ℍ[ℝ])
  rw [Ring.lie_def]
  noncomm_ring

end Rotation

variable {G : Type*} [CommGroup G] [MulAction G M] {q : G → ℍ[ℝ]}
  {S P : Type*} [TopologicalSpace S] [TopologicalSpace P] [MulAction G S] [MulAction G P]
  {F : S × P → M} {T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι]
  {he : IsLocalFrameOn I E ∞ e univ}

/-- The transport of a connection along a map to the set where it is flat. -/
theorem exists_pathTransport {X : Type*} [TopologicalSpace X] {F : X → M} (hF : Continuous F)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (hflat : ∀ x, ∀ᶠ y in 𝓝 (F x), ∀ i j, curvature he A i j y = 0) :
    ∃ τ : PathTransport X (unitary ℍ[ℝ]), ∀ V h, IsOpen V → IsPureGauge I e A V h →
      τ.IsPotentialOn (F ⁻¹' V) (h ∘ F) := by
  let κ := {p : Set M × (M → unitary ℍ[ℝ]) // IsOpen p.1 ∧ IsPureGauge I e A p.1 p.2}
  obtain ⟨τ, hτ⟩ := PathTransport.exists_isPotentialOn_of_isOpen
    (U := fun p : κ => F ⁻¹' p.1.1) (u := fun p : κ => p.1.2 ∘ F)
    (fun p => p.2.1.preimage hF) (fun x => by
      obtain ⟨V, h, -, hV, hxV, -, hh⟩ := exists_isPureGauge hA hA0 (hflat x) fun y hy => hy
      exact ⟨⟨(V, h), hV, hh⟩, hxV⟩) fun p p' x hx =>
        hF.continuousAt.eventually (p.2.2.eventually_eq he hA0 p.2.1 p'.2.1 p'.2.2 hx)
  exact ⟨τ, fun V h hV hh => hτ ⟨(V, h), hV, hh⟩⟩

/-- The transport of a twisted connection is twisted. -/
theorem IsProductCover.isTwistedTransport [ContinuousConstSMul G S] [ContinuousConstSMul G P]
    (hF : IsProductCover G F O) (ht : IsTwist e q) (hA : IsConnection I q A)
    (hflat : ∀ x ∈ O, ∀ i j, curvature he A i j x = 0)
    {τ : PathTransport (S × P) (unitary ℍ[ℝ])}
    (hτ : ∀ V h, IsOpen V → IsPureGauge I e A V h → τ.IsPotentialOn (F ⁻¹' V) (h ∘ F))
    {Q : G → unitary ℍ[ℝ]} (hQ : ∀ g, (Q g : ℍ[ℝ]) = q g) : IsTwistedTransport τ Q := by
  intro g h x y x' y' γ γ' hγ
  have hf : Continuous fun y : S × P => (g • y.1, h • y.2) :=
    (continuous_fst.const_smul g).prodMk (continuous_snd.const_smul h)
  let σ : PathTransport (S × P) (unitary ℍ[ℝ]) :=
    { toFun := fun γ => (Q (g * h))⁻¹ * τ.toFun (γ.map hf) * Q (g * h)
      map_trans := fun γ γ' => by
        rw [Path.map_trans, τ.map_trans]
        group
      map_homotopic := fun hγ => by rw [τ.map_homotopic (hγ.map ⟨_, hf⟩)] }
  have h1 : σ.toFun γ = τ.toFun γ := σ.eq_of_forall_nhds τ (fun z => by
    have hz : (g * h) • F z ∈ O := by
      rw [← hF.map_smul, ← hF.range_eq]
      exact mem_range_self _
    obtain ⟨V, k, -, hV, hxV, -, hk⟩ := exists_isPureGauge (fun i => (hA i).1)
      (fun i => (hA i).2.1) (hF.isOpen.mem_nhds hz) hflat
    have hc := hF.isLocalHomeomorph.continuous
    refine ⟨F ⁻¹' (((g * h) • ·) ⁻¹' V), (hV.preimage
      ((ht.contMDiff_smul (g * h)).continuous.comp hc)).mem_nhds hxV, fun a b δ hδ => ?_⟩
    have h2 := hτ _ _ (hV.preimage (ht.contMDiff_smul (g * h)).continuous)
      (hk.comp_smul ht hA hV (g * h) (hQ _)) δ hδ
    have h3 := hτ V k hV hk (δ.map hf) fun t => by
      show F (g • (δ t).1, h • (δ t).2) ∈ V
      rw [hF.map_smul]
      exact hδ t
    show (Q (g * h))⁻¹ * τ.toFun (δ.map hf) * Q (g * h) = τ.toFun δ
    rw [h2, h3]
    simp only [Function.comp_apply, hF.map_smul]
    group) γ
  rw [← h1, τ.toFun_congr γ' (γ.map hf) hγ]
  show _ = Q (g * h) * ((Q (g * h))⁻¹ * τ.toFun (γ.map hf) * Q (g * h)) * (Q (g * h))⁻¹
  group

/-- **Flat connections on products are trivial** as connections of rotations, if two quaternions of
the group anticommute. -/
theorem IsProductCover.exists_isTrivialisation [PathConnectedSpace S] [PathConnectedSpace P]
    [ContinuousConstSMul G S] [ContinuousConstSMul G P] (hF : IsProductCover G F O)
    (ht : IsTwist e q) (hA : IsConnection I q A) (hflat : ∀ x ∈ O, ∀ i j, curvature he A i j x = 0)
    {a b : G} (hab : q a * q b = -(q b * q a)) : ∃ T, IsTrivialisation I e q A O T := by
  classical
  have hmem : ∀ x, F x ∈ O := fun x => hF.range_eq ▸ mem_range_self x
  obtain ⟨τ, hτ⟩ := exists_pathTransport (he := he) hF.isLocalHomeomorph.continuous
    (fun i => (hA i).1) (fun i => (hA i).2.1) fun x =>
      Filter.eventually_of_mem (hF.isOpen.mem_nhds (hmem x)) hflat
  let Q : G → unitary ℍ[ℝ] := fun g => ⟨q g, mem_unitary_of_norm (ht.norm_eq_one g)⟩
  obtain ⟨w, hw, hwG⟩ := (hF.isTwistedTransport ht hA hflat hτ (Q := Q) fun _ => rfl
    ).exists_rotation_eq (fun g h => (ht.mul g h).imp (fun h => Subtype.ext h)
      fun h => Subtype.ext h) (a := a) (b := b) (Subtype.ext hab)
  have hQ1 : rotation (Q 1) = 1 := by
    rcases ht.apply_one with h | h
    · rw [show Q 1 = 1 from Subtype.ext h, map_one]
    · rw [show Q 1 = -1 from Subtype.ext h, rotation_neg, map_one]
  have hfib : ∀ x y, F x = F y → rotation (w x) = rotation (w y) := fun x y hxy => by
    obtain ⟨g, rfl⟩ := hF.exists_eq x y hxy
    have h1 := hwG g g⁻¹ x
    rwa [mul_inv_cancel, map_mul, map_mul, hQ1, mul_one, one_mul, eq_comm] at h1
  let T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun y =>
    if hy : ∃ x, F x = y then rotation (w hy.choose) else 0
  have hT : ∀ x, T (F x) = rotation (w x) := fun x => by
    have hx : ∃ x', F x' = F x := ⟨x, rfl⟩
    simp only [T, dif_pos hx]
    exact hfib _ _ hx.choose_spec
  have hloc : ∀ y ∈ O, ∃ V h, ∃ c : unitary ℍ[ℝ], IsOpen V ∧ y ∈ V ∧ IsPureGauge I e A V h ∧
      ∀ z ∈ V, T z = rotation (c * h z) := by
    rintro y hy
    obtain ⟨x, rfl⟩ : y ∈ range F := hF.range_eq.symm ▸ hy
    obtain ⟨ψ, hxψ, hψ⟩ := hF.isLocalHomeomorph x
    have hr : ∀ z ∈ ψ.target, F (ψ.symm z) = z := fun z hz => by rw [hψ, ψ.right_inv hz]
    obtain ⟨V, h, hVU, hV, hxV, hVc, hh⟩ := exists_isPureGauge (fun i => (hA i).1)
      (fun i => (hA i).2.1) (Filter.inter_mem (ψ.open_target.mem_nhds (x := F x)
        (by rw [hψ]; exact ψ.map_source hxψ)) (hF.isOpen.mem_nhds hy)) fun y hy => hflat y hy.2
    refine ⟨V, h, w x * (h (F x))⁻¹, hV, hxV, hh, fun z hz => ?_⟩
    obtain ⟨δ, hδ⟩ := hVc.joinedIn _ hxV z hz
    let γ : Path x (ψ.symm z) :=
      { toFun := fun t => ψ.symm (δ t)
        continuous_toFun := ψ.continuousOn_symm.comp_continuous δ.continuous fun t => (hVU (hδ t)).1
        source' := by rw [δ.source, hψ, ψ.left_inv hxψ]
        target' := by rw [δ.target] }
    have h1 := hτ V h hV hh γ fun t => by
      show F (ψ.symm (δ t)) ∈ V
      rw [hr _ (hVU (hδ t)).1]
      exact hδ t
    have h2 := hr z (hVU hz).1
    rw [← h2, hT, hw γ, h1, Function.comp_apply, Function.comp_apply, h2, mul_assoc]
  refine ⟨T, fun y hy => ?_, fun y hy => ?_, fun g y hy v => ?_, fun i y hy v => ?_⟩
  · obtain ⟨V, h, c, hV, hyV, hh, hTV⟩ := hloc y hy
    exact (((hh.contMDiffOn_rotation c).contMDiffAt (hV.mem_nhds hyV)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hV.mem_nhds hyV) hTV)).contMDiffWithinAt
  · obtain ⟨x, rfl⟩ : y ∈ range F := hF.range_eq.symm ▸ hy
    have h1 := CStarRing.norm_coe_unitary (w x)
    exact ⟨w x, h1, fun v => by rw [hT, rotation_apply, star_eq_inv_of_norm h1]⟩
  · obtain ⟨x, rfl⟩ : y ∈ range F := hF.range_eq.symm ▸ hy
    have h1 := hwG g 1 x
    have h2 := hF.map_smul g 1 x
    rw [mul_one] at h1 h2
    have h3 := DFunLike.congr_fun h1 v
    rw [map_mul, map_mul] at h3
    rw [← h2, hT, hT, ← star_eq_inv_of_norm (ht.norm_eq_one g)]
    exact h3
  · obtain ⟨V, h, c, hV, hyV, hh, hTV⟩ := hloc y hy
    have h1 : (fun z => T z v) =ᶠ[𝓝 y] fun z => rotation (c * h z) v :=
      Filter.eventuallyEq_of_mem (hV.mem_nhds hyV) fun z hz => by rw [hTV z hz]
    rw [hTV y hyV, ← hh.frameDeriv_rotation hV (fun i => (hA i).2.1) c i hyV v]
    exact DFunLike.congr_fun (h1.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℍ[ℝ]))) (e i y)

end FurtherProofs.PropertyP
