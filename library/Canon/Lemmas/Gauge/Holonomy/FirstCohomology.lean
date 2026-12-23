/-
The cohomology of a flat SU(2)-connection as the cohomology of the fundamental group.
-/
import Canon.Lemmas.Gauge.Holonomy.GaugeConjugation
import Canon.Lemmas.Gauge.Holonomy.Periods
import Canon.Lemmas.Gauge.Holonomy.Representation
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Lemmas.Manifold.PuncturedTangentConnected

/-!
# The cohomology of a flat connection and of its holonomy

On a closed connected manifold the cohomology of the covariant derivative complex of a flat
`SU(2)`-connection in degrees zero and one is the cohomology of the fundamental group with
coefficients in `su(2)`, on which the group acts through the holonomy: parallel sections are the
invariant vectors carried along paths, and the periods of closed one-forms on loops are crossed
homomorphisms.

## Main results

* `FurtherNotions.FlatCohomology.nonempty_firstCohomology_equiv`: the isomorphism in degree one.
* `FurtherNotions.FlatCohomology.finrank_twistedCohomology_zero`, `…_one`: the dimensions `h⁰_A` and
  `h¹_A` are the numbers `h⁰` and `h¹` of the holonomy representation.
-/

namespace FurtherNotions.FlatCohomology

open Gauge SU2Rep

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set IsReidemeisterTorsion SemidirectProduct

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

/-- A linear relation that matches two submodules, and whose projections are onto up to them, gives
an isomorphism of the quotients. -/
theorem nonempty_quotient_equiv {k V W : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {V₀ : Submodule k V} {W₀ : Submodule k W}
    (R : Submodule k (V × W)) (h₁ : ∀ v, ∃ q ∈ R, v - q.1 ∈ V₀) (h₂ : ∀ w, ∃ q ∈ R, w - q.2 ∈ W₀)
    (h₀ : ∀ q ∈ R, q.1 ∈ V₀ ↔ q.2 ∈ W₀) : Nonempty ((V ⧸ V₀) ≃ₗ[k] W ⧸ W₀) := by
  let φ : R →ₗ[k] V ⧸ V₀ := V₀.mkQ ∘ₗ LinearMap.fst k V W ∘ₗ R.subtype
  let ψ : R →ₗ[k] W ⧸ W₀ := W₀.mkQ ∘ₗ LinearMap.snd k V W ∘ₗ R.subtype
  have hφ : Function.Surjective φ := fun c => by
    obtain ⟨v, rfl⟩ := V₀.mkQ_surjective c
    obtain ⟨q, hq, h⟩ := h₁ v
    exact ⟨⟨q, hq⟩, ((Submodule.Quotient.eq V₀).2 h).symm⟩
  have hψ : Function.Surjective ψ := fun c => by
    obtain ⟨w, rfl⟩ := W₀.mkQ_surjective c
    obtain ⟨q, hq, h⟩ := h₂ w
    exact ⟨⟨q, hq⟩, ((Submodule.Quotient.eq W₀).2 h).symm⟩
  have hker : LinearMap.ker φ = LinearMap.ker ψ := by
    ext q
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero V₀).trans
      ((h₀ q q.2).trans (Submodule.Quotient.mk_eq_zero W₀).symm)
  exact ⟨(φ.quotKerEquivOfSurjective hφ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    ψ.quotKerEquivOfSurjective hψ⟩

section Periods

universe u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}
  {Z : ∀ ⦃a b : M⦄, Path a b → su2}

/-- The zero form has the periods zero. -/
theorem hasPeriods_zero : HasPeriods A τ 0 fun _ _ _ => 0 where
  toIsCrossed := IsCrossed.zero τ
  exists_primitive x := by
    refine ⟨univ, 0, isOpen_univ, mem_univ x, fun y _ => contMDiffAt_const, fun y _ => ?_,
      fun a b γ _ => ?_⟩
    · have h := A.covariantExtDeriv_smul_apply 0 (sectionForm I (0 : M → su2)) y
      rw [zero_smul ℝ (A.covariantExtDeriv (sectionForm I (0 : M → su2)) y)] at h
      refine Eq.trans (congrArg (fun θ => A.covariantExtDeriv θ y) ?_) h
      funext z
      ext v
      simp
    · simp

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The holonomy of the inverse of the class of a loop. -/
theorem holonomyHom_mk_symm {x₀ : M} (p : Path x₀ x₀) :
    τ.holonomyHom x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p.symm)) =
      τ.toFun p :=
  (congrArg Inv.inv (τ.toFun_symm p)).trans (inv_inv _)

/-- The values of a function on paths at the classes of loops form a crossed homomorphism for the
holonomy. -/
theorem IsCrossed.exists_mem_cocycles (hZ : IsCrossed τ Z) (x₀ : M) :
    ∃ z ∈ cocycles (τ.holonomyHom x₀), ∀ p : Path x₀ x₀,
      z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = (Z p.symm : Matrix _ _ ℂ) := by
  refine ⟨fun c => Quotient.liftOn c (fun p : Path x₀ x₀ => (Z p.symm : Matrix (Fin 2) (Fin 2) ℂ))
    fun _ _ h => congrArg Subtype.val (hZ.homotopic h.symm₂), ⟨fun c => ?_, fun c d => ?_⟩,
    fun p => rfl⟩
  · induction c using Quotient.inductionOn with
    | _ p => exact (Z p.symm).2
  · induction c using Quotient.inductionOn with
    | _ p =>
      induction d using Quotient.inductionOn with
      | _ q =>
        have h : Z (q.trans p).symm = Z p.symm + ad (τ.toFun p)⁻¹ (Z q.symm) := by
          rw [Path.trans_symm, hZ.trans, τ.toFun_symm]
        exact congrArg Subtype.val h

/-- Every crossed homomorphism for the holonomy comes from a function on paths. -/
theorem exists_isCrossed_of_mem_cocycles [PathConnectedSpace M] {x₀ : M}
    {z : FundamentalGroup M x₀ → Matrix (Fin 2) (Fin 2) ℂ}
    (hz : z ∈ cocycles (τ.holonomyHom x₀)) :
    ∃ Z, IsCrossed τ Z ∧ ∀ p : Path x₀ x₀,
      z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = (Z p.symm : Matrix _ _ ℂ) := by
  let Φ : FundamentalGroup M x₀ →* Multiplicative su2 ⋊[adAut] specialUnitaryGroup (Fin 2) ℂ :=
    MonoidHom.mk' (fun c => ⟨Multiplicative.ofAdd ⟨z c, hz.1 c⟩, τ.holonomyHom x₀ c⟩) fun c d =>
      SemidirectProduct.ext (congrArg Multiplicative.ofAdd (Subtype.ext (hz.2 c d))) (map_mul _ c d)
  obtain ⟨θ₀, hθ₀⟩ := PathTransport.exists_holonomyHom_eq x₀ Φ
  obtain ⟨k, hk, hkτ⟩ := PathTransport.exists_eq_gauge_of_forall_loop (θ₀.map rightHom) τ x₀
    fun p => by
      have h1 := congrArg (fun φ => (φ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk p))).right) hθ₀
      exact inv_injective h1.symm
  let θ := θ₀.gauge fun y => inr (k y)
  have hθr : ∀ ⦃a b : M⦄ (γ : Path a b), (θ.toFun γ).right = τ.toFun γ := fun a b γ => by
    rw [hkτ]
    exact congrArg (fun τ' => τ'.toFun γ) (θ₀.gauge_map rightHom fun y => inr (k y))
  have hθh : θ.holonomyHom x₀ = Φ := MonoidHom.ext fun γ => by
    rw [PathTransport.holonomyHom_gauge, hθ₀, hk, map_one, inv_one, one_mul, mul_one]
  refine ⟨_, IsCrossed.of_transport θ hθr, fun p => ?_⟩
  have h1 := congrArg (fun φ => (φ (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk p))).left.toAdd) hθh
  rw [θ.toFun_symm]
  exact (congrArg Subtype.val h1).symm

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **Parallel sections** are the sections that the transport preserves. -/
theorem mem_parallelFunctions_iff_forall_transport (hA : A.IsFlat) (hτ : IsTransport A τ)
    (f : M → su2) :
    (fun x => (f x : Matrix (Fin 2) (Fin 2) ℂ)) ∈ A.parallelFunctions ↔
      ∀ ⦃a b : M⦄ (γ : Path a b), ad (τ.toFun γ) (f b) = f a := by
  constructor
  · rintro ⟨η, hη⟩ a b γ
    have hf : sectionForm I f = η.1.1 := by
      rw [Manifold.eq_constOfIsEmpty η.1.1]
      exact funext fun y => congrArg _ (congrFun hη y).symm
    have hs : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
        fun y => (f y : Matrix (Fin 2) (Fin 2) ℂ) :=
      (Manifold.isSmoothForm_constOfIsEmpty_iff _).1
        (show Manifold.IsSmoothForm I (sectionForm I f) from hf.symm ▸ η.1.2.1)
    refine sub_eq_zero.1 ((IsCrossed.increment τ f).eq_of_forall_nhds (IsCrossed.zero τ)
      (fun x => ?_) γ)
    obtain ⟨V, hV, hVt⟩ := exists_nhds_transport_eq hA hτ isOpen_univ
      (s := fun y => (f y : Matrix (Fin 2) (Fin 2) ℂ)) (fun y _ => (hs y).mdifferentiableAt
        (by simp)) (fun y _ => (congrArg (fun θ => A.covariantExtDeriv θ y) hf).trans
          (congrFun (LinearMap.mem_ker.1 η.2) y)) (mem_univ x)
    exact ⟨V, hV, fun a b δ hδ => sub_eq_zero.2 (Subtype.ext (hVt δ hδ))⟩
  · intro h
    have key := fun x => contMDiffAt_of_transport_eq hA hτ isOpen_univ
      (s := fun y => (f y : Matrix (Fin 2) (Fin 2) ℂ)) (fun a b γ _ => congrArg Subtype.val (h γ))
      (mem_univ x)
    exact ⟨⟨⟨sectionForm I f, (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 fun x => (key x).1,
      fun y _ => by
        rw [span_lieAlgebra_specialUnitaryGroup_two]
        exact (f y).2⟩, LinearMap.mem_ker.2 (funext fun x => (key x).2)⟩, rfl⟩

/-- **The cohomology of degree zero of a flat connection** on a connected manifold is the space of
the invariants of the holonomy in `su(2)`. -/
theorem nonempty_twistedCohomology_zero_equiv [PathConnectedSpace M] (hA : A.IsFlat)
    (hτ : IsTransport A τ) (x₀ : M) :
    Nonempty (A.twistedCohomology 0 ≃ₗ[ℝ] invariants (τ.holonomyHom x₀)) := by
  have hmem : ∀ f ∈ A.parallelFunctions, ∃ F : M → su2,
      (fun x => (F x : Matrix (Fin 2) (Fin 2) ℂ)) = f ∧
        ∀ ⦃a b : M⦄ (γ : Path a b), ad (τ.toFun γ) (F b) = F a := fun f hf => by
    let F : M → su2 := fun x => ⟨f x, by
      rw [← span_lieAlgebra_specialUnitaryGroup_two]
      exact ((A.mem_parallelFunctions_iff f).1 hf).2.1 x⟩
    exact ⟨F, rfl, (mem_parallelFunctions_iff_forall_transport hA hτ F).1 hf⟩
  let e : A.parallelFunctions →ₗ[ℝ] invariants (τ.holonomyHom x₀) :=
    LinearMap.codRestrict _ (LinearMap.proj x₀ ∘ₗ A.parallelFunctions.subtype) fun f => by
      obtain ⟨F, hF, h⟩ := hmem f f.2
      have hv : (LinearMap.proj x₀ ∘ₗ A.parallelFunctions.subtype) f =
          (F x₀ : Matrix (Fin 2) (Fin 2) ℂ) := (congrFun hF x₀).symm
      rw [hv]
      refine ⟨(F x₀).2, fun c => ?_⟩
      induction c using Quotient.inductionOn with
      | _ p =>
        have h1 := congrArg Subtype.val (h p.symm)
        rw [τ.toFun_symm] at h1
        exact h1
  refine ⟨A.twistedCohomologyZeroEquiv ≪≫ₗ LinearEquiv.ofBijective e ⟨?_, fun X => ?_⟩⟩
  · refine (injective_iff_map_eq_zero e).2 fun f hf => Subtype.ext ?_
    obtain ⟨F, hF, h⟩ := hmem f f.2
    have h0 : F x₀ = 0 := Subtype.ext ((congrFun hF x₀).trans (congrArg Subtype.val hf))
    rw [← hF]
    funext y
    have h1 := h (PathConnectedSpace.somePath y x₀)
    rw [h0, map_zero] at h1
    exact congrArg Subtype.val h1.symm
  · obtain ⟨w, hw, h⟩ := (IsCrossed.zero τ).exists_eq_increment x₀ (w₀ := ⟨X, X.2.1⟩) fun p => by
      refine (sub_eq_zero.2 (Subtype.ext ?_)).symm
      have h1 := X.2.2 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p.symm))
      rw [holonomyHom_mk_symm] at h1
      exact h1
    have hX := congrArg Subtype.val hw
    exact ⟨⟨_, (mem_parallelFunctions_iff_forall_transport hA hτ w).2 fun a b γ =>
      sub_eq_zero.1 (h γ).symm⟩, Subtype.ext hX⟩

/-- **The first cohomology of a flat connection** on a closed connected manifold is the first
cohomology of the fundamental group with coefficients in `su(2)` twisted by the holonomy. -/
theorem nonempty_twistedCohomology_one_equiv [T2Space M] [CompactSpace M] [PathConnectedSpace M]
    (hA : A.IsFlat) (hτ : IsTransport A τ) (x₀ : M) :
    Nonempty (A.twistedCohomology 1 ≃ₗ[ℝ] FirstCohomology (τ.holonomyHom x₀)) := by
  let K := LinearMap.ker (A.covariantExtDerivLinear 1)
  let C := cocycles (τ.holonomyHom x₀)
  -- closed forms with their periods
  let R : Submodule ℝ (K × C) :=
    { carrier := {q | ∃ Z, HasPeriods A τ q.1.1.1 Z ∧ ∀ p : Path x₀ x₀,
        q.2.1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
          (Z p.symm : Matrix (Fin 2) (Fin 2) ℂ)}
      add_mem' := by
        rintro q q' ⟨Z, hZ, hz⟩ ⟨Z', hZ', hz'⟩
        exact ⟨_, hZ.add hZ', fun p => congrArg₂ (· + ·) (hz p) (hz' p)⟩
      zero_mem' := ⟨_, hasPeriods_zero, fun _ => rfl⟩
      smul_mem' := by
        rintro r q ⟨Z, hZ, hz⟩
        exact ⟨_, hZ.smul r, fun p => congrArg (r • ·) (hz p)⟩ }
  refine nonempty_quotient_equiv R (fun v => ?_) (fun w => ?_) fun q hq => ?_
  · obtain ⟨Z, hZ⟩ := exists_hasPeriods hA hτ v.1.2 (LinearMap.mem_ker.1 v.2)
    obtain ⟨z, hz, hzZ⟩ := hZ.toIsCrossed.exists_mem_cocycles x₀
    exact ⟨(v, ⟨z, hz⟩), ⟨Z, hZ, hzZ⟩, by rw [sub_self]; exact Submodule.zero_mem _⟩
  · obtain ⟨Z, hZ, hz⟩ := exists_isCrossed_of_mem_cocycles w.2
    obtain ⟨η, hη, hd, s, hηZ⟩ := hZ.exists_hasPeriods_sub hA hτ
    obtain ⟨z, hz', hzZ⟩ := hηZ.toIsCrossed.exists_mem_cocycles x₀
    refine ⟨(⟨⟨η, hη⟩, LinearMap.mem_ker.2 hd⟩, ⟨z, hz'⟩), ⟨_, hηZ, hzZ⟩,
      (mem_coboundaries_iff _).2 ⟨s x₀, (s x₀).2, funext fun c => ?_⟩⟩
    induction c using Quotient.inductionOn with
    | _ p =>
      have h1 : (w : FundamentalGroup M x₀ → Matrix (Fin 2) (Fin 2) ℂ)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) -
          z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
          ((ad (τ.toFun p.symm) (s x₀) - s x₀ : su2) : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [hz p, hzZ p, ← Submodule.coe_sub, sub_sub_cancel]
      rw [τ.toFun_symm] at h1
      exact h1
  · obtain ⟨Z, hZ, hz⟩ := hq
    refine Iff.trans ?_ ((hZ.exists_covariantExtDeriv_eq_iff hA hτ x₀).trans
      (Iff.trans ?_ (mem_coboundaries_iff _).symm))
    · exact ⟨fun ⟨ζ, hζ⟩ => ⟨ζ.1, ζ.2, hζ⟩, fun ⟨ζ, hζ, h⟩ => ⟨⟨ζ, hζ⟩, h⟩⟩
    · constructor
      · rintro ⟨w₀, h⟩
        refine ⟨w₀, w₀.2, funext fun c => ?_⟩
        induction c using Quotient.inductionOn with
        | _ p =>
          have h1 := (hz p).trans (congrArg Subtype.val (h p.symm))
          rw [τ.toFun_symm] at h1
          exact h1
      · rintro ⟨X, hX, h⟩
        refine ⟨⟨X, hX⟩, fun p => Subtype.ext ?_⟩
        have h1 := (hz p.symm).symm.trans (congrFun h _)
        rw [Path.symm_symm] at h1
        rw [holonomyHom_mk_symm] at h1
        exact h1

end Periods

section Holonomy

universe u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)} {x₀ : M}
  {ρ : FundamentalGroup M x₀ →* specialUnitaryGroup (Fin 2) ℂ}

/-- **The first cohomology of a flat connection** `A` on a closed connected manifold is the first
cohomology of the fundamental group with coefficients in `su(2)`, on which the group acts through
the holonomy representation of `A`. -/
theorem nonempty_firstCohomology_equiv (hA : A.IsFlat) (hρ : A.HasHolonomy x₀ ρ) :
    Nonempty (A.twistedCohomology 1 ≃ₗ[ℝ] FirstCohomology ρ) := by
  have : PathConnectedSpace M := pathConnectedSpace_of_boundaryless (I := I)
  obtain ⟨τ, hτ⟩ := exists_isTransport A hA
  rw [← (hτ.hasHolonomy hA x₀).eq_of_hasHolonomy hρ]
  exact nonempty_twistedCohomology_one_equiv hA hτ x₀

/-- The dimension `h¹` of the holonomy representation of a flat connection `A` on a closed
connected manifold is the dimension `h¹_A` of the first cohomology of its covariant derivative. -/
theorem finrank_twistedCohomology_one (hA : A.IsFlat) (hρ : A.HasHolonomy x₀ ρ) :
    Module.finrank ℝ (A.twistedCohomology 1) = h1 ρ := by
  obtain ⟨e⟩ := nonempty_firstCohomology_equiv hA hρ
  exact e.finrank_eq

omit [T2Space M] in
/-- The dimension `h⁰` of the holonomy representation of a flat connection `A` on a closed
connected manifold is the dimension `h⁰_A` of the cohomology of degree zero of its covariant
derivative. -/
theorem finrank_twistedCohomology_zero (hA : A.IsFlat) (hρ : A.HasHolonomy x₀ ρ) :
    Module.finrank ℝ (A.twistedCohomology 0) = h0 ρ := by
  have : PathConnectedSpace M := pathConnectedSpace_of_boundaryless (I := I)
  obtain ⟨τ, hτ⟩ := exists_isTransport A hA
  rw [← (hτ.hasHolonomy hA x₀).eq_of_hasHolonomy hρ]
  obtain ⟨e⟩ := nonempty_twistedCohomology_zero_equiv hA hτ x₀
  exact e.finrank_eq

end Holonomy

end

end FurtherNotions.FlatCohomology
