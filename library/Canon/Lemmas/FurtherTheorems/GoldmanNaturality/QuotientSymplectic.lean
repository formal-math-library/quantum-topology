/-
The symplectic form of a smooth quotient in a symplectic structure on all classes.
-/
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.Goldman.TangentIdentification
import Canon.Lemmas.Goldman.Symplectic.QuotientForm
import Canon.FurtherTheorems.GoldmanNaturality.SymplecticStructure

/-!
# The smooth part of a symplectic structure

A symplectic structure on the space of all classes of representations restricts to a symplectic form
on a manifold of classes.

## Main results

* `FurtherTheorems.GoldmanNaturality.exists_conj_cocycle`: conjugate cocycles have the same class.
* `FurtherTheorems.GoldmanNaturality.exists_symplecticForm`: the symplectic form.
-/

open Filter Goldman LieGroup.ChartCalculus groupCohomology
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FurtherTheorems.GoldmanNaturality

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type u} [TopologicalSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {d : ℕ} {M : Type u}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  [T2Space M] {U : Set (π →* G)} {p : U → M}
  {Θ : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)) ≃ₗ[ℝ]
    TangentSpace (𝓡 d) (p φ)}

/-- The velocity of a smooth curve is a cocycle, whose class is the derivative of the image. -/
theorem exists_cocycle_eq (hΘ : IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) U p Θ) {c : ℝ → U} {φ : U}
    (hc : ∀ γ, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => (c t).1 γ) 0) (h0 : c 0 = φ) :
    ∃ z : cocycles₁ (adRep ℝ E φ.1), (∀ γ, z γ = velocity 𝓘(ℝ, E) (fun t => (c t).1) γ) ∧
      @id (EuclideanSpace ℝ (Fin d)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ c) 0 (1 : ℝ)) =
        @id (EuclideanSpace ℝ (Fin d)) (Θ φ (H1π _ z)) := by
  subst h0
  obtain ⟨z, hz, hd⟩ := hΘ.exists_cocycle c hc
  exact ⟨z, hz, (DFunLike.congr_fun hd.mfderiv (1 : ℝ)).trans (one_smul ℝ _)⟩

/-- Conjugation of a cocycle does not change the tangent vector of its class. -/
theorem exists_conj_cocycle (hΘ : IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) U p Θ) {k : G} {φ φ' : U}
    (hk : (MulAut.conj k).toMonoidHom.comp φ.1 = φ'.1) (u : cocycles₁ (adRep ℝ E φ.1)) :
    ∃ u' : cocycles₁ (adRep ℝ E φ'.1),
      (∀ γ, u' γ = LieGroup.adRepresentation 𝓘(ℝ, E) G k (u γ)) ∧
        @id (EuclideanSpace ℝ (Fin d)) (Θ φ' (H1π _ u')) =
          @id (EuclideanSpace ℝ (Fin d)) (Θ φ (H1π _ u)) := by
  obtain ⟨c, hc, h0, hu⟩ := hΘ.exists_curve φ u
  let c' : ℝ → U := fun t => ⟨conjHom k (c t).1, hΘ.isSmoothQuotient.conj_mem k _ (c t).2⟩
  have hc' : ∀ γ, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => (c' t).1 γ) 0 := fun γ =>
    (contMDiffAt_const.mul (hc γ)).mul contMDiffAt_const
  obtain ⟨z, hz, hd⟩ := exists_cocycle_eq hΘ hc h0
  obtain ⟨u', hu', hd'⟩ := exists_cocycle_eq hΘ hc' (Subtype.ext (by rw [← hk, ← h0]))
  have hpc : p ∘ c' = p ∘ c := funext fun t => ((hΘ.isSmoothQuotient.eq_iff _ _).2 ⟨k, rfl⟩).symm
  obtain rfl : z = u := Subtype.ext (funext fun γ => (hz γ).trans (hu γ).symm)
  refine ⟨u', fun γ => ?_, hd'.symm.trans ((congrArg (fun f : ℝ → M =>
    @id (EuclideanSpace ℝ (Fin d)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) f 0 (1 : ℝ))) hpc).trans hd)⟩
  rw [hu', hu]
  refine (velocity_eq_rightLogDeriv (c := fun t => (c' t).1) γ (hc' γ)).trans
    ((rightLogDeriv_conjHom (E := E) (f := fun _ : ℝ => k) (ρ := fun t => (c t).1)
      contMDiffAt_const hc γ (1 : ℝ)).trans (Eq.trans ?_ (adRepresentation_apply k _).symm))
  rw [velocity_eq_rightLogDeriv (c := fun t => (c t).1) γ (hc γ)]
  simp

/-- The derivative of a chart along a local section is the class of a velocity. -/
theorem exists_tangent_of_section (hΘ : IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) U p Θ) {m : M}
    {s : EuclideanSpace ℝ (Fin d) → U} {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hs : ∀ y ∈ V, (∀ γ, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (fun q => (s q).1 γ) y) ∧
      p (s y) = (extChartAt (𝓡 d) m).symm y) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ V)
    (hm : MDifferentiableAt (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) m).symm y)
    (a : EuclideanSpace ℝ (Fin d)) : ∃ z : cocycles₁ (adRep ℝ E (s y).1),
      (z : π → GroupLieAlgebra 𝓘(ℝ, E) G) =
        velocity 𝓘(ℝ, E) (fun t : ℝ => (s (y + t • a)).1) ∧
      @id (EuclideanSpace ℝ (Fin d)) (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) m).symm y a) =
        @id (EuclideanSpace ℝ (Fin d)) (Θ (s y) (H1π _ z)) := by
  have hl : HasDerivAt (fun t : ℝ => y + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add y
  have hl' : ContDiff ℝ ∞ fun t : ℝ => y + t • a :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have h0 : y + (0 : ℝ) • a = y := by simp
  obtain ⟨z, hz, hd⟩ := exists_cocycle_eq hΘ (c := fun t => s (y + t • a)) (φ := s y) (fun γ => by
    refine ContMDiffAt.comp (g := fun q => (s q).1 γ) (0 : ℝ) ?_ hl'.contMDiff.contMDiffAt
    rw [h0]
    exact (hs y hy).1 γ) (by rw [h0])
  refine ⟨z, funext hz, Eq.trans ?_ hd⟩
  have he : (p ∘ fun t : ℝ => s (y + t • a)) =ᶠ[𝓝 0]
      (extChartAt (𝓡 d) m).symm ∘ fun t : ℝ => y + t • a :=
    ((hl'.continuous.tendsto' 0 y h0).eventually (hV.eventually_mem hy)).mono
      fun t ht => (hs _ ht).2
  have h1 := mfderiv_comp_apply (0 : ℝ) (g := (extChartAt (𝓡 d) m).symm)
    (f := fun t : ℝ => y + t • a) (I' := 𝓡 d) (I'' := 𝓡 d) (h0.symm ▸ hm)
    hl.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [he.mfderiv_eq]
  refine Eq.trans ?_ h1.symm
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (fun t : ℝ => y + t • a) 0 (1 : ℝ) = a := by
    rw [mfderiv_eq_fderiv]
    exact hl.deriv
  rw [h2]
  exact congrArg (fun z => @id (EuclideanSpace ℝ (Fin d))
    (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) m).symm z a)) h0.symm

variable {σ : (π →* G) → (π → GroupLieAlgebra 𝓘(ℝ, E) G) → (π → GroupLieAlgebra 𝓘(ℝ, E) G) → ℝ}

/-- The form of a symplectic structure at a point of a smooth quotient. -/
theorem exists_quotientPointForm (h : IsSymplecticStructure 𝓘(ℝ, E) σ)
    (hΘ : IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) U p Θ) (m : M) :
    ∃ Ω : EuclideanSpace ℝ (Fin d) [⋀^Fin 2]→L[ℝ] ℝ, (∀ v, (∀ w, Ω ![v, w] = 0) → v = 0) ∧
      ∀ φ : U, p φ = m → ∀ u v : cocycles₁ (adRep ℝ E φ.1),
        Ω ![@id (EuclideanSpace ℝ (Fin d)) (Θ φ (H1π _ u)),
          @id (EuclideanSpace ℝ (Fin d)) (Θ φ (H1π _ v))] = σ φ.1 u v := by
  obtain ⟨φ, rfl⟩ := hΘ.isSmoothQuotient.surjective m
  obtain ⟨β, halt, hnd, hβ⟩ := h.exists_form φ.1
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] H1 (adRep ℝ E φ.1) := (Θ φ).symm.toLinearMap
  have hL (ξ) : L (@id (EuclideanSpace ℝ (Fin d)) (Θ φ ξ)) = ξ := (Θ φ).symm_apply_apply ξ
  obtain ⟨Ω, hΩ⟩ := exists_twoForm (𝕜 := ℝ) (β.compl₁₂ L L) fun v w => (halt.neg _ _).symm
  refine ⟨Ω, fun v hv => ?_, fun φ' hφ u v => ?_⟩
  · have h0 : L v = 0 := hnd.1 _ fun ζ => by
      rw [← hL ζ, ← LinearMap.compl₁₂_apply, ← hΩ]
      exact hv _
    exact (Θ φ).symm.map_eq_zero_iff.1 h0
  · obtain ⟨k, hk⟩ := (hΘ.isSmoothQuotient.eq_iff φ' φ).1 hφ
    obtain ⟨u', hu', hu⟩ := exists_conj_cocycle hΘ hk u
    obtain ⟨v', hv', hv⟩ := exists_conj_cocycle hΘ hk v
    rw [← hu, ← hv, hΩ, LinearMap.compl₁₂_apply, hL, hL, hβ]
    exact tendsto_nhds_unique (h.tendsto (fun _ => k) (fun _ => φ'.1) φ.1 (fun _ => u) (fun _ => v)
      u' v' (fun γ => DFunLike.congr_fun hk γ ▸ tendsto_const_nhds)
      (fun γ => (hu' γ).symm ▸ tendsto_const_nhds) fun γ => (hv' γ).symm ▸ tendsto_const_nhds)
        tendsto_const_nhds

/-- **The smooth part.**  On a manifold of classes of representations of the group of a closed
surface, with central infinitesimal centralisers, a symplectic structure on the space of all classes
is a symplectic form. -/
theorem exists_symplecticForm [FiniteDimensional ℝ E] {g : ℕ} (e : π ≃* SurfaceGroup g)
    (B : LieGroup.OrthogonalStructure 𝓘(ℝ, E) G)
    (hU : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) (h : IsSymplecticStructure 𝓘(ℝ, E) σ)
    (hΘ : IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) U p Θ) :
    ∃ τ : SymplecticForm (𝓡 d) M, ∀ (φ : U)
      (u v : cocycles₁ (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1))),
        τ.toFun (p φ) ![Θ φ (H1π _ u), Θ φ (H1π _ v)] = σ φ.1 u v := by
  let Bl : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := B.form
  let Bc : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ Bl)
  have hB : ∀ (k : G) (a b : E),
      Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b := fun k a b =>
    (congrArg₂ (fun s t : E => Bl s t) (adRepresentation_apply k a)
      (adRepresentation_apply k b)).symm.trans (B.adjoint_invariant k a b)
  have hsym : ∀ a b : E, Bc a b = Bc b a := fun a b => B.isSymm.eq a b
  choose Ω hnd hΩ using exists_quotientPointForm h hΘ
  let F : (m : M) → TangentSpace (𝓡 d) m [⋀^Fin 2]→L[ℝ] ℝ := fun m => Ω m
  have key (m : M) : ∃ η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin 2]→L[ℝ] ℝ,
      ContDiffAt ℝ ∞ η (extChartAt (𝓡 d) m m) ∧ extDeriv η (extChartAt (𝓡 d) m m) = 0 ∧
        Manifold.localTwoForm (𝓡 d) M F m =ᶠ[𝓝 (extChartAt (𝓡 d) m m)] η := by
    obtain ⟨s, hs⟩ := hΘ.isSmoothQuotient.exists_localSection e Bc hB hsym B.nondegenerate.1 hU m
    obtain ⟨V, hVs, hV, hm⟩ := mem_nhds_iff.1 (hs.and (extChartAt_target_mem_nhds (I := 𝓡 d) m))
    obtain ⟨η, hη, hd, hv⟩ := h.closed d V (fun y => (s y).1) hV fun γ y hy =>
      ((hVs hy).1.1 γ).contMDiffWithinAt
    refine ⟨η, hη.contDiffAt (hV.mem_nhds hm), hd _ hm, eventually_of_mem (hV.mem_nhds hm)
      fun y hy => ContinuousAlternatingMap.ext fun a => ?_⟩
    choose z hz hza using fun i : Fin 2 => exists_tangent_of_section hΘ hV (fun y hy => (hVs hy).1)
      hy ((contMDiffOn_extChartAt_symm (n := ∞) m).contMDiffAt
        ((isOpen_extChartAt_target m).mem_nhds (hVs hy).2) |>.mdifferentiableAt (by simp)) (a i)
    have h1 := hΩ _ (s y) (hVs hy).1.2 (z 0) (z 1)
    rw [← hza 0, ← hza 1, hz 0, hz 1, ← hv y hy (a 0) (a 1)] at h1
    have ha : a = ![a 0, a 1] := (FinVec.etaExpand_eq a).symm
    rw [ha]
    refine Eq.trans (congrArg (Ω ((extChartAt (𝓡 d) m).symm y)) (funext fun i => ?_)) h1
    have h2 : mfderivWithin (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) m).symm (Set.range (𝓡 d)) y =
        mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) m).symm y := by
      rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ]
    fin_cases i
    · exact DFunLike.congr_fun h2 (a 0)
    · exact DFunLike.congr_fun h2 (a 1)
  refine ⟨⟨F, fun m => ?_, fun m => ?_, hnd⟩, fun φ u v => hΩ _ φ rfl u v⟩
  · obtain ⟨η, hη, -, he⟩ := key m
    exact (hη.congr_of_eventuallyEq he).contDiffWithinAt
  · obtain ⟨η, -, hη, he⟩ := key m
    rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ, he.extDeriv_eq, hη]

end FurtherTheorems.GoldmanNaturality
