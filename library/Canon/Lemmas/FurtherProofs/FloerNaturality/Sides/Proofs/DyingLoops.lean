/-
The loops of the boundary of a side that die in the side.
-/
import Canon.Bridge.Proofs.Waldhausen.DiagonalPairs
import Canon.Lemmas.Covering.Annulus
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CompleteSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.HomotopicCircles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SideReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.DiscSystems
import Canon.Lemmas.FurtherProofs.LightFloer.FloerTheory.BorderedSides.Exact
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.BorderedSides.SameSide.ContractingCurves

/-!
# The loops that die in a side

The circles of a complete system on the boundary of a side which bound discs in the closed side
generate the loops that die there: a local cocycle that dies on the circles extends to the side.

## Main results

* `FurtherProofs.FloerNaturality.BoundsIn.bounds`: circles that bound discs die.
* `FurtherProofs.FloerNaturality.isCompleteSystem_dyingLoops`: complete systems of discs.
-/

noncomputable section

open Set Function Filter Metric Topology Canon FloerAnalysis
open scoped Manifold ContDiff Real unitInterval

namespace FurtherProofs.FloerNaturality

open BasedSurface

section Discs

variable {F : BasedSurface} {M : Type*} [TopologicalSpace M] {i : C(F, M)} {A : Set M}
  {γ : SimpleClosedCurve (𝓡 2) F}

/-- A circle that bounds a disc in a set dies there. -/
theorem BoundsIn.bounds (h : BoundsIn i γ A) (hA : ∀ x, i x ∈ A) : (dyingLoops i hA).Bounds γ := by
  obtain ⟨D, hD, hDA, hDγ⟩ := h
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := .of_locallyPathConnectedSpace
  let p : Path (γ 0) (γ 0) :=
    { toFun := fun t => γ t
      continuous_toFun := γ.contMDiff_toFun.continuous.comp continuous_subtype_val
      source' := rfl
      target' := by simpa using γ.periodic 0 }
  let u : Path F.point (γ 0) := PathConnectedSpace.somePath _ _
  refine ⟨u, p, fun _ => rfl, ?_⟩
  let j : C(F, A) := ⟨fun x => ⟨i x, hA x⟩, by fun_prop⟩
  have hm : ∀ q : I × I, (((1 - q.1 : ℝ) : ℂ) * Circle.exp (2 * π * q.2) : ℂ) ∈
      closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2)]
    exact sub_le_self _ q.1.2.1
  let Φ : I × I → A := fun q => ⟨_, hDA (hm q)⟩
  have hΦ : Continuous Φ := (hD.comp_continuous (by fun_prop) hm).subtype_mk _
  have hp : (p.map j.continuous).Homotopic (Path.refl (j (γ 0))) := by
    refine Separation.homotopic_refl_of_square hΦ (fun t => Subtype.ext ?_) _
      (Path.refl (Φ (1, 0))) (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_) (.refl _)
    · simp [Φ]
    · show i (γ t) = D _
      rw [← hDγ]
      simp
    · show (Φ (1, 0) : M) = Φ (1, t)
      simp [Φ]
  rw [dyingLoops, MonoidHom.mem_ker]
  refine (congrArg Path.Homotopic.Quotient.mk (?_ : ((u.trans p).trans u.symm).map j.continuous =
    ((u.map j.continuous).trans (p.map j.continuous)).trans (u.map j.continuous).symm)).trans ?_
  · rw [Path.map_trans, Path.map_trans, Path.map_symm]
  · rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 hp, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_symm]
    rfl

end Discs

/-- A smooth embedding precomposed with a diffeomorphism between different models. -/
theorem isSmoothEmbedding_comp_diffeomorph {E E' E'' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    {S F M : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
    [CompactSpace S] [TopologicalSpace F] [ChartedSpace E' F] [IsManifold 𝓘(ℝ, E') ∞ F]
    [TopologicalSpace M] [ChartedSpace E'' M] [IsManifold 𝓘(ℝ, E'') ∞ M] [T2Space M] {f : F → M}
    (hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ f) (φ : S ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ F) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E'') ∞ (f ∘ φ) := by
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
    (hf.contMDiff.comp φ.contMDiff) (hf.isEmbedding.injective.comp φ.injective) fun u => ?_
  rw [mfderiv_comp u (hf.contMDiff.mdifferentiableAt (by simp)) (φ.mdifferentiable (by simp) _)]
  exact (hf.isImmersion.injective_mfderiv (by simp) _).comp
    ((φ.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1

section Side

variable {M : Canon.ClosedOrientedManifold 3} {U : Set M.carrier} {F : BasedSurface}
  {i : C(F, M.carrier)} {g : ℕ} {a : Fin g → SimpleClosedCurve (𝓡 2) F}

/-- **Complete systems of discs** of a side are complete systems of the loops that die in it. -/
theorem isCompleteSystem_dyingLoops (hU : MOV.IsSide U)
    (hi : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i) (hr : range i = frontier U)
    (h : ∀ x, i x ∈ closure U) (hg : 0 < g) (hF : Surface.IsOfType F g 0 0)
    (hd : Pairwise fun j k => Disjoint (a j).range (a k).range) (hw : ∀ k, F.point ∉ (a k).range)
    (hc : IsConnected (⋃ k, (a k).range)ᶜ) (hb : ∀ k, BoundsIn i (a k) (closure U)) :
    (dyingLoops i h).IsCompleteSystem a := by
  refine ⟨hg, hF, hd, hw, hc, MonoidHom.normal_ker _, fun k => (hb k).bounds h, fun V hV hVa => ?_⟩
  obtain ⟨S, _, _, _, _, _, ⟨Φ⟩⟩ := F.exists_complexStructure
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hS := hF.of_homeomorph Φ.symm.toHomeomorph
  choose c hcs hca using fun k => Sutured.Slides.exists_circle_of_curve Φ (a k)
  have hdisc : ∀ k, MOV.BoundsDiscIn (closure U) ((i ∘ Φ) ∘ c k) := fun k => by
    obtain ⟨D, hD, hDU, hDa⟩ := hb k
    obtain ⟨D', hD', hDU', hDc⟩ := (a k).exists_disc_of_mem_range (f := i) hD hDU (fun t => by
        rw [← hDa, Circle.coe_exp]
        push_cast
        ring_nf) (q := fun t => Φ (c k (Circle.exp (2 * π * t))))
      (Φ.continuous.comp ((hcs k).isEmbedding.continuous.comp (by fun_prop)))
      (fun t => by simp [mul_add]) fun t => hca k ▸ mem_image_of_mem Φ (mem_range_self _)
    refine ⟨⟨fun ζ => D' ζ, hD'.comp_continuous continuous_subtype_val fun ζ => ζ.2⟩,
      range_subset_iff.2 fun ζ => hDU' ζ ζ.2, fun ζ u hζ => ?_⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    have h1 := hDc (s / (2 * π))
    rw [mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)] at h1
    refine Eq.trans (congrArg D' ?_) h1
    rw [hζ, Circle.coe_exp]
    push_cast
    field_simp
  obtain ⟨_, hext⟩ := extendsKilled_of_boundsDiscIn hU hg hS
    (isSmoothEmbedding_comp_diffeomorph hi Φ)
    ((Φ.toHomeomorph.surjective.range_comp i).trans hr)
    (isSystem_of_isCutSystem Φ hcs ⟨hd, hc⟩ hca) hdisc
  -- a cocycle that sees the loops outside `V`
  obtain ⟨φ, hφ, hφV⟩ := F.exists_holonomy_eq (QuotientGroup.mk' V)
  have hker : (hφ.holonomy F.point).ker = V := by rw [hφV, QuotientGroup.ker_mk']
  have hk : ∀ k, Killed φ (a k).range := fun k => by
    obtain ⟨C⟩ := (a k).nonempty_cutAndCap
    obtain ⟨u, hu⟩ := exists_potential_band hφ
      ((congrArg (Body.Bounds · (a k)) hker).mpr (hVa k)) C.isAnnularBand_band C.band_core
    refine ⟨u, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (hu _ ⟨(t, 0), C.band_core t⟩).filter_mono nhdsWithin_le_nhds
  obtain ⟨ψ, u, hψ, hu⟩ := hext _ _ (isLocalCocycle_comap hφ Φ.continuous) fun k =>
    Killed.comap Φ.continuous (hca k ▸ hk k)
  intro l hl
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
  have h1 := FloerTheory.BorderedSides.holonomy_of_gauge' hψ hφ i.continuous h
    (u := u ∘ Φ.symm) (fun x => by
      have := (Φ.symm.continuous.tendsto x).eventually (hu (Φ.symm x))
      simpa using this) p
  have h2 : hψ.holonomy ⟨i F.point, h F.point⟩ (Path.Homotopic.Quotient.mk
      (p.map (i.continuous.subtype_mk h))) = 1 :=
    (congrArg (hψ.holonomy _) (MonoidHom.mem_ker.1 hl)).trans (map_one _)
  rw [h1, mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at h2
  exact hker.le (MonoidHom.mem_ker.2 h2)

end Side

end FurtherProofs.FloerNaturality

end
