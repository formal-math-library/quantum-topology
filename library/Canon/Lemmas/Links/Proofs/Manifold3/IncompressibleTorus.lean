import Canon.Bridge.Proofs.Manifold3.OrientableTwoSided
import Canon.Lemmas.Manifold.CylinderEnd
import Canon.Lemmas.Manifold3.CreasedTorus
import Canon.Lemmas.TopManifold.SmoothLink
import Canon.Manifold3.GeometricDecomposition.Proofs.SmoothFamily
import Canon.Manifold3.TorusDecomposition.Proofs.SmoothCollar
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.JSJTransport
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Examples

/-!
# Two notions of an incompressible torus

`Manifold3.IsIncompressibleTorus` is the smooth notion: a smoothly embedded torus of a smooth
3-manifold, possibly in its boundary, that is injective on fundamental groups.
`Canon.IsIncompressibleTorus` is the topological one: a torus in the interior of a space, with a
product neighbourhood, that is injective on fundamental groups. In an orientable 3-manifold the two
agree for smoothly embedded tori in the interior, and every torus of the second kind is ambient
isotopic to one of the first kind. A boundary torus and a creased torus show what each notion leaves
out.

## Main results

* `Published.Links.Toroidal.isIncompressibleTorus_iff`: the notions agree for smoothly embedded tori
  in the interior of an orientable 3-manifold.
* `Published.Links.Toroidal.isIncompressibleTorus_iff_exists_ambientIsotopic`: a subset of an
  orientable 3-manifold is a topological incompressible torus exactly when it is ambient isotopic to
  a smooth one in the interior.
* `Published.Links.Toroidal.isIncompressibleTorus_boundaryTorus_and_not`,
  `Published.Links.Toroidal.isIncompressibleTorus_creasedTorus_and_not`: tori that are
  incompressible in one sense only.
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

universe u

namespace Published.Links.Toroidal

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {f : Circle × Circle → M}

/-- A smoothly embedded torus in the interior of a smooth 3-manifold is the image of a proper
submanifold of a 3-manifold without boundary, under an open embedding. -/
theorem exists_isProperSubmanifold (hE : Module.finrank ℝ E = 3)
    (hf : Manifold.IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) I ∞ f) (hi : range f ⊆ I.interior M) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (κ : N → M) (S : Set N), IsOpenEmbedding κ ∧
      κ '' S = range f ∧ Canon.manifoldInterior 3 N = univ ∧
      TopManifold.IsProperSubmanifold 3 2 S := by
  obtain ⟨N, _, _, _, _, κ, hκd, hκo, hκr⟩ := Canon.exists_interiorManifold_of_equiv
    I M (E' := EuclideanSpace ℝ (Fin 3)) (ContinuousLinearEquiv.ofFinrankEq (by simp [hE]))
  obtain ⟨X, _, _, _, _, ι, hιd, hιo, hιr⟩ := Canon.exists_interiorManifold_of_equiv
    ((𝓡 1).prod (𝓡 1)) (Circle × Circle) (E' := EuclideanSpace ℝ (Fin 2))
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]))
  rw [ModelWithCorners.interior_eq_univ] at hιr
  have : CompactSpace X := (hιo.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hιr).trans (Homeomorph.Set.univ _))).symm.compactSpace
  obtain ⟨x₀, -⟩ := hιr.superset (mem_univ 1)
  have : Nonempty X := ⟨x₀⟩
  choose g hg using fun x => (hκr.superset (hi ⟨ι x, rfl⟩) : f (ι x) ∈ range κ)
  have hgf : κ ∘ g = f ∘ ι := funext hg
  have hge : IsEmbedding g :=
    (IsEmbedding.of_comp_iff hκo.isEmbedding).1 (hgf ▸ hf.isEmbedding.comp hιo.isEmbedding)
  have hgs : ContMDiff (𝓡 2) (𝓡 3) ∞ g := fun x => by
    have hx := (hκd (g x)).localInverse_contMDiffAt
    rw [hg] at hx
    refine (hx.comp x (hf.contMDiff.comp hιd.contMDiff x)).congr_of_eventuallyEq ?_
    filter_upwards [hge.continuous.continuousAt.eventually
      (hκd (g x)).localInverse_eventuallyEq_left] with y hy
    exact hy.symm.trans (congrArg (hκd (g x)).localInverse (hg y))
  have hgi : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) g x) := fun x => by
    refine Injective.of_comp (f := mfderiv (𝓡 3) I κ (g x)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp x ((hκd _).mdifferentiableAt (by simp))
      (hgs.mdifferentiableAt (by simp)), hgf, mfderiv_comp x
      (hf.contMDiff.mdifferentiableAt (by simp)) ((hιd x).mdifferentiableAt (by simp))]
    exact (NormalSurfaces.TorusIsotopy.injective_mfderiv_of_isImmersionAt
      (hf.isImmersion.isImmersionAt _)).comp
      ((hιd x).mfderivToContinuousLinearEquiv (by simp)).injective
  refine ⟨N, _, κ, range g, hκo, ?_, Canon.manifoldInterior_eq_univ_of_chartedSpace,
    TopManifold.isProperSubmanifold_range_of_isSmoothEmbedding
      (Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hgs hge.injective hgi)⟩
  rw [← range_comp, hgf, range_comp, hιr, image_univ]

/-- The torus is an orientable surface. -/
theorem isOrientableManifold_torus : Canon.IsOrientableManifold 2 (Circle × Circle) :=
  Canon.isOrientableManifold_two_of_prod_real Canon.isTopologicalManifoldWithBoundary_torus
    Canon.isOrientableManifold_torusLine

/-- A smoothly embedded torus in the interior of an orientable smooth 3-manifold is two-sided. -/
theorem isTwoSided_of_isSmoothEmbedding (hE : Module.finrank ℝ E = 3)
    (hM : Canon.IsOrientableManifold 3 M)
    (hf : Manifold.IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) I ∞ f) (hi : range f ⊆ I.interior M) :
    Canon.IsTwoSided (range f) := by
  obtain ⟨N, _, κ, S, hκ, hS, hN, hSN⟩ := exists_isProperSubmanifold hE hf hi
  let e : range f ≃ₜ S :=
    (Homeomorph.setCongr hS.symm).trans (hκ.isEmbedding.homeomorphImage S).symm
  have he : ∀ x, κ (e x) = x := fun x =>
    congrArg Subtype.val ((hκ.isEmbedding.homeomorphImage S).apply_symm_apply _)
  let φ : Circle × Circle ≃ₜ S := hf.isEmbedding.toHomeomorph.trans e
  have : Nonempty S := ⟨φ 1⟩
  have : Nonempty N := ⟨φ 1⟩
  have hflat : ∀ x ∈ S, ∃ Φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)),
      x ∈ Φ.source ∧ ∀ y ∈ Φ.source, y ∈ S ↔ Φ y 2 = 0 := fun x hx => by
    rcases hSN.2.2 x hx with ⟨Φ, hxΦ, hΦ⟩ | ⟨-, Φ, hxΦ, h0, -⟩
    · exact ⟨Φ, hxΦ, fun y hy => by
        rw [TopManifold.mem_iff_of_image_source_inter_eq Φ hΦ hy,
          TopManifold.mem_coordPlane_three_two_iff]⟩
    · exact absurd (hN ▸ mem_univ x) (show x ∈ Canon.manifoldBoundary 3 N by
        rw [Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff Φ hxΦ,
          Canon.mem_manifoldBoundary_halfSpace_iff]
        exact h0)
  obtain ⟨c, hc, hc0⟩ := Canon.isTwoSided_of_isOrientableManifold (hM.of_isOpenEmbedding hκ) hN
    (isCompact_iff_compactSpace.2 φ.compactSpace) hflat
    (isOrientableManifold_torus.of_isOpenEmbedding φ.symm.isOpenEmbedding)
  exact ⟨fun p => κ (c (e p.1, p.2)), hκ.comp (hc.comp (e.isOpenEmbedding.prodMap .id)),
    fun x => (congrArg κ (hc0 (e x))).trans (he x)⟩

/-- **Incompressible tori.** A smoothly embedded torus in the interior of an orientable smooth
3-manifold is an incompressible torus in the sense of `Canon.IsIncompressibleTorus` exactly when it
is one in the sense of `Manifold3.IsIncompressibleTorus`. -/
theorem isIncompressibleTorus_iff (hE : Module.finrank ℝ E = 3)
    (hM : Canon.IsOrientableManifold 3 M)
    (hf : Manifold.IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) I ∞ f) (hi : range f ⊆ I.interior M) :
    Canon.IsIncompressibleTorus (range f) ↔ Manifold3.IsIncompressibleTorus I (range f) := by
  refine ⟨fun h => ⟨⟨f, hf, rfl⟩, h.isPi1Injective⟩, fun h => ⟨⟨hf.isEmbedding.toHomeomorph.symm⟩,
    ?_, isTwoSided_of_isSmoothEmbedding hE hM hf hi, h.2⟩⟩
  obtain ⟨N, _, κ, S, hκ, hS, hN, -⟩ := exists_isProperSubmanifold hE hf hi
  rw [← hS]
  rintro _ ⟨y, -, rfl⟩
  have : Nonempty N := ⟨y⟩
  exact (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff (hκ.toOpenPartialHomeomorph κ)
    (mem_univ y)).1 (hN ▸ mem_univ y)

end Smooth

/-- **Topological incompressible tori made smooth.** In an orientable smooth 3-manifold with
boundary the incompressible tori in the sense of `Canon.IsIncompressibleTorus` are the subsets that
are ambient isotopic to incompressible tori in the sense of `Manifold3.IsIncompressibleTorus` that
lie in the interior. -/
theorem isIncompressibleTorus_iff_exists_ambientIsotopic {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) {S : Set M} :
    Canon.IsIncompressibleTorus S ↔ ∃ T, Knot.AmbientIsotopic S T ∧
      Manifold3.IsIncompressibleTorus (𝓡∂ 3) T ∧ T ⊆ (𝓡∂ 3).interior M := by
  constructor
  · intro h
    obtain ⟨φ⟩ := h.nonempty_homeomorph
    obtain ⟨d, hd, hdi, rfl⟩ := Manifold3.GeometricDecompositionSmoothing.exists_collar φ
      h.isTwoSided.toManifold3 isOpen_univ (subset_univ S)
    obtain ⟨k, e, hk, he, hed, her, he0⟩ :=
      Manifold3.GeometricDecompositionSmoothing.exists_isotopic_smooth_collar hd
        (hdi.trans inter_subset_right)
    have hr : range (fun x => e (x, 0)) = k '' range fun x => d (x, 0) := by
      rw [← range_comp]
      exact congrArg range (funext he0)
    refine ⟨_, Manifold3.GeometricDecompositionSmoothing.ambientIsotopic_image hk _,
      ⟨⟨fun x => e (x, 0), NormalSurfaces.TorusUniqueness.isSmoothEmbedding_level he hed, hr⟩,
        h.isPi1Injective.image k⟩, hr ▸ ?_⟩
    exact range_subset_iff.2 fun x => (hdi (her ⟨_, rfl⟩)).2
  · rintro ⟨T, hST, hT, hi⟩
    obtain ⟨k, rfl⟩ := hST.symm.exists_homeomorph
    obtain ⟨⟨f, hf, rfl⟩, -⟩ := id hT
    have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
    exact ((isIncompressibleTorus_iff (by simp)
      (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM) hf hi).2 hT).image k

/-- A boundary torus of the thickened torus is incompressible in the sense of
`Manifold3.IsIncompressibleTorus`, but not in that of `Canon.IsIncompressibleTorus`, which admits
only tori in the interior. -/
theorem isIncompressibleTorus_boundaryTorus_and_not :
    Manifold3.IsIncompressibleTorus (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1))
        {p : (Circle × Circle) × unitInterval | p.2 = 0} ∧
      ¬ Canon.IsIncompressibleTorus {p : (Circle × Circle) × unitInterval | p.2 = 0} := by
  refine ⟨⟨⟨_, Manifold.isSmoothEmbedding_prodMk_end (.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞)
    (.inl rfl), ?_⟩, ?_⟩, fun h => ?_⟩
  · ext ⟨x, t⟩
    simp [eq_comm]
  · exact Manifold3.isPi1Injective_of_retraction (fun p => (p.1, 0)) (by fun_prop) (fun _ => rfl)
      fun p hp => Prod.ext rfl (Eq.symm hp)
  · exact (Canon.mem_manifoldBoundary_torus_prod_interval_iff (1, 0)).2 (.inl rfl)
      (h.subset_interior rfl)

/-- The arc of the circle of angles between `-1` and `1` is openly embedded. -/
theorem isOpenEmbedding_arc : IsOpenEmbedding fun t : Ioo (-1 : ℝ) 1 => Circle.exp t :=
  (isLocalHomeomorph_circleExp.comp
    isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
    fun s t h => Subtype.ext <| by
      have hpi := Real.pi_gt_three
      rw [← Circle.arg_exp (x := s) (by linarith [s.2.1]) (by linarith [s.2.2]),
        ← Circle.arg_exp (x := t) (by linarith [t.2.1]) (by linarith [t.2.2])]
      exact congrArg (fun z : Circle => (z : ℂ).arg) h

/-- The creased torus of the three-torus is incompressible in the sense of
`Canon.IsIncompressibleTorus`, but not in that of `Manifold3.IsIncompressibleTorus`, which admits
only smooth tori. -/
theorem isIncompressibleTorus_creasedTorus_and_not :
    Canon.IsIncompressibleTorus Manifold3.CreasedTorus.carrier ∧
      ¬ Manifold3.IsIncompressibleTorus (((𝓡 1).prod (𝓡 1)).prod (𝓡 1))
        Manifold3.CreasedTorus.carrier := by
  let φ : Manifold3.CreasedTorus.carrier ≃ₜ Circle × Circle :=
    (Homeomorph.setCongr Manifold3.CreasedTorus.range_graph.symm).trans
      Manifold3.CreasedTorus.isEmbedding_graph.toHomeomorph.symm
  have hφ : ∀ x, (φ x, Manifold3.CreasedTorus.height (φ x)) = (x : (Circle × Circle) × Circle) :=
    fun x => congrArg Subtype.val
      (Manifold3.CreasedTorus.isEmbedding_graph.toHomeomorph.apply_symm_apply _)
  have hc := Manifold3.CreasedTorus.continuous_height
  let ψ : (Circle × Circle) × Circle ≃ₜ (Circle × Circle) × Circle :=
    { toFun := fun p => (p.1, Manifold3.CreasedTorus.height p.1 * p.2)
      invFun := fun p => (p.1, (Manifold3.CreasedTorus.height p.1)⁻¹ * p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨⟨⟨φ⟩, Canon.PuncturedTorus.manifoldInterior_threeTorus ▸ subset_univ _,
    ⟨fun p => ψ (φ p.1, Circle.exp p.2), ψ.isOpenEmbedding.comp
      (φ.isOpenEmbedding.prodMap isOpenEmbedding_arc), fun x => ?_⟩,
    Manifold3.CreasedTorus.isPi1Injective⟩,
    fun ⟨⟨_, hf, hr⟩, _⟩ => Manifold3.CreasedTorus.range_ne_of_isSmoothEmbedding hf hr⟩
  simpa [ψ] using hφ x

end Published.Links.Toroidal
