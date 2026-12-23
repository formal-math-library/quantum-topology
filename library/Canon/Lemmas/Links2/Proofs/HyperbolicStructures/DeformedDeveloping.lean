/-
The developing maps of the deformed holonomies are those of official developing pairs.
-/
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.DevelopingPair
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.DeformationFamily

/-!
# Developing maps of deformed holonomies

A family `ρ u` of deformations of the holonomy of a complete hyperbolic 3-manifold comes in the
proofs with explicit maps `Canon.DeformedEnd.developing … u` of hyperbolic space into itself.  For
parameters near zero these are the developing maps `dev` of official developing pairs
`Hyperbolic.DevelopingPair` on the manifold whose holonomy `hol` is `ρ u`.  Both sides are compared
in the coordinates of the second model of hyperbolic space, as in `toOther`.

## Main results

* `Published2.Links.HyperbolicStructures.exists_developingPair_iff`: the parameters for which this
  holds.
* `Published2.Links.HyperbolicStructures.eventually_exists_developingPair`: it holds near zero.
-/

open Set Topology Filter Canon Canon.DeformedEnd Canon.UpperHalfSpace3
open Canon.LatticeCusp Canon.CoreCover Canon.EquivariantForm
open Hyperbolic (CompleteStructure DevelopingPair otherGroup)
open scoped MatrixGroups ContDiff

noncomputable section

namespace Published2.Links.HyperbolicStructures

section

variable {ι V : Type*} [Fintype ι] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ} {χ : Γ × V → Space → ℝ}
  {c : V → UpperHalfSpace3} {r : ℝ} {U : Set (ι → ℂ)}
  {ρ : (ι → ℂ) → Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {b : (ι → ℂ) → Γ × V → SL(2, ℂ)} {k : (ι → ℂ) → ι → SL(2, ℂ)} {T : (ι → ℂ) → ι → ℂ}

/-- For small parameters the developing map of the proofs is a local homeomorphism. -/
theorem eventually_isLocalHomeomorph_developing (hD : IsCuspData Γ g h m l τ)
    (hS : IsHolonomyFamily g m l τ U ρ b k T) (hχ : IsPartition g h c r χ) :
    ∀ᶠ u in 𝓝 0, IsLocalHomeomorph (developing g h τ χ ρ b k T u) := by
  set D := developing g h τ χ ρ b k T
  set f : (ι → ℂ) × Space → Space := fun z => (D z.1 (euclideanChart.symm z.2)).toEuclidean
  have hU : U ∈ 𝓝 (0 : ι → ℂ) := hS.isOpen.mem_nhds hS.zero_mem
  have hopen : IsOpen (U ×ˢ upperHalf) :=
    hS.isOpen.prod (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous)
  have hf : ContDiffOn ℝ 1 f (U ×ˢ upperHalf) := contDiffOn_developing hD hS hχ
  have hf0 : ∀ v ∈ upperHalf, f (0, v) = v := fun v hv => by
    change (D 0 _).toEuclidean = v
    rw [show D 0 = id from developing_zero hD hS hχ, id_eq]
    exact euclideanChart.right_inv
      (by simpa [euclideanChart, range_toEuclidean, upperHalf] using hv)
  -- the map has a chart at every point, for all parameters near zero and all points near this one
  let P : (ι → ℂ) → UpperHalfSpace3 → Prop := fun u q =>
    ∃ e : OpenPartialHomeomorph UpperHalfSpace3 UpperHalfSpace3,
      q ∈ e.source ∧ EqOn (D u) e e.source
  have hnear : ∀ p, ∀ᶠ z in 𝓝 ((0 : ι → ℂ), p), P z.1 z.2 := by
    intro p
    have hp : ((0 : ι → ℂ), p.toEuclidean) ∈ U ×ˢ upperHalf := ⟨hS.zero_mem, p.height_pos⟩
    set G : (ι → ℂ) × Space → Space →L[ℝ] Space := fun z =>
      (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ (ι → ℂ) Space)
    have hG : ∀ z ∈ U ×ˢ upperHalf, HasStrictFDerivAt (fun v => f (z.1, v)) (G z) z.2 :=
      fun z hz => ((hf.contDiffAt (hopen.mem_nhds hz)).hasStrictFDerivAt one_ne_zero).comp z.2
        ((hasStrictFDerivAt_const z.1 z.2).prodMk (hasStrictFDerivAt_id z.2))
    have hGp : G (0, p.toEuclidean) = ContinuousLinearMap.id ℝ Space := by
      refine ((hG _ hp).hasFDerivAt.congr_of_eventuallyEq ?_).unique (hasFDerivAt_id _)
      filter_upwards [(isOpen_lt continuous_const
        (EuclideanSpace.proj (2 : Fin 3)).continuous).mem_nhds p.height_pos] with v hv
      exact (hf0 v hv).symm
    have hGc : ContinuousAt G (0, p.toEuclidean) :=
      ((hf.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_comp continuousOn_const).continuousAt
        (hopen.mem_nhds hp)
    have hinv : ∀ᶠ z in 𝓝 ((0 : ι → ℂ), p.toEuclidean), z ∈ U ×ˢ upperHalf ∧
        G z ∈ range ((↑) : (Space ≃L[ℝ] Space) → Space →L[ℝ] Space) :=
      (eventually_mem_set.2 (hopen.mem_nhds hp)).and (hGc.eventually_mem
        (ContinuousLinearEquiv.isOpen.mem_nhds ⟨ContinuousLinearEquiv.refl ℝ Space, hGp.symm⟩))
    have hcont : Continuous fun z : (ι → ℂ) × UpperHalfSpace3 => (z.1, z.2.toEuclidean) :=
      continuous_fst.prodMk (continuous_toEuclidean.comp continuous_snd)
    filter_upwards [hcont.continuousAt.eventually hinv] with z hz
    obtain ⟨hzU, E, hE⟩ := hz
    have h1 := hG _ hzU
    rw [← hE] at h1
    refine ⟨(euclideanChart.trans (h1.toOpenPartialHomeomorph _)).trans euclideanChart.symm,
      ⟨⟨by simp [euclideanChart], h1.mem_toOpenPartialHomeomorph_source⟩, ?_⟩, fun q hq => ?_⟩
    · change f (z.1, z.2.toEuclidean) ∈ euclideanChart.target
      simp only [f, euclideanChart_symm_toEuclidean]
      exact euclideanChart.map_source (by simp [euclideanChart])
    · change D z.1 q = euclideanChart.symm (f (z.1, q.toEuclidean))
      simp only [f, euclideanChart_symm_toEuclidean]
  obtain ⟨K, hK, hKcov⟩ := exists_isCompact_double hD
  have hT : ∀ᶠ u in 𝓝 0, ∀ i, (T u i).im ≠ 0 := eventually_all.2 fun i =>
    (Complex.continuous_im.continuousAt.comp
      ((hS.contDiffOn_modulus i).continuousOn.continuousAt hU)).eventually_ne
        (by simpa [hS.modulus_zero] using hD.tau_im_ne_zero i)
  filter_upwards [hK.eventually_forall_of_forall_eventually (P := P) fun p _ => hnear p, hU, hT]
    with u h1 hu him
  refine IsLocalHomeomorph.mk _ fun p => ?_
  obtain ⟨γ, hγ⟩ := hKcov p
  obtain ⟨e, he, hee⟩ : P u (γ • p) := by
    rcases hγ with hγ | ⟨i, hi⟩
    · exact h1 _ hγ
    · obtain ⟨e, he, hee⟩ := (((Homeomorph.smul (k u i)).isLocalHomeomorph.comp
        (isLocalHomeomorph_endModel (hD.tau_im_ne_zero i) (him i) (u i))).comp
        (Homeomorph.smul (g i)⁻¹).isLocalHomeomorph) (γ • p)
      refine ⟨e.restrOpen {q | 2 * h i < ((g i)⁻¹ • q).height}
        (isOpen_lt continuous_const (continuous_height.comp (continuous_const_smul _))),
        ⟨he, hi⟩, fun q hq => ?_⟩
      have h2 := developing_eq (χ := χ) hD hS hu hq.2
      rw [smul_inv_smul] at h2
      exact h2.trans (congrFun hee q)
  refine ⟨((γ.1.toHomeomorph).toOpenPartialHomeomorph.trans e).transHomeomorph
    (ρ u γ).symm.toHomeomorph, ⟨trivial, he⟩, fun q hq => ?_⟩
  change D u q = (ρ u γ).symm (e (γ • q))
  rw [← hee (show γ • q ∈ e.source from hq.2),
    show D u (γ • q) = ρ u γ (D u q) from developing_smul hD hS hχ hu γ q,
    IsometryEquiv.symm_apply_apply]

end

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {ι V : Type*} [Fintype ι]
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {m l : ι → otherGroup S.Γ} {τ : ι → ℂ}
  {χ : otherGroup S.Γ × V → Space → ℝ} {c : V → UpperHalfSpace3} {r : ℝ} {U : Set (ι → ℂ)}
  {ρ : (ι → ℂ) → otherGroup S.Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {b : (ι → ℂ) → otherGroup S.Γ × V → SL(2, ℂ)} {k : (ι → ℂ) → ι → SL(2, ℂ)}
  {T : (ι → ℂ) → ι → ℂ} {u : ι → ℂ}

/-- The map of the proofs is the developing map of an official developing pair with the deformed
holonomy exactly when it is a local homeomorphism. -/
theorem exists_developingPair_iff (hD : IsCuspData (otherGroup S.Γ) g h m l τ)
    (hS : IsHolonomyFamily g m l τ U ρ b k T) (hχ : IsPartition g h c r χ) (hu : u ∈ U) :
    (∃ P : DevelopingPair S.homeomorph,
      (toOther S P).developingMap = developing g h τ χ ρ b k T u ∧ (toOther S P).holonomy = ρ u) ↔
      IsLocalHomeomorph (developing g h τ χ ρ b k T u) := by
  constructor
  · rintro ⟨P, hP, -⟩
    exact hP ▸ (toOther S P).isLocalHomeomorph
  · intro hloc
    let Q : Canon.HyperbolicDevelopingPair (otherGroup S.Γ) :=
      { developingMap := developing g h τ χ ρ b k T u
        holonomy := ρ u
        isUniformizingGroup := S.isUniformizingGroup.congr S.otherHomeomorph
        isLocalHomeomorph := hloc
        map_smul := developing_smul hD hS hχ hu }
    have hQ : toOther S ((developingPairEquiv S).symm Q).1 = Q :=
      (developingPairEquiv S).apply_symm_apply Q
    exact ⟨((developingPairEquiv S).symm Q).1, by rw [hQ], by rw [hQ]⟩

/-- **Developing maps of deformed holonomies**: for all parameters near zero the map of the proofs
is the developing map of an official developing pair whose holonomy is the deformed one. -/
theorem eventually_exists_developingPair (hD : IsCuspData (otherGroup S.Γ) g h m l τ)
    (hS : IsHolonomyFamily g m l τ U ρ b k T) (hχ : IsPartition g h c r χ) :
    ∀ᶠ u in 𝓝 0, ∃ P : DevelopingPair S.homeomorph,
      (toOther S P).developingMap = developing g h τ χ ρ b k T u ∧
        (toOther S P).holonomy = ρ u := by
  filter_upwards [eventually_isLocalHomeomorph_developing hD hS hχ,
    hS.isOpen.mem_nhds hS.zero_mem] with u h1 hu
  exact (exists_developingPair_iff S hD hS hχ hu).2 h1

end Published2.Links.HyperbolicStructures
