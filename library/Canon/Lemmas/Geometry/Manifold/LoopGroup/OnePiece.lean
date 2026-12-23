/-
Isomorphisms of loop group spaces of several models that have one piece.
-/
import Canon.Geometry.Manifold.LoopGroup.LoopManifold

/-!
# Isomorphisms of loop group spaces with one piece

A Hamiltonian loop group space of several models is given by pieces, and its isomorphisms are
described by local representatives between the pieces.  When each of two spaces has only one
nonempty piece, so that they are Banach manifolds with one model each, an isomorphism is an
equivariant diffeomorphism of these manifolds that carries the two-form and the moment map of one
to those of the other.

## Main results

* `LieGroup.HamiltonianLoopManifold.isIsomorphic_iff_exists_diffeomorph`
-/

open Filter Function
open scoped Manifold ContDiff Topology

universe v

noncomputable section

namespace LieGroup.HamiltonianLoopManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [Fact (1 / 2 < s)] {m : OrthogonalStructure 𝓘(ℝ, E) G}
  {N N' : HamiltonianLoopManifold.{v} m s} {i j : ℕ}

/-- Every point lies in the one nonempty piece. -/
theorem surjective_mk (hN : ∀ k ≠ i, IsEmpty (N.part k).carrier) :
    Surjective fun x : (N.part i).carrier => (⟨i, x⟩ : N.carrier) := by
  rintro ⟨k, x⟩
  obtain rfl | hk := eq_or_ne k i
  · exact ⟨x, rfl⟩
  · exact (hN k hk).elim x

/-- A map of the manifolds that pulls back the two-forms, read on the one nonempty piece. -/
theorem PullsBackForm.contMDiff_and_pullback_eq {u : N.carrier → N'.carrier}
    (hu : N.PullsBackForm N' u) {f : (N.part i).carrier → (N'.part j).carrier}
    (hf : ∀ x, u ⟨i, x⟩ = ⟨j, f x⟩) :
    ContMDiff 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part j).Model) ∞ f ∧
      Manifold.pullback 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part j).Model) f (N'.part j).form =
        (N.part i).form := by
  have key : ∀ x, ContMDiffAt 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part j).Model) ∞ f x ∧
      Manifold.pullback 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part j).Model) f (N'.part j).form x =
        (N.part i).form x := fun x => by
    obtain ⟨w, hw, hs, hω⟩ := hu i x
    have hj : (u ⟨i, x⟩).1 = j := congrArg Sigma.fst (hf x)
    generalize (u ⟨i, x⟩).1 = k at w hw hs hω hj
    subst hj
    have hev : f =ᶠ[𝓝 x] w := hw.mono fun z hz =>
      sigma_mk_injective (β := fun i => (N'.part i).carrier) ((hf z).symm.trans hz)
    refine ⟨hs.congr_of_eventuallyEq hev, ?_⟩
    rw [← hω]
    ext a
    rw [Manifold.pullback_apply, Manifold.pullback_apply, hev.mfderiv_eq, hev.eq_of_nhds]
  exact ⟨fun x => (key x).1, funext fun x => (key x).2⟩

/-- **Isomorphisms of Banach manifolds with one model.**  Two loop group spaces of several models
with one nonempty piece each are isomorphic exactly when an equivariant diffeomorphism of these
pieces carries the two-form and the moment map of one to those of the other. -/
theorem isIsomorphic_iff_exists_diffeomorph (hN : ∀ k ≠ i, IsEmpty (N.part k).carrier)
    (hN' : ∀ k ≠ j, IsEmpty (N'.part k).carrier) :
    N.IsIsomorphic N' ↔
      ∃ d : (N.part i).carrier ≃ₘ⟮𝓘(ℝ, (N.part i).Model), 𝓘(ℝ, (N'.part j).Model)⟯
          (N'.part j).carrier,
        (∀ (γ : SobolevLoop E G s) (x : (N.part i).carrier), d (γ • x) = γ • d x) ∧
          Manifold.pullback 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part j).Model) d (N'.part j).form =
              (N.part i).form ∧
            ∀ x, (N'.part j).momentMap (d x) = (N.part i).momentMap x := by
  have inj := sigma_mk_injective (β := fun i => (N.part i).carrier) (i := i)
  have inj' := sigma_mk_injective (β := fun i => (N'.part i).carrier) (i := j)
  constructor
  · rintro ⟨e, hs, hm, h₁, h₂⟩
    choose f hf using fun x => surjective_mk hN' (e ⟨i, x⟩)
    choose g hg using fun y => surjective_mk hN (e.symm ⟨j, y⟩)
    have k₁ := h₁.contMDiff_and_pullback_eq fun x => (hf x).symm
    have k₂ := h₂.contMDiff_and_pullback_eq fun y => (hg y).symm
    refine ⟨⟨⟨f, g, fun x => inj ?_, fun y => inj' ?_⟩, k₁.1, k₂.1⟩, fun γ x => inj' ?_, k₁.2,
      fun x => ?_⟩
    · exact (hg (f x)).trans (e.symm_apply_eq.2 (hf x))
    · exact (hf (g y)).trans (e.symm_apply_eq.1 (hg y).symm).symm
    · refine (hf (γ • x)).trans ((hs γ ⟨i, x⟩).trans ?_)
      rw [← hf x]
      rfl
    · exact (congrArg N'.momentMap (hf x)).trans (hm ⟨i, x⟩)
  · rintro ⟨d, hs, hω, hm⟩
    have hd : Manifold.pullback 𝓘(ℝ, (N'.part j).Model) 𝓘(ℝ, (N.part i).Model) d.symm
        (N.part i).form = (N'.part j).form := by
      rw [← hω, ← Manifold.pullback_comp_form (d.contMDiff.mdifferentiable (by simp))
        (d.symm.contMDiff.mdifferentiable (by simp)),
        show d ∘ d.symm = id from funext d.apply_symm_apply]
      ext y v
      rw [Manifold.pullback_apply, mfderiv_id]
      rfl
    let φ : (N.part i).carrier ≃ₜ N.carrier :=
      (Equiv.ofBijective _ ⟨inj, surjective_mk hN⟩).toHomeomorphOfIsInducing
        Topology.IsOpenEmbedding.sigmaMk.isInducing
    let φ' : (N'.part j).carrier ≃ₜ N'.carrier :=
      (Equiv.ofBijective _ ⟨inj', surjective_mk hN'⟩).toHomeomorphOfIsInducing
        Topology.IsOpenEmbedding.sigmaMk.isInducing
    have hφ : ∀ x, φ.symm ⟨i, x⟩ = x := fun x => φ.symm_apply_apply x
    have hφ' : ∀ y, φ'.symm ⟨j, y⟩ = y := fun y => φ'.symm_apply_apply y
    refine ⟨φ.symm.trans (d.toHomeomorph.trans φ'), fun γ z => ?_, fun z => ?_, fun k x => ?_,
      fun k y => ?_⟩
    · obtain ⟨x, rfl⟩ := φ.surjective z
      change φ' (d (φ.symm ⟨i, γ • x⟩)) = γ • φ' (d (φ.symm ⟨i, x⟩))
      rw [hφ, hφ, hs]
      rfl
    · obtain ⟨x, rfl⟩ := φ.surjective z
      exact (congrArg (fun y => N'.momentMap (φ' (d y))) (hφ x)).trans (hm x)
    · obtain rfl : k = i := by_contra fun hk => (hN k hk).elim x
      exact ⟨d, .of_forall fun z => congrArg (fun z => φ' (d z)) (hφ z), d.contMDiff x,
        congrFun hω x⟩
    · obtain rfl : k = j := by_contra fun hk => (hN' k hk).elim y
      exact ⟨d.symm, .of_forall fun z => congrArg (fun z => φ (d.symm z)) (hφ' z),
        d.symm.contMDiff y, congrFun hd y⟩

end LieGroup.HamiltonianLoopManifold

end
