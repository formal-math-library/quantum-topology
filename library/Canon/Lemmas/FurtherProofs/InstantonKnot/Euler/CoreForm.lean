/-
Surgeries which lower the first Betti number.
-/
import Canon.Lemmas.Manifold.CircleLattice.ExactCombination
import Canon.Lemmas.Manifold.WindingHomUniverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Attach
import Canon.Lemmas.SingularHomology.CoverSquare
import Canon.Lemmas.SingularHomology.CoverSquareIso
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.SingularHomology.OpenSquare
import Canon.Lemmas.SingularHomology.TwoPieces
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-!
# Surgeries which lower the first Betti number

If an open part of a space is replaced by another one and the first Betti number drops, then some
class of the part has infinite order.  So if a surgery lowers the first Betti number of a closed
three-manifold, there is a closed one-form which is not exact on the core of the solid torus.

## Main results

* `FurtherProofs.InstantonKnot.finrank_integralH1_le`: the first Betti number does not drop if the
  classes of the part have finite order.
* `FurtherProofs.InstantonKnot.exists_notMem_exactForms_core`: the one-form.
-/

open scoped Manifold ContDiff
open Set Manifold Module SingularHomology AlgebraicTopology CategoryTheory Function

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A bound of the rank of a module `H` which is carried by `G` and by `K`, where the part of `K` is
torsion: a map from `G` to `H'` whose kernel goes to the part of `K`. -/
theorem finrank_le_of_ker_torsion {R G H H' K : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    [AddCommGroup H'] [Module R H'] [AddCommGroup K] [Module R K] [Module.Finite R H']
    (i : G →ₗ[R] H) (j : G →ₗ[R] H') {k : K →ₗ[R] H}
    (hk : LinearMap.range k ≤ Submodule.torsion R H)
    (hi : ∀ y, ∃ u z, i u - k z = y) (hj : ∀ u, j u = 0 → ∃ z, k z = i u) :
    finrank R H ≤ finrank R H' := by
  have h1 : LinearMap.ker j ≤ LinearMap.ker ((LinearMap.range k).mkQ ∘ₗ i) := fun u hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (hj u hu)
  have h2 : Surjective
      ((LinearMap.ker j).liftQ _ h1 ∘ₗ j.quotKerEquivRange.symm.toLinearMap) := fun y => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨u, z, rfl⟩ := hi y
    refine ⟨j.quotKerEquivRange (Submodule.Quotient.mk u), ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact (Submodule.Quotient.eq _).2 ⟨z, by simp⟩
  rw [finrank, ← rank_quotient_eq_of_le_torsion hk]
  exact (LinearMap.finrank_le_finrank_of_surjective h2).trans (Submodule.finrank_le _)

/-- **The first Betti number** does not drop if an open part `B` of a space is replaced, whose
classes have finite order. -/
theorem finrank_integralH1_le {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [Module.Finite ℤ (integralH1 X')] (e : OpenPartialHomeomorph X X') {B : Set X} (hB : IsOpen B)
    (hcov : e.source ∪ B = univ) (hQ : IsPathConnected (e.source ∩ B)) (hcl : IsClosed (e '' Bᶜ))
    (hfin : ∀ z, IsOfFinAddOrder
      (integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) z)) :
    finrank ℤ (integralH1 X) ≤ finrank ℤ (integralH1 X') := by
  let Zc : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let v (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have h : IsCoverSquare (e.source ∩ B) e.source B univ := ⟨e.open_source, hB, rfl, hcov⟩
  refine finrank_le_of_ker_torsion (integralH1.map (v e.source))
    (integralH1.map ⟨fun x => e x, e.continuousOn.domRestrict⟩) (k := integralH1.map (v B))
    ?_ (fun y => ?_) fun u hu => ?_
  · rintro _ ⟨z, rfl⟩
    obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (hfin z)
    refine (Submodule.mem_torsion_iff _).2 ⟨⟨n, mem_nonZeroDivisors_of_ne_zero (by omega)⟩, ?_⟩
    exact (Nat.cast_smul_eq_nsmul ℤ n _).trans hz
  · obtain ⟨x, rfl⟩ := (univHomologyEquiv Zc 1).surjective y
    have := isPathConnected_iff_pathConnectedSpace.1 hQ
    have h1 : h.bd Zc 0 x = 0 := by
      refine (ConcreteCategory.bijective_of_isIso
        ((TopCat.of ↥(e.source ∩ B)).singularHomology₀ε Zc)).1 ?_
      rw [← singularHomology₀ε_subspaceHomologyIncl Zc h.subset_left, h.incl_left_bd, map_zero,
        map_zero]
    obtain ⟨a, b, rfl⟩ := (h.bd_eq_zero_iff Zc 0 x).1 h1
    refine ⟨a, b, ?_⟩
    rw [map_sub, univHomologyEquiv_incl, univHomologyEquiv_incl]
    rfl
  · let e₀ : C(e.source, e.target) := e.toHomeomorphSourceTarget
    let e₁ : C(e.target, e.source) := e.toHomeomorphSourceTarget.symm
    have h' : IsCoverSquare (e.target ∩ (e '' Bᶜ)ᶜ) e.target (e '' Bᶜ)ᶜ univ := by
      refine ⟨e.open_target, hcl.isOpen_compl, rfl, eq_univ_of_forall fun y => ?_⟩
      refine or_iff_not_imp_right.2 fun hy => ?_
      obtain ⟨x, hx, rfl⟩ := not_not.1 hy
      exact e.map_source ((hcov.ge (mem_univ x)).resolve_right hx)
    have h1 : subspaceHomologyIncl Zc h'.left_subset 1 (integralH1.map e₀ u) = 0 := by
      refine (univHomologyEquiv Zc 1).injective ?_
      rw [univHomologyEquiv_incl, map_zero]
      exact (integralH1.map_comp_apply _ e₀ u).symm.trans hu
    obtain ⟨z, hz, -⟩ := (h'.incl_eq_incl_iff Zc 1 _ 0).1 (h1.trans (map_zero _).symm)
    have h2 (y : ↥(e.target ∩ (e '' Bᶜ)ᶜ)) : e.symm y ∈ B := by
      by_contra hy
      exact y.2.2 ⟨_, hy, e.right_inv y.2.1⟩
    let c : C(↥(e.target ∩ (e '' Bᶜ)ᶜ), B) := ⟨fun y => ⟨e.symm y, h2 y⟩,
      (e.continuousOn_symm.mono inter_subset_left).domRestrict.subtype_mk _⟩
    refine ⟨integralH1.map c z, ?_⟩
    have h3 : u = integralH1.map e₁ (integralH1.map e₀ u) := by
      rw [← integralH1.map_comp_apply, show e₁.comp e₀ = ContinuousMap.id _ from
        ContinuousMap.ext e.toHomeomorphSourceTarget.symm_apply_apply, integralH1.map_id]
      rfl
    rw [h3, ← hz, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply]
    exact integralH1.map_comp_apply ((v e.source).comp e₁)
      (restrictPair (ContinuousMap.id X') h'.subset_left) z

/-- **A surgery which lowers the first Betti number**: there is a closed one-form which is not exact
on the core of the solid torus. -/
theorem exists_notMem_exactForms_core {Y Y' : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [T2Space Y] [CompactSpace Y]
    [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    [T2Space Y'] [CompactSpace Y']
    {τ : Circle × ℂ → Y} (hτ : IsTube τ)
    {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞} (hs : ψ.source = (range fun a => τ (a, 0))ᶜ)
    (hb : finrank ℤ (integralH1 Y') < finrank ℤ (integralH1 Y)) :
    ∃ α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm (𝓡 3) α ∧
      Manifold.extDeriv (𝓡 3) α = 0 ∧
        pullback (𝓡 1) (𝓡 3) (fun a => τ (a, 0)) α ∉ exactForms (𝓡 1) Circle 1 := by
  have hτo := hτ.isLocalDiffeomorph.isOpen_range
  have hτc := hτ.isLocalDiffeomorph.contMDiff.continuous
  have hsm (q : Circle × ℂ) : τ q ∈ ψ.source ↔ q.2 ≠ 0 := by
    rw [hs]
    refine not_congr ⟨fun ⟨a, ha⟩ => (congrArg Prod.snd (hτ.injective ha)).symm, fun hq => ?_⟩
    exact ⟨q.1, by rw [← hq]⟩
  have hcov : ψ.source ∪ range τ = univ := eq_univ_of_forall fun y => by
    rw [hs]
    exact (em (y ∈ range fun a => τ (a, 0))).elim (fun ⟨a, ha⟩ => Or.inr ⟨_, ha⟩) Or.inl
  have := finite_homology_one_of_compact (𝓡 3) (M := Y')
  obtain ⟨z, hz⟩ : ∃ z, ¬ IsOfFinAddOrder
      (integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ : C(range τ, Y)) z) := by
    by_contra! h
    refine hb.not_ge (finrank_integralH1_le ψ.toOpenPartialHomeomorph hτo hcov ?_ ?_ h)
    · have := isPathConnected_iff_pathConnectedSpace.1
        (isPathConnected_compl_singleton_of_one_lt_rank (E := ℂ) (by simp) 0)
      convert isPathConnected_range (f := fun p : Circle × ({0}ᶜ : Set ℂ) => τ (p.1, p.2))
        (hτc.comp (by fun_prop)) using 1
      ext y
      constructor
      · rintro ⟨hy, q, rfl⟩
        exact ⟨(q.1, ⟨q.2, (hsm q).1 hy⟩), rfl⟩
      · rintro ⟨p, rfl⟩
        exact ⟨(hsm _).2 p.2.2, mem_range_self _⟩
    · refine (hτo.isClosed_compl.isCompact.image_of_continuousOn
        (ψ.contMDiffOn_toFun.continuousOn.mono fun y hy => ?_)).isClosed
      exact (hcov.ge (mem_univ y)).resolve_right hy
  obtain ⟨F, α, hF, hα, hne⟩ := exists_isWindingHom_apply_ne_zero (𝓡 3) hz
  obtain ⟨h1, h2⟩ := CircleLattice.smooth_closed_angularForm hF hα.2.1
  refine ⟨_, h1, h2, fun he => hne ?_⟩
  obtain ⟨f, hf, hfd⟩ := (mem_exactForms_one_iff _).1 he
  have hk : ContMDiff (𝓡 1) (𝓡 3) ∞ fun a : Circle => τ (a, 0) :=
    hτ.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  let k : C(Circle, Y) := ⟨fun a => τ (a, 0), hk.continuous⟩
  let g : Circle × ℂ ≃ₜ range τ :=
    (hτ.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
      hτ.injective).isEmbedding.toHomeomorph
  let r : C(range τ, Circle) := ⟨fun y => (g.symm y).1, by fun_prop⟩
  have h3 : (⟨Subtype.val, continuous_subtype_val⟩ : C(range τ, Y)).Homotopic (k.comp r) := by
    refine ⟨⟨⟨fun p => τ ((g.symm p.2).1, (1 - (p.1 : ℝ)) • (g.symm p.2).2),
      hτc.comp (by fun_prop)⟩, fun y => ?_, fun y => ?_⟩⟩
    · simp only [ContinuousMap.coe_mk, Icc.coe_zero, sub_zero, one_smul]
      exact congrArg Subtype.val (g.apply_symm_apply y)
    · simp [k, r]
  rw [integralH1.map_eq_of_homotopic h3, integralH1.map_comp_apply]
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have h4 := CircleLattice.sum_mul_eq_zero_of_exact (I := 𝓡 1) (ι := Unit) (fun _ => 1)
    (fun _ => hF.comp hk) (fun _ => hα.comp_continuousMap k) hf (fun a v => ?_)
    (integralH1.map r z)
  · rw [Fintype.sum_unique, one_mul, Int.cast_eq_zero] at h4
    exact h4
  · rw [← hfd, Fintype.sum_unique, one_mul, pullback_apply]
    unfold angularForm
    rw [mfderiv_comp a (hF.mdifferentiableAt (by simp)) (hk.mdifferentiableAt (by simp))]
    rfl

end FurtherProofs.InstantonKnot
