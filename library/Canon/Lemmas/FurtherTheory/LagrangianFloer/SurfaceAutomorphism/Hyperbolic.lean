/-
Automorphisms of the fundamental group of a closed surface of genus at least two.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SurfaceAutomorphism.Descent
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SurfaceAutomorphism.LocalHomeomorph
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SurfaceAutomorphism.NaturalExtension
import Canon.Lemmas.Hyperbolic.CocompactSurfaceGroup
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Canon.Lemmas.Topology.SurfaceHomogeneous
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Automorphisms of the group of a hyperbolic surface

A closed surface of genus at least two is the quotient of the upper half-plane by a cocompact
Fuchsian group.  An automorphism of the group carries the Fuchsian representation to another one,
and a homeomorphism of the projective line carries the two to each other.  The natural extension of
this homeomorphism to the upper half-plane descends to the surface, so every automorphism of the
fundamental group comes from a homeomorphism of the surface.

## Main results

* `FurtherTheory.LagrangianFloer.exists_isQuotientCoveringMap_upperHalfPlane`: the upper half-plane
  as covering of a closed surface.
* `FurtherTheory.LagrangianFloer.exists_homeomorph_map_eq_conj_of_two_le`: the homeomorphism of an
  automorphism.
-/

open FockGoncharov Function FundamentalGroup GarsideBaxter.HigherTeichmuller Hyperbolic Set Surface
open Topology
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane

noncomputable section

namespace FurtherTheory.LagrangianFloer

/-- A homomorphism to a commutative group is trivial on the relator of a closed surface. -/
private theorem map_surfaceRelator {A : Type*} [CommGroup A] {g : ℕ}
    (χ : FreeGroup (Fin g ⊕ Fin g) →* A) : χ (surfaceRelator g) = 1 := by
  rw [surfaceRelator, map_list_prod, List.map_ofFn]
  refine List.prod_eq_one fun a ha => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  simp [mul_inv_cancel_comm]

/-- The fundamental group of a closed surface determines the genus, since there are `4 ^ g`
homomorphisms to a group of order two. -/
private theorem genus_eq_of_mulEquiv {k g : ℕ} (e : surfaceGroup k ≃* surfaceGroup g) : k = g := by
  have key (n : ℕ) : Nat.card (surfaceGroup n →* Multiplicative (ZMod 2)) = 2 ^ (n + n) := by
    let F : (surfaceGroup n →* Multiplicative (ZMod 2)) ≃
        (Fin n ⊕ Fin n → Multiplicative (ZMod 2)) :=
      { toFun := fun χ i => χ (.of i)
        invFun := fun f => PresentedGroup.toGroup (f := f) fun r hr => by
          rw [mem_singleton_iff.1 hr, map_surfaceRelator]
        left_inv := fun χ => PresentedGroup.ext fun i => by simp
        right_inv := fun f => funext fun i => by simp }
    rw [Nat.card_congr F]
    simp
  have h := Nat.card_congr (MulEquiv.monoidHomCongrLeftEquiv (N := Multiplicative (ZMod 2)) e)
  rw [key, key] at h
  have := Nat.pow_right_injective le_rfl h
  omega

/-- The upper half-plane is simply connected. -/
private theorem simplyConnectedSpace_upperHalfPlane : SimplyConnectedSpace ℍ := by
  have := (convex_halfSpace_im_gt 0).contractibleSpace ⟨Complex.I, by simp⟩
  have := (UpperHalfPlane.isEmbedding_coe.toHomeomorph.trans
    (Homeomorph.setCongr UpperHalfPlane.range_coe)).contractibleSpace
  exact .ofContractible _

/-- **The upper half-plane covers every closed surface of genus at least two**, and the group of the
covering acts by a discrete faithful cocompact representation. -/
theorem exists_isQuotientCoveringMap_upperHalfPlane {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) (hg : 2 ≤ g) :
    ∃ (ρ : surfaceGroup g →* PSL(2, ℝ)) (_ : MulAction (surfaceGroup g) ℍ) (p : ℍ → S)
      (_ : ChartedSpace ℂ S), IsDiscreteFaithful ρ ∧ IsCocompactRep ρ ∧
        IsQuotientCoveringMap p (surfaceGroup g) ∧ CompactSpace S ∧ T2Space S ∧
        ∀ (c : surfaceGroup g) (M : SL(2, ℝ)) (z : ℍ), (M : PSL(2, ℝ)) = ρ c → c • z = M • z := by
  obtain ⟨ρ, hinj, hdisc, C, hC, hcov⟩ := FuchsianSurface.exists_cocompact_rep hg
  let Γ := ρ.range.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))
  have : DiscreteTopology Γ := GarsideBaxter.Fuchsian.discreteTopology_comap_mk ρ.range
  let : MulAction (surfaceGroup g) ℍ :=
    .compHom ℍ (Matrix.ProjectiveSpecialLinearGroup.toPGL.comp ρ)
  have hsmul (c : surfaceGroup g) (M : SL(2, ℝ)) (z : ℍ) (hM : (M : PSL(2, ℝ)) = ρ c) :
      c • z = M • z := by
    change Matrix.ProjectiveSpecialLinearGroup.toPGL (ρ c) • z = _
    rw [← hM]
    exact UpperHalfPlane.pglMk_smul _ z
  choose L hL using fun c => QuotientGroup.mk_surjective (ρ c)
  have hact (c : surfaceGroup g) : (fun z : ℍ => c • z) = fun z => L c • z :=
    funext fun z => hsmul c (L c) z (hL c)
  -- the action is free and properly discontinuous
  have : ContinuousConstSMul (surfaceGroup g) ℍ := ⟨fun c => hact c ▸ continuous_const_smul (L c)⟩
  have : ProperlyDiscontinuousSMul (surfaceGroup g) ℍ := ⟨fun {K K'} hK hK' => by
    refine Finite.of_injOn (f := fun c => (⟨L c, c, (hL c).symm⟩ : Γ)) (fun c hc => ?_)
      (fun a _ b _ hab => hinj ?_)
      (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK hK')
    · rw [mem_ofPred_eq, hact] at hc
      exact hc
    · rw [← hL, ← hL]
      exact congrArg (fun m : Γ => ((m : SL(2, ℝ)) : PSL(2, ℝ))) hab⟩
  have : IsCancelSMul (surfaceGroup g) ℍ := isCancelSMul_iff_eq_one_of_smul_eq.2 fun c z hz => by
    obtain ⟨n, hn, hpow⟩ := Teichmuller.exists_pow_eq_one_of_fix Γ (L c) ⟨c, (hL c).symm⟩ z
      ((hsmul c (L c) z (hL c)).symm.trans hz)
    refine eq_one_of_pow_eq_one_surfaceRelator hg hn (hinj ?_)
    rw [map_pow, map_one, ← hL, ← QuotientGroup.mk_pow, hpow, QuotientGroup.mk_one]
  -- the orbit space is a compact Riemann surface
  let Q := MulAction.orbitRel.Quotient (surfaceGroup g) ℍ
  let q : ℍ → Q := Quotient.mk _
  have hq : IsQuotientCoveringMap q (surfaceGroup g) :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hsm (c : surfaceGroup g) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω fun z : ℍ => c • z := by
    rw [hact]
    exact UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.toGL (L c)) (by simp)
  have : RiemannSurface Q :=
    { toIsManifold := MulAction.isManifold_orbitRelQuotient hsm, toT2Space := inferInstance }
  have : CompactSpace Q := by
    refine ⟨?_⟩
    convert (hC.image UpperHalfPlane.isProperMap_smul_I.continuous).image hq.continuous
    refine (eq_univ_of_forall fun y => ?_).symm
    obtain ⟨z, rfl⟩ := hq.surjective y
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z
    obtain ⟨c, M, b, hb, hM, rfl⟩ := hcov a
    refine ⟨b • UpperHalfPlane.I, ⟨b, hb, rfl⟩, ?_⟩
    rw [mul_smul, ← hsmul c M _ hM, hq.map_smul]
  have : ConnectedSpace Q := hq.surjective.connectedSpace hq.continuous
  obtain ⟨k, hk⟩ := StableMappingClass.Moduli.exists_isOfType Q
  -- it has the right fundamental group, so the right genus
  have := simplyConnectedSpace_upperHalfPlane
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_surfaceGroup hk (q UpperHalfPlane.I)
  obtain rfl := genus_eq_of_mulEquiv (e.symm.trans (hq.deckEquiv ⟨UpperHalfPlane.I, rfl⟩))
  obtain ⟨F⟩ := nonempty_homeomorph_of_isOfType hk hS
  let : ChartedSpace Q S := F.symm.toOpenPartialHomeomorph.singletonChartedSpace rfl
  refine ⟨ρ, inferInstance, F ∘ q, .comp ℂ Q S, ⟨hinj, hdisc⟩, ⟨C, hC, fun a => ?_⟩,
    hq.homeomorph_comp F, F.compactSpace, F.t2Space, hsmul⟩
  obtain ⟨c, M, b, hb, hM, rfl⟩ := hcov a
  exact ⟨c, M, hM, by rwa [inv_mul_cancel_left]⟩

/-- **Automorphisms of surface groups come from homeomorphisms.**  Every automorphism of the
fundamental group of a closed surface of genus at least two is induced, up to conjugation, by a
homeomorphism that fixes the base point. -/
theorem exists_homeomorph_map_eq_conj_of_two_le {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) (hg : 2 ≤ g) {x : S} (φ : MulAut (FundamentalGroup S x)) :
    ∃ (f : S ≃ₜ S) (hx : f x = x) (b : FundamentalGroup S x), ∀ a,
      mapOfEq (f : C(S, S)) hx a = MulAut.conj b (φ a) := by
  obtain ⟨ρ, _, p, _, hd, hc, hp, _, _, hact⟩ := exists_isQuotientCoveringMap_upperHalfPlane hS hg
  have := simplyConnectedSpace_upperHalfPlane
  obtain ⟨z₀, hz₀⟩ := hp.surjective x
  let D := hp.deckEquiv ⟨z₀, hz₀⟩
  -- the boundary map from the representation to its composite with the automorphism
  let θ : surfaceGroup g ≃* surfaceGroup g := (D.symm.trans φ).trans D
  have hr : (ρ.comp θ.toMonoidHom).range = ρ.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 θ.surjective, ← MonoidHom.range_eq_map]
  obtain ⟨C, hC, hcov⟩ := id hc
  obtain ⟨h, hh, -, hrel, -⟩ := exists_boundaryHomeomorphism hd hc (ρ₁ := ρ.comp θ.toMonoidHom)
    ⟨hd.1.comp θ.injective, hr ▸ hd.2⟩ ⟨C, hC, fun e => by
      obtain ⟨c, M, hM, he⟩ := hcov e
      exact ⟨θ.symm c, M, by simpa using hM, he⟩⟩
  -- its extension descends to the surface
  obtain ⟨E, hE, hi, hE'⟩ := exists_naturalExtension h (continuous_iff_continuousAt.2 hh)
  refine exists_homeomorph_map_eq_conj_of_semiequivariant hp ⟨z₀, hz₀⟩ (fun y => ?_) φ
    (isLocalHomeomorph_of_injOn ℂ hE fun z => ⟨univ, Filter.univ_mem, hi.injOn⟩) fun b z => ?_
  · have := hp.surjective.connectedSpace hp.continuous
    obtain ⟨k, hk, -, hky⟩ := SurfaceHomogeneous.exists_homeo_apply_eq isOpen_univ
      isPreconnected_univ (mem_univ y) (mem_univ x)
    exact ⟨k, hk, hky⟩
  · obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (ρ (D b))
    obtain ⟨N, hN⟩ := QuotientGroup.mk_surjective (ρ (D (φ b)))
    rw [hact _ M z hM, hact _ N _ hN]
    exact hE' M N (hrel (D b) M N hM (hN.trans (by simp [θ]))) z

end FurtherTheory.LagrangianFloer
