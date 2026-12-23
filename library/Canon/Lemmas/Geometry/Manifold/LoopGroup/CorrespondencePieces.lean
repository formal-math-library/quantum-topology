/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.LoopGroup.Correspondence
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceIso
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Loop group spaces in several pieces

The holonomy manifold of a Hamiltonian loop group space may have parts of several dimensions.  The
part over those of dimension `d` is where the index of the differential of the moment map is
`d - dim G`, so isomorphisms respect these parts, and two spaces are isomorphic exactly when their
holonomy manifolds are so in each dimension.

## Main results

* `LieGroup.IsHolonomyManifold.finrank_ker_mfderiv_momentMap`: the index.
* `LieGroup.HamiltonianLoopSpace.isIsomorphic_iff_forall_isIsomorphic`: the comparison.
-/

open Set Function TopologicalSpace Module
open scoped Manifold ContDiff

universe v

noncomputable section

/-- If a linear map into a product is injective with range the fibre product of a map from a
finite-dimensional space and of a surjection, the index of its second component is the difference
of the two finite dimensions. -/
theorem LinearMap.finrank_ker_add_finrank_of_fibreProduct {X E C F : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup C] [Module ℝ C] [AddCommGroup F] [Module ℝ F]
    (A : X →ₗ[ℝ] E) {H : C →ₗ[ℝ] E} (hH : Function.Surjective H) (Q : F →ₗ[ℝ] X)
    (P : F →ₗ[ℝ] C) (hinj : ∀ u, Q u = 0 → P u = 0 → u = 0)
    (hrange : ∀ v α, (∃ u, Q u = v ∧ P u = α) ↔ A v = H α) :
    finrank ℝ (LinearMap.ker P) + finrank ℝ E =
        finrank ℝ X + finrank ℝ (C ⧸ LinearMap.range P) := by
  have hcomm : ∀ u, A (Q u) = H (P u) := fun u => (hrange _ _).1 ⟨u, rfl, rfl⟩
  let f : LinearMap.ker P →ₗ[ℝ] LinearMap.ker A :=
    (Q.comp (LinearMap.ker P).subtype).codRestrict (LinearMap.ker A) fun u => by
      show A (Q u.1) = 0
      rw [hcomm, LinearMap.mem_ker.1 u.2, map_zero]
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun u hu => Subtype.ext
      (hinj u.1 (congrArg Subtype.val hu) (LinearMap.mem_ker.1 u.2)), fun v => ?_⟩
    obtain ⟨u, hu, hu'⟩ := (hrange v.1 0).2 (by rw [map_zero]; exact LinearMap.mem_ker.1 v.2)
    exact ⟨⟨u, LinearMap.mem_ker.2 hu'⟩, Subtype.ext hu⟩
  have hle : LinearMap.range P ≤ (LinearMap.range A).comap H := by
    rintro _ ⟨u, rfl⟩
    exact ⟨Q u, hcomm u⟩
  let g := (LinearMap.range P).mapQ (LinearMap.range A) H hle
  have hg : Function.Bijective g := by
    refine ⟨(injective_iff_map_eq_zero g).2 fun z => ?_, fun z => ?_⟩
    · obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ z
      intro hz
      obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 hz
      obtain ⟨u, -, hu⟩ := (hrange v α).2 hv
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨u, hu⟩
    · obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ z
      obtain ⟨α, rfl⟩ := hH w
      exact ⟨Submodule.Quotient.mk α, rfl⟩
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, (LinearEquiv.ofBijective g hg).finrank_eq]
  have h1 := A.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range A).finrank_quotient_add_finrank
  omega

namespace LieGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] [ConnectedSpace G] {s : ℝ} [Fact (1 / 2 < s)]

/-- **The index of the moment map.** The differential of a proper moment map has index the
dimension of the holonomy manifold less that of the group. -/
theorem IsHolonomyManifold.finrank_ker_mfderiv_momentMap {m : OrthogonalStructure 𝓘(ℝ, E) G}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type v} [TopologicalSpace N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [MulAction (SobolevLoop E G s) N]
    {d : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [MulAction G M]
    {σ : (x : N) → TangentSpace 𝓘(ℝ, F) x [⋀^Fin 2]→L[ℝ] ℝ} {Ψ : N → LoopConnection E s}
    {Φ : M → G} {q : N → M} (hq : IsHolonomyManifold 𝓘(ℝ, F) (𝓡 d) m σ Ψ Φ q)
    (hΨ : IsProperMap Ψ) (x : N) :
    finrank ℝ (LinearMap.ker
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) Ψ x : F →L[ℝ] LoopConnection E s).toLinearMap) +
        finrank ℝ E =
      d + finrank ℝ (LoopConnection E s ⧸ LinearMap.range
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) Ψ x : F →L[ℝ] LoopConnection E s).toLinearMap)
            := by
  have hσ := hq.isHamiltonian
  let := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
  obtain ⟨U, sec, g, hcov⟩ := SobolevLoop.exists_gaugeCover (E := E) (G := G) (s := s)
  have hV : ContMDiff (𝓘(ℝ, LoopAlgebra E s).prod 𝓘(ℝ, LoopConnection E s))
      𝓘(ℝ, LoopConnection E s) ∞
      fun x : SobolevLoop E G s × LoopConnection E s => x.1 • x.2 :=
    SobolevLoop.contMDiff_uncurry_gaugeAction
  have hQ := Manifold.isGaugeQuotient_of_submersion
    (Ω := SobolevLoop.basedSubgroup E G s) (hol := fun a => loopHolonomy a 1)
    hσ.contMDiffSMul.contMDiff_smul hσ.contMDiff_momentMap hΨ
    (fun u _ z => hσ.momentMap_smul u z) hq.contMDiff hq.surjective hq.surjective_mfderiv
    hq.eq_iff hq.momentMap_eq
  let Q : F →L[ℝ] EuclideanSpace ℝ (Fin d) := mfderiv 𝓘(ℝ, F) (𝓡 d) q x
  let P : F →L[ℝ] LoopConnection E s := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) Ψ x
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] E := mfderiv (𝓡 d) 𝓘(ℝ, E) Φ (q x)
  let B : LoopConnection E s →L[ℝ] E := mfderiv 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E)
    (fun a : LoopConnection E s => (loopHolonomy a 1 : G)) (Ψ x)
  let T : F →L[ℝ] EuclideanSpace ℝ (Fin d) × LoopConnection E s :=
    mfderiv 𝓘(ℝ, F) ((𝓡 d).prod 𝓘(ℝ, LoopConnection E s)) (fun w : N => (q w, Ψ w)) x
  have hT : ∀ u, T u = (Q u, P u) := fun u =>
    DFunLike.congr_fun (mfderiv_prodMk ((hq.contMDiff x).mdifferentiableAt (by simp))
      ((hσ.contMDiff_momentMap x).mdifferentiableAt (by simp))) u
  have hinj : Injective T := hQ.injective_mfderiv_prodMap hcov hq.contMDiff hq.surjective_mfderiv x
  have hrange := hQ.range_mfderiv_prodMap hcov hq.contMDiff hq.surjective_mfderiv hV x
  have key : ∀ v α, (∃ u, Q u = v ∧ P u = α) ↔ A v = B α := fun v α => by
    refine Iff.trans ⟨fun ⟨u, hu, hu'⟩ => ⟨u, (hT u).trans (Prod.ext hu hu')⟩,
      fun ⟨u, hu⟩ => ⟨u, congrArg Prod.fst ((hT u).symm.trans hu),
        congrArg Prod.snd ((hT u).symm.trans hu)⟩⟩
      (((SetLike.ext_iff.1 hrange) ((v, α) :
        EuclideanSpace ℝ (Fin d) × LoopConnection E s)).trans sub_eq_zero)
  have h := A.toLinearMap.finrank_ker_add_finrank_of_fibreProduct
    (H := B.toLinearMap) (hcov.surjective_mfderiv_hol hV (Ψ x)) Q.toLinearMap P.toLinearMap
    (fun u hu hu' => hinj ((hT u).trans ((Prod.ext hu hu' : (Q u, P u) =
        0).trans (map_zero T).symm)))
    key
  rwa [finrank_euclideanSpace_fin] at h

namespace HamiltonianLoopSpace

variable {m : OrthogonalStructure 𝓘(ℝ, E) G}

omit [ConnectedSpace G] in
/-- The moment map of an invariant open and closed part of a space with proper moment map is
proper. -/
theorem isProperMap_restrict (N : HamiltonianLoopSpace.{v} m s) (hN : IsProperMap N.momentMap)
    {V : ℕ → Opens N.carrier} (hd : Pairwise (Function.onFun Disjoint V)) (hc : (⨆ d, V d) = ⊤)
    (d : ℕ) : IsProperMap fun x : V d => N.momentMap x := by
  have hclosed : IsClosed (V d : Set N.carrier) := by
    refine isOpen_compl_iff.1 ?_
    rw [show (V d : Set N.carrier)ᶜ = ⋃ e ∈ {e | e ≠ d}, (V e : Set N.carrier) from ?_]
    · exact isOpen_biUnion fun e _ => (V e).2
    ext x
    simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion₂, Set.mem_ofPred_eq]
    refine ⟨fun hx => ?_, fun ⟨e, he, hxe⟩ hx => (hd he).le_bot ⟨hxe, hx⟩⟩
    obtain ⟨e, hxe⟩ := Opens.mem_iSup.1 (hc ▸ Opens.mem_top x : x ∈ ⨆ d, V d)
    exact ⟨e, fun he => hx (he ▸ hxe), hxe⟩
  exact hN.comp hclosed.isClosedEmbedding_subtypeVal.isProperMap

variable {N N' : HamiltonianLoopSpace.{v} m s} {M M' : (d : ℕ) → QuasiHamiltonianSpace.{v} m d}
  {V : ℕ → Opens N.carrier} {V' : ℕ → Opens N'.carrier}
  {hV : ∀ (d : ℕ) (γ : SobolevLoop E G s), ∀ x ∈ V d, γ • x ∈ V d}
  {hV' : ∀ (d : ℕ) (γ : SobolevLoop E G s), ∀ x ∈ V' d, γ • x ∈ V' d}
  {q : ∀ d, (N.restrict (V d) (hV d)).carrier → (M d).carrier}
  {q' : ∀ d, (N'.restrict (V' d) (hV' d)).carrier → (M' d).carrier}

/-- An isomorphism carries each part to the part of the same dimension. -/
theorem mem_of_diffeomorph (hN : IsProperMap N.momentMap) (hN' : IsProperMap N'.momentMap)
    (hd : Pairwise (Function.onFun Disjoint V)) (hc : (⨆ d, V d) = ⊤)
    (hd' : Pairwise (Function.onFun Disjoint V')) (hc' : (⨆ d, V' d) = ⊤)
    (hq : ∀ d, (M d).IsHolonomyManifoldOf (N.restrict (V d) (hV d)) (q d))
    (hq' : ∀ d, (M' d).IsHolonomyManifoldOf (N'.restrict (V' d) (hV' d)) (q' d))
    (e : N.carrier ≃ₘ⟮𝓘(ℝ, N.Model), 𝓘(ℝ, N'.Model)⟯ N'.carrier)
    (he : ∀ x, N'.momentMap (e x) = N.momentMap x) {d : ℕ} {x : N.carrier} (hx : x ∈ V d) :
    e x ∈ V' d := by
  obtain ⟨d', hx'⟩ := Opens.mem_iSup.1 (hc' ▸ Opens.mem_top (e x) : e x ∈ ⨆ d, V' d)
  suffices d = d' by subst this; exact hx'
  let P : N.Model →L[ℝ] LoopConnection E s :=
    mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x
  let P' : N'.Model →L[ℝ] LoopConnection E s :=
    mfderiv 𝓘(ℝ, N'.Model) 𝓘(ℝ, LoopConnection E s) N'.momentMap (e x)
  have hval : ∀ (K : HamiltonianLoopSpace.{v} m s) (U : Opens K.carrier) (y : U),
      (mfderiv 𝓘(ℝ, K.Model) 𝓘(ℝ, LoopConnection E s) (fun z : U => K.momentMap z) y :
        K.Model →L[ℝ] LoopConnection E s) =
        mfderiv 𝓘(ℝ, K.Model) 𝓘(ℝ, LoopConnection E s) K.momentMap (y : K.carrier) := by
    intro K U y
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, K.Model)) y
      ((K.isHamiltonian.contMDiff_momentMap (y : K.carrier)).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) y).mdifferentiableAt (by simp))
    rw [Manifold.mfderiv_opens_subtype_val] at h1
    exact h1
  have h1 := (hq d).1.finrank_ker_mfderiv_momentMap (N.isProperMap_restrict hN hd hc d) ⟨x, hx⟩
  have h2 := (hq' d').1.finrank_ker_mfderiv_momentMap (N'.isProperMap_restrict hN' hd' hc' d')
    ⟨e x, hx'⟩
  have h1' : finrank ℝ (LinearMap.ker P.toLinearMap) + finrank ℝ E =
      d + finrank ℝ (LoopConnection E s ⧸ LinearMap.range P.toLinearMap) := by
    rw [show P = _ from (hval N (V d) ⟨x, hx⟩).symm]
    exact h1
  have h2' : finrank ℝ (LinearMap.ker P'.toLinearMap) + finrank ℝ E =
      d' + finrank ℝ (LoopConnection E s ⧸ LinearMap.range P'.toLinearMap) := by
    rw [show P' = _ from (hval N' (V' d') ⟨e x, hx'⟩).symm]
    exact h2
  let D : N.Model →L[ℝ] N'.Model := mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N'.Model) e x
  let D' : N'.Model →L[ℝ] N.Model := mfderiv 𝓘(ℝ, N'.Model) 𝓘(ℝ, N.Model) e.symm (e x)
  have hd₁ := (e.contMDiff x).mdifferentiableAt (n := ∞) (by simp)
  have hd₂ := (e.symm.contMDiff (e x)).mdifferentiableAt (n := ∞) (by simp)
  have hl : ∀ u, D' (D u) = u := fun u => by
    have h := mfderiv_comp_apply x hd₂ hd₁ u
    rw [show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply, mfderiv_id] at h
    exact h.symm
  have hr : ∀ u, D (D' u) = u := fun u => by
    have h := mfderiv_comp_apply_of_eq (g := e) (f := e.symm) (e x) hd₁ hd₂
      (e.symm_apply_apply x) u
    rw [show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, mfderiv_id] at h
    exact h.symm
  have hPD : ∀ u, P' (D u) = P u := fun u => by
    have h := mfderiv_comp_apply x
      ((N'.isHamiltonian.contMDiff_momentMap (e x)).mdifferentiableAt (by simp)) hd₁ u
    rw [show N'.momentMap ∘ ⇑e = N.momentMap from funext he] at h
    exact h.symm
  let L : N.Model ≃ₗ[ℝ] N'.Model :=
    { D.toLinearMap with invFun := D', left_inv := hl, right_inv := hr }
  have hcomp : P.toLinearMap = P'.toLinearMap.comp L.toLinearMap :=
    LinearMap.ext fun u => (hPD u).symm
  rw [hcomp, LinearMap.range_comp_of_range_eq_top _ L.range, LinearMap.ker_comp,
    (Submodule.comap_equiv_eq_map_symm L _ ▸
      (L.symm.submoduleMap (LinearMap.ker P'.toLinearMap)).finrank_eq.symm :
      finrank ℝ ((LinearMap.ker P'.toLinearMap).comap L.toLinearMap) =
        finrank ℝ (LinearMap.ker P'.toLinearMap))] at h1'
  omega

/-- **Isomorphisms of spaces in several pieces.** Two loop group spaces with proper moment maps
are isomorphic if and only if their holonomy manifolds are isomorphic in each dimension. -/
theorem isIsomorphic_iff_forall_isIsomorphic (hN : IsProperMap N.momentMap)
    (hN' : IsProperMap N'.momentMap)
    (hd : Pairwise (Function.onFun Disjoint V)) (hc : (⨆ d, V d) = ⊤)
    (hd' : Pairwise (Function.onFun Disjoint V')) (hc' : (⨆ d, V' d) = ⊤)
    (hq : ∀ d, (M d).IsHolonomyManifoldOf (N.restrict (V d) (hV d)) (q d))
    (hq' : ∀ d, (M' d).IsHolonomyManifoldOf (N'.restrict (V' d) (hV' d)) (q' d)) :
    N.IsIsomorphic N' ↔ ∀ d, (M d).IsIsomorphic (M' d) := by
  have hiff : ∀ d, (N.restrict (V d) (hV d)).IsIsomorphic (N'.restrict (V' d) (hV' d)) ↔
      (M d).IsIsomorphic (M' d) := fun d =>
    IsHolonomyManifold.exists_diffeomorph_iff m (N.isProperMap_restrict hN hd hc d)
      (N'.isProperMap_restrict hN' hd' hc' d) (hq d).1 (hq d).2 (hq' d).1 (hq' d).2
  refine Iff.trans ?_ (forall_congr' hiff)
  have hval : ∀ {K : HamiltonianLoopSpace.{v} m s} {U : Opens K.carrier},
      MDifferentiable 𝓘(ℝ, K.Model) 𝓘(ℝ, K.Model) (Subtype.val : U → K.carrier) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
  constructor
  · rintro ⟨e, hs, hf, hΨ⟩ d
    have hsymm : ∀ y, N.momentMap (e.symm y) = N'.momentMap y := fun y => by
      rw [← hΨ, e.apply_symm_apply]
    let f : V d ≃ₘ⟮𝓘(ℝ, N.Model), 𝓘(ℝ, N'.Model)⟯ V' d :=
      { toFun := fun x => ⟨e x, mem_of_diffeomorph hN hN' hd hc hd' hc' hq hq' e hΨ x.2⟩
        invFun := fun y =>
          ⟨e.symm y, mem_of_diffeomorph hN' hN hd' hc' hd hc hq' hq e.symm hsymm y.2⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply _)
        contMDiff_toFun := fun x => (ContMDiffAt.subtypeVal_comp_iff _ _ _).1
          ((e.contMDiff _).comp x (contMDiff_subtype_val x))
        contMDiff_invFun := fun y => (ContMDiffAt.subtypeVal_comp_iff _ _ _).1
          ((e.symm.contMDiff _).comp y (contMDiff_subtype_val y)) }
    refine ⟨f, fun γ x => Subtype.ext (hs γ x.1), ?_, fun x => hΨ x.1⟩
    show Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, N'.Model) f
      (Manifold.pullback 𝓘(ℝ, N'.Model) 𝓘(ℝ, N'.Model) Subtype.val N'.form) =
      Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) Subtype.val N.form
    rw [← Manifold.pullback_comp_form hval (f.mdifferentiable (by simp)),
      show (Subtype.val : V' d → N'.carrier) ∘ ⇑f = ⇑e ∘ Subtype.val from rfl,
      Manifold.pullback_comp_form (e.mdifferentiable (by simp)) hval, hf]
  · intro h
    choose f₀ hs hf hΨ using h
    let f : ∀ d, V d ≃ₘ⟮𝓘(ℝ, N.Model), 𝓘(ℝ, N'.Model)⟯ V' d := f₀
    choose i hi using fun x : N.carrier =>
      Opens.mem_iSup.1 (hc ▸ Opens.mem_top x : x ∈ ⨆ d, V d)
    choose i' hi' using fun y : N'.carrier =>
      Opens.mem_iSup.1 (hc' ▸ Opens.mem_top y : y ∈ ⨆ d, V' d)
    let fwd : N.carrier → N'.carrier := fun x => ((f (i x) ⟨x, hi x⟩).1 : N'.carrier)
    let bwd : N'.carrier → N.carrier := fun y => (((f (i' y)).symm ⟨y, hi' y⟩).1 : N.carrier)
    have hto' : ∀ x d (hx : x ∈ V d), fwd x = (f d ⟨x, hx⟩).1 := fun x d hx => by
      obtain rfl : i x = d := hd.eq fun h => h.le_bot ⟨hi x, hx⟩
      rfl
    have hto : ∀ d (x : V d), fwd x = (f d x).1 := fun d x => hto' x.1 d x.2
    have hfrom' : ∀ y d (hy : y ∈ V' d), bwd y = ((f d).symm ⟨y, hy⟩).1 := fun y d hy => by
      obtain rfl : i' y = d := hd'.eq fun h => h.le_bot ⟨hi' y, hy⟩
      rfl
    have hfrom : ∀ d (y : V' d), bwd y = ((f d).symm y).1 := fun d y => hfrom' y.1 d y.2
    let e : N.carrier ≃ₘ⟮𝓘(ℝ, N.Model), 𝓘(ℝ, N'.Model)⟯ N'.carrier :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun x => (hfrom _ (f (i x) ⟨x, hi x⟩)).trans
          (congrArg Subtype.val ((f (i x)).symm_apply_apply _))
        right_inv := fun y => (hto _ ((f (i' y)).symm ⟨y, hi' y⟩)).trans
          (congrArg Subtype.val ((f (i' y)).apply_symm_apply _))
        contMDiff_toFun := fun x => (contMDiffAt_subtype_iff (x := (⟨x, hi x⟩ : V (i x)))).1
          (((contMDiff_subtype_val _).comp _ ((f (i x)).contMDiff ⟨x, hi x⟩)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z => hto (i x) z))
        contMDiff_invFun := fun y => (contMDiffAt_subtype_iff (x := (⟨y, hi' y⟩ : V' (i' y)))).1
          (((contMDiff_subtype_val _).comp _
            ((f (i' y)).symm.contMDiff ⟨y, hi' y⟩)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z => hfrom (i' y) z)) }
    refine ⟨e, fun γ x => ?_, ?_, fun x => hΨ (i x) ⟨x, hi x⟩⟩
    · exact (hto _ ⟨γ • x, hV (i x) γ x (hi x)⟩).trans
        (congrArg Subtype.val (hs (i x) γ ⟨x, hi x⟩))
    funext x
    have h1 : Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) (Subtype.val : V (i x) → N.carrier)
        (Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, N'.Model) e N'.form) =
        Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) Subtype.val N.form := by
      rw [← Manifold.pullback_comp_form (e.mdifferentiable (by simp)) hval,
        show ⇑e ∘ (Subtype.val : V (i x) → N.carrier) = Subtype.val ∘ ⇑(f (i x)) from
          funext fun z => hto (i x) z]
      exact (Manifold.pullback_comp_form hval ((f (i x)).mdifferentiable (by simp)) _).trans
        (hf (i x))
    ext w
    have h2 := congrArg (fun (β : N.Model [⋀^Fin 2]→L[ℝ] ℝ) => β w) (congrFun h1 ⟨x, hi x⟩)
    have key : ∀ β : (z : N.carrier) → TangentSpace 𝓘(ℝ, N.Model) z [⋀^Fin 2]→L[ℝ] ℝ,
        Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) (Subtype.val : V (i x) → N.carrier) β
          ⟨x, hi x⟩ w = β x w := fun β =>
      (Manifold.pullback_apply _ _ _ _).trans (congrArg (β x) (funext fun k => by
        rw [Manifold.mfderiv_opens_subtype_val]
        rfl))
    exact (key _).symm.trans (h2.trans (key _))

end HamiltonianLoopSpace

end LieGroup
