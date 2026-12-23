/-
Intersection numbers with coefficients in a system of rank one.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.CupOne
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.DualCocycle
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# Intersection numbers with coefficients in a system of rank one

On an open set of a closed oriented four-manifold, the classes of degree two with coefficients in a
system of rank one have intersection numbers with those for the inverse system: a class is the cap
product of the fundamental cycle with a supported class, which is evaluated on the other class.

## Main definitions

* `HandleCalculus.Gompf.twistedForm`: the intersection numbers.

## Main results

* `HandleCalculus.Gompf.twistedForm_cap`: the numbers of a cap class.
* `HandleCalculus.Gompf.twistedForm_symm`: symmetry.
* `HandleCalculus.Gompf.twistedForm_eq_zero`: classes that come from the end of the open set.
* `HandleCalculus.Gompf.twistedForm_mapRing`: mapping the coefficients to another ring.
* `HandleCalculus.Gompf.twistedForm_push`: open sets common to two manifolds.
-/

open Canon Canon.EdgeTwist Finsupp Set
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M M' : ClosedFour} {R R' : Type} [CommRing R] [CommRing R'] {U : Set M.carrier}
  {U' : Set M'.carrier} {θ η : EdgeTwist U R}

/-- The fundamental chain is a cycle modulo the empty set. -/
theorem boundary_fundamentalChain_mem (M : ClosedFour) (R : Type) [CommRing R] :
    (EdgeTwist.trivial M.carrier R).boundary 3 (fundamentalChain M R) ∈ twistedWithin R ∅ 3 :=
  boundary_fundamentalChain M R ▸ zero_mem _

/-- Capping supported classes of an open set with the fundamental chain. -/
def capEquiv (θ : EdgeTwist U R) (hU : IsOpen U) : θ.SupportedCohomology 2 ≃ₗ[R]
    θ.PairHomology univ (Subtype.val ⁻¹' (∅ : Set M.carrier)) 2 :=
  LinearEquiv.ofBijective _ (θ.capHomology_bijective hU (boundary_fundamentalChain_mem M R)
    (isAcyclicOn_capTheory_fundamentalChain M hU θ _) (show 2 + 2 = 3 + 1 from rfl))

/-- The **intersection numbers** of the classes of an open set of a closed oriented four-manifold
with coefficients in a system of rank one and in its inverse. -/
def twistedForm (hU : IsOpen U) (h : η = θ.inv) :
    θ.Homology univ 2 →ₗ[R] η.Homology univ 2 →ₗ[R] R :=
  h ▸ (θ.supportedEval 2 ∘ₗ (capEquiv θ hU).symm.toLinearMap ∘ₗ
    relInclusion (fun _ => le_rfl) (fun _ => bot_le) 2)

/-- The intersection numbers of a cap class are the values of the supported class. -/
theorem twistedForm_cap (hU : IsOpen U) {a : θ.SupportedCohomology 2} {x : θ.Homology univ 2}
    (hx : relInclusion (fun _ => le_rfl) (fun _ => bot_le) 2 x = θ.capHomology hU
      (boundary_fundamentalChain_mem M R) (show 2 + 2 = 3 + 1 from rfl) a)
    (y : θ.inv.Homology univ 2) : twistedForm hU rfl x y = θ.supportedEval 2 a y := by
  have h : (capEquiv θ hU).symm (relInclusion (fun _ => le_rfl) (fun _ => bot_le) 2 x) = a :=
    (capEquiv θ hU).symm_apply_eq.2 hx
  exact congrArg (fun b => θ.supportedEval 2 b y) h

variable {K : Set U} {φ : SingularSimplex U 2 → R} {ν : TwistedChains U R 4}
  {x : θ.Homology univ 2}

/-- The intersection numbers of a class are the values of its dual cocycles. -/
theorem twistedForm_eq_cocycleEval (hU : IsOpen U) (h : η = θ.inv) (hK : IsCompact K)
    (hx : IsDual θ (fundamentalChain M R) K φ ν x) (hφ : η.coboundary 2 φ = 0)
    (y : η.Homology univ 2) : twistedForm hU h x y = η.cocycleEval 2 ⟨φ, hφ⟩ y := by
  subst h
  exact twistedForm_cap hU (hx.capHomology_mk hU (hK.image continuous_subtype_val).isClosed
    (boundary_fundamentalChain M R) _).symm y

/-- Every class has a dual cocycle. -/
theorem exists_isDual_fundamentalChain (hU : IsOpen U) (x : θ.Homology univ 2) :
    ∃ K φ ν, IsCompact K ∧ IsDual θ (fundamentalChain M R) K φ ν x :=
  exists_isDual hU (boundary_fundamentalChain M R)
    (isAcyclicOn_capTheory_fundamentalChain M hU θ (boundary_fundamentalChain_mem M R)) x

/-- **Symmetry** of the intersection numbers. -/
theorem twistedForm_symm (hU : IsOpen U) (h : η = θ.inv) (h' : θ = η.inv) (x : θ.Homology univ 2)
    (y : η.Homology univ 2) : twistedForm hU h x y = twistedForm hU h' y x := by
  obtain ⟨K, φ, ν₁, hK, hx⟩ := exists_isDual_fundamentalChain hU x
  obtain ⟨L, ψ, ν₂, hL, hy⟩ := exists_isDual_fundamentalChain hU y
  have hμ := boundary_fundamentalChain M R
  obtain ⟨ν, hν⟩ := exists_agreesOn hU hμ ((hK.union hL).image continuous_subtype_val).isClosed
  have hνK := IsRelNull.mono (image_mono subset_union_left) hν
  replace hx := hx.change hU (hK.image continuous_subtype_val).isClosed hμ hνK
  replace hy := hy.change hU (hL.image continuous_subtype_val).isClosed hμ
    (IsRelNull.mono (image_mono subset_union_right) hν)
  have hφ : η.coboundary 2 φ = 0 := h ▸ hx.coboundary_eq_zero
  have hψ : θ.coboundary 2 ψ = 0 := by rw [h']; exact hy.coboundary_eq_zero
  rw [twistedForm_eq_cocycleEval hU h hK hx hφ, twistedForm_eq_cocycleEval hU h' hL hy hψ]
  obtain ⟨_, rfl⟩ := hx.exists_relClass_eq
  obtain ⟨_, rfl⟩ := hy.exists_relClass_eq
  subst h
  exact (linearCombination_cap_comm θ hφ hψ hx.apply_eq_zero (AgreesOn.boundary_mem hνK hμ)).symm

/-- The intersection numbers with a class that comes from the complement of every compact set
vanish. -/
theorem twistedForm_eq_zero (hU : IsOpen U) (h : η = θ.inv) (x : θ.Homology univ 2)
    {y : η.Homology univ 2} (hy : ∀ K : Set U, IsCompact K → ∃ z ∈ twistedWithin R Kᶜ 2,
      ∃ hz, relClass η.boundary (twistedWithin R univ) (fun _ => ⊥) 2 ⟨z, hz⟩ = y) :
    twistedForm hU h x y = 0 := by
  obtain ⟨K, φ, ν, hK, hx⟩ := exists_isDual_fundamentalChain hU x
  rw [twistedForm_eq_cocycleEval hU h hK hx (h ▸ hx.coboundary_eq_zero)]
  obtain ⟨z, hzK, hz, rfl⟩ := hy K hK
  exact Finset.sum_eq_zero fun σ hσ => by simp [hx.apply_eq_zero σ (hzK hσ)]

/-- The intersection numbers when the coefficients are mapped to another ring. -/
theorem twistedForm_mapRing (hU : IsOpen U) (h : η = θ.inv) (ψ : R →+* R')
    (h' : η.mapRing ψ = (θ.mapRing ψ).inv) (x : θ.Homology univ 2) (y : η.Homology univ 2) :
    twistedForm hU h' (mapRingHomology θ ψ 2 x) (mapRingHomology η ψ 2 y) =
      ψ (twistedForm hU h x y) := by
  obtain ⟨K, φ, ν, hK, hx⟩ := exists_isDual_fundamentalChain hU x
  have hx' := hx.mapRing ψ
  rw [mapCoeffs_fundamentalChain] at hx'
  rw [twistedForm_eq_cocycleEval hU h hK hx (h ▸ hx.coboundary_eq_zero),
    twistedForm_eq_cocycleEval hU h' hK hx' (h' ▸ hx'.coboundary_eq_zero)]
  obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective y
  change linearCombination R' (ψ ∘ φ) (mapCoeffs ψ 2 z) = ψ (linearCombination R φ z)
  rw [linearCombination_apply, linearCombination_apply, map_finsuppSum]
  refine (Finsupp.sum_mapRange_index (hf := map_zero ψ) fun _ => by simp).trans ?_
  exact Finset.sum_congr rfl fun σ _ => (map_mul ψ _ _).symm

/-- **Intersection numbers in a common open set.**  An injective map between open sets of two closed
four-manifolds that is a positive local diffeomorphism keeps the intersection numbers. -/
theorem twistedForm_push (hU : IsOpen U) (hU' : IsOpen U') {f : C(U, U')}
    (hf : Function.Injective f) {g : M.carrier → M'.carrier} (hg : ∀ u, (f u : M'.carrier) = g u)
    (hd : ∀ u ∈ U, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g u)
    (ho : ∀ u ∈ U, M.orientation.PreservesAt M'.orientation g u) {θ η : EdgeTwist U' R}
    (h : η = θ.inv) (h' : η.comap f = (θ.comap f).inv) (x : (θ.comap f).Homology univ 2)
    (y : (η.comap f).Homology univ 2) :
    twistedForm hU' h (pushHomology θ f 2 x) (pushHomology η f 2 y) = twistedForm hU h' x y := by
  let V : TopologicalSpace.Opens M.carrier := ⟨U, hU⟩
  let F : C(V, M'.carrier) := (subtypeInclusion U').comp f
  have hF : Topology.IsOpenEmbedding F := by
    refine .of_continuous_injective_isOpenMap F.continuous (Subtype.val_injective.comp hf)
      (IsOpenMap.of_nhds_le fun u => ?_)
    rw [show (F : V → M'.carrier) = g ∘ Subtype.val from funext hg, ← Filter.map_map]
    exact ((congrArg _ (V.2.isOpenEmbedding_subtypeVal.map_nhds_eq u)).trans
      (IsLocalDiffeomorphAt.map_nhds_eq' (hd u u.2))).ge
  have hval : ∀ u : V, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : V → M.carrier) u := fun u =>
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hdg : ∀ u : V, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) g u := fun u =>
    (hd u u.2).mdifferentiableAt (by simp)
  have hFg : (F : V → M'.carrier) = g ∘ Subtype.val := funext hg
  obtain ⟨K, φ, ν₀, hK, hx⟩ := exists_isDual_fundamentalChain hU x
  obtain ⟨ν, h1, h2⟩ := exists_isRelNull_fundamentalChain R hF
    (fun u => hFg ▸ (hdg u).comp u (hval u))
    (fun u => hFg ▸ Manifold.Orientation.PreservesAt.comp (ho u u.2)
      (M.orientation.restrictOpens_preserves V u) (hdg u) (hval u)) hK
  have h3 : AgreesOn (fundamentalChain M' R) (f '' K) (pushTwisted R f 4 ν) := by
    have e : pushTwisted R (subtypeInclusion U') 4 (pushTwisted R f 4 ν) = pushTwisted R F 4 ν :=
      (Finsupp.mapDomain_comp (v := ν) (f := fun σ : SingularSimplex U 4 => f.comp σ)
        (g := fun σ : SingularSimplex U' 4 => (subtypeInclusion U').comp σ)).symm
    rw [AgreesOn, image_image, e]
    exact h2
  replace hx := hx.change hU (hK.image continuous_subtype_val).isClosed
    (boundary_fundamentalChain M R) h1
  obtain ⟨ψ, hψφ, hψ⟩ := hx.push (.of_comp _ hU'.isOpenEmbedding_subtypeVal hF)
    (hK.image f.continuous).isClosed h3
  obtain rfl : (fun σ => ψ (f.comp σ)) = φ := funext hψφ
  rw [twistedForm_eq_cocycleEval hU h' hK hx (h' ▸ hx.coboundary_eq_zero),
    twistedForm_eq_cocycleEval hU' h (hK.image f.continuous) hψ (h ▸ hψ.coboundary_eq_zero)]
  exact cocycleEval_pushHomology η f _ _ y

end HandleCalculus.Gompf
