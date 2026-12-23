/-
Duality on the kernel of a map of degree one.
-/
import Canon.Lemmas.HandleCalculus.Gompf.KernelForm.Perfect
import Canon.Lemmas.HandleCalculus.Gompf.KernelForm.Umkehr

/-!
# Duality on the kernel of a map of degree one

Let `f : X → Y` be a continuous map to a compact Hausdorff space, `W` an open subset of `Y` with a
twist, and `μ` a chain of `X` such that capping with the image of `μ` is a duality on `W`.  Every
functional on the kernel of `f` in the twisted homology of the part of `X` over `W` is then the
pairing with an element of the kernel for the inverse twist, if the germs of twisted cochains at the
ends of the two open sets agree.

## Main results

* `HandleCalculus.Gompf.exists_rightInverse_pushHomology`: the map in twisted homology is onto.
* `HandleCalculus.Gompf.exists_pushHomology_eq_zero`: duality on the kernel.
-/

open Canon Canon.EdgeTwist Set Finsupp

noncomputable section

namespace HandleCalculus.Gompf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R]
  {n k j : ℕ}

/-- The homology of a space as that modulo the empty set. -/
def homologyEquivPair (θ : EdgeTwist X R) {S : Set X} (hS : S = ∅) (k : ℕ) :
    θ.Homology univ k ≃ₗ[R] θ.PairHomology univ S k :=
  LinearEquiv.ofBijective (relInclusion (fun _ => le_rfl) (fun _ => bot_le) k) <|
    relInclusion_bijective _ _ (fun _ _ => θ.boundary_mem_within)
      (fun _ _ => θ.boundary_mem_within) (fun _ => le_sup_left) (fun k c hc => by
        refine (Submodule.mem_bot R).2 (support_eq_empty.1 (Finset.eq_empty_of_forall_notMem
          fun σ hσ => ?_))
        have h := hc.2 hσ (mem_range_self (simplexVertex 0))
        rwa [hS] at h) k

variable [CompactSpace Y] [T2Space Y] {f : C(X, Y)} {W : Set Y} {B : Set X} {B' : Set Y}
  {μ : TwistedChains X R (n + 1)} (θ : EdgeTwist W R) (hW : IsOpen W) (hB : MapsTo f B B')
  (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n)
include hW

section Duality

variable (hac : (θ.capTheory _ hW (boundary_pushTwisted_mem hB hμ)).IsAcyclicOn univ)
include hac

/-- Where capping with the image of a chain is a duality, the pull-back of supported classes is
injective. -/
theorem pullSupported_injective (h : k + j = n + 1) : Function.Injective (pullSupported θ f k) :=
  fun a b hab => (θ.capHomology_bijective hW _ hac h).1 <| by
    rw [← pushPair_capHomology θ hW hB hμ h a, hab, pushPair_capHomology θ hW hB hμ h b]

/-- Where capping with the image of a chain is a duality, the map in twisted homology has a right
inverse, by capping classes that are pulled back. -/
theorem exists_rightInverse_pushHomology (hWB : Disjoint W B') (h : k + j = n + 1) :
    ∃ (t : θ.Homology univ j →ₗ[R] θ.SupportedCohomology k)
      (s : θ.Homology univ j →ₗ[R] (θ.comap (f.restrictPreimage W)).Homology univ j),
      (∀ b, pushHomology θ (f.restrictPreimage W) j (s b) = b) ∧
        ∀ b, relInclusion (fun _ => le_rfl) (fun _ => bot_le) j (s b) =
          (θ.comap (f.restrictPreimage W)).capHomology (hW.preimage f.continuous) hμ h
            (pullSupported θ f k (t b)) := by
  have hY : (Subtype.val ⁻¹' B' : Set W) = ∅ := eq_empty_of_forall_notMem fun y hy =>
    disjoint_left.1 hWB y.2 hy
  have hX : (Subtype.val ⁻¹' B : Set (f ⁻¹' W)) = ∅ := eq_empty_of_forall_notMem fun x hx =>
    disjoint_left.1 hWB x.2 (hB hx)
  let eX := homologyEquivPair (θ.comap (f.restrictPreimage W)) hX j
  let eY := homologyEquivPair θ hY j
  let c := LinearEquiv.ofBijective _ (θ.capHomology_bijective hW _ hac h)
  let t : θ.Homology univ j →ₗ[R] θ.SupportedCohomology k := c.symm.toLinearMap ∘ₗ eY.toLinearMap
  let s := eX.symm.toLinearMap ∘ₗ (θ.comap (f.restrictPreimage W)).capHomology
    (hW.preimage f.continuous) hμ h ∘ₗ pullSupported θ f k ∘ₗ t
  have hs : ∀ b, eX (s b) = (θ.comap (f.restrictPreimage W)).capHomology
      (hW.preimage f.continuous) hμ h (pullSupported θ f k (t b)) := fun b =>
    eX.apply_symm_apply _
  refine ⟨t, s, fun b => eY.injective ?_, hs⟩
  have hpush : ∀ x, eY (pushHomology θ (f.restrictPreimage W) j x) = pushPair θ
      (f.restrictPreimage W) (mapsTo_univ _ univ) (mapsTo_restrictPreimage hB) j (eX x) := by
    intro x
    obtain ⟨z, rfl⟩ := relClass_surjective x
    rfl
  rw [hpush, hs, pushPair_capHomology θ hW hB hμ h]
  exact c.apply_symm_apply _

/-- A cocycle on the part over the open set, whose germ at the end comes from the open set, has the
same values on the kernel as a supported class. -/
theorem exists_supportedEval_eq_on_ker (h : k + 2 + j = n + 1)
    {φ : SingularSimplex (f ⁻¹' W) (k + 1) → R}
    (hφ : φ ∈ LinearMap.ker ((θ.inv.comap (f.restrictPreimage W)).coboundary (k + 1)))
    {ψ : SingularSimplex W (k + 1) → R} (hψ : θ.inv.coboundary (k + 1) ψ ∈
      locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ (k + 2))
    {ξ : SingularSimplex (f ⁻¹' W) k → R}
    (hξ : φ - (fun σ => ψ ((f.restrictPreimage W).comp σ)) -
      (θ.inv.comap (f.restrictPreimage W)).coboundary k ξ ∈
        locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ (f ⁻¹' W)ᶜ (k + 1)) :
    ∃ a : (θ.comap (f.restrictPreimage W)).SupportedCohomology (k + 1),
      ∀ y ∈ LinearMap.ker (pushHomology θ.inv (f.restrictPreimage W) (k + 1)),
        (θ.comap (f.restrictPreimage W)).supportedEval (k + 1) a y =
          (θ.inv.comap (f.restrictPreimage W)).cocycleEval (k + 1) ⟨φ, hφ⟩ y := by
  have hc : θ.inv.coboundary (k + 1) ψ ∈ θ.supportedCocycles (k + 2) :=
    ⟨hψ, LinearMap.mem_ker.2 (θ.inv.coboundary_coboundary ψ)⟩
  have hcomap : (θ.inv.comap (f.restrictPreimage W)).coboundary (k + 1)
      (fun σ => ψ ((f.restrictPreimage W).comp σ)) =
        fun σ => θ.inv.coboundary (k + 1) ψ ((f.restrictPreimage W).comp σ) :=
    θ.inv.coboundary_comap _ ψ
  have hz : (Submodule.Quotient.mk ⟨_, hc⟩ : θ.SupportedCohomology (k + 2)) = 0 := by
    refine pullSupported_injective θ hW hB hμ hac h (Eq.trans ?_ (map_zero _).symm)
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨_, neg_mem hξ, ?_⟩
    change (θ.inv.comap (f.restrictPreimage W)).coboundary (k + 1) _ = _
    rw [map_neg, map_sub, map_sub, coboundary_coboundary, hcomap, LinearMap.mem_ker.1 hφ, zero_sub,
      sub_zero, neg_neg]
    rfl
  obtain ⟨ω, hω, hωψ⟩ : θ.inv.coboundary (k + 1) ψ ∈ θ.supportedCoboundaries (k + 2) :=
    (Submodule.Quotient.mk_eq_zero ((θ.supportedCoboundaries _).submoduleOf _)).1 hz
  have hw : θ.inv.coboundary (k + 1) (ψ - ω) = 0 := by rw [map_sub, hωψ, sub_self]
  have hw' : (θ.inv.comap (f.restrictPreimage W)).coboundary (k + 1)
      (fun σ => (ψ - ω) ((f.restrictPreimage W).comp σ)) = 0 :=
    (θ.inv.coboundary_comap _ _).trans (funext fun σ => congrFun hw _)
  let v : LinearMap.ker ((θ.inv.comap (f.restrictPreimage W)).coboundary (k + 1)) :=
    ⟨φ, hφ⟩ - ⟨_, hw'⟩ - ⟨(θ.inv.comap (f.restrictPreimage W)).coboundary k ξ,
      coboundary_coboundary _ _⟩
  have hv : v.1 ∈ locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ (f ⁻¹' W)ᶜ (k + 1) := by
    convert add_mem hξ (comp_restrictPreimage_mem_locallyZero f hω) using 1
    funext σ
    simp [v]
    ring
  refine ⟨Submodule.Quotient.mk ⟨v.1, hv, v.2⟩, fun y hy => ?_⟩
  change (θ.inv.comap (f.restrictPreimage W)).cocycleEval (k + 1) v y = _
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    ← cocycleEval_pushHomology θ.inv _ hw hw', LinearMap.mem_ker.1 hy, map_zero, sub_zero]
  obtain ⟨z, rfl⟩ := relClass_surjective y
  exact sub_eq_self.2
    ((θ.inv.comap (f.restrictPreimage W)).linearCombination_coboundary_eq_zero ξ z.2)

end Duality

/-- **Duality on the kernel.**  Let capping with the image of a chain, whose boundary does not meet
the open set, be a duality for all twists, and let the germ of every cocycle at the end of the part
over the open set come from the open set.  Then every functional on the kernel of the map in twisted
homology is the evaluation of a supported class, whose cap product with the chain lies in the kernel
for the inverse twist. -/
theorem exists_pushHomology_eq_zero [IsDomain R] [IsPrincipalIdealRing R] (hWB : Disjoint W B')
    (hac : ∀ η : EdgeTwist W R,
      (η.capTheory _ hW (boundary_pushTwisted_mem hB hμ)).IsAcyclicOn univ)
    (h : k + 1 + (j + 1) = n + 1)
    (hends : ∀ φ, (θ.inv.comap (f.restrictPreimage W)).coboundary (k + 1) φ = 0 →
      ∃ ψ, θ.inv.coboundary (k + 1) ψ ∈
        locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ (k + 2) ∧
      ∃ ξ, φ - (fun σ => ψ ((f.restrictPreimage W).comp σ)) -
        (θ.inv.comap (f.restrictPreimage W)).coboundary k ξ ∈
        locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ (f ⁻¹' W)ᶜ (k + 1))
    (g : LinearMap.ker (pushHomology θ.inv (f.restrictPreimage W) (k + 1)) →ₗ[R] R) :
    ∃ (a : (θ.comap (f.restrictPreimage W)).SupportedCohomology (k + 1))
      (x : (θ.comap (f.restrictPreimage W)).Homology univ (j + 1)),
      relInclusion (fun _ => le_rfl) (fun _ => bot_le) (j + 1) x =
        (θ.comap (f.restrictPreimage W)).capHomology (hW.preimage f.continuous) hμ h a ∧
      pushHomology θ (f.restrictPreimage W) (j + 1) x = 0 ∧
        ∀ y, (θ.comap (f.restrictPreimage W)).supportedEval (k + 1) a y.1 = g y := by
  obtain ⟨-, s, hs, -⟩ := exists_rightInverse_pushHomology θ.inv hW hB hμ (hac _) hWB
    (show j + 1 + (k + 1) = n + 1 by omega)
  obtain ⟨t, s', hs', hst⟩ := exists_rightInverse_pushHomology θ hW hB hμ (hac _) hWB h
  let π := (LinearMap.id - s ∘ₗ pushHomology θ.inv (f.restrictPreimage W) (k + 1)).codRestrict
    (LinearMap.ker (pushHomology θ.inv (f.restrictPreimage W) (k + 1))) fun x => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hs,
        LinearMap.id_apply, sub_self]
  obtain ⟨⟨φ, hφ⟩, hφg⟩ := (θ.inv.comap _).exists_cocycleEval_eq_of_isPrincipalIdealRing (g ∘ₗ π)
  obtain ⟨ψ, hψ, ξ, hξ⟩ := hends φ hφ
  obtain ⟨a, ha⟩ := exists_supportedEval_eq_on_ker θ hW hB hμ (hac _)
    (show k + 2 + j = n + 1 by omega) hφ hψ hξ
  obtain ⟨x, hx⟩ := (homologyEquivPair (θ.comap (f.restrictPreimage W)) (S := Subtype.val ⁻¹' B)
    (eq_empty_of_forall_notMem fun x hx => disjoint_left.1 hWB x.2 (hB hx)) (j + 1)).surjective
    ((θ.comap (f.restrictPreimage W)).capHomology (hW.preimage f.continuous) hμ h a)
  refine ⟨a - pullSupported θ f (k + 1) (t (pushHomology θ (f.restrictPreimage W) (j + 1) x)),
    x - s' (pushHomology θ (f.restrictPreimage W) (j + 1) x), ?_, ?_, fun y => ?_⟩
  · rw [map_sub, map_sub, hst]
    exact congrArg (· - _) hx
  · rw [map_sub, hs', sub_self]
  · have hy : π y.1 = y := Subtype.ext <| by
      change y.1 - s (pushHomology θ.inv (f.restrictPreimage W) (k + 1) y.1) = y.1
      rw [LinearMap.mem_ker.1 y.2, map_zero, sub_zero]
    have hb := (supportedEval_pullSupported (θ := θ) (f := f)
      (t (pushHomology θ (f.restrictPreimage W) (j + 1) x)) y.1).trans
        ((congrArg _ (LinearMap.mem_ker.1 y.2)).trans (map_zero _))
    refine (LinearMap.congr_fun (LinearMap.map_sub _ a _)
      (show (θ.comap (f.restrictPreimage W)).inv.Homology univ (k + 1) from y.1)).trans ?_
    refine (LinearMap.sub_apply _ _ _).trans ((congrArg₂ _ ((ha _ y.2).trans
      (LinearMap.congr_fun hφg y.1)) hb).trans ((sub_zero _).trans (congrArg g hy)))

end HandleCalculus.Gompf
