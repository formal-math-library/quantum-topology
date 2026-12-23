/-
The hermitian form on the kernel of a map in twisted homology.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.HermitianForm
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.KernelGenerators
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.KernelPairing
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.MapDouble
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SystemMapRing

/-!
# The hermitian form on the kernel of a map in twisted homology

Let a system of rank one on an open set `W` of the target of a map be inverse to its conjugate.  The
kernel of the map in the twisted homology over `W` has a hermitian form.  If the map is homotopic to
a homeomorphism of closed four-manifolds, the form is perfect.  A deck transformation of `W` which
lifts to the source gives a semilinear map of the kernel that keeps the form.

## Main definitions

* `HandleCalculus.Gompf.kernelForm`: the form on the kernel.
* `Canon.EdgeTwist.SystemMap.kernelMap`: the map of the kernels given by a map of systems.

## Main results

* `HandleCalculus.Gompf.exists_kernelForm_eq`: the form is perfect.
* `HandleCalculus.Gompf.kernelForm_kernelMap`: a deck transformation keeps the form.
* `Canon.EdgeTwist.SystemMap.kernelMap_kernelMap`: the square of a deck transformation.
* `HandleCalculus.Gompf.exists_kernelForm`: the kernel over a ring of fractions, with its form and
  its deck transformation.
-/

open Canon Canon.EdgeTwist Finsupp Function Published2.Links.LocalCoefficients Set
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace Canon.EdgeTwist

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R R' : Type} [CommRing R]
  [CommRing R'] {k : ℕ}

/-- An isomorphism of rings is one to one on homology. -/
theorem bijective_mapRingHomology (θ : EdgeTwist X R) (τ : R ≃+* R') :
    Bijective (mapRingHomology θ (τ : R →+* R') k) := by
  let T : SystemMap (θ.mapRing (τ : R →+* R')) θ (τ.symm : R' →+* R) :=
    { map := .id X
      unit _ := 1
      unit_mul e := Units.ext (by simp [EdgeTwist.mapRing]) }
  refine bijective_iff_has_inverse.2 ⟨T.homology k, fun x => ?_, fun x => ?_⟩ <;>
    obtain ⟨z, rfl⟩ := relClass_surjective x <;>
    refine congrArg (relClass _ _ _ k) (Subtype.ext ?_)
  · change T.chainMap k (mapCoeffs (τ : R →+* R') k z.1) = z.1
    induction z.1 using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single σ a => rw [mapCoeffs_single, SystemMap.chainMap_single]; simp [T]
  · change mapCoeffs (τ : R →+* R') k (T.chainMap k z.1) = z.1
    induction z.1 using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single σ a => rw [SystemMap.chainMap_single, mapCoeffs_single]; simp [T]

namespace SystemMap

variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y'] {θ : EdgeTwist X R}
  {θ' : EdgeTwist Y R'} {ψ : R →+* R'} (F : SystemMap θ θ' ψ)

/-- Pulling back is natural. -/
theorem pushHomology_comap {g : C(X', X)} {g' : C(Y', Y)} {d : C(X', Y')}
    (h : F.map.comp g = g'.comp d) (x : (θ.comap g).Homology univ k) :
    pushHomology θ' g' k ((F.comap h).homology k x) = F.homology k (pushHomology θ g k x) := by
  obtain ⟨z, rfl⟩ := relClass_surjective x
  refine congrArg (relClass _ _ _ k) (Subtype.ext ?_)
  change pushTwisted R' g' k ((F.comap h).chainMap k z.1) = F.chainMap k (pushTwisted R g k z.1)
  induction z.1 using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [chainMap_single, pushTwisted_single, pushTwisted_single, chainMap_single]
    exact congrArg (fun τ => single τ _) (congrArg (ContinuousMap.comp · σ) h.symm)

/-- The map of the kernels of two maps in homology. -/
def kernelMap {g : C(X', X)} {g' : C(Y', Y)} {d : C(X', Y')} (h : F.map.comp g = g'.comp d)
    (k : ℕ) : LinearMap.ker (pushHomology θ g k) →ₛₗ[ψ] LinearMap.ker (pushHomology θ' g' k) :=
  (((F.comap h).homology k).comp (LinearMap.ker (pushHomology θ g k)).subtype).codRestrict _
    fun x => (F.pushHomology_comap h x.1).trans (by rw [LinearMap.mem_ker.1 x.2, map_zero])

/-- The square of a map over an involution on the kernel. -/
theorem kernelMap_kernelMap {θ : EdgeTwist X R} {σ : R →+* R} (D : SystemMap θ θ σ) {c : R}
    (hσ : ∀ a, σ (σ a) = a) (hc : ∀ x, σ (D.unit x) * D.unit (D.map x) = c) {g : C(X', X)}
    {d : C(X', X')} (hd : ∀ x, d (d x) = x) (h : D.map.comp g = g.comp d)
    (x : LinearMap.ker (pushHomology θ g k)) : D.kernelMap h k (D.kernelMap h k x) = c • x :=
  Subtype.ext ((D.comap h).homology_homology hd hσ (fun x => by
    rw [comap_unit, comap_unit, comap_map, ← ContinuousMap.comp_apply g, ← h]
    exact hc _) x.1)

/-- The map of the kernels when the coefficients are mapped to other rings. -/
theorem kernelMap_kernelMapRing {S S' : Type} [CommRing S] [CommRing S'] {φ : R →+* S}
    {φ' : R' →+* S'} {ψ' : S →+* S'} (h : ∀ a, ψ' (φ a) = φ' (ψ a)) {g : C(X', X)} {g' : C(Y', Y)}
    {d : C(X', Y')} (hd : F.map.comp g = g'.comp d) (x : LinearMap.ker (pushHomology θ g k)) :
    (F.mapRing h).kernelMap hd k (HandleCalculus.Gompf.kernelMapRing θ g φ k x) =
      HandleCalculus.Gompf.kernelMapRing θ' g' φ' k (F.kernelMap hd k x) :=
  Subtype.ext ((F.comap hd).homology_mapRing h x.1)

end SystemMap

end Canon.EdgeTwist

namespace HandleCalculus.Gompf

variable {M : ClosedFour} {R : Type} [CommRing R]

section Kernel

variable {Y : Type} [TopologicalSpace Y] {W : Set Y} {θ : EdgeTwist W R} {f : C(M.carrier, Y)}
  {τ : R →+* R}

/-- A system whose inverse is its conjugate is pulled back to another one. -/
theorem comap_mapRing {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {θ : EdgeTwist Y R}
    (h : θ.mapRing τ = θ.inv) (f : C(X, Y)) : (θ.comap f).mapRing τ = (θ.comap f).inv :=
  congrArg (EdgeTwist.comap · f) h

/-- The hermitian form on the kernel of a map in the homology over an open set. -/
def kernelForm (f : C(M.carrier, Y)) (hW : IsOpen W) (h : θ.mapRing τ = θ.inv) :
    LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2) →ₗ[R]
      LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2) →ₛₗ[τ] R :=
  (hermitianForm (hW.preimage f.continuous) (comap_mapRing h (f.restrictPreimage W))).domRestrict₁₂
    _ _

theorem kernelForm_apply (hW : IsOpen W) (h : θ.mapRing τ = θ.inv)
    (z w : LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2)) :
    kernelForm f hW h z w = hermitianForm (hW.preimage f.continuous)
      (comap_mapRing h (f.restrictPreimage W)) z.1 w.1 :=
  rfl

/-- The form on the kernel is hermitian. -/
theorem kernelForm_symm (hW : IsOpen W) (h : θ.mapRing τ = θ.inv) (hτ : ∀ a, τ (τ a) = a)
    (z w : LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2)) :
    τ (kernelForm f hW h z w) = kernelForm f hW h w z := by
  rw [kernelForm_apply, hermitianForm_symm _ _ hτ, kernelForm_apply]

/-- The form on the kernel when the coefficients are mapped to another ring. -/
theorem kernelForm_kernelMapRing (hW : IsOpen W) (h : θ.mapRing τ = θ.inv) {R' : Type} [CommRing R']
    {ψ : R →+* R'} {τ' : R' →+* R'} (hψ : ∀ a, τ' (ψ a) = ψ (τ a))
    (h' : (θ.mapRing ψ).mapRing τ' = (θ.mapRing ψ).inv)
    (z w : LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2)) :
    kernelForm f hW h' (kernelMapRing θ (f.restrictPreimage W) ψ 2 z)
      (kernelMapRing θ (f.restrictPreimage W) ψ 2 w) = ψ (kernelForm f hW h z w) := by
  have e := hermitianForm_mapRing (hW.preimage f.continuous)
    (comap_mapRing h (f.restrictPreimage W)) hψ (comap_mapRing h' (f.restrictPreimage W)) z.1 w.1
  rw [kernelForm_apply, kernelForm_apply, ← e]
  rfl

/-- **A deck transformation keeps the form on the kernel.** -/
theorem kernelForm_kernelMap (hW : IsOpen W) (h : θ.mapRing τ = θ.inv) {σ : R →+* R}
    (hσ : ∀ a, τ (σ a) = σ (τ a)) (D : SystemMap θ θ σ) (hu : ∀ x, τ (D.unit x) * D.unit x = 1)
    {e : C(f ⁻¹' W, f ⁻¹' W)} (he : Injective e)
    (hfe : D.map.comp (f.restrictPreimage W) = (f.restrictPreimage W).comp e)
    {g : M.carrier → M.carrier} (hg : ∀ u, (e u : M.carrier) = g u)
    (hd : ∀ u ∈ f ⁻¹' W, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g u)
    (ho : ∀ u ∈ f ⁻¹' W, M.orientation.PreservesAt M.orientation g u)
    (z w : LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2)) :
    kernelForm f hW h (D.kernelMap hfe 2 z) (D.kernelMap hfe 2 w) =
      σ (kernelForm f hW h z w) := by
  rw [kernelForm_apply, kernelForm_apply, ← hermitianForm_homology _ (hW.preimage f.continuous)
    _ (comap_mapRing h (f.restrictPreimage W)) (D.comap hfe) hσ (fun _ => hu _) he hg hd ho]
  rfl

/-- The values of the form on the images under a deck transformation. -/
theorem kernelForm_kernelMap_swap (hW : IsOpen W) (h : θ.mapRing τ = θ.inv) {σ : R →+* R}
    (hτ : ∀ a, τ (τ a) = a) (hσ : ∀ a, σ (σ a) = a) (hτσ : ∀ a, τ (σ a) = σ (τ a))
    (D : SystemMap θ θ σ) (hu : ∀ x, τ (D.unit x) * D.unit x = 1) {c : R}
    (hc : ∀ x, σ (D.unit x) * D.unit (D.map x) = c) (hcτ : τ c * c = 1)
    {e : C(f ⁻¹' W, f ⁻¹' W)} (he : ∀ u, e (e u) = u)
    (hfe : D.map.comp (f.restrictPreimage W) = (f.restrictPreimage W).comp e)
    {g : M.carrier → M.carrier} (hg : ∀ u, (e u : M.carrier) = g u)
    (hd : ∀ u ∈ f ⁻¹' W, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g u)
    (ho : ∀ u ∈ f ⁻¹' W, M.orientation.PreservesAt M.orientation g u)
    (z w : LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2)) :
    τ (kernelForm f hW h z (D.kernelMap hfe 2 w)) =
      c * σ (kernelForm f hW h w (D.kernelMap hfe 2 z)) := by
  have e1 := kernelForm_kernelMap hW h hτσ D hu (LeftInverse.injective he) hfe hg hd ho w
    (D.kernelMap hfe 2 z)
  have e2 := (congrArg (kernelForm f hW h (D.kernelMap hfe 2 w))
    (D.kernelMap_kernelMap hσ hc he hfe z)).trans (LinearMap.map_smulₛₗ _ c z)
  have e3 : ∀ r : R, r = c * τ c • r := fun r => by
    rw [smul_eq_mul, ← mul_assoc, mul_comm c, hcτ, one_mul]
  exact (kernelForm_symm hW h hτ z _).trans ((e3 _).trans (congrArg (c * ·) (e2.symm.trans e1)))

end Kernel

/-- **The form on the kernel is perfect.** -/
theorem exists_kernelForm_eq [IsDomain R] [IsPrincipalIdealRing R] {N : ClosedFour}
    {f : C(M.carrier, N.carrier)} {h : M.carrier ≃ₜ N.carrier}
    (hf : f.Homotopic (h : C(M.carrier, N.carrier))) {W : Set N.carrier} (hW : IsOpen W)
    {θ : EdgeTwist W R} {τ : R ≃+* R} (hθ : θ.mapRing (τ : R →+* R) = θ.inv)
    (hends : ∀ φ, (θ.comap (f.restrictPreimage W)).coboundary 2 φ = 0 →
      ∃ ψ, θ.coboundary 2 ψ ∈ locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ 3 ∧
      ∃ ξ, φ - (fun σ => ψ ((f.restrictPreimage W).comp σ)) -
        (θ.comap (f.restrictPreimage W)).coboundary 1 ξ ∈
        locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ (f ⁻¹' W)ᶜ 2)
    (F : LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2) →ₗ[R] R) :
    ∃ z, ∀ w, kernelForm f hW hθ w z = F w := by
  have h1 := eq_inv_of_mapRing hθ
  have h2 : θ.comap (f.restrictPreimage W) =
      ((θ.mapRing (τ : R →+* R)).comap (f.restrictPreimage W)).inv :=
    congrArg (EdgeTwist.comap · (f.restrictPreimage W)) h1
  refine (exists_twistedForm_eq_of_homotopic hf hW h1 h2 hends F).elim fun x hx => ?_
  refine ((bijective_mapRingHomology (θ.comap (f.restrictPreimage W)) τ).2 x).elim fun z hz => ?_
  refine ⟨⟨z, (bijective_mapRingHomology θ τ).1 ?_⟩, fun w => ?_⟩
  · refine (mapRingHomology_pushHomology θ _ _ z).trans (Eq.trans ?_ (map_zero _).symm)
    exact (congrArg (pushHomology (θ.mapRing (τ : R →+* R)) _ 2) hz).trans hx.1
  · refine (twistedForm_symm (hW.preimage f.continuous) (comap_mapRing hθ (f.restrictPreimage W)) h2
      w.1 _).trans (Eq.trans ?_ (hx.2 w))
    exact congrArg (fun x => twistedForm (hW.preimage f.continuous) h2 x w.1) hz

/-- Two ring homomorphisms on a ring of fractions that agree on the numerators are equal. -/
theorem eq_of_fractions {S : Type} [CommRing S] [IsDomain R] {φ : S →+* R} (hφ : Injective φ)
    (hR : ∀ x, ∃ a s, s ≠ 0 ∧ φ s * x = φ a) {α β : R →+* R} (hα : Injective α)
    (h : ∀ a, α (φ a) = β (φ a)) (x : R) : α x = β x := by
  obtain ⟨a, s, hs, e⟩ := hR x
  have h1 := h a
  rw [← e, map_mul, map_mul, ← h s] at h1
  exact mul_left_cancel₀ ((map_ne_zero_iff α hα).2 ((map_ne_zero_iff φ hφ).2 hs)) h1

/-- **The kernel over a ring of fractions.** A system over a ring `S`, whose inverse is its
conjugate under `τ`, and a deck transformation over `σ` give a perfect hermitian form and a
semilinear map on the kernel over a principal ideal domain with the same fractions. -/
theorem exists_kernelForm [IsDomain R] [IsPrincipalIdealRing R] {N : ClosedFour}
    {f : C(M.carrier, N.carrier)} {h : M.carrier ≃ₜ N.carrier}
    (hf : f.Homotopic (h : C(M.carrier, N.carrier))) {W : Set N.carrier} (hW : IsOpen W)
    {S : Type} [CommRing S] {φ : S →+* R} (hφ : Injective φ)
    (hR : ∀ x, ∃ a s, s ≠ 0 ∧ φ s * x = φ a) {τ σ : S ≃+* S} {τ' σ' : R ≃+* R}
    (hσσ : ∀ a, σ (σ a) = a) (hτσ : ∀ a, τ (σ a) = σ (τ a)) (hτ' : ∀ a, τ' (φ a) = φ (τ a))
    (hσ' : ∀ a, σ' (φ a) = φ (σ a)) {θ : EdgeTwist W S} (hθ : θ.mapRing (τ : S →+* S) = θ.inv)
    (hends : ∀ α, ((θ.mapRing φ).comap (f.restrictPreimage W)).coboundary 2 α = 0 →
      ∃ β, (θ.mapRing φ).coboundary 2 β ∈
        locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ 3 ∧
      ∃ ξ, α - (fun σ => β ((f.restrictPreimage W).comp σ)) -
        ((θ.mapRing φ).comap (f.restrictPreimage W)).coboundary 1 ξ ∈
        locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ (f ⁻¹' W)ᶜ 2)
    (D : SystemMap θ θ (σ : S →+* S)) {c : S} (hc : ∀ x, σ (D.unit x) * D.unit (D.map x) = c)
    (hu : ∀ x, τ (D.unit x) * D.unit x = 1) {e : C(f ⁻¹' W, f ⁻¹' W)} (he : ∀ u, e (e u) = u)
    (hfe : D.map.comp (f.restrictPreimage W) = (f.restrictPreimage W).comp e)
    {g : M.carrier → M.carrier} (hg : ∀ u, (e u : M.carrier) = g u)
    (hd : ∀ u ∈ f ⁻¹' W, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g u)
    (ho : ∀ u ∈ f ⁻¹' W, M.orientation.PreservesAt M.orientation g u) :
    ∃ (H : LinearMap.ker (pushHomology (θ.mapRing φ) (f.restrictPreimage W) 2) →ₗ[R]
        LinearMap.ker (pushHomology (θ.mapRing φ) (f.restrictPreimage W) 2) →ₛₗ[(τ' : R →+* R)] R)
      (y : LinearMap.ker (pushHomology (θ.mapRing φ) (f.restrictPreimage W) 2) →ₛₗ[(σ' : R →+* R)]
        LinearMap.ker (pushHomology (θ.mapRing φ) (f.restrictPreimage W) 2)),
      (∀ F : LinearMap.ker (pushHomology (θ.mapRing φ) (f.restrictPreimage W) 2) →ₗ[R] R,
        ∃ z, ∀ w, H w z = F w) ∧
      (∀ z, y (y z) = φ c • z) ∧ (∀ z w, H (y z) (y w) = σ' (H z w)) ∧
      (∀ z w, H (kernelMapRing θ (f.restrictPreimage W) φ 2 z)
        (kernelMapRing θ (f.restrictPreimage W) φ 2 w) = φ (kernelForm f hW hθ z w)) ∧
      ∀ z, y (kernelMapRing θ (f.restrictPreimage W) φ 2 z) =
        kernelMapRing θ (f.restrictPreimage W) φ 2 (D.kernelMap hfe 2 z) := by
  have h1 : (θ.mapRing φ).mapRing (τ' : R →+* R) = (θ.mapRing φ).inv := edgeTwist_ext fun e =>
    (Units.ext (hτ' _)).trans ((congrArg (fun θ => Units.map (φ : S →* R) (EdgeTwist.val θ e))
      hθ).trans (map_inv _ _))
  have h2 : ∀ a, τ' (σ' a) = σ' (τ' a) := fun a =>
    eq_of_fractions hφ hR (α := (τ' : R →+* R).comp σ') (β := (σ' : R →+* R).comp τ')
      (τ'.injective.comp σ'.injective) (fun a => by simp [hτ', hσ', hτσ]) a
  have h3 : ∀ a, σ' (σ' a) = a := fun a =>
    eq_of_fractions hφ hR (α := (σ' : R →+* R).comp σ') (β := .id R)
      (σ'.injective.comp σ'.injective) (fun a => by simp [hσ', hσσ]) a
  refine ⟨kernelForm f hW h1, (D.mapRing hσ').kernelMap hfe 2, exists_kernelForm_eq hf hW h1
    hends, ?_, ?_, ?_, ?_⟩
  · refine (D.mapRing hσ').kernelMap_kernelMap h3 (fun x => ?_) he hfe
    rw [← hc x, map_mul, ← hσ']
    rfl
  · refine kernelForm_kernelMap hW h1 h2 (D.mapRing hσ') (fun x => ?_)
      (LeftInverse.injective he) hfe hg hd ho
    rw [← map_one φ, ← hu x, map_mul, ← hτ']
    rfl
  · exact kernelForm_kernelMapRing hW hθ hτ' h1
  · exact D.kernelMap_kernelMapRing hσ' hfe

end HandleCalculus.Gompf
