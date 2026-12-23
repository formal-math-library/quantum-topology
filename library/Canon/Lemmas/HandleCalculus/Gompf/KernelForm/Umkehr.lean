/-
Capping with the image of a relative cycle.
-/
import Canon.Lemmas.HandleCalculus.Gompf.KernelForm.Push
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.DualityMap
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.Kronecker

/-!
# Capping with the image of a relative cycle

Let `f : X → Y` be a continuous map, `W` an open subset of `Y` with a twist and `μ` a chain of `X`
of the top degree.  A supported class of `W`, pulled back to the part of `X` over `W` and capped
with `μ`, is sent by `f` to the cap product of the class with the image of `μ`.

## Main definitions

* `HandleCalculus.Gompf.pushPair`: the map in the twisted homology of pairs.
* `HandleCalculus.Gompf.pullSupported`: the map of supported classes.

## Main results

* `HandleCalculus.Gompf.pushPair_capHomology`: capping with the image.
* `HandleCalculus.Gompf.supportedEval_pullSupported`: values of a class that is pulled back.
-/

open Canon Canon.EdgeTwist Set Filter Finsupp

noncomputable section

namespace HandleCalculus.Gompf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R] {n k j : ℕ}

section Push

variable (θ : EdgeTwist Y R) (f : C(X, Y))

/-- The map in the twisted homology of pairs induced by a continuous map. -/
def pushPair {A B : Set X} {A' B' : Set Y} (hA : MapsTo f A A') (hB : MapsTo f B B') (k : ℕ) :
    (θ.comap f).PairHomology A B k →ₗ[R] θ.PairHomology A' B' k :=
  relMap (pushTwisted R f) (fun _ _ hc => pushTwisted_mem_within f hA hc)
    (fun _ _ hc => pushTwisted_mem_within f hB hc) (fun _ c => θ.boundary_pushTwisted f c) k

/-- The realisation of affine chains in a simplex commutes with continuous maps. -/
theorem pushTwisted_realize (σ : SingularSimplex X n) (c : AffineChains n k) :
    pushTwisted R f k ((θ.comap f).realize σ k c) = θ.realize (f.comp σ) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single v a =>
    simp only [realize_single, map_zsmul, map_smul, pushTwisted_single]
    rfl

/-- Subdivision commutes with continuous maps. -/
theorem pushTwisted_subdivide (c : TwistedChains X R k) :
    pushTwisted R f k ((θ.comap f).subdivide k c) = θ.subdivide k (pushTwisted R f k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul, pushTwisted_single, subdivide, linearCombination_single, one_smul,
      pushTwisted_realize]

end Push

/-- The subdivisions of the image of a chain. -/
theorem pushTwisted_subdivisions (f : C(X, Y)) (μ : TwistedChains X R (n + 1)) (r : ℕ) :
    pushTwisted R f (n + 1) (subdivisions μ r) = subdivisions (pushTwisted R f (n + 1) μ) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [subdivisions, pow_succ', Module.End.mul_apply] at ih ⊢
    rw [← ih]
    exact pushTwisted_subdivide (EdgeTwist.trivial Y R) f _

/-- The part over a subset commutes with continuous maps. -/
theorem pushTwisted_restrictChain (f : C(X, Y)) (W : Set Y) (c : TwistedChains X R k) :
    pushTwisted R (f.restrictPreimage W) k (restrictChain R (f ⁻¹' W) k c) =
      restrictChain R W k (pushTwisted R f k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [pushTwisted_single]
    by_cases h : range σ ⊆ f ⁻¹' W
    · obtain ⟨τ, rfl⟩ : ∃ τ, inclSimplex (f ⁻¹' W) τ = σ :=
        ⟨⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, ContinuousMap.ext fun _ => rfl⟩
      rw [restrictChain_incl, pushTwisted_single]
      exact (restrictChain_incl ((f.restrictPreimage W).comp τ) a).symm
    · rw [restrictChain_single_of_not h, map_zero, restrictChain_single_of_not]
      rintro h'
      exact h fun _ ⟨t, ht⟩ => ht ▸ h' ⟨t, rfl⟩

variable {W : Set Y} (θ : EdgeTwist W R) (f : C(X, Y))

omit θ in
/-- The pull-back of a cochain that is locally zero outside the open set. -/
theorem comp_restrictPreimage_mem_locallyZero {φ : SingularSimplex W k → R}
    (hφ : φ ∈ locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ k) :
    (fun σ => φ ((f.restrictPreimage W).comp σ)) ∈
      locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ (f ⁻¹' W)ᶜ k := fun x hx => by
  obtain ⟨U, hU, hU'⟩ := hφ (f x) hx
  exact ⟨f ⁻¹' U, f.continuous.continuousAt hU, fun σ hσ => hU' _ (by
    rintro _ ⟨t, rfl⟩
    exact hσ ⟨t, rfl⟩)⟩

/-- The pull-back of supported cocycles. -/
def pullSupportedCocycles (k : ℕ) :
    θ.supportedCocycles k →ₗ[R] (θ.comap (f.restrictPreimage W)).supportedCocycles k where
  toFun φ := ⟨fun σ => φ.1 ((f.restrictPreimage W).comp σ),
    comp_restrictPreimage_mem_locallyZero f φ.2.1, LinearMap.mem_ker.2
      ((θ.inv.coboundary_comap (f.restrictPreimage W) φ.1).trans
        (funext fun _ => congrFun (LinearMap.mem_ker.1 φ.2.2) _))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The pull-back of supported classes. -/
def pullSupported (k : ℕ) : θ.SupportedCohomology k →ₗ[R]
    (θ.comap (f.restrictPreimage W)).SupportedCohomology k :=
  Submodule.mapQ _ _ (pullSupportedCocycles θ f k) fun φ hφ => by
    obtain _ | k := k
    · have h0 : φ.1 = 0 := hφ
      exact funext fun σ => congrFun h0 _
    · obtain ⟨ψ, hψ, h⟩ := hφ
      exact ⟨_, comp_restrictPreimage_mem_locallyZero f hψ,
        (θ.inv.coboundary_comap (f.restrictPreimage W) ψ).trans (funext fun _ => congrFun h _)⟩

variable {f} {μ : TwistedChains X R (n + 1)} {B : Set X} {B' : Set Y}

/-- The image of a relative cycle is a relative cycle. -/
theorem boundary_pushTwisted_mem (hB : MapsTo f B B')
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n) :
    (EdgeTwist.trivial Y R).boundary n (pushTwisted R f (n + 1) μ) ∈ twistedWithin R B' n := by
  rw [← (EdgeTwist.trivial Y R).boundary_pushTwisted f]
  exact pushTwisted_mem_within f hB hμ

/-- The map over a subset sends the part of `B` to that of `B'`. -/
theorem mapsTo_restrictPreimage (hB : MapsTo f B B') :
    MapsTo (f.restrictPreimage W) (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' B') :=
  fun _ hp => hB hp

/-- **Capping with the image of a relative cycle.** -/
theorem pushPair_capHomology (hW : IsOpen W) (hB : MapsTo f B B')
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n) (h : k + j = n + 1)
    (x : θ.SupportedCohomology k) :
    pushPair θ (f.restrictPreimage W) (mapsTo_univ _ univ) (mapsTo_restrictPreimage hB) j
        ((θ.comap (f.restrictPreimage W)).capHomology (hW.preimage f.continuous) hμ h
          (pullSupported θ f k x)) =
      θ.capHomology hW (boundary_pushTwisted_mem hB hμ) h x := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine IsCapClass.unique (μ := pushTwisted R f (n + 1) μ) θ (h := h) (φ := φ) ?_
    (θ.capCocycle_spec hW (boundary_pushTwisted_mem hB hμ) h φ)
  filter_upwards [(θ.comap (f.restrictPreimage W)).capCocycle_spec (hW.preimage f.continuous) hμ h
    (pullSupportedCocycles θ f k φ)] with r ⟨hr, hr'⟩
  have hc := (cap_pushTwisted h θ (f.restrictPreimage W) φ.1
    (restrictChain R (f ⁻¹' W) (n + 1) (subdivisions μ r))).symm
  rw [pushTwisted_restrictChain, pushTwisted_subdivisions] at hc
  refine ⟨hc ▸ mapsTo_relCycles (pushTwisted R (f.restrictPreimage W))
    (fun _ _ hc => pushTwisted_mem_within _ (mapsTo_univ _ _) hc)
    (fun _ _ hc => pushTwisted_mem_within _ (mapsTo_restrictPreimage hB) hc)
    (fun _ c => θ.boundary_pushTwisted _ c) hr, ?_⟩
  refine Eq.trans ?_ (congrArg (pushPair θ (f.restrictPreimage W) (mapsTo_univ _ univ)
    (mapsTo_restrictPreimage hB) j) hr')
  exact congrArg (relClass _ _ _ j) (Subtype.ext hc.symm)

/-- The value of a class that is pulled back. -/
theorem supportedEval_pullSupported (x : θ.SupportedCohomology k)
    (y : (θ.inv.comap (f.restrictPreimage W)).Homology univ k) :
    (θ.comap (f.restrictPreimage W)).supportedEval k (pullSupported θ f k x) y =
      θ.supportedEval k x (pushHomology θ.inv (f.restrictPreimage W) k y) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z, rfl⟩ := relClass_surjective y
  exact (linearCombination_mapDomain R (fun σ => (f.restrictPreimage W).comp σ) z.1
    (v' := φ.1)).symm

end HandleCalculus.Gompf
