/-
Gluing points to tuples on two marked surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbySpheres.UniformNeighbourhood
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.TupleCharts
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainPath

/-!
# Gluing on two surfaces

Let `z` be a diffeomorphism of two surfaces and `σ` one of two of their marked connected sums with a
torus that is `z` on the old points in an open set.  On the tuples of points in this set `σ` and `z`
are compatible with gluing, and so are the derivatives.

## Main results

* `FurtherProofs.FloerNaturality.map_glueTuple`: tuples.
* `FurtherProofs.FloerNaturality.mfderiv_map_glueTuple`: derivatives.
-/

open Set Metric Function Filter FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open HeegaardFloer SymmetricProductSpace FloerAnalysis.Scaling HeegaardFloer.ModuliTransport
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S₀ S₁ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [RiemannSurface S₀]
  [TopologicalSpace S₁] [ChartedSpace ℂ S₁] [RiemannSurface S₁]
  {c₀ : BoundaryCoordinates S₀ 1} {c₁ : BoundaryCoordinates S₁ 1} {d : ℕ}
  {Y₀ : MarkedSurface (ModelSurface c₀)} {Y₁ : MarkedSurface (ModelSurface c₁)}
  {z : S₀ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₁} {σ : Y₀.Carrier ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y₁.Carrier}

/-- Compatible diffeomorphisms carry glued tuples to glued tuples. -/
theorem map_glueTuple {x : SymmetricProductSpace S₀ d} (e : Y₀.Carrier)
    (h : ∀ a ∈ points x, σ (Y₀.map (oldMap c₀ a)) = Y₁.map (oldMap c₁ (z a))) :
    SymmetricProductSpace.map σ (glueTuple Y₀ (x, e)) =
      glueTuple Y₁ (SymmetricProductSpace.map z x, σ e) := by
  refine SymmetricProductSpace.ext ?_
  rw [points_map, points_glueTuple, points_glueTuple, Multiset.map_cons, points_map,
    Multiset.map_map, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl h)

variable [Nonempty S₀] [Nonempty S₁]

/-- **The derivatives are compatible with gluing.** -/
theorem mfderiv_map_glueTuple {O : Set S₀} (hO : IsOpen O)
    (h : ∀ a ∈ O, σ (Y₀.map (oldMap c₀ a)) = Y₁.map (oldMap c₁ (z a)))
    {x : SymmetricProductSpace S₀ d} (hxO : ∀ a ∈ points x, a ∈ O) (hx : x ∉ repeatedTuples S₀ d)
    {e : Y₀.Carrier} (hr : glueTuple Y₀ (x, e) ∉ repeatedTuples Y₀.Carrier (d + 1))
    (h₀ : MDifferentiableAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (glueTuple Y₀) (x, e))
    (h₁ : MDifferentiableAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (glueTuple Y₁) (SymmetricProductSpace.map z x, σ e)) (ξ : Fin d → ℂ) (τ : ℂ) :
    (show Fin (d + 1) → ℂ from mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (SymmetricProductSpace.map σ) (glueTuple Y₀ (x, e)) (glueDeriv Y₀ (x, e) (ξ, τ))) =
      glueDeriv Y₁ (SymmetricProductSpace.map z x, σ e)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace.map z) x ξ,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ e τ) := by
  have hσe := σ.mdifferentiable (by simp) e
  have hz := (isLocalDiffeomorphAt_map z hx).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp (I := (𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, Fin (d + 1) → ℂ))
    (I'' := 𝓘(ℝ, Fin (d + 1) → ℂ)) (x, e)
    ((isLocalDiffeomorphAt_map σ hr).mdifferentiableAt (by simp)) h₀
  have h3 := mfderiv_comp (I := (𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
    (I' := (𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, Fin (d + 1) → ℂ)) (x, e)
    h₁ (hz.prodMap hσe)
  rw [mfderiv_prodMap (p := (x, e)) hz hσe] at h3
  have h4 : SymmetricProductSpace.map σ ∘ glueTuple Y₀ =ᶠ[𝓝 (x, e)]
      glueTuple Y₁ ∘ Prod.map (SymmetricProductSpace.map z) σ := by
    filter_upwards [((isOpen_setOf_forall_mem hO).preimage continuous_fst).mem_nhds hxO] with p hp
    exact map_glueTuple p.2 fun a ha => h a (hp a ha)
  exact (DFunLike.congr_fun h2 (ξ, τ)).symm.trans ((DFunLike.congr_fun
    (h4.mfderiv_eq (I := (𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, Fin (d + 1) → ℂ)))
      (ξ, τ)).trans (DFunLike.congr_fun h3 (ξ, τ)))

/-- Scaling a structure that a linear isomorphism carries to another vector space. -/
theorem scaleToI_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℝ}
    {u : (E →L[ℝ] E)ˣ} {L M K : E →L[ℝ] E} (hL : L * L = -1) (hu : IsUnit (L + mulI E))
    (hr : IsUnit (1 + r • deviation L)) (hM : (u : E →L[ℝ] E) * M = L * u)
    (hK : (u : E →L[ℝ] E) * K = mulI E * u) :
    IsUnit (blendDiff (1 - r) M M K M + (M + M)) ∧
      (u : E →L[ℝ] E) * blendStructure (1 - r) M M K M M = scaleToI r L * u := by
  have e : ∀ {A B : E →L[ℝ] E}, (u : E →L[ℝ] E) * A = B * u → (u : E →L[ℝ] E) * A * ↑u⁻¹ = B :=
    fun h => by rw [h, mul_assoc, Units.mul_inv, mul_one]
  constructor
  · have h1 : deviation L * (L + mulI E) = L - mulI E := by
      refine hu.mul_left_cancel ?_
      rw [deviation, ← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
      simp only [sub_mul, mul_add, add_mul, mul_sub, hL, mulI_mul_mulI]
      abel
    have h2 : (u : E →L[ℝ] E) * (blendDiff (1 - r) M M K M + (M + M)) * ↑u⁻¹ =
        (1 + r • deviation L) * (L + mulI E) := by
      rw [mul_add, add_mul, ← blendDiff_conj, e hM, e hK, mul_add, add_mul, e hM, add_mul, one_mul,
        smul_mul_assoc, h1, blendDiff]
      module
    rw [← Units.isUnit_units_mul u, ← Units.isUnit_mul_units _ u⁻¹, h2]
    exact hr.mul hu
  · have h := blendStructure_conj (c := 1 - r) (J₀ := M) (I₀ := M) (B := K) (I₁ := M) (I := M) u
    rw [e hM, e hK, ← scaleToI_eq_blendStructure hL hu hr] at h
    rw [h, mul_assoc, Units.inv_mul, mul_one]

/-- **A product path, pulled back,** is a product: the structure `L` on the old tuples becomes the
structure `M` that `z` carries to it, scaled towards the structure `K` that `z` carries to `i`. -/
theorem pullbackPath_apply_glueDeriv {O : Set S₀} (hO : IsOpen O)
    (h : ∀ a ∈ O, σ (Y₀.map (oldMap c₀ a)) = Y₁.map (oldMap c₁ (z a)))
    {x : SymmetricProductSpace S₀ d} (hxO : ∀ a ∈ points x, a ∈ O) (hx : x ∉ repeatedTuples S₀ d)
    {e : Y₀.Carrier} (hr : glueTuple Y₀ (x, e) ∉ repeatedTuples Y₀.Carrier (d + 1))
    (h₀ : MDifferentiableAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (glueTuple Y₀) (x, e))
    (h₁ : MDifferentiableAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (glueTuple Y₁) (SymmetricProductSpace.map z x, σ e))
    {Φ : SymmetricProductSpace Y₀.Carrier (d + 1) ≃ₘ^∞⟮𝓘(ℝ, Fin (d + 1) → ℂ),
      𝓘(ℝ, Fin (d + 1) → ℂ)⟯ SymmetricProductSpace Y₁.Carrier (d + 1)}
    (hΦ : Φ =ᶠ[𝓝 (glueTuple Y₀ (x, e))] SymmetricProductSpace.map σ)
    (hσe : ∀ τ : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ e (Complex.I * τ : ℂ)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ e τ))
    {r : ℝ} {L M K : (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hL : L * L = -1)
    (hu : IsUnit (L + mulI (Fin d → ℂ))) (hr' : IsUnit (1 + r • deviation L))
    (hM : ∀ v : Fin d → ℂ, (show Fin d → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace.map z) x (M v)) = L (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.map z) x v))
    (hK : ∀ v : Fin d → ℂ, (show Fin d → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace.map z) x (K v)) = Complex.I • (show Fin d → ℂ from
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace.map z) x v))
    {Q : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace Y₁.Carrier (d + 1))} {s : ℝ}
    (hQ : ∀ (ξ : Fin d → ℂ) (τ : ℂ), Q s (glueTuple Y₁ (SymmetricProductSpace.map z x, σ e))
      (glueDeriv Y₁ (SymmetricProductSpace.map z x, σ e) (ξ, τ)) =
        glueDeriv Y₁ (SymmetricProductSpace.map z x, σ e) (scaleToI r L ξ, Complex.I * τ)) :
    IsUnit (blendDiff (1 - r) M M K M + (M + M)) ∧ ∀ (ξ : Fin d → ℂ) (τ : ℂ),
      pullbackPath Φ Q s (glueTuple Y₀ (x, e)) (glueDeriv Y₀ (x, e) (ξ, τ)) =
        glueDeriv Y₀ (x, e) (blendStructure (1 - r) M M K M M ξ, Complex.I * τ) := by
  have hg := mfderiv_map_glueTuple hO h hxO hx hr h₀ h₁
  have hΦ' := hΦ.mfderiv_eq (I := 𝓘(ℝ, Fin (d + 1) → ℂ)) (I' := 𝓘(ℝ, Fin (d + 1) → ℂ))
  set u : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ := ContinuousLinearEquiv.toUnit
    ((isLocalDiffeomorphAt_map z hx).mfderivToContinuousLinearEquiv (by simp))
  have hs := scaleToI_comp (u := u) hL hu hr' (ContinuousLinearMap.ext hM)
    (ContinuousLinearMap.ext hK)
  have key : ∀ y y' : SymmetricProductSpace Y₁.Carrier (d + 1), y = y' → ∀ v : Fin (d + 1) → ℂ,
      (show Fin (d + 1) → ℂ from Q s y v) = Q s y' v := by
    rintro y _ rfl v
    rfl
  have h2 := fun ξ τ => (DFunLike.congr_fun hΦ' (glueDeriv Y₀ (x, e) (ξ, τ))).trans (hg ξ τ)
  refine ⟨hs.1, fun ξ τ => mfderiv_injective Φ _ ((intertwines_pullbackPath Φ Q s _ _).trans ?_)⟩
  refine (congrArg (Q s _) (h2 ξ τ)).trans ((key _ _ (hΦ.self_of_nhds.trans
    (map_glueTuple e fun a ha => h a (hxO a ha))) _).trans ((hQ _ _).trans (Eq.trans ?_
      (h2 _ _).symm)))
  exact congrArg (glueDeriv Y₁ _) (Prod.ext (DFunLike.congr_fun hs.2 ξ).symm (hσe τ).symm)

end FurtherProofs.FloerNaturality

end
