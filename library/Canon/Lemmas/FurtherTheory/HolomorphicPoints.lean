/-
Maps of complex points with holomorphic values.
-/
import Canon.AlgebraicGeometry.Analytic.HolomorphicExtension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Maps of complex points with holomorphic values

A map `f` to the complex points of an algebra `B` has holomorphic values when `χ ↦ f χ b` is
holomorphic for every `b` in `B`.  It is enough to know this for generators; then all holomorphic
functions pull back to holomorphic functions, and `f` is continuous.

## Main results

* `FurtherTheory.HolomorphicPoints.mem_of_generators`
* `FurtherTheory.HolomorphicPoints.comp_mem`
* `FurtherTheory.HolomorphicPoints.continuous`
-/

noncomputable section

open Algebra

namespace FurtherTheory.HolomorphicPoints

variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- The values of all elements are holomorphic if those of generators are. -/
theorem mem_of_generators {κ : Type*} {b : κ → B} (hb : adjoin ℂ (Set.range b) = ⊤)
    {f : (A →ₐ[ℂ] ℂ) → (B →ₐ[ℂ] ℂ)} (h : ∀ k, (fun χ => f χ (b k)) ∈ holomorphicFunctions A)
    (x : B) : (fun χ => f χ x) ∈ holomorphicFunctions A := by
  have hle : (⊤ : Subalgebra ℂ B) ≤ (holomorphicFunctions A).comap (AlgHom.pi f) :=
    hb ▸ adjoin_le (by rintro _ ⟨k, rfl⟩; exact h k)
  exact hle mem_top

/-- The exponential of a multiple of an element of the algebra is a holomorphic function. -/
theorem exp_mem (t : ℂ) (a : A) :
    (fun χ : A →ₐ[ℂ] ℂ => Complex.exp (t * χ a)) ∈ holomorphicFunctions A :=
  fun _ => ⟨1, fun _ => a, Set.univ, fun z => Complex.exp (t * z 0), isOpen_univ, trivial,
    fun z _ => (analyticAt_const.mul
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt z)).cexp,
    fun _ _ => rfl⟩

/-- A map with holomorphic values carries holomorphic functions back to holomorphic functions. -/
theorem comp_mem {f : (A →ₐ[ℂ] ℂ) → (B →ₐ[ℂ] ℂ)}
    (hf : ∀ b, (fun χ => f χ b) ∈ holomorphicFunctions A) {p : (B →ₐ[ℂ] ℂ) → ℂ}
    (hp : p ∈ holomorphicFunctions B) : p ∘ f ∈ holomorphicFunctions A := by
  intro χ₀
  obtain ⟨m, b, W, g, hW, hmem, hg, hpg⟩ := hp (f χ₀)
  choose n a V h hV hχ hh hfh using fun i => hf (b i) χ₀
  let e := Fintype.equivFin (Σ i, Fin (n i))
  let c : Fin (Fintype.card (Σ i, Fin (n i))) → A := fun k => (fun p => a p.1 p.2) (e.symm k)
  let L : ∀ i, (Fin (Fintype.card (Σ i, Fin (n i))) → ℂ) →L[ℂ] (Fin (n i) → ℂ) := fun i =>
    .pi fun k => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (e ⟨i, k⟩)
  have hL : ∀ (χ : A →ₐ[ℂ] ℂ) i, L i (fun k => χ (c k)) = fun k => χ (a i k) := fun χ i =>
    funext fun k => congrArg (fun p : Σ i, Fin (n i) => χ (a p.1 p.2)) (e.symm_apply_apply ⟨i, k⟩)
  let S : Set (Fin (Fintype.card (Σ i, Fin (n i))) → ℂ) := ⋂ i, L i ⁻¹' V i
  let H : (Fin (Fintype.card (Σ i, Fin (n i))) → ℂ) → Fin m → ℂ := fun v i => h i (L i v)
  have hS : IsOpen S := isOpen_iInter_of_finite fun i => (hV i).preimage (L i).continuous
  have hH : AnalyticOnNhd ℂ H S := fun v hv =>
    AnalyticAt.pi fun i => (hh i _ (Set.mem_iInter.1 hv i)).comp ((L i).analyticAt v)
  have hmemS : ∀ χ : A →ₐ[ℂ] ℂ, (fun k => χ (c k)) ∈ S ↔ ∀ i, (fun k => χ (a i k)) ∈ V i :=
    fun χ => by simp only [S, Set.mem_iInter, Set.mem_preimage, hL]
  have hval : ∀ χ : A →ₐ[ℂ] ℂ, (fun k => χ (c k)) ∈ S →
      H (fun k => χ (c k)) = fun i => f χ (b i) := fun χ hχS => funext fun i => by
    simp only [H, hL]
    exact (hfh i χ ((hmemS χ).1 hχS i)).symm
  refine ⟨_, c, S ∩ H ⁻¹' W, fun v => g (H v), hH.continuousOn.isOpen_inter_preimage hS hW,
    ⟨(hmemS χ₀).2 hχ, ?_⟩, fun v hv => (hg _ hv.2).comp (hH v hv.1), fun χ hχS => ?_⟩
  · rw [Set.mem_preimage, hval _ ((hmemS χ₀).2 hχ)]
    exact hmem
  · have h2 := hχS.2
    rw [Set.mem_preimage, hval _ hχS.1] at h2
    simp only [hval _ hχS.1]
    exact hpg _ h2

/-- A map with holomorphic values is continuous for the topology of pointwise convergence. -/
theorem continuous {f : (A →ₐ[ℂ] ℂ) → (B →ₐ[ℂ] ℂ)}
    (h : ∀ b, (fun χ => f χ b) ∈ holomorphicFunctions A) :
    letI : TopologicalSpace (A →ₐ[ℂ] ℂ) := .induced (fun χ a => χ a) inferInstance
    letI : TopologicalSpace (B →ₐ[ℂ] ℂ) := .induced (fun χ a => χ a) inferInstance
    Continuous f := by
  let _ : TopologicalSpace (A →ₐ[ℂ] ℂ) := .induced (fun χ a => χ a) inferInstance
  let _ : TopologicalSpace (B →ₐ[ℂ] ℂ) := .induced (fun χ a => χ a) inferInstance
  refine continuous_induced_rng.2 (continuous_pi fun b => continuous_iff_continuousAt.2 fun χ₀ => ?_)
  obtain ⟨m, a, W, g, hW, hmem, hg, hfg⟩ := h b χ₀
  have ha : Continuous fun (χ : A →ₐ[ℂ] ℂ) (i : Fin m) => χ (a i) :=
    continuous_pi fun i => (continuous_apply (a i)).comp continuous_induced_dom
  refine ContinuousAt.congr (f := fun χ => g fun i => χ (a i))
    (ContinuousAt.comp (f := fun (χ : A →ₐ[ℂ] ℂ) (i : Fin m) => χ (a i)) (hg _ hmem).continuousAt
      ha.continuousAt) ?_
  filter_upwards [ha.continuousAt.preimage_mem_nhds (hW.mem_nhds hmem)] with χ hχ
  exact (hfg χ hχ).symm

end FurtherTheory.HolomorphicPoints

end
