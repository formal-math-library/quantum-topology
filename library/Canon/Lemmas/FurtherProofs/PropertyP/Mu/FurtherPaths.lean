/-
Further paths and shifted places for families of insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ValueFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Weights

/-!
# Insertions with further paths

Small multiples of the transports along further paths are added to the sums of transports of
insertions, and small multiples of given vectors to their places.  The coefficients are new
parameters.

## Main definitions

* `FurtherProofs.PropertyP.Insertions.addPaths C γ`: the insertions with the further paths `γ`.
* `FurtherProofs.PropertyP.Insertions.addWeights`: the weights.
* `FurtherProofs.PropertyP.Insertions.addShifts`: the places.

## Main results

* `FurtherProofs.PropertyP.Insertions.IsFamily.addPaths`: they are families of insertions.
* `FurtherProofs.PropertyP.Insertions.IsFamily.value_fderiv_addPaths`: the derivative in the new
  parameters.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- The derivative of a function which is affine on a line. -/
theorem fderiv_eq_of_forall_smul {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Z → V} {z s : Z} {d : V}
    (hf : DifferentiableAt ℝ f z) (h : ∀ r : ℝ, f (z + r • s) = f z + r • d) :
    fderiv ℝ f z s = d := by
  rw [← hf.lineDeriv_eq_fderiv, lineDeriv]
  simp only [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add (f z) |>.deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {ι κ ν Φ T : Type*}

namespace Insertions

/-- The insertions with further paths `γ i k`. -/
def addPaths (C : Insertions e G ι κ Φ) (γ : ∀ i, ν → PathSystem e G (C.base i)) :
    Insertions e G ι (κ ⊕ ν) Φ where
  base := C.base
  path i := Sum.elim (C.path i) (γ i)
  region := C.region
  domain := C.domain
  weight i := Sum.elim (C.weight i) 0
  place := C.place

/-- The weights `W t` with the multiples `ρ t * v i k` of the weights `u i k` of further paths. -/
def addWeights (W : T → ι → κ → M → ℝ) (u : ι → ν → M → ℝ) (ρ : T → ℝ)
    (p : ((ι → ν → ℝ) × (ι → Φ)) × T) (i : ι) : κ ⊕ ν → M → ℝ :=
  Sum.elim (W p.2 i) fun k x => ρ p.2 * p.1.1 i k * u i k x

variable [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The places `φ t` with the multiples `ρ t * χ i` of vectors. -/
def addShifts (φ : T → ι → M → Φ) (χ : ι → M → ℝ) (ρ : T → ℝ)
    (p : ((ι → ν → ℝ) × (ι → Φ)) × T) (i : ι) (x : M) : Φ :=
  φ p.2 i x + (ρ p.2 * χ i x) • p.1.2 i

variable {C : Insertions e G ι κ Φ} {γ : ∀ i, ν → PathSystem e G (C.base i)}
  {W : T → ι → κ → M → ℝ} {φ : T → ι → M → Φ} {u : ι → ν → M → ℝ} {χ : ι → M → ℝ} {ρ : T → ℝ}

/-- The zeros of the shifted places lie in the supports of the cutoffs, if the cutoffs are one at
the zeros of the places. -/
theorem mem_tsupport_of_addShifts_eq_zero {p : ((ι → ν → ℝ) × (ι → Φ)) × T} {i : ι} {x : M}
    (h : φ p.2 i x = 0 → χ i x = 1) (h0 : addShifts φ χ ρ p i x = 0) : x ∈ tsupport (χ i) := by
  by_contra hn
  have h1 : χ i x = 0 := image_eq_zero_of_notMem_tsupport hn
  exact zero_ne_one (h1.symm.trans (h (by simpa [addShifts, h1] using h0)))

section Zero

variable [Fintype κ] [Fintype ν] (A : Fin 4 → M → ℍ[ℝ]) (x : ι → M)
  {p : (ι → ν → ℝ) × (ι → Φ)} {t : T} (h : ρ t = 0 ∨ p = 0)
include h

omit [TopologicalSpace M] [NormedSpace ℝ Φ] [Fintype κ] [Fintype ν] in
private theorem addWeights_inr (i : ι) (k : ν) : addWeights W u ρ (p, t) i (.inr k) = 0 :=
  funext fun y => by rcases h with h | h <;> simp [addWeights, h]

omit [TopologicalSpace M] [Fintype κ] [Fintype ν] in
private theorem addShifts_eq : addShifts φ χ ρ (p, t) = φ t :=
  funext₂ fun i y => by rcases h with h | h <;> simp [addShifts, h]

omit [NormedSpace ℝ Φ] in
private theorem transportSum_addPaths (i : ι) :
    transportSum q ((C.addPaths γ).path i) (addWeights W u ρ (p, t) i) A =
      transportSum q (C.path i) (W t i) A := by
  refine funext fun y => (Fintype.sum_sum_type _).trans ?_
  simp only [addWeights_inr h, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  rfl

/-- **The values for the coefficients zero.** -/
theorem value_addPaths_of_eq_zero :
    ((C.addPaths γ).vary (addWeights W u ρ (p, t)) (addShifts φ χ ρ (p, t))).value q A x =
      (C.vary (W t) (φ t)).value q A x := by
  rw [addShifts_eq h]
  exact funext fun i => Prod.ext (congrFun (transportSum_addPaths A h i) (x i)) rfl

/-- **The derivatives for the coefficients zero** and for fixed parameters. -/
theorem familyDeriv_addPaths_of_eq_zero [NormedAddCommGroup T] [NormedSpace ℝ T] {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Z → ((ι → ν → ℝ) × (ι → Φ)) × T} {z : Z}
    (hf : f z = (p, t)) (a : Fin 4 → M → ℍ[ℝ]) (ξ : ι → ℍ[ℝ]) :
    (C.addPaths γ).familyDeriv q (addWeights W u ρ ∘ f) (addShifts φ χ ρ ∘ f) z 0 A a x ξ =
      C.familyDeriv q W φ t 0 A a x ξ := by
  rw [familyDeriv_zero, familyDeriv_zero, comp_apply, comp_apply, hf, addShifts_eq h]
  refine congrArg₂ (· + ·) (funext fun i => Prod.ext ((Fintype.sum_sum_type _).trans ?_) rfl) ?_
  · simp only [vary, addWeights_inr h, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    rfl
  · simp only [derivPoints, vary, transportSum_addPaths A h]

end Zero

variable {n : ℕ} {F : ι → κ → Set M}

/-- **The derivative of the conditions** in a direction `s`, in which the coefficients of the
further paths and the shifts of the places change by `d`. -/
theorem IsFamily.value_fderiv_addPaths [Fintype κ] [Fintype ν] {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {f : Z → ((ι → ν → ℝ) × (ι → Φ)) × T} {F' : ι → κ ⊕ ν → Set M}
    (hC : (C.addPaths γ).IsFamily n F' (addWeights W u ρ ∘ f) (addShifts φ χ ρ ∘ f)) (hn : n ≠ 0)
    {z s : Z} {d : (ι → ν → ℝ) × (ι → Φ)}
    (hf : ∀ r : ℝ, f (z + r • s) = ((f z).1 + r • d, (f z).2)) (A : Fin 4 → M → ℍ[ℝ]) (x : ι → M)
    (i : ι) :
    ((C.addPaths γ).vary (fun i k y => fderiv ℝ (fun z => (addWeights W u ρ ∘ f) z i k y) z s)
        fun i y => fderiv ℝ (fun z => (addShifts φ χ ρ ∘ f) z i y) z s).value q A x i =
      (ρ (f z).2 • transportSum q (γ i) (fun k => d.1 i k • u i k) A (x i),
        (ρ (f z).2 * χ i (x i)) • d.2 i) := by
  have h1 : ∀ i k y, fderiv ℝ (fun z => (addWeights W u ρ ∘ f) z i k y) z s =
      Sum.elim (fun _ => (0 : ℝ)) (fun k => ρ (f z).2 * d.1 i k * u i k y) k := fun i k y =>
    fderiv_eq_of_forall_smul ((hC.isWeightFamily i).differentiableAt hn z k y) fun r => by
      cases k <;> simp [addWeights, hf, mul_add, add_mul, mul_left_comm, mul_assoc]
  have h2 : ∀ i y, fderiv ℝ (fun z => (addShifts φ χ ρ ∘ f) z i y) z s =
      (ρ (f z).2 * χ i y) • d.2 i := fun i y =>
    fderiv_eq_of_forall_smul (((hC.contMDiff_place i).comp
      (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by exact_mod_cast hn) z)
        fun r => by simp [addShifts, hf, smul_smul, mul_comm, add_assoc]
  refine Prod.ext ((Fintype.sum_sum_type _).trans ?_) (h2 i (x i))
  simp only [vary, h1]
  simp [addPaths, transportSum, Finset.smul_sum, smul_smul, mul_assoc]

variable [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- **Families of insertions with further paths.** -/
theorem IsFamily.addPaths [Fintype ι] [Fintype ν] (hC : C.IsFamily n F W φ)
    (hu : ∀ i, IsTransportWeight (γ i) (u i)) (hγ : ∀ i k, (γ i k).RunsIn (C.region i))
    (hχ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) n (χ i)) (hρ : ContDiff ℝ n ρ) :
    (C.addPaths γ).IsFamily n (fun i => Sum.elim (F i) fun k => tsupport (u i k))
      (addWeights (Φ := Φ) W u ρ) (addShifts (ν := ν) φ χ ρ) := by
  have h1 : ContMDiff (𝓘(ℝ, ((ι → ν → ℝ) × (ι → Φ)) × T).prod I) (𝓘(ℝ, T).prod I) n
      fun y : (((ι → ν → ℝ) × (ι → Φ)) × T) × M => (y.1.2, y.2) :=
    (contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ, ((ι → ν → ℝ) × (ι → Φ)) × T).prod I) 𝓘(ℝ, ℝ) n
      fun y : (((ι → ν → ℝ) × (ι → Φ)) × T) × M => ρ y.1.2 :=
    (hρ.comp contDiff_snd).contMDiff.comp contMDiff_fst
  refine ⟨hC.isOpen_region, fun i => ⟨?_, ?_, ?_, ?_⟩, fun i => ?_, fun i => ?_⟩
  · rintro (k | k)
    · exact ((hC.isWeightFamily i).contMDiff k).comp h1
    · have h3 : ContDiff ℝ n fun p : ((ι → ν → ℝ) × (ι → Φ)) × T => p.1.1 i k := by fun_prop
      exact (h2.mul (h3.contMDiff.comp contMDiff_fst)).mul
        ((((hu i).contMDiff k).of_le (mod_cast le_top)).comp contMDiff_snd)
  · rintro (k | k)
    · exact (hC.isWeightFamily i).isClosed k
    · exact isClosed_tsupport _
  · rintro (k | k)
    · exact (hC.isWeightFamily i).subset_source k
    · exact (hu i).tsupport_subset k
  · rintro p (k | k) x hx
    · exact (hC.isWeightFamily i).eq_zero p.2 k hx
    · exact (congrArg (_ * ·) (image_eq_zero_of_notMem_tsupport hx)).trans (mul_zero _)
  · have h3 : ContDiff ℝ n fun p : ((ι → ν → ℝ) × (ι → Φ)) × T => p.1.2 i := by fun_prop
    exact ((hC.contMDiff_place i).comp h1).add ((h2.mul ((hχ i).comp contMDiff_snd)).smul
      (h3.contMDiff.comp contMDiff_fst))
  · rintro (k | k) x hx hF s hs
    · exact hC.point_mem i k hx hF s hs
    · exact hγ i k x ((hu i).tsupport_subset k hF) s

end Insertions

end FurtherProofs.PropertyP
