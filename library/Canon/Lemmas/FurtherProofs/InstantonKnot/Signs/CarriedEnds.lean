/-
Isomorphisms carry coherent signs for operators over manifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndLimits

/-!
# Isomorphisms of manifolds with ends

Let two manifolds with ends be isomorphic, for example by a gauge transformation or by a
diffeomorphism.  If the isomorphism respects the places where the ends are cut, then it carries the
operators with given limits at the ends to such operators.  Coherent signs on the two manifolds
correspond to each other up to one sign, which is the same for all limits.

## Main results

* `FurtherProofs.InstantonKnot.comp_comp_mem_endClass`: operators with limits are carried along.
* `FurtherProofs.InstantonKnot.HasEnds.exists_isMultiple_carried`: **coherent signs correspond**
  to each other up to one sign.
-/

open Filter Topology Function

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι κ : Type*} {l : Filter ι} {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} {E₀ F₀ G₀ H₀ : κ → Type*}
  [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)]
  [∀ k, NormedSpace ℝ (F₀ k)] [∀ k, NormedAddCommGroup (G₀ k)] [∀ k, NormedSpace ℝ (G₀ k)]
  [∀ k, NormedAddCommGroup (H₀ k)] [∀ k, NormedSpace ℝ (H₀ k)] {a₀ : ∀ k, E₀ k ≃L[ℝ] G₀ k}
  {b₀ : ∀ k, F₀ k ≃L[ℝ] H₀ k} {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}
  {Q : ∀ k, ι → Pieces G H (G × G₀ k) (H × H₀ k)}

section Splitting

variable {E' F' G' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [NormedAddCommGroup H']
  [NormedSpace ℝ H'] {a' : E' ≃L[ℝ] G'} {b' : F' ≃L[ℝ] H'}

/-- Operators which split in the limit are carried to such operators. -/
theorem IsSplitting.carried {P : ι → Pieces E F E' F'} {Q : ι → Pieces G H G' H'}
    {T : ι → E →L[ℝ] F} {S : E' →L[ℝ] F'} (hT : IsSplitting l P T S)
    (h : ∀ᶠ i in l, (P i).IsCarried (Q i) a b a' b') :
    IsSplitting l Q (fun i => b.toContinuousLinearMap ∘L T i ∘L a.symm.toContinuousLinearMap)
      (b'.toContinuousLinearMap ∘L S ∘L a'.symm.toContinuousLinearMap) := fun ε hε => by
  let c := max 1 (max (‖b'.toContinuousLinearMap‖ * ‖a.symm.toContinuousLinearMap‖)
    (‖b.toContinuousLinearMap‖ * ‖a'.symm.toContinuousLinearMap‖))
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [h, hT (ε / c) (div_pos hε hc)] with i h1 h2
  have h3 := h2.carried h1 (div_pos hε hc).le ((le_max_left _ _).trans (le_max_right 1 _))
    ((le_max_right _ _).trans (le_max_right 1 _))
  rwa [mul_div_cancel₀ ε hc.ne'] at h3

end Splitting

/-- **Operators with limits at the ends** are carried to such operators.  Off the ends it is enough
that the operators correspond to each other up to limits of operators of finite rank. -/
theorem comp_comp_mem_endClass [Fintype κ] {T D : E →L[ℝ] F} {D' : G →L[ℝ] H}
    {K : ∀ k, E₀ k →L[ℝ] F₀ k} (hT : T ∈ endClass l P D K)
    (h : ∀ k, ∀ᶠ i in l, (P k i).IsCarried (Q k i) a b (a.prodCongr (a₀ k)) (b.prodCongr (b₀ k)))
    (hD : ∀ᶠ i in l, (b.toContinuousLinearMap ∘L D ∘L a.symm.toContinuousLinearMap - D') ∘L
      core Q i ∈ approximable G H) :
    b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈ endClass l Q D' fun k =>
      (b₀ k).toContinuousLinearMap ∘L K k ∘L (a₀ k).symm.toContinuousLinearMap := by
  refine ⟨?_, fun k => (hT.2 k).carried (h k)⟩
  filter_upwards [hT.1, hD, eventually_all.2 h] with i h1 h2 h3
  have h4 (k : κ) (u : G) : a.symm ((Q k i).tail u) = (P k i).tail (a.symm u) := by
    have h4 := (h3 k).symm.cut u
    have h5 := (h3 k).symm.glue (0, ((Q k i).cut u).2)
    rw [Pieces.tail_apply, Pieces.tail_apply, h4, ← h5]
    congr 1
    exact Prod.ext (map_zero a.symm) rfl
  have h5 : a.symm.toContinuousLinearMap ∘L core Q i = core P i ∘L a.symm.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun u => by simp [core, h4]
  convert add_mem (mem_approximable_comp (comp_mem_approximable b.toContinuousLinearMap h1)
    a.symm.toContinuousLinearMap) h2 using 1
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, ← h5]
  ext u
  simp

variable [DecidableEq κ] {𝓛 𝓛' : κ → Type*}
  {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)}
  {𝒟 : (∀ k, 𝓛 k) → Set (E →L[ℝ] F)} {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)}
  {σ : (∀ k, 𝓛 k) → BorderFunction E F} {σ₀ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₀ k) (F₀ k)}
  {χ : (∀ k, 𝓛 k) → ∀ k, 𝓛 k → ℤ} {𝒟' : (∀ k, 𝓛' k) → Set (G →L[ℝ] H)}
  {𝒟₀' : ∀ k, 𝓛' k → 𝓛' k → Set (G₀ k →L[ℝ] H₀ k)} {σ' : (∀ k, 𝓛' k) → BorderFunction G H}
  {σ₀' : ∀ k, 𝓛' k → 𝓛' k → BorderFunction (G₀ k) (H₀ k)} {χ' : (∀ k, 𝓛' k) → ∀ k, 𝓛' k → ℤ}
  {g : ∀ k, 𝓛 k → 𝓛' k}

/-- **Coherent signs on two manifolds correspond** to each other up to one sign, which is the same
for all limits, if an isomorphism carries the signs over the cylinders along. -/
theorem HasEnds.exists_isMultiple_carried [Finite κ] [l.NeBot] [CompleteSpace E] [CompleteSpace F]
    (h : HasEnds l P Y 𝒟 𝒟₀) (hσ₀ : ∀ k s t, Orients (𝒟₀ k s t) (σ₀ k s t))
    (hχ : ∀ x k t, χ x k t * χ x k t = 1) (hσ : ∀ x, Orients (𝒟 x) (σ x))
    (hm : ∀ x k t, Multiplies l (P k) (χ x k t) (𝒟 (update x k t)) (σ (update x k t)) (𝒟 x) (σ x)
      (𝒟₀ k (x k) t) (σ₀ k (x k) t))
    (h𝒟' : ∀ x, IsOperatorClass (𝒟' x)) (hσ' : ∀ x, Orients (𝒟' x) (σ' x))
    (hm' : ∀ x k t, Multiplies l (Q k) (χ' x k t) (𝒟' (update x k t)) (σ' (update x k t)) (𝒟' x)
      (σ' x) (𝒟₀' k (x k) t) (σ₀' k (x k) t))
    (hP : ∀ k, ∀ᶠ i in l, (P k i).IsCarried (Q k i) a b (a.prodCongr (a₀ k)) (b.prodCongr (b₀ k)))
    (h𝒟 : ∀ x, ∀ T ∈ 𝒟 x, b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈
      𝒟' fun k => g k (x k))
    (h𝒟₀ : ∀ k s t, ∀ T ∈ 𝒟₀ k s t, (b₀ k).toContinuousLinearMap ∘L T ∘L
      (a₀ k).symm.toContinuousLinearMap ∈ 𝒟₀' k (g k s) (g k t))
    (hs : ∀ k s t, IsMultiple 1 (𝒟₀ k s t) (σ₀ k s t)
      ((σ₀' k (g k s) (g k t)).carried (a₀ k).symm (b₀ k).symm))
    (hχ' : ∀ x k t, χ' (fun k => g k (x k)) k (g k t) = χ x k t) :
    ∃ c, c * c = 1 ∧ ∀ x, IsMultiple c (𝒟 x) (σ x)
      ((σ' fun k => g k (x k)).carried a.symm b.symm) := by
  refine h.exists_isMultiple hσ₀ hχ hσ (fun x => ?_) hm fun x k t => ?_
  · have h1 := (hσ' fun k => g k (x k)).carried (a := a.symm) (b := b.symm) (h𝒟' _)
    exact ⟨fun hS hS' => h1.mul_eq_sign (h𝒟 x _ hS) (h𝒟 x _ hS')⟩
  · have h1 := hm' (fun k => g k (x k)) k (g k t)
    have h2 : update (fun k => g k (x k)) k (g k t) = fun j => g j (update x k t j) :=
      funext fun j => (apply_update g x k t j).symm
    rw [h2, hχ'] at h1
    have h3 := h1.carried (P := Q k) (Q := P k) (a := a.symm) (b := b.symm) (a₁ := a.symm)
      (b₁ := b.symm) (a₂ := (a₀ k).symm) (b₂ := (b₀ k).symm) ((hP k).mono fun i hi => hi.symm)
    intro p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
    obtain ⟨ε, hε, h4⟩ := h3 S₁ S₂ (h𝒟 x _ hS₁) (h𝒟₀ k _ _ _ hS₂) i₁ i₂
    refine ⟨ε, hε, h4.mono fun i hi T hT hTs => (hi T (h𝒟 _ _ hT) hTs).trans ?_⟩
    rw [hs k (x k) t S₂ hS₂ i₂, one_mul]

end FurtherProofs.InstantonKnot
