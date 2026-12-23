/-
The perturbation terms over the families of metrics of a cube vary smoothly.
-/
import Canon.InstantonFloer.CubeFamily
import Canon.Lemmas.ComplementaryLemmas.InstantonFamilies.GradientFamily
import Canon.Lemmas.FurtherProofs.SingularCube.VariationSum

/-!
# Smooth perturbation terms over the families of a cube

On the static slices over a vertex the functions of a pair of vertices are the perturbation of the
vertex with a smooth factor, and a smooth secondary perturbation, which both vanish where a piece is
in progress.  So the gradients vary smoothly with the translations and the time.

## Main results

* `FurtherProofs.SingularCube.eventually_sliceVertex_eq`
* `FurtherProofs.SingularCube.isSmoothTermAt_staticPerturbation`
-/

open SingularInstanton TranslationFamily Metric Filter
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.SingularCube

variable {N : ℕ} {v u : Fin N → Fin 2} {τ : Fin N → ℝ} {t : ℝ}

/-- Near a static slice all static slices have the same vertex. -/
theorem eventually_sliceVertex_eq (h : IsStatic (differing v u) τ t) :
    ∀ᶠ q in 𝓝 (τ, t), IsStatic (differing v u) q.1 q.2 →
      sliceVertex v u q.1 q.2 = sliceVertex v u τ t := by
  have key (i) (hi : i ∈ differing v u) : ∀ᶠ q : (Fin N → ℝ) × ℝ in 𝓝 (τ, t),
      (q.2 ≤ q.1 i ∨ q.1 i + 1 ≤ q.2) → (q.2 ≤ q.1 i ↔ t ≤ τ i) := by
    rcases h i hi with h | h
    · filter_upwards [(isOpen_lt (f := fun q : (Fin N → ℝ) × ℝ => q.2) (g := fun q => q.1 i + 1)
        (by fun_prop) (by fun_prop)).mem_nhds (show t < τ i + 1 by linarith)] with q hq hs
      exact iff_of_true (hs.resolve_right (not_le.2 hq)) h
    · filter_upwards [(isOpen_lt (f := fun q : (Fin N → ℝ) × ℝ => q.1 i) (g := fun q => q.2)
        (by fun_prop) (by fun_prop)).mem_nhds (show τ i < t by linarith)] with q hq _
      exact iff_of_false (not_le.2 hq) (by linarith)
  filter_upwards [(differing v u).eventually_all.2 key] with q hq hs
  funext i
  by_cases hi : i ∈ differing v u
  · simp only [sliceVertex, hq i hi (hs i hi)]
  · have e : v i = u i := by simpa [differing] using hi
    rw [sliceVertex, sliceVertex, e, ite_self, ite_self]

variable {n : (Fin N → Fin 2) → ℕ}
  {Γ : ∀ s, ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n s)} {M : (Fin N → Fin 2) → Form}
  (a : ∀ s, AuxData (Γ s) (M s)) {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin N → ℝ) → Gram4}
  {f : (Fin N → ℝ) → ℝ → Form → ℝ}

/-- **The perturbation terms of a pair of vertices** vary smoothly with the translations and the
time. -/
theorem isSmoothTermAt_staticPerturbation
    (hW : ∀ τ t, IsStatic (differing v u) τ t → W τ t = (Γ (sliceVertex v u τ t)).complement ∧
      ∀ x ∈ W τ t, G τ t x = productGram ((a (sliceVertex v u τ t)).metric x))
    (hf : ∀ s, HasCollarForm (Γ s).complement (a s).metric (M s) (a s).perturbation v u s f)
    (τ : Fin N → ℝ) (t : ℝ) : IsSmoothTermAt W G
      (staticPerturbation (fun s => (Γ s).complement) (fun s => (a s).metric) v u f) τ t := by
  by_cases h : IsStatic (differing v u) τ t
  swap
  · refine .inl ?_
    simp only [IsStatic, not_forall, not_or, not_le] at h
    obtain ⟨i, hi, h1, h2⟩ := h
    filter_upwards [(isOpen_lt (f := fun q : (Fin N → ℝ) × ℝ => q.1 i) (g := fun q => q.2)
      (by fun_prop) (by fun_prop)).mem_nhds h1, (isOpen_lt (f := fun q : (Fin N → ℝ) × ℝ => q.2)
        (g := fun q => q.1 i + 1) (by fun_prop) (by fun_prop)).mem_nhds h2] with q h3 h4 B k x _
    have h5 : ¬IsStatic (differing v u) q.1 q.2 := fun h =>
      (h i hi).elim (not_le.2 h3) (not_le.2 h4)
    rw [staticPerturbation, if_neg h5]
    rfl
  set s := sliceVertex v u τ t
  refine .inr ⟨n s, Γ s, M s, a s, hW τ t h, fun B hB k x hx => ?_⟩
  rw [(hW τ t h).1] at hx
  obtain ⟨F, C, hF, φ, π, ⟨hφ, hπ⟩, H⟩ := hf s
  have hG : IsOrbifoldMetric (Γ s) (a s).metric := (a s).isAdmissible.2.2.1
  have hM : IsSingularModel (Γ s) (M s) := (a s).isAdmissible.2.2.2.2.2.1
  have hU := (Γ s).isClosed_singularSet.isOpen_compl
  have hV := (Γ s).complement_eq_inter
  let r (q : (Fin N → ℝ) × ℝ) (B : Form) : ℝ := ∑' i, π q i / C i * F i B
  have h1 (k : Fin 3) : ContDiff ℝ ∞ fun q => variation (Γ s).complement (r q) B k x :=
    (ComplementaryLemmas.contMDiff_variation hG hM hF hπ.contMDiff (f := r) (fun _ _ _ => rfl) hB k
      hx).contDiff
  have h2 : ContDiff ℝ ∞ fun q => starTwo (a s).metric (φ q • variation (Γ s).complement
      (a s).perturbation B + variation (Γ s).complement (r q) B) k x := by
    simp only [starTwo, Pi.add_apply, Pi.smul_apply]
    fun_prop
  refine h2.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [eventually_sliceVertex_eq h] with q hq
  by_cases hs : IsStatic (differing v u) q.1 q.2
  · rw [staticPerturbation, if_pos hs, hq hs]
    refine congrFun (congrFun (congrArg (starTwo _) ?_) k) x
    have h3 : (fun i => π q i / C i) ∈ perturbationSequences C := by
      refine ((lp.memℓp (π q)).summable (by simp)).congr fun i => ?_
      simp [abs_div, abs_of_pos (hF.1 i), mul_div_cancel₀ _ (hF.1 i).ne']
    have h4 := ComplementaryLemmas.isVariation_tsum hG hM hF hB h3 (f := r q) fun _ _ => rfl
    have h5 := ComplementaryLemmas.isVariation_tsum hG hM hF hB h3
      (f := fun B => f q.1 q.2 B - φ q * (a s).perturbation B) fun B hB =>
        ((H q.1 q.2).2.2 hs (hq hs) B hB).tsum_eq.symm
    have h6 := variation_smul_add_smul hU hV ⟨_, h5⟩
      ((a s).isAdmissible.2.2.2.2.1 B hB).1 1 (φ q)
    simp only [one_mul, sub_add_cancel, one_smul] at h6
    rw [h6, h5.variation_eq hU hV, h4.variation_eq hU hV, add_comm]
  · have h3 := (H q.1 q.2).1 hs
    have h4 : r q = fun _ => 0 := funext fun B => by simp [r, h3.2]
    rw [staticPerturbation, if_neg hs, h3.1, h4, variation_const hU hV]
    simp [starTwo]

end FurtherProofs.SingularCube
