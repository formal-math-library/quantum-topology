import Canon.Lemmas.Links2.ManifoldSpace.Family

/-!
# Translates of a continuous family of submanifolds

The members of a continuous family of closed submanifolds of a vector space are translated by
vectors that depend continuously on the parameter, as long as it lies in an open set; for the other
parameters the member is empty. The result is a continuous family when the translates move off to
infinity as the parameter leaves the open set.

## Main results

* `Published2.ManifoldSpace.IsContinuousFamily.shift`: translates of a family of submanifolds.
* `Published2.ManifoldSpace.IsStructuredFamily.shift`: translates of a family with structures.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

namespace Published2.ManifoldSpace

variable {P V Y : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Y] {n : ℕ∞} {d : ℕ} {O : Set P} {v : P → V}

theorem isLocalEquation_comp_sub {M : Set V} {x a : V} {c : ℕ} {F : V → Fin c → ℝ}
    (h : IsLocalEquation M (x - a) F) : IsLocalEquation {y | y - a ∈ M} x fun y => F (y - a) := by
  obtain ⟨h1, h2, O, hO, hx, hM⟩ := h
  refine ⟨h1.comp (contDiff_id.sub contDiff_const), ?_, (fun y => y - a) ⁻¹' O,
    hO.preimage (by fun_prop), hx, ?_⟩
  · rwa [fderiv_comp_sub]
  · ext y
    exact Set.ext_iff.1 hM (y - a)

/-- The tangent space of a translated submanifold is the tangent space of the submanifold. -/
theorem tangentSpace_shift [CompleteSpace V] {M : Set V} (hM : IsSubmanifold d M) {x a : V}
    (hx : x - a ∈ M) : tangentSpace {y | y - a ∈ M} x = tangentSpace M (x - a) := by
  obtain ⟨c, F, -, hF⟩ := hM _ hx
  rw [tangentSpace_eq_ker hF hx, tangentSpace_eq_ker (isLocalEquation_comp_sub hF) hx,
    fderiv_comp_sub]

/-- A family of closed submanifolds translated by a vector that depends continuously on the
parameter in an open set, and empty for the other parameters, is a continuous family if the
translates leave every bounded set as the parameter leaves the open set. -/
theorem IsContinuousFamily.shift {M : P → Set V} (h : IsContinuousFamily n d univ M)
    (hO : IsOpen O) (hv : ContinuousOn v O)
    (hev : ∀ p ∉ O, ∀ x : V, ∀ᶠ z : P × V in 𝓝 (p, x), z.1 ∈ O → z.2 - v z.1 ∉ M z.1) :
    IsContinuousFamily n d univ fun p => {x | p ∈ O ∧ x - v p ∈ M p} := by
  have hφ : ContinuousOn (fun z : P × V => (z.1, z.2 - v z.1)) (O ×ˢ univ) :=
    continuousOn_fst.prodMk (continuousOn_snd.sub (hv.comp continuousOn_fst fun _ hz => hz.1))
  refine ⟨fun _ => subset_univ _, fun z hz _ => ?_, fun p x hx => ?_⟩
  · by_cases hp : z.1 ∈ O
    · refine ⟨hp, h.mem_of_mem_closure (z.1, z.2 - v z.1) ?_ trivial⟩
      have hat := hφ.continuousAt ((hO.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)
      refine closure_mono ?_ (hat.continuousWithinAt.mem_closure_image hz)
      rintro _ ⟨w, hw, rfl⟩
      exact hw.2
    · exact absurd (mem_closure_iff_frequently.1 hz) (not_frequently.2 ((hev _ hp z.2).mono
        fun w hw hw' => hw hw'.1 hw'.2))
  · obtain ⟨c, f, hc, hf⟩ := h.exists_isFamilyEquation p _ hx.2
    refine ⟨c, fun p x => f p (x - v p), hc, fun p => (hf.contDiff _).comp
      (contDiff_id.sub contDiff_const), ?_, ?_⟩
    · rw [fderiv_comp_sub]
      exact hf.surjective
    · obtain ⟨N, hN, hM, hd⟩ := hf.exists_nhds
      have hO' : O ×ˢ univ ∈ 𝓝 (p, x) := (hO.prod isOpen_univ).mem_nhds ⟨hx.1, trivial⟩
      refine ⟨(O ×ˢ univ) ∩ (fun z : P × V => (z.1, z.2 - v z.1)) ⁻¹' N,
        inter_mem hO' ((hφ.continuousAt hO').preimage_mem_nhds hN),
        fun z hz => (and_iff_right hz.1.1).trans (hM _ hz.2), fun i hi => ?_⟩
      simp_rw [iteratedFDeriv_comp_sub]
      exact (hd i hi).comp (hφ.mono inter_subset_left) fun z hz => hz.2

omit [NormedSpace ℝ V] [TopologicalSpace Y] in
/-- The submanifold under a translated graph. -/
theorem image_fst_shift {W : Set (V × Y)} {q : Prop} {a : V} :
    Prod.fst '' {z : V × Y | q ∧ (z.1 - a, z.2) ∈ W} = {x | q ∧ x - a ∈ Prod.fst '' W} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz.1, _, hz.2, rfl⟩
  · rintro ⟨hq, ⟨x', y⟩, hz, rfl : x' = _⟩
    exact ⟨(x, y), ⟨hq, hz⟩, rfl⟩

/-- A family of closed submanifolds with structures translated by a vector that depends continuously
on the parameter in an open set, and empty for the other parameters, is a continuous family if the
translates leave every bounded set as the parameter leaves the open set. -/
theorem IsStructuredFamily.shift [CompleteSpace V] {ξ : Y → Submodule ℝ V} {W : P → Set (V × Y)}
    (h : IsStructuredFamily n d univ ξ W) (hO : IsOpen O) (hv : ContinuousOn v O)
    (hev : ∀ p ∉ O, ∀ x : V, ∀ᶠ z : P × V in 𝓝 (p, x), z.1 ∈ O → ∀ y, (z.2 - v z.1, y) ∉ W z.1) :
    IsStructuredFamily n d univ ξ fun p => {z | p ∈ O ∧ (z.1 - v p, z.2) ∈ W p} := by
  refine ⟨fun h1 h2 => h.eq_of_mem h1.2 h2.2, ?_, fun {p x y} hz N hN => ?_, fun {p x y} hz => ?_⟩
  · simp_rw [image_fst_shift]
    exact h.isContinuousFamily.shift hO hv fun p hp x => (hev p hp x).mono
      fun z hz hz1 ⟨⟨x', y⟩, hy, hx'⟩ => hz hz1 y (by rwa [← hx'])
  · have hφ : ContinuousAt (fun z : P × V => (z.1, z.2 - v z.1)) (p, x) :=
      continuousAt_fst.prodMk (continuousAt_snd.sub
        ((hv.continuousAt (hO.mem_nhds hz.1)).comp (f := Prod.fst) continuousAt_fst))
    exact (hφ.eventually (h.eventually_mem hz.2 N hN)).mono fun w hw y' hy' => hw y' hy'.2
  · have hp : p ∈ O := hz.1
    have hx : x - v p ∈ Prod.fst '' W p := ⟨_, hz.2, rfl⟩
    rw [image_fst_shift]
    simp only [hp, true_and]
    rw [tangentSpace_shift (h.isContinuousFamily.isSubmanifold p) hx, h.tangentSpace_eq hz.2]

end Published2.ManifoldSpace
