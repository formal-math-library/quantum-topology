/-
Smooth functions with given values on a closed set.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Functions given on components

A function on a closed set of a manifold that near each point comes from a smooth function extends
to a smooth function on the manifold.  If the components of the set are open in it, functions can
be chosen on each of them.

## Main results

* `FurtherProofs.PropertyP.exists_contMDiff_eqOn`
* `FurtherProofs.PropertyP.exists_contMDiff_of_components`
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K O : Set M}

/-- **Extension from a closed set.** A function that near each point of a closed set is smooth there
has the values of a smooth function, zero off a neighbourhood of the set. -/
theorem exists_contMDiff_eqOn (hK : IsClosed K) (hO : O ∈ 𝓝ˢ K) {f : M → F}
    (hf : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ g : M → F, ContMDiffOn I 𝓘(ℝ, F) ∞ g U ∧ EqOn g f (K ∩ U)) :
    ∃ g : M → F, ContMDiff I 𝓘(ℝ, F) ∞ g ∧ EqOn g f K ∧ ∀ x ∉ O, g x = 0 := by
  suffices ∃ g : C^∞⟮I, M; 𝓘(ℝ, F), F⟯, ∀ x, (x ∈ K → g x = f x) ∧ (x ∉ O → g x = 0) by
    obtain ⟨g, hg⟩ := this
    exact ⟨g, g.contMDiff, fun x hx => (hg x).1 hx, fun x hx => (hg x).2 hx⟩
  refine exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) I
    (t := fun x => {v : F | (x ∈ K → v = f x) ∧ (x ∉ O → v = 0)}) (fun x => ?_) fun x => ?_
  · intro v hv w hw a b _ _ hab
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [hv.1 hx, hw.1 hx, ← add_smul, hab, one_smul]
    · rw [hv.2 hx, hw.2 hx, smul_zero, smul_zero, add_zero]
  · by_cases hx : x ∈ K
    · obtain ⟨U, hU, g, hg, hgf⟩ := hf x hx
      exact ⟨U ∩ O, inter_mem hU (mem_nhdsSet_iff_forall.1 hO x hx), g, hg.mono inter_subset_left,
        fun y hy => ⟨fun hyK => hgf ⟨hyK, hy.1⟩, fun h => absurd hy.2 h⟩⟩
    · exact ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx, 0, contMDiffOn_const,
        fun y hy => ⟨fun h => absurd h hy, fun _ => rfl⟩⟩

/-- **Functions chosen on components.** If the components of a closed set are open in it and for
each of them there is a function, smooth near it, with a property that only depends on the values on
the component, then one smooth function has these properties. -/
theorem exists_contMDiff_of_components (hK : IsClosed K) (hO : O ∈ 𝓝ˢ K)
    (hcomp : ∀ x ∈ K, connectedComponentIn K x ∈ 𝓝[K] x) {Q : Set M → (M → F) → Prop}
    (hQ : ∀ {C : Set M} {f g : M → F}, EqOn f g C → Q C f → Q C g)
    (hf : ∀ x ∈ K, ∃ f : M → F, (∀ y ∈ connectedComponentIn K x, ∃ U ∈ 𝓝 y,
      ContMDiffOn I 𝓘(ℝ, F) ∞ f U) ∧ Q (connectedComponentIn K x) f) :
    ∃ f : M → F, ContMDiff I 𝓘(ℝ, F) ∞ f ∧ (∀ x ∉ O, f x = 0) ∧
      ∀ x ∈ K, Q (connectedComponentIn K x) f := by
  have h1 : ∀ C : Set M, ∃ f : M → F, ∀ x ∈ K, connectedComponentIn K x = C →
      (∀ y ∈ C, ∃ U ∈ 𝓝 y, ContMDiffOn I 𝓘(ℝ, F) ∞ f U) ∧ Q C f := fun C => by
    by_cases hC : ∃ x ∈ K, connectedComponentIn K x = C
    · obtain ⟨x, hx, rfl⟩ := hC
      obtain ⟨f, hf⟩ := hf x hx
      exact ⟨f, fun _ _ _ => hf⟩
    · exact ⟨0, fun x hx hxC => absurd ⟨x, hx, hxC⟩ hC⟩
  choose f hf using h1
  obtain ⟨g, hg, hgf, hgO⟩ := exists_contMDiff_eqOn (I := I) hK hO
    (f := fun x => f (connectedComponentIn K x) x) fun x hx => by
      obtain ⟨U, hU, hfU⟩ := (hf _ x hx rfl).1 x (mem_connectedComponentIn hx)
      obtain ⟨V, hV, hVK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hcomp x hx)
      refine ⟨U ∩ V, inter_mem hU hV, _, hfU.mono inter_subset_left, fun y hy => ?_⟩
      rw [connectedComponentIn_eq (hVK ⟨hy.2.2, hy.1⟩)]
  refine ⟨g, hg, hgO, fun x hx => hQ (fun y hy => ?_) (hf _ x hx rfl).2⟩
  rw [hgf (connectedComponentIn_subset K x hy), connectedComponentIn_eq hy]

end FurtherProofs.PropertyP
