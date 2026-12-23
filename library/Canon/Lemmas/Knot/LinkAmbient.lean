/-
Ambient isotopy of oriented links given by closed curves: first properties.
-/
import Canon.Knot.TameLink
import Canon.Knot.Ambient
import Canon.Lemmas.Topology.CircleOrderIso
import Canon.Lemmas.Topology.Isotopy
import Canon.Lemmas.Knot.IsotopyExtensionSphere

/-!
# Ambient isotopy of oriented links: first properties

The relation `Knot.OrientedLinkAmbientIsotopic` between families of closed curves is an
equivalence relation; it does not see the numbering of the components nor the place where the
parameter of a component starts; it is carried along homeomorphisms of the ambient space and it
implies ambient isotopy of the images.  Related families are continuous, periodic and embedded
together.  On a sphere, isotopic smooth links, and more generally equivalent smooth links, are
ambient isotopic as oriented links, by the isotopy extension theorem.

## Main results

* `Knot.OrientedLinkAmbientIsotopic.refl`, `Knot.OrientedLinkAmbientIsotopic.symm`,
  `Knot.OrientedLinkAmbientIsotopic.trans`: an equivalence relation.
* `Knot.OrientedLinkAmbientIsotopic.reindex`, `Knot.OrientedLinkAmbientIsotopic.shift`,
  `Knot.OrientedLinkAmbientIsotopic.reparam`: the numbering of the components, the starting
  points of the parameters and the parametrizations in a given direction do not matter.
* `Knot.OrientedLinkAmbientIsotopic.of_isotopic`: a homeomorphism isotopic to the identity carries
  a family to a related one.
* `Knot.OrientedLinkAmbientIsotopic.comp_homeomorph`: transport along a homeomorphism.
* `Knot.OrientedLinkAmbientIsotopic.ambientIsotopic`: the unions of the images are ambient
  isotopic.
* `Knot.OrientedLinkAmbientIsotopic.periodic`, `Knot.OrientedLinkAmbientIsotopic.continuous`,
  `Knot.OrientedLinkAmbientIsotopic.injective`: periodicity, continuity and embeddedness pass from
  one family to the other.
* `Knot.Link.IsotopicB.orientedLinkAmbientIsotopic`,
  `Knot.Link.Equivalent.orientedLinkAmbientIsotopic`: isotopic, and equivalent, smooth links of a
  sphere are ambient isotopic as oriented links.
* `Knot.Link.IsotopicB.orientedLinkAmbientIsotopic_sphere`,
  `Knot.Link.Equivalent.orientedLinkAmbientIsotopic_sphere`: the case of the 3-sphere.
-/

open scoped Manifold

namespace Knot

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {l : ℕ}

namespace OrientedLinkAmbientIsotopic

/-- Every family of closed curves is ambient isotopic to itself as an oriented link. -/
theorem refl (γ : Fin l → ℝ → M) : OrientedLinkAmbientIsotopic γ γ :=
  ⟨Homeomorph.refl M, Equiv.refl _, fun _ => OrderIso.refl ℝ, Homeomorph.IsotopicB.refl _,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Ambient isotopy of oriented links is symmetric. -/
theorem symm {γ γ' : Fin l → ℝ → M} (h : OrientedLinkAmbientIsotopic γ γ') :
    OrientedLinkAmbientIsotopic γ' γ := by
  obtain ⟨g, σ, θ, hg, hθ, h⟩ := h
  refine ⟨g.symm, σ.symm, fun j => (θ (σ.symm j)).symm, ?_, fun j s => ?_, fun j s => ?_⟩
  · have h1 : ((Homeomorph.refl M).trans g.symm).IsotopicB (g.trans g.symm) :=
      hg.trans_homeomorph (Homeomorph.IsotopicB.refl g.symm)
    have e1 : (Homeomorph.refl M).trans g.symm = g.symm := by
      ext x
      rfl
    have e2 : g.trans g.symm = Homeomorph.refl M := by
      ext x
      simp
    rw [e1, e2] at h1
    exact h1.symm
  · exact Circle.orderIso_symm_add_two_pi (hθ (σ.symm j)) s
  · rw [g.symm_apply_eq, h, Equiv.apply_symm_apply, OrderIso.apply_symm_apply]

/-- Ambient isotopy of oriented links is transitive. -/
theorem trans {γ γ' γ'' : Fin l → ℝ → M} (h : OrientedLinkAmbientIsotopic γ γ')
    (h' : OrientedLinkAmbientIsotopic γ' γ'') : OrientedLinkAmbientIsotopic γ γ'' := by
  obtain ⟨g, σ, θ, hg, hθ, h⟩ := h
  obtain ⟨g', σ', θ', hg', hθ', h'⟩ := h'
  refine ⟨g.trans g', σ.trans σ', fun i => (θ i).trans (θ' (σ i)), ?_, fun i t => ?_,
    fun i t => ?_⟩
  · exact hg.trans_homeomorph hg'
  · simp [hθ, hθ']
  · simp [h, h']

/-- The numbering of the components does not matter: a family of closed curves is ambient
isotopic, as an oriented link, to the family with its components permuted. -/
theorem reindex (γ : Fin l → ℝ → M) (σ : Equiv.Perm (Fin l)) :
    OrientedLinkAmbientIsotopic γ fun i => γ (σ i) :=
  ⟨Homeomorph.refl M, σ.symm, fun _ => OrderIso.refl ℝ, Homeomorph.IsotopicB.refl _,
    fun _ _ => rfl, fun i t => by simp⟩

/-- The starting point of the parameter of a component does not matter: a family of closed curves
is ambient isotopic, as an oriented link, to the family with the parameter of each component
shifted by a constant. -/
theorem shift (γ : Fin l → ℝ → M) (c : Fin l → ℝ) :
    OrientedLinkAmbientIsotopic γ fun i t => γ i (t + c i) :=
  ⟨Homeomorph.refl M, Equiv.refl _, fun i => OrderIso.addRight (-c i),
    Homeomorph.IsotopicB.refl _, fun i t => by simp [add_right_comm], fun i t => by simp⟩

/-- The parametrization of a component matters only through its direction: composing each
component with an increasing bijection of the line that commutes with the translation by `2π`
gives an ambient isotopic oriented link. -/
theorem reparam (γ : Fin l → ℝ → M) (θ : Fin l → ℝ ≃o ℝ)
    (hθ : ∀ i t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi) :
    OrientedLinkAmbientIsotopic γ fun i t => γ i (θ i t) :=
  ⟨Homeomorph.refl M, Equiv.refl _, fun i => (θ i).symm, Homeomorph.IsotopicB.refl _,
    fun i t => Circle.orderIso_symm_add_two_pi (hθ i) t, fun i t => by simp⟩

/-- A homeomorphism of the ambient space isotopic to the identity carries a family of closed
curves to a family that is ambient isotopic to it as an oriented link. -/
theorem of_isotopic {g : M ≃ₜ M} (hg : (Homeomorph.refl M).IsotopicB g) (γ : Fin l → ℝ → M) :
    OrientedLinkAmbientIsotopic γ fun i t => g (γ i t) :=
  ⟨g, Equiv.refl _, fun _ => OrderIso.refl ℝ, hg, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A homeomorphism between two ambient spaces carries oriented links that are ambient isotopic
to oriented links that are ambient isotopic. -/
theorem comp_homeomorph {γ γ' : Fin l → ℝ → M} (h : OrientedLinkAmbientIsotopic γ γ')
    (e : M ≃ₜ N) :
    OrientedLinkAmbientIsotopic (fun i t => e (γ i t)) fun i t => e (γ' i t) := by
  obtain ⟨g, σ, θ, hg, hθ, h⟩ := h
  refine ⟨(e.symm.trans g).trans e, σ, θ, ?_, hθ, fun i t => ?_⟩
  · have h1 : ((e.symm.trans (Homeomorph.refl M)).trans e).IsotopicB ((e.symm.trans g).trans e) :=
      ((Homeomorph.IsotopicB.refl e.symm).trans_homeomorph hg).trans_homeomorph
        (Homeomorph.IsotopicB.refl e)
    have e1 : (e.symm.trans (Homeomorph.refl M)).trans e = Homeomorph.refl N := by
      ext x
      simp
    rwa [e1] at h1
  · simp [h]

/-- Oriented links that are ambient isotopic have ambient isotopic images: the unions of the
images of the components are carried onto each other by the end of an isotopy of the ambient
space. -/
theorem ambientIsotopic {γ γ' : Fin l → ℝ → M} (h : OrientedLinkAmbientIsotopic γ γ') :
    AmbientIsotopic (⋃ i, Set.range (γ i)) (⋃ i, Set.range (γ' i)) := by
  obtain ⟨g, σ, θ, hg, -, h⟩ := h
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopic_iff.1 hg
  refine ⟨fun t => (hF t).homeomorph _, ?_, ?_, ?_⟩
  · exact F.continuous
  · ext x
    exact h0 x
  · ext y
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨x, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨σ i, θ i t, ((h1 _).trans (h i t)).symm⟩
    · rintro ⟨j, s, rfl⟩
      refine ⟨γ (σ.symm j) ((θ (σ.symm j)).symm s), ⟨_, _, rfl⟩, (h1 _).trans ?_⟩
      rw [h, Equiv.apply_symm_apply, OrderIso.apply_symm_apply]

/-- If the components of an oriented link have period `2π`, so have those of an oriented link
ambient isotopic to it. -/
theorem periodic {γ γ' : Fin l → ℝ → M} (h : OrientedLinkAmbientIsotopic γ γ')
    (hγ : ∀ i, Function.Periodic (γ i) (2 * Real.pi)) (j : Fin l) :
    Function.Periodic (γ' j) (2 * Real.pi) := by
  obtain ⟨g, σ, θ, -, hθ, h⟩ := h
  intro s
  obtain ⟨i, rfl⟩ := σ.surjective j
  obtain ⟨t, rfl⟩ := (θ i).surjective s
  rw [← hθ, ← h, ← h, hγ i t]

/-- If the components of an oriented link are continuous curves, so are those of an oriented
link ambient isotopic to it. -/
theorem continuous {γ γ' : Fin l → ℝ → M} (h : OrientedLinkAmbientIsotopic γ γ')
    (hγ : ∀ i, Continuous (γ i)) (j : Fin l) : Continuous (γ' j) := by
  obtain ⟨g, σ, θ, -, -, h⟩ := h
  obtain ⟨i, rfl⟩ := σ.surjective j
  have e : γ' (σ i) = fun s => g (γ i ((θ i).symm s)) := by
    funext s
    rw [h, OrderIso.apply_symm_apply]
  rw [e]
  exact g.continuous.comp ((hγ i).comp (θ i).symm.continuous)

/-- If the components of an oriented link are embedded circles, pairwise disjoint (two parameters
have the same image only on the same component, and only if they differ by a multiple of `2π`),
the same holds for an oriented link ambient isotopic to it. -/
theorem injective {γ γ' : Fin l → ℝ → M} (h : OrientedLinkAmbientIsotopic γ γ')
    (hγ : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (i j : Fin l) (s t : ℝ) (hst : γ' i s = γ' j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨g, σ, θ, -, hθ, h⟩ := h
  obtain ⟨i, rfl⟩ := σ.surjective i
  obtain ⟨j, rfl⟩ := σ.surjective j
  obtain ⟨s, rfl⟩ := (θ i).surjective s
  obtain ⟨t, rfl⟩ := (θ j).surjective t
  rw [← h, ← h] at hst
  obtain ⟨rfl, k, hk⟩ := hγ i j s t (g.injective hst)
  refine ⟨rfl, k, ?_⟩
  have e : s = t + k * (2 * Real.pi) := by linarith
  rw [e, Circle.map_add_intCast_mul (hθ i)]
  ring

end OrientedLinkAmbientIsotopic

/-! ### Smooth links of a sphere -/

namespace Link

open Metric Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {m : ℕ}

/-- **Isotopic smooth links of a sphere are ambient isotopic as oriented links**: by the isotopy
extension theorem the isotopy of the links is the restriction of an isotopy of the sphere. -/
theorem IsotopicB.orientedLinkAmbientIsotopic {L L' : Link (𝓡 n) (sphere (0 : E) 1) m}
    (h : L.IsotopicB L') : OrientedLinkAmbientIsotopic L.toFun L'.toFun := by
  obtain ⟨φ, hφ1, -, hφ0, hφ⟩ := h.exists_homeomorph_family_sphere
  refine ⟨φ 1, Equiv.refl _, fun _ => OrderIso.refl ℝ, ?_, fun _ _ => rfl, fun i t => hφ i t⟩
  have hc : Continuous fun p : unitInterval × sphere (0 : E) 1 => φ (p.1 : ℝ) p.2 :=
    hφ1.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  refine Homeomorph.isotopic_iff.2 ⟨⟨_, hc⟩, fun x => ?_, fun x => ?_, fun t => ?_⟩
  · simpa using hφ0 x
  · simp
  · exact (φ (t : ℝ)).isHomeomorph

/-- **Equivalent smooth links of a sphere are ambient isotopic as oriented links**: the numbering
of the components is forgotten on both sides. -/
theorem Equivalent.orientedLinkAmbientIsotopic {L L' : Link (𝓡 n) (sphere (0 : E) 1) m}
    (h : L.Equivalent L') : OrientedLinkAmbientIsotopic L.toFun L'.toFun := by
  obtain ⟨σ, h⟩ := h
  exact (OrientedLinkAmbientIsotopic.reindex L.toFun σ).trans h.orientedLinkAmbientIsotopic

/-- Isotopic smooth links of the 3-sphere are ambient isotopic as oriented links. -/
theorem IsotopicB.orientedLinkAmbientIsotopic_sphere
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (h : L.IsotopicB L') :
    OrientedLinkAmbientIsotopic L.toFun L'.toFun := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact h.orientedLinkAmbientIsotopic

/-- Equivalent smooth links of the 3-sphere are ambient isotopic as oriented links. -/
theorem Equivalent.orientedLinkAmbientIsotopic_sphere
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (h : L.Equivalent L') :
    OrientedLinkAmbientIsotopic L.toFun L'.toFun := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact h.orientedLinkAmbientIsotopic

end Link

end Knot
