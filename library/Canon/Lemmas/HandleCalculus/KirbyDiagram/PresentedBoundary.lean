/-
The boundary of a handlebody presented by a framed knot.
-/
import Canon.Kirby.Dotted
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Lemmas.Kirby.TraceUnique

/-!
# The boundary of a handlebody presented by a framed knot

* `HandleCalculus.nonempty_homeomorph_hollowBoundary_of_isSurgery`: the boundary of the trace of a
  framed link without dots that is isotopic to a framed knot is the result of surgery on the knot.
* `HandleCalculus.nonempty_homeomorph_boundary_of_isSurgery`: if a framed link without dots is
  isotopic to a framed knot and presents a manifold with boundary, this boundary is the result of
  surgery on the knot.
-/

open scoped Manifold ContDiff
open Metric

namespace HandleCalculus

variable {k : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {d : Set (Fin k)}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {J : ModelWithCorners ℝ E₁ H₁} {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
  [IsManifold J 1 M] {oM : Manifold.Orientation J M}

/-- The boundary of the trace of a framed link without dots that is isotopic to the framed knot
`L`, along any tube with the framings, is homeomorphic to every result of surgery on `L`. -/
theorem nonempty_homeomorph_hollowBoundary_of_isSurgery (hLL' : L.IsotopicB L') (hd : d = ∅)
    (T : Knot.Tube L'.toLink) (c : Fin k → ℂ) (ε : ℝ) {m : ℕ} (g : Fin m ↪ Fin k)
    (hg : Set.range g = dᶜ)
    (hlk : ∀ i ∉ d, (T.corePair i).sphereLinkingNumber 0 1 = L'.framing i)
    (hM : Kirby.IsSurgery L M oM) :
    Nonempty (M ≃ₜ {x : Kirby.Trace.hollow (fun j => Kirby.attachingMap T (g j)) (c '' d) ε |
      (x : Kirby.Trace fun j => Kirby.attachingMap T (g j)) ∈
        Kirby.Trace.hollowBoundary (fun j => Kirby.attachingMap T (g j)) (c '' d) ε}) := by
  obtain ⟨-, T₀, hT₀, e₀, -⟩ := hM.of_isotopicB (L' := L') hLL'
  obtain ⟨e₁⟩ := Kirby.Trace.nonempty_homeomorph_boundary_of_sphereLinkingNumber_eq T₀ T fun i =>
    (hT₀ i).trans (hlk i (by rw [hd]; exact Set.notMem_empty i)).symm
  have hgs : Function.Surjective g := fun i => by
    have : i ∈ Set.range g := by rw [hg, hd]; simp
    exact this
  have hm : m = k := by
    simpa using Fintype.card_congr (Equiv.ofBijective g ⟨g.injective, hgs⟩)
  subst hm
  obtain ⟨e, -⟩ := hLL'
  have : Subsingleton (Fin m) := e.subsingleton
  set t := fun j => Kirby.attachingMap T (g j) with ht
  have htT : t = Kirby.attachingMap T := funext fun j => by
    rw [ht]; simp [Subsingleton.elim (g j) j]
  set S : Set (Kirby.Trace.hollow t (c '' d) ε) :=
    {x | (x : Kirby.Trace t) ∈ Kirby.Trace.hollowBoundary t (c '' d) ε}
  have hS : Subtype.val '' S = Kirby.Trace.surgeredSphere t := by
    show Subtype.val '' (Subtype.val ⁻¹' Kirby.Trace.hollowBoundary t (c '' d) ε) = _
    rw [Subtype.image_preimage_coe]
    simp only [hd, Set.image_empty]
    refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases hx.2.2 with h' | ⟨p, ⟨a, ha, -⟩, -⟩
      · exact h'
      · exact ha.elim
    · have hmem : x ∈ Kirby.Trace.hollow t ∅ ε := fun p _ =>
        ⟨mem_closedBall_zero_iff.1 p.2, fun a ha => ha.elim⟩
      exact ⟨hmem, hmem, Or.inl hx⟩
  refine ⟨e₀.trans (e₁.trans ?_)⟩
  rw [← htT]
  exact (Homeomorph.setCongr hS).symm.trans
    (Topology.IsEmbedding.subtypeVal.homeomorphImage S).symm

/-- The boundary of a handlebody presented by a framed link without dots that is isotopic to the
framed knot `L` is homeomorphic to every result of surgery on `L`. -/
theorem nonempty_homeomorph_boundary_of_isSurgery (hLL' : L.IsotopicB L') (hd : d = ∅)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I 1 W] {o : Manifold.Orientation I W}
    (h : Kirby.IsDottedPresentation L' d W o) (hne : (I.boundary W).Nonempty)
    (hM : Kirby.IsSurgery L M oM) :
    Nonempty (M ≃ₜ I.boundary W) := by
  obtain ⟨-, T, c, ε, m, g, -, hg, -, hlk, φ, ψ, η, hφ, -, -, -, -, -, -, hend⟩ := h
  rcases hend with ⟨-, hb, -⟩ | ⟨hb, -⟩
  swap
  · exact absurd hb hne.ne_empty
  obtain ⟨e⟩ := nonempty_homeomorph_hollowBoundary_of_isSurgery hLL' hd T c ε g hg hlk hM
  exact ⟨e.trans ((hφ.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hb.symm))⟩

end HandleCalculus
