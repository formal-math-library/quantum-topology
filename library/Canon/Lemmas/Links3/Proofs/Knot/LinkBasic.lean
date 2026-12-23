import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Knot.SplitLink
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.Menasco.SplitColourings
import Canon.Lemmas.Knot.SplitSphere

/-!
# Smooth links of space: period one and period `2π`

Some proofs use links `Canon.Link` whose components are curves of period one; the official links
`Knot.Link` have components of period `2π` and a number of components in their type. The change of
parameter `t ↦ 2πt` (`Knot.Link.toPeriodOne`) identifies the two kinds of links, and under it the
images, the reversal of chosen components, unoriented isotopy and split links correspond.
-/

noncomputable section

open scoped Manifold
open Real

namespace Published3.Links.LinkBasic

variable {n : ℕ}

/-- **Links.** The official links of `ℝ³`, with any number of components, are the same as the links
of period one: the change of parameter `t ↦ 2πt` is a bijection between them that keeps the number
of components and their curves. -/
theorem link_agreement :
    (Function.Bijective fun L : Σ n, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n =>
      L.2.toPeriodOne) ∧
    ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      L.toPeriodOne.numComponents = n ∧
        ∀ (i : Fin n) (t : ℝ), L.toPeriodOne.curve i t = L i (2 * π * t) := by
  refine ⟨Function.bijective_iff_has_inverse.2
    ⟨fun M => ⟨M.numComponents, Knot.Link.ofPeriodOne M (Equiv.refl _)⟩, fun L => ?_, fun M => ?_⟩,
    fun n L => ⟨rfl, fun i t => rfl⟩⟩
  · exact Sigma.ext rfl (heq_of_eq (Knot.Link.ofPeriodOne_toPeriodOne L.2))
  · exact Knot.Link.toPeriodOne_ofPeriodOne M

/-- **Knots.** The official parametrized knots of `ℝ³`, the links with one component, are the same
as the knots of period one: the change of parameter `t ↦ 2πt` is a bijection between them. -/
theorem knot_agreement :
    (Function.Bijective fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 =>
      K.toPeriodOneKnot) ∧
    ∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ),
      K.toPeriodOneKnot.curve t = K 0 (2 * π * t) := by
  refine ⟨⟨fun K K' h => ?_, fun K => ?_⟩, fun K t => rfl⟩
  · have h' : K.toPeriodOne = K'.toPeriodOne := congrArg Subtype.val h
    have h2 := link_agreement.1.1 (a₁ := ⟨1, K⟩) (a₂ := ⟨1, K'⟩) h'
    exact eq_of_heq (Sigma.mk.inj h2).2
  · obtain ⟨M, hM⟩ := K
    obtain ⟨⟨m, L⟩, rfl⟩ := link_agreement.1.2 M
    obtain rfl : m = 1 := hM
    exact ⟨L, rfl⟩

/-- **Image of a link.** The change of parameter keeps the subset of `ℝ³` that a link covers. -/
theorem image_agreement (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toPeriodOne.image = L.carrier :=
  Knot.Link.image_toPeriodOne L

/-- **Reversal of components.** Reversing the components picked out by `ε` commutes with the change
of parameter. -/
theorem reverseComponents_agreement (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (ε : Fin n → Bool) :
    L.toPeriodOne.reverseComponents ε = (L.reorient ε).toPeriodOne :=
  (Knot.Link.toPeriodOne_reorient L ε).symm

/-- **Isotopy of unoriented links.** Two links are equivalent as unoriented links with unnumbered
components exactly when their forms of period one are isotopic as unoriented links. -/
theorem isIsotopicUnoriented_agreement (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toPeriodOne.IsIsotopicUnoriented L'.toPeriodOne ↔ L.UnorientedEquivalent L' :=
  Knot.Link.isIsotopicUnoriented_toPeriodOne_iff

/-- **Split links.** A link can be moved so that a plane separates some of its components from the
others exactly when it can be moved so that a round sphere does. -/
theorem isSplit_agreement (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toPeriodOne.IsSplit ↔ L.IsSplitLink := by
  classical
  constructor
  · rintro ⟨M, hM, r, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩, h⟩
    obtain ⟨e, he⟩ := Knot.Link.exists_isotopicB_ofPeriodOne hM
    have hs : (Knot.Link.ofPeriodOne M e).IsSplitLink := by
      refine Knot.Link.isSplitLink_of_forall_inner_lt (EuclideanSpace.single 0 1) 0
        {i | r (e i) = true} ⟨e.symm i₀, by simpa using hi₀⟩ ⟨e.symm i₁, by simp [hi₁]⟩
        (fun i hi t => ?_) fun i hi t => ?_
      · have := h (e i) ((2 * π)⁻¹ * t)
        rw [if_pos (show r (e i) = true from hi)] at this
        simpa [EuclideanSpace.inner_single_left] using this
      · have := h (e i) ((2 * π)⁻¹ * t)
        rw [if_neg (show ¬r (e i) = true from hi)] at this
        simpa [EuclideanSpace.inner_single_left] using this
    obtain ⟨L', p, ρ, S, h', hS⟩ := hs
    exact ⟨L', p, ρ, S, he.trans h', hS⟩
  · intro h
    obtain ⟨L₂, S, c, hiso, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩, hin, hout⟩ := h.exists_isotopicB_slab
    have hd : ∀ i t, deriv (fun s => L₂ i s + -c • EuclideanSpace.single 0 (1 : ℝ)) t ≠ 0 :=
      fun i t => by
        rw [deriv_add_const]
        exact L₂.deriv_ne_zero i t
    let L₃ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := Knot.Link.ofContDiff
      (fun i s => L₂ i s + -c • EuclideanSpace.single 0 (1 : ℝ))
      (fun i => (L₂.contDiff i).add contDiff_const) (fun i t => by simp only [L₂.periodic i t]) hd
      fun i j s t h => L₂.injective (add_right_cancel h)
    have h3 : L.IsotopicB L₃ := hiso.trans (Knot.Link.isotopic_of_translation
      (-c • EuclideanSpace.single 0 (1 : ℝ)) fun i t => rfl)
    refine ⟨L₃.toPeriodOne, Knot.Link.isIsotopic_toPeriodOne h3, fun i => decide (i ∉ S),
      ⟨i₁, by simpa using hi₁⟩, ⟨i₀, by simpa using hi₀⟩, fun i t => ?_⟩
    have hv : L₃.toPeriodOne.curve i t 0 = L₂ i (2 * π * t) 0 - c := by
      change (L₂ i (2 * π * t) + -c • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0 = _
      simp [sub_eq_add_neg]
    by_cases hi : i ∈ S
    · have := hin i hi (2 * π * t)
      rw [if_neg (by simpa using hi), hv]
      linarith
    · have := hout i hi (2 * π * t)
      rw [if_pos (by simpa using hi), hv]
      linarith

end Published3.Links.LinkBasic
