/-
The part of a regular covering over the interior of an oriented manifold.
-/
import Canon.Lemmas.FurtherNotions.LocalPreservation.Covering
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverOrientation
import Canon.Lemmas.MixedLemmas.HalfSolvable.IntersectionNumber
import Canon.Topology.Covering.Deck

/-!
# The interior of a regular covering

Let `p : E → W` be a regular covering with connected total space.  Over every subset of the base it
is the quotient by the covering transformations.  If `W` is an oriented manifold with boundary and
`p` preserves orientation near the points, the orientation of the interior of `E` on chains is
pulled back from the interior of `W`.

## Main results

* `FurtherNotions.Wall.exists_isAddQuotientCoveringMap`: the part over a subset.
* `FurtherNotions.Wall.exists_pullbackOrientation`: the orientation.
-/

open AlgebraicTopology Set Topology TopManifold MixedLemmas MixedLemmas.HalfSolvable

/-- Two orientations with a common chain at every point are equal. -/
theorem AlgebraicTopology.IsOrientation.eq_of_exists {M : Type} [TopologicalSpace M] {n : ℕ}
    {O O' : singularChain M n → M → Prop} (hO : IsOrientation O) (hO' : IsOrientation O')
    (h : ∀ x, ∃ z, O z x ∧ O' z x) : O = O' := by
  funext z x
  obtain ⟨z₀, hz₀, hz₀'⟩ := h x
  exact propext ⟨fun hz => hO'.of_homologousRel hz₀' (hO.homologousRel hz₀ hz),
    fun hz => hO.of_homologousRel hz₀ (hO'.homologousRel hz₀' hz)⟩

namespace FurtherNotions.Wall

/-- **The part of a regular covering over a subset** of the base is the quotient by the covering
transformations. -/
theorem exists_isAddQuotientCoveringMap {E W : Type*} [TopologicalSpace E] [TopologicalSpace W]
    [PreconnectedSpace E] {p : E → W} (hp : IsNormalCovering p) (hs : Function.Surjective p)
    {S : Set W} {N : Set E} (hN : N = p ⁻¹' S) :
    ∃ _ : AddAction (Additive (deckTransformations p)) N,
      IsAddQuotientCoveringMap (fun e : N => (⟨p e, hN.le e.2⟩ : S))
        (Additive (deckTransformations p)) ∧
      ∀ (τ : deckTransformations p) (e : N),
        ((Additive.ofMul τ +ᵥ e : N) : E) = (τ : E ≃ₜ E) e := by
  subst hN
  let act : AddAction (Additive (deckTransformations p)) (p ⁻¹' S) :=
    { vadd := fun τ e => ⟨(τ.toMul : E ≃ₜ E) e, by
        have h : p ((τ.toMul : E ≃ₜ E) e) = p e := congrFun τ.toMul.2 e.1
        exact (congrArg (· ∈ S) h).mpr e.2⟩
      zero_vadd := fun _ => rfl
      add_vadd := fun _ _ _ => rfl }
  refine ⟨act, (isAddQuotientCoveringMap_iff_isCoveringMap_and _ _).2
    ⟨hp.isCoveringMap.restrictPreimage S, restrictPreimage_surjective S hs,
      ⟨fun τ => ((τ.toMul : E ≃ₜ E).continuous.comp continuous_subtype_val).subtype_mk _⟩,
      ⟨fun σ τ e h => ?_⟩, fun {a b} => ?_⟩, fun τ e => rfl⟩
  · refine Subtype.ext (Homeomorph.ext (congrFun (hp.isCoveringMap.eq_of_comp_eq
      (σ.toMul : E ≃ₜ E).continuous (τ.toMul : E ≃ₜ E).continuous
      (σ.toMul.2.trans τ.toMul.2.symm) e.1 (congrArg Subtype.val h))))
  · refine Subtype.ext_iff.trans ⟨fun h => ?_, fun ⟨τ, hτ⟩ => ?_⟩
    · obtain ⟨f, hf, hfa⟩ := hp.exists_deck b.1 a.1 h.symm
      exact ⟨Additive.ofMul ⟨f, hf⟩, Subtype.ext hfa⟩
    · exact hτ ▸ congrFun τ.toMul.2 b.1

/-- **The orientation of a covering on chains.**  If a local homeomorphism preserves orientation
near the points, the orientation of the interior on chains is pulled back. -/
theorem exists_pullbackOrientation {E W : Type} [TopologicalSpace E] [TopologicalSpace W] {k : ℕ}
    (hk : 0 < k) (hE : IsTopologicalManifold (k + k) E) (hW : IsTopologicalManifold (k + k) W)
    {p : C(E, W)} (hp : IsLocalHomeomorph p) {o : Orientation (k + k) E}
    {o' : Orientation (k + k) W} (h : ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) :
    ∃ (O : singularChain ↥(manifoldInterior (k + k) W) (k + k) →
        ↥(manifoldInterior (k + k) W) → Prop)
      (π : C(↥(manifoldInterior (k + k) E), ↥(manifoldInterior (k + k) W))),
      IsOrientation O ∧ (∀ z x, O z x ↔
        singularChainBoundary _ (k + k) z ∈
            singularChainsIn ↥(manifoldInterior (k + k) W) {x}ᶜ (k + k - 1) ∧
          relChainClass {x}ᶜ (k + k) z = (o'.toFun x).val) ∧
      (∀ e, (π e : W) = p e) ∧ IsOrientation (pullbackOrientation π O) ∧
      ∀ z e, pullbackOrientation π O z e ↔
        singularChainBoundary _ (k + k) z ∈
            singularChainsIn ↥(manifoldInterior (k + k) E) {e}ᶜ (k + k - 1) ∧
          relChainClass {e}ᶜ (k + k) z = (o.toFun e).val := by
  have := hE.2.1
  have := hW.2.1
  obtain ⟨O, hO, hOo⟩ := exists_isOrientation_manifoldInterior hW hk o'
  obtain ⟨OE, hOE, hOEo⟩ := exists_isOrientation_manifoldInterior hE hk o
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨π, o₁, hπp, hπ, -, ho₁⟩ := exists_orientation_pullback (d := j + 1 + j) hW hp hO
  have hP := exists_preservesOn_nhds (d := j + 1 + j) hp hO (fun z x hz => ((hOo z x).1 hz).2)
    hπp hπ ho₁
  have hopen : ∀ {o : Orientation (j + 1 + (j + 1)) E}, (∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) →
      ∀ e, ∃ V, IsOpen V ∧ e ∈ V ∧ o.PreservesOn o' p V := fun h e => by
    obtain ⟨U, hU, hoU⟩ := h e
    exact ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU,
      Orientation.preservesOn_interior.2 hoU⟩
  obtain rfl := (FurtherNotions.LocalPreservation.existsUnique_orientation_of_isLocalHomeomorph hp
    o').unique (hopen h) (hopen hP)
  have hπO := hO.pullback hπ
  have heq : pullbackOrientation π O = OE := hπO.eq_of_exists hOE fun e => by
    obtain ⟨N, hN, z, hz, hzN⟩ := hπO.exists_nhds e
    have he := mem_of_mem_nhds hN
    exact ⟨z, hzN e he, (hOEo z e).2 ⟨singularChainsIn_mono
      (compl_subset_compl.2 (singleton_subset_iff.2 he)) _ hz, ho₁ z e (hzN e he)⟩⟩
  exact ⟨O, π, hO, hOo, hπp, hπO, fun z e => by rw [heq, hOEo]⟩

end FurtherNotions.Wall
