/-
Exchanges of the lower circles of torsion pairs of an admissible multi-diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.LowerComposites
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.LowerRectangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionExchanges

/-!
# Exchanges of the lower circles between torsion pairs

The common circles of an exchange between torsion pairs can serve as the upper ones.  Then the
triangle maps from the first lower circles to the second ones commute up to homotopy with all
changes of circles.

## Main results

* `FurtherProofs.FloerNaturality.IsTorsionExchange.low_product`: the antichains of domains.
* `FurtherProofs.FloerNaturality.IsTorsionExchange.low_comp_first`,
  `FurtherProofs.FloerNaturality.IsTorsionExchange.low_comp_second`,
  `FurtherProofs.FloerNaturality.IsTorsionExchange.low_comp_upper`: exchanges and changes of
  circles.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading FurtherProofs.InvolutiveCobordism
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The condition on three subspaces does not depend on their order. -/
theorem hasPairRelations_reverse {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A B C : Submodule K V} (h : HasPairRelations A B C) : HasPairRelations C B A := by
  intro x hx y hy hxy
  obtain ⟨e, he, hxe⟩ := h _ hxy _ (neg_mem hy) (by rwa [add_neg_cancel_right])
  rw [add_assoc] at hxe
  exact ⟨y + e, ⟨(C.add_mem_iff_right hx).1 hxe, add_mem hy he.2⟩,
    add_assoc x y e ▸ add_mem hxy he.1⟩

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour} {T T' T'' : Set (Fin N)}
  {i i' j j' l l' : Fin N}

namespace IsTorsionExchange

variable (H : IsTorsionExchange D m T T' T'')
include H

/-- The first lower circles and the common upper ones. -/
theorem low_fst (f : Flavour) : IsSideSetting D m f T' T (torsionGenerators D m) :=
  isSideSetting_torsionGenerators H.one H.admissible (fun a ha b hb => (H.ne_first b hb a ha).symm)
    H.first H.lower

/-- The second lower circles and the common upper ones. -/
theorem low_snd (f : Flavour) : IsSideSetting D m f T'' T (torsionGenerators D m) :=
  isSideSetting_torsionGenerators H.one H.admissible (fun a ha b hb => (H.ne_second b hb a ha).symm)
    H.second H.lower

/-- The lower circles of the two handlebodies. -/
theorem low_turn : IsSideSetting D m .minus T'' T' (torsionGenerators D m) :=
  isSideSetting_torsionGenerators H.one H.admissible (fun a ha b hb => (H.ne b hb a ha).symm)
    H.second H.first

/-- **The antichains of an exchange** of lower circles. -/
theorem low_product (f : Flavour) (hi : i ∈ T'') (hj : j ∈ T') (hl : l ∈ T) :
    IsProductSetting D m .minus f f (torsionGenerators D m i j) (torsionGenerators D m j l)
      (torsionGenerators D m i l) :=
  isProductSetting_of_pairRelations H.one m (H.ne j hj i hi).symm (H.ne_first l hl j hj).symm
    (H.ne_second l hl i hi).symm (hasPairRelations_reverse (H.relations l hl j hj i hi))
    H.admissible (isClassClosed_torsionGenerators m _) (isClassClosed_torsionGenerators m _)
    (isClassClosed_torsionGenerators m _) subset_rfl subset_rfl subset_rfl .minus f f

section Composition

variable {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))] (htop : HaveTops Δ m T'' T')
  {P P' R R' : D.PathOn}
include htop

/-- **Exchanges after changes of the first lower circles.** -/
theorem low_comp_first (hi : i ∈ T'') (hj : j ∈ T') (hj' : j' ∈ T') (hl : l ∈ T) {hij : i ≠ j}
    {hij' : i ≠ j'} {hil : i ≠ l} {hjj' : j ≠ j'} {hj'l : j' ≠ l} {hjl : j ≠ l}
    (hP : Δ.IsRegularPath 3 j' l hj'l P) (hP' : Δ.IsRegularPath 3 j l hjl P')
    (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (torsionGenerators D m j' l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m j l × f.levels →₀ ZMod 2)}
    {φ' : (torsionGenerators D m j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l × f.levels →₀ ZMod 2)}
    {φ'' : (torsionGenerators D m j' l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hjj' P P' φ) (hφ' : IsLowerMap Δ m f hij P' R φ')
    (hφ'' : IsLowerMap Δ m f hij' P R φ'') : AreHomotopicAt m P R (φ' ∘ₗ φ) φ'' := by
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hij
  obtain ⟨θ, hθ⟩ := htop i hi j hj hij Q hQ
  obtain ⟨Q', hQ'⟩ := exists_regularPath Δ hij'
  obtain ⟨θ', hθ', -⟩ := htop i hi j' hj' hij' Q' hQ'
  have htors := fun x hx y hy q ψ => (H.low_turn.mem_upper i hi j hj j' hj' hjj' y hy x q ψ).1 hx
  have hmem := fun z hz p (v : D.Generator i l) (_ : v ∈ torsionGenerators D m i l) y hy x
    (_ : x ∈ torsionGenerators D m i j) ψ (_ : Nonempty (D.TriClass x p v)) =>
      ((H.low_fst f).mem_lower j hj j' hj' l hl hjj' y hy z p ψ).1 hz
  have e := familySpan_le_of_areEquivalentFamilies H.one (H.first j hj j' hj')
  have e' := familySpan_le_of_areEquivalentFamilies H.one (H.first j' hj' j hj)
  exact comp_lower_of_homotopic (H.low_product f hi hj' hl)
    ((H.low_fst f).product_lower Δ hj hj' hl hjj') (H.low_product f hi hj hl) hmem
    (fun hJ ht hu => areHomotopicCoefficients_left_of_torsion hJ H.one H.admissible
      (.of_middle (le_sup_of_le_right (le_inf le_rfl e)))
      (hasPairRelations_reverse (H.relations l hl j' hj' i hi))
      (.of_middle (le_sup_of_le_left (le_inf e' le_rfl)))
      (hasPairRelations_reverse (H.relations l hl j hj i hi)) htors hmem ht hu)
    ((H.low_turn.halfUpper hi).hasTopProduct_upper hj hj' hij hjj' hij' hθ' hQ hθ) hP hP' hR hφ hφ'
    hφ''

/-- **Exchanges before changes of the second lower circles.** -/
theorem low_comp_second (hi : i ∈ T'') (hi' : i' ∈ T'') (hj : j ∈ T') (hl : l ∈ T) {hij : i ≠ j}
    {hil : i ≠ l} {hi'i : i' ≠ i} {hi'j : i' ≠ j} {hi'l : i' ≠ l} {hjl : j ≠ l}
    (hP : Δ.IsRegularPath 3 j l hjl P) (hR : Δ.IsRegularPath 3 i l hil R)
    (hR' : Δ.IsRegularPath 3 i' l hi'l R')
    {φ : (torsionGenerators D m j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l × f.levels →₀ ZMod 2)}
    {φ' : (torsionGenerators D m i l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i' l × f.levels →₀ ZMod 2)}
    {φ'' : (torsionGenerators D m j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i' l × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hij P R φ) (hφ' : IsLowerMap Δ m f hi'i R R' φ')
    (hφ'' : IsLowerMap Δ m f hi'j P R' φ'') : AreHomotopicAt m P R' (φ' ∘ₗ φ) φ'' := by
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hij
  obtain ⟨θ, hθ⟩ := htop i hi j hj hij Q hQ
  obtain ⟨Q', hQ'⟩ := exists_regularPath Δ hi'j
  obtain ⟨θ', hθ', -⟩ := htop i' hi' j hj hi'j Q' hQ'
  have htors := fun x hx y hy q ψ => (H.low_turn.mem_lower i' hi' i hi j hj hi'i x hx y q ψ).1 hy
  have hmem := fun z (_ : z ∈ torsionGenerators D m j l) p v hv y
    (_ : y ∈ torsionGenerators D m i j) x hx (_ : Nonempty (D.TriClass y z p)) ψ =>
      ((H.low_snd f).mem_lower i' hi' i hi l hl hi'i x hx p v ψ).2 hv
  have e := familySpan_le_of_areEquivalentFamilies H.one (H.second i hi i' hi')
  exact comp_lower_of_homotopic (H.low_product f hi' hj hl) (H.low_product f hi hj hl)
    ((H.low_snd f).product_lower Δ hi' hi hl hi'i) hmem
    (fun hJ ht hu => areHomotopicCoefficients_left_of_torsion hJ H.one H.admissible
      (.of_middle (le_sup_of_le_left (le_inf e le_rfl)))
      (hasPairRelations_reverse (H.relations l hl j hj i' hi'))
      (hasPairRelations_reverse (H.relations l hl j hj i hi))
      (.of_middle (le_sup_of_le_left (le_inf e le_rfl))) htors hmem ht hu)
    ((H.low_turn.halfLower hj).hasTopProduct_lower hi' hi hi'i hij hi'j hθ' hQ hθ) hP hR hR' hφ hφ'
    hφ''

/-- **Exchanges commute with changes of the upper circles.** -/
theorem low_comp_upper (hi : i ∈ T'') (hj : j ∈ T') (hl : l ∈ T) (hl' : l' ∈ T) {hij : i ≠ j}
    {hjl : j ≠ l} {hll' : l ≠ l'} {hil : i ≠ l} {hjl' : j ≠ l'} {hil' : i ≠ l'}
    (hP : Δ.IsRegularPath 3 j l hjl P) (hP' : Δ.IsRegularPath 3 i l hil P')
    (hR : Δ.IsRegularPath 3 j l' hjl' R) (hR' : Δ.IsRegularPath 3 i l' hil' R')
    {φ : (torsionGenerators D m j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l × f.levels →₀ ZMod 2)}
    {φ' : (torsionGenerators D m j l' × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l' × f.levels →₀ ZMod 2)}
    {ψ : (torsionGenerators D m j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m j l' × f.levels →₀ ZMod 2)}
    {ψ' : (torsionGenerators D m i l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l' × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hij P P' φ) (hφ' : IsLowerMap Δ m f hij R R' φ')
    (hψ : IsUpperMap Δ m f hll' P R ψ) (hψ' : IsUpperMap Δ m f hll' P' R' ψ') :
    AreHomotopicAt m P R' (ψ' ∘ₗ φ) (φ' ∘ₗ ψ) := by
  have hmem := fun y (_ : y ∈ torsionGenerators D m j l) p v hv x
    (_ : x ∈ torsionGenerators D m i j) z hz (_ : Nonempty (D.TriClass x y p)) ψ =>
      ((H.low_snd f).mem_upper i hi l hl l' hl' hll' z hz p v ψ).2 hv
  have hmem' := fun y hy p (v : D.Generator i l') (_ : v ∈ torsionGenerators D m i l') x
    (_ : x ∈ torsionGenerators D m i j) z hz ψ (_ : Nonempty (D.TriClass x p v)) =>
      ((H.low_fst f).mem_upper j hj l hl l' hl' hll' z hz y p ψ).1 hy
  have e := familySpan_le_of_areEquivalentFamilies H.one (H.lower l hl l' hl')
  exact comp_comm_of_homotopic (H.low_product f hi hj hl)
    ((H.low_snd f).product_upper Δ hi hl hl' hll') ((H.low_fst f).product_upper Δ hj hl hl' hll')
    (H.low_product f hi hj hl')
    (fun hJ ht hu => areHomotopicCoefficients_outer_of_torsion hJ H.one H.admissible
      (hasPairRelations_reverse (H.relations l hl j hj i hi))
      (.of_middle (le_sup_of_le_right (le_inf le_rfl e)))
      (.of_middle (le_sup_of_le_right (le_inf le_rfl e)))
      (hasPairRelations_reverse (H.relations l' hl' j hj i hi)) hmem hmem' ht hu) hmem hmem'
    (fun hQ => htop i hi j hj hij _ hQ)
    (fun hQ => (H.low_fst f).upper.exists_isTopGenerator H.one hll' hl hl' hQ) hP hP' hR hR' hφ hφ'
    hψ hψ'

end Composition

end IsTorsionExchange

end FurtherProofs.FloerNaturality
