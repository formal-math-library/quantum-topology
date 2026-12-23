/-
The signs of long necks are unique.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.UniversalSign

/-!
# The signs of long necks are unique

Constant connections on both halves of a four-manifold are glued in longer and longer necks.  Their
linearised equations have signs, so the signs by which those on the necks differ from the products
of those on the halves are unique for all late necks.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsNeckSignFor.eventuallyEq`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {Q : Perturbation F} {Q' : Perturbation F'}
  {Q'' : Perturbation F''} {q : κ ⊕ κ' → ℕ} {q' : η ⊕ κ → ℕ} {q'' : η ⊕ κ' → ℕ}
  {d : ∀ k, (Sum.elim N N' k).CriticalClass → ZMod 2}
  {d' : ∀ k, (Sum.elim K N k).CriticalClass → ZMod 2}
  {d'' : ∀ k, (Sum.elim K N' k).CriticalClass → ZMod 2} {o : ∀ k, (Sum.elim N N' k).Signs}
  {o' : ∀ k, (Sum.elim K N k).Signs} {o'' : ∀ k, (Sum.elim K N' k).Signs}

/-- **The signs of long necks are unique**, if there are limits which agree on the neck. -/
theorem IsNeckSignFor.eventuallyEq [Finite η] [Finite κ] [Finite κ']
    [∀ k, ConnectedSpace (K k).Slice]
    {hX : X.JoinsEnds F W' W''} {hW : X.HasOuterEnds W' W'' W} {S : Slab r} {ι : Type*}
    {l : Filter ι} {a : ι → ℝ} {ha : ∀ i, 0 ≤ a i} (hl : Tendsto a l atTop) {ρ₀ ρ₁ : ℝ}
    (hρ₀ : 0 < ρ₀) (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁) (hK : ∀ k, (K k).term.IsRegular)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular)
    {σ : W.SignSystem Q q d o} {σ' : W'.SignSystem Q' q' d' o'}
    {σ'' : W''.SignSystem Q'' q'' d'' o''} {P' : Family F' Unit} {P'' : Family F'' Unit}
    {hP' : P'.IsOver W' Q'} {hP'' : P''.IsOver W'' Q''}
    (h1' : ∀ m x, 0 < W'.time x → (P'.metric m).toFun x = 1)
    (h1'' : ∀ m x, 0 < W''.time x → (P''.metric m).toFun x = 1) {χ χ₁ : ι → ℤ}
    (h : IsNeckSignFor hX hW S l ha σ σ' σ'' hP' hP'' χ)
    (h₁ : IsNeckSignFor hX hW S l ha σ σ' σ'' hP' hP'' χ₁)
    {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
    {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}} (hB : ∀ k, B (.inl k) = B' (.inl k)) :
    χ =ᶠ[l] χ₁ := by
  classical
  have := Fintype.ofFinite η
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  rcases l.eq_or_neBot with rfl | hl0
  · exact eventually_bot
  obtain ⟨b, c, hc, s₁, s₁', P₀, r', Y, hY, hP₀, hj, hYc⟩ := hX.exists_isStretching hW S ha hl hρ₀
    hQ hQl hQ₁ hP'.toIsCylindrical hP''.toIsCylindrical h1' h1''
  have hb := hl.eventually_ge_atTop b
  have hl1 : (comap (Subtype.val : {i // b ≤ a i} → ι) l).NeBot :=
    hl0.comap_of_range_mem (hb.mono fun i hi => ⟨⟨i, hi⟩, rfl⟩)
  obtain ⟨i₀, hi₀⟩ := hb.exists
  let e (i : ι) : {i // b ≤ a i} := if hi : b ≤ a i then ⟨i, hi⟩ else ⟨i₀, hi₀⟩
  have he (i : {i // b ≤ a i}) : e i = i := dif_pos i.2
  have hj₁ : ∀ᶠ i in l, ∀ m₁ m₂, (hX.lengthened S (ha i)).IsJoinedAt
      (hX.longerFrames hW S (ha i) (P₀ (e i))) (m₁, m₂) P' m₁ P'' m₂ := hb.mono fun i hi m₁ m₂ => by
    rw [congrArg P₀ (he ⟨i, hi⟩)]
    exact hj ⟨i, hi⟩ m₁ m₂
  have huniv {U : Set Unit} (hU : U ∈ 𝓝 ()) : U = univ :=
    Subsingleton.eq_univ_of_nonempty ⟨(), mem_of_mem_nhds hU⟩
  obtain ⟨U', hU', U'', hU'', h2⟩ := h (fun i => hP₀ (e i)) hj₁ () () B B' hB
  obtain ⟨V', hV', V'', hV'', h3⟩ := h₁ (fun i => hP₀ (e i)) hj₁ () () B B' hB
  obtain rfl := huniv hU'
  obtain rfl := huniv hU''
  obtain rfl := huniv hV'
  obtain rfl := huniv hV''
  obtain ⟨A', hA'⟩ := (W'.late hc).exists_mem_constant B
  obtain ⟨A'', hA''⟩ := (W''.late hc).exists_mem_constant B'
  obtain ⟨p', n', S', hS', i'⟩ := exists_corner_eq (Ends.isFredholm_operator (l := ())
    hY.isCylindrical_left (Sum.rec hK hN) (hY.isCylindrical_left.posDef ())
    (Ends.isField_of_mem_constant hA') (Ends.constant_subset_near hA'))
  obtain ⟨p'', n'', S'', hS'', i''⟩ := exists_corner_eq (Ends.isFredholm_operator (l := ())
    hY.isCylindrical_right (Sum.rec hK hN') (hY.isCylindrical_right.posDef ())
    (Ends.isField_of_mem_constant hA'') (Ends.constant_subset_near hA''))
  refine h2.eventuallyEq h3
    (z₁ := ⟨((), A''), trivial, ((W''.isShift_late hc).near_eq B').subset
      (Ends.constant_subset_near hA'')⟩)
    (z₂ := ⟨((), A'), trivial, ((W'.isShift_late hc).near_eq B).subset
      (Ends.constant_subset_near hA')⟩) hS'' hS' i'' i' fun δ hδ => ?_
  have h4 := IsSplitting.of_isClose (fun δ hδ => (hY.isSplitting_glue hA' hA'' hB ((), ()) δ
    hδ).curry.mono fun _ hi => hi.self_of_nhds) (isExhausting_pieces (ImaginaryForm 4) Y hY.tendsto
    (Y ⟨i₀, hi₀⟩).isNeckTime_left.contMDiff.continuous.measurable
    (Y ⟨i₀, hi₀⟩).isNeckTime_right.contMDiff.continuous.measurable _ _) hYc δ hδ
  filter_upwards [eventually_comap.1 h4, hb] with i h5 hi
  have h6 := (hY.hasOuterEnds ⟨i, hi⟩).glue_mem_constant (hY.joinsEnds ⟨i, hi⟩) hA' hA''
  refine ⟨⟨(((), ()), (Y ⟨i, hi⟩).glue A' A''), ⟨trivial, trivial⟩,
    (((hX.longerEnds hW S (ha i)).isShift_late hc).near_eq _).subset
      (Ends.constant_subset_near h6)⟩, ?_⟩
  refine Pieces.IsSplit.of_swap (P := (hX.longerPieces S (ha i)).swap) ?_
  rw [show P₀ (e i) = P₀ ⟨i, hi⟩ from congrArg P₀ (he ⟨i, hi⟩)]
  exact h5 ⟨i, hi⟩ rfl

end FurtherProofs.InstantonKnot.LongNeck
