/-
Joined data commute with automorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedData
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RestrictedAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedParts

/-!
# Joined data and automorphisms of the halves

Data joined along a neck commute with an automorphism if the data on the halves do.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsJoinedAt.keeps`: **joined data commute with automorphisms**.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.mem_commutingData`: glued data, and data which are
  joined in a longer neck.
-/

open scoped Quaternion
open Set Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {X : LongNeck T' s T'' s' T r}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace}

omit [I₂.Boundaryless] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  [T2Space R] in
/-- The data up to the middle of the neck. -/
private theorem IsHalfAt.term_carry {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {c : ℝ} {P : Family F Λ} {l : Λ} {P' : Family F' Λ'}
    {l' : Λ'} (hP : X.IsHalfAt c P l P' l') (hc : c < r)
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) (h : F.IsTurn F U b)
    {V : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b' : L → FormSpace} (h' : F'.IsTurn F' V b')
    (hV : ∀ x, s x < 3 / 2 * r → V x = U (X.left x)) (hk : h'.Keeps (P'.term l'))
    {A : M → FormSpace} (hA : F.IsConnection A) {y : M} (hy : X.time y ≤ 0) :
    P.term l (h.carry A) y = formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.term l A y) := by
  have hr := X.pos
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ X.left.source, X.left x = y := by
    have h1 : y ∈ X.left.target := X.isNeckHalf_left.target_eq.superset (hy.trans_lt X.pos)
    exact ⟨_, X.left.map_target h1, X.left.right_inv h1⟩
  have hxr : s x ≤ r := by
    rw [X.isNeckHalf_left.apply_eq x (X.isNeckHalf_left.source_eq.le hx)] at hy
    linarith
  obtain ⟨A', hA', hAA'⟩ := exists_isConnection hX hA (c := r) (by linarith)
  have h1 (z : L) (hz : max c (s z) = max c (s x)) : s z ≤ r :=
    (le_max_right _ _).trans (hz.trans_le (max_le hc.le hxr))
  rw [hP.term_eq (h.isConnection_carry.2 hA) (h'.isConnection_carry.2 hA') (by linarith)
    fun z hz => ?_, hk A' hA' x, hP.term_eq hA hA' (by linarith) fun z hz => hAA' z (h1 z hz),
    hV x (by linarith)]
  have h2 := h1 z hz
  rw [h.carry_comp hX h' (X.isNeckHalf_left.source_eq.superset (show s z < 2 * r by
    linarith)) ?_ A, h'.carry_apply, h'.carry_apply, Function.comp_apply, hAA' z h2]
  filter_upwards [(isOpen_lt X.isNeckTime_left.contMDiff.continuous
    (continuous_const (y := 3 / 2 * r))).mem_nhds (show s z < 3 / 2 * r by linarith)] with w hw
  exact (hV w hw).symm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {GK : ∀ k, Subgroup ((K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- **Joined data commute with an automorphism** if the data on the halves commute with all
automorphisms whose slices are in the same groups. -/
theorem IsJoinedAt.keeps {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
    {P : Family F Λ} {l : Λ} {P' : Family F' Λ'} {l' : Λ'} {P'' : Family F'' Λ''} {l'' : Λ''}
    (hP : X.IsJoinedAt P l P' l' P'' l'') (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) (hU : U ∈ W.symmetries (Sum.rec G G')) (h : F.IsTurn F U b)
    (hK : ∀ k, (K k).bundle.innerAutomorphisms ≤ GK k)
    (hGK : ∀ k, ∃ t ∈ Ioo 0 (2 * r + 3),
      (fun y : (K k).Slice => U (X.left ((W'.endAt (.inl k)).map (t, y)))) ∈ GK k)
    (h' : (P'.metric l', P'.term l') ∈ F'.commutingData (W'.symmetries (Sum.rec GK G)))
    (h'' : (P''.metric l'', P''.term l'') ∈ F''.commutingData (W''.symmetries (Sum.rec GK G'))) :
    h.Keeps (P.term l) := by
  obtain ⟨⟨V, hV, b', hb', hV'⟩, V', hVr, b'', hb'', hVr'⟩ := hX.exists_halves hW hU h hK hGK
  obtain ⟨c, -, hc, h2, h3⟩ := hP
  intro A hA y
  rcases le_total (X.time y) 0 with hy | hy
  · exact h2.term_carry hc hX.isIdentification_left h hb' hV' (h' V hV b' hb') hA hy
  · exact h3.term_carry (X := X.swap) hc hX.isIdentification_right h hb'' hVr'
      (h'' V' hVr b'' hb'') hA (neg_nonpos.2 hy)

/-- **Glued data commute with automorphisms** if the data on the halves do. -/
theorem JoinsEnds.mem_commutingData {P : Family F (Unit × Unit)} {P' : Family F' Unit}
    {P'' : Family F'' Unit} (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (hP : X.IsGluedProblem (P.problem fun _ _ => ((), ())) (P'.problem fun _ _ => ())
      (P''.problem fun _ _ => ())) (hGK : ∀ k, (K k).bundle.innerAutomorphisms ≤ GK k)
    (hUK : ∀ U ∈ W.symmetries (Sum.rec G G'), ∀ k, ∀ t ∈ Ioo 0 (2 * r),
      (fun y => U (X.left ((W'.endAt (.inl k)).map (t, y)))) ∈ GK k)
    (h' : (P'.metric (), P'.term ()) ∈ F'.commutingData (W'.symmetries (Sum.rec GK G)))
    (h'' : (P''.metric (), P''.term ()) ∈ F''.commutingData (W''.symmetries (Sum.rec GK G'))) :
    (P.metric ((), ()), P.term ((), ())) ∈ F.commutingData (W.symmetries (Sum.rec G G')) :=
  fun U hU b h => by
    have hr := X.pos
    have hP' : X.IsJoinedAt P ((), ()) P' () P'' () := ⟨0, le_rfl, hr,
      ⟨fun hx => hP.left.metric_eq _ (by linarith), fun hA hA' hx =>
        hP.left.term_eq _ hA hA' (by linarith)⟩,
      ⟨fun hx => hP.right.metric_eq _ (by linarith), fun hA hA' hx =>
        hP.right.term_eq _ hA hA' (by linarith)⟩⟩
    exact hP'.keeps hX hW hU h hGK (fun k => ⟨r, ⟨hr, by linarith⟩, hUK U hU k r ⟨hr, by linarith⟩⟩)
      h' h''

end LongNeck

end FurtherProofs.Orbifold
