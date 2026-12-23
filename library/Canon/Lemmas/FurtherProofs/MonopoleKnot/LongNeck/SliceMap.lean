/-
The Seiberg-Witten equations with gauge fixing on a manifold with a long neck and on its halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SecondSliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProdParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SecondDifference
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Equation

/-!
# Slice maps on long necks and on their halves

On one half of a four-manifold with a long neck the perturbed Seiberg-Witten equations are those of
the manifold with an infinite end.  The gauge fixings near two pairs differ by a term which is
linear in the difference of the pairs.  So on sections of class `L²_2` the slice maps of all long
necks are close to that of the half if the pairs are.

## Main result

* `FurtherProofs.MonopoleKnot.exists_norm_cutJets_sliceMap_sub_le`
-/

open scoped Manifold ContDiff Topology NNReal Quaternion RealInnerProductSpace
open MeasureTheory Set Filter Manifold WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section One

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

section Divergence

variable {G : T.Stretch} {a : M → PiLp 2 fun _ : Fin 4 => ℝ}

omit [FiniteDimensional ℝ E] in
/-- The metric is another one on an open set. -/
private theorem eventually_ne_one {x : M} (h : G.toFun x ≠ 1) : ∀ᶠ y in 𝓝 x, G.toFun y ≠ 1 := by
  set k := T.index x
  have h1 : ContinuousAt (fun y => G.turned k y) x := continuousAt_pi.2 fun i =>
    continuousAt_pi.2 fun j => ((G.contMDiffOn_turned k i j).contMDiffAt
      ((T.isOpen_source k).mem_nhds (T.mem_source_index x))).continuousAt
  have h2 : G.turned k x ≠ 1 := fun h3 => h <| by
    have h4 := G.turned_mul_turn k x
    rw [h3, one_mul] at h4
    have h5 := congrArg ((T.turn k x).transpose * ·) h4
    simpa only [← Matrix.mul_assoc, T.transpose_mul_turn, one_mul] using h5.symm
  filter_upwards [h1.eventually_ne h2] with y hy h3
  refine hy ?_
  rw [MetricFrame.Stretch.turned, h3, mul_one, T.turn_mul_transpose]

/-- The divergence of a one-form for another metric, if it vanishes where the metric changes. -/
private theorem divergence_stretch (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a)
    (h : ∀ y, G.toFun y = 1 ∨ a y = 0) (x : M) :
    (MetricBundle.trivial (T.stretch G) ℝ).divergence a x =
      (MetricBundle.trivial T ℝ).divergence a x := by
  refine Finset.sum_congr rfl fun i _ => congrArg (fun v : PiLp 2 fun _ : Fin 4 => ℝ => v i) ?_
  rw [deriv_forms_stretch]
  by_cases hx : G.toFun x = 1
  · have h1 : (stretchForm G i x).mulVec (a x) = 0 := by
      by_cases hax : a x = 0
      · rw [hax]
        exact Matrix.mulVec_zero _
      · have h2 : ∀ᶠ y in 𝓝 x, G.toFun y = 1 := by
          filter_upwards [ha.continuous_norm.continuousAt.eventually_ne (norm_ne_zero_iff.2 hax)]
            with y hy using (h y).resolve_right (norm_ne_zero_iff.1 hy)
        rw [stretchForm_eq_zero h2, Matrix.zero_mulVec]
    rw [h1, hx]
    simp [Matrix.one_apply]
  · have h1 : a =ᶠ[𝓝 x] 0 := by
      filter_upwards [eventually_ne_one hx] with y hy using (h y).resolve_left hy
    have h2 (i : Fin 4) : (MetricBundle.trivial T ℝ).forms.deriv i a x = 0 :=
      MetricBundle.deriv_eq_zero_of_notMem_tsupport i (notMem_tsupport_iff_eventuallyEq.2 h1)
    simp [h2, h1.self_of_nhds]

end Divergence

/-- The function of a triple of a function, a self-dual form and a spinor. -/
private def headPart : PairSpace →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 ∘L fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]

/-- The triple of a function and zeros. -/
private def headIncl : ℝ →L[ℝ] PairSpace := ContinuousLinearMap.adjoint headPart

private theorem headIncl_apply (c : ℝ) : headIncl c = toLp 2 (toLp 2 (Fin.cons c 0), 0) :=
  ext_inner_right ℝ fun q => by
    refine (ContinuousLinearMap.adjoint_inner_left headPart q c).trans ?_
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_succ (n := 3)]
    simp [headPart]

private theorem isParallel_head (S : SpincBundle T) :
    IsParallel S.targets S.targets (headIncl ∘L headPart) :=
  have h : IsParallel S.targets (MetricBundle.trivial T ℝ) headPart :=
    (MetricBundle.trivial T ℝ).isParallel_values_proj.comp isParallel_fstL
  h.adjoint.comp h

namespace SpincBundle

variable {G : T.Stretch} {p q v d : M → PairSpace} {x : M}

private theorem theory_fixing_eq_headIncl (G : T.Stretch) (q v : M → PairSpace) (x : M) :
    S.theory.fixing G q v x = headIncl ((MetricBundle.trivial (T.stretch G) ℝ).divergence
      (G.components fun y => (v y).fst) x + ⟪phase Complex.I (q x).snd, (v x).snd⟫) :=
  (headIncl_apply _).symm

/-- The gauge fixing in a direction which vanishes where the metric changes. -/
private theorem theory_fixing_eq_head (hd : S.pairs.IsSmooth d)
    (hG : ∀ y, G.toFun y = 1 ∨ d y = 0) :
    S.theory.fixing G q d x = headIncl (headPart (S.linearisation q d x)) := by
  have h1 : G.components (fun y => (d y).fst) = fun y => (d y).fst := by
    funext y
    ext i
    rw [G.components_apply]
    rcases hG y with h | h
    · simp [h, Matrix.one_apply]
    · simp [h]
  have h2 := divergence_stretch (MetricBundle.isSmooth_prod.1 hd).1 (G := G) (fun y =>
    (hG y).imp_right fun h => congrArg WithLp.fst h) x
  rw [linearisation_eq (hd.isDiffAt x), sum_valueSymbol, theory_fixing_eq_headIncl, h1, h2]
  rfl

/-- Gauge fixings at two pairs. -/
private theorem theory_fixing_sub (G : T.Stretch) (p q v : M → PairSpace) (x : M) :
    S.theory.fixing G p v x - S.theory.fixing G q v x =
      headIncl (headPart (pairProduct (p x - q x) (v x))) := by
  rw [theory_fixing_eq_headIncl, theory_fixing_eq_headIncl, ← map_sub, add_sub_add_left_eq_sub,
    ← inner_sub_left, ← map_sub]
  rfl

/-- The gauge fixing is additive. -/
private theorem theory_fixing_add (hv : S.pairs.IsSmooth v) (hd : S.pairs.IsSmooth d) :
    S.theory.fixing G q (fun y => v y + d y) x =
      S.theory.fixing G q v x + S.theory.fixing G q d x := by
  have h1 : G.components (fun y => (v y + d y).fst) =
      fun y => G.components (fun y => (v y).fst) y + G.components (fun y => (d y).fst) y := by
    funext y
    ext i
    simp [MetricFrame.Stretch.components_apply, mul_add, Finset.sum_add_distrib]
  have h2 (i : Fin 4) := MetricBundle.deriv_add (i := i)
    ((MetricBundle.isSmooth_prod.1 (S.isSmooth_stretchPair G hv)).1.isDiffAt x)
    ((MetricBundle.isSmooth_prod.1 (S.isSmooth_stretchPair G hd)).1.isDiffAt x)
  have h3 : (MetricBundle.trivial (T.stretch G) ℝ).divergence
      (G.components fun y => (v y + d y).fst) x =
        (MetricBundle.trivial (T.stretch G) ℝ).divergence (G.components fun y => (v y).fst) x +
        (MetricBundle.trivial (T.stretch G) ℝ).divergence (G.components fun y => (d y).fst) x := by
    rw [h1, MetricBundle.divergence, MetricBundle.divergence, MetricBundle.divergence,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℝ => a i) (h2 i)
  rw [theory_fixing_eq_headIncl, theory_fixing_eq_headIncl, theory_fixing_eq_headIncl, ← map_add,
    h3, add_snd, inner_add_right, add_add_add_comm]

omit [FiniteDimensional ℝ E] in
/-- A pair in other frames near a point. -/
theorem stretchPair_congr {a b : M → PairSpace} (h : a =ᶠ[𝓝 x] b) :
    stretchPair G a =ᶠ[𝓝 x] stretchPair G b := by
  filter_upwards [h] with y hy
  refine congrArg₂ (fun (a : PiLp 2 fun _ : Fin 4 => ℝ) p => toLp 2 (a, p)) ?_ (congrArg _ hy)
  ext i
  rw [G.components_apply, G.components_apply, hy]

/-- The gauge fixing at a point depends on the direction near it. -/
private theorem theory_fixing_congr (h : v =ᶠ[𝓝 x] d) :
    S.theory.fixing G q v x = S.theory.fixing G q d x := by
  have h1 : (G.components fun y => (v y).fst) =ᶠ[𝓝 x] G.components fun y => (d y).fst :=
    (stretchPair_congr (G := G) h).fun_comp WithLp.fst
  rw [theory_fixing_eq_headIncl, theory_fixing_eq_headIncl, h.self_of_nhds]
  simp only [MetricBundle.divergence, MetricBundle.deriv_congr_of_eventuallyEq h1]

end SpincBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4}
  {S' : SpincBundle T'} {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {j : OpenPartialHomeomorph L M} {r R₀ b : ℝ}
  {P : S.Family Λ} {P' : S'.Family Λ'} {s : L → ℝ} {f : Λ →L[ℝ] Λ'} {z : Λ × (M → PairSpace)}
  {z' : Λ' × (L → PairSpace)}
  {w : M → PairSpace} {v d : L → PairSpace} {x : L} [BoundarylessManifold I M]
  [BoundarylessManifold I' L]

/-- The equations with gauge fixing on the manifold and on the half. -/
private theorem sliceEquation_sub {Φ Φ' : Type*} {C : Λ → (M → PairSpace) → Φ}
    {C' : Λ' → (L → PairSpace) → Φ'} (hp : S'.plus.IsIdentification S.plus j)
    (hP : P.IsHalf P' j s r R₀ f) (hz : S.pairs.IsSmooth z.2) (hzf : f z.1 = z'.1)
    (hw : S.pairs.IsSmooth w) (hv : S'.pairs.IsSmooth v) (hd : S'.pairs.IsSmooth d)
    (hb : R₀ ≤ b) (hbr : b ≤ 2 * r) (hvw : ∀ y, s y < b → v y = w (j y))
    (hzd : ∀ y, s y < b → z.2 (j y) = z'.2 y + d y) (hd0 : ∀ y, s y ≤ R₀ → d y = 0)
    (hx : x ∈ j.source) (hs : ∀ᶠ y in 𝓝 x, s y < b) :
    (P.problem C).sliceEquation z (0, w) (j x) -
        (P'.problem C').sliceEquation z' (0, fun y => v y + d y) x =
      headIncl (headPart (pairProduct (d x) (v x) - S'.linearisation z'.2 d x)) := by
  have hG (l : Λ) : ∀ᶠ y in 𝓝 x, (P.metric l).toFun (j y) = (P'.metric (f l)).toFun y := by
    filter_upwards [hs] with y hy using hP.metric_eq l y (hy.trans_le hbr)
  have h1 : ∀ y, s y < b → (z.2 + w) (j y) = (z'.2 + fun y => v y + d y) y := fun y hy => by
    rw [Pi.add_apply, Pi.add_apply, hzd y hy, hvw y hy]
    abel
  have hzw : S.pairs.IsSmooth (z.2 + w) := hz.add hw
  have h2 : S.theory.equation (P.metric (z.1 + 0)) (z.2 + w) (j x) =
      S'.theory.equation (P'.metric (z'.1 + 0)) (z'.2 + fun y => v y + d y) x := by
    rw [← SpincBundle.theory_equation_comp hp hx (hG (z.1 + 0)) hzw, add_zero, add_zero, hzf]
    exact SpincBundle.equation_congr (SpincBundle.stretchPair_congr (hs.mono h1))
  have h3 : P.term (z.1 + 0) (z.2 + w) (j x) =
      P'.term (z'.1 + 0) (z'.2 + fun y => v y + d y) x := by
    rw [hP.term_eq (z.1 + 0) hb hbr (fun y hy => (h1 y hy).symm) x hs.self_of_nhds, add_zero,
      add_zero, hzf]
  have h4 : S.theory.fixing (P.metric z.1) z.2 w (j x) =
      S'.theory.fixing (P'.metric z'.1) (z.2 ∘ j) v x := by
    rw [← SpincBundle.theory_fixing_comp hp hx (hG z.1) z.2 hw, hzf]
    exact SpincBundle.theory_fixing_congr (hs.mono fun y hy => (hvw y hy).symm)
  have h5 (y : L) : (P'.metric z'.1).toFun y = 1 ∨ d y = 0 :=
    (le_total R₀ (s y)).imp (hP.metric_eq_one _ y) (hd0 y)
  have h6 : (P.problem C).equation (z + (0, w)) (j x) =
      (P'.problem C').equation (z' + (0, fun y => v y + d y)) x := congrArg₂ (· + ·) h2 h3
  have h7 : z.2 (j x) - z'.2 x = d x := by rw [hzd x hs.self_of_nhds, add_sub_cancel_left]
  rw [Problem.sliceEquation, Problem.sliceEquation, h6, add_sub_add_left_eq_sub]
  refine (congrArg₂ (· - ·) h4 (SpincBundle.theory_fixing_add (G := P'.metric z'.1)
    (q := z'.2) hv hd)).trans ?_
  rw [← sub_sub, SpincBundle.theory_fixing_sub, SpincBundle.theory_fixing_eq_head hd h5,
    Function.comp_apply, h7, map_sub headPart, map_sub headIncl]

end One

section Half

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, BoundarylessManifold I (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedAddCommGroup Φ']
  {B : ℝ≥0}
  {j : ∀ i, OpenPartialHomeomorph L (M i)} {r : ι → ℝ} {P : ∀ i, (S i).Family Λ}
  {P' : S'.Family Λ'} {s : L → ℝ} {R₀ : ℝ} {f : Λ →L[ℝ] Λ'}
  {C : ∀ i, Λ → (M i → PairSpace) → Φ} {C' : Λ' → (L → PairSpace) → Φ'}
  {z : ∀ i, Λ × (M i → PairSpace)} {z' : Λ' × (L → PairSpace)}
  {G : ∀ i, Λ × (S i).pairs.secondJets → (S i).targets.jets × Φ}
  {F : Λ' × S'.pairs.secondJets → S'.targets.jets × Φ'}

/-- **The slice maps on long necks are that of a half**, up to the difference `e` of the base
points.  The cut-off `ρ` is one where `χ` lives. -/
theorem exists_norm_cutJets_sliceMap_sub_le (hB : PropertyP.IsSobolevPiece I' T'.frame univ B)
    (hp : ∀ i, S'.plus.IsIdentification (S i).plus (j i))
    (hP : ∀ i, (P i).IsHalf P' (j i) s (r i) R₀ f) (hj : ∀ i x, s x < 2 * r i → x ∈ (j i).source)
    (hz : ∀ i, (S i).pairs.IsSmooth (z i).2) (hzf : ∀ i, f (z i).1 = z'.1)
    (hz' : S'.pairs.IsBounded z'.2)
    (hG : ∀ i, ((P i).problem (C i)).IsSecondSliceMap (S i).targets (z i) (G i))
    (hF : (P'.problem C').IsSecondSliceMap S'.targets z' F) (m : ℝ) : ∃ k : ℝ,
    ∀ {i : ι} {b : ℝ} {χ ρ : L → ℝ} {χ' ρ' : M i → ℝ} {δ δ' c : ℝ} {e : S'.pairs.secondJets}
      (hp' : S'.pairs.IsIdentification (S i).pairs (j i))
      (ht' : S'.targets.IsIdentification (S i).targets (j i))
      (ht : S'.targets.IsIdentification S'.targets (OpenPartialHomeomorph.refl L))
      (hχ : T'.IsSharedCutoff (T i) (j i) δ χ χ')
      (hχ' : T'.IsSharedCutoff T' (OpenPartialHomeomorph.refl L) δ χ χ)
      (hρ : T'.IsSharedCutoff (T i) (j i) δ' ρ ρ') (hc : (T i).HasHessianBound ρ' c),
      δ ≤ m → δ' ≤ m → c ≤ m → R₀ ≤ b → b ≤ 2 * r i →
      (∀ x, χ x ≠ 0 → s x < b) → (∀ x, s x < b → ρ x = 1) →
      S'.pairs.IsSecondJet e.1 (fun x => ρ x • ((z i).2 (j i x) - z'.2 x)) →
      (∀ x, s x ≤ R₀ → (z i).2 (j i x) = z'.2 x) →
      ‖hχ.cutJets ht' (G i 0).1 - hχ'.cutJets ht (F (0, e)).1‖ ≤ k * ‖e‖ ∧
      ∀ l l' J J', ‖hχ.cutJets ht' ((G i (l, J)).1 - (G i (l', J')).1) -
          hχ'.cutJets ht ((F (f l, hρ.cutSecondJets hc hp' J + e)).1 -
            (F (f l', hρ.cutSecondJets hc hp' J' + e)).1)‖ ≤ k * ‖e‖ * ‖J - J'‖ := by
  have h1 := exists_norm_secondDifference_le (F := S'.pairs) (F' := S'.targets)
    S'.isParallelSymbol_pairSymbol S'.isParallelPairing_pairProduct (isParallel_head S') hB hz'
  obtain ⟨k, hk0, hk⟩ := h1
  refine ⟨(1 + m) * k * (2 * (1 + 2 * m + m)), fun {i b χ ρ χ' ρ' δ δ' c e} hp' ht' ht hχ hχ' hρ hc
    hδ hδ' hcm hb hbr hχs hρs he he0 => ?_⟩
  have h := norm_cutJets_sub_le (F := (S i).pairs) (F' := (S i).targets) (Q := S'.pairs)
    (Q' := S'.targets) S'.isParallelSymbol_pairSymbol S'.isParallelPairing_pairProduct
    (isParallel_head S') hB hz' hk0 hk hχ hχ' hρ hc hδ hδ' hcm hp' ht' ht
    (A := fun l J => (G i (l, J)).1) (A' := fun l K => (F (f l, K + e)).1)
    (fun l => (hG i).continuous.fst.comp (by fun_prop))
    (fun l => hF.continuous.fst.comp (by fun_prop))
    (b := (F (0, e)).1) (congrArg (fun p => (F p).1) (Prod.ext (map_zero f) (zero_add e)))
    he fun l {w J} hJ => ?_
  · exact h
  · have h2 := hρ.isSecondJet_cutSecondJets hc hp' hJ
    have h3 := (hF.apply_eq (f l) (J := hρ.cutSecondJets hc hp' J + e) (h2.add he)).1
    have h4 := (hp i).toIsIdentification.ae_comp ((hG i).apply_eq l hJ).1
    filter_upwards [h4, h3] with x h3 h4 hx
    have hs : ∀ᶠ y in 𝓝 x, s y < b :=
      (hχ.contMDiff.continuous.continuousAt.eventually_ne hx).mono hχs
    have hxj : x ∈ (j i).source := hj i x (hs.self_of_nhds.trans_le hbr)
    refine (congrArg₂ (· - ·) (h3 hxj) h4).trans ?_
    refine sliceEquation_sub (z := ((z i).1 + l, (z i).2)) (z' := (z'.1 + f l, z'.2)) (hp i) (hP i)
      (hz i) ((map_add f _ l).trans (congrArg (· + f l) (hzf i))) hJ.fst.isSmooth h2.fst.isSmooth
        he.fst.isSmooth hb hbr (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) hxj hs
    · exact (congrArg (· • w (j i y)) (hρs y hy)).trans (one_smul ℝ _)
    · rw [hρs y hy, one_smul, add_sub_cancel]
    · rw [he0 y hy, sub_self, smul_zero]

end Half

end FurtherProofs.MonopoleKnot
