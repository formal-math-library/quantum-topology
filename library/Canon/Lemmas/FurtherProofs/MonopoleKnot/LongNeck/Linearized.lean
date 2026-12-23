/-
The linearised monopole equations on a long neck and on its halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Halves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.HalfPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SliceMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.Continuity

/-!
# The linearised problem on one half of a long neck

Let a pair on a manifold with a long neck be one over the left half before the end of the neck.
Then the linearised problem of the manifold is there that of the left half.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsHalf.isHalf`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- The gauge fixing at a point depends on the pair there and on the direction near it. -/
private theorem theory_fixing_congr {G : T.Stretch} {p q v w : M → PairSpace} {x : M}
    (hpq : p x = q x) (h : v =ᶠ[𝓝 x] w) :
    S.theory.fixing G p v x = S.theory.fixing G q w x := by
  have h1 : (fun y => (stretchPair G v y).fst) =ᶠ[𝓝 x] fun y => (stretchPair G w y).fst :=
    (SpincBundle.stretchPair_congr h).fun_comp WithLp.fst
  have h2 : (MetricBundle.trivial (T.stretch G) ℝ).divergence (fun y => (stretchPair G v y).fst) x =
      (MetricBundle.trivial (T.stretch G) ℝ).divergence (fun y => (stretchPair G w y).fst) x := by
    simp only [MetricBundle.divergence, MetricBundle.deriv_congr_of_eventuallyEq h1]
  have h3 : (stretchPair G p x).snd = (stretchPair G q x).snd :=
    show (p x).snd = (q x).snd by rw [hpq]
  have h4 : (stretchPair G v x).snd = (stretchPair G w x).snd :=
    show (v x).snd = (w x).snd by rw [h.self_of_nhds]
  rw [SpincBundle.theory_fixing, SpincBundle.theory_fixing, SpincBundle.fixing, SpincBundle.fixing,
    h2, h3, h4]

/-- Fields along a line of pairs with compact support. -/
private theorem isField_add_smul {u w : M → PairSpace} (hu : S.theory.IsField u)
    (hw : S.pairs.IsSmooth w) (hc : HasCompactSupport w) (σ : ℝ) :
    S.theory.IsField (u + σ • w) := by
  obtain ⟨C, hC⟩ := hu.2
  obtain ⟨C', hC'⟩ := (hw.const_smul σ).continuous_norm.bddAbove_range_of_hasCompactSupport
    (hc.smul_left (f := fun _ => σ)).norm
  exact ⟨hu.1.add (hw.const_smul σ), C + C', fun x =>
    (norm_add_le _ _).trans (add_le_add (hC x) (hC' ⟨x, rfl⟩))⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4}
  {S' : SpincBundle T'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4} {s : L → ℝ} {s' : R → ℝ} {r R₀ b : ℝ}
  {X : LongNeck T' s T'' s' T r} {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {P : S.Family Λ} {P' : S'.Family Λ'}
  {f : Λ →L[ℝ] Λ'} {C : Λ → (M → PairSpace) → Φ} {C' : Λ' → (L → PairSpace) → Φ'}
  {z : Λ × (M → PairSpace)} {w : M → PairSpace} {a v : L → PairSpace} [BoundarylessManifold I M]
  [BoundarylessManifold I' L]

/-- The equations with gauge fixing on the manifold and on the left half. -/
private theorem sliceEquation_eq (h : P.IsHalf P' X.left s r R₀ f)
    (hp : S'.plus.IsIdentification S.plus X.left) (hz : S.pairs.IsSmooth z.2)
    (hw : S.pairs.IsSmooth w) (hR : R₀ ≤ b) (hb : b ≤ 2 * r)
    (hza : ∀ x, s x < b → a x = z.2 (X.left x)) (hvw : ∀ x, s x < b → v x = w (X.left x)) (l : Λ)
    {x : L} (hx : s x < b) : (P'.problem C').sliceEquation (f z.1, a) (f l, v) x =
      (P.problem C).sliceEquation z (l, w) (X.left x) := by
  have hx' : {y | s y < b} ∈ 𝓝 x :=
    (isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const).mem_nhds hx
  have hxj : x ∈ X.left.source := X.isNeckHalf_left.source_eq ▸ hx.trans_le hb
  have h1 := h.equation_eq hp (hz.add hw) (v := a + v) hR hb
    (fun y hy => congrArg₂ (· + ·) (hza y hy) (hvw y hy)) (z.1 + l) hx
  rw [map_add] at h1
  refine congrArg₂ (· + ·) h1 ?_
  refine Eq.trans ?_ (SpincBundle.theory_fixing_comp hp hxj (G' := P'.metric (f z.1)) (by
    filter_upwards [hx'] with y hy using h.metric_eq z.1 y (lt_of_lt_of_le hy hb)) z.2 hw)
  exact theory_fixing_congr (hza x hx) (by filter_upwards [hx'] with y hy using hvw y hy)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]

omit [BoundarylessManifold I M] in
/-- Functions on the manifold and on the left half which agree before the end of the neck. -/
private theorem leftLp_eq_trimLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : LongNeck T' s T'' s' T r) {p : Lp V 2 T.volume} {q : Lp V 2 T'.volume}
    (h : ∀ᵐ x ∂T'.volume, s x < 7 / 4 * r → p (X.left x) = q x) : X.leftLp V p = X.trimLp V q := by
  refine Lp.ext ?_
  filter_upwards [h, (X.isSharedCutoff_edge (a := 11 / 16) (by norm_num)).coeFn_cutLp p,
    (X.isSharedCutoff_edge_self (11 / 16)).coeFn_cutLp q] with x h1 h2 h3
  refine h2.trans (Eq.trans ?_ h3.symm)
  rcases lt_or_ge (s x) (7 / 4 * r) with h5 | h5
  · rw [h1 h5]
    rfl
  · have h6 : edge (11 / 16) (s x / r - 1) = 0 := edge_eq_zero (by
      rw [le_sub_iff_add_le, le_div_iff₀ X.pos]
      linarith)
    rw [h6, zero_smul, zero_smul]

/-- The linearised problem in one direction. -/
private theorem leftLp_linearization_eq [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (h : P.IsHalf P' X.left s r R₀ f) (hp : S'.plus.IsIdentification S.plus X.left)
    (hz : S.pairs.IsSmooth z.2) (hR : R₀ ≤ 7 / 4 * r)
    (hza : ∀ x, s x < 7 / 4 * r → a x = z.2 (X.left x))
    {D : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hD : (P.problem C).IsLinearization z D) (l : Λ) {J : S.pairs.jets} (hJ : S.pairs.IsJet J.1 w)
    (hvw : ∀ x, s x < 7 / 4 * r → v x = w (X.left x)) {q : Lp PairSpace 2 T'.volume}
    (hq : ∀ᵐ x ∂T'.volume, HasDerivAt (fun σ : ℝ =>
      (P'.problem C').sliceEquation (f z.1, a) (σ • (f l, v)) x) (q x) 0) :
    X.leftLp PairSpace (D (l, J)).1 = X.trimLp PairSpace q := by
  have hr := X.pos
  refine leftLp_eq_trimLp X ?_
  filter_upwards [hp.toIsIdentification.ae_comp (hD l J w hJ).1, hq] with x h1 h2 hx
  have hxj : x ∈ X.left.source := X.isNeckHalf_left.source_eq ▸ hx.trans (by linarith)
  refine (h1 hxj).unique (h2.congr_of_eventuallyEq (.of_forall fun σ => ?_))
  have h3 := sliceEquation_eq (C := C) (C' := C') h hp hz (hJ.isSmooth.const_smul σ) hR
    (by linarith) hza (v := σ • v) (fun y hy => congrArg (σ • ·) (hvw y hy)) (σ • l) hx
  rw [map_smul] at h3
  exact h3.symm

variable [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  {ϖ : Φ →L[ℝ] Φ'} [T2Space L]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [BoundarylessManifold I M]
  [BoundarylessManifold I' L] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] in
/-- The late cut-off is one before the end of the neck. -/
private theorem edge_smul_eq (X : LongNeck T' s T'' s' T r) (w : M → PairSpace) {x : L}
    (hx : s x < 7 / 4 * r) : edge (13 / 16) (s x / r - 1) • w (X.left x) = w (X.left x) := by
  rw [edge_eq_one, one_smul]
  rw [sub_le_iff_le_add, div_le_iff₀ X.pos]
  linarith

omit [BoundarylessManifold I M] in
/-- The linearised conditions. -/
private theorem snd_linearization_eq (hF : S'.pairs.IsIdentification S.pairs X.left)
    (hz : S.theory.IsField z.2) (ha : S'.theory.IsField a) (hR : R₀ ≤ 7 / 4 * r)
    (hza : ∀ x, s x < 7 / 4 * r → a x = z.2 (X.left x))
    (hC : ∀ m v u, S.theory.IsField v → S'.theory.IsField u →
      (∀ x, s x < R₀ → v (X.left x) = u x) → ϖ (C m v) = C' (f m) u)
    {D : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    {D' : Λ' × S'.pairs.jets →L[ℝ] Lp PairSpace 2 T'.volume × Φ'}
    (hD : (P.problem C).IsLinearization z D)
    (hD' : IsTestLinearization (P'.problem C') (f z.1, a) D') (l : Λ) {J : S.pairs.jets}
    (hw : HasCompactSupport w) (hJ : S.pairs.IsJet J.1 w) :
    ϖ (D (l, J)).2 = (D' (f l, X.leftJets hF J)).2 := by
  have hc := X.isSharedCutoff_edge (a := 13 / 16) (by norm_num)
  have hJ' := hc.isJet_cutJets hF hJ
  refine (ϖ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD l J w hJ).2).unique
    ((hD'.condition (f l) hJ').congr_of_eventuallyEq (.of_forall fun σ => ?_))
  refine (hC _ _ _ (isField_add_smul hz hJ.isSmooth hw σ) (isField_add_smul ha hJ'.isSmooth
    (hc.hasCompactSupport_smul_comp hw) σ) fun x hx => ?_).trans ?_
  · exact congrArg₂ (· + ·) (hza x (hx.trans_le hR)).symm
      (congrArg (σ • ·) (edge_smul_eq X w (hx.trans_le hR)).symm)
  · exact congrArg (fun m => C' m _)
      ((map_add f z.1 (σ • l)).trans (congrArg (f z.1 + ·) (map_smul f σ l)))

/-- **The linearised problem on the left half** is that of the left half, if the pairs agree
there. -/
theorem SpincBundle.Family.IsHalf.isHalf (h : P.IsHalf P' X.left s r R₀ f)
    (hp : S'.plus.IsIdentification S.plus X.left) (hF : S'.pairs.IsIdentification S.pairs X.left)
    (hz : S.theory.IsField z.2) (ha : S'.theory.IsField a) (hR : R₀ ≤ 7 / 4 * r)
    (hza : ∀ x, s x < 7 / 4 * r → a x = z.2 (X.left x))
    (hC : ∀ m v u, S.theory.IsField v → S'.theory.IsField u →
      (∀ x, s x < R₀ → v (X.left x) = u x) → ϖ (C m v) = C' (f m) u)
    {D : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    {D' : Λ' × S'.pairs.jets →L[ℝ] Lp PairSpace 2 T'.volume × Φ'}
    (hD : (P.problem C).IsLinearization z D)
    (hD' : IsTestLinearization (P'.problem C') (f z.1, a) D') : X.IsHalf hF f ϖ D D' 0 := by
  have h0 : X.restrict PairSpace ϖ ∘L D = X.trim PairSpace Φ' ∘L D' ∘L X.toHalf hF f := by
    refine ContinuousLinearMap.prod_ext (ContinuousLinearMap.ext fun l => ?_)
      (ContinuousLinearMap.ext fun J => ?_)
    · have h1 := snd_linearization_eq hF hz ha hR hza hC hD hD' l (J := 0) (w := 0) .zero .zero
      refine Prod.ext (leftLp_linearization_eq (C' := C') h hp hz.1 hR hza hD l .zero
        (fun _ _ => rfl) ?_) h1
      have h2 := hD'.parameter (f l)
      rw [← map_zero (X.leftJets hF)] at h2
      exact h2
    · refine MetricBundle.jets_induction (P := fun J => X.restrict PairSpace ϖ (D (0, J)) =
        X.trim PairSpace Φ' (D' (f 0, X.leftJets hF J)))
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w hw hJ => ?_) J
      have hc := X.isSharedCutoff_edge (a := 13 / 16) (by norm_num)
      refine Prod.ext (leftLp_linearization_eq (C' := C') h hp hz.1 hR hza hD 0 hJ
        (fun x hx => edge_smul_eq X w hx) ?_)
          (snd_linearization_eq hF hz ha hR hza hC hD hD' 0 hw hJ)
      rw [map_zero]
      exact hD'.pair (hc.hasCompactSupport_smul_comp hw) (hc.isJet_cutJets hF hJ)
  intro y
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero]
  exact congrArg (fun A : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T'.volume × Φ' => A y) h0

end FurtherProofs.MonopoleKnot
