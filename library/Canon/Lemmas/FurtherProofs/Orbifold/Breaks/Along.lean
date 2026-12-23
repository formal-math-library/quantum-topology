/-
Lower bounds of dimensions over orbifolds for parameters which tend to infinity.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.OnePiece
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.StretchedIndices
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Whole
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.Orbifold.Count.RegularPaths

/-!
# Dimensions far out in families over orbifolds

The parameters of a family of equations tend to infinity, or near one parameter.  A lower bound of
the dimensions of solutions along such a filter holds also for solutions which break in the limit.
A family whose solutions are regular up to the dimension one, and have at least this dimension far
out, is complete.  Its solutions of dimension zero lie over a bounded set and can be counted.

## Main definitions

* `FurtherProofs.Orbifold.Family.HasDimensionsAlong P W ℱ n`: lower bounds of dimensions
  along the filter `ℱ`.
* `FurtherProofs.Orbifold.Family.IsComplete P W`: complete families.
* `FurtherProofs.Orbifold.Family.IsAlmostComplete P W`: the same up to the dimension zero.

## Main results

* `FurtherProofs.Orbifold.Family.HasDimensionsFrom.hasDimensionsAlong`: near one parameter.
* `FurtherProofs.Orbifold.Family.HasDimensionsAlong.eventually_of_single`,
  `FurtherProofs.Orbifold.Family.HasDimensionsAlong.eventually`: the solutions.
* `FurtherProofs.Orbifold.Family.IsAlmostComplete.exists_isRegularOver`: counting solutions.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAmple.exists_isComplete`: each family which is
  regular far out becomes complete by a change over a compact set.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε}

namespace Family

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P P' : Family F Λ}
  {ℱ ℱ' : Filter Λ} {n n' : ℤ} {ν : ℕ}

/-- The equation of the family `P` for the parameter `l`. -/
abbrev single (P : Family F Λ) (l : Λ) : Family F Unit := P.comp (f := fun _ => l) contDiff_const

/-- **Lower bounds of dimensions** along the filter `ℱ` of parameters, also for solutions which
break. -/
def HasDimensionsAlong (P : Family F Λ) (W : F.Ends N ε) (ℱ : Filter Λ) (n : ℤ) : Prop :=
  ∀ ⦃ι : Type⦄ (l : Ultrafilter ι) ⦃z : ι → Λ⦄, Tendsto z l ℱ → HasIndicesFrom (l : Filter ι)
    (fun _ => W) (fun i => P.single (z i)) ((n - finrank ℝ Λ : ℤ) : ℝ)

theorem HasDimensionsAlong.mono (h : P.HasDimensionsAlong W ℱ n) (hℱ : ℱ' ≤ ℱ) (hn : n' ≤ n) :
    P.HasDimensionsAlong W ℱ' n' := by
  intro ι l z hz
  have h1 := h l (hz.mono_right hℱ)
  refine ⟨h1.exists_energy_le, h1.eventually_innerPart_le, fun hA hq c hc δ hδ => ?_⟩
  filter_upwards [h1.le hA hq hc δ hδ] with i hi
  have h2 : ((n' - finrank ℝ Λ : ℤ) : ℝ) ≤ ((n - finrank ℝ Λ : ℤ) : ℝ) :=
    Int.cast_le.2 (by omega)
  linarith

/-- Finitely many filters. -/
theorem HasDimensionsAlong.iSup {β : Type*} [Finite β] {ℱ : β → Filter Λ}
    (h : ∀ b, P.HasDimensionsAlong W (ℱ b) n) : P.HasDimensionsAlong W (⨆ b, ℱ b) n := by
  intro ι l z hz
  obtain ⟨b, hb⟩ : ∃ b, Tendsto z l (ℱ b) := by
    by_contra! hc
    choose s hs hs' using fun b => not_tendsto_iff_exists_frequently_notMem.1 (hc b)
    have h1 : ∀ᶠ i in (l : Filter ι), z i ∈ ⋃ b, s b :=
      hz (mem_iSup.2 fun b => mem_of_superset (hs b) (subset_iUnion s b))
    have h2 : ∀ᶠ i in (l : Filter ι), ∀ b, z i ∉ s b :=
      eventually_all.2 fun b => Ultrafilter.frequently_iff_eventually.1 (hs' b)
    obtain ⟨i, h1, h2⟩ := (h1.and h2).exists
    obtain ⟨b, hb⟩ := mem_iUnion.1 h1
    exact h2 b hb
  exact h b l hb

/-- **Families which are the same** far out have the same dimensions there. -/
theorem HasDimensionsAlong.congr (h : P.HasDimensionsAlong W ℱ n)
    (hP : P'.fixedTerm = P.fixedTerm) (hPP : ∀ᶠ l in ℱ, P'.AgreesAt l P l) :
    P'.HasDimensionsAlong W ℱ n :=
  fun _ l _ hz => (h l hz).congr (fun _ => hP) (hz.eventually hPP)

/-- **Parameters which depend on others.** -/
theorem HasDimensionsAlong.comp (h : P.HasDimensionsAlong W ℱ n) {Λ' : Type}
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) {𝒢 : Filter Λ'}
    (hℱ : Tendsto f 𝒢 ℱ) : (P.comp hf).HasDimensionsAlong W 𝒢 (n + finrank ℝ Λ' - finrank ℝ Λ) := by
  intro ι l z hz
  have h1 := h l (hℱ.comp hz)
  rwa [add_sub_right_comm, add_sub_cancel_right]

section One

variable [T2Space M] [FiniteDimensional ℝ Λ] (hM : HasIndexStep ν I M) (hN : ∀ k, (N k).IsMorse)
  (hP : P.IsCylindrical W)
include hN hP

include hM in
/-- **Near one parameter** the dimensions are those of its solutions. -/
theorem HasDimensionsFrom.hasDimensionsAlong [SigmaCompactSpace M]
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {l₀ : Λ}
    (h : P.HasDimensionsFrom W {l₀} n) : P.HasDimensionsAlong W (𝓝 l₀) n := by
  intro ι l z hz
  have h1 := h.hasIndicesFrom hM hN hW hP hz (p := fun i => P.single (z i))
    (fun i => P.agreesAt_comp _ _) fun i => rfl
  push_cast
  exact h1

omit hP in
/-- The dimensions of the solutions for one parameter. -/
theorem hasDimensionsFrom_of_single {l : Λ} (hP : (P.single l).IsCylindrical W)
    (h : (P.single l).HasDimensionsFrom W univ (n - finrank ℝ Λ)) :
    P.HasDimensionsFrom W {l} n := by
  intro x d z hz hzl
  obtain rfl : z.1 = l := hzl
  have (k : κ) := (hN k).connectedSpace
  obtain ⟨c, -, hc, -⟩ := W.exists_hasIndices (fun k => (hN k).isRegular) hP.isAdapted
    fun k => (N k).isAdapted_family Unit
  obtain ⟨d₁, h1, h2⟩ := HasIndices.exists_hasDimension (P := P) (fun k => (hN k).isRegular) hc
    hP.isAdapted (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) (hP.isStraight ())
      hz.1.isField hz.1.equation_eq_zero hz.2.1
  obtain ⟨d₂, h3, (h4 : (d₂ : ℝ) = 4 * F.charge z.2 + c x + _ - _)⟩ :=
    HasIndices.exists_hasDimension (P := P.single z.1) (fun k => (hN k).isRegular) hc hP.isAdapted
    (F.theory.isCondition_of_subsingleton fun (_ : Unit) _ => ()) (z := ((), z.2)) (hP.isStraight _)
      hz.1.isField hz.1.equation_eq_zero hz.2.1
  obtain rfl := hasDimension_eq hz.2.2 h1
  have h5 := h ((), z.2) ⟨⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, hz.2.1, h3⟩ trivial
  rw [finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero] at h2 h4
  have h6 : (d : ℝ) = (d₂ + finrank ℝ Λ : ℤ) := by
    push_cast
    linarith
  have h7 := Int.cast_injective h6
  omega

omit hP [FiniteDimensional ℝ Λ] in
/-- **The solutions** of the single equations have these dimensions. -/
theorem HasDimensionsAlong.eventually_single (h : P.HasDimensionsAlong W ℱ n)
    (hP : ∀ᶠ l in ℱ, (P.single l).IsCylindrical W) :
    ∀ᶠ l in ℱ, (P.single l).HasDimensionsFrom W univ (n - finrank ℝ Λ) := by
  by_contra h0
  let s : Set Λ := {l | ¬(P.single l).HasDimensionsFrom W univ (n - finrank ℝ Λ) ∧
    (P.single l).IsCylindrical W}
  have h1 : (comap ((↑) : s → Λ) ℱ).NeBot := comap_neBot_iff_frequently.2
    (((not_eventually.1 h0).and_eventually hP).mono fun l hl => ⟨⟨l, hl⟩, rfl⟩)
  let l : Ultrafilter (s × ℕ) := .of (comap (↑) ℱ ×ˢ atTop)
  have h2 : Tendsto Prod.fst (l : Filter (s × ℕ)) (comap (↑) ℱ) :=
    tendsto_fst.mono_left (Ultrafilter.of_le _)
  obtain ⟨i, h3⟩ := ((h l (tendsto_comap.comp h2)).eventually_hasDimensionsFrom hN
    (fun i => i.1.2.2) (ρ := fun i => (i.2 : ℝ)) (tendsto_natCast_atTop_atTop.comp
      (tendsto_snd.mono_left (Ultrafilter.of_le _)))).exists
  exact i.1.2.1 h3

omit hP in
/-- **The solutions** have these dimensions, if the equations are cylindrical far out. -/
theorem HasDimensionsAlong.eventually_of_single (h : P.HasDimensionsAlong W ℱ n)
    (hP : ∀ᶠ l in ℱ, (P.single l).IsCylindrical W) : ∀ᶠ l in ℱ, P.HasDimensionsFrom W {l} n := by
  filter_upwards [hP, h.eventually_single hN hP] with l using hasDimensionsFrom_of_single hN

/-- **The solutions** have these dimensions. -/
theorem HasDimensionsAlong.eventually (h : P.HasDimensionsAlong W ℱ n) :
    ∀ᶠ l in ℱ, P.HasDimensionsFrom W {l} n :=
  h.eventually_of_single hN
    (.of_forall fun l => ⟨fun _ => hP.isStraight l, hP.isAdapted, hP.exists_isLocalOver⟩)

include hM in
/-- **Closed sets of parameters**, also for parameters which tend to infinity. -/
theorem HasDimensionsAlong.principal [SigmaCompactSpace M]
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (h : P.HasDimensionsAlong W (cocompact Λ) n) {S : Set Λ} (hS : IsClosed S)
    (hSn : ∀ l ∈ S, P.HasDimensionsFrom W {l} n) : P.HasDimensionsAlong W (𝓟 S) n := by
  intro ι l z hz
  by_cases hK : ∃ K, IsCompact K ∧ ∀ᶠ i in (l : Filter ι), z i ∈ K
  · obtain ⟨K, hK, hzK⟩ := hK
    obtain ⟨l₀, -, hl⟩ := hK.ultrafilter_le_nhds' (l.map z) hzK
    exact (hSn l₀ (hS.mem_of_tendsto hl (tendsto_principal.1 hz))).hasDimensionsAlong hM hN hP
      hW l hl
  · push Not at hK
    refine h l (hasBasis_cocompact.tendsto_right_iff.2 fun K hK' => ?_)
    exact hK K hK'

end One

/-- **Almost complete families.**  The solutions are regular up to the dimension zero, and far out
they have at least the dimension one. -/
structure IsAlmostComplete (P : Family F Λ) (W : F.Ends N ε) : Prop where
  isRegularTo (x : ∀ k, (N k).CriticalClass) :
    (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0
  hasDimensionsAlong : P.HasDimensionsAlong W (cocompact Λ) 1

/-- **Complete families.**  The solutions are regular up to the dimension one, and far out they have
at least this dimension. -/
structure IsComplete (P : Family F Λ) (W : F.Ends N ε) : Prop where
  isRegularTo (x : ∀ k, (N k).CriticalClass) :
    (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1
  hasDimensionsAlong : P.HasDimensionsAlong W (cocompact Λ) 1

theorem IsComplete.isAlmostComplete (h : P.IsComplete W) : P.IsAlmostComplete W :=
  ⟨fun x z hz L hL hF hd => h.isRegularTo x z hz L hL hF (hd.trans zero_le_one),
    h.hasDimensionsAlong⟩

section

variable [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] (hM : HasIndexStep ν I M)
  (hN : ∀ k, (N k).IsMorse) (hP : P.IsCylindrical W)
  (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
include hM hN hP hW

/-- There are no solutions of negative dimension, also for solutions which break. -/
theorem IsAlmostComplete.hasDimensionsAlong_top (h : P.IsAlmostComplete W) :
    P.HasDimensionsAlong W ⊤ 0 := by
  rw [← principal_univ]
  refine (h.hasDimensionsAlong.mono le_rfl zero_le_one).principal hM hN hP hW isClosed_univ
    fun l _ x d z hz _ => ?_
  by_contra! hd
  exact hd.not_ge ((h.isRegularTo x).nonneg ⟨hz.1, hz.2.1⟩ hz.2.2 hd.le)

/-- **Almost complete families can be counted**: the solutions of dimension zero lie over a bounded
set. -/
theorem IsAlmostComplete.exists_isRegularOver (h : P.IsAlmostComplete W) {K : Set Λ}
    (hK : IsCompact K) :
    ∃ U, K ⊆ U ∧ P.IsRegularOver W (fun _ _ => ()) U 0 ∧ P.HasDimensionsAlong W (𝓟 Uᶜ) 1 := by
  obtain ⟨K', hK', h1⟩ := hasBasis_cocompact.eventually_iff.1
    (h.hasDimensionsAlong.eventually hN hP)
  obtain ⟨r, hr⟩ := (hK.union hK').isBounded.subset_ball 0
  have h2 {l : Λ} (hl : l ∉ Metric.ball 0 r) : P.HasDimensionsFrom W {l} 1 :=
    h1 fun hl' => hl (hr (.inr hl'))
  have h3 {k : ℤ} (hk : k ≤ 0) (x : ∀ k, (N k).CriticalClass) :
      (P.problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure (Metric.ball 0 r)} k :=
    fun z hz L hL hF hd => h.isRegularTo x z ⟨hz.1, hz.2.1⟩ L hL hF (hd.trans hk)
  have hU : IsOpen (Metric.ball (0 : Λ) r) := Metric.isOpen_ball
  refine ⟨Metric.ball 0 r, subset_union_left.trans hr, ⟨hP,
    F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => (), hU,
    (isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall, h3 le_rfl, h3 (by norm_num),
    fun x z hz hzU => ?_⟩,
    h.hasDimensionsAlong.principal hM hN hP hW hU.isClosed_compl fun l => h2⟩
  exact absurd (h2 (hU.frontier_eq ▸ hzU).2 z hz rfl) (by norm_num)

/-- There are no solutions of negative dimension, also for solutions which break. -/
theorem IsComplete.hasDimensionsAlong_top (h : P.IsComplete W) : P.HasDimensionsAlong W ⊤ 0 :=
  h.isAlmostComplete.hasDimensionsAlong_top hM hN hP hW

/-- **Complete families can be counted**: the solutions of dimension zero lie over a bounded set. -/
theorem IsComplete.exists_isRegularOver (h : P.IsComplete W) {K : Set Λ} (hK : IsCompact K) :
    ∃ U, K ⊆ U ∧ P.IsRegularOver W (fun _ _ => ()) U 0 ∧ P.HasDimensionsAlong W (𝓟 Uᶜ) 1 :=
  h.isAlmostComplete.exists_isRegularOver hM hN hP hW hK

end

end Family

/-- **Families can be made complete** by a change over a compact set. -/
theorem QuaternionBundle.Ends.IsAmple.exists_isComplete {Q : Perturbation F}
    {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} (h : W.IsAmple Q 𝒟) {Λ : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P₀ : Family F Λ}
    (hP₀ : P₀.IsIn W Q 𝒟)
    (h0 : P₀.HasDimensionsAlong W (cocompact Λ) 1) (h1 : ∀ᶠ l in cocompact Λ, ∀ x,
      (P₀.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 = l} 1) :
    ∃ P : Family F Λ, P.IsIn W Q 𝒟 ∧ P.IsComplete W ∧ ∀ᶠ l in cocompact Λ, P.AgreesAt l P₀ l := by
  obtain ⟨K, hK, h2⟩ := hasBasis_cocompact.eventually_iff.1 h1
  obtain ⟨b, hb⟩ := hK.isBounded.subset_ball 0
  have hU : IsOpen (Metric.ball (0 : Λ) b) := Metric.isOpen_ball
  obtain ⟨P, hP, ⟨K', hK'U, hK', hPP⟩, hPr⟩ := h.exists_isRegularTo hP₀ hU
    ((isCompact_closedBall 0 b).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall) hK.isClosed.isOpen_compl
    (fun l hl hl' => (hU.frontier_eq ▸ hl).2 (hb hl')) le_rfl fun x z hz =>
      h2 hz.2.2 x z ⟨hz.1, hz.2.1, rfl⟩
  have h3 : ∀ᶠ l in cocompact Λ, P.AgreesAt l P₀ l := hasBasis_cocompact.eventually_iff.2
    ⟨K', hK', fun l hl => hPP l hl⟩
  refine ⟨P, hP, ⟨fun x z hz => ?_, h0.congr (hP.fixedTerm_eq.trans hP₀.fixedTerm_eq.symm) h3⟩, h3⟩
  by_cases hzU : z.1 ∈ Metric.ball 0 b
  · exact hPr x z ⟨hz.1, hz.2, subset_closure hzU⟩
  · have h4 : (P.problem fun _ _ => ()).AgreesNear (P₀.problem fun _ _ => ()) z.1 := by
      filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds fun hz' => hzU (hK'U hz')] with l hl
      exact ⟨(hPP l hl).1, (hPP l hl).2, rfl⟩
    exact fun L hL hF hd => h2 (fun hz' => hzU (hb hz')) x z ⟨h4.isSolution hz.1, hz.2, rfl⟩ L
      (h4.isLinearization hL) hF hd

end FurtherProofs.Orbifold
