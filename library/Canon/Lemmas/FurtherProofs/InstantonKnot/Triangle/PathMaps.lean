/-
The maps of Floer complexes which belong to paths of metrics and perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ChainMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.RigidPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Frame

/-!
# The maps of paths

The numbers of solutions on a path between two data on a bordism are a map of Floer complexes, up to
homotopy.  To know this map it is enough to count on a path for which the solutions of dimension at
most zero are regular.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.IsPathNumber.exists_isRegularOver`: the solutions of
  dimension zero on a path, and its ends.
* `FurtherProofs.InstantonKnot.Bordism.ComparisonLaws.isPathMap`: **the map of a path**.
* `FurtherProofs.InstantonKnot.Bordism.ComparisonLaws.comp_chainMap`: the map of regular data is a
  chain map.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Metric
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Q : Perturbation F}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

/-- **Regular families** are regular over an open set if no solution of dimension zero lies at its
boundary. -/
theorem Family.IsRegularIn.isRegularOver {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {k : ℤ}
    (hP : P.IsRegularIn W Q 𝒟 k) (hk : 0 ≤ k) {U : Set Λ} (hU : IsOpen U)
    (hUc : IsCompact (closure U))
    (h : ∀ x, ∀ z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x},
      (P.problem fun _ _ => ()).HasDimension z 0 → z.1 ∉ frontier U) :
    P.IsRegularOver W (fun _ _ => ()) U 0 where
  isCylindrical := hP.toIsCylindrical
  isCondition := F.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const
  isOpen := hU
  isCompact_closure := hUc
  isRegularTo x z hz L hL hF hk' := hP.isRegularTo x z ⟨hz.1, hz.2.1⟩ L hL hF (hk'.trans hk)
  isRegularTo_neg x z hz L hL hF hk' :=
    hP.isRegularTo x z ⟨hz.1, hz.2.1⟩ L hL hF (hk'.trans (by linarith))
  notMem_frontier x z hz := h x z ⟨hz.1, hz.2.1⟩ hz.2.2

namespace Bordism

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] {N N' : FloerSlice}
  {W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => N') (endSign Unit Unit)}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r r' : Unit → ℕ} {σ : SignSystem W Q o₀ r r'}
  {p q : Family F Unit}

/-- **Paths and their ends.**  At its ends a path is equal to regular data, and all its solutions of
dimension zero lie in a bounded part `U`. -/
theorem IsPathNumber.exists_isRegularOver {a : Entries (fun _ : Unit => N) fun _ : Unit => N'}
    (h : IsPathNumber σ 𝒟 p q a) :
    ∃ (P : Family F (Unit × ℝ)) (hP : P.IsIn W Q 𝒟) (U : Set (Unit × ℝ)) (p₁ q₁ : Family F Unit),
      (p₁.IsRegularIn W Q 𝒟 0 ∧ p.AgreesAt () p₁ () ∧
        ∀ t ≤ -1, ∀ᶠ m in 𝓝 ((), t), P.AgreesAt m p₁ ()) ∧
      (q₁.IsRegularIn W Q 𝒟 0 ∧ q.AgreesAt () q₁ () ∧
        ∀ t ≥ 1, ∀ᶠ m in 𝓝 ((), t), P.AgreesAt m q₁ ()) ∧
      (∀ t, |t| ≤ 1 → ((), t) ∈ U) ∧ P.IsRegularOver W (fun _ _ => ()) U 0 ∧
        a = fun x y => (σ.number hP.toIsOver U (limits x y) : ℂ) := by
  obtain ⟨P, hP, hp, hq, rfl⟩ := h
  have h1 {d : Family F Unit} {t : ℝ} (hd : ∀ᶠ m in 𝓝 ((), t), P.AgreesAt m d ()) :
      ∃ d₁ : Family F Unit, d₁.IsRegularIn W Q 𝒟 0 ∧ d.AgreesAt () d₁ () := by
    refine ⟨P.comp (f := fun _ => ((), t)) contDiff_const, ⟨hP.comp _, fun x z hz => ?_⟩,
      hd.self_of_nhds.symm⟩
    have h2 : (P.problem fun _ _ => ()).AgreesNear
        (((P.comp (f := fun _ => ((), t)) contDiff_const).problem fun _ _ => ()).comp Prod.fst)
          ((), t) := hd.mono fun m hm => ⟨(hm.trans hd.self_of_nhds.symm).1,
            (hm.trans hd.self_of_nhds.symm).2, rfl⟩
    exact (h2.isRegularTo_iff (k := 0) (A := z.2)).1
      ((hP.isRegularTo x).mono (singleton_subset_iff.2 hz.2)) z ⟨hz.1, rfl⟩
  have hn (l : Unit × ℝ) : ‖l‖ = |l.2| := by
    rw [Prod.norm_def, Subsingleton.elim l.1 0, norm_zero, Real.norm_eq_abs]
    exact max_eq_right (abs_nonneg _)
  have h2 {x} {z} (hz : z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x})
      (h0 : (P.problem fun _ _ => ()).HasDimension z 0) : ‖z.1‖ < 1 := by
    by_contra! hc
    rcases le_abs.1 (hc.trans_eq (hn _)) with hc | hc
    · exact not_hasDimension_zero (hP.isRegularTo x) hz (hq _ hc) h0
    · exact not_hasDimension_zero (hP.isRegularTo x) hz (hp _ (le_neg_of_le_neg hc)) h0
  obtain ⟨p₁, hp₁, hp₁'⟩ := h1 (hp (-1) le_rfl)
  obtain ⟨q₁, hq₁, hq₁'⟩ := h1 (hq 1 le_rfl)
  refine ⟨P, hP.toIsIn, ball 0 2, p₁, q₁,
    ⟨hp₁, hp₁', fun t ht => (hp t ht).mono fun m hm => hm.trans hp₁'⟩,
    ⟨hq₁, hq₁', fun t ht => (hq t ht).mono fun m hm => hm.trans hq₁'⟩,
    fun t ht => mem_ball_zero_iff.2 ((hn _).trans_lt (ht.trans_lt one_lt_two)),
    hP.isRegularOver zero_le_one isOpen_ball isBounded_ball.isCompact_closure
      fun x z hz h0 h3 => ?_, funext₂ fun x y => congrArg Int.cast (σ.number_congr _ fun z hz h0 =>
        iff_of_true trivial (mem_ball_zero_iff.2 ((h2 hz h0).trans one_lt_two)))⟩
  linarith [h2 hz h0, mem_sphere_zero_iff_norm.1 (frontier_ball_subset_sphere h3)]

/-- Maps which are homotopic to the map of a path. -/
theorem IsPathMap.add_sub {f : (N.Generator →₀ ℂ) →ₗ[ℂ] N'.Generator →₀ ℂ}
    (h : IsPathMap σ 𝒟 p q f) (G : (N.Generator →₀ ℂ) →ₗ[ℂ] N'.Generator →₀ ℂ) :
    IsPathMap σ 𝒟 p q
      (f + N'.orientation.differential ∘ₗ G - G ∘ₗ N.orientation.differential) := by
  obtain ⟨a, ha, K, rfl⟩ := h
  refine ⟨a, ha, K + G, ?_⟩
  rw [LinearMap.comp_add, LinearMap.add_comp]
  abel

/-- Matrices whose difference is a homotopy. -/
private theorem chainMap_eq_of_sub {a b K : Entries (fun _ : Unit => N) fun _ : Unit => N'}
    (h : a - b = K.differentialRight r - K.differentialLeft r') :
    b.chainMap = a.chainMap + N'.orientation.differential ∘ₗ K.chainMap -
      K.chainMap ∘ₗ N.orientation.differential := by
  rw [← K.chainMap_differentialRight r, ← K.chainMap_differentialLeft r', ← Entries.chainMap_add,
    ← Entries.chainMap_sub, ← sub_sub_cancel a b, h, sub_sub_eq_add_sub]

/-- **The map of a path** whose solutions of dimension at most zero are regular.  Beyond the data
`p` and `q` the path does not change at connections. -/
theorem ComparisonLaws.isPathMap (h : ComparisonLaws σ 𝒟)
    (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
    (hp : p.IsRegularIn W Q 𝒟 0) (hq : q.IsRegularIn W Q 𝒟 0) {P : Family F (Unit × ℝ)}
    (hP : P.IsIn W Q 𝒟) (hPp : ∀ t ≤ -1, ∀ᶠ m in 𝓝 ((), t), P.CoincidesAt m p ())
    (hPq : ∀ t ≥ 1, ∀ᶠ m in 𝓝 ((), t), P.CoincidesAt m q ()) {U : Set (Unit × ℝ)}
    (hU : ∀ t, |t| ≤ 1 → ((), t) ∈ U)
    (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} 0) :
    IsPathMap σ 𝒟 p q
      (Entries.chainMap fun x y => (σ.number hP.toIsOver U (limits x y) : ℂ)) := by
  obtain ⟨a, ha⟩ := h.exists_isPathNumber hp hq
  obtain ⟨K, hK⟩ := ha.exists_sub_eq h h𝒟 hP hPp hPq hU hr
  exact ⟨a, ha, K.chainMap, chainMap_eq_of_sub hK⟩

/-- **The map of regular data** commutes with the differentials. -/
theorem ComparisonLaws.comp_chainMap (h : ComparisonLaws σ 𝒟)
    (hd : ∀ N : FloerSlice, N.differential * N.differential = 0) (hp : p.IsRegularIn W Q 𝒟 0) :
    N'.orientation.differential ∘ₗ
        (Entries.chainMap fun x y => (σ.number hp.toIsOver univ (limits x y) : ℂ)) =
      (Entries.chainMap fun x y => (σ.number hp.toIsOver univ (limits x y) : ℂ)) ∘ₗ
        N.orientation.differential := by
  rw [← Entries.chainMap_differentialLeft _ r', ← Entries.chainMap_differentialRight _ r]
  exact congrArg _ (h.differentialRight_eq (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) hd FloerSlice.parity_of_differential_ne_zero hp).symm

end Bordism

end FurtherProofs.InstantonKnot
