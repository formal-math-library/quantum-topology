/-
Numbers of solutions over orbifolds where the solutions of low energy are known.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Energy
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Laws
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Along
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.NearLowest

/-!
# Solutions of lowest energy and numbers of solutions over orbifolds

A family of equations has one solution of low energy from each generator `x` to its image `s x`
under a permutation.  Then the numbers of its solutions form an invertible matrix.

## Main results

* `FurtherProofs.Orbifold.Bordism.exists_isComplete_of_hasLowest`: the numbers `1` and `-1`.
* `FurtherProofs.Orbifold.Bordism.exists_isUnit_of_hasLowest`: **the matrix is invertible**.
-/

open Set Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

/-- A matrix with the entries `1` and `-1` on a permutation is invertible, if all other entries go
down. -/
private theorem isUnit_of_height {G : Type*} [Fintype G] [DecidableEq G] {a : Matrix G G ℤ}
    (s : Equiv.Perm G) {α : Type*} [LinearOrder α] (h : G → α) (h1 : ∀ x, |a x (s x)| = 1)
    (h2 : ∀ x y, y ≠ s x → a x y ≠ 0 → h y < h (s x)) : IsUnit a := by
  let B : Matrix G G ℤ := (a.submatrix id s).transpose
  have hB : B.BlockTriangular (h ∘ s) := fun i j hij => by
    by_contra hc
    exact (h2 j (s i) (fun hs => hij.ne (congrArg h hs).symm) hc).not_gt hij
  have h3 : IsUnit B.det := by
    rw [hB.det]
    refine IsUnit.prod_iff.2 fun b _ => ?_
    have h4 : B.toSquareBlock (h ∘ s) b = Matrix.diagonal fun i => B i.1 i.1 := by
      ext i j
      obtain rfl | hij := eq_or_ne i j
      · rw [Matrix.diagonal_apply_eq]
        rfl
      · rw [Matrix.diagonal_apply_ne _ hij]
        by_contra hc
        have h5 := h2 j (s i) (fun hs => hij (Subtype.ext (s.injective hs))) hc
        exact h5.ne (i.2.trans j.2.symm)
    rw [h4, Matrix.det_diagonal]
    exact IsUnit.prod_iff.2 fun i _ => Int.isUnit_iff_abs_eq.2 (h1 i)
  rw [Matrix.det_transpose, Matrix.det_permute'] at h3
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right h3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {ι κ : Type}
  [Fintype ι] [Fintype κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {W : F.Ends (slice N N') (endSign ι κ)} {Q : Perturbation F} {r : ι → ℕ} {r' : κ → ℕ} {R : ℝ}
  {ν : ℕ} {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} {Λ : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}

omit [Fintype ι] [Fintype κ] in
/-- There is no number of solutions if none has the dimension zero. -/
private theorem number_eq_zero (σ : SignSystem W Q r r') {P : Family F Λ} (hP : P.IsOver W Q) {x}
    (h : ∀ z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x},
      ¬(P.problem fun _ _ => ()).HasDimension z 0) : σ.number hP univ x = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun c => if_neg fun hr =>
    h _ ⟨c.out.2.1, c.out.2.2.1⟩ hr.hasDimension

/-- **Families whose solutions of low energy are known** become complete by a change over a compact
set.  Then the number of solutions is `1` or `-1` where there is a solution of low energy.  It is
zero where there is none and all solutions of dimension zero have low energy. -/
theorem exists_isComplete_of_hasLowest (σ : SignSystem W Q r r') (h𝒟 : W.IsContinuationClass 𝒟 R)
    (hM : HasIndexStep ν I M)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hP : P.IsIn W Q 𝒟) (h1 : ∀ᶠ l in cocompact Λ, ∀ x,
      (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 = l} 1)
    (h2 : P.HasDimensionsAlong W (cocompact Λ) 1) {e : ℝ}
    {X : Set (∀ k, (slice N N' k).CriticalClass)}
    (h : W.HasLowest (P.problem fun _ _ => ()) e X) :
    ∃ (P' : Family F Λ) (hP' : P'.IsIn W Q 𝒟), P'.IsComplete W ∧
      (∀ᶠ l in cocompact Λ, P'.AgreesAt l P l) ∧ ∀ x,
        (x ∈ X → |σ.number hP'.toIsOver univ x| = 1) ∧
        (x ∉ X → (∀ z ∈ (P'.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x},
          (P'.problem fun _ _ => ()).HasDimension z 0 → W.limitEnergy x (F.charge z.2) ≤ e) →
            σ.number hP'.toIsOver univ x = 0) := by
  have hN (k) : (slice N N' k).IsMorse := FloerSlice.isMorse _
  have hN' (k) := (hN k).isRegular
  have _ (k) := (hN k).connectedSpace
  have _ (k) := (hN k).finite
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  -- far out the solutions are regular and have at least the dimension one
  obtain ⟨K₀, hK₀, h3⟩ := hasBasis_cocompact.eventually_iff.1
    (h1.and (h2.eventually hN hP.toIsCylindrical))
  obtain ⟨b, hb⟩ := hK₀.isBounded.subset_ball 0
  have hU : IsOpen (Metric.ball (0 : Λ) b) := Metric.isOpen_ball
  have hU' : IsCompact (closure (Metric.ball (0 : Λ) b)) :=
    (isCompact_closedBall 0 b).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hmem {x z} (hz : z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x})
      (hd : (P.problem fun _ _ => ()).HasDimension z 0) : z.1 ∈ Metric.ball (0 : Λ) b := by
    by_contra hc
    exact absurd ((h3 fun h => hc (hb h)).2 z ⟨hz.1, hz.2, hd⟩ rfl) (by norm_num)
  obtain ⟨S, hS, h0, ⟨K, hKU, hK, hKS⟩, hr⟩ := hP.exists_isRegularTo h𝒟
    (fun U hU => hW U (isClopenOnStrata hU)) hN' (fun e => (Sum.elim N N' e).exists_detects) hU hU'
    hK₀.isClosed.isOpen_compl (fun l hl hl' => (hU.frontier_eq ▸ hl).2 (hb hl')) le_rfl
    fun x z hz => (h3 hz.2.2).1 x z ⟨hz.1, hz.2.1, rfl⟩
  have h4 : ((S.comp (f := fun l => (l, (0 : ℝ))) (by fun_prop)).problem fun _ _ => ()) =
      P.problem fun _ _ => () := by
    have h4 (l) : S.metric (l, 0) = P.metric l ∧ S.term (l, 0) = P.term l := h0 l
    exact congrArg₂ (fun p q => (⟨p, q, fun _ _ => ()⟩ : Problem F.theory Λ Unit))
      (funext fun l => (h4 l).1) (funext fun l => (h4 l).2)
  have h5 := hS.toIsCylindrical.eventually_of_hasLowest hM hW hN'
    (fun k B hB _ hφ h0 => (hN' k).eq_zero_of_covForm hB ⟨hφ, .of_compactSpace _, h0⟩)
    (w₀ := (0 : ℝ)) (h4 ▸ h) hU hU' fun x z hz he =>
      hmem (h4 ▸ hz) (h.of_le (h4 ▸ hz) he).2.2.hasDimension
  obtain ⟨n, hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually h5).exists
  rw [one_div] at hn
  let P' : Family F Λ := S.comp (f := fun l => (l, (n + 1 : ℝ)⁻¹)) (by fun_prop)
  have hP' : P'.IsIn W Q 𝒟 := hS.comp (by fun_prop)
  have h6 : ∀ᶠ l in cocompact Λ, P'.AgreesAt l P l :=
    hasBasis_cocompact.eventually_iff.2 ⟨K, hK, fun l hl => hKS l hl _⟩
  have h7 {l : Λ} (hl : l ∉ K) : (P'.problem fun _ _ => ()).AgreesNear (P.problem fun _ _ => ())
      l := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hl] with m hm
    exact ⟨(hKS m hm _).1, (hKS m hm _).2, rfl⟩
  -- the solutions of dimension zero do not come far out
  have h8 {x z} (hz : z ∈ (P'.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x})
      (hd : (P'.problem fun _ _ => ()).HasDimension z 0) : z.1 ∈ Metric.ball (0 : Λ) b := by
    by_contra hc
    have h9 := h7 fun h => hc (hKU h)
    obtain ⟨L, hL, hF, hi⟩ := hd
    exact hc (hmem ⟨h9.isSolution hz.1, hz.2⟩ ⟨L, h9.isLinearization hL, hF, hi⟩)
  refine ⟨P', hP', ⟨fun x z hz => ?_, h2.congr (hP'.fixedTerm_eq.trans hP.fixedTerm_eq.symm) h6⟩,
    h6, fun x => ⟨fun hx => ?_, fun hx he => number_eq_zero σ _ fun z hz hd => ?_⟩⟩
  · by_cases hzU : z.1 ∈ closure (Metric.ball (0 : Λ) b)
    · exact hr n x z ⟨hz.1, hz.2, hzU⟩
    · have h9 := h7 fun h => hzU (subset_closure (hKU h))
      exact fun L hL hF hd => (h3 fun h => hzU (subset_closure (hb h))).1 x z
        ⟨h9.isSolution hz.1, hz.2, rfl⟩ L (h9.isLinearization hL) hF hd
  · rw [σ.number_congr hP'.toIsOver (U' := Metric.ball (0 : Λ) b) fun z hz hd =>
      iff_of_true (mem_univ _) (h8 hz hd)]
    have h9 := (σ.isCoherent hP'.toIsOver).isInvariant x
    obtain ⟨z, hz, hr, h10⟩ := ((hn x).2 hx).exists_count_eq fun z hz z' hz' =>
      h9.sgn_eq (F.theory.isCondition_of_subsingleton _) hz.1.isField hz'.1.isField hz.2.1 hz'.2.1
    exact (congrArg _ h10).trans ((σ.signs hP'.toIsOver x).abs_sgn_eq_one hz.2.1 hz.1.isField hr)
  · exact ((hn x).1 hx z.1 (subset_closure (h8 hz hd)) z.2
      ⟨⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, hz.2⟩).not_ge (he z hz hd)

/-- **One solution of low energy from each generator to its image** under a permutation: the numbers
of solutions form an invertible matrix. -/
theorem exists_isUnit_of_hasLowest {N : FloerSlice}
    {W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => N) (endSign Unit Unit)}
    {r r' : Unit → ℕ} (σ : SignSystem W Q r r') (h𝒟 : W.IsContinuationClass 𝒟 R)
    (hM : HasIndexStep ν I M)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hP : P.IsIn W Q 𝒟) (h1 : ∀ᶠ l in cocompact Λ, ∀ x,
      (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 = l} 1)
    (h2 : P.HasDimensionsAlong W (cocompact Λ) 1) {e : ℝ} (s : Equiv.Perm N.Generator)
    (h : W.HasLowest (P.problem fun _ _ => ()) e {x | ∃ t, x = limits (fun _ => t) fun _ => s t}) :
    ∃ (P' : Family F Λ) (hP' : P'.IsIn W Q 𝒟), P'.IsComplete W ∧
      (∀ᶠ l in cocompact Λ, P'.AgreesAt l P l) ∧
        IsUnit (Matrix.of fun x y =>
          σ.number hP'.toIsOver univ (limits (fun _ => x) fun _ => y)) := by
  classical
  obtain ⟨P', hP', h3, h4, h5⟩ := exists_isComplete_of_hasLowest σ h𝒟 hM hW hP h1 h2 h
  refine ⟨P', hP', h3, h4, ?_⟩
  obtain ⟨c, f, hf⟩ := exists_limitEnergy_eq W (Q := Q) (by
    rw [← hP.fixedTerm_eq]
    exact hP.isAdapted)
  refine isUnit_of_height s f (fun x => (h5 _).1 ⟨x, rfl⟩) fun x y hy hxy => ?_
  obtain ⟨z, hz, hze⟩ := h.exists_le ⟨x, rfl⟩
  obtain ⟨-, h6, h7⟩ := h.of_le hz hze
  rw [hf hP.toIsOver hz h7.hasDimension] at h6
  by_contra! hc
  refine hxy ((h5 _).2 (fun ⟨t, ht⟩ => hy ?_) fun z hz hd => ?_)
  · obtain rfl : x = t := congrFun ht (.inl ())
    exact congrFun ht (.inr ())
  · rw [hf hP'.toIsOver hz hd]
    linarith

end FurtherProofs.Orbifold.Bordism
