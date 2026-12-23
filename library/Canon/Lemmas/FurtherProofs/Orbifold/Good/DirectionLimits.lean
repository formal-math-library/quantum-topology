/-
Limits of solutions of small dimension for perturbations which are changed in some directions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ParameterSequences
import Canon.Lemmas.FurtherProofs.Orbifold.Good.DirectionSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.OntoNearby
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LostTrajectory

/-!
# Limits of solutions for perturbations in given directions

On a four-orbifold with cylindrical ends let perturbations of the equation of anti-self-duality tend
to one of them, in finitely many directions.  If the linearised equation is onto at the solutions of
smaller dimension, then solutions of small dimension converge, up to one trajectory.  The directions
which suffice at the limit suffice at almost all of the solutions.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreDirections.exists_limit`
-/

open scoped Topology
open Set Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.AreDirections

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {K : Set M}

omit [T2Space M] [Finite κ] in
/-- **Broken limits** only depend on the connections if the parameters converge. -/
private theorem isBrokenLimit_congr {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] {P : Problem F.theory Λ Φ}
    {P' : Problem F.theory Λ' Φ'} {ι : Type*} {l : Filter ι} {a : ι → Λ} {A : ι → M → FormSpace}
    {a' : Λ} {B : M → FormSpace} {x u : ∀ k, (N k).CriticalClass} {m : ℕ} {q : κ → ℝ}
    (h : W.IsBrokenLimit P l (fun i => (a i, A i)) x (a', B) u m q) {b : ι → Λ'} {b' : Λ'}
    (hb : Tendsto b l (𝓝 b')) (he : P'.equation (b', B) = 0) :
    W.IsBrokenLimit P' l (fun i => (b i, A i)) x (b', B) u m q := by
  obtain ⟨⟨t, ht, h1, h2⟩, h3, h4⟩ := h
  exact ⟨⟨t, ht, ⟨hb, h1.isField, he, h1.mem_withLimits, h1.integrable, h1.tendsto_charge,
    h1.exists_isNear, h1.exists_isClose⟩, h2⟩, h3, h4⟩

/-- **Limits of solutions of small dimension** for perturbations which tend to `Q` in the directions
`R D` with `D` in `S`.  If the linearised equation for `Q` is onto at all solutions of smaller
dimension, there is a limit `B` such that the directions which suffice at `B` suffice nearby. -/
theorem exists_limit {𝒟 : Type} {R : 𝒟 → Perturbation F} (h : W.AreDirections K R)
    (hN : ∀ k, (N k).IsMorse)
    (hN' : ∀ k s t, (((N k).family Unit).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (N k).cylinder.between (fun _ => s) fun _ => t} 1)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {Q : Perturbation F}
    (hQ : (Q.family Unit).IsCylindricalAfter W 0) {j : ℤ} (hj : j ≤ 1)
    (hQj : ∀ A ∈ W.solutionsUpTo Q (j - 1), Q.IsOntoWith ∅ A) {S : Finset 𝒟} {ν : ℕ}
    (hν : S.card + j < ν)
    (hL : ((h.comp ((↑) : S → 𝒟)).family Q).HasInnerLimits W {0} ν) {ι : Type} {l : Ultrafilter ι}
    {ρ : ι → ℝ} (hρ : Tendsto ρ l atTop) {c : ι → 𝒟 → ℝ} (hc : Tendsto c l (𝓝 0))
    {Q' : ι → Perturbation F}
    (hQ' : ∀ i A, F.IsConnection A → (Q' i).toFun A = Q.toFun A + ∑ D ∈ S, c i D • (R D).toFun A)
    {A : ι → M → FormSpace} (hA : ∀ i, A i ∈ W.solutionsUpTo (Q' i) j) :
    ∃ B ∈ W.solutionsUpTo Q j, ∀ T : Finset 𝒟, S ⊆ T → Q.IsOntoWith (R '' T) B →
      ∀ᶠ i in l, (Q' i).IsOntoWith (R '' T) (A i) := by
  classical
  have (k : κ) := (hN k).connectedSpace
  have (k : κ) := (hN k).finite
  have hr (k : κ) := (hN k).isRegular
  have hW := hQ.isCylindrical.isAdapted
  -- the limits at the ends are constant
  choose x' d hd hA using hA
  obtain ⟨x, hx⟩ := (l.map x').eq_pure_of_finite
  have hx : ∀ᶠ i in l, x' i = x :=
    show {x} ∈ l.map x' from hx ▸ mem_pure.2 rfl
  obtain ⟨i₀, hi₀⟩ := hx.exists
  obtain ⟨f, hf, hfx⟩ : ∃ f : ι → ι, (∀ᶠ i in l, f i = i) ∧ ∀ i, x' (f i) = x :=
    ⟨fun i => if x' i = x then i else i₀, hx.mono fun i hi => if_pos hi, fun i => by
      dsimp only
      split_ifs with hi
      exacts [hi, hi₀]⟩
  have hAx (i : ι) : A (f i) ∈ W.withLimits x := hfx i ▸ (hA (f i)).2.1
  -- the families of finitely many directions
  let P (T : Finset 𝒟) := (h.comp ((↑) : T → 𝒟)).family Q
  let a (T : Finset 𝒟) (i : ι) (D : T) : ℝ := if (D : 𝒟) ∈ S then c (f i) D else 0
  have ha (T : Finset 𝒟) : Tendsto (a T) l (𝓝 0) := tendsto_pi_nhds.2 fun D => by
    by_cases hD : (D : 𝒟) ∈ S
    · refine (tendsto_pi_nhds.1 hc D).congr' (hf.mono fun i hi => ?_)
      simp only [a, if_pos hD, hi]
    · exact tendsto_const_nhds.congr fun i => (if_neg hD).symm
  have hR (T : Finset 𝒟) : range (fun D : T => R D) = R '' T := (image_eq_range R T).symm
  have hP (T : Finset 𝒟) (hT : S ⊆ T) (i : ι) (B : M → FormSpace) (hB : F.IsConnection B) :
      (Q' (f i)).toFun B = Q.toFun B + ∑ D : T, a T i D • (R D).toFun B := by
    rw [hQ' _ B hB, Finset.sum_coe_sort T fun D => (if D ∈ S then c (f i) D else 0) • (R D).toFun B]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hT]
  have hP0 (T : Finset 𝒟) (B : M → FormSpace) (_ : F.IsConnection B) :
      Q.toFun B = Q.toFun B + ∑ D : T, (0 : T → ℝ) D • (R D).toFun B := by
    simp
  have hs (T : Finset 𝒟) (hT : S ⊆ T) (i : ι) :
      ((P T).problem fun _ _ => ()).IsSolution (a T i, A (f i)) :=
    ((h.comp _).isSolution_iff (hP T hT i)).2 (hA (f i)).1
  -- a broken limit
  obtain ⟨B, u, q, g, e, d', hB, hg, hi, he, hd', hde⟩ := hL.exists_isBrokenLimit
    ((h.comp ((↑) : S → 𝒟)).isCylindricalAfter Q le_rfl hQ).isCylindrical hN (x := x)
    (z := fun i => (a S i, A (f i))) (ha S) (d := fun i => Fintype.card S + d (f i)) (fun i => by
      have h1 := hd (f i)
      rw [Fintype.card_coe]
      linarith) (fun i => ((h.comp _).mem_solutions_iff (hP S subset_rfl i) hr hW).2
        ⟨(hA (f i)).1, hAx i, (hA (f i)).2.2⟩) hρ
  obtain ⟨t, ht, h1, h2⟩ := hB.exists_isLimitBefore
  have hBx : B ∈ W.withLimits u := h1.mem_withLimits
  have hBs : Q.problem.IsSolution ((), B) := ((h.comp ((↑) : S → 𝒟)).isSolution_iff (hP0 S)).1
    ⟨h1.isField, h1.equation_eq_zero, rfl⟩
  obtain ⟨-, -, hBd⟩ := ((h.comp ((↑) : S → 𝒟)).mem_solutions_iff (hP0 S) hr hW (x := u)
    (d := d' - Fintype.card S)).1 ⟨⟨h1.isField, h1.equation_eq_zero, rfl⟩, hBx, by
      rwa [add_sub_cancel]⟩
  have := Fintype.ofFinite κ
  rw [finsum_eq_sum_of_fintype] at hde
  have he0 : 0 ≤ ∑ k, (e k : ℤ) := Finset.sum_nonneg fun k _ => Int.natCast_nonneg _
  obtain ⟨i₁, hi₁⟩ := hde.exists
  have hdj := hd (f i₁)
  have hBT (T : Finset 𝒟) : Q.IsOntoWith (R '' T) B →
      Surjective (((P T).problem fun _ _ => ()).linearization (0, B)) := by
    rw [← hR]
    exact ((h.comp _).isOntoWith_iff hr hW (hP0 T) hBs.isField
      ((Perturbation.equation_problem_eq_zero_iff hBs.isField.1).1 hBs.equation_eq_zero) hBx).1
  refine ⟨B, ⟨u, _, by omega, hBs, hBx, hBd⟩, fun T hT hB' => ?_⟩
  have hB0 : ((P T).problem fun _ _ => ()).IsSolution (0, B) :=
    ((h.comp ((↑) : T → 𝒟)).isSolution_iff (hP0 T)).2 hBs
  have hBl : W.IsBrokenLimit ((P T).problem fun _ _ => ()) l (fun i => (a T i, A (f i))) x (0, B) u
    0 q := isBrokenLimit_congr hB (ha T) hB0.equation_eq_zero
  have key : ∀ᶠ i in l,
      Surjective (((P T).problem fun _ _ => ()).linearization (a T i, A (f i))) := by
    by_cases hk : ∃ k, e k ≠ 0
    · obtain ⟨k, hk⟩ := hk
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hi₁
      have h4 : 0 ≤ ∑ j ∈ Finset.univ.erase k, (e j : ℤ) :=
        Finset.sum_nonneg fun k _ => Int.natCast_nonneg _
      -- the dimension of the limit is zero
      have h5 : 0 ≤ d' - Fintype.card S := by
        obtain ⟨-, -, L, hL, -, hi⟩ := ((h.comp ((↑) : (∅ : Finset 𝒟) → 𝒟)).mem_solutions_iff
          (hP0 ∅) hr hW).2 ⟨hBs, hBx, hBd⟩
        have h5 := hBT ∅ (by simpa using hQj B ⟨u, _, by omega, hBs, hBx, hBd⟩)
        rw [hL.linearization_eq] at h5
        rw [LinearMap.index_of_surjective (f := L.toLinearMap) h5] at hi
        exact (Nat.cast_nonneg _).trans_eq (hi.trans (by simp))
      have h6 (j : κ) : e j = if j = k then 1 else 0 := by
        split_ifs with hj
        · subst hj
          omega
        · have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Int.natCast_nonneg (e k)).1
            (show ∑ j ∈ Finset.univ.erase k, (e j : ℤ) = 0 by omega) j (by simp [hj])
          exact_mod_cast h2
      exact ((h.comp ((↑) : T → 𝒟)).isCylindricalAfter Q le_rfl
        hQ).eventually_surjective_of_isBrokenLimit hN hN' hM hBl (hs T hT) hAx hg hi k (fun j => by
          rw [he, h6]
          split_ifs <;> simp) (hBT T hB')
    · push Not at hk
      have h4 (k : κ) := (h2 k).eventually_isNearAfter ht (hg k) (by rw [he, hk, Nat.cast_zero])
      obtain rfl : u = x := funext fun k => (h4 k).1
      exact Family.eventually_surjective_linearization W hM (fun k B _ f hf hf0 h0 =>
        (hr k).eq_zero_of_covForm B.2 ⟨hf, .of_compactSpace f, hf0⟩ h0) hB0 hBx (hBT T hB')
          (hs T hT) (ha T) fun δ hδ => hBl.exists_isClose rfl rfl (funext fun k => (h4 k).2.1) hδ
  filter_upwards [key, hf] with i hi hfi
  have h3 := ((h.comp ((↑) : T → 𝒟)).isOntoWith_iff hr hW (hP T hT i) (hA (f i)).1.isField
    ((Perturbation.equation_problem_eq_zero_iff (hA (f i)).1.isField.1).1
      (hA (f i)).1.equation_eq_zero) (hAx i)).2 hi
  rwa [hR, hfi] at h3

end FurtherProofs.Orbifold.QuaternionBundle.Ends.AreDirections
