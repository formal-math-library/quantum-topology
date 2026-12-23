/-
The numbers of monopoles for equations which are constant off a thin slab of a union of cylinders.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Detection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Growth
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.SlabLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.FiniteTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.OntoPath

/-!
# The numbers of monopoles for thin slabs

On a union of cylinders we consider equations which are constant in time off a thin slab.  Between
limits of the same height they have as many monopoles of dimension zero as the constant equations:
along a path between the two such monopoles are compact, and finitely many further perturbations of
the slab make the path regular.  Between other limits there are only monopoles along which the
height falls.  So the numbers of monopoles are a triangular matrix with signs on the diagonal.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.number_eq_of_slab`: paths.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.number_of_slab`: **the matrix**.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {ι : Type} [Fintype ι] {N : ι → SliceDatum} {W : S.Cobordism N N}
  {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M} (h : W.IsCylinder c)
  (hE : finrank ℝ E = 4) (hN : ∀ i, (N i).IsRegular) {s t B : ℝ} (hst : s < t) {D : ι → ℝ}
  (hD : ∀ i, (N i).IsSlope (B + 1) (D i)) {g : ℝ} (hg : ∀ i, (N i).IsFunctionalGap g)
  (hDg : (∑ i, D i) * (t - s) < g) {f : ∀ i, (N i).CriticalClass → ℝ}
  (hf : ∀ i, (N i).IsHeight (f i)) {r : ι ⊕ ι → ℕ}
  {d : ∀ k, (Sum.elim N N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (Sum.elim N N k).Signs}
  (σ : W.SignSystem r d o₀)
include hE hN hst hD hg hDg hf

/-- **The number of monopoles does not change along a path of equations which are constant off a
thin slab**, if the limits have the same height. -/
theorem number_eq_of_slab [Nonempty ι] {x : ∀ k, (Sum.elim N N k).CriticalClass}
    (hx : ∑ i, f i (x (.inl i)) = ∑ i, f i (x (.inr i))) {P : S.Family (Unit × ℝ)} (hP : h.IsOn P)
    (hB : ∀ i, ∀ l ∈ Icc (-1 : ℝ) 1, (h.neck i).HasGrowth
      (fun v x => P.term ((), l) v x - (h.neck i).term 1 v x) (Icc s t) B)
    {F : ℤˣ → S.Family Unit} (hF : ∀ i, (F i).IsCylindrical W)
    (hPF : ∀ i : ℤˣ, ∀ᶠ s in 𝓝 ((i : ℤ) : ℝ), P.AgreesAt ((), s) (F i) ())
    (hr : ∀ i v, ((), v) ∈ ((F i).problem fun _ _ => ()).solutions
      (W.ofDimension ((F i).problem fun _ _ => ()) x 0) →
        ((F i).problem fun _ _ => ()).IsRegular ((), v)) :
    σ.number (hF 1) univ x = σ.number (hF (-1)) univ x := by
  obtain ⟨R, ζ, hRs, hR', hζ, hζs, hdet⟩ := h.exists_seq_detects hN hst
  have hR (j : ℕ) : HasCompactSupport (R j).weight :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hRs j)
  have hC {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
      S.theory.IsCondition fun (_ : Λ) _ => () :=
    S.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const
  have hQ (n : ℕ) : h.IsOn (P.withTerms hP.metric_eq_one hR hζ n) :=
    (hP.comp (f := fun p : Unit × ℝ × (Fin n → ℝ) => (p.1, p.2.1)) (by fun_prop)).addTerms
      (J := Fin n) (fun j => hR j) (fun j => hR' j) (fun j => hζ j) (b := fun j p => p.2.2 j)
        fun j => by fun_prop
  have hd1 : (1 : ℤ) = finrank ℝ (Unit × ℝ) := by simp [finrank_zero_of_subsingleton (M := Unit)]
  have hIcc : IsCompact {l : Unit × ℝ | l.2 ∈ Icc (-1) 1} :=
    (isCompact_univ.prod isCompact_Icc).of_isClosed_subset (isClosed_Icc.preimage continuous_snd)
      fun l hl => ⟨mem_univ _, hl⟩
  -- finitely many perturbations are enough
  obtain ⟨n, hn⟩ := (hP.hasRegularSlices hN hC).exists_surjective_withTerms_of_set
    hP.metric_eq_one hR hζ (x := x) (K := {z | z.1.2 ∈ Icc (-1) 1}) hE
    (fun n => (hQ n).hasRegularSlices hN hC)
    (fun z hz => h.exists_limit_of_slab hN hst hD hg hDg hf hx hP hIcc
      (fun i l hl => (hB i l.2 hl).mono (by linarith)) hd1 hz)
    fun l u hxu hu hz L hL => hdet hP u hxu hu hz hL
  have hd : (finrank ℝ (Fin n → ℝ) : ℤ) = n := by simp
  have hd' : (finrank ℝ (Fin n → ℝ) : ℤ) + 1 = finrank ℝ (Unit × ℝ × (Fin n → ℝ)) := by
    simp [finrank_zero_of_subsingleton (M := Unit), add_comm]
  have hQF (i : ℤˣ) : ∀ᶠ s in 𝓝 ((i : ℤ) : ℝ),
      (P.withTerms hP.metric_eq_one hR hζ n).AgreesAt ((), s, 0) (F i) () :=
    (hPF i).mono fun s hs => (Family.agreesAt_withTerms hP.metric_eq_one hR hζ n ((), s)).trans hs
  -- they are small
  choose A hA0 hAg using fun j => h.exists_hasGrowth (hζ j) (hζs j) (hRs j) (hR' j)
  have hA1 := Finset.sum_nonneg fun (j : Fin n) (_ : j ∈ Finset.univ) => hA0 j
  refine Ends.SignSystem.number_eq_of_surjective hE ((hQ n).hasRegularSlices hN hC)
    (show 0 < (1 + ∑ j : Fin n, A j)⁻¹ by positivity) (fun z hz => ?_)
    (fun z hz hs h0 => hn z (hd ▸ hz) h0 hs) (fun z hz hs hl => ?_) hF hQF σ
  · refine h.exists_limit_of_slab hN hst hD hg hDg hf hx (hQ n)
      (K := {l | l.2.1 ∈ Icc (-1) 1 ∧ ‖l.2.2‖ ≤ (1 + ∑ j : Fin n, A j)⁻¹}) ?_ (fun i l hl => ?_)
      hd' hz
    · refine (isCompact_univ.prod (isCompact_Icc.prod
        (isCompact_closedBall (0 : Fin n → ℝ) _))).of_isClosed_subset ?_ fun l hl =>
          ⟨mem_univ _, hl.1, mem_closedBall_zero_iff.2 hl.2⟩
      exact (isClosed_Icc.preimage (continuous_fst.comp continuous_snd)).inter
        (isClosed_le (continuous_snd.comp continuous_snd).norm continuous_const)
    · refine (((hB i l.2.1 hl.1).add (Neck.HasGrowth.sum (s := Finset.univ) fun (j : Fin n) _ =>
        (hAg j i).const_smul (l.2.2 j))).congr fun v p => ?_).mono (add_le_add_right ?_ B)
      · exact (congrArg (· - (h.neck i).term 1 v (c i p))
          (P.withTerms_term hP.metric_eq_one hR hζ n l v (c i p))).trans (add_sub_right_comm _ _ _)
      · refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          ((norm_le_pi_norm l.2.2 j).trans hl.2) (hA0 j)).trans ?_
        rw [← Finset.mul_sum, inv_mul_le_iff₀ (by positivity)]
        linarith
  · obtain ⟨⟨⟨⟩, s, l⟩, v⟩ := z
    obtain rfl : l = 0 := hl
    obtain ⟨i, rfl⟩ : ∃ i : ℤˣ, ((i : ℤ) : ℝ) = s := by
      have h1 : s ^ 2 = 1 := hs
      rw [sq, mul_self_eq_one_iff] at h1
      rcases h1 with rfl | rfl
      exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩]
    have h1 := hr i v (Ends.mem_solutions_of_agreesAt ((hQ n).hasRegularSlices hN hC)
      ⟨hF i, Sum.rec hN hN, fun t _ => h.exists_lt_time t, hC⟩ (hQF i).self_of_nhds hz ?_)
    · rwa [← Ends.comp_problem (hQF i).self_of_nhds] at h1
    · rw [← hd', finrank_zero_of_subsingleton (M := Unit)]
      simp

variable {P Q : S.Family Unit} (hP : P.IsCylindrical W) (hPc : h.IsConstant P) (hQ : h.IsOn Q)
  (hr : ∀ x, (Q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0)
  {R : S.Family ℝ} (hR : h.IsOn R)
  (hRt : ∀ s v x, R.term s v x = (1 - s) • P.term () v x + s • Q.term () v x) (hB0 : 0 ≤ B)
  (hB : ∀ i, (h.neck i).HasGrowth
    (fun v x => Q.term () v x - (h.neck i).term 1 v x) (Icc s t) B)
include hPc hr hR hRt hB0 hB

/-- Equations which are constant off a thin slab have as many monopoles as the constant equations,
if the limits have the same height. -/
private theorem number_eq_of_isConstant [Nonempty ι] {a b : ∀ i, (N i).CriticalClass}
    (hab : ∑ i, f i (a i) = ∑ i, f i (b i)) :
    σ.number hQ.isCylindrical univ (fun | .inl i => a i | .inr i => b i) =
      σ.number hP univ (fun | .inl i => a i | .inr i => b i) := by
  obtain ⟨F, rfl, rfl⟩ : ∃ F : ℤˣ → S.Family Unit, F 1 = Q ∧ F (-1) = P :=
    ⟨fun i => if i = 1 then Q else P, if_pos rfl, if_neg (by decide)⟩
  have hF (i : ℤˣ) : (F i).IsCylindrical W := by
    rcases Int.units_eq_one_or i with rfl | rfl
    exacts [hQ.isCylindrical, hP]
  let ψ (z : Unit × ℝ) : ℝ := Real.smoothTransition (z.2 + 1 / 2)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  refine h.number_eq_of_slab hE hN hst hD hg hDg hf σ hab (hR.comp hψ) (fun i l _ => ?_) hF
    (fun i => ?_) (fun i v hv => ?_)
  · refine (((hB i).const_smul (ψ ((), l))).congr fun v p => ?_).mono ?_
    · have h1 := hPc.term_eq i v _ ((c i).map_source (h.mem_source i p))
      refine (congrArg (· - (h.neck i).term 1 v (c i p)) (hRt (ψ ((), l)) v (c i p))).trans ?_
      rw [h1]
      show _ = ψ ((), l) • ((F 1).term () v (c i p) - (h.neck i).term 1 v (c i p))
      module
    · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left hB0 (Real.smoothTransition.le_one _)
  · rcases Int.units_eq_one_or i with rfl | rfl
    · filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < ((1 : ℤˣ) : ℤ) by norm_num)] with s hs
      refine ⟨(hR.metric_eq_one _).trans (hQ.metric_eq_one ()).symm, funext₂ fun v x =>
        (hRt (ψ ((), s)) v x).trans ?_⟩
      rw [show ψ ((), s) = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
      simp
    · filter_upwards [gt_mem_nhds (show (((-1 : ℤˣ) : ℤ) : ℝ) < -1 / 2 by norm_num)] with s hs
      refine ⟨(hR.metric_eq_one _).trans hPc.metric_eq.symm, funext₂ fun v x =>
        (hRt (ψ ((), s)) v x).trans ?_⟩
      rw [show ψ ((), s) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
      simp
  · rcases Int.units_eq_one_or i with rfl | rfl
    · exact (hr _).isRegular ⟨hv.1, hv.2.1⟩ hv.2.2 le_rfl
    · exact (h.isRegular hN hP hPc hv).2

include hP in
/-- **The numbers of monopoles** for equations which are constant off a thin slab are a triangular
matrix with signs on the diagonal. -/
theorem number_of_slab (hDf : ∀ x y : ∀ i, (N i).CriticalClass, ∑ i, f i (x i) < ∑ i, f i (y i) →
      (∑ i, D i) * (t - s) < ∑ i, f i (y i) - ∑ i, f i (x i)) :
    (∀ x y : ∀ i, (N i).CriticalClass,
      σ.number hQ.isCylindrical univ (fun | .inl i => x i | .inr i => y i) ≠ 0 →
        x = y ∨ ∑ i, f i (y i) < ∑ i, f i (x i)) ∧
    ∀ x : ∀ i, (N i).CriticalClass,
      σ.number hQ.isCylindrical univ (fun | .inl i => x i | .inr i => x i) = 1 ∨
        σ.number hQ.isCylindrical univ (fun | .inl i => x i | .inr i => x i) = -1 := by
  -- limits of the same height
  have h1 (x y : ∀ i, (N i).CriticalClass) (hxy : ∑ i, f i (x i) = ∑ i, f i (y i)) :
      (x = y → σ.number hQ.isCylindrical univ (fun | .inl i => x i | .inr i => y i) = 1 ∨
        σ.number hQ.isCylindrical univ (fun | .inl i => x i | .inr i => y i) = -1) ∧
      (x ≠ y → σ.number hQ.isCylindrical univ (fun | .inl i => x i | .inr i => y i) = 0) := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact h.number_eq hN hQ.isCylindrical ⟨hQ.metric_eq_one (), isEmptyElim⟩ σ
    · rw [h.number_eq_of_isConstant hE hN hst hD hg hDg hf σ hP hPc hQ hr hR hRt hB0 hB hxy]
      exact h.number_eq hN hP hPc σ
  refine ⟨fun x y hxy => ?_, fun x => (h1 x x rfl).1 rfl⟩
  by_contra! h2
  obtain ⟨z, hz⟩ := not_forall.1 fun h3 => hxy (finsum_eq_zero_of_forall_eq_zero h3)
  have h3 := of_not_not fun h3 => hz (if_neg h3)
  have h4 := h.sum_height_sub_le (x := fun | .inl i => x i | .inr i => y i) hf
    (hQ.hasRegularSlices hN (S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const))
    (z := z.out.1) ⟨z.out.2.1, z.out.2.2.1,
      (sub_self (finrank ℝ Unit : ℤ)).symm ▸ h3.hasDimension⟩ hst.le hD
    (hQ.metric_eq_one _) fun i => (hB i).mono (le_add_of_nonneg_right zero_le_one)
  exact hxy ((h1 x y (le_antisymm h2.2 (not_lt.1 fun h5 => (hDf x y h5).not_ge h4))).2 h2.1)

end FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder
