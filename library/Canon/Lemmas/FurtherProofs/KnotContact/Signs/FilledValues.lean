/-
Values of the solutions of problems with inserted operators.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Images
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SolutionSpace
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FilledFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PieceValues

/-!
# Values of solutions of filled problems

Operators with one end are inserted at the punctures of a problem.  When the problems so obtained
are framed by given equations, with one bound at all small scales, then the values of their
solutions at a point are bounded by those of the equations.

## Main definitions

* `KnotContact.DiscProblem.IsFilledSolution`: solutions on which the forms of the operators vanish.

## Main results

* `KnotContact.DiscProblem.exists_abs_sum_le`: bounds of values.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact.DiscProblem

variable {P : DiscProblem} {top : EndOperator} {C : Fin P.arity → EndOperator} {n : ℕ} {ε d : ℝ}

variable (P top C) in
/-- A solution of the problem with the operators `C i` inserted at the scale `ε`, on which the forms
of these operators vanish. -/
structure IsFilledSolution (ε : ℝ) (v : ℂ → Vec) : Prop where
  mem : v ∈ discSections (Fin.elim0 : Fin 0 → ℝ) (P.cappedFrame top C ε) P.radial
  exists_eq_zero : ∃ p : Fin (P.unknowns + ∑ i, (C i).toProblem.unknowns) → ℝ,
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) (P.cappedPotential top C ε) v +
      ∑ j, p j • (P.filled top (Fin.elim0 : Fin 0 → _) (fun i => (C i).toProblem) ε).image j = 0
  form_eq_zero : ∀ i l, (C i).forms l (fun ζ => v (insertedPoint (P.puncture i) ε ζ)) = 0

/-- The points that are far from the punctures and from infinity. -/
private def room (P : DiscProblem) (d : ℝ) : Set ℂ :=
  {z | 2 * d * ‖z‖ < 1 ∧ ∀ i, 2 * d < ‖z - P.puncture i‖}

private theorem patched_eq_self {ι X V : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : X → V} {x : ι → X} {F : ι → X → V} {s : X}
    (hε : 0 < ε) (hd : ε ≤ d) (h : 2 * d * ‖s‖ < 1) (h' : ∀ i, 2 * d < ‖s - x i‖) :
    patched f x F g (fun _ => ε) ε s = f s := by
  rw [patched, Finset.sum_eq_zero fun i _ => by
    rw [innerCutOff_eq_zero hε (by linarith [h' i]), zero_smul],
    Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg s]), zero_smul, add_zero,
    add_zero]

private theorem cappedPotential_eq (hε : 0 < ε) (hd : ε ≤ d) {z : ℂ} (hz : z ∈ P.room d) :
    P.cappedPotential top C ε z = P.potential z :=
  patched_eq_self hε hd hz.1 hz.2

private theorem cappedFrame_eq (hε : 0 < ε) (hd : ε ≤ d) {s : ℝ} (hs : (s : ℂ) ∈ P.room d) :
    P.cappedFrame top C ε s = P.frame s :=
  patched_eq_self (f := P.frame) (g := top.frame) (x := P.puncture)
    (F := fun i s => (C i).frame (insertedCoord (P.puncture i) ε s).re) hε hd
    (by simpa using hs.1) fun i => by simpa [← Complex.ofReal_sub] using hs.2 i

/-- There is room for given points, and a cut-off at them. -/
private theorem exists_cutOff (P : DiscProblem) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ puncturedHalf P.puncture) : ∃ d > 0, ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ z ∈ S, χ z = 1) ∧ ∀ z ∉ P.room d, χ z = 0 := by
  have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ z ∈ S, z ∈ P.room d := by
    refine (Finset.eventually_all S).2 fun z hz => ((?_ : Tendsto (fun d : ℝ => 2 * d * ‖z‖) _
      (𝓝 0)).eventually_lt_const one_pos).and (eventually_all.2 fun i =>
        (?_ : Tendsto (fun d : ℝ => 2 * d) _ (𝓝 0)).eventually_lt_const
          (norm_pos_iff.2 (sub_ne_zero.2 ((hS z hz).2 i))))
    · exact ((by fun_prop : Continuous fun d : ℝ => 2 * d * ‖z‖).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    · exact ((by fun_prop : Continuous fun d : ℝ => 2 * d).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
  obtain ⟨d, hd, hd₀⟩ := (h1.and self_mem_nhdsWithin).exists
  have h2 : IsOpen (P.room d) := by
    simp only [room, ofPred_and, ofPred_forall]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop))
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℂ) (n := ⊤)
    h2.isClosed_compl S.finite_toSet.isClosed
    (disjoint_compl_left_iff_subset.2 fun z hz => hd z hz)
  exact ⟨d, hd₀, χ, χ.contMDiff.contDiff, fun z hz => h1 hz, fun z hz => h0 hz⟩

/-- Sections that are cut off do not see the inserted operators. -/
private theorem smul_mem_discSections {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ z ∉ P.room d, χ z = 0) {ε' : ℝ} (hε : ε ∈ Ioc 0 d) (hε' : ε' ∈ Ioc 0 d) {v : ℂ → Vec}
    (hv : v ∈ discSections (Fin.elim0 : Fin 0 → ℝ) (P.cappedFrame top C ε') P.radial) :
    (fun z => χ z • v z) ∈
      discSections (Fin.elim0 : Fin 0 → ℝ) (P.cappedFrame top C ε) P.radial := by
  refine ⟨fun z hz => by simp only [hv.1 z hz, smul_zero], hχ.contDiffOn.smul hv.2.1,
    fun s _ => ?_, fun i => i.elim0, 0, ?_⟩
  · by_cases hs : (s : ℂ) ∈ P.room d
    · rw [cappedFrame_eq hε.1 hε.2 hs, ← cappedFrame_eq (top := top) (C := C) hε'.1 hε'.2 hs]
      exact (P.cappedFrame top C ε' s).range.smul_mem _ (hv.2.2.1 s fun i => i.elim0)
    · exact ⟨0, (map_zero _).trans ((congrArg (· • v s) (hχ0 _ hs)).trans (zero_smul ℝ _)).symm⟩
  · have hd : 0 < d := hε.1.trans_le hε.2
    refine (isExpDecaying_zero _).congr (R := -Real.log (2 * d)) fun w _ hw => ?_
    change χ (Complex.exp w) • v (Complex.exp w) - (0 : ℝ) • P.radial = 0
    rw [hχ0, zero_smul, zero_smul, sub_zero]
    intro h
    have h1 := h.1
    rw [Complex.norm_exp, ← lt_div_iff₀' (by positivity), one_div, ← Real.lt_log_iff_exp_lt
      (by positivity), Real.log_inv] at h1
    linarith

/-- The right-hand sides of sections that are cut off. -/
private theorem exists_norm_dbarOperator_le
    (hB : ContinuousOn P.potential (puncturedHalf P.puncture)) {η : ℂ → Vec}
    (hη : ContDiffOn ℝ ∞ η upperHalf) (hd : 0 < d) (h0 : ∀ z ∉ P.room d, η z = 0) :
    ∃ c, 0 ≤ c ∧ (∀ ε ∈ Ioc 0 d, dbarOperator (Fin.elim0 : Fin 0 → ℝ)
      (P.cappedPotential top C ε) η = dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential η) ∧
      ∀ z ∈ upperHalf,
        ‖dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential η z‖ ≤ c ∧
          ((2 * d)⁻¹ < ‖z‖ → dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential η z = 0) := by
  set K : Set ℂ := {z | 2 * d * ‖z‖ ≤ 1} ∩ (⋂ i, {z | 2 * d ≤ ‖z - P.puncture i‖}) ∩ upperHalf
  have hKc : IsClosed ({z : ℂ | 2 * d * ‖z‖ ≤ 1} ∩ ⋂ i, {z | 2 * d ≤ ‖z - P.puncture i‖}) :=
    (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))
  have hK : IsCompact K := ((isCompact_closedBall (0 : ℂ) (2 * d)⁻¹).of_isClosed_subset hKc
    fun z hz => by
      rw [mem_closedBall_zero_iff, ← one_div, le_div_iff₀' (by positivity)]
      exact hz.1).inter_right ScaledHalfPlane.isClosed_upperHalf
  have hKP : K ⊆ puncturedHalf P.puncture := fun z hz => ⟨hz.2, fun i hi => by
    have := mem_iInter.1 hz.1.2 i
    rw [mem_ofPred_eq, hi, sub_self, norm_zero] at this
    linarith⟩
  have h1 : ∀ z ∈ upperHalf, z ∉ K → dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential η z = 0 :=
    fun z hz hzK => by
      have h2 : η =ᶠ[𝓝 z] 0 := by
        filter_upwards [hKc.isOpen_compl.mem_nhds fun h => hzK ⟨h, hz⟩] with y hy
        exact h0 y fun h => hy ⟨h.1.le, mem_iInter.2 fun i => (h.2 i).le⟩
      rw [dbarOperator_congr h2, dbarOperator_zero]
      rfl
  have h2 (z : ℂ) (hz : z ∈ upperHalf) : dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential η z =
      fderivWithin ℝ η upperHalf z 1 + Complex.I • fderivWithin ℝ η upperHalf z Complex.I +
        P.potential z (η z) := if_pos ⟨hz, fun i => i.elim0⟩
  have h3 := hη.continuousOn_fderivWithin ScaledHalfPlane.uniqueDiffOn_upperHalf (by simp)
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn (f := fun z => fderivWithin ℝ η upperHalf z 1 +
    Complex.I • fderivWithin ℝ η upperHalf z Complex.I + P.potential z (η z)) (by
      have h4 := h3.mono fun z (hz : z ∈ K) => hz.2
      exact ((h4.clm_apply continuousOn_const).add ((h4.clm_apply continuousOn_const).const_smul
        Complex.I)).add
        ((hB.mono hKP).clm_apply (hη.continuousOn.mono fun z hz => hz.2)))
  refine ⟨|c|, abs_nonneg c, fun ε hε => funext fun z => ?_, fun z hz => ⟨?_, fun hzd => h1 z hz
    fun h => ?_⟩⟩
  · rw [dbarOperator, dbarOperator]
    by_cases hz : z ∈ P.room d
    · rw [cappedPotential_eq hε.1 hε.2 hz]
    · rw [h0 z hz, map_zero, map_zero]
  · by_cases hzK : z ∈ K
    · rw [h2 z hz]
      exact (hc z hzK).trans (le_abs_self c)
    · rw [h1 z hz hzK, norm_zero]
      exact abs_nonneg c
  · rw [← one_div, div_lt_iff₀' (by positivity)] at hzd
    exact hzd.not_ge h.1.1

/-- A framed problem has solutions. -/
theorem _root_.KnotContact.EndProblem.IsFramed.exists_solution {E : EndProblem} {r : Vec}
    (h : E.IsFramed r) {g : ℂ → Vec} (hg : g ∈ discTargets (Fin.elim0 : Fin 0 → ℝ))
    (y : Fin E.equations → ℝ) : ∃ v ∈ discSections (Fin.elim0 : Fin 0 → ℝ) E.frame r,
      ∃ p : Fin E.unknowns → ℝ, dbarOperator (Fin.elim0 : Fin 0 → ℝ) E.potential v +
        ∑ j, p j • E.image j = g ∧ ∀ i, E.form i v = y i := by
  obtain ⟨-, -, -, -, h⟩ := h
  obtain ⟨x, ⟨hx, he⟩, -⟩ := h g hg y
  refine ⟨x.1, hx, x.2, congrArg Prod.fst he, fun i => ?_⟩
  have h1 := congrFun (congrArg Prod.snd he) i
  change E.form i x.1 + (0 : Matrix _ _ ℝ).mulVec x.2 i = y i at h1
  rwa [Matrix.zero_mulVec, Pi.zero_apply, add_zero] at h1

/-- A framed problem has no other solution. -/
theorem _root_.KnotContact.EndProblem.IsFramed.eq_zero {E : EndProblem} {r : Vec}
    (h : E.IsFramed r) {v : ℂ → Vec} (hv : v ∈ discSections (Fin.elim0 : Fin 0 → ℝ) E.frame r)
    {p : Fin E.unknowns → ℝ} (hp : dbarOperator (Fin.elim0 : Fin 0 → ℝ) E.potential v +
      ∑ j, p j • E.image j = 0) (h0 : ∀ i, E.form i v = 0) : v = 0 ∧ p = 0 := by
  obtain ⟨-, hQ, -, -, h⟩ := h
  have h1 (x : (ℂ → Vec) × (Fin E.unknowns → ℝ)) (hx : dbarOperator (Fin.elim0 : Fin 0 → ℝ)
      E.potential x.1 + ∑ j, x.2 j • E.image j = 0) (hx0 : ∀ i, E.form i x.1 = 0) :
      SingularInstanton.Border.extend (dbarOperator (Fin.elim0 : Fin 0 → ℝ) E.potential) E.border.ψ
        E.border.Q E.border.M x = (0, 0) :=
    Prod.ext hx (funext fun i => (congrArg₂ (· + ·) (hx0 i)
      (congrFun (Matrix.zero_mulVec x.2) i)).trans (add_zero 0))
  exact Prod.mk.inj ((h 0 (discTargetSpace _).zero_mem 0).unique (y₁ := (v, p)) (y₂ := 0)
    ⟨hv, h1 _ hp h0⟩ ⟨(discSectionSpace _ _ _).zero_mem, h1 _
      ((congrArg₂ (· + ·) dbarOperator_zero (Finset.sum_eq_zero fun j _ => zero_smul ℝ _)).trans
        (add_zero 0)) fun i => (isLinearMap_discForm (hQ i)).map_zero⟩)

/-- Framed filled problems have solutions with given values of the equations. -/
theorem exists_isFilledSolution {Q : Fin n → (ℂ → Vec) → ℝ}
    (h : (P.filled top Q (fun i => (C i).toProblem) ε).IsFramed P.radial) (y : Fin n → ℝ) :
    ∃ v, P.IsFilledSolution top C ε v ∧ ∀ i, Q i v = y i := by
  obtain ⟨v, hv, p, hp, hy⟩ := h.exists_solution (discTargetSpace _).zero_mem (Fin.append y 0)
  refine ⟨v, ⟨hv, ⟨p, hp⟩, fun i l => ?_⟩, fun i => ?_⟩
  · have h1 := hy (Fin.natAdd n (finSigmaFinEquiv ⟨i, l⟩))
    rw [filled_form_right, Equiv.symm_apply_apply, Fin.append_right] at h1
    exact h1
  · have h1 := hy (Fin.castAdd _ i)
    rwa [filled_form_left, Fin.append_left] at h1

/-- **Values of solutions** of filled problems are bounded by those of the equations. -/
theorem exists_abs_sum_le (hB : ContinuousOn P.potential (puncturedHalf P.puncture))
    (hC : ∀ i l, (C i).forms l ∈ discForms (Fin.elim0 : Fin 0 → ℝ))
    {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ i, ∀ z ∈ (f i).support, z ∈ puncturedHalf P.puncture) {N : ℕ} {A M δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let F := P.filled top (fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)) (fun i => (C i).toProblem) ε
      F.IsFramed P.radial ∧ F.IsPiece N A M δ) {q : ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hq : ∀ z ∈ q.support, z ∈ puncturedHalf P.puncture) :
    ∃ L, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v, P.IsFilledSolution top C ε v →
      |q.sum fun z ℓ => ℓ (v z)| ≤ L * ‖fun i => (f i).sum fun z ℓ => ℓ (v z)‖ := by
  have hlin {q : ℂ →₀ (Vec →L[ℝ] ℝ)} (hq : ∀ z ∈ q.support, z ∈ puncturedHalf P.puncture) :=
    isLinearMap_discForm (sum_mem_discForms hq)
  obtain ⟨d, hd, χ, hχ, hχ1, hχ0⟩ := P.exists_cutOff
    (q.support ∪ Finset.univ.biUnion fun i => (f i).support) fun z hz => by
      obtain hz | hz := Finset.mem_union.1 hz
      · exact hq z hz
      · obtain ⟨i, -, hz⟩ := Finset.mem_biUnion.1 hz
        exact hf i z hz
  obtain ⟨ε₁, ⟨hF₁, -⟩, hε₁⟩ := (h.and (Ioc_mem_nhdsGT hd)).exists
  choose v hv hvf using fun j : Fin n => exists_isFilledSolution hF₁ (Pi.single j 1)
  let η (j : Fin n) (z : ℂ) : Vec := χ z • v j z
  have hη0 (j) : ∀ z ∉ P.room d, η j z = 0 := fun z hz => by
    change χ z • v j z = 0
    rw [hχ0 z hz, zero_smul]
  have hηs {ε} (hε : ε ∈ Ioc 0 d) (j) : η j ∈ discSections (Fin.elim0 : Fin 0 → ℝ)
      (P.cappedFrame top C ε) P.radial := smul_mem_discSections hχ hχ0 hε hε₁ (hv j).mem
  have hηf (i j) : ((f i).sum fun z ℓ => ℓ (η j z)) = if i = j then 1 else 0 := by
    rw [← Pi.single_apply, ← hvf j i]
    refine Finsupp.sum_congr fun z hz => congrArg _ ?_
    change χ z • v j z = v j z
    rw [hχ1 z (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hz⟩)),
      one_smul]
  choose c hc0 hcε hc using fun j => exists_norm_dbarOperator_le (top := top) (C := C) hB
    (puncturedHalf_elim0 ▸ (hηs hε₁ j).2.1) hd (hη0 j)
  obtain ⟨c', hc'⟩ := EndProblem.IsPiece.exists_norm_le N A M (2 * d)⁻¹ hδ
  have hcap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i l j,
      (C i).forms l (fun ζ => η j (insertedPoint (P.puncture i) ε ζ)) = 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun l => eventually_all.2 fun j => ?_
    obtain ⟨g, -, hg⟩ := exists_finsupp_eq (hC i l)
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ζ ∈ g.support,
        ‖insertedPoint (P.puncture i) ε ζ - P.puncture i‖ < 2 * d := by
      refine (Finset.eventually_all _).2 fun ζ _ => Tendsto.eventually_lt_const
        (by positivity : 0 < 2 * d) (((?_ : Continuous fun ε : ℝ =>
          ‖insertedPoint (P.puncture i) ε ζ - P.puncture i‖).tendsto' 0 0 ?_).mono_left
            nhdsWithin_le_nhds)
      · simp only [insertedPoint]
        fun_prop
      · simp [insertedPoint]
    filter_upwards [h1] with ε h1
    rw [hg]
    exact Finset.sum_eq_zero fun ζ hζ =>
      (congrArg (g ζ) (hη0 j _ fun h => (h.2 i).not_gt (h1 ζ hζ))).trans (map_zero _)
  refine ⟨(q.sum fun z ℓ => ‖ℓ‖) * (c' * ∑ j, c j) + ∑ j, |q.sum fun z ℓ => ℓ (η j z)|, ?_⟩
  filter_upwards [h, Ioc_mem_nhdsGT hd, hcap] with ε hF hε hcap u hu
  set y : Fin n → ℝ := fun i => (f i).sum fun z ℓ => ℓ (u z)
  set u' : ℂ → Vec := u - ∑ j, y j • η j with hu'
  obtain ⟨p, hp⟩ := hu.exists_eq_zero
  have hmap {q : (ℂ → Vec) → ℝ} (hq : IsLinearMap ℝ q) : q u' = q u - ∑ j, y j * q (η j) := by
    have h1 := (hq.mk' q).map_sub u (∑ j, y j • η j)
    rw [map_sum] at h1
    simpa using h1
  have hyc (j) : |y j| ≤ ‖y‖ := norm_le_pi_norm y j
  have hle (c : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j) : ∑ j, |y j| * c j ≤ ‖y‖ * ∑ j, c j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hyc j) (hc j)
  have h2 : dbarOperator (Fin.elim0 : Fin 0 → ℝ) (P.cappedPotential top C ε) u' + ∑ j, p j •
      (P.filled top (Fin.elim0 : Fin 0 → _) (fun i => (C i).toProblem) ε).image j =
        -∑ j, y j • dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential (η j) := by
    obtain ⟨hs, hsum⟩ := dbarOperator_sum (B := P.cappedPotential top C ε) (s := Finset.univ)
      (fun j => (hηs hε j).2.1) y
    rw [hu', dbarOperator_sub hu.mem.2.1 hs, hsum, sub_add_eq_add_sub, hp, zero_sub]
    simp only [hcε _ ε hε]
  have h3 := fun z hz hzR => hc' hF.2 (v := u') (p := p) (η := ‖y‖ * ∑ j, c j)
    ((discSectionSpace _ _ _).sub_mem hu.mem
      (Submodule.sum_mem _ fun j _ => (discSectionSpace _ _ _).smul_mem _ (hηs hε j)))
    (mul_nonneg (norm_nonneg y) (Finset.sum_nonneg fun j _ => hc0 j)) (fun z hz => ?_)
    (fun z hz hzR => ?_) (fun i => ?_) z hz hzR
  · have h4 := hmap (hlin hq)
    have h5 : |q.sum fun z ℓ => ℓ (u' z)| ≤
        (q.sum fun z ℓ => ‖ℓ‖) * (c' * (‖y‖ * ∑ j, c j)) := by
      rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
      have h6 : z ∈ P.room d := by
        by_contra h
        exact one_ne_zero ((hχ1 z (Finset.mem_union_left _ hz)).symm.trans (hχ0 z h))
      refine ((q z).le_opNorm _).trans (mul_le_mul_of_nonneg_left (h3 z (hq z hz).1 ?_)
        (norm_nonneg _))
      rw [← one_div, le_div_iff₀' (by positivity)]
      exact h6.1.le
    have h6 := hle (fun j => |q.sum fun z ℓ => ℓ (η j z)|) fun j => abs_nonneg _
    have h7 := (Finset.abs_sum_le_sum_abs (fun j => y j * q.sum fun z ℓ => ℓ (η j z))
      Finset.univ).trans_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _)
    rw [← sub_add_cancel (q.sum fun z ℓ => ℓ (u z)) (∑ j, y j * q.sum fun z ℓ => ℓ (η j z)), ← h4]
    refine (abs_add_le _ _).trans ((add_le_add h5 (h7.trans h6)).trans_eq ?_)
    ring
  · refine (congrArg norm (congrFun h2 z)).trans_le ?_
    rw [Pi.neg_apply, norm_neg, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (hle c hc0))
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hc j z hz).1 (abs_nonneg _)
  · refine (congrFun h2 z).trans ?_
    rw [Pi.neg_apply, Finset.sum_apply, neg_eq_zero]
    exact Finset.sum_eq_zero fun j _ => by rw [Pi.smul_apply, (hc j z hz).2 hzR, smul_zero]
  · induction i using Fin.addCases with
    | left i =>
      rw [filled_form_left]
      refine (hmap (hlin (hf i))).trans ?_
      simp [hηf, y]
    | right i =>
      rw [filled_form_right]
      generalize finSigmaFinEquiv.symm i = x
      have hL := isLinearMap_discForm (hC x.1 x.2)
      refine (hmap (q := fun ξ => (C x.1).forms x.2 fun ζ => ξ (insertedPoint (P.puncture x.1) ε ζ))
        ⟨fun ξ ξ' => hL.map_add _ _, fun c ξ => hL.map_smul _ _⟩).trans ?_
      exact (congrArg₂ (· - ·) (hu.form_eq_zero x.1 x.2) (Finset.sum_eq_zero fun j _ =>
        mul_eq_zero_of_right _ (hcap x.1 x.2 j))).trans (sub_zero 0)

end KnotContact.DiscProblem

end
