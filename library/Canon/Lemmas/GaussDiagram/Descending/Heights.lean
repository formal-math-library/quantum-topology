/-
Heights over plane curves of descending diagrams: descending lifts are isotopic.
-/
import Canon.Lemmas.GaussDiagram.Descending.Plane
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Descending lifts

A long singular curve in space is given by its projection `p` and its height `z`.  It is a
descending lift if at every crossing the earlier parameter is higher, and the height falls wherever
the projection is not immersed.  Descending lifts of one projection are joined by interpolating the
heights, and one height serves all members of a family of curves of descending diagrams: it falls
with unit speed off the prohibited parameters and vanishes at the chord ends and far out.  So the
descending lifts of connected projections are isotopic.

## Main definitions and results

* `Descending.LongCurve k`: chord ends, a projection and a height.
* `Descending.IsSingularLong`: being a singular long knot with these double points.
* `Descending.Isotopic`: being joined by smooth families of singular long knots.
* `Descending.IsDescendingLift`: descending lifts.
* `Descending.isotopic_of_connected`: descending lifts of connected projections are isotopic.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Descending

variable {k : ℕ}

/-- The parameters of `k` double points, a projection to the plane and a height. -/
structure LongCurve (k : ℕ) where
  /-- The parameters of the double points. -/
  times : ChordTimes k
  /-- The projection. -/
  proj : ℝ → ℝ × ℝ
  /-- The height. -/
  height : ℝ → ℝ

/-- The curve is a singular long knot with exactly the given double points, whose signs in the
projection are those of `ε`, and it is the first axis for `M ≤ |t|`. -/
structure IsSingularLong (ε : Fin k → ℝ) (M : ℝ) (γ : LongCurve k) : Prop where
  /-- The projection is smooth. -/
  contDiff_proj : ContDiff ℝ ∞ γ.proj
  /-- The height is smooth. -/
  contDiff_height : ContDiff ℝ ∞ γ.height
  /-- The double points lie between `-M` and `M`. -/
  within : γ.times.Within M
  /-- The curve is the first axis far out. -/
  eq_axis : ∀ t, M ≤ |t| → γ.proj t = (t, 0) ∧ γ.height t = 0
  /-- The double points. -/
  eq_pair : ∀ i, γ.proj (γ.times.L i) = γ.proj (γ.times.R i) ∧
    γ.height (γ.times.L i) = γ.height (γ.times.R i)
  /-- The signs of the double points. -/
  sign_pos : ∀ i, 0 < ε i * det2 (deriv γ.proj (γ.times.L i)) (deriv γ.proj (γ.times.R i))
  /-- There are no other double points. -/
  unique : ∀ t s, γ.proj t = γ.proj s → γ.height t = γ.height s → t = s ∨ IsPair γ.times t s
  /-- The curve is immersed. -/
  deriv_ne_zero : ∀ t, deriv γ.proj t ≠ 0 ∨ deriv γ.height t ≠ 0

/-- A smooth family of singular long knots with moving double points. -/
structure IsLongFamily (ε : Fin k → ℝ) (M : ℝ) (Γ : ℝ → LongCurve k) : Prop where
  /-- The projections form a smooth family. -/
  contDiff_proj : ContDiff ℝ ∞ fun x : ℝ × ℝ => (Γ x.1).proj x.2
  /-- The heights form a smooth family. -/
  contDiff_height : ContDiff ℝ ∞ fun x : ℝ × ℝ => (Γ x.1).height x.2
  /-- The left ends move smoothly. -/
  contDiff_L : ∀ i, ContDiff ℝ ∞ fun s => (Γ s).times.L i
  /-- The right ends move smoothly. -/
  contDiff_R : ∀ i, ContDiff ℝ ∞ fun s => (Γ s).times.R i
  /-- Every member is a singular long knot. -/
  isSingularLong : ∀ s, IsSingularLong ε M (Γ s)

/-- The two curves are the ends of a family of singular long knots. -/
def LongJoined (ε : Fin k → ℝ) (γ γ' : LongCurve k) : Prop :=
  ∃ M Γ, IsLongFamily ε M Γ ∧ Γ 0 = γ ∧ Γ 1 = γ'

/-- The curves are isotopic as singular long knots. -/
def Isotopic (ε : Fin k → ℝ) (γ γ' : LongCurve k) : Prop :=
  Relation.EqvGen (LongJoined ε) γ γ'

/-- The height is descending over the projection: at each crossing the earlier parameter is
higher, and where the projection stops the height falls. -/
structure IsDescendingLift (τ : ChordTimes k) (ε : Fin k → ℝ) (M : ℝ) (p : ℝ → ℝ × ℝ)
    (z : ℝ → ℝ) : Prop where
  /-- The projection is smooth. -/
  contDiff_proj : ContDiff ℝ ∞ p
  /-- The height is smooth. -/
  contDiff_height : ContDiff ℝ ∞ z
  /-- The chord ends lie between `-M` and `M`. -/
  within : τ.Within M
  /-- The curve is the first axis far out. -/
  eq_axis : ∀ t, M ≤ |t| → p t = (t, 0) ∧ z t = 0
  /-- The double points. -/
  eq_pair : ∀ i, p (τ.L i) = p (τ.R i) ∧ z (τ.L i) = z (τ.R i)
  /-- The signs of the double points. -/
  sign_pos : ∀ i, 0 < ε i * det2 (deriv p (τ.L i)) (deriv p (τ.R i))
  /-- The earlier parameter of a crossing is higher. -/
  lt_of_lt : ∀ t s, t < s → p t = p s → IsPair τ t s ∨ z s < z t
  /-- Where the projection stops the height falls. -/
  deriv_neg : ∀ t, deriv p t ≠ 0 ∨ deriv z t < 0

variable {τ : ChordTimes k} {ε : Fin k → ℝ} {M M' η : ℝ} {p q : ℝ → ℝ × ℝ} {z z' : ℝ → ℝ}

/-- Being a pair is symmetric in the two parameters. -/
theorem IsPair.symm {t s : ℝ} (h : IsPair τ t s) : IsPair τ s t := by
  obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨i, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨i, Or.inl ⟨h2, h1⟩⟩

/-- A descending lift is a singular long knot. -/
theorem IsDescendingLift.isSingularLong (h : IsDescendingLift τ ε M p z) :
    IsSingularLong ε M ⟨τ, p, z⟩ := by
  refine ⟨h.contDiff_proj, h.contDiff_height, h.within, h.eq_axis, h.eq_pair, h.sign_pos,
    fun t s hp hz => ?_, fun t => (h.deriv_neg t).imp_right ne_of_lt⟩
  rcases lt_trichotomy t s with hts | hts | hts
  · exact Or.inr ((h.lt_of_lt t s hts hp).resolve_right fun h' => h'.ne hz.symm)
  · exact Or.inl hts
  · exact Or.inr ((h.lt_of_lt s t hts hp.symm).resolve_right fun h' => h'.ne hz).symm

/-- The bound may be enlarged. -/
theorem IsDescendingLift.mono (h : IsDescendingLift τ ε M p z) (hM : M ≤ M') :
    IsDescendingLift τ ε M' p z :=
  { h with within := h.within.mono hM, eq_axis := fun t ht => h.eq_axis t (hM.trans ht) }

/-- Descending lifts of one projection are isotopic. -/
theorem isotopic_of_lifts (h : IsDescendingLift τ ε M p z) (h' : IsDescendingLift τ ε M' p z') :
    Isotopic ε ⟨τ, p, z⟩ ⟨τ, p, z'⟩ := by
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  set Z : ℝ → ℝ → ℝ := fun s t => (1 - σ s) * z t + σ s * z' t with hZ
  have h₁ := h.mono (le_max_left M M')
  have h₂ := h'.mono (le_max_right M M')
  have hσI : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hZs : ContDiff ℝ ∞ fun x : ℝ × ℝ => Z x.1 x.2 :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (h.contDiff_height.comp contDiff_snd)).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (h'.contDiff_height.comp contDiff_snd))
  have hlift : ∀ s, IsDescendingLift τ ε (max M M') p (Z s) := by
    intro s
    have h0 := (hσI s).1
    have h1 := sub_nonneg.2 (hσI s).2
    refine ⟨h.contDiff_proj, hZs.comp ((contDiff_const.prodMk contDiff_id :
        ContDiff ℝ ∞ fun t : ℝ => (s, t))), h₁.within, fun t ht => ⟨(h₁.eq_axis t ht).1, ?_⟩,
      fun i => ⟨(h.eq_pair i).1, ?_⟩, h.sign_pos, fun t u htu hp => ?_, fun t => ?_⟩
    · simp [hZ, (h₁.eq_axis t ht).2, (h₂.eq_axis t ht).2]
    · simp [hZ, (h.eq_pair i).2, (h'.eq_pair i).2]
    · rcases h.lt_of_lt t u htu hp with hz | hz
      · exact Or.inl hz
      refine (h'.lt_of_lt t u htu hp).imp_right fun hz' => ?_
      rcases h0.eq_or_lt with h3 | h3
      · simp [hZ, ← h3, hz]
      · have h4 := mul_lt_mul_of_pos_left hz' h3
        have h5 := mul_le_mul_of_nonneg_left hz.le h1
        simp only [hZ]
        linarith
    · by_cases hp : deriv p t = 0
      · right
        have hd := (h.deriv_neg t).resolve_left (not_not.2 hp)
        have hd' := (h'.deriv_neg t).resolve_left (not_not.2 hp)
        have hD : HasDerivAt (Z s) ((1 - σ s) * deriv z t + σ s * deriv z' t) t :=
          ((h.contDiff_height.differentiable (by simp) t).hasDerivAt.const_mul _).add
            ((h'.contDiff_height.differentiable (by simp) t).hasDerivAt.const_mul _)
        rw [hD.deriv]
        rcases h0.eq_or_lt with h3 | h3
        · simp [← h3, hd]
        · have h4 := mul_neg_of_pos_of_neg h3 hd'
          have h5 := mul_nonpos_of_nonneg_of_nonpos h1 hd.le
          linarith
      · exact Or.inl hp
  refine Relation.EqvGen.rel _ _ ⟨max M M', fun s => ⟨τ, p, Z s⟩,
    ⟨h.contDiff_proj.comp contDiff_snd, hZs, fun i => (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => τ.L i),
      fun i => (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => τ.R i),
      fun s => (hlift s).isSingularLong⟩, ?_, ?_⟩
  · simp [hZ, hσ, Real.smoothTransition.zero_of_nonpos le_rfl]
  · simp [hZ, hσ]

/-- A height that serves every projection with the given prohibited parameters. -/
theorem exists_standardHeight (hM : τ.Within M) (hη : 0 < η) :
    ∃ z : ℝ → ℝ, ContDiff ℝ ∞ z ∧ (∀ t, M ≤ |t| → z t = 0) ∧ (∀ t ∈ τ.ends, z t = 0) ∧
      ∀ t, t ∉ τ.prohibited M η → z t = -(t + M) ∧ deriv z t = -1 := by
  set S := closure (τ.prohibited M η)ᶜ with hS
  have hSb : (τ.prohibited M η)ᶜ ⊆ Icc (-M) M := fun t ht =>
    ⟨by by_contra hc; exact ht (Or.inl (by linarith)),
      by by_contra hc; exact ht (Or.inr (Or.inl (by linarith)))⟩
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal hSb isClosed_Icc)
  set Z := {t : ℝ | M ≤ |t|} ∪ (τ.ends : Set ℝ) with hZ
  have hint : Z ⊆ interior (τ.prohibited M η) := by
    rintro t (ht | ht)
    · rcases le_abs.1 (show M ≤ |t| from ht) with h | h
      · exact interior_maximal (fun u hu => Or.inr (Or.inl (le_of_lt hu))) isOpen_Ioi
          (show M - η < t by linarith)
      · exact interior_maximal (fun u hu => Or.inl (le_of_lt hu)) isOpen_Iio
          (show t < -M + η by linarith)
    · obtain ⟨i, rfl | rfl⟩ := τ.mem_ends.1 (Finset.mem_coe.1 ht)
      · refine interior_maximal (fun u hu => Or.inr (Or.inr ⟨i, Or.inl ⟨?_, le_of_lt hu.2⟩⟩))
          isOpen_Ioo (show τ.L i ∈ Ioo (τ.prev M i - η) (τ.L i + η) from
            ⟨by linarith [τ.prev_lt hM i], by linarith⟩)
        exact le_of_lt hu.1
      · exact interior_maximal (fun u hu => Or.inr (Or.inr ⟨i, Or.inr (Ioo_subset_Icc_self hu)⟩))
          isOpen_Ioo (show τ.R i ∈ Ioo (τ.R i - η) (τ.R i + η) from ⟨by linarith, by linarith⟩)
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := RibbonGraphB.exists_contDiff_cutoff hSc (Z := Z)
    ((isClosed_le continuous_const continuous_abs).union τ.ends.finite_toSet.isClosed)
    (disjoint_left.2 fun t ht htZ => by
      rw [hS, closure_compl] at ht
      exact ht (hint htZ))
  refine ⟨fun t => χ t * -(t + M), hχ.mul (by fun_prop),
    fun t ht => by simp [(hχ0 t (Or.inl ht)).self_of_nhds],
    fun t ht => by simp [(hχ0 t (Or.inr (Finset.mem_coe.2 ht))).self_of_nhds], fun t ht => ?_⟩
  have h1 := hχ1 t (subset_closure ht)
  refine ⟨by simp [h1.self_of_nhds], ?_⟩
  have h2 : (fun u => χ u * -(u + M)) =ᶠ[𝓝 t] fun u => -(u + M) :=
    h1.mono fun u hu => by simp [hu]
  rw [h2.deriv_eq]
  exact (((hasDerivAt_id t).add_const M).neg).deriv

/-- The standard height is descending over every curve with its prohibited parameters. -/
theorem isDescendingLift_standard (h : IsDescPlane τ ε M η p) (hz : ContDiff ℝ ∞ z)
    (hzM : ∀ t, M ≤ |t| → z t = 0) (hze : ∀ t ∈ τ.ends, z t = 0)
    (hzd : ∀ t, t ∉ τ.prohibited M η → z t = -(t + M) ∧ deriv z t = -1) :
    IsDescendingLift τ ε M p z := by
  refine ⟨h.contDiff, hz, h.within, fun t ht => ⟨h.eq_axis t ht, hzM t ht⟩,
    fun i => ⟨h.eq_pair i, by
      rw [hze _ (τ.mem_ends.2 ⟨i, Or.inl rfl⟩), hze _ (τ.mem_ends.2 ⟨i, Or.inr rfl⟩)]⟩,
    h.sign_pos, fun t s hts he => ?_, fun t => ?_⟩
  · by_cases ht : t ∈ τ.prohibited M η
    · exact Or.inl ((h.unique t ht s he.symm).resolve_left hts.ne')
    by_cases hs : s ∈ τ.prohibited M η
    · exact Or.inl ((h.unique s hs t he).resolve_left hts.ne).symm
    rw [(hzd t ht).1, (hzd s hs).1]
    exact Or.inr (by linarith)
  · by_cases ht : t ∈ τ.prohibited M η
    · exact Or.inl (h.deriv_ne_zero t ht)
    · rw [(hzd t ht).2]
      exact Or.inr (by norm_num)

/-- The descending lifts of the ends of a family are isotopic. -/
theorem isotopic_of_joined (h : Joined τ ε p q) :
    ∃ (M : ℝ) (z : ℝ → ℝ), IsDescendingLift τ ε M p z ∧ IsDescendingLift τ ε M q z ∧
      Isotopic ε ⟨τ, p, z⟩ ⟨τ, q, z⟩ := by
  obtain ⟨M, η, H, hH, h0, h1⟩ := h
  obtain ⟨z, hz, hzM, hze, hzd⟩ :=
    exists_standardHeight (hH.isDescPlane 0).within (hH.isDescPlane 0).pos
  have hlift := fun s => isDescendingLift_standard (hH.isDescPlane s) hz hzM hze hzd
  have hp : H 0 = p := funext h0
  have hq : H 1 = q := funext h1
  refine ⟨M, z, hp ▸ hlift 0, hq ▸ hlift 1, Relation.EqvGen.rel _ _ ⟨M, fun s => ⟨τ, H s, z⟩,
    ⟨hH.contDiff, hz.comp contDiff_snd, fun i => (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => τ.L i),
      fun i => (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => τ.R i),
      fun s => (hlift s).isSingularLong⟩, by simp only [hp], by simp only [hq]⟩⟩

/-- **Descending lifts of connected projections are isotopic.** -/
theorem isotopic_of_connected (h : Connected τ ε p q) :
    ((∃ M z, IsDescendingLift τ ε M p z) ↔ ∃ M z, IsDescendingLift τ ε M q z) ∧
      ∀ M M' z z', IsDescendingLift τ ε M p z → IsDescendingLift τ ε M' q z' →
        Isotopic ε ⟨τ, p, z⟩ ⟨τ, q, z'⟩ := by
  induction h with
  | rel p q h =>
    obtain ⟨M, z, hp, hq, hiso⟩ := isotopic_of_joined h
    exact ⟨⟨fun _ => ⟨M, z, hq⟩, fun _ => ⟨M, z, hp⟩⟩, fun N N' w w' hw hw' =>
      ((isotopic_of_lifts hw hp).trans _ _ _ hiso).trans _ _ _ (isotopic_of_lifts hq hw')⟩
  | refl p => exact ⟨Iff.rfl, fun _ _ _ _ hw hw' => isotopic_of_lifts hw hw'⟩
  | symm p q _ ih =>
    exact ⟨ih.1.symm, fun M M' z z' hz hz' => (ih.2 M' M z' z hz' hz).symm _ _⟩
  | trans p q r _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, fun M M' z z' hz hz' => ?_⟩
    obtain ⟨N, w, hw⟩ := ih₁.1.1 ⟨M, z, hz⟩
    exact (ih₁.2 M N z w hz hw).trans _ _ _ (ih₂.2 N M' w z' hw hz')

end Descending
