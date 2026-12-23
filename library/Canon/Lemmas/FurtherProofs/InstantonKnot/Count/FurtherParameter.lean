/-
Problems with one more parameter, on which they do not depend near a solution.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FurtherParameter
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SolutionSigns

/-!
# Problems with one more parameter

Near some of its solutions a problem may not depend on the last one of its parameters.  There its
linearised problems are those of the problem without this parameter.

## Main definitions

* `FurtherProofs.InstantonKnot.Problem.AgreesNear P P' l`: two problems agree near the parameter
  `l`.
* `FurtherProofs.InstantonKnot.Problem.Signs.restrict o h`: the orientation for a fixed value of
  the last parameter.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsLinearization.comp`: parameters which depend affinely on
  others.
* `FurtherProofs.InstantonKnot.Problem.AgreesNear.exists_isLinearization_iff`: the linearised
  problem.
* `FurtherProofs.InstantonKnot.Problem.AgreesNear.exists_isLinearization_level_iff`: the same with
  a condition on the last parameter.
* `FurtherProofs.InstantonKnot.Problem.AgreesNear.hasDimension_iff`: its dimension.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- One more parameter on which an operator does not depend raises the index by one. -/
private theorem isFredholm_comp_fst_iff {X Y Λ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {L : Λ × X →L[ℝ] Y} {d : ℤ} :
    (L ∘L (ContinuousLinearMap.fst ℝ Λ ℝ).prodMap (.id ℝ X)).IsFredholm ∧
      (L ∘L (ContinuousLinearMap.fst ℝ Λ ℝ).prodMap (.id ℝ X)).toLinearMap.index = d + 1 ↔
        L.IsFredholm ∧ L.toLinearMap.index = d := by
  set q : (Λ × ℝ) × X →L[ℝ] Λ × X := (ContinuousLinearMap.fst ℝ Λ ℝ).prodMap (.id ℝ X)
  let s : Λ × X →L[ℝ] (Λ × ℝ) × X := (ContinuousLinearMap.inl ℝ Λ ℝ).prodMap (.id ℝ X)
  let i : ℝ →ₗ[ℝ] (Λ × ℝ) × X := LinearMap.inl ℝ (Λ × ℝ) X ∘ₗ LinearMap.inr ℝ Λ ℝ
  have hs : s.IsQuasiInverse q.toLinearMap := by
    refine ⟨LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_,
      LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_⟩
    · have h0 := (LinearMap.HasFiniteRange.of_finite_dom (f := -i)).comp_right
        (LinearMap.snd ℝ Λ ℝ ∘ₗ LinearMap.fst ℝ (Λ × ℝ) X)
      refine (congrArg LinearMap.HasFiniteRange (LinearMap.ext fun x => ?_)).mpr h0
      refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [s, q, i]
    · have h0 : q.toLinearMap ∘ₗ s.toLinearMap - .id = 0 := sub_eq_zero.2 rfl
      rw [h0]
      exact .zero
  have hq : q.IsFredholm := .of_isQuasiInverse hs
  have h1 : (L ∘L q).IsFredholm ↔ L.IsFredholm := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨v, hv⟩ := h.exists_isQuasiInverse
      exact .of_isQuasiInverse (v := q ∘L v) (hs.of_comp_left hv)
    · obtain ⟨v, hv⟩ := h.exists_isQuasiInverse
      exact .of_isQuasiInverse (v := s ∘L v) (hs.comp hv)
  rw [h1]
  refine and_congr_right fun h => ?_
  have h2 : FiniteDimensional ℝ q.toLinearMap.ker := hq.finite_ker
  have h3 : FiniteDimensional ℝ ((Λ × X) ⧸ q.toLinearMap.range) := hq.finite_coker
  have h4 : FiniteDimensional ℝ L.toLinearMap.ker := h.finite_ker
  have h5 : FiniteDimensional ℝ (Y ⧸ L.toLinearMap.range) := h.finite_coker
  have h6 : (L ∘L q).toLinearMap.index = L.toLinearMap.index + q.toLinearMap.index :=
    LinearMap.index_comp (f := q.toLinearMap) L.toLinearMap
  have h7 : q.toLinearMap.index = 1 := by
    rw [LinearMap.index_of_surjective (f := q.toLinearMap) fun x => ⟨s x, rfl⟩]
    have e : ℝ ≃ₗ[ℝ] q.toLinearMap.ker := .ofBijective (i.codRestrict _ fun t => rfl)
      ⟨fun t t' h => congrArg (fun x => x.1.1.2) h, fun ⟨x, hx⟩ =>
        ⟨x.1.2, Subtype.ext (Prod.ext (Prod.ext (congrArg Prod.fst hx).symm rfl)
          (congrArg Prod.snd hx).symm)⟩⟩
    rw [← e.finrank_eq, finrank_self, Nat.cast_one]
  rw [h6, h7, add_left_inj]

namespace Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] {𝒯 : Theory T V D} {Λ Λ' Φ : Type*}

section Agree

variable [TopologicalSpace Λ] {P P' : Problem 𝒯 Λ Φ} {l : Λ}

/-- The two problems agree for all parameters near `l`. -/
def AgreesNear (P P' : Problem 𝒯 Λ Φ) (l : Λ) : Prop :=
  ∀ᶠ m in 𝓝 l, P.metric m = P'.metric m ∧ P.term m = P'.term m ∧ P.condition m = P'.condition m

omit [FiniteDimensional ℝ E]

theorem AgreesNear.symm (h : P.AgreesNear P' l) : P'.AgreesNear P l :=
  h.mono fun _ h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem AgreesNear.level (h : P.AgreesNear P' l) (u : Λ → (M → V) → ℝ) (a : ℝ) :
    (P.level u a).AgreesNear (P'.level u a) l :=
  h.mono fun m h => ⟨h.1, h.2.1, funext fun A => congrArg (·, u m A - a) (congrFun h.2.2 A)⟩

theorem AgreesNear.isSolution [Zero Φ] (h : P.AgreesNear P' l) {A : M → V}
    (hA : P.IsSolution (l, A)) : P'.IsSolution (l, A) := by
  obtain ⟨h1, h2, h3⟩ := h.self_of_nhds
  refine ⟨hA.isField, ?_, h3 ▸ hA.condition_eq_zero⟩
  rw [← hA.equation_eq_zero]
  funext x
  rw [equation, equation, h1, h2]

/-- The solutions if nothing depends on the last parameter. -/
theorem AgreesNear.isSolution_iff [Zero Φ] {R : Problem 𝒯 (Λ × ℝ) Φ} {t : ℝ}
    (h : R.AgreesNear (P.comp Prod.fst) (l, t)) {A : M → V} :
    R.IsSolution ((l, t), A) ↔ P.IsSolution (l, A) :=
  ⟨fun h' => ⟨(h.isSolution h').1, (h.isSolution h').2, (h.isSolution h').3⟩, fun h' =>
    h.symm.isSolution ⟨h'.1, h'.2, h'.3⟩⟩

end Agree

variable [FiniteDimensional ℝ D] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] {P P' : Problem 𝒯 Λ Φ} {l : Λ} {A : M → V}
  {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ}

theorem AgreesNear.isLinearization (h : P.AgreesNear P' l) (hL : P.IsLinearization (l, A) L) :
    P'.IsLinearization (l, A) L := by
  intro m J w hJ y
  have h0 : Tendsto (fun s : ℝ => l + s • m) (𝓝 0) (𝓝 l) := by
    have : ContinuousAt (fun s : ℝ => l + s • m) 0 := by fun_prop
    simpa [ContinuousAt] using this
  have h1 := h.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [(hL m J w hJ).1] with x hx
    refine hx.congr_of_eventuallyEq ?_
    filter_upwards [h0.eventually h] with s hs
    have hs1 : ((l, A) + s • y).1 = l + s • m := rfl
    rw [sliceEquation, sliceEquation, equation, equation, hs1, hs.1, hs.2.1, h1.1]
  · refine (hL m J w hJ).2.congr_of_eventuallyEq ?_
    filter_upwards [h0.eventually h] with s hs
    exact (congrFun hs.2.2 _).symm

/-- The linearised problem for parameters which depend affinely on others. -/
theorem IsLinearization.comp {f : Λ' → Λ} {π : Λ' →L[ℝ] Λ} {l' : Λ'}
    (hf : ∀ m, f (l' + m) = f l' + π m) (hL : P.IsLinearization (f l', A) L) :
    (P.comp f).IsLinearization (l', A) (L ∘L π.prodMap (.id ℝ 𝒯.bundle.jets)) := by
  intro m J w hJ y
  have h1 (s : ℝ) : f (l' + s • m) = f l' + s • π m := by rw [hf, map_smul]
  obtain ⟨h2, h3⟩ := hL (π m) J w hJ
  refine ⟨?_, ?_⟩
  · filter_upwards [h2] with x hx
    refine hx.congr_of_eventuallyEq (.of_forall fun s => ?_)
    have h4 : P.term (f (l' + s • m)) = P.term (f l' + s • π m) := by rw [h1]
    have h5 : P.metric (f (l' + s • m)) = P.metric (f l' + s • π m) := by rw [h1]
    exact congrArg₂ (fun a b => 𝒯.equation a (A + s • y.2) x + b (A + s • y.2) x +
      𝒯.fixing (P.metric (f l')) A (s • y.2) x) h5 h4
  · refine h3.congr_of_eventuallyEq (.of_forall fun s => ?_)
    exact congrArg (P.condition · (A + s • y.2)) (h1 s)

variable {R : Problem 𝒯 (Λ × ℝ) Φ} {t : ℝ} (h : R.AgreesNear (P.comp Prod.fst) (l, t))
include h

/-- The linearised problem if nothing depends on the last parameter. -/
theorem AgreesNear.exists_isLinearization_iff
    {p : ((Λ × ℝ) × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) → Prop} :
    (∃ L, R.IsLinearization ((l, t), A) L ∧ p L) ↔ ∃ L, P.IsLinearization (l, A) L ∧
      p (L ∘L (ContinuousLinearMap.fst ℝ Λ ℝ).prodMap (.id ℝ 𝒯.bundle.jets)) := by
  have h1 {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (hL : P.IsLinearization (l, A) L) :
      R.IsLinearization ((l, t), A)
        (L ∘L (ContinuousLinearMap.fst ℝ Λ ℝ).prodMap (.id ℝ 𝒯.bundle.jets)) :=
    h.symm.isLinearization (hL.comp (f := Prod.fst) (l' := (l, t)) fun _ => rfl)
  refine ⟨fun ⟨L, hL, hp⟩ => ?_, fun ⟨L, hL, hp⟩ => ⟨_, h1 hL, hp⟩⟩
  have h2 : P.IsLinearization (l, A)
      (L ∘L (ContinuousLinearMap.inl ℝ Λ ℝ).prodMap (.id ℝ 𝒯.bundle.jets)) := by
    have h3 : (P.comp Prod.fst).IsLinearization ((l, t), A) L := h.isLinearization hL
    have h4 := h3.comp (f := fun l => (l, t)) (π := .inl ℝ Λ ℝ) fun m =>
      Prod.ext rfl (add_zero t).symm
    have h5 : (P.comp Prod.fst).comp (fun l : Λ => (l, t)) = P := rfl
    rwa [h5] at h4
  exact ⟨_, h2, (h1 h2).eq hL ▸ hp⟩

theorem AgreesNear.hasDimension_iff {d : ℤ} :
    R.HasDimension ((l, t), A) (d + 1) ↔ P.HasDimension (l, A) d :=
  h.exists_isLinearization_iff.trans
    (exists_congr fun _ => and_congr_right' isFredholm_comp_fst_iff)

/-- The linearised problem with a condition on the last parameter. -/
theorem AgreesNear.exists_isLinearization_level_iff {φ : Λ × ℝ → ℝ} {c a : ℝ}
    (hφ : HasFDerivAt φ (c • .snd ℝ Λ ℝ) (l, t))
    {p : ((Λ × ℝ) × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ × ℝ) → Prop} :
    (∃ L, (R.level (fun p _ => φ p) a).IsLinearization ((l, t), A) L ∧ p L) ↔
      ∃ L, P.IsLinearization (l, A) L ∧ p (withParameter L c) := by
  have h1 {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (hL : P.IsLinearization (l, A) L) :
      (R.level (fun p _ => φ p) a).IsLinearization ((l, t), A) (withParameter L c) := by
    refine (h.symm.level _ a).isLinearization ?_
    intro m J w hJ y
    obtain ⟨h1, h2⟩ :=
      hL.comp (f := Prod.fst) (π := .fst ℝ Λ ℝ) (l' := (l, t)) (fun _ => rfl) m J w hJ
    refine ⟨h1, h2.prodMk ?_⟩
    have h3 : HasDerivAt (fun s : ℝ => (l, t) + s • m) m 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const m).const_add (l, t)
    have h4 : HasFDerivAt φ (c • .snd ℝ Λ ℝ) ((l, t) + (0 : ℝ) • m) := by
      rwa [zero_smul, add_zero]
    exact (h4.comp_hasDerivAt (0 : ℝ) h3).sub_const a
  refine ⟨fun ⟨L, hL, hp⟩ => ?_, fun ⟨L, hL, hp⟩ => ⟨_, h1 hL, hp⟩⟩
  obtain ⟨L', hL', -⟩ := (h.exists_isLinearization_iff (p := fun _ => True)).1
    ⟨_, hL.of_level, trivial⟩
  exact ⟨L', hL', (h1 hL').eq hL ▸ hp⟩

theorem AgreesNear.fieldOperator_eq : R.fieldOperator ((l, t), A) = P.fieldOperator (l, A) := by
  by_cases hA : 𝒯.IsField A
  swap
  · exact (if_neg hA).trans (if_neg hA).symm
  by_cases hL : ∃ L, P.IsLinearization (l, A) L
  · obtain ⟨L, hL⟩ := hL
    obtain ⟨L', hL', h'⟩ := (h.exists_isLinearization_iff (p := fun L' =>
      L' = L ∘L (ContinuousLinearMap.fst ℝ Λ ℝ).prodMap (.id ℝ 𝒯.bundle.jets))).2 ⟨L, hL, rfl⟩
    rw [hL.fieldOperator_eq hA, hL'.fieldOperator_eq hA, h']
    rfl
  · have h1 : ¬∃ L, R.IsLinearization ((l, t), A) L := fun ⟨L', hL'⟩ =>
      hL (((h.exists_isLinearization_iff (p := fun _ => True)).1 ⟨L', hL', trivial⟩).imp
        fun _ => And.left)
    rw [fieldOperator, fieldOperator, linearization, linearization, dif_neg hL, dif_neg h1]
    rfl

omit h

/-- The orientation for a fixed value of the last parameter. -/
def Signs.restrict {K : Set ((Λ × ℝ) × (M → V))} (o : R.Signs K)
    (h : ∀ l, R.AgreesNear (P.comp Prod.fst) (l, t)) : P.Signs {z | ((z.1, t), z.2) ∈ K} :=
  let f (z : T.FieldSpace {z : Λ × (M → V) | ((z.1, t), z.2) ∈ K}) : T.FieldSpace K :=
    ⟨((z.1.1, t), z.1.2), z.2⟩
  have hf : Isometry f := fun z w => congrArg (max · (T.sectionDist z.1.2 w.1.2)) <|
    (congrArg (max _) (edist_self t)).trans (max_eq_left zero_le)
  have hD (z) : R.fieldOperator (f z).1 = P.fieldOperator z.1 := (h _).fieldOperator_eq
  { sign := fun z => o.sign (f z)
    sign_eq_one_or := fun hS => o.sign_eq_one_or (hS.trans (hD _).symm)
    sign_eq_mul_relSign := fun hS hS' =>
      o.sign_eq_mul_relSign (hS.trans (hD _).symm) (hS'.trans (hD _).symm)
    eventually_sign_eq := fun hS hSi => ((o.comap hf.continuous).eventually_sign_eq
      (hS.trans (hD _).symm) hSi).mono fun _ hx h => hx (h.trans (hD _).symm) }

theorem Signs.sgn_restrict [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]
    {K : Set ((Λ × ℝ) × (M → V))} (o : R.Signs K) (h : ∀ l, R.AgreesNear (P.comp Prod.fst) (l, t))
    {z : Λ × (M → V)} (hz : ((z.1, t), z.2) ∈ K) :
    (o.restrict h).sgn z L = o.signOf (⟨((z.1, t), z.2), hz⟩ : T.FieldSpace K) L :=
  dif_pos hz

end Problem

end FurtherProofs.InstantonKnot
