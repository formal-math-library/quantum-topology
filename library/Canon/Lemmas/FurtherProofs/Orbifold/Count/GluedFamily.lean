/-
Joining two families of metrics and perturbations, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.One

/-!
# Joining families of metrics and perturbations over orbifolds

The data of a family are switched off: first the perturbations, but for one which does not change,
and then the metric moves along a straight line to the given one.  Two families are glued where one
of them has all weight or where they agree.  In this way two data are joined by a path, and two
paths with the same ends by a disc.  The new families are cylindrical after the same time of the
ends as the given ones, and their perturbations are sums of multiples of the given ones.

## Main definitions

* `FurtherProofs.Orbifold.Family.IsOver P W Q`: the metrics of the family `P` do not change
  near the perturbation `Q`, which is its fixed term.
* `FurtherProofs.Orbifold.Family.AgreesAt P l P' l'`: the two families have the same metric
  and the same perturbation for these parameters.
* `FurtherProofs.Orbifold.Perturbation.IsPathClosed Q 𝒟`: sets of metrics and perturbations
  with paths.
* `FurtherProofs.Orbifold.Family.IsIn P W Q 𝒟`: families with values in such a set.

## Main results

* `FurtherProofs.Orbifold.Family.IsIn.exists_shrunk`: switching off a family.
* `FurtherProofs.Orbifold.Family.exists_mean`: the means of two families.
* `FurtherProofs.Orbifold.Family.exists_glued`: gluing families.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']

/-- The set `𝒟` of metrics and perturbations contains paths: the perturbations are switched off, up
to the part `Q`, and then the metric moves. -/
structure Perturbation.IsPathClosed (Q : Perturbation F)
    (𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))) : Prop where
  switch_mem {G : T.Stretch} {τ τ' : (M → FormSpace) → M → FormSpace} {c : ℝ} : (G, τ) ∈ 𝒟 →
    c ∈ Icc (0 : ℝ) 1 → (∀ A x, τ' A x = Q.toFun A x + c • (τ A x - Q.toFun A x)) → (G, τ') ∈ 𝒟
  shrink_mem {G G' : T.Stretch} {τ : (M → FormSpace) → M → FormSpace} {c : ℝ} : (G, τ) ∈ 𝒟 →
    c ∈ Icc (0 : ℝ) 1 → (∀ x, G'.toFun x = (1 - c) • 1 + c • G.toFun x) → (G', Q.toFun) ∈ 𝒟

namespace Family

/-- The metrics of a cylindrical family do not change near the perturbation `Q`, which is the one
that does not change. -/
structure IsOver (P : Family F Λ) (W : F.Ends N ε) (Q : Perturbation F) : Prop
    extends P.IsCylindrical W where
  fixedTerm_eq : P.fixedTerm = Q
  eventually_eq_one (l : Λ) {x : M} : x ∈ closure Q.support →
    ∀ᶠ y in 𝓝 x, (P.metric l).toFun y = 1

/-- The metrics and perturbations of the family `P` belong to `𝒟`. -/
structure IsIn (P : Family F Λ) (W : F.Ends N ε) (Q : Perturbation F)
    (𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))) : Prop extends P.IsOver W Q where
  mem (l : Λ) : (P.metric l, P.term l) ∈ 𝒟

/-- The family `P` for the parameter `l` and the family `P'` for the parameter `l'` have the same
metric and the same perturbation. -/
def AgreesAt (P : Family F Λ) (l : Λ) (P' : Family F Λ') (l' : Λ') : Prop :=
  P.metric l = P'.metric l' ∧ P.term l = P'.term l'

theorem AgreesAt.symm {P : Family F Λ} {l : Λ} {P' : Family F Λ'} {l' : Λ'}
    (h : P.AgreesAt l P' l') : P'.AgreesAt l' P l := ⟨h.1.symm, h.2.symm⟩

theorem AgreesAt.trans {P : Family F Λ} {l : Λ} {P' : Family F Λ'} {l' : Λ'} {P'' : Family F Λ''}
    {l'' : Λ''} (h : P.AgreesAt l P' l') (h' : P'.AgreesAt l' P'' l'') : P.AgreesAt l P'' l'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem AgreesAt.mem {P : Family F Λ} {l : Λ} {P' : Family F Λ'} {l' : Λ'} (h : P.AgreesAt l P' l')
    {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
    (h' : (P'.metric l', P'.term l') ∈ 𝒟) : (P.metric l, P.term l) ∈ 𝒟 := by
  rwa [h.1, h.2]

/-- The family for parameters which depend on others. -/
def comp (P : Family F Λ) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) : Family F Λ' where
  metric := P.metric ∘ f
  isSmoothFamily_metric := P.isSmoothFamily_metric.comp hf
  core := P.core
  isCompact_core := P.isCompact_core
  metric_eq_one l := P.metric_eq_one (f l)
  fixedTerm := P.fixedTerm
  Index := P.Index
  localTerm := P.localTerm
  hasCompactDomain := P.hasCompactDomain
  support_subset := P.support_subset
  coefficient m := P.coefficient m ∘ f
  contDiff_coefficient m := (P.contDiff_coefficient m).comp hf

theorem agreesAt_comp (P : Family F Λ) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) (l : Λ') :
    (P.comp hf).AgreesAt l P (f l) := ⟨rfl, rfl⟩

variable {P P' : Family F Λ} {W : F.Ends N ε} {Q : Perturbation F}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

theorem IsOver.comp (h : P.IsOver W Q) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) :
    (P.comp hf).IsOver W Q :=
  ⟨⟨fun l => h.isStraight (f l), h.isAdapted, h.exists_isLocalOver⟩, h.2, fun l => h.3 (f l)⟩

theorem IsIn.comp (h : P.IsIn W Q 𝒟) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) : (P.comp hf).IsIn W Q 𝒟 :=
  ⟨h.toIsOver.comp hf, fun l => h.mem (f l)⟩

/-- **Families which are switched off.**  The perturbations are multiplied with `χ`, but for the one
that does not change.  Where they vanish the metric moves to the given one. -/
theorem IsIn.exists_shrunk (h : P.IsIn W Q 𝒟) (h𝒟 : Q.IsPathClosed 𝒟) {θ χ : Λ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθ01 : ∀ l, θ l ∈ Icc (0 : ℝ) 1) (hχ : ContDiff ℝ ∞ χ)
    (hχ01 : ∀ l, χ l ∈ Icc (0 : ℝ) 1) (hθχ : ∀ l, θ l = 1 ∨ χ l = 0) :
    ∃ R : Family F Λ, R.IsIn W Q 𝒟 ∧ range R.localTerm ⊆ range P.localTerm ∧
      (∀ r, P.IsCylindricalAfter W r → R.IsCylindricalAfter W r) ∧ ∀ l,
      (∀ x, (R.metric l).toFun x = (1 - θ l) • 1 + θ l • (P.metric l).toFun x) ∧
      ∀ A x, R.term l A x = Q.toFun A x + χ l • (P.term l A x - Q.toFun A x) := by
  let G (l : Λ) : T.Stretch := .line 1 (P.metric l) (θ l) fun x => h.isStraight l x _ (hθ01 l)
  have hG (l : Λ) (x : M) : (G l).toFun x = (1 - θ l) • 1 + θ l • (P.metric l).toFun x := rfl
  have hG1 {l : Λ} {x : M} (h1 : (P.metric l).toFun x = 1) : (G l).toFun x = 1 := by
    rw [hG, h1, ← add_smul, sub_add_cancel, one_smul]
  let R : Family F Λ :=
    { metric := G
      isSmoothFamily_metric :=
        (MetricFrame.isSmoothFamily_const 1).line P.isSmoothFamily_metric hθ _
      core := P.core
      isCompact_core := P.isCompact_core
      metric_eq_one := fun l {_} hx => hG1 (P.metric_eq_one l hx)
      fixedTerm := Q
      Index := P.Index
      localTerm := P.localTerm
      hasCompactDomain := P.hasCompactDomain
      support_subset := P.support_subset
      coefficient := fun m l => χ l * P.coefficient m l
      contDiff_coefficient := fun m => hχ.mul (P.contDiff_coefficient m) }
  have hR (l : Λ) (A x) : R.term l A x = Q.toFun A x + χ l • (P.term l A x - Q.toFun A x) := by
    have h3 : R.term l A x = Q.toFun A x + ∑ m, (χ l * P.coefficient m l) •
      (P.localTerm m).toFun A x := rfl
    rw [h3, term, h.fixedTerm_eq, add_sub_cancel_left, Finset.smul_sum]
    simp only [smul_smul]
  refine ⟨R, ⟨⟨⟨fun l x => (h.isStraight l x).shrink (hθ01 l), ?_, ?_⟩, rfl, fun l x hx =>
    (h.eventually_eq_one l hx).mono fun y => hG1⟩, fun l => ?_⟩, subset_rfl, fun r hr => ?_,
    fun l => ⟨hG l, hR l⟩⟩
  · have h1 := h.isAdapted
    rwa [IsAdapted, h.fixedTerm_eq] at h1
  · have h1 := h.exists_isLocalOver
    rwa [h.fixedTerm_eq] at h1
  · rcases hθχ l with h1 | h1
    · have h2 : R.metric l = P.metric l := MetricFrame.Stretch.ext (funext fun x => by
        rw [hG, h1, sub_self, zero_smul, one_smul, zero_add])
      exact h2 ▸ h𝒟.switch_mem (h.mem l) (hχ01 l) (hR l)
    · have h2 : R.term l = Q.toFun := funext₂ fun A x => by rw [hR, h1, zero_smul, add_zero]
      exact h2 ▸ h𝒟.shrink_mem (h.mem l) (hθ01 l) (hG l)
  · have h1 := hr.isSliceTermAfter
    have h2 := hr.isLocalOver
    rw [h.fixedTerm_eq] at h1 h2
    exact ⟨fun l x => (h.isStraight l x).shrink (hθ01 l), hr.time_le, h1, h2,
      hr.isLocalOver_localTerm⟩

/-- **The means of two families.**  Where their metrics do not agree one of them has all weight. -/
theorem exists_mean (h : P.IsOver W Q) (h' : P'.IsOver W Q) {ψ : Λ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hP : ∀ l, ψ l = 0 ∨ ψ l = 1 ∨ P.metric l = P'.metric l) : ∃ R : Family F Λ, R.IsOver W Q ∧
      range R.localTerm ⊆ range P.localTerm ∪ range P'.localTerm ∧
      (∀ r, P.IsCylindricalAfter W r → P'.IsCylindricalAfter W r → R.IsCylindricalAfter W r) ∧ ∀ l,
      (∀ x, (R.metric l).toFun x = (1 - ψ l) • (P.metric l).toFun x + ψ l • (P'.metric l).toFun x) ∧
        ∀ A x, R.term l A x = (1 - ψ l) • P.term l A x + ψ l • P'.term l A x := by
  have h0 (l : Λ) (x : M) :
      IsStraight ((1 - ψ l) • (P.metric l).toFun x + ψ l • (P'.metric l).toFun x) := by
    rcases hP l with h1 | h1 | h1
    · simpa [h1] using h.isStraight l x
    · simpa [h1] using h'.isStraight l x
    · rw [← h1, ← add_smul, sub_add_cancel, one_smul]
      exact h.isStraight l x
  let G (l : Λ) : T.Stretch := .line (P.metric l) (P'.metric l) (ψ l) fun x => (h0 l x).det_pos
  have hG1 {l : Λ} {x : M} (h1 : (P.metric l).toFun x = 1) (h2 : (P'.metric l).toFun x = 1) :
      (G l).toFun x = 1 := by
    change (1 - ψ l) • (P.metric l).toFun x + ψ l • (P'.metric l).toFun x = 1
    rw [h1, h2, ← add_smul, sub_add_cancel, one_smul]
  let R : Family F Λ :=
    { metric := G
      isSmoothFamily_metric := P.isSmoothFamily_metric.line P'.isSmoothFamily_metric hψ _
      core := P.core ∪ P'.core
      isCompact_core := P.isCompact_core.union P'.isCompact_core
      metric_eq_one := fun l {x} hx => hG1 (P.metric_eq_one l fun h => hx (.inl h))
        (P'.metric_eq_one l fun h => hx (.inr h))
      fixedTerm := Q
      Index := P.Index ⊕ P'.Index
      localTerm := Sum.elim P.localTerm P'.localTerm
      hasCompactDomain := Sum.rec P.hasCompactDomain P'.hasCompactDomain
      support_subset := Sum.rec (fun m => (P.support_subset m).trans subset_union_left)
        fun m => (P'.support_subset m).trans subset_union_right
      coefficient := Sum.elim (fun m l => (1 - ψ l) * P.coefficient m l)
        fun m l => ψ l * P'.coefficient m l
      contDiff_coefficient := Sum.rec
        (fun m => (contDiff_const.sub hψ).mul (P.contDiff_coefficient m))
        fun m => hψ.mul (P'.contDiff_coefficient m) }
  refine ⟨R, ⟨⟨h0, ?_, ?_⟩, rfl, fun l x hx => ?_⟩, (Sum.elim_range _ _).le, fun r hr hr' => ?_,
    fun l => ⟨fun x => rfl, fun A x => ?_⟩⟩
  · have h1 := h.isAdapted
    rwa [IsAdapted, h.fixedTerm_eq] at h1
  · obtain ⟨r, h1, h2⟩ := h.exists_isLocalOver
    obtain ⟨r', -, h3⟩ := h'.exists_isLocalOver
    have h4 (s : ℝ) (hs : s ≤ max r r') (x y) (hxy : max s (W.time y) = max s (W.time x)) :
        max (max r r') (W.time y) = max (max r r') (W.time x) := by
      rw [← max_eq_left hs, max_assoc, hxy, ← max_assoc]
    rw [h.fixedTerm_eq] at h1
    exact ⟨max r r', h1.mono (h4 r (le_max_left _ _)), Sum.rec
      (fun m => (h2 m).mono (h4 r (le_max_left _ _)))
        fun m => (h3 m).mono (h4 r' (le_max_right _ _))⟩
  · filter_upwards [h.eventually_eq_one l hx, h'.eventually_eq_one l hx] with y using hG1
  · have h2 := hr.isSliceTermAfter
    have h3 := hr.isLocalOver
    rw [h.fixedTerm_eq] at h2 h3
    exact ⟨h0, fun hx => hx.elim hr.time_le hr'.time_le, h2, h3,
      Sum.rec hr.isLocalOver_localTerm hr'.isLocalOver_localTerm⟩
  · have h3 : R.term l A x = Q.toFun A x + ∑ m : P.Index ⊕ P'.Index,
      R.coefficient m l • (R.localTerm m).toFun A x := rfl
    rw [h3, Fintype.sum_sum_type, term, term, h.fixedTerm_eq, h'.fixedTerm_eq, smul_add, smul_add,
      Finset.smul_sum, Finset.smul_sum]
    simp only [R, Sum.elim_inl, Sum.elim_inr, smul_smul]
    module

/-- **Gluing families.**  Where the two families do not agree one of them has all weight. -/
theorem exists_glued (h : P.IsIn W Q 𝒟) (h' : P'.IsIn W Q 𝒟) {ψ : Λ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hP : ∀ l, ψ l = 0 ∨ ψ l = 1 ∨ P.AgreesAt l P' l) : ∃ R : Family F Λ, R.IsIn W Q 𝒟 ∧
      range R.localTerm ⊆ range P.localTerm ∪ range P'.localTerm ∧
      (∀ r, P.IsCylindricalAfter W r → P'.IsCylindricalAfter W r → R.IsCylindricalAfter W r) ∧ ∀ l,
      (ψ l = 0 ∨ P.AgreesAt l P' l → R.AgreesAt l P l) ∧
        (ψ l = 1 ∨ P.AgreesAt l P' l → R.AgreesAt l P' l) := by
  obtain ⟨R, hR, ht, hr, hRP⟩ := exists_mean h.toIsOver h'.toIsOver hψ fun l =>
    (hP l).imp_right fun h => h.imp_right fun h => h.1
  have h1 (l : Λ) : (ψ l = 0 ∨ P.AgreesAt l P' l → R.AgreesAt l P l) ∧
      (ψ l = 1 ∨ P.AgreesAt l P' l → R.AgreesAt l P' l) := by
    obtain ⟨hG, hR⟩ := hRP l
    refine ⟨?_, ?_⟩ <;> rintro (h4 | h4) <;>
      refine ⟨MetricFrame.Stretch.ext (funext fun x => ?_), funext₂ fun A x => ?_⟩
    · simp [hG, h4]
    · simp [hR, h4]
    · rw [hG, ← h4.1, ← add_smul, sub_add_cancel, one_smul]
    · rw [hR, ← h4.2, ← add_smul, sub_add_cancel, one_smul]
    · simp [hG, h4]
    · simp [hR, h4]
    · rw [hG, h4.1, ← add_smul, sub_add_cancel, one_smul]
    · rw [hR, h4.2, ← add_smul, sub_add_cancel, one_smul]
  refine ⟨R, ⟨hR, fun l => ?_⟩, ht, hr, h1⟩
  rcases hP l with h2 | h2 | h2
  · exact ((h1 l).1 (.inl h2)).mem (h.mem l)
  · exact ((h1 l).2 (.inl h2)).mem (h'.mem l)
  · exact ((h1 l).1 (.inr h2)).mem (h.mem l)

end Family

end FurtherProofs.Orbifold
