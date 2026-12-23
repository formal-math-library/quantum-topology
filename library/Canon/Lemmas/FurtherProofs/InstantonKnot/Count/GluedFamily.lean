/-
Joining two families of metrics and perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylindrical
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line

/-!
# Joining families of metrics and perturbations

Positive symmetric matrices are convex, so two metrics which are given by such matrices are joined
by a straight line.  Let two families have weights which depend on the parameters.  Where both
weights are not zero let their metrics agree, or let no perturbation act but the one which does not
change.  Then the means of the metrics and of the perturbations are a family again.  In this way two
data are joined by a path, and two paths with the same ends by a disc: first the perturbations are
switched off, then the metrics move.

## Main definitions

* `FurtherProofs.InstantonKnot.Family.IsOver P W Q`: the metrics of the family `P` do not change
  near the perturbation `Q`, which is its fixed term.
* `FurtherProofs.InstantonKnot.Family.AgreesAt P l P' l'`: the two families have the same metric
  and the same perturbation for these parameters.
* `FurtherProofs.InstantonKnot.Perturbation.IsPathClosed Q 𝒟`: sets of metrics and perturbations
  with paths.
* `FurtherProofs.InstantonKnot.Family.IsIn P W Q 𝒟`: families with values in such a set.

## Main results

* `FurtherProofs.InstantonKnot.Family.exists_mean`: the means of two families.
* `FurtherProofs.InstantonKnot.Family.exists_glued`: gluing families.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {Λ Λ' Λ'' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']

/-- The set `𝒟` of metrics and perturbations contains paths: the perturbations are switched off, up
to the part `Q`, and then the metric moves. -/
structure Perturbation.IsPathClosed (Q : Perturbation F)
    (𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))) : Prop where
  switch_mem {G : T.Stretch} {τ τ' : (M → FormSpace) → M → FormSpace} {c : ℝ} : (G, τ) ∈ 𝒟 →
    c ∈ Icc (0 : ℝ) 1 → (∀ A x, τ' A x = Q.toFun A x + c • (τ A x - Q.toFun A x)) → (G, τ') ∈ 𝒟
  mean_mem {G G' G'' : T.Stretch} {τ τ' : (M → FormSpace) → M → FormSpace} {c : ℝ} : (G, τ) ∈ 𝒟 →
    (G', τ') ∈ 𝒟 → c ∈ Icc (0 : ℝ) 1 →
      (∀ x, G''.toFun x = (1 - c) • G.toFun x + c • G'.toFun x) → (G'', Q.toFun) ∈ 𝒟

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
  isSeparated l x := by
    have h : Tendsto (fun z : Λ' × M => (f z.1, z.2)) (𝓝 (l, x)) (𝓝 (f l, x)) :=
      ((hf.continuous.comp continuous_fst).prodMk continuous_snd).tendsto (l, x)
    exact (P.isSeparated (f l) x).imp h.eventually h.eventually

theorem agreesAt_comp (P : Family F Λ) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) (l : Λ') :
    (P.comp hf).AgreesAt l P (f l) := ⟨rfl, rfl⟩

variable {P P' : Family F Λ} {W : F.Ends N ε} {Q : Perturbation F}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

theorem IsOver.comp (h : P.IsOver W Q) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) :
    (P.comp hf).IsOver W Q :=
  ⟨⟨fun l => h.posDef (f l), h.isAdapted, h.exists_isLocalOver⟩, h.2, fun l => h.3 (f l)⟩

theorem IsIn.comp (h : P.IsIn W Q 𝒟) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) : (P.comp hf).IsIn W Q 𝒟 :=
  ⟨h.toIsOver.comp hf, fun l => h.mem (f l)⟩

/-- Near the perturbation which does not change the metrics are constant. -/
theorem IsOver.eventually (h : P.IsOver W Q) (l : Λ) {x : M} (hx : x ∈ closure Q.support) :
    ∀ᶠ z : Λ × M in 𝓝 (l, x), (P.metric z.1).toFun z.2 = 1 := by
  rcases P.isSeparated l x with h1 | h1
  · filter_upwards [h1, (h.eventually_eq_one l hx).prod_inr_nhds l] with z h1 h2
    exact h1.trans h2
  · have h2 := ((Continuous.prodMk_right l).tendsto x).eventually h1
    obtain ⟨y, hy, h3⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually h2).exists
    rw [h.fixedTerm_eq] at h3
    exact absurd hy h3.1

section Glued

variable (h : P.IsOver W Q) (h' : P'.IsOver W Q) {ψ χ : Λ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
  (h01 : ∀ l, ψ l ∈ Icc (0 : ℝ) 1) (hχ : ContDiff ℝ ∞ χ)
  (hPP' : ∀ l ∈ tsupport χ, ψ =ᶠ[𝓝 l] 0 ∨ ψ =ᶠ[𝓝 l] 1 ∨ ∀ᶠ l' in 𝓝 l, P.metric l' = P'.metric l')
include h h' hψ h01 hχ hPP'

/-- **The means of two families.**  The family `P` has the weight `1 - ψ` and `P'` the weight `ψ`,
and all perturbations are multiplied with `χ` but the one that does not change.  Where `χ` is not
zero only one of the families has a weight or their metrics agree. -/
theorem exists_mean : ∃ R : Family F Λ, R.IsOver W Q ∧ ∀ l,
    (∀ x, (R.metric l).toFun x =
      (1 - ψ l) • (P.metric l).toFun x + ψ l • (P'.metric l).toFun x) ∧
    ∀ A x, R.term l A x = Q.toFun A x + χ l • ((1 - ψ l) • (P.term l A x - Q.toFun A x) +
      ψ l • (P'.term l A x - Q.toFun A x)) := by
  let G (l : Λ) : T.Stretch :=
    .line (P.metric l) (P'.metric l) (h.posDef l) (h'.posDef l) ⟨ψ l, h01 l⟩
  have hG (l : Λ) (x : M) : (G l).toFun x =
      (1 - ψ l) • (P.metric l).toFun x + ψ l • (P'.metric l).toFun x := rfl
  have hG1 {l : Λ} {x : M} {A : Matrix (Fin 4) (Fin 4) ℝ} (h1 : (P.metric l).toFun x = A)
      (h2 : (P'.metric l).toFun x = A) : (G l).toFun x = A := by
    rw [hG, h1, h2, ← add_smul, sub_add_cancel, one_smul]
  have hGQ (l : Λ) {x : M} (hx : x ∈ closure Q.support) :
      ∀ᶠ z : Λ × M in 𝓝 (l, x), (G z.1).toFun z.2 = 1 := by
    filter_upwards [h.eventually l hx, h'.eventually l hx] with z using hG1
  let R : Family F Λ :=
    { metric := G
      isSmoothFamily_metric :=
        P.isSmoothFamily_metric.line P'.isSmoothFamily_metric h.posDef h'.posDef hψ h01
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
      coefficient := Sum.elim (fun m l => χ l * (1 - ψ l) * P.coefficient m l)
        fun m l => χ l * ψ l * P'.coefficient m l
      contDiff_coefficient := Sum.rec
        (fun m => (hχ.mul (contDiff_const.sub hψ)).mul (P.contDiff_coefficient m))
        fun m => (hχ.mul hψ).mul (P'.contDiff_coefficient m)
      isSeparated := fun l x => by
        by_cases hx : x ∈ closure Q.support
        · have h2 := ((Continuous.prodMk_right l).tendsto x).eventually (hGQ l hx)
          refine .inl ?_
          filter_upwards [hGQ l hx, h2.prod_inr_nhds l] with z h3 h4 using h3.trans h4.symm
        have hxQ : ∀ᶠ z : Λ × M in 𝓝 (l, x), z.2 ∉ Q.support := by
          have h2 : ∀ᶠ y in 𝓝 x, y ∉ closure Q.support := isClosed_closure.isOpen_compl.mem_nhds hx
          filter_upwards [h2.prod_inr_nhds l] with z hz h using hz (subset_closure h)
        by_cases hl : l ∈ tsupport χ
        swap
        · refine .inr ?_
          filter_upwards [hxQ, (notMem_tsupport_iff_eventuallyEq.1 hl).prod_inl_nhds x] with z h2 h3
          refine ⟨h2, Sum.rec (fun m => .inl ?_) fun m => .inl ?_⟩ <;> simp [h3]
        -- one of the families alone
        have h2 {S : Family F Λ} (hS : ∀ᶠ l' in 𝓝 l, ∀ y, (G l').toFun y = (S.metric l').toFun y)
            (h2 : ∀ᶠ z in 𝓝 (l, x), (S.metric z.1).toFun z.2 = (S.metric l).toFun z.2) :
            ∀ᶠ z : Λ × M in 𝓝 (l, x), (G z.1).toFun z.2 = (G l).toFun z.2 := by
          filter_upwards [hS.prod_inl_nhds x, h2] with z h3 h4
          rw [h3, h4, hS.self_of_nhds]
        rcases hPP' l hl with h3 | h3 | h3
        · refine (P.isSeparated l x).imp (h2 (h3.mono fun l' h4 y => ?_)) fun h4 => ?_
          · rw [hG, h4]
            simp
          · filter_upwards [hxQ, h4, h3.prod_inl_nhds x] with z h5 h6 h7
            exact ⟨h5, Sum.rec (fun m => (h6.2 m).imp_left fun h => by simp [h])
              fun m => .inl (by simp [h7])⟩
        · refine (P'.isSeparated l x).imp (h2 (h3.mono fun l' h4 y => ?_)) fun h4 => ?_
          · rw [hG, h4]
            simp
          · filter_upwards [hxQ, h4, h3.prod_inl_nhds x] with z h5 h6 h7
            exact ⟨h5, Sum.rec (fun m => .inl (by simp [h7]))
              fun m => (h6.2 m).imp_left fun h => by simp [h]⟩
        · rcases P.isSeparated l x with h4 | h4
          · exact .inl (h2 (h3.mono fun l' h5 y => hG1 rfl (by rw [h5])) h4)
          rcases P'.isSeparated l x with h5 | h5
          · exact .inl (h2 (h3.mono fun l' h6 y => hG1 (by rw [h6]) rfl) h5)
          · refine .inr ?_
            filter_upwards [hxQ, h4, h5] with z h6 h7 h8
            exact ⟨h6, Sum.rec (fun m => (h7.2 m).imp_left fun h => by simp [h])
              fun m => (h8.2 m).imp_left fun h => by simp [h]⟩ }
  refine ⟨R, ⟨⟨fun l x => ?_, ?_, ?_⟩, rfl, fun l x hx => ?_⟩, fun l => ⟨hG l, fun A x => ?_⟩⟩
  · exact convex_posDef 4 (h.posDef l x) (h'.posDef l x) (sub_nonneg.2 (h01 l).2) (h01 l).1
      (sub_add_cancel 1 _)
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
  · exact ((Continuous.prodMk_right l).tendsto x).eventually (hGQ l hx)
  have h3 : R.term l A x = Q.toFun A x + ∑ m : P.Index ⊕ P'.Index,
    R.coefficient m l • (R.localTerm m).toFun A x := rfl
  rw [h3, Fintype.sum_sum_type, term, term, h.fixedTerm_eq, h'.fixedTerm_eq, add_sub_cancel_left,
    add_sub_cancel_left, Finset.smul_sum, Finset.smul_sum, smul_add, Finset.smul_sum,
    Finset.smul_sum]
  simp only [R, Sum.elim_inl, Sum.elim_inr, smul_smul, mul_assoc]

omit h h' hPP' in
/-- **Gluing families.**  Where all perturbations are counted fully, the means are one of the two
families if it has all weight, or if the two agree. -/
theorem exists_glued (h : P.IsIn W Q 𝒟) (h' : P'.IsIn W Q 𝒟) (h𝒟 : Q.IsPathClosed 𝒟)
    (hχ01 : ∀ l, χ l ∈ Icc (0 : ℝ) 1)
    (hPP' : ∀ l ∈ tsupport χ, ψ =ᶠ[𝓝 l] 0 ∨ ψ =ᶠ[𝓝 l] 1 ∨ ∀ᶠ l' in 𝓝 l, P.AgreesAt l' P' l') :
    ∃ R : Family F Λ, R.IsIn W Q 𝒟 ∧ ∀ l, χ l = 1 →
      (ψ l = 0 ∨ P.AgreesAt l P' l → R.AgreesAt l P l) ∧
        (ψ l = 1 ∨ P.AgreesAt l P' l → R.AgreesAt l P' l) := by
  obtain ⟨R, hR, hR'⟩ := exists_mean h.toIsOver h'.toIsOver hψ h01 hχ fun l hl =>
    (hPP' l hl).imp_right fun h => h.imp_right fun h => h.mono fun l' h => h.1
  -- the means are a part of one of the two families
  have h1 (l : Λ) : (ψ l = 0 ∨ P.AgreesAt l P' l → R.metric l = P.metric l ∧
      ∀ A x, R.term l A x = Q.toFun A x + χ l • (P.term l A x - Q.toFun A x)) ∧
      (ψ l = 1 ∨ P.AgreesAt l P' l → R.metric l = P'.metric l ∧
        ∀ A x, R.term l A x = Q.toFun A x + χ l • (P'.term l A x - Q.toFun A x)) := by
    obtain ⟨hG, h2⟩ := hR' l
    refine ⟨fun h4 => ⟨MetricFrame.Stretch.ext (funext fun x => ?_), fun A x => ?_⟩,
      fun h4 => ⟨MetricFrame.Stretch.ext (funext fun x => ?_), fun A x => ?_⟩⟩
    · rcases h4 with h4 | h4
      · simp [hG, h4]
      · rw [hG, ← h4.1, ← add_smul, sub_add_cancel, one_smul]
    · rw [h2]
      rcases h4 with h4 | h4
      · simp [h4]
      · rw [← h4.2, ← add_smul, sub_add_cancel, one_smul]
    · rcases h4 with h4 | h4
      · simp [hG, h4]
      · rw [hG, h4.1, ← add_smul, sub_add_cancel, one_smul]
    · rw [h2]
      rcases h4 with h4 | h4
      · simp [h4]
      · rw [h4.2, ← add_smul, sub_add_cancel, one_smul]
  refine ⟨R, ⟨hR, fun l => ?_⟩, fun l hl => ?_⟩
  · by_cases hl : l ∈ tsupport χ
    · rcases hPP' l hl with h2 | h2 | h2
      · obtain ⟨h3, h4⟩ := (h1 l).1 (.inl h2.self_of_nhds)
        exact h3 ▸ h𝒟.switch_mem (h.mem l) (hχ01 l) h4
      · obtain ⟨h3, h4⟩ := (h1 l).2 (.inl h2.self_of_nhds)
        exact h3 ▸ h𝒟.switch_mem (h'.mem l) (hχ01 l) h4
      · obtain ⟨h3, h4⟩ := (h1 l).1 (.inr h2.self_of_nhds)
        exact h3 ▸ h𝒟.switch_mem (h.mem l) (hχ01 l) h4
    · have h2 : R.term l = Q.toFun := funext₂ fun A x => by
        rw [(hR' l).2, image_eq_zero_of_notMem_tsupport hl, zero_smul, add_zero]
      exact h2 ▸ h𝒟.mean_mem (h.mem l) (h'.mem l) (h01 l) (hR' l).1
  · have h3 {S : Family F Λ} (hS : R.metric l = S.metric l ∧ ∀ A x,
        R.term l A x = Q.toFun A x + χ l • (S.term l A x - Q.toFun A x)) : R.AgreesAt l S l :=
      ⟨hS.1, funext₂ fun A x => by rw [hS.2, hl, one_smul, add_sub_cancel]⟩
    exact ⟨fun h4 => h3 ((h1 l).1 h4), fun h4 => h3 ((h1 l).2 h4)⟩

end Glued

end Family

end FurtherProofs.InstantonKnot
