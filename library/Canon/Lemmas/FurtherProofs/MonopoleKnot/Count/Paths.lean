/-
Paths of metrics and perturbations of the Seiberg-Witten equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.EndTerm

/-!
# Paths of metrics and perturbations

A four-manifold with ends has a family of equations without perturbations but those of the ends, for
each metric which is standard far out.  Other families over the same ends are joined with it by a
path: first the perturbations on the inner necks are switched off, then the metric moves.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.AgreesAt P l P' l'`: the two families have the
  same metric and the same perturbation for these parameters.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_isOver`: the family without further
  perturbations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOver.exists_path`: the path.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {Λ Λ' : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']

/-- A perturbation on an inner neck has compact support. -/
theorem NeckTerm.IsInner.isCompact_support {Q : S.NeckTerm} (h : Q.IsInner) :
    IsCompact Q.support := by
  have h1 : IsCompact (tsupport Q.weight) := Metric.isCompact_of_isClosed_isBounded
    (isClosed_tsupport _) (h.isBounded_times.subset Q.tsupport_weight_subset)
  exact (h1.prod isCompact_univ).image_of_continuousOn
    (Q.map.continuousOn.mono (Q.source_map ▸ prod_mono_left Q.tsupport_weight_subset))

variable (W) in
/-- **The family without further perturbations.**  Its metric is standard on the ends from the time
one on. -/
theorem Ends.exists_isOver [Finite κ] (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {G : T.Stretch} (hG : ∀ x, (G.toFun x).PosDef)
    (hW : ∀ x, 1 ≤ W.time x → ∀ᶠ y in 𝓝 x, G.toFun y = 1) :
    ∃ P : S.Family Λ, P.IsOver W ∧ (∀ l, P.metric l = G) ∧ (∀ l, P.form l = 0) ∧
      ∀ m, ∃ k, P.neckTerm m = W.endTerm k := by
  let e := (Finite.equivFin κ).symm
  refine ⟨{
    metric := fun _ => G
    isSmoothFamily_metric := MetricFrame.isSmoothFamily_const G
    core := {x | W.time x ≤ 1}
    isCompact_core := W.isEndSystem.isCompact_le 1
    metric_eq_one := fun _ x hx => (hW x (not_le.1 hx).le).self_of_nhds
    form := fun _ => 0
    contMDiffOn_form := fun k => contMDiffOn_const.congr fun z _ =>
      map_zero (S.targets.turn k z.2)
    isForm := fun _ _ => ⟨rfl, rfl⟩
    form_eq_zero := fun _ _ _ => rfl
    Index := Fin (Nat.card κ)
    neckTerm := fun m => W.endTerm (e m)
    coefficient := fun _ _ => 1
    contDiff_coefficient := fun _ => contDiff_const
    support_subset := fun _ => .inr fun _ _ => rfl
    isSeparated := fun l x => ?_ }, ⟨fun _ => hG, fun k => ⟨e.symm k, ?_, rfl⟩,
      fun m hm => absurd rfl (hm (e m)), fun m m' hm => ?_⟩, fun _ => rfl, fun _ => rfl,
      fun m => ⟨_, rfl⟩⟩
  · rcases le_or_gt 1 (W.time x) with hx | hx
    · exact .inl ((hW x hx).prod_inr_nhds l)
    · refine .inr ?_
      filter_upwards [(W.isEndSystem.contMDiff.continuous.continuousAt.eventually_lt_const
        hx).prod_inr_nhds l] with z hz m
      exact .inr fun h => hz.not_ge (Ends.mem_of_mem_support_endTerm h).2
  · exact congrArg W.endTerm (e.apply_symm_apply k)
  · exact (W.isEndSystem.disjoint (e.injective.ne hm)).mono
      (fun x hx => (Ends.mem_of_mem_support_endTerm hx).1)
        fun x hx => (Ends.mem_of_mem_support_endTerm hx).1

namespace Family

/-- The family `P` for the parameter `l` and the family `P'` for the parameter `l'` have the same
metric and the same perturbation. -/
def AgreesAt (P : S.Family Λ) (l : Λ) (P' : S.Family Λ') (l' : Λ') : Prop :=
  P.metric l = P'.metric l' ∧ P.term l = P'.term l'

theorem AgreesAt.symm {P : S.Family Λ} {l : Λ} {P' : S.Family Λ'} {l' : Λ'}
    (h : P.AgreesAt l P' l') : P'.AgreesAt l' P l := ⟨h.1.symm, h.2.symm⟩

theorem AgreesAt.trans {P : S.Family Λ} {l : Λ} {P' : S.Family Λ'} {l' : Λ'} {Λ'' : Type*}
    [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] {P'' : S.Family Λ''} {l'' : Λ''}
    (h : P.AgreesAt l P' l') (h' : P'.AgreesAt l' P'' l'') : P.AgreesAt l P'' l'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- The family for parameters which depend on others. -/
@[simps metric form Index neckTerm coefficient]
def comp (P : S.Family Λ) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) : S.Family Λ' where
  metric := P.metric ∘ f
  isSmoothFamily_metric := P.isSmoothFamily_metric.comp hf
  core := P.core
  isCompact_core := P.isCompact_core
  metric_eq_one l := P.metric_eq_one (f l)
  form := P.form ∘ f
  contMDiffOn_form k := by
    have h1 : ContMDiff (𝓘(ℝ, Λ').prod I) (𝓘(ℝ, Λ).prod I) ∞ fun z : Λ' × M => (f z.1, z.2) :=
      (hf.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact ((P.contMDiffOn_form k).comp (h1.contMDiffOn (s := univ ×ˢ T.source k))
      fun z hz => ⟨mem_univ _, hz.2⟩).congr fun z _ => rfl
  isForm l := P.isForm (f l)
  form_eq_zero l := P.form_eq_zero (f l)
  Index := P.Index
  neckTerm := P.neckTerm
  coefficient m := P.coefficient m ∘ f
  contDiff_coefficient m := (P.contDiff_coefficient m).comp hf
  support_subset m := (P.support_subset m).imp id fun h l l' => h (f l) (f l')
  isSeparated l x := by
    have h : Tendsto (fun z : Λ' × M => (f z.1, z.2)) (𝓝 (l, x)) (𝓝 (f l, x)) :=
      ((hf.continuous.comp continuous_fst).prodMk continuous_snd).tendsto (l, x)
    exact (P.isSeparated (f l) x).imp h.eventually h.eventually

theorem agreesAt_comp (P : S.Family Λ) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) (l : Λ') :
    (P.comp hf).AgreesAt l P (f l) := ⟨rfl, rfl⟩

/-- Lines between forms are smooth. -/
private theorem contMDiffOn_line (P : S.Family Λ) (P' : S.Family Λ') (l : Λ) (l' : Λ') {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (k : T.Index) : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, PairSpace) ∞
      (fun z : ℝ × M => S.targets.read k (fun x => (1 - ψ z.1) • P.form l x + ψ z.1 • P'.form l' x)
        z.2) (univ ×ˢ T.source k) := by
  have h1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {u : M → PairSpace}
      (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, PairSpace) ∞
        (fun z : ℝ × M => S.targets.read k u z.2) (univ ×ˢ T.source k)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, PairSpace) ∞
        (fun z : ℝ × M => φ z.1 • S.targets.read k u z.2) (univ ×ˢ T.source k) :=
    (hφ.contMDiff.comp contMDiff_fst).contMDiffOn.smul hu
  refine ((h1 (φ := fun s => 1 - ψ s) (contDiff_const.sub hψ)
    ((P.comp (contDiff_const (c := l))).contMDiffOn_form k)).add
      (h1 hψ ((P'.comp (contDiff_const (c := l'))).contMDiffOn_form k))).congr fun z _ => ?_
  exact (map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))

variable {P : S.Family Λ} {P' : S.Family Λ'}

namespace IsOver

theorem comp (h : P.IsOver W) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) : (P.comp hf).IsOver W where
  posDef l := h.posDef (f l)
  exists_endTerm k :=
    (h.exists_endTerm k).imp fun _ hm => ⟨hm.1, funext fun l => congrFun hm.2 (f l)⟩
  isInner := h.isInner
  disjoint := h.disjoint

/-- The metrics of a family are those of the ends where their perturbations act. -/
theorem eventually_eq_one (h : P.IsOver W) (l : Λ) {k : κ} {x : M}
    (hx : x ∈ (W.endTerm k).support) : ∀ᶠ y in 𝓝 x, (P.metric l).toFun y = 1 := by
  obtain ⟨m, hm, hm'⟩ := h.exists_endTerm k
  refine (P.isSeparated l x).elim (fun h1 => ((Continuous.prodMk_right l).tendsto x).eventually h1)
    fun h1 => absurd (h1.self_of_nhds m) ?_
  rw [hm, hm']
  simp [hx]

/-- **The terms of a family** if the perturbations on inner necks are switched off. -/
theorem term_eq (h : P.IsOver W) {l : Λ}
    (hl : ∀ m, (∀ k, P.neckTerm m ≠ W.endTerm k) → P.coefficient m l = 0) (v : M → PairSpace)
    (x : M) : P.term l v x =
      P.form l x + ∑ᶠ k, (W.endTerm k).term (W.endTerm k).weight v x := by
  refine congrArg (P.form l x + ·) ?_
  by_cases hx : ∃ k, x ∈ (W.endTerm k).support
  · obtain ⟨k, hk⟩ := hx
    obtain ⟨m, hm, hm'⟩ := h.exists_endTerm k
    have hkm : x ∈ (P.neckTerm m).support := hm ▸ hk
    rw [finsum_eq_single _ k fun k' hk' => NeckTerm.term_eq_zero _ _ fun h1 => disjoint_left.1
      (W.isEndSystem.disjoint hk') (Ends.mem_of_mem_support_endTerm h1).1
        (Ends.mem_of_mem_support_endTerm hk).1, Finset.sum_eq_single m (fun m' _ h1 => ?_)
          fun h1 => absurd (Finset.mem_univ m) h1, hm', hm, Pi.one_apply, one_smul]
    rw [NeckTerm.term_eq_zero _ _ (disjoint_left.1 (h.disjoint h1.symm) hkm), smul_zero]
  · simp only [not_exists] at hx
    rw [finsum_eq_zero_of_forall_eq_zero fun k => NeckTerm.term_eq_zero _ _ (hx k)]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : ∃ k, P.neckTerm m = W.endTerm k
    · obtain ⟨k, hk⟩ := hm
      rw [NeckTerm.term_eq_zero _ _ (hk ▸ hx k), smul_zero]
    · rw [hl m (not_exists.1 hm), zero_smul]

/-- **Paths to families without perturbations on inner necks.**  The perturbations of slices on the
path are those of the first family. -/
theorem exists_path (h : P.IsOver W) (h' : P'.IsOver W)
    (hP' : ∀ m, ∃ k, P'.neckTerm m = W.endTerm k) (l : Λ) (l' : Λ') :
    ∃ R : S.Family ℝ, R.IsOver W ∧ (∀ m, ∃ m', R.neckTerm m = P.neckTerm m') ∧
      (∀ s ≤ 0, R.AgreesAt s P l) ∧ ∀ s ≥ 1, R.AgreesAt s P' l' := by
  classical
  have hT := smoothTransition.contDiff (n := ⊤)
  let ψ (s : ℝ) : ℝ := smoothTransition (3 * s - 1)
  let χ (s : ℝ) : ℝ := smoothTransition (1 - 4 * s)
  have hψ : ContDiff ℝ ∞ ψ := hT.comp (by fun_prop)
  have hχ : ContDiff ℝ ∞ χ := hT.comp (by fun_prop)
  have h01 (s : ℝ) : ψ s ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  let G (s : ℝ) : T.Stretch :=
    .line (P.metric l) (P'.metric l') (h.posDef l) (h'.posDef l') ⟨ψ s, h01 s⟩
  have hG (s : ℝ) (x : M) : (G s).toFun x =
      (1 - ψ s) • (P.metric l).toFun x + ψ s • (P'.metric l').toFun x := rfl
  have hG1 {s : ℝ} {x : M} {A : Matrix (Fin 4) (Fin 4) ℝ} (h1 : (P.metric l).toFun x = A)
      (h2 : (P'.metric l').toFun x = A) : (G s).toFun x = A := by
    rw [hG, h1, h2, ← add_smul, sub_add_cancel, one_smul]
  let C : Set M := P.core ∪ P'.core ∪ ⋃ m ∈ {m | (P.neckTerm m).IsInner}, (P.neckTerm m).support
  let R : S.Family ℝ :=
    { metric := G
      isSmoothFamily_metric := (MetricFrame.isSmoothFamily_const _).line
        (MetricFrame.isSmoothFamily_const _) _ _ hψ h01
      core := C
      isCompact_core := (P.isCompact_core.union P'.isCompact_core).union
        ((toFinite _).isCompact_biUnion fun m hm => hm.isCompact_support)
      metric_eq_one := fun s x hx => hG1 (P.metric_eq_one l fun h => hx (.inl (.inl h)))
        (P'.metric_eq_one l' fun h => hx (.inl (.inr h)))
      form := fun s x => (1 - ψ s) • P.form l x + ψ s • P'.form l' x
      contMDiffOn_form := P.contMDiffOn_line P' l l' hψ
      isForm := fun s x => by
        have h1 := P.isForm l x
        have h2 := P'.isForm l' x
        simp [h1.1, h1.2, h2.1, h2.2]
      form_eq_zero := fun s x hx => by
        rw [P.form_eq_zero l fun h => hx (.inl (.inl h)),
          P'.form_eq_zero l' fun h => hx (.inl (.inr h)), smul_zero, smul_zero, add_zero]
      Index := P.Index
      neckTerm := P.neckTerm
      coefficient := fun m s =>
        if ∃ k, P.neckTerm m = W.endTerm k then 1 else χ s * P.coefficient m l
      contDiff_coefficient := fun m => by
        split_ifs
        exacts [contDiff_const, hχ.mul contDiff_const]
      support_subset := fun m => by
        by_cases hm : ∃ k, P.neckTerm m = W.endTerm k
        · exact .inr fun s s' => by simp [hm]
        · exact .inl fun x hx => .inr (mem_biUnion (h.isInner m (not_exists.1 hm)) hx)
      isSeparated := fun s x => by
        by_cases hx : ∃ k, x ∈ (W.endTerm k).support
        · obtain ⟨k, hk⟩ := hx
          refine .inl ?_
          filter_upwards [((h.eventually_eq_one l hk).and
            (h'.eventually_eq_one l' hk)).prod_inr_nhds s] with z hz using hG1 hz.1 hz.2
        have h1 : ∀ᶠ y in 𝓝 x, ∀ m, (∃ k, P.neckTerm m = W.endTerm k) →
            y ∉ (P.neckTerm m).support := by
          refine eventually_all.2 fun m => ?_
          by_cases hm : ∃ k, P.neckTerm m = W.endTerm k
          · obtain ⟨k, hk⟩ := hm
            filter_upwards [(P.neckTerm m).isClosed_image.isOpen_compl.mem_nhds
              fun h2 => hx ⟨k, hk ▸ h2⟩] with y hy _ using hy
          · exact .of_forall fun y h2 => absurd h2 hm
        rcases lt_or_ge s (1 / 3) with hs | hs
        · have h2 : ∀ᶠ s' in 𝓝 s, ψ s' = 0 := by
            filter_upwards [eventually_lt_nhds hs] with s' hs'
            exact smoothTransition.zero_of_nonpos (by linarith)
          refine (P.isSeparated l x).imp (fun h3 => ?_) fun h3 => ?_
          · filter_upwards [h2.prod_inl_nhds x,
              (((Continuous.prodMk_right l).tendsto x).eventually h3).prod_inr_nhds s] with z h4 h5
            simp [hG, h4, h5]
          · filter_upwards [h1.prod_inr_nhds s,
              (((Continuous.prodMk_right l).tendsto x).eventually h3).prod_inr_nhds s]
              with z h4 h5 m
            by_cases hm : ∃ k, P.neckTerm m = W.endTerm k
            · exact .inr (h4 m hm)
            · exact (h5 m).imp_left fun h6 => by simp [hm, h6]
        · have h2 : ∀ᶠ s' in 𝓝 s, χ s' = 0 := by
            filter_upwards [eventually_gt_nhds (show 1 / 4 < s by linarith)] with s' hs'
            exact smoothTransition.zero_of_nonpos (by linarith)
          refine .inr ?_
          filter_upwards [h1.prod_inr_nhds s, h2.prod_inl_nhds x] with z h4 h5 m
          by_cases hm : ∃ k, P.neckTerm m = W.endTerm k
          · exact .inr (h4 m hm)
          · exact .inl (by simp [hm, h5]) }
  have hR : R.IsOver W := by
    refine ⟨fun s x => ?_, fun k => ?_, h.isInner, h.disjoint⟩
    · exact convex_posDef 4 (h.posDef l x) (h'.posDef l' x) (sub_nonneg.2 (h01 s).2) (h01 s).1
        (sub_add_cancel 1 _)
    · obtain ⟨m, hm, -⟩ := h.exists_endTerm k
      exact ⟨m, hm, funext fun s => if_pos ⟨k, hm⟩⟩
  refine ⟨R, hR, fun m => ⟨m, rfl⟩, fun s hs => ?_, fun s hs => ?_⟩
  · have h1 : ψ s = 0 := smoothTransition.zero_of_nonpos (by linarith)
    have h2 : χ s = 1 := smoothTransition.one_of_one_le (by linarith)
    refine ⟨MetricFrame.Stretch.ext (funext fun x => by simp [R, hG, h1]), funext₂ fun v x => ?_⟩
    refine congrArg₂ (· + ·) (by simp [R, h1]) (Finset.sum_congr rfl fun m _ => ?_)
    refine congrArg (· • (P.neckTerm m).term (P.neckTerm m).weight v x) ?_
    by_cases hm : ∃ k, P.neckTerm m = W.endTerm k
    · obtain ⟨k, hk⟩ := hm
      exact (if_pos ⟨k, hk⟩).trans (congrFun (h.coefficient_eq_one hk) l).symm
    · exact (if_neg hm).trans (by rw [h2, one_mul])
  · have h1 : ψ s = 1 := smoothTransition.one_of_one_le (by linarith)
    have h2 : χ s = 0 := smoothTransition.zero_of_nonpos (by linarith)
    refine ⟨MetricFrame.Stretch.ext (funext fun x => by simp [R, hG, h1]), funext₂ fun v x => ?_⟩
    rw [hR.term_eq fun m hm => (if_neg (not_exists.2 hm)).trans (by rw [h2, zero_mul]),
      h'.term_eq fun m hm => absurd (hP' m) (not_exists.2 hm)]
    simp [R, h1]

end IsOver

end Family

end FurtherProofs.MonopoleKnot.SpincBundle
