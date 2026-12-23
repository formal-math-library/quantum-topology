/-
The lasagna machine over a commutative ring: invariance (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Invariance
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.FoldSweep
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.Value
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.Invariance

/-!
# Over a commutative ring: invariance

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Invariance`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.fold_sweep_ends`: `fold_sweep` with the ends named.
* `CappedSystem.fold_invariant`: **Invariance in families.**  Along a rested path of parameters on
  which `t` stays a level of `J` and `τ` one of the empty set, the signed evaluation at the end,
  on the classes moved along paths `h i` in the caps, after the sweep at `t` is the sweep at `τ`
  after the one at the beginning.
* `CappedSystem.value_invariant`: **Values are invariant in families.**  For classes moved along
  paths `α i` in the caps, the value at the end of a rested path of parameters is the sweep at `τ`
  of the value at the beginning.
-/

open Set Filter Topology
open Lasagna.GlTwo.LevelFamily (segPath segPath_zero segPath_one segPath_mem contDiff_segPath
  segPath_rested)
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo Lasagna.GlTwo.CappedSystem

namespace KhovanovStudies.RingMachine.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type}
  [DecidableEq ι] (X : CappedSystem P ι) {k : Type} [CommRing k] {A : SpaceTheory k}

variable [FiniteDimensional ℝ P] (B : BallProduct A) {d : ι → ℤ}

/-- `fold_sweep` with the ends named. -/
theorem fold_sweep_ends {c : ℝ → P} (hc : ContDiff ℝ ∞ c)
    (hrest : ∃ ε > 0, (∀ u < ε, c u = c 0) ∧ ∀ u > 1 - ε, c u = c 1) {a : ι → ℝ}
    (ha : ∀ u i, (c u, a i) ∈ (X.sect i).dom) {J : Finset ι} {t τ : ℝ} {l : List ι}
    (hs : ∀ u, X.IsSchedule (c u) a J t l τ) {p₀ p₁ : P} (e₀ : c 0 = p₀) (e₁ : c 1 = p₁)
    (ha₀ : ∀ i, (p₀, a i) ∈ (X.sect i).dom) (ha₁ : ∀ i, (p₁, a i) ∈ (X.sect i).dom)
    (v : ∀ i, A.space (X.sectLink (ha₀ i)) (d i)) (hs₀ : X.IsSchedule p₀ a J t l τ)
    (hs₁ : X.IsSchedule p₁ a J t l τ) {n m : ℤ} (e : n + (l.map d).sum = m) :
    CappedSystem.fold X B ha₁ (fun i => A.pathMap (LevelFamily.isTransversal_of_isRegular (W :=
        X.sect i)
          (γ := fun u => (c u, a i)) (hc.prodMk contDiff_const) (rest_sweepPath hrest)
          fun u => X.sect_regular' i _ (ha u i))
        (by rw [e₀]; exact X.isLevelLink_sectLink (ha₀ i))
        (by rw [e₁]; exact X.isLevelLink_sectLink (ha₁ i)) (d i) (v i)) J t l τ hs₁ e ∘ₗ
      A.pathMap (LevelFamily.isTransversal_of_isRegular (W := X.family J) (γ := fun u => (c u, t))
          (hc.prodMk contDiff_const) (rest_sweepPath hrest) fun u => (hs u).start.isRegular)
        (by rw [e₀]; exact X.isLevelLink_link hs₀.start)
        (by rw [e₁]; exact X.isLevelLink_link hs₁.start) n =
      A.pathMap (LevelFamily.isTransversal_of_isRegular (W := X.family ∅) (γ := fun u => (c u, τ))
          (hc.prodMk contDiff_const) (rest_sweepPath hrest) fun u => (hs u).finish.isRegular)
        (by rw [e₀]; exact X.isLevelLink_link hs₀.finish)
        (by rw [e₁]; exact X.isLevelLink_link hs₁.finish) m ∘ₗ
      CappedSystem.fold X B ha₀ v J t l τ hs₀ e := by
  subst e₀ e₁
  exact CappedSystem.fold_sweep X B hc hrest ha v J t l τ hs e

/-- **Invariance in families.**  Along a rested path of parameters on which `t` stays a level of
`J` and `τ` one of the empty set, the signed evaluation at the end, on the classes moved along
paths `h i` in the caps, after the sweep at `t` is the sweep at `τ` after the one at the
beginning. -/
theorem fold_invariant [Fintype ι] {c : ℝ → P} (hc : ContDiff ℝ ∞ c)
    (hrest : ∃ ε > 0, (∀ u < ε, c u = c 0) ∧ ∀ u > 1 - ε, c u = c 1) {J : Finset ι} {t τ : ℝ}
    (htτ : t < τ) (ht : ∀ u, X.IsLevel J (c u, t)) (hτ : ∀ u, X.IsLevel ∅ (c u, τ))
    {h : ι → ℝ → ℝ} (hh : ∀ i, (X.sect i).IsTransversal fun u => (c u, h i u))
    (hdom : ∀ i u, (c u, h i u) ∈ (X.sect i).dom)
    (w : ∀ i, A.space (X.sectLink (hdom i 0)) (d i))
    {r : ι → ℕ} (hr : Function.Injective r) {a a' : ι → ℝ} {l l' : List ι}
    (ha : ∀ i, (c 0, a i) ∈ (X.sect i).dom) (ha' : ∀ i, (c 1, a' i) ∈ (X.sect i).dom)
    (hs : X.IsSchedule (c 0) a J t l τ) (hs' : X.IsSchedule (c 1) a' J t l' τ) {n m : ℤ}
    (e : n + (l.map d).sum = m) (e' : n + (l'.map d).sum = m) :
    ((negOnePow k (koszulExp d r l')) • CappedSystem.fold X B ha'
        (fun i => CappedSystem.sectMove X A (hdom i 1)
        (ha' i) (d i)
        (A.pathMap (hh i) (X.isLevelLink_sectLink (hdom i 0)) (X.isLevelLink_sectLink (hdom i 1))
          (d i) (w i))) J t l' τ hs' e') ∘ₗ CappedSystem.sweep X A hc hrest ht n =
      CappedSystem.sweep X A hc hrest hτ m ∘ₗ ((negOnePow k (koszulExp d r l)) •
        CappedSystem.fold X B ha (fun i => CappedSystem.sectMove X A (hdom i 0) (ha i) (d i) (w i))
            J t l τ hs
            e) := by
  have hh' : ∀ i, ContDiff ℝ ∞ (h i) := fun i => contDiff_snd.comp (hh i).1
  -- the moves from the beginning
  let T : ∀ i s, A.space (X.sectLink (hdom i 0)) (d i) →ₗ[k] A.space (X.sectLink (hdom i s)) (d i)
      :=
    fun i s => A.segMap (F := fun s => (c s, h i s)) (hc.prodMk (hh' i)) convex_univ
      (fun s _ => X.sect_regular' i _ (hdom i s)) (mem_univ 0) (mem_univ s)
      (X.isLevelLink_sectLink (hdom i 0)) (X.isLevelLink_sectLink (hdom i s)) (d i)
  let St : ∀ x y, A.space (X.link (ht x)) n →ₗ[k] A.space (X.link (ht y)) n := fun x y =>
    A.segMap (F := fun s => (c s, t)) (hc.prodMk contDiff_const) convex_univ
      (fun s _ => (ht s).isRegular) (mem_univ x) (mem_univ y) (X.isLevelLink_link (ht x))
      (X.isLevelLink_link (ht y)) n
  let Sτ : ∀ x y, A.space (X.link (hτ x)) m →ₗ[k] A.space (X.link (hτ y)) m := fun x y =>
    A.segMap (F := fun s => (c s, τ)) (hc.prodMk contDiff_const) convex_univ
      (fun s _ => (hτ s).isRegular) (mem_univ x) (mem_univ y) (X.isLevelLink_link (hτ x))
      (X.isLevelLink_link (hτ y)) m
  set Φ := (negOnePow k (koszulExp d r l)) •
    CappedSystem.fold X B ha (fun i => CappedSystem.sectMove X A (hdom i 0) (ha i) (d i) (w i)) J t
        l τ hs e
  let R : ℝ → Prop := fun s => ∀ (a : ι → ℝ) (l : List ι) (ha : ∀ i, (c s, a i) ∈ (X.sect i).dom)
    (hs : X.IsSchedule (c s) a J t l τ) (e : n + (l.map d).sum = m),
    ((negOnePow k (koszulExp d r l)) • CappedSystem.fold X B ha
      (fun i => CappedSystem.sectMove X A (hdom i s) (ha i) (d i) (T i s (w i))) J t l τ hs e) ∘ₗ St
          0 s =
        Sτ 0 s ∘ₗ Φ
  have hR0 : R 0 := by
    intro a₁ l₁ ha₁ hs₁ e₁
    simp only [St, Sτ, T, SpaceTheory.segMap_self, LinearMap.comp_id, LinearMap.id_comp,
      LinearMap.id_apply]
    exact (CappedSystem.fold_independent X B ha _ ha₁ _ hr J hs hs₁
      (fun i _ => (CappedSystem.sectMove_apply X A (hdom i 0) (ha i) (ha₁ i) _ _).symm) e e₁).symm
  -- nearby parameters share a schedule
  have hstep : ∀ s₀, ∀ᶠ s in 𝓝 s₀, R s₀ ↔ R s := by
    intro s₀
    obtain ⟨a₀, l₀, hl₀, ha₀⟩ := X.exists_isSchedule (hτ s₀) J (ht s₀) htτ
    have hev : ∀ᶠ s in 𝓝 s₀, X.IsSchedule (c s) a₀ J t l₀ τ ∧
        ∀ i, (c s, a₀ i) ∈ (X.sect i).dom :=
      hc.continuous.continuousAt.eventually (hl₀.eventually.and (eventually_all.2 fun i =>
        (continuous_id.prodMk continuous_const).continuousAt.eventually
          ((X.sect i).isOpen_dom'.mem_nhds (ha₀ i))))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hS : Convex ℝ (Metric.ball s₀ δ) := convex_ball s₀ δ
    have key : ∀ x ∈ Metric.ball s₀ δ, ∀ y ∈ Metric.ball s₀ δ, R x → R y := by
      intro x hx y hy hRx a₁ l₁ ha₁ hs₁ e₁
      have e₀ : n + (l₀.map d).sum = m := by rw [hl₀.sum_eq, ← hs₁.sum_eq, e₁]
      have hay := fun i => (hball y hy).2 i
      have hax := fun i => (hball x hx).2 i
      rw [← CappedSystem.fold_independent X B hay
        (fun i => CappedSystem.sectMove X A (hdom i y) (hay i) (d i) (T i y (w i))) ha₁ _ hr J
            (hball y hy).1 hs₁
        (fun i _ => (CappedSystem.sectMove_apply X A (hdom i y) (hay i) (ha₁ i) _ _).symm) e₀ e₁]
      have hv : (fun i => CappedSystem.sectMove X A (hdom i y) (hay i) (d i) (T i y (w i))) = fun i
          =>
          A.segMap (F := fun s => (c s, a₀ i)) (hc.prodMk contDiff_const) hS
            (fun s hs => X.sect_regular' i _ ((hball s hs).2 i)) hx hy
            (X.isLevelLink_sectLink (hax i)) (X.isLevelLink_sectLink (hay i)) (d i)
            (CappedSystem.sectMove X A (hdom i x) (hax i) (d i) (T i x (w i))) := funext fun i => by
        refine Eq.trans ?_ (LinearMap.congr_fun (CappedSystem.sectMove_segMap X hc (hh' i) (hdom i)
            hS
          (fun s hs => (hball s hs).2 i) hx hy (d i)) (T i x (w i))).symm
        exact congrArg (CappedSystem.sectMove X A (hdom i y) (hay i) (d i))
          (LinearMap.congr_fun (A.segMap_segMap _ convex_univ _ _ (mem_univ x) _ _
            (X.isLevelLink_sectLink (hdom i x)) _ (d i)) (w i)).symm
      have hf := CappedSystem.fold_sweep_ends X B (c := fun u => c (segPath x y u))
        (hc.comp (contDiff_segPath x y)) (segPath_rested c x y)
        (fun u i => (hball _ (segPath_mem hS hx hy u)).2 i)
        (fun u => (hball _ (segPath_mem hS hx hy u)).1) (congrArg c (segPath_zero x y))
        (congrArg c (segPath_one x y)) hax hay
        (fun i => CappedSystem.sectMove X A (hdom i x) (hax i) (d i) (T i x (w i))) (hball x hx).1
        (hball y hy).1 e₀
      have hf' : CappedSystem.fold X B hay (fun i => CappedSystem.sectMove X A (hdom i y) (hay i)
          (d i) (T i y
          (w i)))
            J t l₀ τ (hball y hy).1 e₀ ∘ₗ St x y =
          Sτ x y ∘ₗ CappedSystem.fold X B hax (fun i => CappedSystem.sectMove X A (hdom i x) (hax i)
              (d i) (T i
              x (w i)))
            J t l₀ τ (hball x hx).1 e₀ := by
        rw [hv]
        exact hf
      have hSt : St x y ∘ₗ St 0 x = St 0 y := A.segMap_segMap _ _ _ _ _ _ _ _ _ n
      have hSτ : Sτ x y ∘ₗ Sτ 0 x = Sτ 0 y := A.segMap_segMap _ _ _ _ _ _ _ _ _ m
      rw [← hSt, ← hSτ, ← LinearMap.comp_assoc, LinearMap.smul_comp, hf', ← LinearMap.comp_smul,
        LinearMap.comp_assoc, LinearMap.comp_assoc, hRx a₀ l₀ hax (hball x hx).1 e₀]
    exact eventually_of_mem (Metric.ball_mem_nhds s₀ hδ) fun s hs =>
      ⟨key s₀ (Metric.mem_ball_self hδ) s hs, key s hs s₀ (Metric.mem_ball_self hδ)⟩
  have hR1 : R 1 :=
    ((IsLocallyConstant.iff_eventually_eq R).2 fun s₀ =>
      (hstep s₀).mono fun s hs => propext hs.symm).apply_eq_of_preconnectedSpace 0 1 ▸ hR0
  have hsweep : ∀ {K : Finset ι} {b : ℝ} (hb : ∀ u, X.IsLevel K (c u, b)) (q : ℤ),
      A.segMap (F := fun s => (c s, b)) (hc.prodMk contDiff_const) convex_univ
        (fun s _ => (hb s).isRegular) (mem_univ 0) (mem_univ 1) (X.isLevelLink_link (hb 0))
        (X.isLevelLink_link (hb 1)) q = CappedSystem.sweep X A hc hrest hb q :=
    fun hb q => A.segMap_zero_one _ _ _ _ _ q
  have hT1 : ∀ i, T i 1 = A.pathMap (hh i) (X.isLevelLink_sectLink (hdom i 0))
      (X.isLevelLink_sectLink (hdom i 1)) (d i) := fun i => A.segMap_zero_one _ _ _ _ _ (d i)
  have := hR1 a' l' ha' hs' e'
  simp only [St, Sτ, hsweep, hT1] at this
  exact this

/-- **Values are invariant in families.**  For classes moved along paths `α i` in the caps, the
value at the end of a rested path of parameters is the sweep at `τ` of the value at the
beginning. -/
theorem value_invariant [Fintype ι] {c : ℝ → P} (hc : ContDiff ℝ ∞ c)
    (hrest : ∃ ε > 0, (∀ u < ε, c u = c 0) ∧ ∀ u > 1 - ε, c u = c 1) {τ : ℝ}
    (hτ : ∀ u, X.IsLevel ∅ (c u, τ)) {α : ι → ℝ → ℝ}
    (hα : ∀ i, (X.sect i).IsTransversal fun u => (c u, α i u))
    (hdom : ∀ i u, (c u, α i u) ∈ (X.sect i).dom) {r : ι → ℕ} (hr : Function.Injective r)
    {m : ℤ} (e : ∑ i, d i = m) (v : ∀ i, A.space (X.sectLink (hdom i 0)) (d i)) :
    CappedSystem.sweep X A hc hrest hτ m (CappedSystem.value X B (fun i => hdom i 0) (hτ 0) r e v) =
      CappedSystem.value X B (fun i => hdom i 1) (hτ 1) r e (fun i => A.pathMap (hα i)
        (X.isLevelLink_sectLink (hdom i 0)) (X.isLevelLink_sectLink (hdom i 1)) (d i) (v i)) := by
  obtain ⟨t, htτ, ht⟩ := X.exists_level_below hc.continuous hrest τ
  obtain ⟨a₀, l₀, hs₀, ha₀⟩ := X.exists_isSchedule (hτ 0) Finset.univ (ht 0).1 htτ
  obtain ⟨a₁, l₁, hs₁, ha₁⟩ := X.exists_isSchedule (hτ 1) Finset.univ (ht 1).1 htτ
  have run₀ : X.IsRun (c 0) τ a₀ t l₀ := ⟨hs₀, (ht 0).2⟩
  have run₁ : X.IsRun (c 1) τ a₁ t l₁ := ⟨hs₁, (ht 1).2⟩
  rw [CappedSystem.value_eq X B (fun i => hdom i 0) (hτ 0) hr e ha₀ run₀,
    CappedSystem.value_eq X B (fun i => hdom i 1) (hτ 1) hr e ha₁ run₁]
  have key := LinearMap.congr_fun (CappedSystem.fold_invariant X B hc hrest htτ (fun u => (ht u).1)
      hτ hα hdom v
    hr ha₀ ha₁ hs₀ hs₁ (sum_run d hs₀.nodup hs₀.toFinset_eq.2 e)
    (sum_run d hs₁.nodup hs₁.toFinset_eq.2 e)) (B.one _ run₀.link_fst_eq_zero)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at key
  have h1 : (CappedSystem.sweep X) A hc hrest (fun u => (ht u).1) 0 (B.one _ run₀.link_fst_eq_zero)
      =
      B.one _ run₁.link_fst_eq_zero :=
    B.pathMap_one _ (fun u x => (ht u).2 t le_rfl x) _ _ _ _
  rw [h1] at key
  exact key.symm

end KhovanovStudies.RingMachine.CappedSystem

end
