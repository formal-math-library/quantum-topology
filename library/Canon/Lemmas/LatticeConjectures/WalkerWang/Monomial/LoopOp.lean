import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.CurveColumns
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.EndWeight
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.LoopWalk
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.GaugeShift

/-!
# The string operators on lifted labels

For a pointed theory the operator that lays a string along a plaquette moves one configuration to
one configuration: on lifted labels that balance it adds the flow of the string, with the phase
of the walk of its end times the ratio of the gauge weights after and before.

## Main results

* `LatticeConjectures.PointedLift.flow_labelsAfter_of_isWalk`: what a walk keeps on an edge that
  it does not cross.
* `LatticeConjectures.PointedLift.loopOp_single`: the image of a configuration with lifted labels.
-/

namespace LatticeConjectures.PointedLift

open FusionTheory CombinatorialMapB

universe u

section Walk

variable {A : Type*} [AddCommGroup A] {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {dir : E → D} (s : A) {e₀ : E} {S : E → Prop}

/-- On an edge that is neither open to crossing nor the first one a walk keeps the flow out of
each dart, less that of the end when it is there. -/
theorem flow_labelsAfter_of_isWalk {q q' : D × Bool} {l : List (LoopStep D)}
    (h : IsWalk Γ dir e₀ S q l q') {d : D} (hS : ¬ S (Γ.edge d)) (he : Γ.edge d ≠ e₀) :
    ∀ ℓ : D → A, flow Γ dir d (labelsAfter Γ dir s l ℓ d) - (if q'.1 = d then s else 0) =
      flow Γ dir d (ℓ d) - (if q.1 = d then s else 0) := by
  induction h with
  | nil q => exact fun ℓ => rfl
  | @slide d' l q _ ih =>
    intro ℓ
    rw [labelsAfter, ih, flow_slideLabels, if_congr (eq_comm (a := d) (b := d')) rfl rfl,
      if_congr (eq_comm (a := d) (b := Γ.rot d')) rfl rfl]
    abel
  | swing _ ih => exact ih
  | turn _ ih => exact ih
  | @middle d' l q _ hd' _ ih =>
    intro ℓ
    have h1 : d' ≠ d := fun e => hS (e ▸ hd')
    have h2 : Γ.flip d' ≠ d := fun e => hS (by rwa [← e, Γ.edge_flip_apply])
    rw [ih ℓ, if_neg h1, if_neg h2]
  | @pass d' above l q hd' _ ih =>
    intro ℓ
    have h1 : d' ≠ d := fun e => he (e ▸ hd')
    have h2 : Γ.flip d' ≠ d := fun e => he (by rwa [← e, Γ.edge_flip_apply])
    rw [labelsAfter, ih ℓ, if_neg h1, if_neg h2]

/-- A walk changes the labels at the vertices of its slides alone. -/
theorem labelsAfter_of_vert_ne {v : V} :
    ∀ (l : List (LoopStep D)), (∀ d, Sum.inl (Sum.inl d) ∈ l → Γ.vert d ≠ v) →
      ∀ (ℓ : D → A) (d' : D), Γ.vert d' = v → labelsAfter Γ dir s l ℓ d' = ℓ d'
  | [], _, _, _, _ => rfl
  | Sum.inl (Sum.inl d) :: l, h, ℓ, d', hd' => by
    rw [labelsAfter, labelsAfter_of_vert_ne l (fun x hx => h x (List.mem_cons_of_mem _ hx))
        _ d' hd',
      slideLabels_of_vert_ne Γ dir s (fun e => h d List.mem_cons_self (e.symm.trans hd'))]
  | Sum.inl (Sum.inr _) :: l, h, ℓ, d', hd' =>
    labelsAfter_of_vert_ne l (fun x hx => h x (List.mem_cons_of_mem _ hx)) ℓ d' hd'
  | Sum.inr _ :: l, h, ℓ, d', hd' =>
    labelsAfter_of_vert_ne l (fun x hx => h x (List.mem_cons_of_mem _ hx)) ℓ d' hd'

/-- Labels that fit an end back on its first edge agree at the two darts of each edge. -/
theorem apply_eq_apply_dir_of_fitsAt [DecidableEq E] (hb : Γ.IsBranching dir) {ℓ : D → A}
    {q : D × Bool} (h : FitsAt Γ dir s e₀ ℓ q) (hq : Γ.edge q.1 = e₀) (d : D) :
    ℓ d = ℓ (dir (Γ.edge d)) := by
  have h := h d
  rw [hq, sub_self] at h
  by_cases hd : dir (Γ.edge d) = d
  · exact congrArg ℓ hd.symm
  · have hd' : dir (Γ.edge d) = Γ.flip d := IsBranching.dir_edge_eq_flip hb hd
    simp only [edgeDefect, flow, Γ.edge_flip_apply, if_neg hd, if_pos hd', neg_add_eq_zero] at h
    exact h.trans (congrArg ℓ hd'.symm)

end Walk

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)
  {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type*}
  (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir})

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Labels without outflow, changed near some vertices so as to balance there, have none. -/
theorem outflow_eq_zero_of_eq_off {r : V → D} (hr : ∀ v, Γ.vert (r v) = v)
    (hroot : ∀ v, Γ.IsRoot b.1 (r v)) (hΓ : Γ.IsTrivalent) (S : Finset V) {lam lam' : E → A}
    (h : outflow Γ b.1 lam = 0)
    (hS : ∀ v ∈ S, IsBalancedAt Γ b.1 (fun d => lam' (Γ.edge d)) (r v))
    (hoff : ∀ v ∉ S, ∀ d, Γ.vert d = v → lam' (Γ.edge d) = lam (Γ.edge d)) :
    outflow Γ b.1 lam' = 0 := by
  funext v
  rw [← hr v]
  refine (isBalancedAt_iff hΓ lam' (hroot v)).1 ?_
  by_cases hv : v ∈ S
  · exact hS v hv
  · have h' : IsBalancedAt Γ b.1 (fun d => lam (Γ.edge d)) (r v) :=
      (isBalancedAt_iff hΓ lam (hroot v)).2 (congrFun h _)
    simp only [IsBalancedAt] at h' ⊢
    rwa [hoff v hv _ (hr v), hoff v hv _ ((vert_firstLeg Γ b.1 _).trans (hr v)),
      hoff v hv _ ((vert_secondLeg Γ b.1 _).trans (hr v))]

omit [Fintype E] [DecidableEq E] in
/-- Where labels agree off some vertices, the ratio of the weights at these is that of all. -/
theorem prod_vertexWeight_div_eq {r : V → D} (hr : ∀ v, Γ.vert (r v) = v) (S : Finset V)
    {ℓ ℓ' : D → A} (h : ∀ v ∉ S, ∀ d, Γ.vert d = v → ℓ' d = ℓ d) :
    (∏ i : S, K.vertexWeight Γ b.1 ℓ' (r i)) / (∏ i : S, K.vertexWeight Γ b.1 ℓ (r i)) =
      (∏ v, K.vertexWeight Γ b.1 ℓ' (r v)) / ∏ v, K.vertexWeight Γ b.1 ℓ (r v) := by
  have hrest : ∏ v ∈ Sᶜ, K.vertexWeight Γ b.1 ℓ' (r v) =
      ∏ v ∈ Sᶜ, K.vertexWeight Γ b.1 ℓ (r v) :=
    Finset.prod_congr rfl fun v hv => by
      have hv' := Finset.mem_compl.1 hv
      simp only [vertexWeight, h v hv' _ ((vert_firstLeg Γ b.1 _).trans (hr v)),
        h v hv' _ ((vert_secondLeg Γ b.1 _).trans (hr v))]
  have hg : ∀ ℓ : D → A, (∏ i : S, K.vertexWeight Γ b.1 ℓ (r i)) *
      ∏ v ∈ Sᶜ, K.vertexWeight Γ b.1 ℓ (r v) = ∏ v, K.vertexWeight Γ b.1 ℓ (r v) := fun ℓ => by
    rw [Finset.univ_eq_attach, Finset.prod_attach S fun v => K.vertexWeight Γ b.1 ℓ (r v),
      Finset.prod_mul_prod_compl]
  rw [← hg, ← hg, hrest, mul_div_mul_right_eq_div]

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The walk along a curve keeps the labels along the branching off the edges of the curve. -/
theorem labelsAfter_loopSteps_of_not_runsAlong (p : P) (s : A) (ℓ : D → A) {e : E}
    (he : ¬RunsAlong L p e) :
    labelsAfter Γ b.1 s (L.loopSteps b p) ℓ (b.1 e) = ℓ (b.1 e) := by
  have hS : ¬RunsAlong L p (Γ.edge (b.1 e)) := by rwa [b.2.1 e]
  have hne : Γ.edge (b.1 e) ≠ Γ.edge (L.start p).1 := fun h =>
    hS ⟨L.start p, List.mem_iterate.2 ⟨0, Function.minimalPeriod_pos_of_mem_periodicPts
      (L.isCurveFamily.next_injective.mem_periodicPts _), rfl⟩, L.start_mid p, h.symm⟩
  have h1 : (L.start p).1 ≠ b.1 e := fun h => hne (h ▸ rfl)
  have h2 : Γ.flip (L.start p).1 ≠ b.1 e := fun h => hne (h ▸ Γ.edge_flip_apply _)
  have h := flow_labelsAfter_of_isWalk s (isWalk_loopSteps L b p) hS hne ℓ
  simp only [if_neg h1, if_neg h2, sub_zero, flow, if_pos (congrArg b.1 (b.2.1 e))] at h
  exact h

omit [Fintype D] [DecidableEq D] in
include K in
/-- Cuts with labels over the same label give the same state. -/
theorem state_cutAfter_congr (o : Bool) (s : A) {n n' : A} (h : K.proj n = K.proj n') :
    K.state s (cutAfter o s n) = K.state s (cutAfter o s n') := by
  refine K.eq_state_of_labels rfl ?_
  change K.proj (cutAfter o s n) = K.proj _
  cases o
  · exact (congrArg K.proj (sub_eq_add_neg n s)).trans
      ((K.proj_add_congr h rfl).trans (congrArg K.proj (sub_eq_add_neg _ s).symm))
  · exact h

omit [Fintype V] [Fintype E] [DecidableEq E] in
include K in
/-- A configuration is given by its states at the vertices of a curve and its labels off it. -/
theorem config_eq_of_isStateAt {r : V → D} (hr : ∀ v, Γ.vert (r v) = v)
    (hroot : ∀ v, Γ.IsRoot b.1 (r v)) {p : P} {X : L.plaquetteVertices p → Σ a b c, T.V a b c}
    {c c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ∀ w, T.IsStateAt Γ b.1 c (r w.1) (X w))
    (hc' : ∀ w, T.IsStateAt Γ b.1 c' (r w.1) (X w))
    (hoff : ∀ e, ¬RunsAlong L p e → T.dartLabel Γ c (b.1 e) = T.dartLabel Γ c' (b.1 e)) :
    c = c' := by
  refine (K.config_eq_iff b.2 c c').2 fun e => ?_
  by_cases he : RunsAlong L p e
  · obtain ⟨x, hx, -, rfl⟩ := he
    set w : L.plaquetteVertices p :=
      ⟨Γ.vert x.1, List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)⟩
    have e1 := (isStateAt_iff_localConfig_eq b.2 L.trivalent (hroot w.1) c _).1 (hc w)
    have e2 := (isStateAt_iff_localConfig_eq b.2 L.trivalent (hroot w.1) c' _).1 (hc' w)
    exact congrFun (congrArg (·.1) (e1.trans e2.symm)) ⟨x.1, (hr w.1).symm⟩
  · exact hoff e he

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The state of a configuration with balanced lifted labels at a root. -/
theorem isStateAt_iff_of_outflow_eq_zero (hΓ : Γ.IsTrivalent) {r : V → D}
    (hroot : ∀ v, Γ.IsRoot b.1 (r v)) {c : (x : E ⊕ V) → T.SiteBasis Γ x} {lam : E → A}
    (hc : ∀ e, T.dartLabel Γ c (b.1 e) = K.proj (lam e)) (hlam : outflow Γ b.1 lam = 0) (v : V)
    (X : Σ a b c, T.V a b c) :
    T.IsStateAt Γ b.1 c (r v) X ↔ X = K.vertexState Γ b.1 (fun d => lam (Γ.edge d)) (r v) :=
  K.isStateAt_iff b.2 hc (hroot v)
    (congrArg K.proj ((isBalancedAt_iff hΓ lam (hroot v)).2 (congrFun hlam _))) X

omit [Fintype V] [DecidableEq E] [Fintype E] in
/-- States at all roots of some vertices are states at the chosen ones, and those of a
configuration with balanced lifted labels are determined. -/
theorem forall_isStateAt_iff (hΓ : Γ.IsTrivalent) {r : V → D} (hr : ∀ v, Γ.vert (r v) = v)
    (hroot : ∀ v, Γ.IsRoot b.1 (r v)) {S : Finset V} {c c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    {lam : E → A} (hc : ∀ e, T.dartLabel Γ c (b.1 e) = K.proj (lam e))
    (hlam : outflow Γ b.1 lam = 0) (X X' : S → Σ a b c, T.V a b c) :
    (∀ (w : S) (x : D), Γ.vert x = w → Γ.IsRoot b.1 x →
        T.IsStateAt Γ b.1 c' x (X' w) ∧ T.IsStateAt Γ b.1 c x (X w)) ↔
      (∀ w : S, T.IsStateAt Γ b.1 c' (r w) (X' w)) ∧
        X = fun w : S => K.vertexState Γ b.1 (fun d => lam (Γ.edge d)) (r w) := by
  refine ⟨fun h => ⟨fun w => (h w _ (hr _) (hroot _)).1, funext fun w =>
    (K.isStateAt_iff_of_outflow_eq_zero b hΓ hroot hc hlam w.1 _).1
      (h w _ (hr _) (hroot _)).2⟩, ?_⟩
  rintro ⟨h, rfl⟩ w x hx hxr
  obtain rfl := IsBranching.isRoot_unique b.2 hΓ (hx.trans (hr w.1).symm) hxr (hroot w.1)
  exact ⟨h w, (K.isStateAt_iff_of_outflow_eq_zero b hΓ hroot hc hlam w.1 _).2 rfl⟩

omit [Fintype E] in
-- the states and pairs of junctions need a larger search for instances
set_option synthInstance.maxSize 1024 in
/-- The walk of the end of a string takes balanced lifted labels to balanced ones that agree at
the two darts of each edge; the product of its steps takes their states to those after, times the
phase of the walk and the ratio of the gauge weights. -/
theorem exists_isColumn_loopSteps {r : V → D} (hr : ∀ v, Γ.vert (r v) = v)
    (hroot : ∀ v, Γ.IsRoot b.1 (r v)) (p : P) (s : A) {lam : E → A}
    (hlam : outflow Γ b.1 lam = 0) :
    let o := decide (b.1 (Γ.edge (L.start p).1) = (L.start p).1)
    let ℓ₀ : D → A := fun d => lam (Γ.edge d)
    let old := K.state s (cutBefore o s (lam (Γ.edge (L.start p).1)))
    ∃ lam₁ : E → A, outflow Γ b.1 lam₁ = 0 ∧
      (∀ d, labelsAfter Γ b.1 s (L.loopSteps b p) ℓ₀ d = lam₁ (Γ.edge d)) ∧
      let new := K.state s (cutAfter o s (lam₁ (Γ.edge (L.start p).1)))
      IsColumn ((L.loopSteps b p).map (L.stepMatrix T B b p (K.proj s))).reverse.prod
        (fun w : L.plaquetteVertices p => K.vertexState Γ b.1 ℓ₀ (r w.1), old, old)
        (fun w : L.plaquetteVertices p =>
          K.vertexState Γ b.1 (fun d => lam₁ (Γ.edge d)) (r w.1), new, new)
        ((K.walkPhase Γ b.1 s (L.loopSteps b p) ℓ₀ *
          (K.gaugeWeight Γ b.1 r lam₁ / K.gaugeWeight Γ b.1 r lam) : Circle) : ℂ) := by
  intros
  have hΓ := L.trivalent
  set e₀ := Γ.edge (L.start p).1 with he₀def
  set d₀ := (L.start p).1 with hd₀def
  set ℓ₀ : D → A := fun d => lam (Γ.edge d) with hℓ₀
  set steps := L.loopSteps b p
  set ℓ₁ := labelsAfter Γ b.1 s steps ℓ₀ with hℓ₁
  set root : L.plaquetteVertices p → D := fun w => r w.1
  have hroot' : ∀ i, Γ.vert (root i) = i.1 ∧ Γ.IsRoot b.1 (root i) :=
    fun i => ⟨hr _, hroot _⟩
  have he₀ : Γ.edge (b.1 e₀) = e₀ := b.2.1 e₀
  have hwalk := isWalk_loopSteps L b p
  have hbal₀ : ∀ v, IsBalancedAt Γ b.1 ℓ₀ (r v) := fun v =>
    (isBalancedAt_iff hΓ lam (hroot v)).2 (congrFun hlam _)
  have hfit₀ : FitsCurve b s L p root e₀ ℓ₀ (d₀, leftSide Γ b.1 d₀) := by
    refine ⟨fun d => ?_, fun i => hbal₀ i.1⟩
    simp only [edgeDefect, hℓ₀, flow_flip Γ b.2, Γ.edge_flip_apply, add_neg_cancel]
    exact (sub_self _).symm
  obtain ⟨⟨hfit₁, hbal₁⟩, hcol⟩ := K.isColumn_stepMatrix_walk hΓ hroot' hwalk
    (fun d hd => vert_slide_loopSteps L b hd) hfit₀ he₀
  -- the labels after the walk are those of a chain
  set lam₁ : E → A := fun e => ℓ₁ (b.1 e)
  have hchain : ∀ d, ℓ₁ d = lam₁ (Γ.edge d) :=
    apply_eq_apply_dir_of_fitsAt s b.2 hfit₁ (Γ.edge_flip_apply d₀)
  have hchain' : ℓ₁ = fun d => lam₁ (Γ.edge d) := funext hchain
  have hoff : ∀ v ∉ L.plaquetteVertices p, ∀ d, Γ.vert d = v → ℓ₁ d = ℓ₀ d := fun v hv d hd =>
    labelsAfter_of_vert_ne s steps
      (fun x hx e => hv (by rw [← e]; exact vert_slide_loopSteps L b hx)) ℓ₀ d hd
  have hlam₁ : outflow Γ b.1 lam₁ = 0 :=
    outflow_eq_zero_of_eq_off b hr hroot hΓ _ hlam
      (fun v hv => hchain' ▸ hbal₁ ⟨v, hv⟩)
      fun v hv d hd => (hchain d).symm.trans (hoff v hv d hd)
  refine ⟨lam₁, hlam₁, hchain, ?_⟩
  have hflip₀ : Γ.edge (Γ.flip d₀) = e₀ := Γ.edge_flip_apply d₀
  obtain ⟨hi₀, hw₀⟩ := K.walkIndex_waiting b s L p root rfl hfit₀.1
  obtain ⟨hi₁, hw₁⟩ := K.walkIndex_waiting b s L p root hflip₀ hfit₁
  rw [hi₀, hi₁, hw₀, hw₁, waitingArm_start] at hcol
  have hdir : b.1 e₀ = d₀ ∨ b.1 e₀ = Γ.flip d₀ :=
    ((Γ.edge_eq_iff d₀ (b.1 e₀)).1 he₀.symm)
  rw [waitingArm_end b.1 (leftSide Γ b.1 (Γ.flip d₀)) (Γ.flip_ne d₀) hdir] at hcol
  -- the ratio of the weights is that of the gauge weights
  have hw : (∏ i, K.vertexWeight Γ b.1 ℓ₁ (root i)) / (∏ i, K.vertexWeight Γ b.1 ℓ₀ (root i)) =
      K.gaugeWeight Γ b.1 r lam₁ / K.gaugeWeight Γ b.1 r lam := by
    rw [gaugeWeight, gaugeWeight, ← hchain', ← hℓ₀]
    exact K.prod_vertexWeight_div_eq b hr _ hoff
  rw [hw] at hcol
  have hold : ℓ₀ (b.1 e₀) = lam e₀ := congrArg lam he₀
  simp only [← hd₀def, ← he₀def, hold] at hcol
  rw [← hchain']
  exact hcol

/-- **A string operator on a configuration with lifted labels.** It moves the configuration with
balanced lifted labels to the one whose labels are those after the walk of the end, which agree
at the two darts of each edge and balance; its entry is the phase of the walk times the ratio of
the gauge weights. -/
theorem loopOp_single {r : V → D} (hr : ∀ v, Γ.vert (r v) = v)
    (hroot : ∀ v, Γ.IsRoot b.1 (r v)) (p : P) (s : A) {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {lam : E → A} (hc : ∀ e, T.dartLabel Γ c (b.1 e) = K.proj (lam e))
    (hlam : outflow Γ b.1 lam = 0) :
    ∃ c₁ : (x : E ⊕ V) → T.SiteBasis Γ x, ∃ lam₁ : E → A,
      (∀ e, T.dartLabel Γ c₁ (b.1 e) = K.proj (lam₁ e)) ∧ outflow Γ b.1 lam₁ = 0 ∧
      (∀ d, labelsAfter Γ b.1 s (L.loopSteps b p) (fun d => lam (Γ.edge d)) d =
        lam₁ (Γ.edge d)) ∧
      L.loopOp T B b p (K.proj s) (EuclideanSpace.single c 1) =
        ((K.walkPhase Γ b.1 s (L.loopSteps b p) (fun d => lam (Γ.edge d)) *
          (K.gaugeWeight Γ b.1 r lam₁ / K.gaugeWeight Γ b.1 r lam) : Circle) : ℂ) •
            EuclideanSpace.single c₁ 1 := by
  have hΓ := L.trivalent
  set e₀ := Γ.edge (L.start p).1 with he₀def
  set d₀ := (L.start p).1 with hd₀def
  set ℓ₀ : D → A := fun d => lam (Γ.edge d)
  set root : L.plaquetteVertices p → D := fun w => r w.1
  set steps := L.loopSteps b p
  obtain ⟨lam₁, hlam₁, hchain, hcol⟩ := K.exists_isColumn_loopSteps L b hr hroot p s hlam
  obtain ⟨c₁, hc₁⟩ := K.exists_dartLabel_eq (Γ := Γ) b.2 lam₁
  refine ⟨c₁, lam₁, hc₁, hlam₁, hchain, ?_⟩
  -- the states at the vertices of the curve
  have hstate := fun c' μ => K.isStateAt_iff_of_outflow_eq_zero b hΓ hroot (c := c') (lam := μ)
  set X₀ : L.plaquetteVertices p → Σ a b c, T.V a b c :=
    fun i => K.vertexState Γ b.1 ℓ₀ (root i)
  set X₁ : L.plaquetteVertices p → Σ a b c, T.V a b c :=
    fun i => K.vertexState Γ b.1 (fun d => lam₁ (Γ.edge d)) (root i)
  have hkeep : ∀ e, ¬RunsAlong L p e → lam₁ e = lam e := fun e he =>
    ((congrArg lam₁ (b.2.1 e)).symm.trans (hchain _).symm).trans
      ((labelsAfter_loopSteps_of_not_runsAlong L b p s ℓ₀ he).trans (congrArg lam (b.2.1 e)))
  refine PiLp.ext fun c' => ?_
  rw [PlaquetteCurves.loopOp, EuclideanSpace.single, EuclideanSpace.single, ← PiLp.toLp_single,
    ← PiLp.toLp_single, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, Matrix.of_apply, PiLp.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, ← hd₀def, ← he₀def]
  have hX : ∀ X X' : L.plaquetteVertices p → Σ a b c, T.V a b c,
      (∀ (w : L.plaquetteVertices p) (x : D), Γ.vert x = w → Γ.IsRoot b.1 x →
          T.IsStateAt Γ b.1 c' x (X' w) ∧ T.IsStateAt Γ b.1 c x (X w)) ↔
        (∀ w, T.IsStateAt Γ b.1 c' (root w) (X' w)) ∧ X = X₀ :=
    K.forall_isStateAt_iff b hΓ hr hroot hc hlam
  obtain ⟨new, hnew⟩ := K.proj_surjective (T.dartLabel Γ c' (b.1 e₀))
  have hcollapse : ∀ (Q : Prop) [Decidable Q]
      (g : (L.plaquetteVertices p → Σ a b c, T.V a b c) → ℂ),
      ∑ X, (if Q ∧ X = X₀ then g X else 0) = if Q then g X₀ else 0 := fun Q _ g => by
    split_ifs with h <;> simp [h]
  simp only [hX, hcollapse, ← hnew, hc e₀]
  have hval : ∀ X' : L.plaquetteVertices p → Σ a b c, T.V a b c,
      ∑ ψ, ∑ ψ', PlaquetteCurves.endWeight T (K.proj s) (K.proj (lam e₀)) (K.proj new)
          (decide (b.1 e₀ = d₀)) ψ ψ' *
        L.transferMatrix T B b p (K.proj s) (X', (ψ', ψ')) (X₀, (ψ, ψ)) =
      if X' = X₁ ∧ K.state s (cutAfter (decide (b.1 e₀ = d₀)) s new) =
          K.state s (cutAfter (decide (b.1 e₀ = d₀)) s (lam₁ e₀)) then
        ((K.walkPhase Γ b.1 s steps ℓ₀ *
          (K.gaugeWeight Γ b.1 r lam₁ / K.gaugeWeight Γ b.1 r lam) : Circle) : ℂ)
      else 0 := fun X' =>
    K.sum_endWeight_mul_of_isColumn (decide (b.1 e₀ = d₀)) s (lam e₀) new hcol X'
  simp only [hval, ← ite_and]
  by_cases hcc : c' = c₁
  · subst hcc
    have hn : K.proj new = K.proj (lam₁ e₀) := hnew.trans (hc₁ e₀)
    have hcut := K.state_cutAfter_congr (decide (b.1 e₀ = d₀)) s hn
    have hagree : (∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
          T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
        ∀ v, v ∉ L.plaquetteVertices p → c' (Sum.inr v) = c (Sum.inr v) := by
      refine ⟨fun e he => ?_, fun v _ =>
        (K.site_vertex_eq_none c' v).trans (K.site_vertex_eq_none c v).symm⟩
      rw [hc₁, hc, hkeep e fun ⟨x, hx, hx0, hxe⟩ => he x hx hx0 hxe]
    rw [if_pos hagree, if_pos rfl, Finset.sum_eq_single X₁]
    · rw [if_pos ⟨fun w => (hstate c' lam₁ hc₁ hlam₁ w.1 _).2 rfl,
        rfl, hcut⟩]
    · exact fun X' _ hne => if_neg fun h => hne h.2.1
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [if_neg hcc]
    split_ifs with hagree
    swap
    · rfl
    refine Finset.sum_eq_zero fun X' _ => if_neg ?_
    rintro ⟨hs, rfl, -⟩
    refine hcc (K.config_eq_of_isStateAt L b hr hroot hs (fun w =>
      (hstate c₁ lam₁ hc₁ hlam₁ w.1 (X₁ w)).2 rfl) fun e he => ?_)
    rw [hagree.1 e fun x hx hx0 hxe => he ⟨x, hx, hx0, hxe⟩, hc, hc₁, hkeep e he]

end LatticeConjectures.PointedLift
