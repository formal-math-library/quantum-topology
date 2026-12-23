import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig
import Canon.Lemmas.HigherFusion.WalkerWang.Double.Graph
import Canon.Lemmas.LatticeConjectures.Basic

/-!
# Configurations on the doubled graph

A configuration `c` that agrees with a fixed one `c₀` away from the inner edges and outside `U`
gives one on the doubled graph: its own labels in the copy of the graph, the dual labels of `c₀`
in the mirror, the vacuum at the vertices outside `U`. If `c₀` is admissible at `U`, its own image
is admissible at every vertex.

## Main definitions

* `HigherFusion.WalkerWang.AgreesAway`: agreement away from the inner edges and outside `U`.
* `HigherFusion.WalkerWang.liftConfig`: the configuration on the doubled graph.

## Main results

* `HigherFusion.WalkerWang.isStateAt_liftConfig_iff`: the states in the copy are the old ones.
* `HigherFusion.WalkerWang.isAdmissibleAt_liftConfig`: admissibility at every vertex.
* `HigherFusion.WalkerWang.liftConfig_injective`.
-/

open CombinatorialMapB FusionTheory

namespace HigherFusion.WalkerWang

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [DecidableEq V] {Γ : CombinatorialMapB D V E F} {T : FusionTheory M}

omit [DecidableEq D] [DecidableEq V] in
/-- A configuration is given by the labels of the darts and the states of the vertices. -/
theorem config_ext {c c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hd : ∀ d, T.dartLabel Γ c d = T.dartLabel Γ c' d)
    (hv : ∀ v, c (Sum.inr v) = c' (Sum.inr v)) : c = c' := by
  funext x
  rcases x with e | v
  · refine Subtype.ext (funext fun ⟨d, he⟩ => ?_)
    subst he
    exact hd d
  · exact hv v

variable (b : {dir : E → D // Γ.IsBranching dir}) (U : Finset V)

/-- Two configurations agree away from the inner edges and outside `U`. -/
def AgreesAway (c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x) : Prop :=
  (∀ d, ¬ Inner b U (Γ.edge d) → T.dartLabel Γ c d = T.dartLabel Γ c₀ d) ∧
    ∀ v, v ∉ U → c (Sum.inr v) = c₀ (Sum.inr v)

/-- The label that a dart keeps: that of `c₀` at `U` and the vacuum outside. -/
def fixedLabel (c₀ : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) : M :=
  if Γ.vert d ∈ U then T.dartLabel Γ c₀ d else T.one

/-- The labels of the darts of the doubled graph. -/
def liftLabel (c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x) : D × Bool → M
  | (d, false) => if Inner b U (Γ.edge d) then T.dartLabel Γ c d else fixedLabel U c₀ d
  | (d, true) => T.dual (fixedLabel U c₀ d)

variable {b U}

omit [DecidableEq D] in
/-- The labels of the two darts of an edge are dual. -/
theorem liftLabel_flip (c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x) (x : D × Bool) :
    liftLabel b U c₀ c (doubleFlip b U x) = T.dual (liftLabel b U c₀ c x) := by
  obtain ⟨d, s⟩ := x
  rw [doubleFlip_apply]
  by_cases h : Inner b U (Γ.edge d)
  · obtain ⟨h1, h2⟩ := (inner_edge_iff d).1 h
    cases s <;>
      simp [liftLabel, fixedLabel, h, h1, h2, edge_flip_apply, dartLabel_flip, T.dual_dual]
  · cases s <;> simp [liftLabel, h, T.dual_dual]

variable (b U)

/-- The configuration on the doubled graph. -/
def liftConfig (hΓ : Γ.IsTrivalent) (c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (x : (E × Bool) ⊕ (V × Bool)) → T.SiteBasis (doubled b U hΓ) x
  | Sum.inl _ => ⟨fun d => liftLabel b U c₀ c d.1, fun d => liftLabel_flip c₀ c d.1⟩
  | Sum.inr (v, s) => if v ∈ U then (if s then c₀ (Sum.inr v) else c (Sum.inr v)) else none

variable {b U} (hΓ : Γ.IsTrivalent)

/-- The label of a dart in the doubled graph. -/
theorem dartLabel_liftConfig (c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x) (x : D × Bool) :
    T.dartLabel (doubled b U hΓ) (liftConfig b U hΓ c₀ c) x = liftLabel b U c₀ c x :=
  rfl

omit [DecidableEq D] in
/-- At `U` the copy shows the labels of the configuration. -/
theorem AgreesAway.liftLabel_front {c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : AgreesAway b U c₀ c) {d : D} (hd : Γ.vert d ∈ U) :
    liftLabel b U c₀ c (d, false) = T.dartLabel Γ c d := by
  by_cases h : Inner b U (Γ.edge d)
  · simp [liftLabel, h]
  · simp [liftLabel, h, fixedLabel, hd, hc.1 d h]

/-- The configurations that agree with `c₀` away from `U` go to different configurations. -/
theorem liftConfig_injective {c₀ c c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : AgreesAway b U c₀ c) (hc' : AgreesAway b U c₀ c')
    (h : liftConfig b U hΓ c₀ c = liftConfig b U hΓ c₀ c') : c = c' := by
  refine config_ext (fun d => ?_) fun v => ?_
  · by_cases hi : Inner b U (Γ.edge d)
    · have := congrArg (fun c => T.dartLabel (doubled b U hΓ) c (d, false)) h
      simpa [dartLabel_liftConfig, liftLabel, hi] using this
    · rw [hc.1 d hi, hc'.1 d hi]
  · by_cases hv : v ∈ U
    · have := congrFun h (Sum.inr (v, false))
      simp only [liftConfig, hv, Bool.false_eq_true] at this
      exact this
    · rw [hc.2 v hv, hc'.2 v hv]

/-- A state in the copy of a vertex in `U` is an old state. -/
theorem isStateAt_liftConfig_iff {c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : AgreesAway b U c₀ c) {r : D} (hr : Γ.vert r ∈ U) (x : Σ a b c, T.V a b c) :
    T.IsStateAt (doubled b U hΓ) (doubledBranching b U hΓ).1
        (liftConfig b U hΓ c₀ c) (r, false) x ↔
      T.IsStateAt Γ b.1 c r x := by
  have hl : ∀ d, Γ.vert d = Γ.vert r →
      T.dartLabel (doubled b U hΓ) (liftConfig b U hΓ c₀ c) (d, false) = T.dartLabel Γ c d :=
    fun d hd => hc.liftLabel_front (hd ▸ hr)
  have h1 := vert_rot_apply Γ r
  have h2 := (vert_rot_apply Γ (Γ.rot r)).trans h1
  have ho : (doubledBranching b U hΓ).1 ((doubled b U hΓ).edge (r, false)) = (r, false) ↔
      b.1 (Γ.edge r) = r :=
    (doubleDir_doubleEdge_eq_iff r false).trans (by simp [Xor])
  have hs : T.stateLabels (doubled b U hΓ) (doubledBranching b U hΓ).1
      (liftConfig b U hΓ c₀ c) (r, false) = T.stateLabels Γ b.1 c r := by
    simp only [stateLabels, doubled_isRoot_iff, ho,
      show (doubled b U hΓ).rot (r, false) = (Γ.rot r, false) from rfl,
      show (doubled b U hΓ).rot (Γ.rot r, false) = (Γ.rot (Γ.rot r), false) from rfl,
      hl r rfl, hl _ h1, hl _ h2]
  have hv : liftConfig b U hΓ c₀ c (Sum.inr ((doubled b U hΓ).vert (r, false))) =
      c (Sum.inr (Γ.vert r)) := (if_pos hr).trans (if_neg Bool.false_ne_true)
  refine and_congr (Eq.congr_right hs) ?_
  rw [hv]

/-- The mirror of a root of a vertex in `U` has the state of the root in `c₀`. -/
theorem isStateAt_liftConfig_mirror {c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x} {r : D}
    (hr : Γ.vert r ∈ U) (hroot : Γ.IsRoot b.1 r) {x : Σ a b c, T.V a b c}
    (hx : T.IsStateAt Γ b.1 c₀ r x) :
    T.IsStateAt (doubled b U hΓ) (doubledBranching b U hΓ).1
      (liftConfig b U hΓ c₀ c) (r, true) x := by
  have hl : ∀ d, Γ.vert d = Γ.vert r →
      T.dartLabel (doubled b U hΓ) (liftConfig b U hΓ c₀ c) (d, true) =
        T.dual (T.dartLabel Γ c₀ d) :=
    fun d hd => congrArg T.dual (if_pos (hd ▸ hr))
  have h1 := vert_rot_apply Γ r
  have h2 := (vert_rot_apply Γ (Γ.rot r)).trans h1
  have e1 : Γ.rot.symm r = Γ.rot (Γ.rot r) := by rw [Equiv.symm_apply_eq, hΓ.rot_rot_rot]
  have e2 : Γ.rot.symm (Γ.rot (Γ.rot r)) = Γ.rot r := Equiv.symm_apply_apply _ _
  have ho : (doubledBranching b U hΓ).1 ((doubled b U hΓ).edge (r, true)) = (r, true) ↔
      b.1 (Γ.edge r) ≠ r :=
    (doubleDir_doubleEdge_eq_iff r true).trans (by simp [Xor])
  have hs : T.stateLabels (doubled b U hΓ) (doubledBranching b U hΓ).1
      (liftConfig b U hΓ c₀ c) (r, true) = T.stateLabels Γ b.1 c₀ r := by
    have er : (doubled b U hΓ).rot (r, true) = (Γ.rot (Γ.rot r), true) := by
      rw [← e1]
      rfl
    have er' : (doubled b U hΓ).rot (Γ.rot (Γ.rot r), true) = (Γ.rot r, true) :=
      Prod.ext e2 rfl
    simp only [stateLabels, doubled_isRoot_iff, ho, er, er', hroot, true_and,
      hl r rfl, hl _ h1, hl _ h2, T.dual_dual, ne_eq]
    by_cases hb : b.1 (Γ.edge r) = r <;> simp [hb]
  exact ⟨hx.1.trans hs.symm, by
    have hv : liftConfig b U hΓ c₀ c (Sum.inr ((doubled b U hΓ).vert (r, true))) =
        c₀ (Sum.inr (Γ.vert r)) := (if_pos hr).trans (if_pos rfl)
    rw [hv]
    exact hx.2⟩

/-- The image of a configuration admissible at `U` is admissible at every vertex. -/
theorem isAdmissibleAt_liftConfig {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ∀ v ∈ U, T.IsAdmissibleAt Γ b.1 c v) (w : V × Bool) :
    T.IsAdmissibleAt (doubled b U hΓ) (doubledBranching b U hΓ).1 (liftConfig b U hΓ c c) w := by
  obtain ⟨v, s⟩ := w
  rintro ⟨r, s'⟩ hr hroot
  obtain ⟨rfl, rfl⟩ : Γ.vert r = v ∧ s' = s := Prod.mk.inj hr
  have hrt : Γ.IsRoot b.1 r := by
    rcases hroot with h | h
    · exact (doubled_isRoot_iff hΓ r s').1 h
    · obtain ⟨r', ⟨hv', hr'⟩, -⟩ := b.2.existsUnique_isRoot hΓ (Γ.vert r)
      exact absurd ((doubled_isRoot_iff hΓ r' s').2 hr')
        (h (r', s') (Prod.ext hv' rfl))
  by_cases hv : Γ.vert r ∈ U
  · obtain ⟨x, hx⟩ := hc _ hv r rfl (Or.inl hrt)
    cases s'
    · exact ⟨x, (isStateAt_liftConfig_iff hΓ ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hv x).2 hx⟩
    · exact ⟨x, isStateAt_liftConfig_mirror hΓ hv hrt hx⟩
  · refine ⟨⟨T.one, T.one, T.one, T.unitL T.one⟩, ?_, ?_⟩
    · have h0 : ∀ d, Γ.vert d = Γ.vert r → ∀ t,
          T.dartLabel (doubled b U hΓ) (liftConfig b U hΓ c c) (d, t) = T.one := fun d hd t => by
        have hn : Γ.vert d ∉ U := hd ▸ hv
        have hi : ¬ Inner b U (Γ.edge d) := fun h => hn ((inner_edge_iff d).1 h).1
        cases t <;>
          simp [dartLabel_liftConfig, liftLabel, fixedLabel, hi, hn, LatticeConjectures.dual_vacuum]
      have hr0 := vert_rot_apply Γ r
      have hrr : ∀ d, Γ.vert d = Γ.vert r → ∀ t, Γ.vert ((doubled b U hΓ).rot (d, t)).1 =
          Γ.vert r := fun d hd t => by
        have := Prod.mk.inj (((doubled b U hΓ).vert_rot_apply (d, t)))
        exact this.1.trans hd
      have ha := hrr r rfl s'
      have hb := hrr _ ha ((doubled b U hΓ).rot (r, s')).2
      simp only [stateLabels, h0 r rfl s', h0 _ ha _, h0 _ hb _, LatticeConjectures.dual_vacuum,
        ite_self]
    · have hn : liftConfig b U hΓ c c (Sum.inr ((doubled b U hΓ).vert (r, s'))) = none :=
        if_neg hv
      rw [hn]
      exact Fintype.card_eq_one_iff.2 ⟨T.unitL T.one, T.unitL_unique T.one⟩

end HigherFusion.WalkerWang
