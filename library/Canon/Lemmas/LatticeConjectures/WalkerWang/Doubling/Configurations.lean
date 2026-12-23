import Canon.Lemmas.LatticeConjectures.Basic
import Canon.Lemmas.LatticeConjectures.LabelsAlong
import Canon.Lemmas.LatticeConjectures.Modular.KirbyColour
import Canon.Lemmas.LatticeConjectures.WalkerWang.Doubling.Graph

/-!
# Configurations on two copies of a graph with cut edges

Let `U` contain both ends of every edge that is not cut. A configuration `c` goes to the one that
shows `c` at the vertices of `U` in the first copy, the mirror of a fixed configuration `c₀`
there in the second, and the vacuum at the other vertices. If `c₀` is admissible at the vertices
of `U`, its image is admissible everywhere.

## Main definitions

* `LatticeConjectures.Doubling.lift`: the configuration on the two copies.
* `LatticeConjectures.Doubling.Agree`: equality away from `U`.

## Main results

* `LatticeConjectures.Doubling.isAdmissibleAt_lift`: the image of `c₀` is admissible.
* `LatticeConjectures.Doubling.exists_lift_eq`: what differs from an image only in the first copy
  of `U` is an image.
-/

open CombinatorialMapB FusionTheory

namespace LatticeConjectures.Doubling

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F}
  (b : {dir : E → D // Γ.IsBranching dir}) (τ : E → Bool) (U : Finset V)

/-- The label of a dart at a vertex of `U`; the vacuum elsewhere. -/
def keptLabel (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) : M :=
  if Γ.vert d ∈ U then T.dartLabel Γ c d else T.one

/-- The labels of the darts of the two copies. -/
def liftLabel (c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x) : D × Bool → M
  | (d, false) => keptLabel U c d
  | (d, true) => T.dual (keptLabel U (if τ (Γ.edge d) then c else c₀) d)

variable {b τ U}

/-- The labels of the two ends of an edge of the copies are dual. -/
theorem liftLabel_flip (hU : ∀ d, τ (Γ.edge d) = false → Γ.vert d ∈ U)
    (c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x) (x : D × Bool) :
    liftLabel τ U c₀ c ((map Γ b τ).flip x) = T.dual (liftLabel τ U c₀ c x) := by
  obtain ⟨d, i⟩ := x
  change liftLabel τ U c₀ c (flipFun Γ τ (d, i)) = _
  cases hτ : τ (Γ.edge d)
  · have h1 := hU d hτ
    have h2 := hU (Γ.flip d) (by rw [edge_flip_apply, hτ])
    cases i <;>
      simp [flipFun, hτ, liftLabel, keptLabel, h1, h2, edge_flip_apply, dartLabel_flip,
        FusionTheory.dual_dual]
  · cases i <;> simp [flipFun, hτ, liftLabel, FusionTheory.dual_dual]

open Classical in
/-- The value of a vertex of the second copy: the mirror of the state of `c₀`, the vacuum where
there is none. -/
noncomputable def mirrorSite (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})
    (U : Finset V) (c₀ : (x : E ⊕ V) → T.SiteBasis Γ x) (v : V) :
    Option {y : Σ a b c, T.V a b c // 1 < Fintype.card (T.V y.1 y.2.1 y.2.2.1)} :=
  if h : v ∈ U ∧ ∃ x, localConfig Γ b.1 c₀ v = stateConfig Γ b.1 v x then
    stateSite (⟨h.2.choose.2.1, h.2.choose.1, h.2.choose.2.2.1,
      Fintype.equivOfCardEq (LatticeConjectures.card_V_comm B _ _ _) h.2.choose.2.2.2⟩ : Σ a b c,
          T.V a b c)
  else stateSite (⟨T.one, T.one, T.one, T.unitL T.one⟩ : Σ a b c, T.V a b c)

variable (B : T.Braiding)

/-- The configuration on the two copies. -/
noncomputable def lift (hU : ∀ d, τ (Γ.edge d) = false → Γ.vert d ∈ U)
    (c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (x : (E × Bool) ⊕ (V × Bool)) → T.SiteBasis (map Γ b τ) x
  | Sum.inl _ => ⟨fun d => liftLabel τ U c₀ c d.1, fun d => liftLabel_flip hU c₀ c d.1⟩
  | Sum.inr (v, false) =>
    if v ∈ U then c (Sum.inr v)
    else stateSite (⟨T.one, T.one, T.one, T.unitL T.one⟩ : Σ a b c, T.V a b c)
  | Sum.inr (v, true) => mirrorSite B b U c₀ v

/-- Configurations that agree on the cut edges and away from `U`. -/
def Agree (τ : E → Bool) (U : Finset V) (c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x) : Prop :=
  (∀ d, τ (Γ.edge d) = true → T.dartLabel Γ c d = T.dartLabel Γ c₀ d) ∧
    ∀ v, v ∉ U → c (Sum.inr v) = c₀ (Sum.inr v)

omit [DecidableEq D] [DecidableEq V] in
/-- A configuration agrees with itself. -/
theorem agree_self (c : (x : E ⊕ V) → T.SiteBasis Γ x) : Agree τ U c c :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable (hU : ∀ d, τ (Γ.edge d) = false → Γ.vert d ∈ U)
include hU

/-- The label of a dart in the configuration on the copies. -/
theorem dartLabel_lift (c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x) (x : D × Bool) :
    T.dartLabel (map Γ b τ) (lift B hU c₀ c) x = liftLabel τ U c₀ c x :=
  rfl

/-- The site of a vertex of the first copy. -/
theorem lift_vertex (c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x) {v : V} (hv : v ∈ U) :
    lift (b := b) B hU c₀ c (Sum.inr (v, false)) = c (Sum.inr v) :=
  if_pos hv

omit hU in
/-- Configurations with equal labels and sites are equal. -/
theorem config_ext {D : Type u} {V E F : Type*} [Fintype D] {Γ : CombinatorialMapB D V E F}
    {c c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hd : ∀ d, T.dartLabel Γ c d = T.dartLabel Γ c' d)
    (hv : ∀ v, c (Sum.inr v) = c' (Sum.inr v)) : c = c' := by
  funext x
  rcases x with e | v
  · refine Subtype.ext (funext fun ⟨d, hde⟩ => ?_)
    subst hde
    exact hd d
  · exact hv v

/-- Agreeing configurations with one image are equal. -/
theorem lift_injOn {c₀ c c' : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : Agree τ U c₀ c)
    (hc' : Agree τ U c₀ c') (h : lift (b := b) B hU c₀ c = lift B hU c₀ c') : c = c' := by
  refine config_ext (fun d => ?_) fun v => ?_
  · cases hτ : τ (Γ.edge d)
    · have hd := congrArg (fun z => T.dartLabel (map Γ b τ) z (d, false)) h
      simpa [dartLabel_lift, liftLabel, keptLabel, hU d hτ] using hd
    · rw [hc.1 d hτ, hc'.1 d hτ]
  · by_cases hv : v ∈ U
    · have hv' := congrFun h (Sum.inr (v, false))
      rwa [lift_vertex B hU c₀ c hv, lift_vertex B hU c₀ c' hv] at hv'
    · rw [hc.2 v hv, hc'.2 v hv]

/-- The labels of `lift` read along the branching: in both copies those of the graph at `U`, the
vacuum elsewhere. -/
theorem localConfig_lift_fst (c₀ : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) (i : Bool) :
    T.dartLabel (map Γ b τ) (lift B hU c₀ c₀)
        ((branch Γ b τ).1 ((map Γ b τ).edge (d, i))) =
      if Γ.vert d ∈ U then T.dartLabel Γ c₀ (b.1 (Γ.edge d)) else T.one := by
  have hin : ∀ x : D × Bool, (branch Γ b τ).1 ((map Γ b τ).edge x) ≠ x →
      T.dartLabel (map Γ b τ) (lift B hU c₀ c₀) ((branch Γ b τ).1 ((map Γ b τ).edge x)) =
        T.dual (liftLabel τ U c₀ c₀ x) := fun x hx => by
    rw [(branch Γ b τ).2.dir_edge_eq_flip hx, dartLabel_lift, liftLabel_flip hU]
  have hbase : T.dartLabel Γ c₀ (b.1 (Γ.edge d)) =
      if b.1 (Γ.edge d) = d then T.dartLabel Γ c₀ d else T.dual (T.dartLabel Γ c₀ d) := by
    split_ifs with h
    · rw [h]
    · rw [b.2.dir_edge_eq_flip h, dartLabel_flip]
  rw [hbase]
  cases i
  · by_cases h : b.1 (Γ.edge d) = d
    · rw [(branch_edge_fst Γ b τ d).2 h, dartLabel_lift]
      simp [liftLabel, keptLabel, h]
    · rw [hin _ (mt (branch_edge_fst Γ b τ d).1 h)]
      by_cases hv : Γ.vert d ∈ U <;> simp [liftLabel, keptLabel, h, hv, dual_vacuum]
  · by_cases h : b.1 (Γ.edge d) = d
    · rw [hin _ (mt (branch_edge_snd Γ b τ d).1 (not_not.2 h))]
      simp [liftLabel, keptLabel, h, FusionTheory.dual_dual]
    · rw [(branch_edge_snd Γ b τ d).2 h, dartLabel_lift]
      by_cases hv : Γ.vert d ∈ U <;> simp [liftLabel, keptLabel, h, hv, dual_vacuum]

omit hU [DecidableEq V] in
/-- A state in the first copy shows what it shows in the graph. -/
theorem stateLabel_fst (x : Σ a b c, T.V a b c) (d : D) :
    stateLabel (map Γ b τ) (branch Γ b τ).1 x (d, false) = stateLabel Γ b.1 x d := by
  have hr : (map Γ b τ).rot (d, false) = (Γ.rot d, false) := rfl
  simp only [stateLabel, hr, isRoot_map_iff, branch_edge_fst]

omit hU [DecidableEq V] in
/-- A state in the second copy shows what the state with its two legs exchanged shows. -/
theorem stateLabel_snd (a a' k : M) (ψ : T.V a' a k) (φ : T.V a a' k) (d : D) :
    stateLabel (map Γ b τ) (branch Γ b τ).1 (⟨a', a, k, ψ⟩ : Σ a b c, T.V a b c) (d, true) =
      stateLabel Γ b.1 (⟨a, a', k, φ⟩ : Σ a b c, T.V a b c) d := by
  have hr : (map Γ b τ).rot (d, true) = (Γ.rot d, true) := rfl
  simp only [stateLabel, hr, isRoot_map_iff, branch_edge_snd, ne_eq, ite_not]

/-- **Doubling.** The image of a configuration that is admissible at the vertices of `U` is
admissible everywhere. -/
theorem isAdmissibleAt_lift (hΓ : Γ.IsTrivalent) {c₀ : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h₀ : ∀ v ∈ U, T.IsAdmissibleAt Γ b.1 c₀ v) (w : V × Bool) :
    T.IsAdmissibleAt (map Γ b τ) (branch Γ b τ).1 (lift B hU c₀ c₀) w := by
  rw [isAdmissibleAt_iff_exists_stateConfig (branch Γ b τ).2 (isTrivalent_map Γ b τ hΓ)]
  obtain ⟨v, i⟩ := w
  by_cases hv : v ∈ U
  · have hex := (isAdmissibleAt_iff_exists_stateConfig b.2 hΓ c₀ v).1 (h₀ v hv)
    obtain ⟨x, hx⟩ := hex
    have hlab : ∀ d, Γ.vert d = v →
        T.dartLabel Γ c₀ (b.1 (Γ.edge d)) = stateLabel Γ b.1 x d := fun d hd =>
      congrFun (congrArg (·.1) hx) ⟨d, hd⟩
    cases i
    · refine ⟨x, Prod.ext (funext fun ⟨⟨d, i⟩, hd⟩ => ?_) ?_⟩
      · obtain ⟨hd, rfl⟩ := Prod.mk.inj hd
        refine (localConfig_lift_fst B hU c₀ d false).trans ?_
        rw [if_pos (hd ▸ hv), hlab d hd]
        exact (stateLabel_fst x d).symm
      · exact (lift_vertex B hU c₀ c₀ hv).trans (congrArg (·.2) hx)
    · have hex : v ∈ U ∧ ∃ y, localConfig Γ b.1 c₀ v = stateConfig Γ b.1 v y := ⟨hv, x, hx⟩
      obtain rfl : hex.2.choose = x :=
        stateConfig_injective b.2 hΓ v (hex.2.choose_spec.symm.trans hx)
      refine ⟨(⟨hex.2.choose.2.1, hex.2.choose.1, hex.2.choose.2.2.1,
        Fintype.equivOfCardEq (LatticeConjectures.card_V_comm B _ _ _) hex.2.choose.2.2.2⟩ :
          Σ a b c, T.V a b c), Prod.ext (funext fun ⟨⟨d, i⟩, hd⟩ => ?_) (dif_pos hex)⟩
      obtain ⟨hd, rfl⟩ := Prod.mk.inj hd
      refine (localConfig_lift_fst B hU c₀ d true).trans ?_
      rw [if_pos (hd ▸ hv), hlab d hd]
      exact (stateLabel_snd _ _ _ _ hex.2.choose.2.2.2 d).symm
  · refine ⟨(⟨T.one, T.one, T.one, T.unitL T.one⟩ : Σ a b c, T.V a b c),
      Prod.ext (funext fun ⟨⟨d, i'⟩, hd⟩ => ?_) ?_⟩
    · refine (localConfig_lift_fst B hU c₀ d i').trans ?_
      have hd' : Γ.vert d = v := congrArg Prod.fst hd
      rw [if_neg fun h => hv (hd' ▸ h)]
      simp [stateConfig, stateLabel]
    · cases i
      · exact if_neg hv
      · exact dif_neg fun h => hv h.1

/-- A configuration of the copies that differs from an image only in the first copy of `U`, off
the cut edges, is an image. -/
theorem exists_lift_eq {c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : Agree τ U c₀ c)
    {z : (x : (E × Bool) ⊕ (V × Bool)) → T.SiteBasis (map Γ b τ) x}
    (hlab : ∀ d i, τ (Γ.edge d) = true ∨ i = true →
      T.dartLabel (map Γ b τ) z (d, i) = liftLabel τ U c₀ c (d, i))
    (hsite : ∀ v i, v ∉ U ∨ i = true →
      z (Sum.inr (v, i)) = lift B hU c₀ c (Sum.inr (v, i))) :
    ∃ c', Agree τ U c₀ c' ∧ lift B hU c₀ c' = z := by
  obtain ⟨c', hc'⟩ := (bijective_labels_along T Γ fun e => ⟨b.1 e, b.2.1 e⟩).2
    (fun e => if τ e then T.dartLabel Γ c (b.1 e)
      else T.dartLabel (map Γ b τ) z (b.1 e, false),
     fun v => if v ∈ U then z (Sum.inr (v, false)) else c (Sum.inr v))
  obtain ⟨he, hv⟩ := Prod.mk.inj hc'
  have hget : ∀ e, T.dartLabel Γ c' (b.1 e) =
      if τ e then T.dartLabel Γ c (b.1 e)
      else T.dartLabel (map Γ b τ) z (b.1 e, false) := fun e => by
    refine Eq.trans ?_ (congrFun he e)
    have key : ∀ (e' : E) (d : D) (h : Γ.edge d = e'),
        T.dartLabel Γ c' d = (c' (Sum.inl e')).1 ⟨d, h⟩ := by
      rintro e' d rfl
      rfl
    exact key e (b.1 e) (b.2.1 e)
  have hall : ∀ d, T.dartLabel Γ c' d =
      if τ (Γ.edge d) then T.dartLabel Γ c d
      else T.dartLabel (map Γ b τ) z (d, false) := fun d => by
    by_cases hd : b.1 (Γ.edge d) = d
    · have h := hget (Γ.edge d)
      rwa [hd] at h
    · have hfl : Γ.flip (b.1 (Γ.edge d)) = d := by rw [b.2.dir_edge_eq_flip hd, Γ.flip_flip]
      have h := congrArg T.dual (hget (Γ.edge d))
      rw [← dartLabel_flip c', hfl] at h
      rw [h]
      cases hτ : τ (Γ.edge d)
      · have hm : (map Γ b τ).flip (b.1 (Γ.edge d), false) = (d, false) := by
          change flipFun Γ τ (b.1 (Γ.edge d), false) = _
          simp [flipFun, b.2.1, hτ, hfl]
        simp only [Bool.false_eq_true, if_false]
        rw [← dartLabel_flip z, hm]
      · simp only [if_true]
        rw [← dartLabel_flip c, hfl]
  have hsite' : ∀ v, c' (Sum.inr v) = if v ∈ U then z (Sum.inr (v, false)) else c (Sum.inr v) :=
    congrFun hv
  have hagree : Agree τ U c₀ c' :=
    ⟨fun d hτ => by rw [hall, if_pos hτ, hc.1 d hτ], fun v hv =>
      ((hsite' v).trans (if_neg hv)).trans (hc.2 v hv)⟩
  refine ⟨c', hagree, config_ext (fun ⟨d, i⟩ => ?_) fun ⟨v, i⟩ => ?_⟩
  · rw [dartLabel_lift]
    cases hτ : τ (Γ.edge d)
    · cases i
      · simp [liftLabel, keptLabel, hU d hτ, hall, hτ]
      · rw [hlab d true (Or.inr rfl)]
        simp [liftLabel, hτ]
    · rw [hlab d i (Or.inl hτ)]
      cases i <;> simp [liftLabel, keptLabel, hτ, hall]
  · by_cases h : v ∈ U
    · cases i
      · exact (lift_vertex B hU c₀ c' h).trans ((hsite' v).trans (if_pos h))
      · exact (hsite v true (Or.inr rfl)).symm
    · refine Eq.trans ?_ (hsite v i (Or.inl h)).symm
      cases i
      · exact (if_neg h).trans (if_neg h).symm
      · rfl

end LatticeConjectures.Doubling
