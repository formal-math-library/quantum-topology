import Canon.FusionTheory.LevinWen
import Canon.Lemmas.CombinatorialMap.Trivalent

/-!
# Configurations of the string-net models vertex by vertex

On a trivalent map with a branching every vertex has one root. A configuration shows at each
vertex the labels of its three darts, read along the branching, and the value of the site of the
vertex. This local configuration comes from at most one vertex state, and it comes from one
exactly when the configuration is admissible at the vertex.

## Main results

* `CombinatorialMapB.IsBranching.existsUnique_isRoot`
* `FusionTheory.isStateAt_iff_localConfig_eq`
* `FusionTheory.isAdmissibleAt_iff_exists_stateConfig`
* `FusionTheory.sum_config_eq_sum_localConfig`: a sum over configurations as a sum over families
  of local configurations.
-/

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D] {Γ : CombinatorialMapB D V E F}

/-- In a branching of a trivalent map every vertex has exactly one root. -/
theorem IsBranching.existsUnique_isRoot {dir : E → D} (hb : Γ.IsBranching dir)
    (hΓ : Γ.IsTrivalent) (v : V) : ∃! r, Γ.vert r = v ∧ Γ.IsRoot dir r := by
  obtain ⟨d₀, rfl⟩ := Γ.vert_surjective v
  obtain ⟨⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩⟩ := hb.2 (Γ.vert d₀)
  have h3 := hΓ.rot_rot_rot d₀
  have h4 : Γ.rot (Γ.rot (Γ.rot (Γ.rot d₀))) = Γ.rot d₀ := by rw [h3]
  have h5 : Γ.rot (Γ.rot (Γ.rot (Γ.rot (Γ.rot d₀)))) = Γ.rot (Γ.rot d₀) := by rw [h3]
  by_cases o0 : dir (Γ.edge d₀) = d₀ <;>
    by_cases o1 : dir (Γ.edge (Γ.rot d₀)) = Γ.rot d₀ <;>
    by_cases o2 : dir (Γ.edge (Γ.rot (Γ.rot d₀))) = Γ.rot (Γ.rot d₀)
  case pos =>
    exfalso
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hq with rfl | rfl | rfl <;> contradiction
  case neg =>
    refine ⟨Γ.rot (Γ.rot d₀), ⟨?_, ?_⟩, ?_⟩
    · rw [Γ.vert_rot_apply, Γ.vert_rot_apply]
    · simp_all [IsRoot]
    · rintro r ⟨hr, hr'⟩
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq hr with rfl | rfl | rfl <;> simp_all [IsRoot]
  case pos =>
    refine ⟨Γ.rot d₀, ⟨?_, ?_⟩, ?_⟩
    · rw [Γ.vert_rot_apply]
    · simp_all [IsRoot]
    · rintro r ⟨hr, hr'⟩
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq hr with rfl | rfl | rfl <;> simp_all [IsRoot]
  case neg =>
    refine ⟨d₀, ⟨rfl, ?_⟩, ?_⟩
    · simp_all [IsRoot]
    · rintro r ⟨hr, hr'⟩
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq hr with rfl | rfl | rfl <;> simp_all [IsRoot]
  case pos =>
    refine ⟨d₀, ⟨rfl, ?_⟩, ?_⟩
    · simp_all [IsRoot]
    · rintro r ⟨hr, hr'⟩
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq hr with rfl | rfl | rfl <;> simp_all [IsRoot]
  case neg =>
    refine ⟨Γ.rot d₀, ⟨?_, ?_⟩, ?_⟩
    · rw [Γ.vert_rot_apply]
    · simp_all [IsRoot]
    · rintro r ⟨hr, hr'⟩
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq hr with rfl | rfl | rfl <;> simp_all [IsRoot]
  case pos =>
    refine ⟨Γ.rot (Γ.rot d₀), ⟨?_, ?_⟩, ?_⟩
    · rw [Γ.vert_rot_apply, Γ.vert_rot_apply]
    · simp_all [IsRoot]
    · rintro r ⟨hr, hr'⟩
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq hr with rfl | rfl | rfl <;> simp_all [IsRoot]
  case neg =>
    exfalso
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hp with rfl | rfl | rfl <;> contradiction

/-- Two roots at one vertex of a branched trivalent map are equal. -/
theorem IsBranching.isRoot_unique {dir : E → D} (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
    {r r' : D} (hv : Γ.vert r = Γ.vert r') (h : Γ.IsRoot dir r) (h' : Γ.IsRoot dir r') :
    r = r' :=
  (hb.existsUnique_isRoot hΓ (Γ.vert r')).unique ⟨hv, h⟩ ⟨rfl, h'⟩

/-- The tail and the head of an edge are its two darts. -/
theorem IsBranching.dir_edge_eq_flip {dir : E → D} (hb : Γ.IsBranching dir) {d : D}
    (h : dir (Γ.edge d) ≠ d) : dir (Γ.edge d) = Γ.flip d :=
  ((Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hb.1 _).symm).resolve_left h

end CombinatorialMapB

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D]

/-- What a configuration shows at a vertex: the labels of its darts along the branching, and the
value of the site of the vertex. -/
abbrev LocalConfig (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (v : V) : Type _ :=
  ({d : D // Γ.vert d = v} → M) ×
    Option {x : Σ a b c, T.V a b c // 1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)}

/-- Equality of local configurations is decidable. -/
instance instDecidableEqLocalConfig [DecidableEq V] (T : FusionTheory M)
    (Γ : CombinatorialMapB D V E F) (v : V) : DecidableEq (T.LocalConfig Γ v) :=
  fun a b => inferInstanceAs (Decidable (a = b))

variable [DecidableEq D] {T : FusionTheory M} (Γ : CombinatorialMapB D V E F) (dir : E → D)

/-- The label of the dart `d` in the state `x` of its vertex, read along the orientation. -/
def stateLabel (x : Σ a b c, T.V a b c) (d : D) : M :=
  if Γ.IsRoot dir d then x.2.2.1
  else if Γ.IsRoot dir (Γ.rot d) then (if dir (Γ.edge d) = d then x.1 else x.2.1)
  else (if dir (Γ.edge d) = d then x.2.1 else x.1)

/-- The value of the site of a vertex in the state `x`. -/
def stateSite (x : Σ a b c, T.V a b c) :
    Option {y : Σ a b c, T.V a b c // 1 < Fintype.card (T.V y.1 y.2.1 y.2.2.1)} :=
  if h : 1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1) then some ⟨x, h⟩ else none

/-- The local configuration of the state `x` at the vertex `v`. -/
def stateConfig (v : V) (x : Σ a b c, T.V a b c) : T.LocalConfig Γ v :=
  (fun d => stateLabel Γ dir x d.1, stateSite x)

/-- The local configuration of a configuration `c` at the vertex `v`. -/
def localConfig (c : (x : E ⊕ V) → T.SiteBasis Γ x) (v : V) : T.LocalConfig Γ v :=
  (fun d => T.dartLabel Γ c (dir (Γ.edge d.1)), c (Sum.inr v))

variable {Γ dir}

omit [DecidableEq D] in
/-- The labels of a dart and of the other end of its edge are dual. -/
theorem dartLabel_flip (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) :
    T.dartLabel Γ c (Γ.flip d) = T.dual (T.dartLabel Γ c d) := by
  have key : ∀ (e : E) (d' : D) (h : Γ.edge d' = e),
      (c (Sum.inl e)).1 ⟨d', h⟩ = T.dartLabel Γ c d' := by
    rintro e d' rfl
    rfl
  rw [← key (Γ.edge d) (Γ.flip d) (Γ.edge_flip_apply d)]
  exact (c (Sum.inl (Γ.edge d))).2 ⟨d, rfl⟩

/-- The site of a vertex holds a state exactly when it has the value of that state. -/
theorem siteValue_iff (x : Σ a b c, T.V a b c)
    (o : Option {y : Σ a b c, T.V a b c // 1 < Fintype.card (T.V y.1 y.2.1 y.2.2.1)}) :
    Option.elim o (Fintype.card (T.V x.1 x.2.1 x.2.2.1) = 1) (fun y => y.1 = x) ↔
      o = stateSite x := by
  have hpos : 0 < Fintype.card (T.V x.1 x.2.1 x.2.2.1) := Fintype.card_pos_iff.2 ⟨x.2.2.2⟩
  unfold stateSite
  by_cases h : 1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)
  · rw [dif_pos h]
    cases o with
    | none => exact ⟨fun e => absurd e (show _ ≠ 1 by omega), fun e => nomatch e⟩
    | some y =>
      obtain ⟨y, hy⟩ := y
      exact ⟨fun (e : y = x) => by subst e; rfl,
        fun e => congrArg Subtype.val (Option.some.inj e)⟩
  · rw [dif_neg h]
    cases o with
    | none => exact ⟨fun _ => rfl, fun _ => (by omega : _ = 1)⟩
    | some y =>
      obtain ⟨y, hy⟩ := y
      exact ⟨fun (e : y = x) => absurd (e ▸ hy) h, fun e => nomatch e⟩

variable (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
include hb hΓ

/-- The labels of a state at the root and at the two other darts of its vertex. -/
theorem stateLabel_root {r : D} (hr : Γ.IsRoot dir r) (x : Σ a b c, T.V a b c) :
    stateLabel Γ dir x r = x.2.2.1 ∧
      stateLabel Γ dir x (Γ.firstLeg dir r) = x.1 ∧
      stateLabel Γ dir x (Γ.secondLeg dir r) = x.2.1 := by
  have h1 : ¬ Γ.IsRoot dir (Γ.rot r) := fun h =>
    hΓ.rot_ne r (hb.isRoot_unique hΓ (Γ.vert_rot_apply r) h hr)
  have h2 : ¬ Γ.IsRoot dir (Γ.rot (Γ.rot r)) := fun h =>
    hΓ.rot_rot_ne r (hb.isRoot_unique hΓ ((Γ.vert_rot_apply _).trans (Γ.vert_rot_apply r)) h hr)
  refine ⟨by simp [stateLabel, hr], ?_⟩
  unfold firstLeg secondLeg
  have hr' := hr
  obtain ⟨hA, hB⟩ := hr'
  by_cases ho : dir (Γ.edge r) = r
  · have hA' := hA.1 ho
    have hB' := hB.1 ho
    simp only [ho, if_true, stateLabel, h1, h2, if_false, hA', hB', hΓ.rot_rot_rot, hr, and_self]
  · have hA' : dir (Γ.edge (Γ.rot r)) = Γ.rot r := by_contra fun h => ho (hA.2 h)
    have hB' : dir (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) :=
      by_contra fun h => ho (hB.2 h)
    simp only [ho, if_false, stateLabel, h1, h2, hA', hB', if_true, hΓ.rot_rot_rot, hr, and_self]

/-- A state is the state of a configuration at a root exactly when the two have the same local
configuration there. -/
theorem isStateAt_iff_localConfig_eq {r : D} (hr : Γ.IsRoot dir r)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (x : Σ a b c, T.V a b c) :
    T.IsStateAt Γ dir c r x ↔
      localConfig Γ dir c (Γ.vert r) = stateConfig Γ dir (Γ.vert r) x := by
  obtain ⟨e0, e1, e2⟩ := stateLabel_root hb hΓ hr x
  have hout : ∀ d, dir (Γ.edge d) = d →
      T.dartLabel Γ c (dir (Γ.edge d)) = T.dartLabel Γ c d := fun d h => by rw [h]
  have hin : ∀ d, dir (Γ.edge d) ≠ d →
      T.dartLabel Γ c (dir (Γ.edge d)) = T.dual (T.dartLabel Γ c d) := fun d h => by
    rw [hb.dir_edge_eq_flip h, dartLabel_flip]
  have hlab : (x.1, x.2.1, x.2.2.1) = T.stateLabels Γ dir c r ↔
      (localConfig Γ dir c (Γ.vert r)).1 = (stateConfig Γ dir (Γ.vert r) x).1 := by
    have hfun : (localConfig Γ dir c (Γ.vert r)).1 = (stateConfig Γ dir (Γ.vert r) x).1 ↔
        T.dartLabel Γ c (dir (Γ.edge r)) = stateLabel Γ dir x r ∧
          T.dartLabel Γ c (dir (Γ.edge (Γ.rot r))) = stateLabel Γ dir x (Γ.rot r) ∧
          T.dartLabel Γ c (dir (Γ.edge (Γ.rot (Γ.rot r)))) =
            stateLabel Γ dir x (Γ.rot (Γ.rot r)) := by
      refine ⟨fun h => ⟨congrFun h ⟨r, rfl⟩, congrFun h ⟨Γ.rot r, Γ.vert_rot_apply r⟩,
        congrFun h ⟨Γ.rot (Γ.rot r), (Γ.vert_rot_apply _).trans (Γ.vert_rot_apply r)⟩⟩, ?_⟩
      rintro ⟨h0, h1, h2⟩
      funext ⟨d, hd⟩
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with rfl | rfl | rfl
      exacts [h0, h1, h2]
    rw [hfun]
    have hr' := hr
    obtain ⟨hA, hB⟩ := hr'
    unfold firstLeg at e1
    unfold secondLeg at e2
    by_cases ho : dir (Γ.edge r) = r
    · rw [if_pos ho] at e1 e2
      simp only [stateLabels, hr, ho, and_self, if_true, Prod.mk.injEq, e0, e1, e2,
        hin _ (hA.1 ho), hin _ (hB.1 ho)]
      exact ⟨fun ⟨a, b, c⟩ => ⟨c.symm, a.symm, b.symm⟩, fun ⟨a, b, c⟩ => ⟨b.symm, c.symm, a.symm⟩⟩
    · rw [if_neg ho] at e1 e2
      have hA' : dir (Γ.edge (Γ.rot r)) = Γ.rot r := by_contra fun h => ho (hA.2 h)
      have hB' : dir (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) :=
        by_contra fun h => ho (hB.2 h)
      simp only [stateLabels, ho, and_false, if_false, Prod.mk.injEq, e0, e1, e2,
        hin r ho, hout _ hA', hout _ hB']
      exact ⟨fun ⟨a, b, c⟩ => ⟨c.symm, b.symm, a.symm⟩, fun ⟨a, b, c⟩ => ⟨c.symm, b.symm, a.symm⟩⟩
  exact (and_congr hlab (siteValue_iff x (c (Sum.inr (Γ.vert r))))).trans
    ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => ⟨congrArg (·.1) h, congrArg (·.2) h⟩⟩

/-- A local configuration comes from at most one state. -/
theorem stateConfig_injective (v : V) :
    Function.Injective (stateConfig (T := T) Γ dir v) := by
  obtain ⟨r, ⟨rfl, hr⟩, -⟩ := hb.existsUnique_isRoot hΓ v
  intro x y h
  obtain ⟨a0, a1, a2⟩ := stateLabel_root hb hΓ hr x
  obtain ⟨b0, b1, b2⟩ := stateLabel_root hb hΓ hr y
  have hl : ∀ d, Γ.vert d = Γ.vert r → stateLabel Γ dir x d = stateLabel Γ dir y d :=
    fun d hd => congrFun (congrArg (·.1) h) ⟨d, hd⟩
  have hf : Γ.vert (Γ.firstLeg dir r) = Γ.vert r := by
    unfold firstLeg
    split_ifs <;> simp [Γ.vert_rot_apply]
  have hs : Γ.vert (Γ.secondLeg dir r) = Γ.vert r := by
    unfold secondLeg
    split_ifs <;> simp [Γ.vert_rot_apply]
  have ha : x.1 = y.1 := by rw [← a1, ← b1, hl _ hf]
  have hb' : x.2.1 = y.2.1 := by rw [← a2, ← b2, hl _ hs]
  have hc : x.2.2.1 = y.2.2.1 := by rw [← a0, ← b0, hl _ rfl]
  have hsite : stateSite x = stateSite y := congrArg (·.2) h
  obtain ⟨a, b, c, ψ⟩ := x
  obtain ⟨a', b', c', ψ'⟩ := y
  dsimp only at ha hb' hc
  subst ha hb' hc
  unfold stateSite at hsite
  split_ifs at hsite with h1
  · exact congrArg Subtype.val (Option.some.inj hsite)
  · have : Subsingleton (T.V a b c) :=
      Fintype.card_le_one_iff_subsingleton.1 (not_lt.1 h1)
    rw [Subsingleton.elim ψ ψ']

/-- A configuration is admissible at a vertex exactly when its local configuration there comes
from a state. -/
theorem isAdmissibleAt_iff_exists_stateConfig (c : (x : E ⊕ V) → T.SiteBasis Γ x) (v : V) :
    T.IsAdmissibleAt Γ dir c v ↔ ∃ x, localConfig Γ dir c v = stateConfig Γ dir v x := by
  obtain ⟨r, ⟨rfl, hr⟩, hu⟩ := hb.existsUnique_isRoot hΓ v
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h r rfl (Or.inl hr)
    exact ⟨x, (isStateAt_iff_localConfig_eq hb hΓ hr c x).1 hx⟩
  · rintro ⟨x, hx⟩ r' hr' hroot
    rcases hroot with hroot | hroot
    · obtain rfl := hu r' ⟨hr', hroot⟩
      exact ⟨x, (isStateAt_iff_localConfig_eq hb hΓ hr c x).2 hx⟩
    · exact absurd hr (hroot r rfl)

omit hΓ in
/-- A configuration is determined by its local configurations. -/
theorem localConfig_injective :
    Function.Injective fun (c : (x : E ⊕ V) → T.SiteBasis Γ x) v => localConfig Γ dir c v := by
  intro c c' h
  funext x
  rcases x with e | v
  · refine Subtype.ext (funext fun ⟨d, hd⟩ => ?_)
    subst hd
    change T.dartLabel Γ c d = T.dartLabel Γ c' d
    have key : ∀ d, T.dartLabel Γ c (dir (Γ.edge d)) = T.dartLabel Γ c' (dir (Γ.edge d)) :=
      fun d => congrFun (congrArg (·.1) (congrFun h (Γ.vert d))) ⟨d, rfl⟩
    by_cases ho : dir (Γ.edge d) = d
    · simpa [ho] using key d
    · have hd : Γ.flip (dir (Γ.edge d)) = d := by rw [hb.dir_edge_eq_flip ho, Γ.flip_flip]
      rw [← hd, dartLabel_flip, dartLabel_flip, key d]
  · exact congrArg (·.2) (congrFun h v)

omit hΓ in
/-- A family of local configurations that agree on every edge comes from a configuration. -/
theorem exists_localConfig_eq (hdual : ∀ a, T.dual (T.dual a) = a)
    (ℓ : ∀ v, T.LocalConfig Γ v)
    (hℓ : ∀ d, (ℓ (Γ.vert (dir (Γ.edge d)))).1 ⟨dir (Γ.edge d), rfl⟩ =
      (ℓ (Γ.vert d)).1 ⟨d, rfl⟩) :
    ∃ c, ∀ v, localConfig Γ dir c v = ℓ v := by
  classical
  let lab : E → M := fun e => (ℓ (Γ.vert (dir e))).1 ⟨dir e, rfl⟩
  refine ⟨fun x => match x with
    | Sum.inl e => ⟨fun d => if d.1 = dir e then lab e else T.dual (lab e), ?_⟩
    | Sum.inr v => (ℓ v).2, fun v => ?_⟩
  · rintro ⟨d, hd⟩
    subst hd
    by_cases ho : dir (Γ.edge d) = d
    · simp [ho, Γ.flip_ne]
    · have h := hb.dir_edge_eq_flip ho
      simp [h, hdual, (Γ.flip_ne d).symm]
  · refine Prod.ext (funext fun ⟨d, hd⟩ => ?_) rfl
    subst hd
    rw [← hℓ d]
    have key : ∀ (e e' : E) (h : Γ.edge (dir e) = e'), e' = e →
        (if (⟨dir e, h⟩ : {d' : D // Γ.edge d' = e'}).1 = dir e' then lab e'
          else T.dual (lab e')) = lab e := by
      rintro e e' h rfl
      simp
    exact key (Γ.edge d) (Γ.edge (dir (Γ.edge d))) rfl (hb.1 _)

omit hΓ in
/-- A sum over configurations of a function of their local configurations that vanishes on
families that disagree on an edge is the sum over all families of local configurations. -/
theorem sum_config_eq_sum_localConfig [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (hdual : ∀ a, T.dual (T.dual a) = a) {N : Type*} [AddCommMonoid N]
    (G : (∀ v, T.LocalConfig Γ v) → N)
    (hG : ∀ ℓ, (∃ d, (ℓ (Γ.vert (dir (Γ.edge d)))).1 ⟨dir (Γ.edge d), rfl⟩ ≠
      (ℓ (Γ.vert d)).1 ⟨d, rfl⟩) → G ℓ = 0) :
    ∑ c : (x : E ⊕ V) → T.SiteBasis Γ x, G (fun v => localConfig Γ dir c v) = ∑ ℓ, G ℓ := by
  classical
  refine Finset.sum_bij_ne_zero (fun c _ _ => fun v => localConfig Γ dir c v)
    (fun _ _ _ => Finset.mem_univ _) (fun c _ _ c' _ _ h => localConfig_injective hb h)
    (fun ℓ _ hne => ?_) (fun _ _ _ => rfl)
  obtain ⟨c, hc⟩ := exists_localConfig_eq hb hdual ℓ
    fun d => by_contra fun h => hne (hG ℓ ⟨d, h⟩)
  exact ⟨c, Finset.mem_univ _, by rwa [show (fun v => localConfig Γ dir c v) = ℓ from funext hc],
    funext hc⟩

end FusionTheory
