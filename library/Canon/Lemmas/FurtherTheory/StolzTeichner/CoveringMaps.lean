import Canon.Lemmas.FurtherTheory.StolzTeichner.CoveringFunctions
import Canon.Lemmas.FurtherTheory.StolzTeichner.Frames

/-!
# Maps of finite coverings

## Main definitions

* `FurtherTheory.FiniteCovering.Map f M N`: maps from the pullback of the covering `M` along `f` to
  the covering `N`.
* `FurtherTheory.FiniteCovering.Map.pullback`: functions on the pullback of a covering.
-/

open TopologicalSpace Set

noncomputable section

namespace FurtherTheory.FiniteCovering

open CSManifold ModuleSheaf

variable {T S : CSManifold.{0}} {f : CSManifold.Hom T S}

theorem pullbackMap_truthValue (U : Opens S.space) (p : Prop) :
    (pullbackMap f).app U (truthValue S U p) = truthValue T _ p := by
  by_cases hp : p
  · rw [truthValue_of hp, truthValue_of hp]
    exact map_one (f.pullback U).toAlgHom
  · rw [truthValue_of_not hp, truthValue_of_not hp, map_zero]

/-- The functions that are one on a member of a frame of the covering and zero elsewhere are a frame
of the functions on the covering. -/
theorem isFrame_delta {M : FiniteCovering S} {V : Opens S.space} {n : ℕ} {e : Fin n → M.Section V}
    (he : ∀ t, Function.Bijective fun i => (e i).1 t) :
    (M.sheaf (functionsSheaf S)).IsFrame fun i => delta (e i) := by
  refine ⟨fun i => parity_delta _, fun U h => ?_⟩
  let := S.functionsTopology U
  have hl : Function.RightInverse (fun x i => (show S.functions U from
      value le_rfl ((e i).restrict h) x)) (Fintype.linearCombination (S.functions U) fun i =>
        (M.sheaf (functionsSheaf S)).restrict h (delta (e i))) := fun x => by
    rw [Fintype.linearCombination_apply]
    exact (eq_sum_delta he h x).symm
  refine (Homeomorph.mk ⟨_, _, fun a => funext fun i => ?_, hl⟩ ?_ ?_).isHomeomorph
  · rw [Fintype.linearCombination_apply, map_sum, Finset.sum_eq_single i]
    · rw [value_smul, value_restrict, value_delta_frame (fun t => (he t).1), truthValue_of rfl]
      exact (mul_one (M := S.functions U) _).trans (S.restrict_refl U (a i))
    · intro k _ hk
      rw [value_smul, value_restrict, value_delta_frame (fun t => (he t).1),
        truthValue_of_not hk.symm, smul_zero]
    · simp
  · refine (continuous_finsetSum Finset.univ fun i _ => ((M.sheaf _).continuous_smul U).comp
      ((continuous_apply i).prodMk (continuous_const
        (y := (M.sheaf (functionsSheaf S)).restrict h (delta (e i)))))).congr fun a => ?_
    exact (Fintype.linearCombination_apply _ _ _).symm
  · exact continuous_pi fun i => continuous_value' le_rfl _

/-- A map from the pullback of the covering `M` to the covering `N`. -/
structure Map (f : CSManifold.Hom T S) (M : FiniteCovering S) (N : FiniteCovering T) where
  /-- The map of the fibres. -/
  app : ∀ t, M.fibre (f t) → N.fibre t
  isSection : ∀ {V : Opens S.space} {U : Opens T.space} (h : U ≤ Opens.comap f.toContinuousMap V)
    {σ : ∀ s : V, M.fibre s}, M.IsSection σ → N.IsSection fun t : U => app t (σ ⟨f t, h t.2⟩)

namespace Map

variable {M : FiniteCovering S} {N : FiniteCovering T} (r : Map f M N)

/-- The image of a section. -/
def onSection {V : Opens S.space} {U : Opens T.space} (h : U ≤ Opens.comap f.toContinuousMap V)
    (σ : M.Section V) : N.Section U :=
  ⟨_, r.isSection h σ.2⟩

variable {r}

/-- For a covering that is the pullback of another one, its sections are locally pullbacks. -/
theorem exists_onSection (hr : ∀ t, Function.Surjective (r.app t)) {V : Opens S.space}
    {U : Opens T.space} (h : U ≤ Opens.comap f.toContinuousMap V) (ν : N.Section U) {t : T.space}
    (ht : t ∈ U) : ∃ (V' : Opens S.space) (_ : V' ≤ V) (σ : M.Section V') (W : Opens T.space)
      (h : W ≤ Opens.comap f.toContinuousMap V') (hW : W ≤ U), t ∈ W ∧
        r.onSection h σ = ν.restrict hW := by
  obtain ⟨V', hV, n, e, he, hb⟩ := M.exists_frame (f t)
  obtain ⟨m, hm⟩ := hr t (ν.1 ⟨t, ht⟩)
  obtain ⟨i, hi⟩ := (hb ⟨f t, hV⟩).2 m
  let σ : M.Section (V' ⊓ V) := ⟨_, M.isSection_restrict inf_le_left (he i)⟩
  let O : Opens T.space := Opens.comap f.toContinuousMap V' ⊓ U
  have hO : O ≤ Opens.comap f.toContinuousMap (V' ⊓ V) := fun t ht => ⟨ht.1, h ht.2⟩
  obtain ⟨W, hW, h'⟩ := N.eq_near (r.onSection hO σ).2
    (N.isSection_restrict (inf_le_right : O ≤ _) ν.2) ⟨t, hV, ht⟩ ((congrArg (r.app t) hi).trans hm)
  exact ⟨_, inf_le_right, σ, O ⊓ W, inf_le_left.trans hO, inf_le_left.trans inf_le_right,
    ⟨⟨hV, ht⟩, hW⟩, Subtype.ext (funext fun t => h' ⟨t, t.2.1⟩ t.2.2)⟩

theorem ext_onSection (hr : ∀ t, Function.Surjective (r.app t)) {A : ModuleSheaf T}
    {V : Opens S.space} {U : Opens T.space} (h : U ≤ Opens.comap f.toContinuousMap V)
    {x y : (N.sheaf A).sections U} (hxy : ∀ (V' : Opens S.space) (_ : V' ≤ V) (σ : M.Section V')
      (W : Opens T.space) (h : W ≤ Opens.comap f.toContinuousMap V') (hW : W ≤ U),
        value hW (r.onSection h σ) x = value hW (r.onSection h σ) y) : x = y := by
  refine ext_value fun W hW ν => A.ext_near fun t ht => ?_
  obtain ⟨V', hV, σ, W', h', hW', ht', e⟩ := exists_onSection hr (hW.trans h) ν ht
  refine ⟨W', hW', ht', ?_⟩
  rw [restrict_value, restrict_value, ← e]
  exact hxy V' hV σ W' h' _

/-- The pullback of a function on a covering does not depend on the choice of a section. -/
theorem restrict_pullback_congr (hr : ∀ t, Function.Injective (r.app t)) {V V₁ V₂ : Opens S.space}
    (x : (M.sheaf (functionsSheaf S)).sections V) (h₁ : V₁ ≤ V) (h₂ : V₂ ≤ V) {σ₁ : M.Section V₁}
    {σ₂ : M.Section V₂} {W : Opens T.space} {h : W ≤ Opens.comap f.toContinuousMap V₁}
    {h' : W ≤ Opens.comap f.toContinuousMap V₂} (e : r.onSection h σ₁ = r.onSection h' σ₂) :
    (functionsSheaf T).restrict h ((pullbackMap f).app V₁ (value h₁ σ₁ x)) =
      (functionsSheaf T).restrict h' ((pullbackMap f).app V₂ (value h₂ σ₂ x)) := by
  refine (functionsSheaf T).ext_near fun t ht => ?_
  obtain ⟨O, hO, hσ⟩ := M.eq_near (M.isSection_restrict (inf_le_left : V₁ ⊓ V₂ ≤ V₁) σ₁.2)
    (M.isSection_restrict inf_le_right σ₂.2) ⟨f t, h ht, h' ht⟩
      (hr t (congrFun (congrArg Subtype.val e) ⟨t, ht⟩))
  let V' : Opens S.space := V₁ ⊓ V₂ ⊓ O
  have h₁' : V' ≤ V₁ := inf_le_left.trans inf_le_left
  have h₂' : V' ≤ V₂ := inf_le_left.trans inf_le_right
  have hσ' : σ₁.restrict h₁' = σ₂.restrict h₂' := Subtype.ext (funext fun s => hσ ⟨s, s.2.1⟩ s.2.2)
  refine ⟨W ⊓ Opens.comap f.toContinuousMap V', inf_le_left, ⟨ht, ⟨h ht, h' ht⟩, hO⟩, ?_⟩
  have key : (pullbackMap f).app V' ((functionsSheaf S).restrict h₁' (value h₁ σ₁ x)) =
      (pullbackMap f).app V' ((functionsSheaf S).restrict h₂' (value h₂ σ₂ x)) := by
    rw [restrict_value, restrict_value, hσ']
  rw [(pullbackMap f).natural, (pullbackMap f).natural] at key
  have := congrArg ((functionsSheaf T).restrict (inf_le_right : W ⊓ Opens.comap _ V' ≤ _)) key
  rw [(functionsSheaf T).restrict_restrict, (functionsSheaf T).restrict_restrict] at this ⊢
  exact this

theorem existsUnique_pullback (hr : ∀ t, Function.Bijective (r.app t)) {V : Opens S.space}
    (x : (M.sheaf (functionsSheaf S)).sections V) {U : Opens T.space}
    (hU : U ≤ Opens.comap f.toContinuousMap V) (ν : N.Section U) :
    ∃! a : (functionsSheaf T).sections U, ∀ (V' : Opens S.space) (hV : V' ≤ V) (σ : M.Section V')
      (W : Opens T.space) (h : W ≤ Opens.comap f.toContinuousMap V') (hW : W ≤ U),
        r.onSection h σ = ν.restrict hW → (functionsSheaf T).restrict hW a =
          (functionsSheaf T).restrict h ((pullbackMap f).app V' (value hV σ x)) := by
  refine (functionsSheaf T).existsUnique_of_near (P := fun O hO a => ∀ (V' : Opens S.space)
    (hV : V' ≤ V) (σ : M.Section V') (W : Opens T.space)
      (h : W ≤ Opens.comap f.toContinuousMap V') (hW : W ≤ O),
        r.onSection h σ = ν.restrict (hW.trans hO) → (functionsSheaf T).restrict hW a =
          (functionsSheaf T).restrict h ((pullbackMap f).app V' (value hV σ x)))
    (fun {O O'} h hO a ha V' hV σ W h' hW e => ?_) (fun a ha V' hV σ W h' hW e => ?_) fun t ht => ?_
  · rw [(functionsSheaf T).restrict_restrict]
    exact ha V' hV σ W h' _ e
  · refine (functionsSheaf T).ext_near fun t ht => ?_
    obtain ⟨O, hO, ht', ha'⟩ := ha t (hW ht)
    refine ⟨W ⊓ O, inf_le_left, ⟨ht, ht'⟩, ?_⟩
    have h := ha' V' hV σ (W ⊓ O) (inf_le_left.trans h') inf_le_right
      (congrArg (fun ν => ν.restrict (inf_le_left : W ⊓ O ≤ W)) e)
    rw [(functionsSheaf T).restrict_restrict] at h ⊢
    exact h.trans ((functionsSheaf T).restrict_restrict _ _ _).symm
  · obtain ⟨V', hV, σ, W, h, hW, ht', e⟩ := exists_onSection (fun t => (hr t).2) hU ν ht
    refine ⟨W, hW, ht', ⟨(functionsSheaf T).restrict h ((pullbackMap f).app V' (value hV σ x)),
      fun V'' hV' σ' W' h' hW' e' => ?_⟩, fun W' h' a b ha hb => ?_⟩
    · rw [(functionsSheaf T).restrict_restrict]
      exact restrict_pullback_congr (fun t => (hr t).1) x hV hV'
        ((congrArg (fun ν => ν.restrict hW') e).trans e'.symm)
    · have h₁ := ha V' hV σ W' (h'.trans h) le_rfl (congrArg (fun ν => ν.restrict h') e)
      have h₂ := hb V' hV σ W' (h'.trans h) le_rfl (congrArg (fun ν => ν.restrict h') e)
      rw [(functionsSheaf T).restrict_refl] at h₁ h₂
      exact h₁.trans h₂.symm

/-- The pullback of functions on a covering along a morphism. -/
def pullbackFunctions (hr : ∀ t, Function.Bijective (r.app t)) {V : Opens S.space}
    (x : (M.sheaf (functionsSheaf S)).sections V) :
    (N.sheaf (functionsSheaf T)).sections (Opens.comap f.toContinuousMap V) :=
  ⟨fun j => (existsUnique_pullback hr x j.1.2 j.2).choose, fun U U' h ν =>
    (existsUnique_pullback hr x U'.2 (ν.restrict h)).choose_spec.2 _ fun V' hV σ W h' hW e => by
      rw [(functionsSheaf T).restrict_restrict]
      exact (existsUnique_pullback hr x U.2 ν).choose_spec.1 V' hV σ W h' _ e⟩

theorem restrict_value_pullback (hr : ∀ t, Function.Bijective (r.app t)) {V V' : Opens S.space}
    (x : (M.sheaf (functionsSheaf S)).sections V) (hV : V' ≤ V) {σ : M.Section V'}
    {U W : Opens T.space} {h : W ≤ Opens.comap f.toContinuousMap V'} (hW : W ≤ U)
    (hU : U ≤ Opens.comap f.toContinuousMap V) {ν : N.Section U}
    (e : r.onSection h σ = ν.restrict hW) :
    (functionsSheaf T).restrict hW (value hU ν (pullbackFunctions hr x)) =
      (functionsSheaf T).restrict h ((pullbackMap f).app V' (value hV σ x)) :=
  (existsUnique_pullback hr x hU ν).choose_spec.1 V' hV σ W h hW e

theorem value_pullback (hr : ∀ t, Function.Bijective (r.app t)) {V V' : Opens S.space}
    (x : (M.sheaf (functionsSheaf S)).sections V) (hV : V' ≤ V) (σ : M.Section V')
    {W : Opens T.space} (h : W ≤ Opens.comap f.toContinuousMap V')
    (hW : W ≤ Opens.comap f.toContinuousMap V) :
    value hW (r.onSection h σ) (pullbackFunctions hr x) =
      (functionsSheaf T).restrict h ((pullbackMap f).app V' (value hV σ x)) :=
  ((functionsSheaf T).restrict_refl W _).symm.trans (restrict_value_pullback hr x hV le_rfl hW rfl)

variable (r) in
/-- The pullback of functions on a covering along a morphism, as a map of families. -/
def pullback (hr : ∀ t, Function.Bijective (r.app t)) :
    BaseChange f (M.sheaf (functionsSheaf S)) (N.sheaf (functionsSheaf T)) where
  app V :=
    { toFun := pullbackFunctions hr
      map_zero' := ext_onSection (fun t => (hr t).2) le_rfl fun V' hV σ W h hW => by
        rw [value_pullback hr _ hV, map_zero, map_zero, map_zero, map_zero]
      map_add' := fun x y => ext_onSection (fun t => (hr t).2) le_rfl fun V' hV σ W h hW => by
        rw [value_pullback hr _ hV, map_add, map_add, map_add, map_add, value_pullback hr _ hV,
          value_pullback hr _ hV] }
  continuous V := continuous_induced_rng.2 (continuous_pi fun j =>
    (functionsSheaf T).continuous_of_near fun t ht => by
      obtain ⟨V', hV, σ, W, h, hW, ht', e⟩ := exists_onSection (fun t => (hr t).2) j.1.2 j.2 ht
      exact ⟨W, hW, ht', (((functionsSheaf T).continuous_restrict h).comp
        (((pullbackMap f).continuous V').comp (continuous_value' hV σ))).congr fun x =>
          (restrict_value_pullback hr x hV hW j.1.2 e).symm⟩)
  natural {V V'} h x := ext_onSection (fun t => (hr t).2) le_rfl fun O hO σ W h' hW =>
    (value_pullback hr _ hO σ h' hW).trans (value_pullback hr _ (hO.trans h) σ h' _).symm
  app_smul V a x := ext_onSection (fun t => (hr t).2) le_rfl fun V' hV σ W h hW => by
    refine (value_pullback hr _ hV σ h hW).trans ?_
    rw [value_smul, value_smul, (pullbackMap f).app_smul, (functionsSheaf T).restrict_smul,
      f.pullback_restrict, T.restrict_restrict]
    exact congrArg _ (value_pullback hr _ hV σ h hW).symm
  app_parity V x := ext_onSection (fun t => (hr t).2) le_rfl fun V' hV σ W h hW => by
    refine (value_pullback hr _ hV σ h hW).trans ?_
    rw [value_parity, value_parity, (pullbackMap f).app_parity, (functionsSheaf T).restrict_parity]
    exact congrArg _ (value_pullback hr _ hV σ h hW).symm

theorem pullback_delta (hr : ∀ t, Function.Bijective (r.app t)) {V : Opens S.space}
    (σ : M.Section V) : (r.pullback hr).app V (delta σ) = delta (r.onSection le_rfl σ) := by
  refine ext_onSection (fun t => (hr t).2) le_rfl fun V' hV τ W h hW =>
    (functionsSheaf T).ext_near fun t ht => ?_
  obtain ⟨O, hO, p, hs, hp⟩ := agree_near τ (σ.restrict hV) (h ht)
  have hO' : W ⊓ Opens.comap f.toContinuousMap O ≤ Opens.comap f.toContinuousMap O := inf_le_right
  refine ⟨W ⊓ Opens.comap f.toContinuousMap O, inf_le_left, ⟨ht, hs⟩, ?_⟩
  rw [restrict_value, restrict_value]
  refine (value_pullback hr (delta σ) (hO.trans hV) (τ.restrict hO) hO' _).trans ?_
  rw [value_delta σ (hO.trans hV) (τ.restrict hO) hp, pullbackMap_truthValue, restrict_truthValue]
  exact (value_delta (r.onSection le_rfl σ) _ (r.onSection hO' (τ.restrict hO))
    fun t => (hr t).1.eq_iff.trans (hp ⟨f t, t.2.2⟩)).symm

theorem isPullback_pullback (hr : ∀ t, Function.Bijective (r.app t)) :
    (r.pullback hr).IsPullback := by
  refine BaseChange.isPullback_of_frames _ fun t => ?_
  obtain ⟨V, hV, n, e, he, hb⟩ := M.exists_frame (f t)
  have h := isFrame_delta (e := fun i => r.onSection le_rfl ⟨e i, he i⟩)
    fun t => (hr t).comp (hb ⟨f t, t.2⟩)
  refine ⟨V, Fin n, inferInstance, _, hV, isFrame_delta (e := fun i => ⟨e i, he i⟩) hb, ?_⟩
  refine Eq.mp (congrArg _ (funext fun i => ?_)) h
  exact (pullback_delta hr _).symm

end Map

end FurtherTheory.FiniteCovering

end
