/-
The value of a capped system: the composite along any schedule that starts below the surface.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Schedules
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Values of capped systems

Below the surface the class of the empty link starts the composite of slabs and insertions along a
schedule.  With the Koszul sign it gives one class of the link at the last height, whatever the
schedule, multilinear in the inserted classes, which may be given at any heights of their caps.

## Main definitions and results

* `CappedSystem.IsRun`, `CappedSystem.exists_run`: schedules from below the surface exist.
* `CappedSystem.value`: the value, a multilinear map.
* `CappedSystem.value_eq`: every run computes it.
* `CappedSystem.value_sectMove`: it depends on the classes only up to their moves along the caps.
-/

open Set Filter
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

theorem SpaceLink.eq_of_empty {L M : SpaceLink} (hL : L.1 = 0) (hM : M.1 = 0) : L = M := by
  obtain ⟨n, L⟩ := L
  obtain ⟨m, M⟩ := M
  obtain rfl : n = 0 := hL
  obtain rfl : m = 0 := hM
  exact congrArg _ (Knot.Link.ext fun i => i.elim0)

/-- A path that misses the family carries the class of the empty link to itself. -/
theorem BallProduct.pathMap_one {k : Type} [Field k] {A : SpaceTheory k} (B : BallProduct A)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {γ : ℝ → Q}
    (hγ : W.IsTransversal γ) (he : ∀ t x, (γ t, x) ∉ W.carrier) {L M : SpaceLink} (hL : L.1 = 0)
    (hM : M.1 = 0) (h₀ : W.IsLevelLink (γ 0) L) (h₁ : W.IsLevelLink (γ 1) M) :
    A.pathMap hγ h₀ h₁ 0 (B.one L hL) = B.one M hM := by
  obtain rfl := SpaceLink.eq_of_empty hL hM
  have hC : W.IsPathCobordism γ (L := L) (M := L) (Knot.LinkCobordism.cylinder L.2) := by
    have hempty : ∀ z : R3 × ℝ, z.1 ∉ L.2.carrier := fun z hz => by
      obtain ⟨i, -⟩ := mem_iUnion.1 hz
      exact (hL ▸ i : Fin 0).elim0
    exact ⟨Set.ext fun z => ⟨fun hz => absurd hz (hempty z), fun hz => absurd hz (he _ _)⟩,
      fun V φ hφ r hr => absurd (hφ.mapsTo hr) (hempty _)⟩
  rw [A.pathMap_eq _ h₀ h₁ hC, A.map_cylinder']
  rfl

namespace CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [hdec : DecidableEq ι]
  (X : CappedSystem P ι) {p : P} {τ : ℝ}

/-- The schedule starts below the surface, with all the points still to be inserted. -/
def IsRun [Fintype ι] (p : P) (τ : ℝ) (a : ι → ℝ) (t : ℝ) (l : List ι) : Prop :=
  X.IsSchedule p a Finset.univ t l τ ∧ ∀ s ≤ t, ∀ x, ((p, s), x) ∉ (X.family Finset.univ).carrier

/-- A level without points has the empty link. -/
theorem link_fst_eq_zero {J : Finset ι} {q : P × ℝ} (h : X.IsLevel J q)
    (he : ∀ x, (q, x) ∉ (X.family J).carrier) : (X.link h).1 = 0 := by
  by_contra hne
  exact he ((X.link h).2 ⟨0, Nat.pos_of_ne_zero hne⟩ 0)
    ((Set.ext_iff.1 (X.isLevelLink_link h).1 _).1 (mem_iUnion.2 ⟨_, 0, rfl⟩))

theorem IsRun.link_fst_eq_zero [Fintype ι] {a : ι → ℝ} {t : ℝ} {l : List ι}
    (h : X.IsRun p τ a t l) : (X.link h.1.start).1 = 0 :=
  X.link_fst_eq_zero h.1.start (h.2 t le_rfl)

theorem exists_run [Fintype ι] [FiniteDimensional ℝ P] (hτ : X.IsLevel ∅ (p, τ)) :
    ∃ (a : ι → ℝ) (t : ℝ) (l : List ι),
      (∀ i, (p, a i) ∈ (X.sect i).dom) ∧ X.IsRun p τ a t l := by
  obtain ⟨U, hU, t₀, ht₀⟩ := X.exists_empty' p
  obtain ⟨b, hb⟩ := (Set.finite_range fun i => X.height i p).bddBelow
  set t := min t₀ (min b (τ - 1))
  have hdom : ∀ s ≤ t, (p, s) ∈ (X.family Finset.univ).dom := fun s hs => (X.dom_family' _ _).2
    ⟨fun i _ => lt_of_le_of_lt
      ((hs.trans ((min_le_right _ _).trans (min_le_left _ _))).trans (hb ⟨i, rfl⟩))
      (lt_add_of_pos_right _ (X.cap_pos' i p)), fun i hi => absurd (Finset.mem_univ i) hi⟩
  have hempty : ∀ s ≤ t, ∀ x, ((p, s), x) ∉ (X.family Finset.univ).carrier := fun s hs x =>
    ht₀ p (mem_of_mem_nhds hU) s (hs.trans (min_le_left _ _)) _ x (hdom s hs)
  obtain ⟨a, l, hs, ha⟩ := X.exists_isSchedule hτ Finset.univ
    ⟨hdom t le_rfl, hdom t le_rfl, fun U g _ x hx => absurd hx.2 (hempty t le_rfl x)⟩
    (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (sub_one_lt τ))
  exact ⟨a, t, l, ha, hs, hempty⟩

variable [FiniteDimensional ℝ P] {k : Type} [Field k] {A : SpaceTheory k} (B : BallProduct A)
  {d : ι → ℤ}

omit [FiniteDimensional ℝ P] in
/-- A path below the surface carries the class of the empty link to itself. -/
theorem slab_one [Fintype ι] {J : Finset ι} {t t' : ℝ} (h : t' ≤ t)
    (he : ∀ s ≤ t, ∀ x, ((p, s), x) ∉ (X.family J).carrier) (hJ' : X.IsLevel J (p, t'))
    (hJ : X.IsLevel J (p, t)) :
    X.slab A h hJ' hJ 0 (B.one _ (X.link_fst_eq_zero hJ' (he t' h))) =
      B.one _ (X.link_fst_eq_zero hJ (he t le_rfl)) := by
  refine B.pathMap_one _ (fun u x => ?_) _ _ _ _
  rw [slabPath_eq]
  refine he _ ?_ x
  simp only [slabHeight]
  nlinarith [(restProfile_mem_Icc u).2]

variable {a : ι → ℝ} (ha : ∀ i, (p, a i) ∈ (X.sect i).dom)

/-- A composite depends only on the classes at the points of its list. -/
theorem fold_congr_classes : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ}
    (hs : X.IsSchedule p a J t l τ) {v v' : ∀ i, A.space (X.sectLink (ha i)) (d i)}
    (_ : ∀ i ∈ l, v i = v' i) {n m : ℤ} (e : n + (l.map d).sum = m),
    X.fold B ha v J t l τ hs e = X.fold B ha v' J t l τ hs e
  | _, _, [], _, _, _, _, _, _, _, _ => rfl
  | _, _, i :: l, _, hs, v, v', h, n, m, e => by
    simp only [fold]
    rw [fold_congr_classes hs.2.2.2.2.2 (fun j hj => h j (List.mem_cons_of_mem i hj)),
      h i List.mem_cons_self]

/-- A composite is additive in each class. -/
theorem fold_update_add : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ}
    (hs : X.IsSchedule p a J t l τ) (v : ∀ i, A.space (X.sectLink (ha i)) (d i)) {j : ι}
    (x y : A.space (X.sectLink (ha j)) (d j)) (_ : j ∈ l) {n m : ℤ} (e : n + (l.map d).sum = m),
    X.fold B ha (Function.update v j (x + y)) J t l τ hs e =
      X.fold B ha (Function.update v j x) J t l τ hs e +
        X.fold B ha (Function.update v j y) J t l τ hs e
  | _, _, [], _, _, _, _, _, _, h, _, _, _ => absurd h List.not_mem_nil
  | _, _, i :: l, _, hs, v, j, x, y, h, n, m, e => by
    simp only [fold]
    by_cases hij : j = i
    · subst hij
      have hc : ∀ z, ∀ q ∈ l, Function.update v j z q = v q := fun z q hq =>
        Function.update_of_ne (fun h' : q = j => (List.nodup_cons.1 hs.nodup).1 (h' ▸ hq)) z v
      rw [X.fold_congr_classes B ha hs.2.2.2.2.2 (hc (x + y)),
        X.fold_congr_classes B ha hs.2.2.2.2.2 (hc x), X.fold_congr_classes B ha hs.2.2.2.2.2 (hc y)]
      simp [LinearMap.comp_add, LinearMap.add_comp]
    · rw [fold_update_add hs.2.2.2.2.2 v x y ((List.mem_cons.1 h).resolve_left hij)]
      simp [Function.update_of_ne (Ne.symm hij), LinearMap.add_comp]

/-- A composite is homogeneous in each class. -/
theorem fold_update_smul : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ}
    (hs : X.IsSchedule p a J t l τ) (v : ∀ i, A.space (X.sectLink (ha i)) (d i)) {j : ι}
    (c : k) (x : A.space (X.sectLink (ha j)) (d j)) (_ : j ∈ l) {n m : ℤ}
    (e : n + (l.map d).sum = m),
    X.fold B ha (Function.update v j (c • x)) J t l τ hs e =
      c • X.fold B ha (Function.update v j x) J t l τ hs e
  | _, _, [], _, _, _, _, _, _, h, _, _, _ => absurd h List.not_mem_nil
  | _, _, i :: l, _, hs, v, j, c, x, h, n, m, e => by
    simp only [fold]
    by_cases hij : j = i
    · subst hij
      have hc : ∀ z, ∀ q ∈ l, Function.update v j z q = v q := fun z q hq =>
        Function.update_of_ne (fun h' : q = j => (List.nodup_cons.1 hs.nodup).1 (h' ▸ hq)) z v
      rw [X.fold_congr_classes B ha hs.2.2.2.2.2 (hc (c • x)),
        X.fold_congr_classes B ha hs.2.2.2.2.2 (hc x)]
      simp [LinearMap.comp_smul, LinearMap.smul_comp]
    · rw [fold_update_smul hs.2.2.2.2.2 v c x ((List.mem_cons.1 h).resolve_left hij)]
      simp [Function.update_of_ne (Ne.symm hij), LinearMap.smul_comp]

variable [Fintype ι] {r : ι → ℕ} {m : ℤ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
theorem sum_run (d : ι → ℤ) {l : List ι} (hl : l.Nodup) (he : l.toFinset = Finset.univ)
    (e : ∑ i, d i = m) : 0 + (l.map d).sum = m := by
  rw [zero_add, ← List.sum_toFinset d hl, he, e]

/-- The signed composite of a run on the class of the empty link, for classes given at the heights
`a`. -/
def runValue {a' : ι → ℝ} (ha' : ∀ i, (p, a' i) ∈ (X.sect i).dom) {t : ℝ} {l : List ι}
    (h : X.IsRun p τ a' t l) (r : ι → ℕ) (e : ∑ i, d i = m) :
    MultilinearMap k (fun i => A.space (X.sectLink (ha i)) (d i))
      (A.space (X.link h.1.finish) m) where
  toFun v := ((-1 : k) ^ koszulExp d r l) •
    X.fold B ha' (fun i => X.sectMove A (ha i) (ha' i) (d i) (v i)) Finset.univ t l τ h.1
      (sum_run d h.1.nodup h.1.toFinset_eq.2 e) (B.one _ h.link_fst_eq_zero)
  map_update_add' v i x y := by
    rename_i inst
    obtain rfl : inst = hdec := Subsingleton.elim _ _
    simp only [Function.apply_update (fun i => X.sectMove A (ha i) (ha' i) (d i)), map_add,
      X.fold_update_add B ha' h.1 _ _ _ ((h.1.mem_iff i).2 (Finset.mem_univ i)),
      LinearMap.add_apply, smul_add]
  map_update_smul' v i c x := by
    rename_i inst
    obtain rfl : inst = hdec := Subsingleton.elim _ _
    simp only [Function.apply_update (fun i => X.sectMove A (ha i) (ha' i) (d i)), map_smul,
      X.fold_update_smul B ha' h.1 _ _ _ ((h.1.mem_iff i).2 (Finset.mem_univ i)),
      LinearMap.smul_apply, smul_comm c]

/-- **All runs have one value.** -/
theorem runValue_eq {a₁ a₂ : ι → ℝ} (ha₁ : ∀ i, (p, a₁ i) ∈ (X.sect i).dom)
    (ha₂ : ∀ i, (p, a₂ i) ∈ (X.sect i).dom) {t₁ t₂ : ℝ} {l₁ l₂ : List ι}
    (h₁ : X.IsRun p τ a₁ t₁ l₁) (h₂ : X.IsRun p τ a₂ t₂ l₂) (hr : Function.Injective r)
    (e : ∑ i, d i = m) : X.runValue B ha ha₁ h₁ r e = X.runValue B ha ha₂ h₂ r e := by
  ext v
  set v₁ := fun i => X.sectMove A (ha i) (ha₁ i) (d i) (v i)
  set v₂ := fun i => X.sectMove A (ha i) (ha₂ i) (d i) (v i)
  have e₁ := sum_run d h₁.1.nodup h₁.1.toFinset_eq.2 e
  have e₂ := sum_run d h₂.1.nodup h₂.1.toFinset_eq.2 e
  set t := min t₁ t₂
  have h0 : ∀ s ≤ t, ∀ x, ((p, s), x) ∉ (X.family Finset.univ).carrier := fun s hs =>
    h₁.2 s (hs.trans (min_le_left _ _))
  have hlev : X.IsLevel Finset.univ (p, t) := by
    rcases min_choice t₁ t₂ with h | h <;> rw [show t = _ from h]
    exacts [h₁.1.start, h₂.1.start]
  have f₁ := h₁.1.of_le (min_le_left t₁ t₂) hlev
  have f₂ := h₂.1.of_le (min_le_right t₁ t₂) hlev
  have key := LinearMap.congr_fun (X.fold_independent B ha₁ v₁ ha₂ v₂ hr Finset.univ f₁ f₂
    (fun i _ => (X.sectMove_apply A (ha i) (ha₁ i) (ha₂ i) (d i) (v i)).symm) e₁ e₂)
    (B.one _ (X.link_fst_eq_zero hlev (h0 t le_rfl)))
  rw [X.fold_slab B ha₁ v₁ (min_le_left t₁ t₂) hlev h₁.1 f₁ e₁,
    X.fold_slab B ha₂ v₂ (min_le_right t₁ t₂) hlev h₂.1 f₂ e₂] at key
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, X.slab_one B _ h₁.2,
    X.slab_one B _ h₂.2] at key
  exact key

/-- The value of the system below a height, for classes at heights of the caps. -/
def value (hτ : X.IsLevel ∅ (p, τ)) (r : ι → ℕ) (e : ∑ i, d i = m) :
    MultilinearMap k (fun i => A.space (X.sectLink (ha i)) (d i)) (A.space (X.link hτ) m) :=
  let h := (X.exists_run hτ).choose_spec.choose_spec.choose_spec
  X.runValue B ha h.1 h.2 r e

/-- **Every run computes the value.** -/
theorem value_eq (hτ : X.IsLevel ∅ (p, τ)) (hr : Function.Injective r) (e : ∑ i, d i = m)
    {a' : ι → ℝ} (ha' : ∀ i, (p, a' i) ∈ (X.sect i).dom) {t : ℝ} {l : List ι}
    (h : X.IsRun p τ a' t l) : X.value B ha hτ r e = X.runValue B ha ha' h r e :=
  let h₀ := (X.exists_run hτ).choose_spec.choose_spec.choose_spec
  X.runValue_eq B ha h₀.1 ha' h₀.2 h hr e

/-- The value does not change when the classes move along their caps. -/
theorem value_sectMove (hτ : X.IsLevel ∅ (p, τ)) (hr : Function.Injective r) (e : ∑ i, d i = m)
    {a' : ι → ℝ} (ha' : ∀ i, (p, a' i) ∈ (X.sect i).dom)
    (v : ∀ i, A.space (X.sectLink (ha i)) (d i)) :
    X.value B ha' hτ r e (fun i => X.sectMove A (ha i) (ha' i) (d i) (v i)) =
      X.value B ha hτ r e v := by
  obtain ⟨a'', t, l, ha'', h⟩ := X.exists_run hτ
  rw [X.value_eq B ha' hτ hr e ha'' h, X.value_eq B ha hτ hr e ha'' h]
  simp only [runValue, MultilinearMap.coe_mk, X.sectMove_apply]

end CappedSystem

end Lasagna.GlTwo

end
