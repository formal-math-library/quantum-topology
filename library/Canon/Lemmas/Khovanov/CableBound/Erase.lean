/-
Erasing crossings with a fixed smoothing from a cube of circles given by a permutation.
-/
import Canon.Lemmas.Khovanov.CableBound.Moves
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Erasing crossings

Smooth some crossings of a cube given by a permutation in a fixed way and join every arc that
enters one of them to its successor.  The classes of arcs carry the cube of the remaining
crossings, and the circles of corresponding states match.  With a small circle at the erased
crossings this gives the moves in the form used for diagrams.

## Main definitions and results

* `KhovanovB.PermCube.Erasing`: the kept crossings and the smoothing of the others.
* `KhovanovB.PermCube.Erasing.cube`: the erased cube, with `isFace`.
* `KhovanovB.PermCube.Erasing.rank_eq_of_bigon`, `KhovanovB.PermCube.Erasing.rank_eq_of_curl`,
  `KhovanovB.PermCube.rank_erasing_eq_resolve`: bigons, curls and single smoothings.
-/

namespace KhovanovB

open Function Equiv CubeCommutes ReidemeisterII CubeFace

namespace PermCube

variable {n m : ℕ}

/-- A choice of crossings to keep and of the smoothings of all others. -/
structure Erasing (C : PermCube m) (n : ℕ) where
  /-- The kept crossings. -/
  keep : Fin n → Fin m
  keep_injective : Injective keep
  /-- The smoothings of the erased crossings. -/
  fixed : Fin m → Bool

namespace Erasing

variable {C : PermCube m} (E : Erasing C n)

/-- A state of the kept crossings as a state of all crossings. -/
noncomputable def ext (s : Fin n → Bool) : Fin m → Bool := Function.extend E.keep s E.fixed

theorem ext_keep (s : Fin n → Bool) (c : Fin n) : E.ext s (E.keep c) = s c :=
  E.keep_injective.extend_apply s E.fixed c

theorem ext_of_forall_ne (s : Fin n → Bool) {d : Fin m} (h : ∀ c, E.keep c ≠ d) :
    E.ext s d = E.fixed d :=
  Function.extend_apply' s E.fixed d fun ⟨c, hc⟩ => h c hc

theorem ext_update (s : Fin n → Bool) (c : Fin n) (b : Bool) :
    E.ext (update s c b) = update (E.ext s) (E.keep c) b := by
  funext d
  by_cases hd : ∃ c', E.keep c' = d
  · obtain ⟨c', rfl⟩ := hd
    rcases eq_or_ne c' c with rfl | h
    · rw [E.ext_keep, update_self, update_self]
    · rw [E.ext_keep, update_of_ne h, update_of_ne (E.keep_injective.ne h), E.ext_keep]
  · have h : ∀ c', E.keep c' ≠ d := fun c' hc => hd ⟨c', hc⟩
    rw [update_of_ne (h c).symm, E.ext_of_forall_ne _ h, E.ext_of_forall_ne _ h]

/-- The successor with every kept crossing smoothed by `0`. -/
noncomputable def base : Perm C.Pt := C.step (E.ext fun _ => false)

/-- An arc that enters a kept crossing. -/
def IsKept (x : C.Pt) : Prop := ∃ c b, C.mark (E.keep c, b) = x

theorem step_of_not_isKept {x : C.Pt} (hx : ¬ E.IsKept x) (s : Fin n → Bool) :
    C.step (E.ext s) x = E.base x := by
  by_cases hm : ∃ d, C.mark d = x
  · obtain ⟨⟨d, b⟩, rfl⟩ := hm
    have h : ∀ c, E.keep c ≠ d := fun c hc => hx ⟨c, b, by rw [hc]⟩
    rw [base, step_mark, step_mark, E.ext_of_forall_ne _ h, E.ext_of_forall_ne _ h]
  · rw [base, C.step_of_forall_ne _ fun d hd => hm ⟨d, hd⟩,
      C.step_of_forall_ne _ fun d hd => hm ⟨d, hd⟩]

theorem step_kept (s : Fin n → Bool) (c : Fin n) (b : Bool) :
    C.step (E.ext s) (C.mark (E.keep c, b)) = E.base (C.mark (E.keep c, b ^^ s c)) := by
  rw [base, step_mark, step_mark, E.ext_keep, E.ext_keep, Bool.xor_false]

/-- An arc that is not kept is joined to its successor. -/
def Link (x y : C.Pt) : Prop := ¬ E.IsKept x ∧ E.base x = y

/-- The classes of joined arcs. -/
abbrev Cls : Type := Quot E.Link

/-- The class of an arc. -/
def cls (x : C.Pt) : E.Cls := Quot.mk _ x

/-- `k` is the first kept arc from `x` onwards. -/
def Reaches (x k : C.Pt) : Prop :=
  ∃ i, (E.base^[i]) x = k ∧ E.IsKept k ∧ ∀ l < i, ¬ E.IsKept ((E.base^[l]) x)

/-- `k` is the last kept arc before `x`. -/
def ComesFrom (x k : C.Pt) : Prop :=
  ∃ i, (E.base^[i]) (E.base k) = x ∧ E.IsKept k ∧ ∀ l < i, ¬ E.IsKept ((E.base^[l]) (E.base k))

theorem reaches_iff_of_link {x y : C.Pt} (h : E.Link x y) (k : C.Pt) :
    E.Reaches x k ↔ E.Reaches y k := by
  obtain ⟨hx, rfl⟩ := h
  constructor
  · rintro ⟨i, hi, hk, hl⟩
    cases i with
    | zero => exact absurd ((show x = k from hi) ▸ hk) hx
    | succ i => exact ⟨i, by rwa [← iterate_succ_apply], hk, fun l hli => by
        rw [← iterate_succ_apply]; exact hl (l + 1) (by omega)⟩
  · rintro ⟨i, hi, hk, hl⟩
    refine ⟨i + 1, by rwa [iterate_succ_apply], hk, fun l hli => ?_⟩
    cases l with
    | zero => simpa using hx
    | succ l => rw [iterate_succ_apply]; exact hl l (by omega)

theorem comesFrom_iff_of_link {x y : C.Pt} (h : E.Link x y) (k : C.Pt) :
    E.ComesFrom x k ↔ E.ComesFrom y k := by
  obtain ⟨hx, rfl⟩ := h
  constructor
  · rintro ⟨i, hi, hk, hl⟩
    refine ⟨i + 1, by rw [iterate_succ_apply', hi], hk, fun l hli => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hli with h | rfl
    · exact hl l h
    · rwa [hi]
  · rintro ⟨i, hi, hk, hl⟩
    cases i with
    | zero => exact absurd (E.base.injective (show E.base k = E.base x by simpa using hi) ▸ hk) hx
    | succ i =>
      exact ⟨i, E.base.injective (by rw [← iterate_succ_apply' E.base]; exact hi), hk,
        fun l hli => hl l (by omega)⟩

theorem reaches_iff_of_cls_eq {x y : C.Pt} (h : E.cls x = E.cls y) (k : C.Pt) :
    E.Reaches x k ↔ E.Reaches y k := by
  have h' : Relation.EqvGen E.Link x y := Quot.eqvGen_exact h
  induction h' with
  | rel a b hab => exact E.reaches_iff_of_link hab k
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact (ih (Quot.eqvGen_sound (by assumption))).symm
  | trans a b c hab hbc ih ih' =>
    exact (ih (Quot.eqvGen_sound hab)).trans (ih' (Quot.eqvGen_sound hbc))

theorem comesFrom_iff_of_cls_eq {x y : C.Pt} (h : E.cls x = E.cls y) (k : C.Pt) :
    E.ComesFrom x k ↔ E.ComesFrom y k := by
  have h' : Relation.EqvGen E.Link x y := Quot.eqvGen_exact h
  induction h' with
  | rel a b hab => exact E.comesFrom_iff_of_link hab k
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact (ih (Quot.eqvGen_sound (by assumption))).symm
  | trans a b c hab hbc ih ih' =>
    exact (ih (Quot.eqvGen_sound hab)).trans (ih' (Quot.eqvGen_sound hbc))

theorem eq_of_cls_eq {x y : C.Pt} (hx : E.IsKept x) (hy : E.IsKept y) (h : E.cls x = E.cls y) :
    x = y := by
  obtain ⟨i, hi, -, hl⟩ := (E.reaches_iff_of_cls_eq h x).1 ⟨0, rfl, hx, fun l hl => by omega⟩
  cases i with
  | zero => exact hi.symm
  | succ i => exact absurd hy (hl 0 i.succ_pos)

theorem eq_of_cls_base_eq {x y : C.Pt} (hx : E.IsKept x) (hy : E.IsKept y)
    (h : E.cls (E.base x) = E.cls (E.base y)) : x = y := by
  obtain ⟨i, hi, -, hl⟩ := (E.comesFrom_iff_of_cls_eq h x).1 ⟨0, rfl, hx, fun l hl => by omega⟩
  cases i with
  | zero => exact E.base.injective hi
  | succ i =>
    refine absurd hy ?_
    have h2 : (E.base^[i]) (E.base x) = y :=
      E.base.injective (by rw [← iterate_succ_apply' E.base]; exact hi)
    rw [← h2]
    exact hl i (Nat.lt_succ_self i)

theorem exists_cls_base_eq {x : C.Pt} (hx : E.IsKept x) :
    ∃ y, E.IsKept y ∧ E.cls (E.base x) = E.cls y := by
  classical
  obtain ⟨p, hp, hper⟩ := E.base.injective.mem_periodicPts x
  have hex : ∃ i, E.IsKept ((E.base^[i]) (E.base x)) :=
    ⟨p - 1, by
      rw [← iterate_succ_apply]
      have e : (p - 1).succ = p := by omega
      rw [e, show (E.base^[p]) x = x from hper]
      exact hx⟩
  refine ⟨_, Nat.find_spec hex, ?_⟩
  suffices ∀ i, i ≤ Nat.find hex → E.cls (E.base x) = E.cls ((E.base^[i]) (E.base x)) from
    this _ le_rfl
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro hi
    exact (ih (by omega)).trans
      (Quot.sound ⟨Nat.find_min hex (by omega), by rw [iterate_succ_apply']⟩)

/-- The successor of a class. -/
noncomputable def flowFun (q : E.Cls) : E.Cls :=
  open Classical in if h : ∃ x, E.IsKept x ∧ E.cls x = q then E.cls (E.base h.choose) else q

theorem flowFun_cls {x : C.Pt} (hx : E.IsKept x) : E.flowFun (E.cls x) = E.cls (E.base x) := by
  have h : ∃ y, E.IsKept y ∧ E.cls y = E.cls x := ⟨x, hx, rfl⟩
  rw [flowFun, dif_pos h, E.eq_of_cls_eq h.choose_spec.1 hx h.choose_spec.2]

theorem flowFun_injective : Injective E.flowFun := by
  intro p q hpq
  by_cases hp : ∃ x, E.IsKept x ∧ E.cls x = p <;> by_cases hq : ∃ x, E.IsKept x ∧ E.cls x = q
  · obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := hq
    rw [E.flowFun_cls hx, E.flowFun_cls hy] at hpq
    rw [E.eq_of_cls_base_eq hx hy hpq]
  · obtain ⟨x, hx, rfl⟩ := hp
    rw [E.flowFun_cls hx, show E.flowFun q = q by rw [flowFun, dif_neg hq]] at hpq
    obtain ⟨y, hy, h⟩ := E.exists_cls_base_eq hx
    exact absurd ⟨y, hy, h.symm.trans hpq⟩ hq
  · obtain ⟨y, hy, rfl⟩ := hq
    rw [E.flowFun_cls hy, show E.flowFun p = p by rw [flowFun, dif_neg hp]] at hpq
    obtain ⟨z, hz, h⟩ := E.exists_cls_base_eq hy
    exact absurd ⟨z, hz, h.symm.trans hpq.symm⟩ hp
  · rwa [flowFun, dif_neg hp, flowFun, dif_neg hq] at hpq

/-- The classes form a finite type. -/
noncomputable instance : Fintype E.Cls := by
  classical exact Fintype.ofSurjective E.cls Quot.mk_surjective

/-- **The erased cube.** -/
noncomputable abbrev cube : PermCube n where
  Pt := E.Cls
  decidableEqPt := Classical.decEq _
  flow := Equiv.ofBijective E.flowFun (Finite.injective_iff_bijective.1 E.flowFun_injective)
  mark x := E.cls (C.mark (E.keep x.1, x.2))
  mark_injective x y h := by
    have h1 := C.mark_injective (E.eq_of_cls_eq ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ h)
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext (E.keep_injective h1.1) h1.2

theorem flow_cls {x : C.Pt} (hx : E.IsKept x) : E.cube.flow (E.cls x) = E.cls (E.base x) :=
  E.flowFun_cls hx

theorem flow_cls_of_forall {q : E.Cls} (h : ∀ x, E.IsKept x → E.cls x ≠ q) :
    E.cube.flow q = q :=
  dif_neg fun ⟨x, hx, hq⟩ => h x hx hq

theorem cube_step_kept (s : Fin n → Bool) {x : C.Pt} (hx : E.IsKept x) :
    E.cube.step s (E.cls x) = E.cls (C.step (E.ext s) x) := by
  obtain ⟨c, b, rfl⟩ := hx
  rw [E.step_kept]
  exact (E.cube.step_mark s c b).trans (E.flow_cls ⟨_, _, rfl⟩)

theorem cube_step_of_forall (s : Fin n → Bool) {q : E.Cls}
    (h : ∀ x, E.IsKept x → E.cls x ≠ q) : E.cube.step s q = q := by
  refine (E.cube.step_of_forall_ne s fun d hd => ?_).trans (E.flow_cls_of_forall h)
  exact h _ ⟨d.1, d.2, rfl⟩ hd

theorem sameCycle_of_cls_eq (s : Fin n → Bool) {x y : C.Pt} (h : E.cls x = E.cls y) :
    (C.step (E.ext s)).SameCycle x y := by
  have h' : Relation.EqvGen E.Link x y := Quot.eqvGen_exact h
  induction h' with
  | rel a b hab => exact ⟨1, by rw [zpow_one, E.step_of_not_isKept hab.1, hab.2]⟩
  | refl a => exact Perm.SameCycle.refl _ a
  | symm a b _ ih => exact (ih (Quot.eqvGen_sound (by assumption))).symm
  | trans a b c hab hbc ih ih' =>
    exact (ih (Quot.eqvGen_sound hab)).trans (ih' (Quot.eqvGen_sound hbc))

/-- **The circles of the erased cube.** -/
theorem circ_iff (s : Fin n → Bool) (x y : C.Pt) :
    E.cube.circ s (E.cls x) = E.cube.circ s (E.cls y) ↔
      C.circ (E.ext s) x = C.circ (E.ext s) y := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := ((E.cube.circ_eq_iff).1 h).exists_nat_pow_eq
    rw [C.circ_eq_iff]
    suffices ∀ (i : ℕ) (x y : C.Pt), (E.cube.step s ^ i) (E.cls x) = E.cls y →
        (C.step (E.ext s)).SameCycle x y from this i x y hi
    intro i
    induction i with
    | zero => exact fun x y hi => E.sameCycle_of_cls_eq s hi
    | succ i ih =>
      intro x y hi
      rw [pow_succ, Perm.mul_apply] at hi
      by_cases hk : ∃ z, E.IsKept z ∧ E.cls z = E.cls x
      · obtain ⟨z, hz, hzx⟩ := hk
        rw [← hzx, E.cube_step_kept s hz] at hi
        exact ((E.sameCycle_of_cls_eq s hzx.symm).trans ⟨1, by simp⟩).trans (ih _ _ hi)
      · rw [E.cube_step_of_forall s fun z hz he => hk ⟨z, hz, he⟩] at hi
        exact ih _ _ hi
  · intro h
    obtain ⟨i, hi⟩ := ((C.circ_eq_iff).1 h).exists_nat_pow_eq
    rw [E.cube.circ_eq_iff]
    subst hi
    clear h
    induction i with
    | zero => exact Perm.SameCycle.refl _ _
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      refine ih.trans ?_
      set z := (C.step (E.ext s) ^ i) x
      by_cases hz : E.IsKept z
      · rw [← E.cube_step_kept s hz]
        exact ⟨1, by simp⟩
      · rw [E.step_of_not_isKept hz]
        exact (show E.cls z = E.cls (E.base z) from Quot.sound ⟨hz, rfl⟩) ▸
          Perm.SameCycle.refl _ _

/-- A chosen arc in each class. -/
noncomputable def rep : E.Cls → C.Pt := surjInv Quot.mk_surjective

theorem cls_rep (q : E.Cls) : E.cls (E.rep q) = q := surjInv_eq Quot.mk_surjective q

/-- **The erased cube is a face**, along any choice of an arc in each class. -/
theorem isFace {r : E.Cls → C.Pt} (hr : ∀ q, E.cls (r q) = q) :
    IsFace E.cube.circ E.cube.fst E.cube.snd C.circ C.fst C.snd E.keep E.ext r ∅ where
  surj := E.cube.circ_surjective
  surj' s := C.circ_surjective _
  inj := E.keep_injective
  ext_apply := E.ext_keep
  ext_update := E.ext_update
  ext_off s t d h := by rw [E.ext_of_forall_ne s h, E.ext_of_forall_ne t h]
  iff s p q := by rw [← E.circ_iff, hr, hr]
  cover s x _ := ⟨E.cls x, C.circ_eq_iff.2 (E.sameCycle_of_cls_eq s (hr _).symm)⟩
  spect s w hw := absurd hw (Set.notMem_empty w)
  notMem x := Set.notMem_empty _
  marked s c := Or.inl ⟨C.circ_eq_iff.2 (E.sameCycle_of_cls_eq s (hr _).symm),
    C.circ_eq_iff.2 (E.sameCycle_of_cls_eq s (hr _).symm)⟩

/-- The circles of corresponding states match along the arcs. -/
theorem matches_cube (s : Fin n → Bool) :
    KhovanovR3.Matches (Y := C.Pt) id E.cls (C.circ (E.ext s)) (E.cube.circ s) :=
  ⟨fun x => ⟨x, rfl⟩, fun q => ⟨E.rep q, by rw [E.cls_rep]⟩,
    fun x y => (E.circ_iff s x y).symm⟩

/-- A small circle of two arcs at two crossings gives a bigon. -/
theorem isBigon_of_small {a b : Fin m} (hab : a ≠ b) {W : Set C.Pt} {A B : C.Pt}
    (hW : W.Nonempty) (hA : A ∉ W) (hB : B ∉ W)
    (hsmall : ∀ s, s a = true → s b = false → ∀ x ∈ W, ∀ y, C.circ s x = C.circ s y ↔ y ∈ W)
    (hpq_a : (C.fst a ∈ W ∧ C.snd a = A) ∨ (C.snd a ∈ W ∧ C.fst a = A))
    (hpq_b : (C.fst b ∈ W ∧ C.snd b = B) ∨ (C.snd b ∈ W ∧ C.fst b = B))
    (hpq : ∀ c, c ≠ a → c ≠ b → C.fst c ∉ W ∧ C.snd c ∉ W) :
    IsBigon C.circ C.fst C.snd a b W A B := by
  have hb : ∀ s, s a = true → s b = false →
      (∀ u, u ∉ W → ∀ v, v ∉ W →
        (C.circ (update s b true) u = C.circ (update s b true) v ↔ C.circ s u = C.circ s v)) ∧
      ∀ w ∈ W, C.circ (update s b true) w = C.circ (update s b true) B := fun s hsa hsb => by
    refine absorb_of_refines ((C.mergeOrSplit hsb).merge fun he => ?_) (hsmall s hsa hsb) hpq_b
    rcases hpq_b with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · exact hB (hq ▸ (hsmall s hsa hsb _ hp _).1 he)
    · exact hB (hp ▸ (hsmall s hsa hsb _ hq _).1 he.symm)
  have ha : ∀ s, s a = true → s b = false →
      (∀ u, u ∉ W → ∀ v, v ∉ W →
        (C.circ (update s a false) u = C.circ (update s a false) v ↔ C.circ s u = C.circ s v)) ∧
      ∀ w ∈ W, C.circ (update s a false) w = C.circ (update s a false) A := fun s hsa hsb => by
    have e : update (update s a false) a true = s := by
      rw [update_idem, ← hsa, update_eq_self]
    have hMS := C.mergeOrSplit (s := update s a false) (c := a) (update_self a false s)
    rw [e] at hMS
    refine absorb_of_refines ?_ (hsmall s hsa hsb) hpq_a
    rcases hMS with h | h
    · refine absurd h.2.1 fun he => ?_
      rcases hpq_a with ⟨hp, hq⟩ | ⟨hq, hp⟩
      · exact hA (hq ▸ (hsmall s hsa hsb _ hp _).1 he)
      · exact hA (hp ▸ (hsmall s hsa hsb _ hq _).1 he.symm)
    · exact h
  exact ⟨C.circ_surjective, hab, hW, hA, hB, hsmall, fun s h1 h2 => (hb s h1 h2).1,
    fun s h1 h2 => (hb s h1 h2).2, fun s h1 h2 => (ha s h1 h2).1, fun s h1 h2 => (ha s h1 h2).2,
    hpq, hpq_a, hpq_b⟩

/-- A set of arcs through which every successor stays is a circle as soon as it is one cycle. -/
theorem small_of_cycle {s : Fin m → Bool} {W : Set C.Pt} (hWs : ∀ x ∈ W, C.step s x ∈ W)
    (hW1 : ∀ x ∈ W, ∀ y ∈ W, (C.step s).SameCycle x y) :
    ∀ x ∈ W, ∀ y, C.circ s x = C.circ s y ↔ y ∈ W := by
  intro x hx y
  rw [C.circ_eq_iff]
  refine ⟨fun h => ?_, hW1 x hx y⟩
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => exact hx
  | succ i ih => rw [pow_succ', Perm.mul_apply]; exact hWs _ ih

/-- **Erasing a bigon keeps the rank.** -/
theorem rank_eq_of_bigon {a b : Fin m} (hm : m = n + 2) (hab : a ≠ b)
    (hcases : ∀ d, d = a ∨ d = b ∨ ∃ c, E.keep c = d) (hne : ∀ c, E.keep c ≠ a ∧ E.keep c ≠ b)
    (ha : E.fixed a = false) (hb : E.fixed b = true) {W : Set C.Pt} {A B : C.Pt}
    (hW : W.Nonempty) (hA : A ∉ W) (hB : B ∉ W)
    (hWs : ∀ s, s a = true → s b = false → ∀ x ∈ W, C.step s x ∈ W)
    (hW1 : ∀ s, s a = true → s b = false → ∀ x ∈ W, ∀ y ∈ W, (C.step s).SameCycle x y)
    (hpq_a : (C.fst a ∈ W ∧ C.snd a = A) ∨ (C.snd a ∈ W ∧ C.fst a = A))
    (hpq_b : (C.fst b ∈ W ∧ C.snd b = B) ∨ (C.snd b ∈ W ∧ C.fst b = B))
    (hpq : ∀ c, c ≠ a → c ≠ b → C.fst c ∉ W ∧ C.snd c ∉ W) (i k : ℤ) :
    C.rank i k = E.cube.rank i k :=
  rank_eq_of_isBigon hm
    (isBigon_of_small hab hW hA hB
      (fun s h1 h2 => small_of_cycle (hWs s h1 h2) (hW1 s h1 h2)) hpq_a hpq_b hpq)
    (E.isFace E.cls_rep) (fun s => (E.ext_of_forall_ne s fun c => (hne c).1).trans ha)
    (fun s => (E.ext_of_forall_ne s fun c => (hne c).2).trans hb) hcases hne i k

/-- **Erasing a curl moves the bidegree by `(1, 3)`.**  The crossing `κ` is erased with the
smoothing that leaves no small circle. -/
theorem rank_eq_of_curl {κ : Fin m} (hm : m = n + 1)
    (hcases : ∀ d, d = κ ∨ ∃ c, E.keep c = d) (hne : ∀ c, E.keep c ≠ κ) {W : Set C.Pt} {Z : C.Pt}
    (hW : W.Nonempty) (hZ : Z ∉ W) (hWZ : ∀ x ∈ W, E.cls x = E.cls Z)
    (hWs : ∀ s, s κ = (!E.fixed κ) → ∀ x ∈ W, C.step s x ∈ W)
    (hW1 : ∀ s, s κ = (!E.fixed κ) → ∀ x ∈ W, ∀ y ∈ W, (C.step s).SameCycle x y)
    (hpq_κ : (C.fst κ ∈ W ∧ C.snd κ = Z) ∨ (C.snd κ ∈ W ∧ C.fst κ = Z))
    (hpq : ∀ c, C.fst (E.keep c) ∉ W ∧ C.snd (E.keep c) ∉ W) (i k : ℤ) :
    C.rank i k = E.cube.rank (if E.fixed κ then i + 1 else i - 1)
      (if E.fixed κ then k + 3 else k - 3) := by
  classical
  let r : E.Cls → C.Pt := fun q => if E.rep q ∈ W then Z else E.rep q
  have hr : ∀ q, E.cls (r q) = q := fun q => by
    by_cases hq : E.rep q ∈ W
    · simp only [r, if_pos hq, ← hWZ _ hq, E.cls_rep]
    · simp only [r, if_neg hq, E.cls_rep]
  have key : ∀ b, E.fixed κ = (!b) → IsCurl E.cube.circ E.cube.fst E.cube.snd C.circ C.fst C.snd
      E.keep κ (fun t s => update (E.ext s) κ t) r W Z b := by
    intro b hb
    have he : (fun s => update (E.ext s) κ (!b)) = E.ext := funext fun s => by
      rw [← hb, ← E.ext_of_forall_ne s hne, update_eq_self]
    exact
    { face := by
        show IsFace _ _ _ _ _ _ _ (fun s => update (E.ext s) κ (!b)) _ _
        rw [he]; exact E.isFace hr
      ext_κ := fun t s => update_self (f := E.ext s) κ t
      ext_j := fun t s c => by rw [update_of_ne (hne c), E.ext_keep]
      cases := hcases
      surj' := fun s => C.circ_surjective _
      nonempty := hW
      Z_notMem := hZ
      notMem := fun q => by by_cases hq : E.rep q ∈ W <;> simp [r, hq, hZ]
      small := fun s => small_of_cycle (hWs _ (by rw [update_self, hb, Bool.not_not]))
        (hW1 _ (by rw [update_self, hb, Bool.not_not]))
      pq_κ := hpq_κ
      pq_other := hpq }
  cases hf : E.fixed κ
  · exact rank_eq_of_isCurl_true hm (key true hf) i k
  · exact rank_eq_of_isCurl_false hm (key false hf) i k

end Erasing

/-- Erasing one crossing is smoothing it. -/
theorem rank_erasing_eq_resolve (C : PermCube (n + 1)) (c : Fin (n + 1)) (b : Bool) (i k : ℤ) :
    (Erasing.cube (C := C) ⟨c.succAbove, Fin.succAbove_right_injective, fun _ => b⟩).rank i k =
      (C.resolve c b).rank i k := by
  set E : Erasing C n := ⟨c.succAbove, Fin.succAbove_right_injective, fun _ => b⟩
  refine (rank_congr (C.resolve c b) E.cube (Equiv.refl _) (Y := C.Pt) id E.cls
    (fun s => ?_) i k).symm
  have he : E.ext s = Fin.insertNth c b s := by
    funext d
    rcases Fin.eq_self_or_eq_succAbove c d with rfl | ⟨d', rfl⟩
    · rw [Fin.insertNth_apply_same, E.ext_of_forall_ne s fun c' => Fin.succAbove_ne d c']
    · exact (E.ext_keep s d').trans
        (Fin.insertNth_apply_succAbove (α := fun _ => Bool) c b s d').symm
  refine ⟨fun x => ⟨x, rfl⟩, (E.matches_cube s).cover', fun x y => ?_⟩
  exact (C.circ_resolve_eq_iff c b s x y).trans
    ((E.circ_iff s x y).trans (by rw [he])).symm

end PermCube

end KhovanovB
