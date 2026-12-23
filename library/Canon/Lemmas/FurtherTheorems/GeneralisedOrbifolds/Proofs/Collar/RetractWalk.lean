/-
Retractions that walk through a coloured system.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.Slide

/-!
# Retractions that walk through a coloured system

Let the colours of a system of tetrahedra be retracts of those of a second one.  Both systems have
one map if the coupons of the second one become those of the first one extended by zero, one after
the other: at every tetrahedron where the coupon is not extended there is a face such that it
becomes so when the idempotent of this face is composed with it, and the tetrahedron beyond this
face comes earlier.  The idempotent of the face then slides from there to the tetrahedron.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.faceIdem`: the idempotent of one face.
* `FurtherTheorems.GeneralisedOrbifolds.extension`: a coupon extended by zero.
* `FurtherTheorems.GeneralisedOrbifolds.passed`: a coupon composed with the idempotent of one face.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isGraphMap_iff_of_rank`: both systems have one map.
-/

open CategoryTheory MonoidalCategory DGGPR DefectTQFT DefectTQFT.TetraSystem
open scoped Manifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {W : Type} [TopologicalSpace W]
  {B : Set W} {T : TetraSystem W B} {d d' : T.DualData C} (R : ∀ a, Retract (d.obj a) (d'.obj a))

open Classical in
/-- The idempotent of the big colour of the face `b`, and the identities of the other faces. -/
def faceIdem (b a : Fin T.card × Fin 4) : d'.obj a ⟶ d'.obj a :=
  if a = b then (R a).r ≫ (R a).i else 𝟙 _

/-- The small coupon of a tetrahedron extended by zero. -/
def extension (t : Fin T.card) :
    d'.obj (t, T.port t false 0) ⊗ d'.obj (t, T.port t false 1) ⟶
      d'.obj (t, T.port t true 0) ⊗ d'.obj (t, T.port t true 1) :=
  ((R _).r ⊗ₘ (R _).r) ≫ d.coupon t ≫ ((R _).i ⊗ₘ (R _).i)

/-- The big coupon of a tetrahedron with the idempotent of the face `b` composed with it. -/
def passed (b : Fin T.card × Fin 4) (t : Fin T.card) :
    d'.obj (t, T.port t false 0) ⊗ d'.obj (t, T.port t false 1) ⟶
      d'.obj (t, T.port t true 0) ⊗ d'.obj (t, T.port t true 1) :=
  (faceIdem R b _ ⊗ₘ faceIdem R b _) ≫ d'.coupon t ≫ (faceIdem R b _ ⊗ₘ faceIdem R b _)

/-- The small coupons extended by zero at the tetrahedra in `P`, and the big ones elsewhere. -/
def couponAt (P : Set (Fin T.card)) [DecidablePred (· ∈ P)] (t : Fin T.card) :
    d'.obj (t, T.port t false 0) ⊗ d'.obj (t, T.port t false 1) ⟶
      d'.obj (t, T.port t true 0) ⊗ d'.obj (t, T.port t true 1) :=
  if t ∈ P then extension R t else d'.coupon t

/-- The second system with extended coupons at the tetrahedra in `P`. -/
def extendedAt (P : Set (Fin T.card)) [DecidablePred (· ∈ P)] : T.DualData C where
  obj := d'.obj
  obj_mate := d'.obj_mate
  coupon := couponAt R P

variable {R}

theorem faceIdem_comp_r (b a : Fin T.card × Fin 4) : faceIdem R b a ≫ (R a).r = (R a).r := by
  unfold faceIdem
  split_ifs <;> simp

theorem i_comp_faceIdem (b a : Fin T.card × Fin 4) : (R a).i ≫ faceIdem R b a = (R a).i := by
  unfold faceIdem
  split_ifs <;> simp

theorem faceIdem_of_ne {b a : Fin T.card × Fin 4} (h : a ≠ b) : faceIdem R b a = 𝟙 _ :=
  if_neg h

/-- Extended coupons need not be extended again. -/
theorem extendedAt_congr {P Q : Set (Fin T.card)} [DecidablePred (· ∈ P)] [DecidablePred (· ∈ Q)]
    (h : ∀ t, d'.coupon t = extension R t ∨ (t ∈ P ↔ t ∈ Q)) :
    extendedAt R P = extendedAt R Q := by
  refine congrArg (TetraSystem.DualData.mk _ d'.obj_mate) (funext fun t => ?_)
  unfold couponAt
  rcases h t with ht | ht
  · simp [← ht]
  · simp [ht]

/-- The idempotents of a glued face are equal on both sides. -/
theorem arrow_faceIdem (hR : ∀ a b, T.mate a = some b →
    (⟨_, _, R a⟩ : RetractPair C) = ⟨_, _, R b⟩) {a b : Fin T.card × Fin 4}
    (h : T.mate a = some b) : Arrow.mk (faceIdem R a a) = Arrow.mk (faceIdem R b b) := by
  simpa [faceIdem] using
    congrArg (fun X : RetractPair C => Arrow.mk (X.retract.r ≫ X.retract.i)) (hR a b h)

/-- **The idempotent of a glued face slides** from a tetrahedron whose coupon absorbs it to the next
one. -/
theorem isSlide_extendedAt (hR : ∀ a b, T.mate a = some b →
    (⟨_, _, R a⟩ : RetractPair C) = ⟨_, _, R b⟩) {P Q : Set (Fin T.card)}
    [DecidablePred (· ∈ P)] [DecidablePred (· ∈ Q)] {a b : Fin T.card × Fin 4}
    (hab : T.mate a = some b) (hne : a.1 ≠ b.1) (ha : a.1 ∈ P ∨ passed R a a.1 = d'.coupon a.1)
    (hb : b.1 ∉ P) (hQ : ∀ t, t ∈ Q ↔ t = b.1 ∨ t ∈ P) (hp : passed R b b.1 = extension R b.1) :
    (IsSlide (extendedAt R P) (extendedAt R Q) fun x => faceIdem R a x ≫ faceIdem R b x) ∨
      IsSlide (extendedAt R Q) (extendedAt R P) fun x => faceIdem R a x ≫ faceIdem R b x := by
  have hab' : a ≠ b := fun h => hne (congrArg Prod.fst h)
  have hφ : Arrow.mk (faceIdem R a a ≫ faceIdem R b a) =
      Arrow.mk (faceIdem R a b ≫ faceIdem R b b) := by
    rw [faceIdem_of_ne hab', faceIdem_of_ne hab'.symm, Category.comp_id, Category.id_comp]
    exact arrow_faceIdem hR hab
  have hid (x) (h : x ≠ a) (h' : x ≠ b) :
      Arrow.mk (faceIdem R a x ≫ faceIdem R b x) = Arrow.mk (𝟙 (d'.obj x)) := by
    rw [faceIdem_of_ne h, faceIdem_of_ne h', Category.comp_id]
  have hport (x : Fin T.card × Fin 4) (top i) (h : T.outgoing x ≠ top) :
      faceIdem R x (x.1, T.port x.1 top i) = 𝟙 _ :=
    faceIdem_of_ne fun e => h (e ▸ T.outgoing_port x.1 top i)
  have hne' (t i) (x : Fin T.card × Fin 4) (h : t ≠ x.1) : ((t, i) : Fin T.card × Fin 4) ≠ x :=
    fun e => h (congrArg Prod.fst e)
  have hsame (t) (hb' : t ≠ b.1) : couponAt R Q t = couponAt R P t := by
    simp only [couponAt, hQ, hb', false_or]
  have hP : couponAt R P b.1 = d'.coupon b.1 := if_neg hb
  have hQ' : couponAt R Q b.1 = extension R b.1 := if_pos ((hQ _).2 (Or.inl rfl))
  have hone (t) (h : t ≠ a.1) (h' : t ≠ b.1) (i) :
      faceIdem R a (t, i) ≫ faceIdem R b (t, i) = 𝟙 _ := by
    rw [faceIdem_of_ne (hne' _ _ _ h), faceIdem_of_ne (hne' _ _ _ h'), Category.comp_id]
  have hla (i) : faceIdem R a (a.1, i) ≫ faceIdem R b (a.1, i) = faceIdem R a (a.1, i) := by
    rw [faceIdem_of_ne (hne' _ _ _ hne), Category.comp_id]
  have hlb (i) : faceIdem R a (b.1, i) ≫ faceIdem R b (b.1, i) = faceIdem R b (b.1, i) := by
    rw [faceIdem_of_ne (hne' _ _ _ hne.symm), Category.id_comp]
  -- the coupon on the first side absorbs the idempotent
  have habs : (faceIdem R a (a.1, T.port a.1 false 0) ⊗ₘ faceIdem R a (a.1, T.port a.1 false 1)) ≫
      couponAt R P a.1 = couponAt R P a.1 ≫
        (faceIdem R a (a.1, T.port a.1 true 0) ⊗ₘ faceIdem R a (a.1, T.port a.1 true 1)) := by
    by_cases haP : a.1 ∈ P
    · rw [show couponAt R P a.1 = extension R a.1 from if_pos haP]
      simp [extension, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        MonoidalCategory.tensorHom_comp_tensorHom, faceIdem_comp_r, i_comp_faceIdem]
    · rw [show couponAt R P a.1 = d'.coupon a.1 from if_neg haP]
      have h : passed R a a.1 = d'.coupon a.1 := ha.resolve_left haP
      cases hout : T.outgoing a
      · rw [passed, hport a true 0 (by simp [hout]), hport a true 1 (by simp [hout])] at h
        rw [hport a true 0 (by simp [hout]), hport a true 1 (by simp [hout])]
        simpa using h
      · rw [passed, hport a false 0 (by simp [hout]), hport a false 1 (by simp [hout])] at h
        rw [hport a false 0 (by simp [hout]), hport a false 1 (by simp [hout])]
        simpa using h.symm
  -- and it passes all coupons but that on the other side
  let φ (x) : d'.obj x ⟶ d'.obj x := faceIdem R a x ≫ faceIdem R b x
  have hpass (t) (ht : t ≠ b.1) :
      (φ (t, T.port t false 0) ⊗ₘ φ (t, T.port t false 1)) ≫ couponAt R P t =
        couponAt R P t ≫ (φ (t, T.port t true 0) ⊗ₘ φ (t, T.port t true 1)) := by
    simp only [φ]
    rcases eq_or_ne t a.1 with rfl | hta
    · rw [hla, hla, hla, hla, habs]
    · rw [hone _ hta ht, hone _ hta ht, hone _ hta ht, hone _ hta ht]
      simp
  cases hout : T.outgoing b
  · have key (t) : (φ (t, T.port t false 0) ⊗ₘ φ (t, T.port t false 1)) ≫ couponAt R P t =
        couponAt R Q t ≫ (φ (t, T.port t true 0) ⊗ₘ φ (t, T.port t true 1)) := by
      rcases eq_or_ne t b.1 with rfl | htb
      · simp only [φ]
        rw [hlb, hlb, hlb, hlb, hQ', hP, ← hp, passed, hport b true 0 (by simp [hout]),
          hport b true 1 (by simp [hout])]
        simp
      · rw [hsame t htb, hpass t htb]
    exact Or.inl (isSlide_of_face hab hne hφ hid key)
  · have key (t) : (φ (t, T.port t false 0) ⊗ₘ φ (t, T.port t false 1)) ≫ couponAt R Q t =
        couponAt R P t ≫ (φ (t, T.port t true 0) ⊗ₘ φ (t, T.port t true 1)) := by
      rcases eq_or_ne t b.1 with rfl | htb
      · simp only [φ]
        rw [hlb, hlb, hlb, hlb, hQ', hP, ← hp, passed, hport b false 0 (by simp [hout]),
          hport b false 1 (by simp [hout])]
        simp
      · rw [hsame t htb, hpass t htb]
    exact Or.inr (isSlide_of_face hab hne hφ hid key)

end Data

section Map

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d d' : T.DualData C}

open RetractPair

/-- **Two systems, the colours of the one retracts of those of the other, have one map** if the big
coupons become extended one after the other: that of a tetrahedron is extended, or it becomes so
with the idempotent of a face beyond which the coupon absorbs this idempotent or the tetrahedron has
a smaller rank. -/
theorem isGraphMap_iff_of_rank (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    (R : ∀ a, Retract (d.obj a) (d'.obj a))
    (hR : ∀ a b, T.mate a = some b → (⟨_, _, R a⟩ : RetractPair C) = ⟨_, _, R b⟩)
    (hfree : ∀ a, T.mate a = none → (⟨_, _, R a⟩ : RetractPair C) = const.obj (d.obj a))
    (rank : Fin T.card → ℕ)
    (h : ∀ t, d'.coupon t = extension R t ∨ ∃ a b, T.mate a = some b ∧ b.1 = t ∧ a.1 ≠ t ∧
      (rank a.1 < rank t ∨ passed R a a.1 = d'.coupon a.1) ∧ passed R b t = extension R t)
    {n : ℤ} {m : Z.obj S ⟶ Z.obj S'} : d.IsGraphMap Z.map n m ↔ d'.IsGraphMap Z.map n m := by
  classical
  -- the tetrahedra in the order of their ranks
  let pos (t : Fin T.card) : ℕ := rank t * T.card + t
  have hpos : ∀ s t, rank s < rank t → pos s < pos t := fun s t hst => by
    have := Nat.mul_le_mul_right T.card (Nat.succ_le_of_lt hst)
    have := s.2
    simp only [pos, Nat.succ_mul] at *
    omega
  have hinj : ∀ s t, pos s = pos t → s = t := fun s t hst => by
    rcases lt_trichotomy (rank s) (rank t) with h | h | h
    · exact absurd hst (hpos _ _ h).ne
    · simp only [pos, h] at hst
      exact Fin.ext (by omega)
    · exact absurd hst (hpos _ _ h).ne'
  have step (N : ℕ) : (extendedAt R {t | pos t < N}).IsGraphMap Z.map n m ↔
      (extendedAt R {t | pos t < N + 1}).IsGraphMap Z.map n m := by
    by_cases hN : ∃ t, pos t = N ∧ d'.coupon t ≠ extension R t
    · obtain ⟨t, ht, hext⟩ := hN
      obtain ⟨a, b, hab, rfl, hne, hlt, hp⟩ := (h t).resolve_left hext
      have hQ (s) : s ∈ {t | pos t < N + 1} ↔ s = b.1 ∨ s ∈ {t | pos t < N} := by
        change pos s < N + 1 ↔ s = b.1 ∨ pos s < N
        rw [Nat.lt_succ_iff_lt_or_eq, or_comm, ← ht]
        exact or_congr_left ⟨hinj _ _, fun e => e ▸ rfl⟩
      rcases isSlide_extendedAt hR hab hne (hlt.imp_left fun h => ht ▸ hpos _ _ h)
        (fun hb : pos b.1 < N => hb.ne ht) hQ hp with hs | hs
      · exact hs.isGraphMap_iff hθ hr Z
      · exact (hs.isGraphMap_iff hθ hr Z).symm
    · rw [extendedAt_congr (P := {t | pos t < N}) (Q := {t | pos t < N + 1}) fun t => ?_]
      rcases eq_or_ne (pos t) N with ht | ht
      · exact Or.inl (by_contra fun hext => hN ⟨t, ht, hext⟩)
      · exact Or.inr ⟨fun h' : pos t < N => Nat.lt_succ_of_lt h',
          fun h' : pos t < N + 1 => lt_of_le_of_ne (Nat.le_of_lt_succ h') ht⟩
  have hall (N : ℕ) : d'.IsGraphMap Z.map n m ↔
      (extendedAt R {t | pos t < N}).IsGraphMap Z.map n m := by
    induction N with
    | zero =>
      have : couponAt R {t | pos t < 0} = d'.coupon := funext fun t => if_neg (Nat.not_lt_zero _)
      rw [extendedAt, this]
    | succ N ih => exact ih.trans (step N)
  obtain ⟨N, hN⟩ : ∃ N, ∀ t, pos t < N :=
    ⟨Finset.univ.sup pos + 1, fun t => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ t))⟩
  rw [hall N]
  let D : T.DualData (RetractPair C) :=
    { obj a := ⟨_, _, R a⟩
      obj_mate := hR
      coupon t := (d.coupon t, (extendedAt R {t | pos t < N}).coupon t) }
  have hext (t) : IsExtended (D.coupon t) := if_pos (hN t)
  exact isGraphMap_smallData_iff (D := D) hθ hr Z (fun t => (hext t).isCut) hfree
    fun a _ _ _ => Or.inl (hext a.1)

end Map

end FurtherTheorems.GeneralisedOrbifolds

end
