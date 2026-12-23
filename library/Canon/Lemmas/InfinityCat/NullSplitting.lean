import Canon.Lemmas.InfinityCat.LevelPushExtension
import Mathlib.Algebra.BigOperators.Fin

/-!
# Splitting null arrows through zero objects

Let `Z` be a class of objects of a category `E`, called zero objects.  An arrow is null when it
factors through a zero object.  Suppose that the arrows between zero objects are identities, that
a null arrow between other objects factors through a zero object in one way only, and that the
arrows between other objects which are not null contain the identities and are closed under
composition.

Then the chains without a null arrow between two objects outside `Z` include into the nerve of
`E` by an inner anodyne extension: a chain with such an arrow has a first place where either a
null step occurs or a zero object is inside the chain, and inserting or deleting that zero object
pairs the chains.  So a section on the nerve is determined, up to a contractible choice, by its
values at the chains in which zero objects occur only at the ends.

This is the step from the diagram of an object and the unit to the pointed category in the
construction of free algebras (compare Lurie, Higher Algebra, Section 3.1.3).

## Main definitions and results

* `InfinityCat.NullSplit.Splits`: the hypotheses.
* `InfinityCat.NullSplit.free`: the chains without null arrows.
* `InfinityCat.NullSplit.innerAnodyneExtensions_free`: their inclusion is inner anodyne.
-/

universe v u

open CategoryTheory Simplicial SSet Opposite

namespace InfinityCat.NullSplit

open NerveChain LevelPush

variable {E : Type u} [Category.{v} E] {m : ℕ}

/-- An arrow is null when it factors through a zero object. -/
def IsNull (Z : E → Prop) (f : Arrow E) : Prop :=
  ∃ (z : E) (g : f.left ⟶ z) (h : z ⟶ f.right), Z z ∧ g ≫ h = f.hom

/-- Null arrows between objects which are not zero split through zero objects uniquely. -/
structure Splits (Z : E → Prop) : Prop where
  /-- The arrows between zero objects are identities. -/
  eq_id : ∀ {a b : E} (f : a ⟶ b), Z a → Z b → Arrow.mk f = Arrow.mk (𝟙 a)
  /-- A factorisation through a zero object is unique. -/
  eq_of_comp_eq : ∀ {a b z z' : E} (g : a ⟶ z) (h : z ⟶ b) (g' : a ⟶ z') (h' : z' ⟶ b),
    ¬ Z a → ¬ Z b → Z z → Z z' → g ≫ h = g' ≫ h' →
      Arrow.mk g = Arrow.mk g' ∧ Arrow.mk h = Arrow.mk h'
  /-- The identity of an object which is not zero is not null. -/
  not_isNull_id : ∀ {a : E}, ¬ Z a → ¬ IsNull Z (Arrow.mk (𝟙 a))
  /-- A composite of arrows which are not null, between objects which are not zero, is not
  null. -/
  not_isNull_comp : ∀ {a b c : E} (f : a ⟶ b) (g : b ⟶ c), ¬ Z a → ¬ Z b → ¬ Z c →
    ¬ IsNull Z (Arrow.mk f) → ¬ IsNull Z (Arrow.mk g) → ¬ IsNull Z (Arrow.mk (f ≫ g))

variable (Z : E → Prop)

/-- A chain without a null arrow between objects which are not zero. -/
def IsFree (x : ComposableArrows E m) : Prop :=
  ∀ (a b : Fin (m + 1)) (h : a ≤ b), ¬ Z (x.obj a) → ¬ Z (x.obj b) → ¬ IsNull Z (arr x a b h)

/-- The chains without a null arrow between objects which are not zero, as a subcomplex. -/
def free : (nerve E).Subcomplex where
  obj Δ := {x | IsFree Z (x : ComposableArrows E Δ.unop.len)}
  map f _ hx := fun _ _ h ↦ hx _ _ (f.unop.toOrderHom.monotone h)

/-- The step from the position `k` is a null arrow between objects which are not zero. -/
def IsNullStep (x : ComposableArrows E m) (k : Fin m) : Prop :=
  ¬ Z (x.obj k.castSucc) ∧ ¬ Z (x.obj k.succ) ∧
    IsNull Z (arr x k.castSucc k.succ k.castSucc_le_succ)

/-- There is no zero object inside the chain up to the position `q` and no null step before it. -/
def IsCleanBefore (x : ComposableArrows E m) (q : ℕ) : Prop :=
  (∀ k : Fin (m + 1), 0 < (k : ℕ) → (k : ℕ) ≤ q → ¬ Z (x.obj k)) ∧
    ∀ k : Fin m, (k : ℕ) < q → ¬ IsNullStep Z x k

variable {Z}

/-- A null step and an interior zero object are not both first. -/
theorem not_zero_of_isNullStep {x : ComposableArrows E m} {k : Fin m} (hk : IsNullStep Z x k)
    (hk' : IsCleanBefore Z x k) {p : Fin (m + 1)} {q : ℕ} (hp : (p : ℕ) = q + 1)
    (hq : IsCleanBefore Z x q) : ¬ Z (x.obj p) := by
  rcases lt_trichotomy q k with h | h | h
  · exact hk'.1 p (by omega) (by omega)
  · rw [show p = k.succ from Fin.ext (by simp; omega)]
    exact hk.2.1
  · exact fun _ ↦ hq.2 k h hk

/-- A null step which is first is the only one. -/
theorem eq_of_isNullStep {x : ComposableArrows E m} {k k' : Fin m} (hk : IsNullStep Z x k)
    (hk₀ : IsCleanBefore Z x k) (hk' : IsNullStep Z x k') (hk'₀ : IsCleanBefore Z x k') :
    k = k' := by
  rcases lt_trichotomy (k : ℕ) k' with h | h | h
  exacts [absurd hk (hk'₀.2 k h), Fin.ext h, absurd hk' (hk₀.2 k' h)]

variable (Z)

/-- A nondegenerate chain with a zero object inside, before which nothing happens. -/
structure Cell where
  /-- The dimension of the face, less one. -/
  m : ℕ
  /-- The chain. -/
  y : ComposableArrows E (m + 2)
  /-- The position before the zero object. -/
  q : Fin (m + 1)
  /-- The chain is nondegenerate. -/
  nonDegenerate : (y : (nerve E) _⦋m + 2⦌) ∈ (nerve E).nonDegenerate (m + 2)
  /-- The object after `q` is zero. -/
  zero : Z (y.obj q.succ.castSucc)
  /-- Nothing happens before it. -/
  clean : IsCleanBefore Z y q

variable {Z}

namespace Cell

variable (s : Cell Z)

/-- The chain without the zero object. -/
def face : ComposableArrows E (s.m + 1) := (nerve E).δ s.q.succ.castSucc s.y

/-- The objects of the face before the removed position. -/
theorem face_obj_of_le (a : Fin (s.m + 2)) (h : (a : ℕ) ≤ s.q) :
    s.face.obj a = s.y.obj a.castSucc :=
  congrArg s.y.obj (Fin.ext (succAbove_val_of_lt (by simp; omega)))

/-- The objects of the face after the removed position. -/
theorem face_obj_of_lt (a : Fin (s.m + 2)) (h : (s.q : ℕ) < a) :
    s.face.obj a = s.y.obj a.succ :=
  congrArg s.y.obj (Fin.ext ((succAbove_val_of_le (by simp; omega)).trans (by simp)))

/-- The arrow of the face at the removed position is the composite around it. -/
theorem arr_face_q :
    arr s.face s.q.castSucc s.q.succ s.q.castSucc_le_succ =
      Arrow.mk (s.y.map (homOfLE (show s.q.castSucc.castSucc ≤ s.q.succ.castSucc from
          Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_le_succ _))) ≫
        s.y.map (homOfLE (show s.q.succ.castSucc ≤ s.q.succ.succ from
          Fin.castSucc_le_succ _))) := by
  rw [← arr_eq_comp]
  exact arr_congr s.y (Fin.ext (succAbove_val_of_lt (by simp)))
    (Fin.ext (succAbove_val_of_le (by simp))) _ _

/-- The neighbours of the zero object of a cell are not zero. -/
theorem not_zero_neighbours (hZ : Splits Z) :
    ¬ Z (s.y.obj s.q.castSucc.castSucc) ∧ ¬ Z (s.y.obj s.q.succ.succ) := by
  refine ⟨fun h ↦ (nonDegenerate_iff _).1 s.nonDegenerate s.q.castSucc ?_,
    fun h ↦ (nonDegenerate_iff _).1 s.nonDegenerate s.q.succ (hZ.eq_id _ s.zero h)⟩
  exact hZ.eq_id _ h (Fin.succ_castSucc s.q ▸ s.zero)

/-- The face has a null step at the removed position. -/
theorem isNullStep_face (hZ : Splits Z) : IsNullStep Z s.face s.q := by
  obtain ⟨h₁, h₂⟩ := s.not_zero_neighbours hZ
  refine ⟨?_, ?_, ?_⟩
  · rw [s.face_obj_of_le _ (by simp)]; exact h₁
  · rw [s.face_obj_of_lt _ (by simp)]; exact h₂
  · rw [s.arr_face_q]
    exact ⟨_, _, _, s.zero, rfl⟩

/-- Nothing happens in the face before the removed position. -/
theorem clean_face : IsCleanBefore Z s.face s.q := by
  refine ⟨fun k hk hkq ↦ ?_, fun k hk ⟨h₁, h₂, h₃⟩ ↦ s.clean.2 k.castSucc hk ⟨?_, ?_, ?_⟩⟩
  · rw [s.face_obj_of_le k hkq]
    exact s.clean.1 _ hk hkq
  · rwa [← s.face_obj_of_le k.castSucc (by simp; omega)]
  · rw [Fin.succ_castSucc, ← s.face_obj_of_le k.succ (by simp; omega)]
    exact h₂
  · refine (congrArg (IsNull Z) ?_).mp h₃
    exact arr_congr s.y (Fin.ext (succAbove_val_of_lt (by simp; omega)))
      (Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp))) _ _

/-- The face is not free. -/
theorem not_isFree_face (hZ : Splits Z) : ¬ IsFree Z s.face := fun h ↦
  h _ _ _ (s.isNullStep_face hZ).1 (s.isNullStep_face hZ).2.1 (s.isNullStep_face hZ).2.2

/-- A cell is not free. -/
theorem not_isFree (hZ : Splits Z) : ¬ IsFree Z s.y := fun h ↦
  s.not_isFree_face hZ ((free Z).map (SimplexCategory.δ s.q.succ.castSucc).op h)

/-- The face is nondegenerate. -/
theorem nonDegenerate_face (hZ : Splits Z) :
    (s.face : (nerve E) _⦋s.m + 1⦌) ∈ (nerve E).nonDegenerate (s.m + 1) := by
  refine (nonDegenerate_iff _).2 fun k hk ↦ ?_
  rcases lt_trichotomy (k : ℕ) s.q with h | h | h
  · have e₁ : s.q.succ.castSucc.succAbove k.castSucc = k.castSucc.castSucc :=
      Fin.ext (succAbove_val_of_lt (by simp; omega))
    have e₂ : s.q.succ.castSucc.succAbove k.succ = k.castSucc.succ :=
      Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp))
    exact (nonDegenerate_iff _).1 s.nonDegenerate k.castSucc
      (((arr_congr s.y e₁ e₂ _ _).symm.trans hk).trans
        (congrArg (fun a ↦ Arrow.mk (𝟙 a)) (s.face_obj_of_le k.castSucc (by simp; omega))))
  · obtain rfl : k = s.q := Fin.ext h
    obtain ⟨h₁, -, h₃⟩ := s.isNullStep_face hZ
    exact hZ.not_isNull_id h₁ ((congrArg (IsNull Z) hk).mp h₃)
  · refine (nonDegenerate_iff _).1 s.nonDegenerate k.succ
      (((arr_congr s.y (Fin.ext ((succAbove_val_of_le (by simp; omega)).trans (by simp)).symm)
        (Fin.ext ((succAbove_val_of_le (by simp; omega)).trans (by simp)).symm) _
          ((Fin.strictMono_succAbove _).monotone k.castSucc_le_succ)).trans hk).trans
            (congrArg (fun a ↦ Arrow.mk (𝟙 a))
              ((s.face_obj_of_lt k.castSucc (by simp; omega)).trans
                (congrArg s.y.obj (Fin.succ_castSucc k)))))

/-- Cells with the same chain are equal. -/
theorem eq_of_y {s s' : Cell Z}
    (h : (S.mk (s.y : (nerve E) _⦋s.m + 2⦌) : (nerve E).S) =
      S.mk (s'.y : (nerve E) _⦋s'.m + 2⦌)) : s = s' := by
  obtain ⟨m, y, q, hd, hz, hc⟩ := s
  obtain ⟨m', y', q', hd', hz', hc'⟩ := s'
  obtain rfl : m = m' := by simpa using S.dim_eq_of_eq h
  obtain rfl : y = y' := (S.ext_iff _ _).1 h
  obtain rfl : q = q' := Fin.ext (by
    rcases lt_trichotomy (q : ℕ) q' with h | h | h
    · exact absurd hz (hc'.1 _ (by simp) (by simp; omega))
    · exact h
    · exact absurd hz' (hc.1 _ (by simp) (by simp; omega)))
  rfl

/-- Cells with the same face are equal. -/
theorem eq_of_face (hZ : Splits Z) {s s' : Cell Z}
    (h : (S.mk (s.face : (nerve E) _⦋s.m + 1⦌) : (nerve E).S) =
      S.mk (s'.face : (nerve E) _⦋s'.m + 1⦌)) : s = s' := by
  obtain ⟨m, y, q, hd, hz, hc⟩ := s
  obtain ⟨m', y', q', hd', hz', hc'⟩ := s'
  obtain rfl : m = m' := by simpa using S.dim_eq_of_eq h
  let s : Cell Z := ⟨m, y, q, hd, hz, hc⟩
  let s' : Cell Z := ⟨m, y', q', hd', hz', hc'⟩
  have hf : s.face = s'.face := (S.ext_iff _ _).1 h
  obtain rfl : q = q' := eq_of_isNullStep (s.isNullStep_face hZ) s.clean_face
    (hf ▸ s'.isNullStep_face hZ) (hf ▸ s'.clean_face)
  suffices y = y' by subst this; rfl
  obtain ⟨h₁, h₂⟩ := s.not_zero_neighbours hZ
  have key := hf ▸ s.arr_face_q
  rw [s'.arr_face_q] at key
  have e₁ : y'.obj q.castSucc.castSucc = y.obj q.castSucc.castSucc := congrArg Comma.left key
  have e₂ : y'.obj q.succ.succ = y.obj q.succ.succ := congrArg Comma.right key
  have hle₁ : q.castSucc.castSucc ≤ q.succ.castSucc :=
    Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_le_succ _)
  have hle₂ : q.succ.castSucc ≤ q.succ.succ := Fin.castSucc_le_succ _
  have conj : ∀ {a b c d : E} (ea : a = c) (eb : b = d) (f : a ⟶ b),
      Arrow.mk (eqToHom ea.symm ≫ f ≫ eqToHom eb) = Arrow.mk f := by
    rintro _ _ _ _ rfl rfl f; simp
  obtain ⟨g₁, g₂⟩ := hZ.eq_of_comp_eq (y.map (homOfLE hle₁)) (y.map (homOfLE hle₂))
    (eqToHom e₁.symm ≫ y'.map (homOfLE hle₁)) (y'.map (homOfLE hle₂) ≫ eqToHom e₂)
    h₁ h₂ hz hz' (Arrow.mk_injective _ _ (key.symm.trans (by
      rw [Category.assoc, ← Category.assoc (y'.map _)]
      exact (conj e₁ e₂ _).symm)))
  refine eq_of_face_eq q hf ?_ ?_
  · rw [arr_congr y (a' := q.castSucc.castSucc) (b' := q.succ.castSucc) rfl
      (Fin.succ_castSucc q) _ hle₁, arr_congr y' (a' := q.castSucc.castSucc)
      (b' := q.succ.castSucc) rfl (Fin.succ_castSucc q) _ hle₁]
    refine g₁.trans ?_
    have := conj e₁ rfl (y'.map (homOfLE hle₁))
    rwa [eqToHom_refl, Category.comp_id] at this
  · refine g₂.trans ?_
    have := conj rfl e₂ (y'.map (homOfLE hle₂))
    rwa [eqToHom_refl, Category.id_comp] at this

/-- A cell is no face of a cell. -/
theorem y_ne_face (hZ : Splits Z) (s s' : Cell Z) :
    (S.mk (s.y : (nerve E) _⦋s.m + 2⦌) : (nerve E).S) ≠
      S.mk (s'.face : (nerve E) _⦋s'.m + 1⦌) := by
  obtain ⟨m, y, q, hd, hz, hc⟩ := s
  intro h
  obtain ⟨m', y', q', hd', hz', hc'⟩ := s'
  obtain rfl : m' = m + 1 := by simpa using (S.dim_eq_of_eq h).symm
  let s' : Cell Z := ⟨m + 1, y', q', hd', hz', hc'⟩
  obtain rfl : y = s'.face := (S.ext_iff _ _).1 h
  exact not_zero_of_isNullStep (s'.isNullStep_face hZ) s'.clean_face (by simp) hc hz

end Cell

/-- A chain without zero objects inside and without null steps is free. -/
theorem isFree_of_clean (hZ : Splits Z) (x : ComposableArrows E m)
    (h₀ : ∀ p : Fin (m + 1), 0 < (p : ℕ) → (p : ℕ) < m → ¬ Z (x.obj p))
    (h₁ : ∀ k, ¬ IsNullStep Z x k) : IsFree Z x := by
  intro a b h ha hb
  obtain ⟨d, hd⟩ : ∃ d, (b : ℕ) = a + d := ⟨b - a, by omega⟩
  induction d generalizing b with
  | zero =>
    obtain rfl : b = a := Fin.ext (by omega)
    rw [arr_self]
    exact hZ.not_isNull_id ha
  | succ d ih =>
    obtain ⟨k, hk⟩ : ∃ k : Fin m, (k : ℕ) = a + d := ⟨⟨a + d, by omega⟩, rfl⟩
    obtain rfl : b = k.succ := Fin.ext (by simp; omega)
    have hak : a ≤ k.castSucc := Fin.le_def.2 (by simp; omega)
    have hc : ¬ Z (x.obj k.castSucc) := by
      by_cases e : (k : ℕ) = a
      · rwa [show k.castSucc = a from Fin.ext (by simpa using e)]
      · exact h₀ _ (by simp; omega) (by simp)
    rw [arr_eq_comp x hak k.castSucc_le_succ]
    exact hZ.not_isNull_comp _ _ ha hc hb (ih k.castSucc hak hc (by simpa using hk))
      fun hn ↦ h₁ k ⟨hc, hb, hn⟩

/-- A chain with a first null step is the face of a cell. -/
theorem exists_cell_of_isNullStep {x : ComposableArrows E (m + 1)}
    (hxd : (x : (nerve E) _⦋m + 1⦌) ∈ (nerve E).nonDegenerate (m + 1)) {k : Fin (m + 1)}
    (hk : IsNullStep Z x k) (hk₀ : IsCleanBefore Z x k) :
    ∃ s : Cell Z, (S.mk (x : (nerve E) _⦋m + 1⦌) : (nerve E).S) =
      S.mk (s.face : (nerve E) _⦋s.m + 1⦌) := by
  obtain ⟨h₁, h₂, z, g, h, hz, hgh⟩ := hk
  obtain ⟨y, hy, hy₁, hy₂⟩ := exists_insert x k (P := z) g h hgh
  have hobj : ∀ a, y.obj (k.succ.castSucc.succAbove a) = x.obj a := fun a ↦
    congrArg (fun w : ComposableArrows E (m + 1) ↦ w.obj a) hy
  have hP : y.obj k.succ.castSucc = z := congrArg Comma.left hy₂
  have hobj' : ∀ (a : Fin (m + 2)) (b : Fin (m + 3)), (a : ℕ) = b → (a : ℕ) ≤ k →
      y.obj b = x.obj a := fun a b hab hak ↦ by
    rw [← hobj a]
    exact congrArg y.obj (Fin.ext (hab.symm.trans (succAbove_val_of_lt (by simp; omega)).symm))
  have hL : y.obj k.castSucc.castSucc = x.obj k.castSucc := hobj' _ _ rfl (by simp)
  refine ⟨⟨m, y, k, ?_, hP ▸ hz, ⟨fun p hp hpk ↦ ?_, fun p hp ⟨e₁, e₂, e₃⟩ ↦ ?_⟩⟩,
    congrArg (fun w : (nerve E) _⦋m + 1⦌ ↦ (S.mk w : (nerve E).S)) hy.symm⟩
  · refine nonDegenerate_of_face y k hy hxd ?_ ?_
    · rw [hL, Fin.succ_castSucc, hP]
      exact fun e ↦ h₁ (e ▸ hz)
    · intro e
      have e' : y.obj k.succ.succ = y.obj k.succ.castSucc := congrArg Comma.right e
      refine h₂ ?_
      rw [← hobj, show k.succ.castSucc.succAbove k.succ = k.succ.succ from
        Fin.succAbove_of_le_castSucc _ _ le_rfl, e', hP]
      exact hz
  · rw [hobj' ⟨p, by omega⟩ p rfl hpk]
    exact hk₀.1 _ hp hpk
  · have hpm : (p : ℕ) < m + 1 := by omega
    refine hk₀.2 ⟨p, hpm⟩ hp ⟨?_, ?_, ?_⟩
    · rwa [← hobj' (Fin.castSucc ⟨p, hpm⟩) p.castSucc rfl (by simp; omega)]
    · rwa [← hobj' (Fin.succ ⟨p, hpm⟩) p.succ (by simp) (by simp; omega)]
    · refine (congrArg (IsNull Z) ?_).mp e₃
      have d₁ : k.succ.castSucc.succAbove (Fin.castSucc ⟨p, hpm⟩) = p.castSucc :=
        Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans rfl)
      have d₂ : k.succ.castSucc.succAbove (Fin.succ ⟨p, hpm⟩) = p.succ :=
        Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp))
      refine (arr_congr y d₁ d₂ ((Fin.strictMono_succAbove _).monotone
        (Fin.castSucc_le_succ ⟨p, hpm⟩)) _).symm.trans ?_
      exact congrArg (fun w : ComposableArrows E (m + 1) ↦ arr w (Fin.castSucc ⟨p, hpm⟩)
        (Fin.succ ⟨p, hpm⟩) (Fin.castSucc_le_succ _)) hy

/-- A chain which is not free is a cell or the face of one. -/
theorem exists_cell (hZ : Splits Z) (x : ComposableArrows E m)
    (hxd : (x : (nerve E) _⦋m⦌) ∈ (nerve E).nonDegenerate m) (hx : ¬ IsFree Z x) :
    ∃ s : Cell Z, (S.mk (x : (nerve E) _⦋m⦌) : (nerve E).S) =
        S.mk (s.y : (nerve E) _⦋s.m + 2⦌) ∨
      (S.mk (x : (nerve E) _⦋m⦌) : (nerve E).S) = S.mk (s.face : (nerve E) _⦋s.m + 1⦌) := by
  classical
  let P : ℕ → Prop := fun q ↦ (∃ k : Fin m, (k : ℕ) = q ∧ IsNullStep Z x k) ∨
    ∃ p : Fin (m + 1), (p : ℕ) = q + 1 ∧ q + 1 < m ∧ Z (x.obj p)
  have hP : ∃ q, P q := by
    by_contra h
    rw [not_exists] at h
    refine hx (isFree_of_clean hZ x (fun p hp hpm hz ↦ ?_) fun k hk ↦ ?_)
    · exact h (p - 1) (Or.inr ⟨p, by omega, by omega, hz⟩)
    · exact h k (Or.inl ⟨k, rfl, hk⟩)
  have hq := Nat.find_spec hP
  have hclean : IsCleanBefore Z x (Nat.find hP) := by
    refine ⟨fun k hk hkq hz ↦ Nat.find_min hP (m := k - 1) (by omega)
      (Or.inr ⟨k, by omega, ?_, hz⟩), fun k hk h ↦ Nat.find_min hP hk (Or.inl ⟨k, rfl, h⟩)⟩
    rcases hq with ⟨a, ha, -⟩ | ⟨a, ha, ha', -⟩
    · have := a.isLt
      omega
    · omega
  rcases hq with ⟨k, hk, hstep⟩ | ⟨p, hp, hpm, hz⟩
  · obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by have := k.isLt; omega⟩
    rw [← hk] at hclean
    obtain ⟨s, hs⟩ := exists_cell_of_isNullStep hxd hstep hclean
    exact ⟨s, Or.inr hs⟩
  · obtain ⟨m, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
    refine ⟨⟨m, x, ⟨Nat.find hP, by omega⟩, hxd, ?_, hclean⟩, Or.inl rfl⟩
    rwa [show (⟨Nat.find hP, by omega⟩ : Fin (m + 1)).succ.castSucc = p from
      Fin.ext (by simp [hp])]

/-- The cells and their faces pair the chains which are not free. -/
def pairingCore (hZ : Splits Z) : (free Z).PairingCore where
  ι := Cell Z
  dim s := s.m + 1
  simplex s := s.y
  index s := s.q.succ.castSucc
  nonDegenerate₁ s := s.nonDegenerate
  nonDegenerate₂ s := s.nonDegenerate_face hZ
  notMem₁ s := s.not_isFree hZ
  notMem₂ s := s.not_isFree_face hZ
  injective_type₁' h := Cell.eq_of_y h
  injective_type₂' h := Cell.eq_of_face hZ h
  type₁_ne_type₂' s t := Cell.y_ne_face hZ s t
  surjective' x := exists_cell hZ x.simplex x.nonDegenerate x.notMem

/-- The other faces of a cell differ from its distinguished face. -/
theorem isProper_pairingCore (hZ : Splits Z) : (pairingCore hZ).IsProper where
  isUniquelyCodimOneFace s := by
    refine (S.IsUniquelyCodimOneFace.iff _ _).2 ⟨_, rfl, fun i hi ↦ eq_index s i hi⟩
where
  /-- The distinguished face of a cell occurs once among its faces. -/
  eq_index (s : Cell Z) (i : Fin (s.m + 3))
      (hi : (nerve E).δ i s.y = (s.face : (nerve E) _⦋s.m + 1⦌)) : i = s.q.succ.castSucc := by
    have hv : ∀ a, s.y.obj (i.succAbove a) = s.face.obj a := fun a ↦
      congrArg (fun z : ComposableArrows E (s.m + 1) ↦ z.obj a) hi
    obtain ⟨h₁, h₂, -⟩ := s.isNullStep_face hZ
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · refine h₁ ?_
      rw [← hv, Fin.succAbove_of_le_castSucc _ _ (by
        simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega),
        Fin.succ_castSucc]
      exact s.zero
    · refine h₂ ?_
      rw [← hv, Fin.succAbove_of_castSucc_lt _ _ (by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega)]
      exact s.zero

variable (Z) in
open Classical in
/-- The number of objects of a chain which are not zero. -/
noncomputable def weight (x : ComposableArrows E m) : ℕ :=
  ∑ p, if Z (x.obj p) then 0 else 1

open Classical in
/-- The weight of a face. -/
theorem weight_eq (x : ComposableArrows E (m + 1)) (i : Fin (m + 2)) :
    weight Z x = (if Z (x.obj i) then 0 else 1) +
      weight Z ((nerve E).δ i x : ComposableArrows E m) :=
  Fin.sum_univ_succAbove _ i

/-- A face at another zero object keeps the first zero object inside. -/
theorem Cell.exists_zero_of_face (hZ : Splits Z) (s : Cell Z) (i : Fin (s.m + 3))
    (hi : i ≠ s.q.succ.castSucc) (hz : Z (s.y.obj i)) {x : ComposableArrows E (s.m + 1)}
    (hx : (nerve E).δ i s.y = x) :
    ∃ (p : Fin (s.m + 2)) (q : ℕ), (p : ℕ) = q + 1 ∧ IsCleanBefore Z x q ∧ Z (x.obj p) := by
  subst hx
  obtain ⟨hl, hr⟩ := s.not_zero_neighbours hZ
  have hi₁ : (i : ℕ) ≠ s.q + 1 := fun e ↦ hi (Fin.ext (by simpa using e))
  have hi₀ : (i : ℕ) ≠ s.q := fun e ↦ hl
    ((congrArg (fun a ↦ Z (s.y.obj a)) (Fin.ext (by simpa using e))).mp hz)
  have hi₂ : (i : ℕ) ≠ s.q + 2 := fun e ↦ hr
    ((congrArg (fun a ↦ Z (s.y.obj a)) (Fin.ext (by simpa using e))).mp hz)
  rcases lt_or_ge (i : ℕ) (s.q + 1) with h | h
  · have hi' : (i : ℕ) = 0 := by
      by_contra e
      exact s.clean.1 i (by omega) (by omega) hz
    refine ⟨⟨s.q, by omega⟩, s.q - 1, by simp only; omega,
      ⟨fun k hk hkq ↦ ?_, fun k hk ⟨a, b, c⟩ ↦ ?_⟩, ?_⟩
    · change ¬ Z (s.y.obj (i.succAbove k))
      exact s.clean.1 _ (by rw [succAbove_val_of_le (by omega)]; omega)
        (by rw [succAbove_val_of_le (by omega)]; omega)
    · refine s.clean.2 k.succ (by simp; omega) ⟨?_, ?_, ?_⟩
      · rwa [show k.succ.castSucc = i.succAbove k.castSucc from
          Fin.ext ((succAbove_val_of_le (by simp; omega)).trans (by simp)).symm]
      · rwa [show k.succ.succ = i.succAbove k.succ from
          Fin.ext ((succAbove_val_of_le (by simp; omega)).trans (by simp)).symm]
      · refine (congrArg (IsNull Z) ?_).mp c
        exact arr_congr s.y (Fin.ext ((succAbove_val_of_le (by simp; omega)).trans (by simp)))
          (Fin.ext ((succAbove_val_of_le (by simp; omega)).trans (by simp))) _ _
    · change Z (s.y.obj (i.succAbove _))
      rw [show i.succAbove ⟨s.q, by omega⟩ = s.q.succ.castSucc from
        Fin.ext ((succAbove_val_of_le (by simp; omega)).trans (by simp))]
      exact s.zero
  · refine ⟨⟨s.q + 1, by omega⟩, s.q, rfl, ⟨fun k hk hkq ↦ ?_, fun k hk ⟨a, b, c⟩ ↦ ?_⟩, ?_⟩
    · change ¬ Z (s.y.obj (i.succAbove k))
      exact s.clean.1 _ (by rw [succAbove_val_of_lt (by omega)]; omega)
        (by rw [succAbove_val_of_lt (by omega)]; omega)
    · refine s.clean.2 k.castSucc (by simp; omega) ⟨?_, ?_, ?_⟩
      · rwa [show k.castSucc.castSucc = i.succAbove k.castSucc from
          Fin.ext ((succAbove_val_of_lt (a := k.castSucc) (by simp; omega)).trans rfl).symm]
      · rwa [show k.castSucc.succ = i.succAbove k.succ from
          Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp)).symm]
      · refine (congrArg (IsNull Z) ?_).mp c
        exact arr_congr s.y (Fin.ext (succAbove_val_of_lt (by simp; omega)))
          (Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp))) _ _
    · change Z (s.y.obj (i.succAbove _))
      rw [show i.succAbove ⟨s.q + 1, by omega⟩ = s.q.succ.castSucc from
        Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp))]
      exact s.zero

/-- The pairing is regular: an ancestor has fewer objects which are not zero. -/
theorem isRegular_pairingCore (hZ : Splits Z) : (pairingCore hZ).IsRegular := by
  have := isProper_pairingCore hZ
  refine SSet.Subcomplex.PairingCore.WeakRankFunction.isRegular
    (α := ℕ) ⟨fun s ↦ weight Z s.y, ?_⟩
  intro s s' ⟨hne, hlt⟩ hdim
  obtain ⟨m, y, q, hd, hz, hc⟩ := s
  obtain ⟨m', y', q', hd', hz', hc'⟩ := s'
  obtain rfl : m = m' := by simpa [pairingCore] using hdim
  let s : Cell Z := ⟨m, y, q, hd, hz, hc⟩
  let s' : Cell Z := ⟨m, y', q', hd', hz', hc'⟩
  obtain ⟨f, hf, hfx⟩ := (SSet.N.le_iff_exists_mono
    (x := ((pairingCore hZ).type₂ s).toN) (y := ((pairingCore hZ).type₁ s').toN)).1 hlt.le
  obtain ⟨i, rfl⟩ := @SimplexCategory.eq_δ_of_mono (m + 1) f hf
  have hfx' : (nerve E).δ i y' = (s.face : (nerve E) _⦋m + 1⦌) := hfx
  have hiq : i ≠ q'.succ.castSucc := fun e ↦ hne (Cell.eq_of_face hZ (s' := s')
    (congrArg (fun z : (nerve E) _⦋m + 1⦌ ↦ (S.mk z : (nerve E).S))
      (hfx'.symm.trans (congrArg (fun a ↦ (nerve E).δ a y') e))))
  change weight Z y < weight Z y'
  rw [weight_eq y q.succ.castSucc, weight_eq y' i, if_pos hz, Nat.zero_add]
  rw [show ((nerve E).δ i y' : ComposableArrows E (m + 1)) =
    (nerve E).δ q.succ.castSucc y from hfx']
  split_ifs with hzi
  · obtain ⟨p, r, hp, hr, hzp⟩ := s'.exists_zero_of_face hZ i hiq hzi hfx'
    exact absurd hzp (not_zero_of_isNullStep (s.isNullStep_face hZ) s.clean_face hp hr)
  · omega

/-- The chains without null arrows between objects which are not zero include into the nerve by
an inner anodyne extension. -/
theorem innerAnodyneExtensions_free (hZ : Splits Z) : innerAnodyneExtensions (free Z).ι := by
  have := isRegular_pairingCore hZ
  have : (pairingCore hZ).IsInner :=
    { ne_zero := fun s h ↦ by
        have := congrArg Fin.val h
        simp [pairingCore] at this
      ne_last := fun _ ↦ Fin.castSucc_ne_last _ }
  exact (pairingCore hZ).pairing.innerAnodyneExtensions

end InfinityCat.NullSplit
