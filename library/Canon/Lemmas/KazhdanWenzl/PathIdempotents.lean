import Canon.Lemmas.KazhdanWenzl.PieriPath
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# A Pieri system from path idempotents

Let `X` be an object of a `k`-linear monoidal category in which idempotents split, and let the
tensor powers `lpow X m` carry orthogonal idempotents `p s` with sum `𝟙`, one for every path `s`
of labels, such that the idempotent of a path lies under that of its truncation tensored with
`X`, with the properties of Schur's lemma (`p s ≫ f ≫ p s` is a multiple of `p s`, there is
nothing between paths to different labels, and the idempotents of two paths to one label are
equivalent), and let `X` commute with the idempotents up to isomorphisms
`X ⊗ lpow X m ≅ lpow X m ⊗ X`. Then the images of the idempotents of chosen paths form a Pieri
system for `X` whose idempotents along the paths are the `p s`.

* `KazhdanWenzl.PathIdempotents`: the data.
* `KazhdanWenzl.PathIdempotents.pieri`: the Pieri system.
* `KazhdanWenzl.PathIdempotents.pieri_proj_incl`: its idempotents along the paths.
* `KazhdanWenzl.PieriSystem.exists_of_pathIdempotents`: the statement without the structure.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- An idempotent that is not zero and is a multiple of an idempotent is equal to it. -/
theorem eq_of_idem_of_eq_smul {Y : C} {e q : Y ⟶ Y} (he : e ≫ e = e) (hq : q ≫ q = q)
    (h0 : e ≠ 0) {c : k} (hc : e = c • q) : e = q := by
  have h1 : (c * c - c) • q = 0 := by
    have h2 : e ≫ e = (c * c) • q := by
      rw [hc, Linear.smul_comp, Linear.comp_smul, hq, smul_smul]
    rw [sub_smul, ← h2, he, hc, sub_self]
  rcases smul_eq_zero.1 h1 with h | h
  · have h3 : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact h
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd (by rw [hc, h, zero_smul]) h0
    · rw [hc, sub_eq_zero.1 h, one_smul]
  · exact absurd (by rw [hc, h, smul_zero]) h0

variable [MonoidalCategory C] {I : ℕ → Type} [∀ m, Fintype (I m)]
  {edge : ∀ m, I m → I (m + 1) → Prop}

/-- The path to a label of level `m + 1` that continues a path to a label of level `m` along
an edge. -/
def PieriPath.snoc {m : ℕ} {i : I m} {j : I (m + 1)} (h : edge m i j)
    (s : PieriPath edge m i) : PieriPath edge (m + 1) j :=
  ⟨⟨i, h⟩, s⟩

open Classical in
/-- A sum over the paths to a label of level `m + 1` is a sum over the edges to it and over
the paths that they continue. -/
theorem PieriPath.sum_snoc {M : Type*} [AddCommMonoid M] {m : ℕ} {j : I (m + 1)}
    (f : PieriPath edge (m + 1) j → M) :
    ∑ q, f q = ∑ i : I m, if h : edge m i j then ∑ s : PieriPath edge m i, f (snoc h s) else 0 :=
  PieriPath.sum_succ f

/-- Path idempotents for an object `X` of a `k`-linear monoidal category, with labels `I m` at
level `m` and the relation `edge` between consecutive levels: one label at level `0`, a path
to every label, and for every path `s` to a label of level `m` an idempotent `p s` of the
`m`-th tensor power of `X`. The idempotents of one level are orthogonal, nonzero, with sum `𝟙`;
the idempotent of a path lies under that of its truncation tensored with `X`;
`p s ≫ f ≫ p s` is a multiple of `p s`, `p s ≫ f ≫ p s'` vanishes for paths to different
labels, and the idempotents of two paths to one label are equivalent; and isomorphisms
`X ⊗ lpow X m ≅ lpow X m ⊗ X` carry `X ◁ p s` to `p s ▷ X`. -/
structure PathIdempotents (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (X : C) (I : ℕ → Type) [∀ m, Fintype (I m)]
    (edge : ∀ m, I m → I (m + 1) → Prop) where
  /-- The label of level `0`. -/
  root : I 0
  /-- There is only one label of level `0`. -/
  root_unique : ∀ i : I 0, i = root
  /-- Every label is the end of a path. -/
  nonempty_path : ∀ m (i : I m), Nonempty (PieriPath edge m i)
  /-- The idempotent of a path. -/
  p : ∀ (m : ℕ) (i : I m), PieriPath edge m i → (lpow X m ⟶ lpow X m)
  /-- The idempotents are idempotent. -/
  idem : ∀ m i s, p m i s ≫ p m i s = p m i s
  /-- The idempotents of different paths of one level are orthogonal. -/
  orth : ∀ m (a b : Σ i : I m, PieriPath edge m i), a ≠ b → p m a.1 a.2 ≫ p m b.1 b.2 = 0
  /-- The idempotents of one level have sum `𝟙`. -/
  sum : ∀ m, ∑ a : Σ i : I m, PieriPath edge m i, p m a.1 a.2 = 𝟙 (lpow X m)
  /-- The idempotents are not zero. -/
  ne_zero : ∀ m i s, p m i s ≠ 0
  /-- The idempotent of a path lies under that of its truncation tensored with `X`. -/
  succ : ∀ m (i : I m) (j : I (m + 1)) (h : edge m i j) (s : PieriPath edge m i),
    p (m + 1) j (PieriPath.snoc h s) ≫ (p m i s ▷ X) = p (m + 1) j (PieriPath.snoc h s) ∧
      (p m i s ▷ X) ≫ p (m + 1) j (PieriPath.snoc h s) = p (m + 1) j (PieriPath.snoc h s)
  /-- The endomorphisms of the image of an idempotent are scalars. -/
  scalar : ∀ m i s (f : lpow X m ⟶ lpow X m), ∃ c : k, p m i s ≫ f ≫ p m i s = c • p m i s
  /-- There are no nonzero morphisms between the images of idempotents of different labels. -/
  zero : ∀ m (i i' : I m) s s' (f : lpow X m ⟶ lpow X m), i ≠ i' →
    p m i s ≫ f ≫ p m i' s' = 0
  /-- The idempotents of two paths to one label are equivalent. -/
  iso : ∀ m (i : I m) (s s' : PieriPath edge m i), ∃ u u' : lpow X m ⟶ lpow X m,
    p m i s ≫ u ≫ p m i s' ≫ u' ≫ p m i s = p m i s
  /-- `X` commutes with its tensor powers up to isomorphism. -/
  swap : ∀ m, X ⊗ lpow X m ≅ lpow X m ⊗ X
  /-- The isomorphisms carry `X ◁ p s` to `p s ▷ X`. -/
  swap_comm : ∀ m i s, (X ◁ p m i s) ≫ (swap m).hom = (swap m).hom ≫ (p m i s ▷ X)

namespace PathIdempotents

variable {X : C} (Q : PathIdempotents k X I edge)

/-- A path to a label, chosen once and for all. -/
noncomputable def rep (m : ℕ) (i : I m) : PieriPath edge m i :=
  (Q.nonempty_path m i).some

/-- The idempotent of the path to the label of level `0` is the identity. -/
theorem p_zero (i : I 0) (s : PieriPath edge 0 i) : Q.p 0 i s = 𝟙 (𝟙_ C) := by
  have h := Fintype.sum_eq_single (⟨i, s⟩ : Σ i : I 0, PieriPath edge 0 i)
    (f := fun a : Σ i : I 0, PieriPath edge 0 i => Q.p 0 a.1 a.2) fun b hb => by
      obtain ⟨i', s'⟩ := b
      obtain rfl : i' = i := by rw [Q.root_unique i', Q.root_unique i]
      exact absurd (by rw [Subsingleton.elim s' s]) hb
  rw [← Q.sum 0, h]

section Sums

variable [MonoidalPreadditive C]

/-- The idempotent of a path tensored with `X` annihilates the idempotents of the paths that do
not continue it. -/
theorem whiskerRight_p_comp_p_of_ne {m : ℕ} {i i' : I m} {j : I (m + 1)} (h' : edge m i' j)
    (s : PieriPath edge m i) (s' : PieriPath edge m i')
    (hne : (⟨i, s⟩ : Σ i : I m, PieriPath edge m i) ≠ ⟨i', s'⟩) :
    Q.p m i s ▷ X ≫ Q.p (m + 1) j (PieriPath.snoc h' s') = 0 := by
  rw [← (Q.succ m i' j h' s').2, ← comp_whiskerRight_assoc, Q.orth m ⟨i, s⟩ ⟨i', s'⟩ hne,
    MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]

open Classical in
/-- The idempotent of a path tensored with `X` is the sum of the idempotents of the paths that
continue it. -/
theorem sum_p_succ (m : ℕ) (i : I m) (s : PieriPath edge m i) :
    (∑ j : I (m + 1), if h : edge m i j then Q.p (m + 1) j (PieriPath.snoc h s) else 0) =
      Q.p m i s ▷ X := by
  have h1 : Q.p m i s ▷ X = ∑ j : I (m + 1), ∑ t : PieriPath edge (m + 1) j,
      Q.p m i s ▷ X ≫ Q.p (m + 1) j t := by
    conv_lhs => rw [← Category.comp_id (Q.p m i s ▷ X), ← Q.sum (m + 1)]
    rw [Preadditive.comp_sum, Fintype.sum_sigma]
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PieriPath.sum_snoc, Finset.sum_eq_single i]
  · by_cases h : edge m i j
    · rw [dif_pos h, dif_pos h, Finset.sum_eq_single s]
      · exact (Q.succ m i j h s).2.symm
      · intro s' _ hs'
        exact Q.whiskerRight_p_comp_p_of_ne h s s' fun e =>
          hs' (eq_of_heq (Sigma.mk.inj e).2).symm
      · intro hs
        exact absurd (Finset.mem_univ s) hs
    · rw [dif_neg h, dif_neg h]
  · intro i' _ hi'
    by_cases h' : edge m i' j
    · rw [dif_pos h']
      exact Finset.sum_eq_zero fun s' _ =>
        Q.whiskerRight_p_comp_p_of_ne h' s s' fun e => hi' (Sigma.mk.inj e).1.symm
    · rw [dif_neg h']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Before a morphism that ends with the idempotent of a path to `j`, the idempotent of a path
tensored with `X` may be replaced by the idempotent of its continuation to `j`. -/
theorem whiskerRight_p_comp_comp_p {m : ℕ} {i : I m} {j : I (m + 1)} (h : edge m i j)
    (s : PieriPath edge m i) (t : PieriPath edge (m + 1) j)
    (f : lpow X (m + 1) ⟶ lpow X (m + 1)) :
    Q.p m i s ▷ X ≫ f ≫ Q.p (m + 1) j t =
      Q.p (m + 1) j (PieriPath.snoc h s) ≫ f ≫ Q.p (m + 1) j t := by
  classical
  rw [← Q.sum_p_succ m i s, Preadditive.sum_comp, Finset.sum_eq_single j]
  · rw [dif_pos h]
  · intro j' _ hj'
    by_cases h' : edge m i j'
    · rw [dif_pos h']
      exact Q.zero (m + 1) j' j _ t f hj'
    · rw [dif_neg h', Limits.zero_comp]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- After a morphism that begins with the idempotent of a path to `j`, the idempotent of a path
tensored with `X` may be replaced by the idempotent of its continuation to `j`. -/
theorem p_comp_comp_whiskerRight_p {m : ℕ} {i : I m} {j : I (m + 1)} (h : edge m i j)
    (s : PieriPath edge m i) (t : PieriPath edge (m + 1) j)
    (f : lpow X (m + 1) ⟶ lpow X (m + 1)) :
    Q.p (m + 1) j t ≫ f ≫ Q.p m i s ▷ X =
      Q.p (m + 1) j t ≫ f ≫ Q.p (m + 1) j (PieriPath.snoc h s) := by
  classical
  rw [← Q.sum_p_succ m i s, Preadditive.comp_sum, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [dif_pos h]
  · intro j' _ hj'
    by_cases h' : edge m i j'
    · rw [dif_pos h']
      exact Q.zero (m + 1) j j' t _ f (Ne.symm hj')
    · rw [dif_neg h', Limits.comp_zero, Limits.comp_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end Sums

variable [IsIdempotentComplete C]

/-- The image of the idempotent of the chosen path to a label. -/
noncomputable def T (m : ℕ) (i : I m) : C :=
  (IsIdempotentComplete.idempotents_split _ _ (Q.idem m i (Q.rep m i))).choose

/-- The inclusion of the image of the idempotent of the chosen path. -/
noncomputable def ι (m : ℕ) (i : I m) : Q.T m i ⟶ lpow X m :=
  (IsIdempotentComplete.idempotents_split _ _ (Q.idem m i (Q.rep m i))).choose_spec.choose

/-- The projection onto the image of the idempotent of the chosen path. -/
noncomputable def π (m : ℕ) (i : I m) : lpow X m ⟶ Q.T m i :=
  (IsIdempotentComplete.idempotents_split _ _
    (Q.idem m i (Q.rep m i))).choose_spec.choose_spec.choose

/-- The inclusion is a section of the projection. -/
@[reassoc (attr := simp)]
theorem ι_π (m : ℕ) (i : I m) : Q.ι m i ≫ Q.π m i = 𝟙 (Q.T m i) :=
  (IsIdempotentComplete.idempotents_split _ _
    (Q.idem m i (Q.rep m i))).choose_spec.choose_spec.choose_spec.1

/-- The projection followed by the inclusion is the idempotent of the chosen path. -/
@[reassoc]
theorem π_ι (m : ℕ) (i : I m) : Q.π m i ≫ Q.ι m i = Q.p m i (Q.rep m i) :=
  (IsIdempotentComplete.idempotents_split _ _
    (Q.idem m i (Q.rep m i))).choose_spec.choose_spec.choose_spec.2

/-- The inclusion absorbs the idempotent of the chosen path. -/
@[reassoc (attr := simp)]
theorem ι_p (m : ℕ) (i : I m) : Q.ι m i ≫ Q.p m i (Q.rep m i) = Q.ι m i := by
  rw [← π_ι, ι_π_assoc]

/-- The projection absorbs the idempotent of the chosen path. -/
@[simp]
theorem p_π (m : ℕ) (i : I m) : Q.p m i (Q.rep m i) ≫ Q.π m i = Q.π m i := by
  rw [← π_ι, Category.assoc, ι_π, Category.comp_id]

/-- The images of the idempotents are not zero. -/
theorem id_T_ne_zero (m : ℕ) (i : I m) : 𝟙 (Q.T m i) ≠ 0 := fun h =>
  Q.ne_zero m i (Q.rep m i) (by
    rw [← π_ι, ← Category.id_comp (Q.ι m i), h, Limits.zero_comp, Limits.comp_zero])

/-- Endomorphisms of the images of the idempotents are scalars. -/
theorem exists_eq_smul_id (m : ℕ) (i : I m) (f : Q.T m i ⟶ Q.T m i) :
    ∃ c : k, f = c • 𝟙 (Q.T m i) := by
  obtain ⟨c, hc⟩ := Q.scalar m i (Q.rep m i) (Q.π m i ≫ f ≫ Q.ι m i)
  refine ⟨c, ?_⟩
  have h := congrArg (fun g => Q.ι m i ≫ g ≫ Q.π m i) hc
  simpa [Linear.comp_smul, Linear.smul_comp] using h

/-- There are no nonzero morphisms between the images of the idempotents of different
labels. -/
theorem eq_zero_of_ne {m : ℕ} {i i' : I m} (h : i ≠ i') (f : Q.T m i ⟶ Q.T m i') : f = 0 := by
  have h0 := Q.zero m i i' (Q.rep m i) (Q.rep m i') (Q.π m i ≫ f ≫ Q.ι m i') h
  have h1 := congrArg (fun g => Q.ι m i ≫ g ≫ Q.π m i') h0
  simpa using h1

/-- The idempotent of a path splits through the image of the idempotent of the chosen path to
the same label. -/
theorem exists_splitting (m : ℕ) (i : I m) (s : PieriPath edge m i) :
    ∃ (a : Q.T m i ⟶ lpow X m) (b : lpow X m ⟶ Q.T m i),
      a ≫ b = 𝟙 (Q.T m i) ∧ b ≫ a = Q.p m i s := by
  obtain ⟨u, u', hu⟩ := Q.iso m i s (Q.rep m i)
  have hba : (Q.p m i s ≫ u ≫ Q.π m i) ≫ Q.ι m i ≫ u' ≫ Q.p m i s = Q.p m i s := by
    simp only [Category.assoc, π_ι_assoc]
    exact hu
  refine ⟨Q.ι m i ≫ u' ≫ Q.p m i s, Q.p m i s ≫ u ≫ Q.π m i, ?_, hba⟩
  obtain ⟨c, hc⟩ := Q.exists_eq_smul_id m i
    ((Q.ι m i ≫ u' ≫ Q.p m i s) ≫ Q.p m i s ≫ u ≫ Q.π m i)
  refine eq_of_idem_of_eq_smul ?_ (Category.id_comp _) (fun h0 => Q.ne_zero m i s ?_) hc
  · have h1 : (Q.ι m i ≫ u' ≫ Q.p m i s) ≫ Q.p m i s = Q.ι m i ≫ u' ≫ Q.p m i s := by
      simp only [Category.assoc, Q.idem]
    calc ((Q.ι m i ≫ u' ≫ Q.p m i s) ≫ Q.p m i s ≫ u ≫ Q.π m i) ≫
          (Q.ι m i ≫ u' ≫ Q.p m i s) ≫ Q.p m i s ≫ u ≫ Q.π m i
        = (Q.ι m i ≫ u' ≫ Q.p m i s) ≫
            ((Q.p m i s ≫ u ≫ Q.π m i) ≫ Q.ι m i ≫ u' ≫ Q.p m i s) ≫
              Q.p m i s ≫ u ≫ Q.π m i := by simp only [Category.assoc]
      _ = (Q.ι m i ≫ u' ≫ Q.p m i s) ≫ Q.p m i s ≫ u ≫ Q.π m i := by
          rw [hba, ← Category.assoc, h1]
  · calc Q.p m i s
        = ((Q.p m i s ≫ u ≫ Q.π m i) ≫ Q.ι m i ≫ u' ≫ Q.p m i s) ≫
            (Q.p m i s ≫ u ≫ Q.π m i) ≫ Q.ι m i ≫ u' ≫ Q.p m i s := by rw [hba, Q.idem]
      _ = (Q.p m i s ≫ u ≫ Q.π m i) ≫
            ((Q.ι m i ≫ u' ≫ Q.p m i s) ≫ Q.p m i s ≫ u ≫ Q.π m i) ≫
              Q.ι m i ≫ u' ≫ Q.p m i s := by simp only [Category.assoc]
      _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]

/-- The inclusion of the object of a label into the tensor power, along a path. -/
noncomputable def inc (m : ℕ) (i : I m) (s : PieriPath edge m i) : Q.T m i ⟶ lpow X m :=
  (Q.exists_splitting m i s).choose

/-- The projection of the tensor power onto the object of a label, along a path. -/
noncomputable def prj (m : ℕ) (i : I m) (s : PieriPath edge m i) : lpow X m ⟶ Q.T m i :=
  (Q.exists_splitting m i s).choose_spec.choose

/-- The inclusion along a path is a section of the projection along it. -/
@[reassoc (attr := simp)]
theorem inc_prj (m : ℕ) (i : I m) (s : PieriPath edge m i) :
    Q.inc m i s ≫ Q.prj m i s = 𝟙 (Q.T m i) :=
  (Q.exists_splitting m i s).choose_spec.choose_spec.1

/-- The projection along a path followed by the inclusion along it is the idempotent of the
path. -/
@[reassoc]
theorem prj_inc (m : ℕ) (i : I m) (s : PieriPath edge m i) :
    Q.prj m i s ≫ Q.inc m i s = Q.p m i s :=
  (Q.exists_splitting m i s).choose_spec.choose_spec.2

/-- The inclusion along a path absorbs the idempotent of the path. -/
@[reassoc (attr := simp)]
theorem inc_p (m : ℕ) (i : I m) (s : PieriPath edge m i) :
    Q.inc m i s ≫ Q.p m i s = Q.inc m i s := by
  rw [← prj_inc, inc_prj_assoc]

/-- The projection along a path absorbs the idempotent of the path. -/
@[simp]
theorem p_prj (m : ℕ) (i : I m) (s : PieriPath edge m i) :
    Q.p m i s ≫ Q.prj m i s = Q.prj m i s := by
  rw [← prj_inc, Category.assoc, inc_prj, Category.comp_id]

/-- The object of the label of level `0` is the unit object. -/
noncomputable def unitIso : Q.T 0 Q.root ≅ 𝟙_ C where
  hom := Q.ι 0 Q.root
  inv := Q.π 0 Q.root
  hom_inv_id := Q.ι_π 0 Q.root
  inv_hom_id := by rw [π_ι, p_zero]

/-- The isomorphism `X ⊗ T m i ≅ T m i ⊗ X` cut out of `X ⊗ lpow X m ≅ lpow X m ⊗ X`. -/
noncomputable def swapT (m : ℕ) (i : I m) : X ⊗ Q.T m i ≅ Q.T m i ⊗ X where
  hom := X ◁ Q.ι m i ≫ (Q.swap m).hom ≫ Q.π m i ▷ X
  inv := Q.ι m i ▷ X ≫ (Q.swap m).inv ≫ X ◁ Q.π m i
  hom_inv_id := by
    calc (X ◁ Q.ι m i ≫ (Q.swap m).hom ≫ Q.π m i ▷ X) ≫
          Q.ι m i ▷ X ≫ (Q.swap m).inv ≫ X ◁ Q.π m i
        = X ◁ Q.ι m i ≫ ((Q.swap m).hom ≫ Q.p m i (Q.rep m i) ▷ X) ≫
            (Q.swap m).inv ≫ X ◁ Q.π m i := by
          rw [← π_ι, comp_whiskerRight]
          simp only [Category.assoc]
      _ = X ◁ (Q.ι m i ≫ Q.p m i (Q.rep m i) ≫ Q.π m i) := by
          rw [← Q.swap_comm]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp]
      _ = 𝟙 _ := by rw [ι_p_assoc, ι_π, whiskerLeft_id]
  inv_hom_id := by
    calc (Q.ι m i ▷ X ≫ (Q.swap m).inv ≫ X ◁ Q.π m i) ≫
          X ◁ Q.ι m i ≫ (Q.swap m).hom ≫ Q.π m i ▷ X
        = Q.ι m i ▷ X ≫ (Q.swap m).inv ≫ (X ◁ Q.p m i (Q.rep m i) ≫ (Q.swap m).hom) ≫
            Q.π m i ▷ X := by
          rw [← π_ι, whiskerLeft_comp]
          simp only [Category.assoc]
      _ = (Q.ι m i ≫ Q.p m i (Q.rep m i) ≫ Q.π m i) ▷ X := by
          rw [Q.swap_comm]
          simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]
      _ = 𝟙 _ := by rw [ι_p_assoc, ι_π, id_whiskerRight]

open Classical in
/-- The inclusion of `T (m + 1) j` into `T m i ⊗ X`: along the chosen path to `i` followed by
`j`, and zero off the edges. -/
noncomputable def inclR {m : ℕ} (i : I m) (j : I (m + 1)) : Q.T (m + 1) j ⟶ Q.T m i ⊗ X :=
  if h : edge m i j then Q.inc (m + 1) j (PieriPath.snoc h (Q.rep m i)) ≫ Q.π m i ▷ X else 0

open Classical in
/-- The projection of `T m i ⊗ X` onto `T (m + 1) j`: along the chosen path to `i` followed by
`j`, and zero off the edges. -/
noncomputable def projR {m : ℕ} (i : I m) (j : I (m + 1)) : Q.T m i ⊗ X ⟶ Q.T (m + 1) j :=
  if h : edge m i j then Q.ι m i ▷ X ≫ Q.prj (m + 1) j (PieriPath.snoc h (Q.rep m i)) else 0

/-- Off the edges the inclusion is zero. -/
theorem inclR_eq_zero {m : ℕ} (i : I m) (j : I (m + 1)) (h : ¬ edge m i j) :
    Q.inclR i j = 0 :=
  dif_neg h

/-- Off the edges the projection is zero. -/
theorem projR_eq_zero {m : ℕ} (i : I m) (j : I (m + 1)) (h : ¬ edge m i j) :
    Q.projR i j = 0 :=
  dif_neg h

/-- Along an edge the inclusion is a section of the projection. -/
theorem inclR_projR {m : ℕ} (i : I m) (j : I (m + 1)) (h : edge m i j) :
    Q.inclR i j ≫ Q.projR i j = 𝟙 (Q.T (m + 1) j) := by
  rw [inclR, projR, dif_pos h, dif_pos h]
  calc (Q.inc (m + 1) j (PieriPath.snoc h (Q.rep m i)) ≫ Q.π m i ▷ X) ≫
        Q.ι m i ▷ X ≫ Q.prj (m + 1) j (PieriPath.snoc h (Q.rep m i))
      = (Q.inc (m + 1) j (PieriPath.snoc h (Q.rep m i)) ≫
          Q.p (m + 1) j (PieriPath.snoc h (Q.rep m i)) ≫ Q.p m i (Q.rep m i) ▷ X) ≫
            Q.prj (m + 1) j (PieriPath.snoc h (Q.rep m i)) := by
        rw [inc_p_assoc, ← π_ι, comp_whiskerRight]
        simp only [Category.assoc]
    _ = 𝟙 _ := by rw [(Q.succ m i j h (Q.rep m i)).1, inc_p, inc_prj]

/-- Along an edge the projection followed by the inclusion is the idempotent of the chosen path
followed by the edge, between the inclusion and the projection of the chosen path. -/
theorem projR_inclR {m : ℕ} (i : I m) (j : I (m + 1)) (h : edge m i j) :
    Q.projR i j ≫ Q.inclR i j =
      Q.ι m i ▷ X ≫ Q.p (m + 1) j (PieriPath.snoc h (Q.rep m i)) ≫ Q.π m i ▷ X := by
  rw [inclR, projR, dif_pos h, dif_pos h]
  simp only [Category.assoc, prj_inc_assoc]

variable [MonoidalPreadditive C]

/-- `T m i ⊗ X` is the direct sum of the `T (m + 1) j` along the edges from `i`. -/
theorem sum_projR_inclR {m : ℕ} (i : I m) :
    ∑ j, Q.projR i j ≫ Q.inclR i j = 𝟙 (Q.T m i ⊗ X) := by
  classical
  have h1 : ∀ j : I (m + 1), Q.projR i j ≫ Q.inclR i j =
      Q.ι m i ▷ X ≫ (if h : edge m i j then Q.p (m + 1) j (PieriPath.snoc h (Q.rep m i))
        else 0) ≫ Q.π m i ▷ X := by
    intro j
    by_cases h : edge m i j
    · rw [dif_pos h, Q.projR_inclR i j h]
    · rw [dif_neg h, Q.inclR_eq_zero i j h, Limits.comp_zero, Limits.zero_comp,
        Limits.comp_zero]
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    Q.sum_p_succ, ← comp_whiskerRight, ← comp_whiskerRight, p_π, ι_π, id_whiskerRight]

/-- A splitting of the idempotent of a path through the object of its label, tensored with
`X` and followed by the projection and the inclusion of an edge, splits the idempotent of the
path continued along the edge. -/
theorem splitting_succ {m : ℕ} {i : I m} {j : I (m + 1)} (h : edge m i j)
    (s : PieriPath edge m i) (A : Q.T m i ⟶ lpow X m) (B : lpow X m ⟶ Q.T m i)
    (hAB : A ≫ B = 𝟙 (Q.T m i)) (hBA : B ≫ A = Q.p m i s) :
    (B ▷ X ≫ Q.projR i j) ≫ Q.inclR i j ≫ A ▷ X = Q.p (m + 1) j (PieriPath.snoc h s) := by
  have hA : A ≫ Q.p m i s = A := by rw [← hBA, reassoc_of% hAB]
  have hB : Q.p m i s ≫ B = B := by rw [← hBA, Category.assoc, hAB, Category.comp_id]
  have hF : Q.p m i s ▷ X ≫ (B ≫ Q.ι m i) ▷ X = (B ≫ Q.ι m i) ▷ X := by
    rw [← comp_whiskerRight, reassoc_of% hB]
  have hG : (Q.π m i ≫ A) ▷ X ≫ Q.p m i s ▷ X = (Q.π m i ≫ A) ▷ X := by
    rw [← comp_whiskerRight, Category.assoc, hA]
  have h1 : (B ≫ Q.ι m i) ▷ X ≫ Q.prj (m + 1) j (PieriPath.snoc h (Q.rep m i)) =
      Q.p (m + 1) j (PieriPath.snoc h s) ≫ (B ≫ Q.ι m i) ▷ X ≫
        Q.prj (m + 1) j (PieriPath.snoc h (Q.rep m i)) := by
    have h3 := Q.whiskerRight_p_comp_comp_p h s (PieriPath.snoc h (Q.rep m i))
      ((B ≫ Q.ι m i) ▷ X)
    rw [reassoc_of% hF] at h3
    have h4 := congrArg (· ≫ Q.prj (m + 1) j (PieriPath.snoc h (Q.rep m i))) h3
    simpa only [Category.assoc, p_prj] using h4
  have h2 : Q.inc (m + 1) j (PieriPath.snoc h (Q.rep m i)) ≫ (Q.π m i ≫ A) ▷ X =
      Q.inc (m + 1) j (PieriPath.snoc h (Q.rep m i)) ≫ (Q.π m i ≫ A) ▷ X ≫
        Q.p (m + 1) j (PieriPath.snoc h s) := by
    have h3 := Q.p_comp_comp_whiskerRight_p h s (PieriPath.snoc h (Q.rep m i))
      ((Q.π m i ≫ A) ▷ X)
    rw [hG] at h3
    have h4 := congrArg (Q.inc (m + 1) j (PieriPath.snoc h (Q.rep m i)) ≫ ·) h3
    simpa only [inc_p_assoc] using h4
  have he : (B ▷ X ≫ Q.projR i j) ≫ Q.inclR i j ≫ A ▷ X =
      Q.p (m + 1) j (PieriPath.snoc h s) ≫
        ((B ≫ Q.ι m i) ▷ X ≫ Q.prj (m + 1) j (PieriPath.snoc h (Q.rep m i)) ≫
          Q.inc (m + 1) j (PieriPath.snoc h (Q.rep m i)) ≫ (Q.π m i ≫ A) ▷ X) ≫
          Q.p (m + 1) j (PieriPath.snoc h s) := by
    calc (B ▷ X ≫ Q.projR i j) ≫ Q.inclR i j ≫ A ▷ X
        = ((B ≫ Q.ι m i) ▷ X ≫ Q.prj (m + 1) j (PieriPath.snoc h (Q.rep m i))) ≫
            (Q.inc (m + 1) j (PieriPath.snoc h (Q.rep m i)) ≫ (Q.π m i ≫ A) ▷ X) := by
          rw [inclR, projR, dif_pos h, dif_pos h]
          simp only [comp_whiskerRight, Category.assoc]
      _ = _ := by
          rw [h1, h2]
          simp only [Category.assoc, Q.idem]
  have h5 : (Q.inclR i j ≫ A ▷ X) ≫ B ▷ X ≫ Q.projR i j = 𝟙 (Q.T (m + 1) j) := by
    rw [Category.assoc, ← comp_whiskerRight_assoc, hAB, id_whiskerRight, Category.id_comp,
      Q.inclR_projR i j h]
  obtain ⟨c, hc⟩ := Q.scalar (m + 1) j (PieriPath.snoc h s)
    ((B ≫ Q.ι m i) ▷ X ≫ Q.prj (m + 1) j (PieriPath.snoc h (Q.rep m i)) ≫
      Q.inc (m + 1) j (PieriPath.snoc h (Q.rep m i)) ≫ (Q.π m i ≫ A) ▷ X)
  refine eq_of_idem_of_eq_smul ?_ (Q.idem _ _ _) (fun h0 => Q.id_T_ne_zero (m + 1) j ?_)
    (he.trans hc)
  · calc ((B ▷ X ≫ Q.projR i j) ≫ Q.inclR i j ≫ A ▷ X) ≫
          (B ▷ X ≫ Q.projR i j) ≫ Q.inclR i j ≫ A ▷ X
        = (B ▷ X ≫ Q.projR i j) ≫ ((Q.inclR i j ≫ A ▷ X) ≫ B ▷ X ≫ Q.projR i j) ≫
            Q.inclR i j ≫ A ▷ X := by simp only [Category.assoc]
      _ = (B ▷ X ≫ Q.projR i j) ≫ Q.inclR i j ≫ A ▷ X := by rw [h5, Category.id_comp]
  · calc 𝟙 (Q.T (m + 1) j)
        = ((Q.inclR i j ≫ A ▷ X) ≫ B ▷ X ≫ Q.projR i j) ≫
            (Q.inclR i j ≫ A ▷ X) ≫ B ▷ X ≫ Q.projR i j := by rw [h5, Category.id_comp]
      _ = (Q.inclR i j ≫ A ▷ X) ≫ ((B ▷ X ≫ Q.projR i j) ≫ Q.inclR i j ≫ A ▷ X) ≫
            B ▷ X ≫ Q.projR i j := by simp only [Category.assoc]
      _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]

/-- The Pieri system of path idempotents: the images of the idempotents of the chosen
paths. -/
noncomputable def pieri : PieriSystem k X I edge where
  T := Q.T
  orth m := fun i i' h => ⟨fun f g => by rw [Q.eq_zero_of_ne h f, Q.eq_zero_of_ne h g]⟩
  scalar := Q.exists_eq_smul_id
  ne_zero := Q.id_T_ne_zero
  root := Q.root
  root_unique := Q.root_unique
  unitIso := Q.unitIso
  inclR := Q.inclR
  projR := Q.projR
  inclR_projR := Q.inclR_projR
  inclR_eq_zero := Q.inclR_eq_zero
  projR_eq_zero := Q.projR_eq_zero
  sum_projR_inclR := Q.sum_projR_inclR
  inclL i j := Q.inclR i j ≫ (Q.swapT _ i).inv
  projL i j := (Q.swapT _ i).hom ≫ Q.projR i j
  inclL_projL i j h := by rw [Category.assoc, Iso.inv_hom_id_assoc, Q.inclR_projR i j h]
  inclL_eq_zero i j h := by rw [Q.inclR_eq_zero i j h, Limits.zero_comp]
  projL_eq_zero i j h := by rw [Q.projR_eq_zero i j h, Limits.comp_zero]
  sum_projL_inclL i := by
    have h1 : ∀ j, ((Q.swapT _ i).hom ≫ Q.projR i j) ≫ Q.inclR i j ≫ (Q.swapT _ i).inv =
        (Q.swapT _ i).hom ≫ (Q.projR i j ≫ Q.inclR i j) ≫ (Q.swapT _ i).inv := fun j => by
      simp only [Category.assoc]
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      Q.sum_projR_inclR, Category.id_comp, Iso.hom_inv_id]

/-- The idempotents of the Pieri system along the paths are the given ones. -/
theorem pieri_proj_incl : ∀ (m : ℕ) (i : I m) (s : PieriPath edge m i),
    Q.pieri.proj m i s ≫ Q.pieri.incl m i s = Q.p m i s
  | 0, i, s => by
    rw [Q.p_zero]
    show (Q.pieri.unitIso.inv ≫ eqToHom _) ≫ (eqToHom _ ≫ Q.pieri.unitIso.hom) = _
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id]
  | m + 1, _, ⟨⟨i, h⟩, s⟩ =>
    Q.splitting_succ h s (Q.pieri.incl m i s) (Q.pieri.proj m i s) (Q.pieri.incl_proj_self s)
      (pieri_proj_incl m i s)

end PathIdempotents

/-- **A Pieri system from path idempotents.** Let the tensor powers of `X` carry orthogonal
idempotents `p s`, one for every path `s` of labels, nonzero, with sum `𝟙`, such that the
idempotent of a path lies under that of its truncation tensored with `X`; such that
`p s ≫ f ≫ p s'` is a multiple of `p s` when `s' = s`, vanishes when the labels differ, and is
invertible for some `f` when the labels agree; and let `X ⊗ lpow X m ≅ lpow X m ⊗ X` carry
`X ◁ p s` to `p s ▷ X`. Then `X` has a Pieri system whose idempotents along the paths are
the `p s`. -/
theorem PieriSystem.exists_of_pathIdempotents [MonoidalPreadditive C] [IsIdempotentComplete C]
    (X : C) (root : I 0) (hroot : ∀ i : I 0, i = root)
    (hpath : ∀ m (i : I m), Nonempty (PieriPath edge m i))
    (p : ∀ (m : ℕ) (i : I m), PieriPath edge m i → (lpow X m ⟶ lpow X m))
    (h_idem : ∀ m i s, p m i s ≫ p m i s = p m i s)
    (h_orth : ∀ m (a b : Σ i : I m, PieriPath edge m i), a ≠ b → p m a.1 a.2 ≫ p m b.1 b.2 = 0)
    (h_sum : ∀ m, ∑ a : Σ i : I m, PieriPath edge m i, p m a.1 a.2 = 𝟙 (lpow X m))
    (h_ne : ∀ m i s, p m i s ≠ 0)
    (h_succ : ∀ m (i : I m) (j : I (m + 1)) (h : edge m i j) (s : PieriPath edge m i),
      p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫ (p m i s ▷ X) = p (m + 1) j ⟨⟨i, h⟩, s⟩ ∧
        (p m i s ▷ X) ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ = p (m + 1) j ⟨⟨i, h⟩, s⟩)
    (h_scalar : ∀ m i s (f : lpow X m ⟶ lpow X m), ∃ c : k,
      p m i s ≫ f ≫ p m i s = c • p m i s)
    (h_zero : ∀ m (i i' : I m) s s' (f : lpow X m ⟶ lpow X m), i ≠ i' →
      p m i s ≫ f ≫ p m i' s' = 0)
    (h_iso : ∀ m (i : I m) (s s' : PieriPath edge m i), ∃ u u' : lpow X m ⟶ lpow X m,
      p m i s ≫ u ≫ p m i s' ≫ u' ≫ p m i s = p m i s)
    (swap : ∀ m, X ⊗ lpow X m ≅ lpow X m ⊗ X)
    (h_swap : ∀ m i s, (X ◁ p m i s) ≫ (swap m).hom = (swap m).hom ≫ (p m i s ▷ X)) :
    ∃ P : PieriSystem k X I edge, ∀ m i (s : PieriPath edge m i),
      P.proj m i s ≫ P.incl m i s = p m i s :=
  let Q : PathIdempotents k X I edge :=
    { root := root
      root_unique := hroot
      nonempty_path := hpath
      p := p
      idem := h_idem
      orth := h_orth
      sum := h_sum
      ne_zero := h_ne
      succ := h_succ
      scalar := h_scalar
      zero := h_zero
      iso := h_iso
      swap := swap
      swap_comm := h_swap }
  ⟨Q.pieri, Q.pieri_proj_incl⟩

end KazhdanWenzl
