import Canon.Lemmas.InfinityCat.ActCellConnected
import Canon.Lemmas.InfinityCat.CompPred
import Canon.Lemmas.InfinityCat.TruthValuesComposite
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Order.Hom.Order

/-!
# Composite predicates for one tensor product as chains of bimodules

For a semilattice `L`, the category `Bim L` has the elements of `L` as objects, the elements
above `a` and `b` as arrows from `a` to `b`, and the supremum as composition.  With the supremum
as tensor product every element is an algebra, the elements above two algebras are their
bimodules, and the supremum of two bimodules is their tensor product over the algebra in the
middle.  Every isomorphism of `Bim L` is an identity.

A composite monotone predicate on the boxes of an object `I` of `Δ¹` holds at a box cut into
two boxes exactly when it holds at one of them.  So a monotone family `P₀ ≤ … ≤ Pₘ` of such
predicates is a chain, of the length of `I`, of arrows of `Bim` of the monotone families of
`m + 1` truth values: the object at `i` consists of the values at the box from `i` to `i`, the
arrow over `i ≤ j` of the values at the box from `i` to `j`.  Restriction of the predicates
along a morphism of `Δ¹` is the action of the morphism on the nerve of this category.

## Main definitions

* `Bim`: the category of algebras and bimodules in a semilattice.
* `DeltaN.box`: the box of an object of `Δ¹` with given ends.
* `PropFam.CompPred.bimEquiv`: monotone families of composite monotone predicates as chains of
  algebras and bimodules.
* `PropFam.CompPred.zeroOrderIso`: the composite monotone predicates on the boxes of `⦋0⦌` are
  the truth values.

## Main results

* `Bim.eq_eqToHom_of_isIso`: every isomorphism of `Bim L` is an identity.
* `PropFam.CompPred.box_iff`: the value of a composite monotone predicate at a box cut into two.
* `PropFam.CompPred.bimEquiv_eq_nerve_map`: restriction of predicates in terms of the nerve.
-/

universe w u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

/-- The objects of the category of algebras and bimodules in a semilattice `L` with the supremum
as tensor product: the elements of `L`.  An arrow from `a` to `b` is an element of `L` above
`a` and `b`, and arrows are composed by the supremum. -/
@[ext]
structure Bim (L : Type u) where
  /-- The underlying element. -/
  val : L

namespace Bim

variable {L : Type u} [SemilatticeSup L]

/-- The category of algebras and bimodules in a semilattice: an arrow from `a` to `b` is an
element above `a` and `b`, the identity of `a` is `a`, and arrows are composed by the
supremum. -/
instance category : Category.{u} (Bim L) where
  Hom a b := {e : L // a.val ⊔ b.val ≤ e}
  id a := ⟨a.val, (sup_idem _).le⟩
  comp f g := ⟨f.1 ⊔ g.1, sup_le_sup (le_sup_left.trans f.2) (le_sup_right.trans g.2)⟩
  id_comp f := Subtype.ext (sup_eq_right.2 (le_sup_left.trans f.2))
  comp_id f := Subtype.ext (sup_eq_left.2 (le_sup_right.trans f.2))
  assoc _ _ _ := Subtype.ext (sup_assoc _ _ _)

@[ext]
theorem hom_ext {a b : Bim L} {f g : a ⟶ b} (h : f.1 = g.1) : f = g := Subtype.ext h

@[simp]
theorem id_val (a : Bim L) : (𝟙 a : a ⟶ a).1 = a.val := rfl

@[simp]
theorem comp_val {a b c : Bim L} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).1 = f.1 ⊔ g.1 := rfl

theorem eqToHom_val {a b : Bim L} (h : a = b) : (eqToHom h).1 = a.val := by
  subst h
  rfl

/-- Every isomorphism is an identity. -/
theorem eq_eqToHom_of_isIso {a b : Bim L} (f : a ⟶ b) [IsIso f] : ∃ h : a = b, f = eqToHom h := by
  have h1 : f.1 ⊔ (inv f).1 = a.val := congrArg Subtype.val (IsIso.hom_inv_id f)
  have h2 : (inv f).1 ⊔ f.1 = b.val := congrArg Subtype.val (IsIso.inv_hom_id f)
  have ha : f.1 = a.val := le_antisymm (le_sup_left.trans_eq h1) (le_sup_left.trans f.2)
  have hb : f.1 = b.val := le_antisymm (le_sup_right.trans_eq h2) (le_sup_right.trans f.2)
  have hab : a = b := by
    cases a; cases b
    exact congrArg Bim.mk (ha.symm.trans hb)
  exact ⟨hab, hom_ext (ha.trans (eqToHom_val hab).symm)⟩

/-- For a functor from a finite linear order, the arrow over `i ≤ l` is the supremum of the
arrows over `i ≤ j` and `j ≤ l`. -/
theorem map_val_eq_sup {N : ℕ} (F : Fin (N + 1) ⥤ Bim L) {i j l : Fin (N + 1)} (hij : i ≤ j)
    (hjl : j ≤ l) : (F.map (homOfLE (hij.trans hjl))).1 =
      (F.map (homOfLE hij)).1 ⊔ (F.map (homOfLE hjl)).1 :=
  congrArg Subtype.val (F.map_comp (homOfLE hij) (homOfLE hjl))

/-- For a functor from a finite linear order, the arrow over an interval lies below the arrow
over a larger interval. -/
theorem map_val_mono {N : ℕ} (F : Fin (N + 1) ⥤ Bim L) {i' i j j' : Fin (N + 1)} (h' : i' ≤ i)
    (h : i ≤ j) (h'' : j ≤ j') :
    (F.map (homOfLE h)).1 ≤ (F.map (homOfLE (h'.trans (h.trans h'')))).1 := by
  rw [map_val_eq_sup F h' (h.trans h''), map_val_eq_sup F h h'']
  exact le_sup_left.trans le_sup_right

/-- Two functors to the category of algebras and bimodules are equal if they give the same
bimodules. -/
theorem functor_ext {J : Type*} [Category J] {F G : J ⥤ Bim L}
    (h : ∀ {i j : J} (f : i ⟶ j), (F.map f).1 = (G.map f).1) : F = G := by
  have hobj : ∀ j, F.obj j = G.obj j := fun j => by
    have e := h (𝟙 j)
    rw [F.map_id, G.map_id, id_val, id_val] at e
    exact Bim.ext e
  refine CategoryTheory.Functor.ext hobj fun i j f => hom_ext ?_
  rw [comp_val, comp_val, eqToHom_val, eqToHom_val, h f, hobj i,
    sup_eq_left.2 (le_sup_right.trans (G.map f).2), sup_eq_right.2 (le_sup_left.trans (G.map f).2)]

/-- For a functor from a finite linear order and a property of the elements of `L` that holds
at a supremum only if it holds at one of the two elements: if the property holds at the arrow
over `i < j`, then it holds at the arrow over a unit interval between `i` and `j`. -/
theorem exists_unit_of_map_val {N : ℕ} (F : Fin (N + 1) ⥤ Bim L) (Q : L → Prop)
    (hQ : ∀ x y, Q (x ⊔ y) → Q x ∨ Q y) {i j : Fin (N + 1)} (h : i < j)
    (hq : Q (F.map (homOfLE h.le)).1) :
    ∃ s : Fin N, i ≤ s.castSucc ∧ s.succ ≤ j ∧
      Q (F.map (homOfLE (Fin.castSucc_le_succ s))).1 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (j : ℕ) = i + d + 1 :=
    ⟨j - i - 1, by have := Fin.lt_def.1 h; omega⟩
  have unit : ∀ {i j : Fin (N + 1)} (h : i < j), Q (F.map (homOfLE h.le)).1 →
      (j : ℕ) = i + 1 → ∃ s : Fin N, i ≤ s.castSucc ∧ s.succ ≤ j ∧
        Q (F.map (homOfLE (Fin.castSucc_le_succ s))).1 := fun {i j} h hq hd => by
    have hiN : (i : ℕ) < N := by have := j.2; omega
    obtain ⟨s, rfl, rfl⟩ : ∃ s : Fin N, s.castSucc = i ∧ s.succ = j :=
      ⟨⟨i, hiN⟩, Fin.ext rfl, Fin.ext hd.symm⟩
    exact ⟨s, le_rfl, le_rfl, hq⟩
  induction d generalizing i with
  | zero => exact unit h hq hd
  | succ d ih =>
    have hj := j.2
    obtain ⟨j', hj'⟩ : ∃ j' : Fin (N + 1), (j' : ℕ) = i + 1 := ⟨⟨i + 1, by omega⟩, rfl⟩
    have hij' : i < j' := Fin.lt_def.2 (by omega)
    have hj'j : j' < j := Fin.lt_def.2 (by omega)
    have e := map_val_eq_sup F hij'.le hj'j.le
    rw [e] at hq
    rcases hQ _ _ hq with h1 | h2
    · obtain ⟨s, hs1, hs2, hs3⟩ := unit hij' h1 hj'
      exact ⟨s, hs1, hs2.trans hj'j.le, hs3⟩
    · obtain ⟨s, hs1, hs2, hs3⟩ := ih hj'j h2 (by omega)
      exact ⟨s, hij'.le.trans hs1, hs2, hs3⟩

end Bim

namespace DeltaN

variable {I : Fin 1 → SimplexCategory}

/-- The lower end of a box of an object of `Δ¹`. -/
def lo (ξ : corolla.{u} 1 ⟶ of I) : Fin ((I 0).len + 1) := (ξ 0).toOrderHom 0

/-- The upper end of a box of an object of `Δ¹`. -/
def hi (ξ : corolla.{u} 1 ⟶ of I) : Fin ((I 0).len + 1) := (ξ 0).toOrderHom 1

theorem lo_le_hi (ξ : corolla.{u} 1 ⟶ of I) : lo ξ ≤ hi ξ :=
  (ξ 0).toOrderHom.monotone (Fin.zero_le _)

/-- The box of an object of `Δ¹` with given ends. -/
def box (i j : Fin ((I 0).len + 1)) (h : i ≤ j) : corolla.{u} 1 ⟶ of I :=
  fun k => Fin.cases (motive := fun k => ⦋1⦌ ⟶ I k)
    (SimplexCategory.mkOfLe (n := (I 0).len) i j h) (fun j => j.elim0) k

@[simp]
theorem lo_box (i j : Fin ((I 0).len + 1)) (h : i ≤ j) : lo (box.{u} (I := I) i j h) = i := rfl

@[simp]
theorem hi_box (i j : Fin ((I 0).len + 1)) (h : i ≤ j) : hi (box.{u} (I := I) i j h) = j := rfl

/-- A box is determined by its ends. -/
theorem hom_ext_lo_hi {ξ ξ' : corolla.{u} 1 ⟶ of I} (h0 : lo ξ = lo ξ') (h1 : hi ξ = hi ξ') :
    ξ = ξ' := by
  funext k
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  have key : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases key i with rfl | rfl
  · exact h0
  · exact h1

theorem box_lo_hi (ξ : corolla.{u} 1 ⟶ of I) : box.{u} (lo ξ) (hi ξ) (lo_le_hi ξ) = ξ :=
  hom_ext_lo_hi rfl rfl

/-- The composite of the box with ends `i ≤ j` and a morphism of `Δ¹` is the box with ends the
images of `i` and `j`. -/
theorem box_comp {I' : Fin 1 → SimplexCategory} (g : of.{u} I ⟶ of I')
    (i j : Fin ((I 0).len + 1)) (h : i ≤ j) :
    box.{u} i j h ≫ g =
      box.{u} ((g 0).toOrderHom i) ((g 0).toOrderHom j) ((g 0).toOrderHom.monotone h) :=
  hom_ext_lo_hi rfl rfl

/-- The object `⦋0⦌` of `Δ¹` has one box. -/
theorem eq_box_zero (ξ : corolla.{u} 1 ⟶ of fun _ => ⦋0⦌) : ξ = box.{u} 0 0 le_rfl :=
  hom_ext_lo_hi (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _)

theorem boxLE_iff {ξ ξ' : corolla.{u} 1 ⟶ of I} :
    BoxLE ξ ξ' ↔ lo ξ' ≤ lo ξ ∧ hi ξ ≤ hi ξ' :=
  ⟨fun h => h 0, fun h k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact h⟩

/-- A cell of the middle object of a factorisation of a box into an active and a cellular
morphism gives a box inside the given one, of length at most one. -/
theorem ActCell.cell_bounds {ξ : corolla.{u} 1 ⟶ of I} (a : ActCell ξ) (c : Cell a.mid.shape) :
    lo ξ ≤ lo (cellHom.{u} a.mid.shape c ≫ a.cell) ∧
      hi (cellHom.{u} a.mid.shape c ≫ a.cell) ≤ hi ξ ∧
      (hi (cellHom.{u} a.mid.shape c ≫ a.cell) : ℕ) ≤
        (lo (cellHom.{u} a.mid.shape c ≫ a.cell) : ℕ) + 1 := by
  have h0 : lo (cellHom.{u} a.mid.shape c ≫ a.cell) = (a.cell 0).toOrderHom (c 0).castSucc := by
    change (a.cell 0).toOrderHom ((SimplexCategory.mkOfSucc (c 0)).toOrderHom 0) = _
    rw [SimplexCategory.mkOfSucc_homToOrderHom_zero]
  have h1 : hi (cellHom.{u} a.mid.shape c ≫ a.cell) = (a.cell 0).toOrderHom (c 0).succ := by
    change (a.cell 0).toOrderHom ((SimplexCategory.mkOfSucc (c 0)).toOrderHom 1) = _
    rw [SimplexCategory.mkOfSucc_homToOrderHom_one]
  have e0 : lo ξ = (a.cell 0).toOrderHom 0 := by
    have h := congrArg lo a.fac
    rw [← h]
    exact congrArg (a.cell 0).toOrderHom (a.2.1 0).1
  have e1 : hi ξ = (a.cell 0).toOrderHom (Fin.last _) := by
    have h := congrArg hi a.fac
    rw [← h]
    exact congrArg (a.cell 0).toOrderHom (a.2.1 0).2
  rw [h0, h1, e0, e1]
  exact ⟨(a.cell 0).toOrderHom.monotone (Fin.zero_le _),
    (a.cell 0).toOrderHom.monotone (Fin.le_last _), a.2.2.1 0 (c 0)⟩

/-- A box of length at most one is a cell of the middle object of one of its factorisations
into an active and a cellular morphism. -/
theorem ActCell.exists_cell_eq_self (ξ : corolla.{u} 1 ⟶ of I) (h : (hi ξ : ℕ) ≤ (lo ξ : ℕ) + 1) :
    ∃ (a : ActCell ξ) (c : Cell a.mid.shape), cellHom.{u} a.mid.shape c ≫ a.cell = ξ := by
  have hc : IsCellular ξ := fun k i => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    have hi' : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hi'
    exact h
  refine ⟨ActCell.ofCellular ξ hc, fun _ => (⟨0, Nat.one_pos⟩ : Fin 1), ?_⟩
  exact (congrArg (· ≫ ξ) (cellHom_corolla.{u} (n := 1) _)).trans (Category.id_comp ξ)

/-- Every unit interval inside a box is a cell of the middle object of one of the
factorisations of the box into an active and a cellular morphism. -/
theorem ActCell.exists_cell_eq_box (ξ : corolla.{u} 1 ⟶ of I) (s : Fin (I 0).len)
    (h0 : lo ξ ≤ s.castSucc) (h1 : s.succ ≤ hi ξ) :
    ∃ (a : ActCell ξ) (c : Cell a.mid.shape),
      cellHom.{u} a.mid.shape c ≫ a.cell =
        box.{u} s.castSucc s.succ (Fin.castSucc_le_succ s) := by
  have h0' : (lo ξ : ℕ) ≤ s := h0
  have h1' : (s : ℕ) + 1 ≤ hi ξ := h1
  obtain ⟨c0, hc0⟩ : ∃ c0 : Fin ((hi ξ : ℕ) - (lo ξ : ℕ) + 1),
      (c0 : ℕ) = (s : ℕ) - (lo ξ : ℕ) + 1 := ⟨⟨(s : ℕ) - (lo ξ : ℕ) + 1, by omega⟩, rfl⟩
  refine ⟨ActCell.padded ξ, fun k => Fin.cases
    (motive := fun k => Fin (((ActCell.padded ξ).mid.shape k).len)) c0 (fun j => j.elim0) k, ?_⟩
  refine hom_ext_lo_hi ?_ ?_
  · have e : (SimplexCategory.mkOfSucc c0).toOrderHom 0 = c0.castSucc :=
      SimplexCategory.mkOfSucc_homToOrderHom_zero c0
    change (pathHom (lo ξ) (hi ξ) (lo_le_hi ξ)).toOrderHom
      ((SimplexCategory.mkOfSucc c0).toOrderHom 0) = s.castSucc
    rw [e]
    refine Fin.ext ?_
    change (lo ξ : ℕ) + ((c0.castSucc : ℕ) - 1) = s
    rw [Fin.val_castSucc, hc0]
    omega
  · have e : (SimplexCategory.mkOfSucc c0).toOrderHom 1 = c0.succ :=
      SimplexCategory.mkOfSucc_homToOrderHom_one c0
    change (pathHom (lo ξ) (hi ξ) (lo_le_hi ξ)).toOrderHom
      ((SimplexCategory.mkOfSucc c0).toOrderHom 1) = s.succ
    rw [e]
    refine Fin.ext ?_
    change (lo ξ : ℕ) + ((c0.succ : ℕ) - 1) = (s : ℕ) + 1
    rw [Fin.val_succ, hc0]
    omega

end DeltaN

namespace PropFam

namespace CompPred

variable {I : Fin 1 → SimplexCategory}

/-- A composite monotone predicate on the boxes of an object of `Δ¹` holds at a box cut into
two boxes exactly when it holds at one of them. -/
theorem box_iff (P : CompPred.{u} 1 I) {i j l : Fin ((I 0).len + 1)} (hij : i ≤ j)
    (hjl : j ≤ l) : P.1 (DeltaN.box i l (hij.trans hjl)) ↔
      P.1 (DeltaN.box i j hij) ∨ P.1 (DeltaN.box j l hjl) := by
  constructor
  · intro h
    obtain ⟨a, c, hc⟩ := P.exists_actCell h
    obtain ⟨h1, h2, h3⟩ := DeltaN.ActCell.cell_bounds a c
    rw [DeltaN.lo_box] at h1
    rw [DeltaN.hi_box] at h2
    by_cases hj : DeltaN.hi (DeltaN.cellHom.{u} a.mid.shape c ≫ a.cell) ≤ j
    · exact Or.inl (P.mono (DeltaN.boxLE_iff.2 ⟨h1, hj⟩) hc)
    · refine Or.inr (P.mono (DeltaN.boxLE_iff.2 ⟨?_, h2⟩) hc)
      rw [not_le, Fin.lt_def] at hj
      change (j : ℕ) ≤ _
      omega
  · rintro (h | h)
    · exact P.mono (ξ := DeltaN.box i j hij) (ξ' := DeltaN.box i l (hij.trans hjl))
        (DeltaN.boxLE_iff.2 ⟨le_rfl, hjl⟩) h
    · exact P.mono (ξ := DeltaN.box j l hjl) (ξ' := DeltaN.box i l (hij.trans hjl))
        (DeltaN.boxLE_iff.2 ⟨hij, le_rfl⟩) h

variable {m : ℕ}

/-- The truth values at a box of the predicates of a monotone family of composite monotone
predicates, a monotone family of truth values. -/
def familyVal (P : Fin (m + 1) →o CompPred.{u} 1 I) (ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of I) :
    ULift.{w} (Fin (m + 1) →o Prop) :=
  ULift.up ⟨fun r => (P r).1 ξ, fun _ _ hrs => P.monotone hrs ξ⟩

/-- The chain of algebras and bimodules of a monotone family of composite monotone predicates
on the boxes of an object of `Δ¹`: the algebra at `i` is the family of the values at the box
from `i` to `i`, the bimodule over `i ≤ j` is the family of the values at the box from `i` to
`j`. -/
def toBim (P : Fin (m + 1) →o CompPred.{u} 1 I) :
    ComposableArrows (Bim (ULift.{w} (Fin (m + 1) →o Prop))) (I 0).len where
  obj i := ⟨familyVal P (DeltaN.box i i le_rfl)⟩
  map {i j} f := ⟨familyVal P (DeltaN.box i j (leOfHom f)), fun r hr => by
    rcases hr with hr | hr
    · exact (P r).mono (ξ := DeltaN.box i i le_rfl)
        (DeltaN.boxLE_iff.2 ⟨le_rfl, leOfHom f⟩) hr
    · exact (P r).mono (ξ := DeltaN.box j j le_rfl)
        (DeltaN.boxLE_iff.2 ⟨leOfHom f, le_rfl⟩) hr⟩
  map_id _ := rfl
  map_comp f g := Bim.hom_ext (ULift.ext _ _ (OrderHom.ext _ _ (funext fun r =>
    propext ((P r).box_iff (leOfHom f) (leOfHom g)))))

/-- The composite monotone predicate at an index of a chain of algebras and bimodules: it holds
at a box exactly when the bimodule over the ends of the box has the value true at the index. -/
def predOfBim (F : ComposableArrows (Bim (ULift.{w} (Fin (m + 1) →o Prop))) (I 0).len)
    (r : Fin (m + 1)) : CompPred.{u} 1 I :=
  ⟨fun ξ => (F.map (homOfLE (DeltaN.lo_le_hi ξ))).1.down r, fun ξ ξ' h hξ => by
    obtain ⟨h0, h1⟩ := DeltaN.boxLE_iff.1 h
    exact Bim.map_val_mono F h0 (DeltaN.lo_le_hi ξ) h1 r hξ, fun ξ hξ => by
    by_cases hlt : DeltaN.lo ξ < DeltaN.hi ξ
    · obtain ⟨s, hs0, hs1, hs⟩ := Bim.exists_unit_of_map_val F (fun e => e.down r)
        (fun _ _ h => h) hlt hξ
      obtain ⟨a, c, hc⟩ := DeltaN.ActCell.exists_cell_eq_box.{u} ξ s hs0 hs1
      refine ⟨a, c, ?_⟩
      rw [hc]
      exact hs
    · obtain ⟨a, c, hc⟩ := DeltaN.ActCell.exists_cell_eq_self ξ
        (Nat.le_succ_of_le (Fin.le_def.1 (not_lt.1 hlt)))
      refine ⟨a, c, ?_⟩
      rw [hc]
      exact hξ⟩

/-- The monotone family of composite monotone predicates of a chain of algebras and
bimodules. -/
def ofBim (F : ComposableArrows (Bim (ULift.{w} (Fin (m + 1) →o Prop))) (I 0).len) :
    Fin (m + 1) →o CompPred.{u} 1 I :=
  ⟨predOfBim F, fun _ _ hrs ξ hξ =>
    (F.map (homOfLE (DeltaN.lo_le_hi ξ))).1.down.monotone hrs hξ⟩

variable (I m) in
/-- The monotone families `P₀ ≤ … ≤ Pₘ` of composite monotone predicates on the boxes of an
object `I` of `Δ¹` are the chains, of the length of `I`, of algebras and bimodules in the
monotone families of `m + 1` truth values. -/
def bimEquiv : (Fin (m + 1) →o CompPred.{u} 1 I) ≃
    ComposableArrows (Bim (ULift.{w} (Fin (m + 1) →o Prop))) (I 0).len where
  toFun := toBim
  invFun := ofBim
  left_inv P := OrderHom.ext _ _ (funext fun r => CompPred.ext fun ξ => by
    change (P r).1 (DeltaN.box.{u} (DeltaN.lo ξ) (DeltaN.hi ξ) (DeltaN.lo_le_hi ξ)) ↔ _
    rw [DeltaN.box_lo_hi])
  right_inv F := Bim.functor_ext fun {i j} f => rfl

/-- The bimodule over `i ≤ j` of the chain of algebras and bimodules of a monotone family of
composite monotone predicates has at an index the value of the predicate of that index at the
box from `i` to `j`. -/
theorem bimEquiv_map_val_apply (P : Fin (m + 1) →o CompPred.{u} 1 I)
    {i j : Fin ((I 0).len + 1)} (f : i ⟶ j) (r : Fin (m + 1)) :
    ((bimEquiv.{w} I m P).map f).1.down r ↔ (P r).1 (DeltaN.box i j (leOfHom f)) := Iff.rfl

/-- The predicate at an index of the monotone family of composite monotone predicates of a
chain of algebras and bimodules holds at a box exactly when the bimodule over the ends of the
box has the value true at the index. -/
theorem bimEquiv_symm_apply
    (F : ComposableArrows (Bim (ULift.{w} (Fin (m + 1) →o Prop))) (I 0).len)
    (r : Fin (m + 1)) (ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of I) :
    ((bimEquiv.{w, u} I m).symm F r).1 ξ ↔
      (F.map (homOfLE (DeltaN.lo_le_hi ξ))).1.down r := Iff.rfl

/-- The chains of algebras and bimodules of two monotone families of composite monotone
predicates, the first the restriction of the second along a morphism `g` of `Δ¹`, are related
by the action of `g` on the nerve of the category of algebras and bimodules. -/
theorem bimEquiv_eq_nerve_map {I I' : Fin 1 → SimplexCategory}
    (g : DeltaN.of.{u} I ⟶ DeltaN.of I') (P : Fin (m + 1) →o CompPred.{u} 1 I)
    (P' : Fin (m + 1) →o CompPred.{u} 1 I')
    (h : ∀ r ξ, (P r).1 ξ ↔ (P' r).1 (ξ ≫ g)) :
    bimEquiv.{w} I m P =
      (nerve (Bim (ULift.{w} (Fin (m + 1) →o Prop)))).map (g 0).op (bimEquiv I' m P') :=
  Bim.functor_ext fun {i j} f => ULift.ext _ _ (OrderHom.ext _ _ (funext fun r =>
    propext ((h r (DeltaN.box i j (leOfHom f))).trans (by
      rw [DeltaN.box_comp]
      exact Iff.rfl))))

/-- The composite monotone predicates on the boxes of the object `⦋0⦌` of `Δ¹`, which has one
box, are the truth values, ordered by implication. -/
def zeroOrderIso : CompPred.{u} 1 (fun _ => ⦋0⦌) ≃o Prop where
  toFun P := P.1 (DeltaN.box 0 0 le_rfl)
  invFun p := ⟨fun _ => p, fun _ _ _ h => h, fun ξ h => by
    obtain ⟨a, c, -⟩ := DeltaN.ActCell.exists_cell_eq_self.{u} ξ
      (Nat.le_succ_of_le (Fin.le_def.1 (Fin.le_of_eq (Subsingleton.elim (α := Fin 1) _ _))))
    exact ⟨a, c, h⟩⟩
  left_inv P := CompPred.ext fun ξ => by
    rw [DeltaN.eq_box_zero ξ]
  right_inv _ := rfl
  map_rel_iff' {P Q} := ⟨fun h ξ hξ => by
    rw [DeltaN.eq_box_zero ξ] at hξ ⊢
    exact h hξ, fun h => h _⟩

@[simp]
theorem zeroOrderIso_apply (P : CompPred.{u} 1 (fun _ => ⦋0⦌)) :
    zeroOrderIso P ↔ P.1 (DeltaN.box 0 0 le_rfl) := Iff.rfl

theorem zeroOrderIso_symm_apply (p : Prop) (ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of fun _ => ⦋0⦌) :
    (zeroOrderIso.{u}.symm p).1 ξ ↔ p := Iff.rfl

end CompPred

end PropFam

end InfinityCat
