import Canon.HigherCat.Cell
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

/-!
# The multi-simplices of the boundary of a cell

The boundary of the `k`-cell among `N`-uple simplicial spaces consists of the multi-simplices of
the cell that factor through a multi-index of smaller degree. This file shows that these are the
families of monotone maps one of whose components is not surjective; for the cube, whose
multi-index is `(1, …, 1, 0, …, 0)`, one of the first `k` components is then constant;
equivalently, they factor through a multi-index with an entry `⦋0⦌` among its first `k`
entries.

It also gives the tools for maps out of discrete `N`-uple simplicial spaces, such as the cells
and their boundaries: they are determined by natural families of vertices.

## Main results

* `HigherCat.mem_cubeBoundary_iff`: the multi-simplices of the boundary of the `k`-cell.
* `HigherCat.NUpleDiscrete.desc`, `HigherCat.NUpleDiscrete.hom_ext`: maps out of a discrete
  `N`-uple simplicial space are the natural families of vertices.
* `HigherCat.CubeBoundary.sideIndex`, `HigherCat.CubeBoundary.projIndex`: the two sides of the
  `(k + 1)`-cube in the direction `k` and the projection onto the `k`-cube, on multi-indices.
* `HigherCat.CubeBoundary.app_eq_of_agree_below`: a map out of the boundary of a cube into an
  `N`-uple simplicial space that is constant behind an entry `⦋0⦌` does not see the directions
  after a direction in which a multi-simplex is constant.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The values of a morphism to a simplex of length one that is not surjective are all equal. -/
theorem val_eq_of_not_surjective {A X : SimplexCategory} (hX : X.len = 1) (φ : A ⟶ X)
    (hφ : ¬ Function.Surjective φ.toOrderHom) (x : Fin (A.len + 1)) :
    ((φ.toOrderHom x : Fin (X.len + 1)) : ℕ) = (φ.toOrderHom 0 : Fin (X.len + 1)) := by
  obtain ⟨y, hy⟩ := not_forall.1 hφ
  have h3 : (φ.toOrderHom x).val ≠ y.val := fun h => hy ⟨x, Fin.ext h⟩
  have h4 : (φ.toOrderHom 0).val ≠ y.val := fun h => hy ⟨0, Fin.ext h⟩
  have h5 := (φ.toOrderHom x).isLt
  have h6 := (φ.toOrderHom 0).isLt
  have h7 := y.isLt
  omega

/-- A morphism to a simplex of length one that is not surjective is constant. -/
theorem eq_const_of_not_surjective {A X : SimplexCategory} (hX : X.len = 1) (φ : A ⟶ X)
    (hφ : ¬ Function.Surjective φ.toOrderHom) : φ = A.const X (φ.toOrderHom 0) := by
  ext x
  exact val_eq_of_not_surjective hX φ hφ x

/-- A multi-simplex of a representable lies in the boundary exactly when one of its components
is not surjective. -/
theorem mem_representableBoundaryPresheaf_iff {N : ℕ} {a : Fin N → SimplexCategory}
    {m : (Fin N → SimplexCategory)ᵒᵖ} (f : ULift.{u} (m.unop ⟶ a)) :
    f ∈ (representableBoundaryPresheaf.{u} a).obj m ↔
      ∃ i : Fin N, ¬ Function.Surjective (f.down i).toOrderHom := by
  constructor
  · rintro ⟨S, g, h, hlt, hf⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hlt
    refine ⟨i, fun hs => ?_⟩
    have hfi : f.down i = g i ≫ h i := congrFun hf i
    rw [hfi] at hs
    have hh : Function.Surjective (h i).toOrderHom := fun y => by
      obtain ⟨x, hx⟩ := hs y
      exact ⟨(g i).toOrderHom x, hx⟩
    have := Fintype.card_le_of_surjective _ hh
    simp only [Fintype.card_fin] at this
    omega
  · rintro ⟨i, hi⟩
    obtain ⟨n, hn⟩ : ∃ n, a i = ⦋n + 1⦌ := by
      rcases Nat.eq_zero_or_pos (a i).len with h0 | h0
      · refine absurd (fun y => ⟨0, ?_⟩) hi
        apply Fin.ext
        have h1 := ((f.down i).toOrderHom 0).isLt
        have h2 := y.isLt
        omega
      · exact ⟨(a i).len - 1, SimplexCategory.ext (by
          change (a i).len = (a i).len - 1 + 1
          omega)⟩
    have hi' : ¬ Function.Surjective (f.down i ≫ eqToHom hn).toOrderHom := fun hs => hi fun y => by
      obtain ⟨x, hx⟩ := hs ((eqToHom hn).toOrderHom y)
      exact ⟨x, ((SimplexCategory.mono_iff_injective).1
        (inferInstance : Mono (eqToHom hn))) hx⟩
    obtain ⟨j, g₀, hg⟩ := SimplexCategory.eq_comp_δ_of_not_surjective _ hi'
    let S : Fin N → SimplexCategory := fun l => if l = i then ⦋n⦌ else a l
    have hSi : ∀ l, l = i → S l = ⦋n⦌ := fun l hl => if_pos hl
    have hSn : ∀ l, l ≠ i → S l = a l := fun l hl => if_neg hl
    refine ⟨S, fun l => if hl : l = i then eqToHom (by rw [hl]) ≫ g₀ ≫ eqToHom (hSi l hl).symm
        else f.down l ≫ eqToHom (hSn l hl).symm,
      fun l => if hl : l = i then eqToHom (hSi l hl) ≫ SimplexCategory.δ j ≫
          eqToHom (hn.symm.trans (congrArg a hl.symm))
        else eqToHom (hSn l hl), ?_, ?_⟩
    · refine Finset.sum_lt_sum (fun l _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · by_cases hl : l = i
        · subst hl
          simp [hSi l rfl, hn]
        · simp [hSn l hl]
      · simp [hSi i rfl, hn]
    funext l
    change f.down l = _ ≫ _
    dsimp only
    by_cases hl : l = i
    · subst hl
      rw [dif_pos rfl, dif_pos rfl]
      simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans_assoc]
      rw [← Category.assoc g₀, ← hg, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    · rw [dif_neg hl, dif_neg hl, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A multi-simplex of the `k`-cube lies in the boundary exactly when one of its first `k`
components is not surjective, that is, is a constant map to `⦋1⦌`. -/
theorem mem_cubeBoundary_iff {N k : ℕ} {m : (Fin N → SimplexCategory)ᵒᵖ}
    (f : ULift.{u} (m.unop ⟶ cellIndex N k)) :
    f ∈ (representableBoundaryPresheaf.{u} (cellIndex N k)).obj m ↔
      ∃ i : Fin N, (i : ℕ) < k ∧ ¬ Function.Surjective (f.down i).toOrderHom := by
  rw [mem_representableBoundaryPresheaf_iff]
  refine exists_congr fun i => ⟨fun hi => ⟨?_, hi⟩, And.right⟩
  by_contra hn
  refine hi fun y => ⟨0, Fin.ext ?_⟩
  have h0 : (cellIndex N k i).len = 0 := by simp [cellIndex, hn]
  have h1 := ((f.down i).toOrderHom 0).isLt
  have h2 := y.isLt
  omega

/-- A multi-simplex of the `k`-cell that factors through a multi-index with an entry `⦋0⦌` among
its first `k` entries lies in the boundary. -/
theorem mem_cubeBoundary_of_eq_zero {N k : ℕ} {m : (Fin N → SimplexCategory)ᵒᵖ}
    {f : ULift.{u} (m.unop ⟶ cellIndex N k)} {S : Fin N → SimplexCategory} {i : Fin N}
    (hi : (i : ℕ) < k) (hS : S i = ⦋0⦌) (g : m.unop ⟶ S) (h : S ⟶ cellIndex N k)
    (hf : f.down = g ≫ h) : f ∈ (representableBoundaryPresheaf.{u} (cellIndex N k)).obj m := by
  refine (mem_cubeBoundary_iff f).2 ⟨i, hi, fun hs => ?_⟩
  have hc : (cellIndex N k i).len = 1 := by simp [cellIndex, hi]
  have h0 : (S i).len = 0 := by rw [hS]
  obtain ⟨x₀, hx₀⟩ := hs 0
  obtain ⟨x₁, hx₁⟩ := hs (Fin.last _)
  have e : (g i).toOrderHom x₀ = (g i).toOrderHom x₁ := by
    apply Fin.ext
    have h1 := ((g i).toOrderHom x₀).isLt
    have h2 := ((g i).toOrderHom x₁).isLt
    omega
  have e' : (f.down i).toOrderHom x₀ = (f.down i).toOrderHom x₁ := by
    rw [congrFun hf i]
    exact congrArg (h i).toOrderHom e
  rw [hx₀, hx₁] at e'
  have := congrArg Fin.val e'
  simp only [Fin.val_zero, Fin.val_last] at this
  omega

namespace NUpleDiscrete

variable {N : ℕ}

/-- The map from the discrete `N`-uple simplicial space on a presheaf of sets `P` to `C` given
by a natural family of vertices of the levels of `C`. -/
def desc {P : (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u} {C : NUpleSimplicialSpace.{u} N}
    (φ : ∀ m, P.obj m → (C.obj m) _⦋0⦌)
    (hφ : ∀ {m m' : (Fin N → SimplexCategory)ᵒᵖ} (g : m ⟶ m') (x : P.obj m),
      φ m' (P.map g x) = (C.map g).app (op ⦋0⦌) (φ m x)) :
    P ⋙ SimplicialObject.const (Type u) ⟶ C where
  app m :=
    { app := fun n => TypeCat.ofHom fun (x : P.obj m) =>
        (C.obj m).map (n.unop.const ⦋0⦌ 0).op (φ m x)
      naturality := fun n n' g => by
        ext x
        change (C.obj m).map (n'.unop.const ⦋0⦌ 0).op _ =
          (C.obj m).map g ((C.obj m).map (n.unop.const ⦋0⦌ 0).op _)
        rw [← Functor.map_comp_apply]
        rfl }
  naturality := fun m m' g => by
    ext n x
    change (C.obj m').map (n.unop.const ⦋0⦌ 0).op (φ m' (P.map g x)) =
      (C.map g).app n ((C.obj m).map (n.unop.const ⦋0⦌ 0).op (φ m x))
    rw [hφ]
    exact (NatTrans.naturality_apply (C.map g) (n.unop.const ⦋0⦌ 0).op _).symm

/-- On vertices the map `desc φ hφ` is the family `φ`. -/
theorem desc_app_zero {P : (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u}
    {C : NUpleSimplicialSpace.{u} N} (φ : ∀ m, P.obj m → (C.obj m) _⦋0⦌)
    (hφ : ∀ {m m' : (Fin N → SimplexCategory)ᵒᵖ} (g : m ⟶ m') (x : P.obj m),
      φ m' (P.map g x) = (C.map g).app (op ⦋0⦌) (φ m x))
    (m : (Fin N → SimplexCategory)ᵒᵖ) (x : P.obj m) :
    ((desc φ hφ).app m).app (op ⦋0⦌) x = φ m x := by
  change (C.obj m).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op (φ m x) = φ m x
  have h1 : ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0) = 𝟙 _ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  rw [h1]
  simp

/-- Two maps out of a discrete `N`-uple simplicial space that agree on vertices are equal. -/
theorem hom_ext {P : (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u}
    {C : NUpleSimplicialSpace.{u} N} {η η' : P ⋙ SimplicialObject.const (Type u) ⟶ C}
    (h : ∀ (m : (Fin N → SimplexCategory)ᵒᵖ) (x : P.obj m),
      (η.app m).app (op ⦋0⦌) x = (η'.app m).app (op ⦋0⦌) x) : η = η' := by
  ext m n x
  have h1 := NatTrans.naturality_apply (η.app m) (n.unop.const ⦋0⦌ 0).op x
  have h2 := NatTrans.naturality_apply (η'.app m) (n.unop.const ⦋0⦌ 0).op x
  change (η.app m).app n x =
    (C.obj m).map (n.unop.const ⦋0⦌ 0).op ((η.app m).app (op ⦋0⦌) x) at h1
  change (η'.app m).app n x =
    (C.obj m).map (n.unop.const ⦋0⦌ 0).op ((η'.app m).app (op ⦋0⦌) x) at h2
  exact h1.trans ((congrArg _ (h m x)).trans h2.symm)

/-- Naturality of a map out of a discrete `N`-uple simplicial space, on vertices. -/
theorem app_zero_map {P : (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u}
    {C : NUpleSimplicialSpace.{u} N} (η : P ⋙ SimplicialObject.const (Type u) ⟶ C)
    {m m' : (Fin N → SimplexCategory)ᵒᵖ} (g : m ⟶ m') (x : P.obj m) :
    (η.app m').app (op ⦋0⦌) (P.map g x) = (C.map g).app (op ⦋0⦌) ((η.app m).app (op ⦋0⦌) x) :=
  congrArg (fun t => (t.app (op ⦋0⦌)) x) (η.naturality g)

/-- Every morphism of multi-indices to the zero multi-index is `toZero`. -/
theorem eq_toZero {k : Fin N → SimplexCategory} (f : k ⟶ zeroIndex N) : f = toZero k :=
  funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _

end NUpleDiscrete

namespace CubeBoundary

variable {N : ℕ}

/-- The length of an entry of the multi-index `(1, …, 1, 0, …, 0)` with `k` ones. -/
theorem cellIndex_len (N k : ℕ) (j : Fin N) :
    (cellIndex N k j).len = if (j : ℕ) < k then 1 else 0 := by
  unfold cellIndex
  split_ifs <;> rfl

/-- The entries of the multi-index `(1, …, 1, 0, …, 0)` before the place `k` have length one. -/
theorem cellIndex_len_of_lt {k : ℕ} {j : Fin N} (h : (j : ℕ) < k) : (cellIndex N k j).len = 1 :=
  (cellIndex_len N k j).trans (if_pos h)

/-- A morphism with target of length one that takes the same value everywhere is not
surjective. -/
theorem not_surjective_of_forall_val_eq {A X : SimplexCategory} (hX : X.len = 1) (φ : A ⟶ X)
    (c : ℕ) (h : ∀ t, ((φ.toOrderHom t : Fin (X.len + 1)) : ℕ) = c) :
    ¬ Function.Surjective φ.toOrderHom := by
  intro hs
  obtain ⟨a, ha⟩ := hs ⟨0, Nat.succ_pos _⟩
  obtain ⟨b, hb⟩ := hs ⟨1, by omega⟩
  have h1 : (0 : ℕ) = c := by
    have := h a
    rw [ha] at this
    exact this
  have h2 : (1 : ℕ) = c := by
    have := h b
    rw [hb] at this
    exact this
  omega

/-- A morphism followed by one that is not surjective is not surjective. -/
theorem not_surjective_comp {A A' X : SimplexCategory} (g : A' ⟶ A) {f : A ⟶ X}
    (hf : ¬ Function.Surjective f.toOrderHom) : ¬ Function.Surjective (g ≫ f).toOrderHom :=
  fun hs => hf fun y => (hs y).elim fun a ha => ⟨g.toOrderHom a, ha⟩

/-- Two morphisms into a simplex that is `⦋0⦌` are equal. -/
theorem hom_ext_of_eq_zero {a b : SimplexCategory} (h : b = ⦋0⦌) (f g : a ⟶ b) : f = g := by
  subst h
  exact SimplexCategory.isTerminalZero.hom_ext f g

/-- Two morphisms of double indices with the same components are equal. -/
theorem hom_ext_two {a b : Fin 2 → SimplexCategory} {f g : a ⟶ b} (h0 : f 0 = g 0)
    (h1 : f 1 = g 1) : f = g := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- The morphism of simplices given on the numbers of the vertices by a monotone function. -/
def homOfVal {A B : SimplexCategory} (f : Fin (A.len + 1) → ℕ) (hf : ∀ a b, a ≤ b → f a ≤ f b)
    (hB : ∀ t, f t ≤ B.len) : A ⟶ B :=
  SimplexCategory.Hom.mk
    ⟨fun t => ⟨f t, Nat.lt_succ_of_le (hB t)⟩, fun a b hab => hf a b hab⟩

/-- The side of the `(k + 1)`-cube at height `ε` in the direction `k`, as a morphism of
multi-indices from `(1, …, 1, 0, …, 0)` with `k` ones to the one with `k + 1` ones: it takes the
vertex `t` of the entry `j` to the vertex `t` for `j ≠ k`, and to the vertex `ε` for `j = k`. -/
def sideIndex (k : ℕ) (ε : Fin 2) : cellIndex N k ⟶ cellIndex N (k + 1) := fun j =>
  homOfVal (fun t => if (j : ℕ) = k then (ε : ℕ) else (t : ℕ))
    (fun a b hab => by
      show (if (j : ℕ) = k then (ε : ℕ) else (a : ℕ)) ≤ (if (j : ℕ) = k then (ε : ℕ) else (b : ℕ))
      split_ifs
      exacts [le_rfl, hab])
    (fun t => by
      show (if (j : ℕ) = k then (ε : ℕ) else (t : ℕ)) ≤ (cellIndex N (k + 1) j).len
      have ht := t.isLt
      have hε := ε.isLt
      have h1 := cellIndex_len N k j
      have h2 := cellIndex_len N (k + 1) j
      split_ifs at h1 h2 ⊢ <;> omega)

/-- The projection of the `(k + 1)`-cube onto the `k`-cube that forgets the direction `k`, as a
morphism of multi-indices. -/
def projIndex (k : ℕ) : cellIndex N (k + 1) ⟶ cellIndex N k := fun j =>
  homOfVal (fun t => if (j : ℕ) = k then 0 else (t : ℕ))
    (fun a b hab => by
      show (if (j : ℕ) = k then 0 else (a : ℕ)) ≤ (if (j : ℕ) = k then 0 else (b : ℕ))
      split_ifs
      exacts [le_rfl, hab])
    (fun t => by
      show (if (j : ℕ) = k then 0 else (t : ℕ)) ≤ (cellIndex N k j).len
      have ht := t.isLt
      have h1 := cellIndex_len N k j
      have h2 := cellIndex_len N (k + 1) j
      split_ifs at h1 h2 ⊢ <;> omega)

/-- Each side of the `(k + 1)`-cube projects identically onto the `k`-cube. -/
theorem sideIndex_projIndex (k : ℕ) (ε : Fin 2) :
    (sideIndex k ε : cellIndex N k ⟶ cellIndex N (k + 1)) ≫ projIndex k = 𝟙 (cellIndex N k) := by
  funext j
  ext t
  show (if (j : ℕ) = k then 0 else if (j : ℕ) = k then (ε : ℕ) else (t : ℕ)) = (t : ℕ)
  have ht := t.isLt
  have h1 := cellIndex_len N k j
  split_ifs at h1 ⊢ <;> omega

/-- The component in the direction `k` of a multi-simplex on the side at height `ε`. -/
theorem comp_sideIndex_val_self {k : ℕ} (hk : k < N) (ε : Fin 2) {m : Fin N → SimplexCategory}
    (g : m ⟶ cellIndex N k) (t : Fin ((m ⟨k, hk⟩).len + 1)) :
    (((g ≫ sideIndex k ε) ⟨k, hk⟩).toOrderHom t : ℕ) = ε := by
  show (if ((⟨k, hk⟩ : Fin N) : ℕ) = k then (ε : ℕ) else _) = (ε : ℕ)
  exact if_pos rfl

/-- The components in the other directions of a multi-simplex on a side. -/
theorem comp_sideIndex_val_of_ne {k : ℕ} (ε : Fin 2) {m : Fin N → SimplexCategory}
    (g : m ⟶ cellIndex N k) (j : Fin N) (hj : (j : ℕ) ≠ k) (t : Fin ((m j).len + 1)) :
    (((g ≫ sideIndex k ε) j).toOrderHom t : ℕ) = ((g j).toOrderHom t : ℕ) := by
  show (if (j : ℕ) = k then (ε : ℕ) else ((g j).toOrderHom t : ℕ)) = _
  exact if_neg hj

/-- The components in the directions other than `k` of the projection of a multi-simplex. -/
theorem comp_projIndex_val_of_ne {k : ℕ} {m : Fin N → SimplexCategory}
    (x : m ⟶ cellIndex N (k + 1)) (j : Fin N) (hj : (j : ℕ) ≠ k) (t : Fin ((m j).len + 1)) :
    (((x ≫ projIndex k) j).toOrderHom t : ℕ) = ((x j).toOrderHom t : ℕ) := by
  show (if (j : ℕ) = k then 0 else ((x j).toOrderHom t : ℕ)) = _
  exact if_neg hj

/-- A multi-simplex of the `(k + 1)`-cube whose component in the direction `k` is constant with
value `ε` lies on the side at height `ε`: it is the image of its projection. -/
theorem comp_projIndex_comp_sideIndex {k : ℕ} (hk : k < N) (ε : Fin 2)
    {m : Fin N → SimplexCategory} (x : m ⟶ cellIndex N (k + 1))
    (hx : ∀ t, ((x ⟨k, hk⟩).toOrderHom t : ℕ) = ε) :
    (x ≫ projIndex k) ≫ sideIndex k ε = x := by
  funext j
  ext t
  show (if (j : ℕ) = k then (ε : ℕ) else if (j : ℕ) = k then 0 else ((x j).toOrderHom t : ℕ)) =
    ((x j).toOrderHom t : ℕ)
  split_ifs with h
  · obtain rfl : j = ⟨k, hk⟩ := Fin.ext h
    exact (hx t).symm
  · rfl

/-- The projection of a multi-simplex of the `(k + 1)`-cube that is constant in a direction
before `k` is constant in that direction. -/
theorem not_surjective_comp_projIndex {k : ℕ} {m : Fin N → SimplexCategory}
    (y : m ⟶ cellIndex N (k + 1)) (i : Fin N) (hi : (i : ℕ) < k)
    (hy : ¬ Function.Surjective (y i).toOrderHom) :
    ¬ Function.Surjective ((y ≫ projIndex k) i).toOrderHom :=
  not_surjective_of_forall_val_eq (cellIndex_len_of_lt hi) _ ((y i).toOrderHom 0 : ℕ) fun t =>
    (comp_projIndex_val_of_ne y i (Nat.ne_of_lt hi) t).trans
      (val_eq_of_not_surjective (cellIndex_len_of_lt (Nat.lt_succ_of_lt hi)) _ hy t)

/-- The multi-index `K` with its entry `i` replaced by `⦋0⦌`. -/
def zeroAt (K : Fin N → SimplexCategory) (i : Fin N) : Fin N → SimplexCategory :=
  fun j => if j = i then ⦋0⦌ else K j

/-- The lengths of the entries of `zeroAt K i`. -/
theorem zeroAt_len (K : Fin N → SimplexCategory) (i j : Fin N) :
    (zeroAt K i j).len = if j = i then 0 else (K j).len := by
  unfold zeroAt
  split_ifs <;> rfl

/-- The morphism of multi-indices from `zeroAt K i` to `K` that is the vertex `δ` in the
direction `i` and the identity in the other directions. -/
def faceHom (K : Fin N → SimplexCategory) (i : Fin N) (δ : ℕ) (hδ : δ ≤ (K i).len) :
    zeroAt K i ⟶ K := fun j =>
  homOfVal (fun t => if j = i then δ else (t : ℕ))
    (fun a b hab => by
      show (if j = i then δ else (a : ℕ)) ≤ (if j = i then δ else (b : ℕ))
      split_ifs
      exacts [le_rfl, hab])
    (fun t => by
      show (if j = i then δ else (t : ℕ)) ≤ (K j).len
      have ht := t.isLt
      have h1 := zeroAt_len K i j
      split_ifs at h1 ⊢ with h
      · subst h
        exact hδ
      · omega)

/-- The morphism of multi-indices from `m` to `zeroAt K i` with the components of `x` in the
directions other than `i`. -/
def collapseHom {K m : Fin N → SimplexCategory} (x : m ⟶ K) (i : Fin N) : m ⟶ zeroAt K i :=
  fun j => homOfVal (fun t => if j = i then 0 else ((x j).toOrderHom t : ℕ))
    (fun a b hab => by
      show (if j = i then 0 else ((x j).toOrderHom a : ℕ)) ≤
        (if j = i then 0 else ((x j).toOrderHom b : ℕ))
      split_ifs
      exacts [le_rfl, (x j).toOrderHom.monotone hab])
    (fun t => by
      show (if j = i then 0 else ((x j).toOrderHom t : ℕ)) ≤ (zeroAt K i j).len
      have ht := ((x j).toOrderHom t).isLt
      have h1 := zeroAt_len K i j
      split_ifs at h1 ⊢ <;> omega)

/-- A multi-simplex whose component in the direction `i` is constant with value `δ` factors
through the face `δ` in the direction `i`. -/
theorem collapseHom_comp_faceHom {K m : Fin N → SimplexCategory} (x : m ⟶ K) (i : Fin N)
    (δ : ℕ) (hδ : δ ≤ (K i).len) (hx : ∀ t, ((x i).toOrderHom t : ℕ) = δ) :
    collapseHom x i ≫ faceHom K i δ hδ = x := by
  funext j
  ext t
  show (if j = i then δ else if j = i then 0 else ((x j).toOrderHom t : ℕ)) =
    ((x j).toOrderHom t : ℕ)
  split_ifs with h
  · subst h
    exact (hx t).symm
  · rfl

/-- The component `j` of `collapseHom x i` depends only on the component `j` of `x`. -/
theorem collapseHom_congr {K m : Fin N → SimplexCategory} (x x' : m ⟶ K) (i j : Fin N)
    (h : x j = x' j) : collapseHom x i j = collapseHom x' i j := by
  ext t
  show (if j = i then 0 else ((x j).toOrderHom t : ℕ)) =
    (if j = i then 0 else ((x' j).toOrderHom t : ℕ))
  rw [h]

/-- A map `η` from the boundary of the `k`-cell to `C` takes the same value on two
multi-simplices that are constant with the same value in a direction `i < k` and agree in the
directions before `i`, if the levels of `C` with an entry `⦋0⦌` at `i` are constant in the
directions from `i` on: every vertex of such a level is the image under a structure map of a
vertex of a level whose entries from `i` on are `⦋0⦌`. -/
theorem app_eq_of_agree_below {C : NUpleSimplicialSpace.{u} N} {k : ℕ} (i : Fin N)
    (hC : ∀ S : Fin N → SimplexCategory, S i = ⦋0⦌ → ∀ v : (C.obj (op S)) _⦋0⦌,
      ∃ (T : Fin N → SimplexCategory) (p : S ⟶ T) (w : (C.obj (op T)) _⦋0⦌),
        (∀ j, i ≤ j → T j = ⦋0⦌) ∧ (C.map p.op).app (op ⦋0⦌) w = v)
    (η : representableBoundary.{u} (cellIndex N k) ⟶ C) (hi : (i : ℕ) < k) (δ : ℕ)
    {m : (Fin N → SimplexCategory)ᵒᵖ} (x x' :
        (representableBoundaryPresheaf.{u} (cellIndex N k)).obj m)
    (hx : ∀ t, ((x.1.down i).toOrderHom t : ℕ) = δ)
    (hx' : ∀ t, ((x'.1.down i).toOrderHom t : ℕ) = δ)
    (hlt : ∀ j : Fin N, j < i → x.1.down j = x'.1.down j) :
    (η.app m).app (op ⦋0⦌) x = (η.app m).app (op ⦋0⦌) x' := by
  have hδ : δ ≤ (cellIndex N k i).len := by
    rw [← hx 0]
    exact Nat.le_of_lt_succ ((x.1.down i).toOrderHom 0).isLt
  let u : (representableBoundaryPresheaf.{u} (cellIndex N k)).obj (op (zeroAt (cellIndex N k) i)) :=
    ⟨ULift.up (faceHom (cellIndex N k) i δ hδ),
      mem_cubeBoundary_of_eq_zero hi (if_pos rfl) (𝟙 (zeroAt (cellIndex N k) i))
        (faceHom (cellIndex N k) i δ hδ) (Category.id_comp _).symm⟩
  obtain ⟨T, p, w, hT, hw⟩ := hC (zeroAt (cellIndex N k) i) (if_pos rfl)
    ((η.app (op (zeroAt (cellIndex N k) i))).app (op ⦋0⦌) u)
  have e : ∀ r : m.unop ⟶ zeroAt (cellIndex N k) i,
      (C.map r.op).app (op ⦋0⦌) ((C.map p.op).app (op ⦋0⦌) w) =
        (C.map (r ≫ p).op).app (op ⦋0⦌) w := fun r => by
    have h3 : C.map (r ≫ p).op = C.map p.op ≫ C.map r.op := by
      rw [op_comp, Functor.map_comp]
    rw [h3]
    rfl
  have ex : ∀ y : (representableBoundaryPresheaf.{u} (cellIndex N k)).obj m,
      (∀ t, ((y.1.down i).toOrderHom t : ℕ) = δ) → (η.app m).app (op ⦋0⦌) y =
        (C.map (collapseHom y.1.down i ≫ p).op).app (op ⦋0⦌) w := fun y hy => by
    have hyq : y = (representableBoundaryPresheaf.{u} (cellIndex N k)).toFunctor.map (collapseHom
        y.1.down i).op u :=
      Subtype.ext (ULift.ext _ _ (collapseHom_comp_faceHom y.1.down i δ hδ hy).symm)
    have h1 := NUpleDiscrete.app_zero_map (P :=
        (representableBoundaryPresheaf.{u} (cellIndex N k)).toFunctor) η
      (collapseHom y.1.down i).op u
    rw [← hyq] at h1
    exact h1.trans ((congrArg (fun t => (C.map (collapseHom y.1.down i).op).app (op ⦋0⦌) t)
      hw.symm).trans (e _))
  have key : collapseHom x.1.down i ≫ p = collapseHom x'.1.down i ≫ p := by
    funext j
    by_cases hj : j < i
    · show collapseHom x.1.down i j ≫ p j = collapseHom x'.1.down i j ≫ p j
      rw [collapseHom_congr _ _ i j (hlt j hj)]
    · exact hom_ext_of_eq_zero (hT j (not_lt.1 hj)) _ _
  exact (ex x hx).trans ((congrArg (fun r => (C.map r.op).app (op ⦋0⦌) w) key).trans
    (ex x' hx').symm)

end CubeBoundary

end HigherCat
