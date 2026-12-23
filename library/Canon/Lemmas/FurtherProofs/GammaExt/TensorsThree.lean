import Canon.Lemmas.FurtherProofs.GammaExt.Tensors

/-!
# Tensors with three indices and coefficients in a functor on finite pointed sets

For a functor `G` from finite pointed sets to abelian groups without torsion of order two or
three, the alternating tensors with three indices and coefficients in `G` have no extensions of
degree three by an additive functor.

## Main definitions and results

* `HigherCat.GammaExt.alternatingThree`: the alternating tensors with three indices.
* `HigherCat.GammaExt.subsingleton_ext_alternatingThree`: their extensions of degree three.
-/

universe w

open CategoryTheory Limits Abelian

namespace HigherCat.GammaExt

section Algebra

variable {ι M : Type*} [LinearOrder ι] [AddCommGroup M]

/-- An alternating function of three variables is an alternating sum of a function that is
alternating in the last two. -/
theorem exists_alternating_sum (h2 : ∀ x : M, x + x = 0 → x = 0) (c : ι → ι → ι → M)
    (h₁ : ∀ i j k, c i j k + c i k j = 0) (h₂ : ∀ i j k, c i j k + c j i k = 0) :
    ∃ b : ι → ι → ι → M, (∀ i j k, b i j k + b i k j = 0) ∧
      ∀ i j k, b i j k - b j i k + b k i j = c i j k := by
  have e₁ : ∀ i j, c i j j = 0 := fun i j => h2 _ (h₁ i j j)
  have e₂ : ∀ i j, c i i j = 0 := fun i j => h2 _ (h₂ i i j)
  have e₃ : ∀ i j, c i j i = 0 := fun i j => by
    have := h₁ i j i
    rwa [e₂, add_zero] at this
  refine ⟨fun i j k => if i < j ∧ i < k then c i j k else 0, fun i j k => ?_, fun i j k => ?_⟩
  · dsimp only
    by_cases h : i < j ∧ i < k
    · rw [if_pos h, if_pos h.symm, h₁]
    · rw [if_neg h, if_neg fun h' => h h'.symm, add_zero]
  · dsimp only
    by_cases hi : i < j ∧ i < k
    · rw [if_pos hi, if_neg fun h => hi.1.not_gt h.1, if_neg fun h => hi.2.not_gt h.1, sub_zero,
        add_zero]
    by_cases hj : j < i ∧ j < k
    · rw [if_neg hi, if_pos hj, if_neg fun h => hj.2.not_gt h.2, add_zero, zero_sub]
      exact neg_eq_of_add_eq_zero_left (h₂ i j k)
    by_cases hk : k < i ∧ k < j
    · rw [if_neg hi, if_neg hj, if_pos hk, sub_zero, zero_add]
      have h := h₂ k i j
      have h' := h₁ i k j
      rw [← h'] at h
      exact (add_right_cancel (h.trans (add_comm _ _)))
    · rw [if_neg hi, if_neg hj, if_neg hk, sub_zero, zero_add]
      rcases lt_trichotomy i j with hij | rfl | hij
      · rcases lt_trichotomy i k with hik | rfl | hik
        · exact absurd ⟨hij, hik⟩ hi
        · exact (e₃ i j).symm
        · exact absurd ⟨hik, hik.trans hij⟩ hk
      · exact (e₂ i k).symm
      · rcases lt_trichotomy j k with hjk | rfl | hjk
        · exact absurd ⟨hij, hjk⟩ hj
        · exact (e₁ i j).symm
        · exact absurd ⟨hjk.trans hij, hjk⟩ hk

/-- A function of three variables that is alternating in the last two and whose alternating sum is
zero is a difference of values of a function that is symmetric in the last two. -/
theorem exists_symmetric_difference (h2 : ∀ x : M, x + x = 0 → x = 0) (b : ι → ι → ι → M)
    (h₁ : ∀ i j k, b i j k + b i k j = 0) (h₂ : ∀ i j k, b i j k - b j i k + b k i j = 0) :
    ∃ a : ι → ι → ι → M, (∀ i j k, a i j k = a i k j) ∧
      ∀ i j k, a j i k - a k i j = b i j k := by
  have e₁ : ∀ i j, b i j j = 0 := fun i j => h2 _ (h₁ i j j)
  let a : ι → ι → ι → M := fun q x y => if q ≤ min x y then 0 else b (max x y) q (min x y)
  have ha : ∀ i j k, a i j k = a i k j := fun i j k => by
    simp only [a, min_comm j k, max_comm j k]
  have h : ∀ i j k, j < k → a j i k - a k i j = b i j k := fun i j k hjk => by
    simp only [a]
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hik := hij.trans hjk
      rw [min_eq_left hik.le, max_eq_right hik.le, min_eq_left hij.le, max_eq_right hij.le,
        if_neg hij.not_ge, if_neg hik.not_ge]
      have h3 := h₂ i j k
      rw [eq_neg_of_add_eq_zero_left (h₁ j i k), eq_neg_of_add_eq_zero_left (h₁ k i j)] at h3
      refine (eq_of_sub_eq_zero ?_).symm
      rw [← h3]
      abel
    · rw [min_eq_left hjk.le, if_pos le_rfl, min_self, max_self, if_neg hjk.not_ge, zero_sub]
      exact neg_eq_of_add_eq_zero_left (h₁ i i k)
    · rw [min_eq_right hij.le, max_eq_left hij.le, if_neg hjk.not_ge, if_pos, zero_sub]
      · exact neg_eq_of_add_eq_zero_left (h₁ i j k)
      · exact le_min hij.le hjk.le
  refine ⟨a, ha, fun i j k => ?_⟩
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · exact h i j k hjk
  · rw [sub_self, e₁]
  · rw [← neg_sub, h i k j hjk]
    exact neg_eq_of_add_eq_zero_left (h₁ i j k)

/-- A symmetric function of three variables with diagonal values divisible by three is a cyclic sum
of a function that is symmetric in the last two variables. -/
theorem exists_symmetric_sum (s : ι → ι → ι → M) (t : ι → M) (h₁ : ∀ i j k, s i j k = s i k j)
    (h₂ : ∀ i j k, s i j k = s j i k) (ht : ∀ i, 3 • t i = s i i i) :
    ∃ a : ι → ι → ι → M, (∀ i j k, a i j k = a i k j) ∧
      ∀ i j k, a i j k + a j i k + a k i j = s i j k := by
  let a : ι → ι → ι → M := fun i j k =>
    if j = k then if i = j then t i else s i j j else if i < j ∧ i < k then s i j k else 0
  have a₁ : ∀ i, a i i i = t i := fun i => (if_pos rfl).trans (if_pos rfl)
  have a₂ : ∀ i j, i ≠ j → a i j j = s i j j := fun i j h => (if_pos rfl).trans (if_neg h)
  have a₃ : ∀ i j k, j ≠ k → i < j → i < k → a i j k = s i j k := fun i j k h h' h'' =>
    (if_neg h).trans (if_pos ⟨h', h''⟩)
  have a₄ : ∀ i j k, j ≠ k → ¬ (i < j ∧ i < k) → a i j k = 0 := fun i j k h h' =>
    (if_neg h).trans (if_neg h')
  refine ⟨a, fun i j k => ?_, fun i j k => ?_⟩
  · rcases eq_or_ne j k with rfl | h
    · rfl
    · by_cases h' : i < j ∧ i < k
      · rw [a₃ i j k h h'.1 h'.2, a₃ i k j h.symm h'.2 h'.1, h₁]
      · rw [a₄ i j k h h', a₄ i k j h.symm fun h'' => h' h''.symm]
  · rcases eq_or_ne i j with rfl | hij
    · rcases eq_or_ne i k with rfl | hik
      · rw [a₁, ← ht, succ_nsmul, two_nsmul]
      · rw [a₄ i i k hik fun h => lt_irrefl i h.1, a₂ k i hik.symm, zero_add, zero_add, h₂ k i i,
          h₁ i k i]
    · rcases eq_or_ne i k with rfl | hik
      · rw [a₄ i j i hij.symm fun h => lt_irrefl i h.2, a₂ j i hij.symm,
          a₄ i i j hij fun h => lt_irrefl i h.1, zero_add, add_zero, h₂ j i i]
      · rcases eq_or_ne j k with rfl | hjk
        · rw [a₂ i j hij, a₄ j i j hij fun h => lt_irrefl j h.2, add_zero, add_zero]
        · by_cases hi : i < j ∧ i < k
          · rw [a₃ i j k hjk hi.1 hi.2, a₄ j i k hik fun h => hi.1.not_gt h.1,
              a₄ k i j hij fun h => hi.2.not_gt h.1, add_zero, add_zero]
          by_cases hj : j < i ∧ j < k
          · rw [a₄ i j k hjk hi, a₃ j i k hik hj.1 hj.2, a₄ k i j hij fun h => hj.2.not_gt h.2,
              zero_add, add_zero, h₂]
          · rw [a₄ i j k hjk hi, a₄ j i k hik hj, zero_add, zero_add, a₃ k i j hij, h₂, h₁]
            · rcases lt_or_gt_of_ne hik with h | h
              · have hji : j < i := lt_of_not_ge fun h' => hi ⟨lt_of_le_of_ne h' hij, h⟩
                exact absurd ⟨hji, hji.trans h⟩ hj
              · exact h
            · rcases lt_or_gt_of_ne hjk with h | h
              · have hij' : i < j := lt_of_not_ge fun h' => hj ⟨lt_of_le_of_ne h' hij.symm, h⟩
                exact absurd ⟨hij', hij'.trans h⟩ hi
              · exact h

end Algebra

variable (G : SegalGamma ⥤ AddCommGrpCat.{0})

/-- The tensors with three indices and coefficients in `G`. -/
abbrev tensorsThree : SegalGamma ⥤ AddCommGrpCat.{0} :=
  tuples.obj (tuples.obj (tuples.obj G))

/-- The tensors with three indices that are symmetric in the last two. -/
abbrev symmetricLast : SegalGamma ⥤ AddCommGrpCat.{0} :=
  kerFunctor (tuples.map (altDiff G))

/-- The tensors with three indices that are alternating in the last two. -/
abbrev alternatingLast : SegalGamma ⥤ AddCommGrpCat.{0} :=
  kerFunctor (tuples.map (symSum G))

/-- The alternating tensors with three indices. -/
abbrev alternatingThree : SegalGamma ⥤ AddCommGrpCat.{0} :=
  kerFunctor (kerFunctor.ι (tuples.map (symSum G)) ≫ symSum (tuples.obj G))

/-- The symmetric tensors with three indices. -/
abbrev symmetricThree : SegalGamma ⥤ AddCommGrpCat.{0} :=
  kerFunctor (kerFunctor.ι (tuples.map (altDiff G)) ≫ altDiff (tuples.obj G))

/-- The entries of a tensor with three indices. -/
abbrev entry {m : ℕ} (a : (tensorsThree G).obj m) (i j k : Fin m) : G.obj m :=
  (a : Fin m → Fin m → Fin m → G.obj m) i j k

variable {G} in
/-- Tensors with the same entries are equal. -/
theorem entry_ext {m : ℕ} {a b : (tensorsThree G).obj m}
    (h : ∀ i j k, entry G a i j k = entry G b i j k) : a = b :=
  funext fun i => funext fun j => funext fun k => h i j k

variable {G} in
theorem symmetricLast_comm {m : ℕ} (a : (symmetricLast G).obj m) (i j k : Fin m) :
    entry G a.1 i j k = entry G a.1 i k j :=
  sub_eq_zero.1 (congrFun (congrFun (congrFun a.2 i) j) k)

variable {G} in
theorem alternatingLast_add {m : ℕ} (a : (alternatingLast G).obj m) (i j k : Fin m) :
    entry G a.1 i j k + entry G a.1 i k j = 0 :=
  congrFun (congrFun (congrFun a.2 i) j) k

variable {G} in
theorem symmetricThree_comm {m : ℕ} (a : (symmetricThree G).obj m) (i j k : Fin m) :
    entry G a.1.1 i j k = entry G a.1.1 j i k :=
  sub_eq_zero.1 (congrFun (congrFun (congrFun a.2 i) j) k)

variable {G} in
theorem alternatingThree_add {m : ℕ} (a : (alternatingThree G).obj m) (i j k : Fin m) :
    entry G a.1.1 i j k + entry G a.1.1 j i k = 0 :=
  congrFun (congrFun (congrFun a.2 i) j) k

/-- The map from the tensors that are symmetric in the last two indices to those that are
alternating in the last two indices, `a(j, i, k) - a(k, i, j)`. -/
def symToAlt : symmetricLast G ⟶ alternatingLast G :=
  subFunctor.lift (hK := map_mem_ker _)
    (kerFunctor.ι _ ≫ swap (tuples.obj G) ≫ tuples.map (altDiff G)) fun m a =>
      entry_ext fun i j k => by
        change entry G a.1 j i k - entry G a.1 k i j + (entry G a.1 k i j - entry G a.1 j i k) = 0
        rw [sub_add_sub_cancel, sub_self]

/-- The alternating sum `b(i, j, k) - b(j, i, k) + b(k, i, j)` of a tensor with three indices. -/
def cyclicSum : tensorsThree G ⟶ tensorsThree G :=
  𝟙 _ - swap (tuples.obj G) + swap (tuples.obj G) ≫ tuples.map (swap G)

/-- The alternating sum makes tensors that are alternating in the last two indices alternating. -/
def altLastToThree : alternatingLast G ⟶ alternatingThree G :=
  subFunctor.lift (hK := map_mem_ker _)
    (subFunctor.lift (hK := map_mem_ker _) (kerFunctor.ι _ ≫ cyclicSum G) fun m a =>
      entry_ext fun i j k => by
        refine Eq.trans ?_ (alternatingLast_add a i j k)
        change entry G a.1 i j k - entry G a.1 j i k + entry G a.1 k i j +
          (entry G a.1 i k j - entry G a.1 k i j + entry G a.1 j i k) = _
        abel) fun m a =>
      entry_ext fun i j k => by
        refine Eq.trans ?_ (alternatingLast_add a k i j)
        change entry G a.1 i j k - entry G a.1 j i k + entry G a.1 k i j +
          (entry G a.1 j i k - entry G a.1 i j k + entry G a.1 k j i) = _
        abel

variable {G}

theorem isExactAt_symmetricThree : IsExactAt (J := SegalGamma)
    (kerFunctor.ι (kerFunctor.ι (tuples.map (altDiff G)) ≫ altDiff (tuples.obj G)))
    (symToAlt G) := fun m : ℕ => fun x => by
  constructor
  · intro hx
    have h : ∀ i j k : Fin m, entry G x.1 j i k = entry G x.1 k i j := fun i j k =>
      sub_eq_zero.1 (congrFun (congrFun (congrFun (congrArg Subtype.val hx) i) j) k)
    refine ⟨⟨x, entry_ext fun i j k => sub_eq_zero.2 ?_⟩, rfl⟩
    change entry G x.1 i j k = entry G x.1 j i k
    rw [symmetricLast_comm x i j k, h k i j, symmetricLast_comm x j k i]
  · rintro ⟨y, rfl⟩
    refine Subtype.ext (entry_ext fun i j k => sub_eq_zero.2 ?_)
    change entry G y.1.1 j i k = entry G y.1.1 k i j
    rw [← symmetricThree_comm y i j k, symmetricLast_comm y.1 i j k, symmetricThree_comm y i k j]

theorem surjective_altLastToThree (h2 : ∀ (m : ℕ) (x : G.obj m), x + x = 0 → x = 0) (m : ℕ) :
    Function.Surjective ((altLastToThree G).app m).hom := fun c => by
  obtain ⟨b, hb₁, hb₂⟩ := exists_alternating_sum (h2 m) (entry G c.1.1)
    (alternatingLast_add c.1) (alternatingThree_add c)
  exact ⟨⟨b, entry_ext hb₁⟩, Subtype.ext (Subtype.ext (entry_ext hb₂))⟩

theorem isExactAt_symToAlt (h2 : ∀ (m : ℕ) (x : G.obj m), x + x = 0 → x = 0) :
    IsExactAt (J := SegalGamma) (symToAlt G) (altLastToThree G) := fun m : ℕ => fun x => by
  constructor
  · intro hx
    have h : ∀ i j k : Fin m, entry G x.1 i j k - entry G x.1 j i k + entry G x.1 k i j = 0 :=
      fun i j k => congrFun (congrFun (congrFun (congrArg (fun t => t.1.1) hx) i) j) k
    obtain ⟨a, ha₁, ha₂⟩ := exists_symmetric_difference (h2 m) (entry G x.1)
      (alternatingLast_add x) h
    exact ⟨⟨a, entry_ext fun i j k => sub_eq_zero.2 (ha₁ i j k)⟩, Subtype.ext (entry_ext ha₂)⟩
  · rintro ⟨y, rfl⟩
    refine Subtype.ext (Subtype.ext (entry_ext fun i j k => ?_))
    change entry G y.1 j i k - entry G y.1 k i j - (entry G y.1 i j k - entry G y.1 k j i) +
      (entry G y.1 i k j - entry G y.1 j k i) = 0
    rw [symmetricLast_comm y i k j, symmetricLast_comm y j k i, symmetricLast_comm y k j i]
    abel

variable (G)

/-- The sum `a(i, j, k) + a(j, i, k) + a(k, i, j)` of a tensor with three indices. -/
def plainSum : tensorsThree G ⟶ tensorsThree G :=
  𝟙 _ + swap (tuples.obj G) + swap (tuples.obj G) ≫ tuples.map (swap G)

/-- The plain sum makes tensors that are symmetric in the last two indices symmetric. -/
def symLastToThree : symmetricLast G ⟶ symmetricThree G :=
  subFunctor.lift (hK := map_mem_ker _)
    (subFunctor.lift (hK := map_mem_ker _) (kerFunctor.ι _ ≫ plainSum G) fun m a =>
      entry_ext fun i j k => by
        change entry G a.1 i j k + entry G a.1 j i k + entry G a.1 k i j -
          (entry G a.1 i k j + entry G a.1 k i j + entry G a.1 j i k) = 0
        rw [symmetricLast_comm a i k j]
        abel) fun m a =>
      entry_ext fun i j k => by
        change entry G a.1 i j k + entry G a.1 j i k + entry G a.1 k i j -
          (entry G a.1 j i k + entry G a.1 i j k + entry G a.1 k j i) = 0
        rw [symmetricLast_comm a k j i]
        abel

/-- The diagonal of a symmetric tensor with three indices, modulo three. -/
def diagThreeHom (m : ℕ) : (symmetricThree G).obj m →+
    (Fin m → G.obj m ⧸ multiples (G.obj m) 3) where
  toFun a i := (entry G a.1.1 i i i : G.obj m ⧸ multiples (G.obj m) 3)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The push-forward of a tensor with three indices. -/
theorem entry_map {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (a : (tensorsThree G).obj m)
    (j l r : Fin k) :
    entry G (((tensorsThree G).map f).hom a) j l r =
      ∑ i : Fin m, ∑ i' : Fin m, ∑ i'' : Fin m, if f.hom.toFun i.succ = j.succ then
        if f.hom.toFun i'.succ = l.succ then if f.hom.toFun i''.succ = r.succ then
          (G.map f).hom (entry G a i i' i'') else 0 else 0 else 0 := by
  change (∑ i : Fin m, if f.hom.toFun i.succ = j.succ then
    ((tuples.obj (tuples.obj G)).map f).hom ((a : Fin m → Fin m → Fin m → G.obj m) i) else 0 :
      Fin k → Fin k → G.obj k) l r = _
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : f.hom.toFun i.succ = j.succ
  · refine (congrFun (congrFun (if_pos h) l) r).trans ?_
    simp only [if_pos h]
    exact tuples_tuples_map_apply G f _ l r
  · refine (congrFun (congrFun (if_neg h) l) r).trans ?_
    simp only [if_neg h, Finset.sum_const_zero]
    rfl

/-- The diagonal of the push-forward of a symmetric tensor with three indices, modulo three. -/
theorem mk_map_diag_three {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (a : (tensorsThree G).obj m) (h₁ : ∀ i j l, entry G a i j l = entry G a j i l)
    (h₂ : ∀ i j l, entry G a i j l = entry G a i l j) (j : Fin k) :
    (entry G (((tensorsThree G).map f).hom a) j j j : G.obj k ⧸ multiples (G.obj k) 3) =
      ∑ i : Fin m, if f.hom.toFun i.succ = j.succ then
        (((G.map f).hom (entry G a i i i) : G.obj k) : G.obj k ⧸ multiples (G.obj k) 3) else 0 := by
  obtain ⟨t, ht⟩ := exists_sum_sum_sum_eq Finset.univ (fun i i' i'' : Fin m =>
    if f.hom.toFun i.succ = j.succ then if f.hom.toFun i'.succ = j.succ then
      if f.hom.toFun i''.succ = j.succ then (G.map f).hom (entry G a i i' i'') else 0 else 0 else 0)
    (fun i i' i'' => by
      rw [h₁]
      split_ifs <;> rfl) fun i i' i'' => by
      rw [h₂]
      split_ifs <;> rfl
  rw [entry_map, ht, mk_add_nsmul]
  refine (map_sum (QuotientAddGroup.mk' (multiples (G.obj k) 3)) _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  split_ifs <;> rfl

/-- The diagonal of a symmetric tensor with three indices, modulo three. -/
def diagThree : symmetricThree G ⟶ tuples.obj (modFunctor G 3) where
  app m := AddCommGrpCat.ofHom (diagThreeHom G m)
  naturality {_ k : ℕ} f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a =>
    funext fun j : Fin k => mk_map_diag_three G f a.1.1 (symmetricThree_comm a)
      (symmetricLast_comm a.1) j

theorem surjective_diagThree (m : ℕ) : Function.Surjective ((diagThree G).app m).hom := by
  intro c
  choose b hb using fun i : Fin m => QuotientAddGroup.mk_surjective
    ((c : Fin m → G.obj m ⧸ multiples (G.obj m) 3) i)
  refine ⟨⟨⟨fun i j k : Fin m => if i = j ∧ i = k then b i else 0, entry_ext fun i j k => ?_⟩,
    entry_ext fun i j k => ?_⟩, funext fun i => (?_ : _ = _)⟩
  · change (if i = j ∧ i = k then b i else 0) - (if i = k ∧ i = j then b i else 0) = 0
    exact sub_eq_zero.2 (if_congr and_comm rfl rfl)
  · change (if i = j ∧ i = k then b i else 0) - (if j = i ∧ j = k then b j else 0) = 0
    rcases eq_or_ne i j with rfl | h
    · exact sub_self _
    · rw [if_neg fun h' => h h'.1, if_neg fun h' => h h'.1.symm, sub_self]
  · refine Eq.trans ?_ (hb i)
    exact congrArg QuotientAddGroup.mk (if_pos ⟨rfl, rfl⟩)

variable {G}

theorem isExactAt_symLastToThree_diagThree :
    IsExactAt (J := SegalGamma) (symLastToThree G) (diagThree G) := fun m : ℕ => fun x => by
  constructor
  · intro hx
    have h : ∀ i : Fin m, ∃ t : G.obj m, 3 • t = entry G x.1.1 i i i := fun i =>
      (QuotientAddGroup.eq_zero_iff _).1 (congrFun hx i)
    choose t ht using h
    obtain ⟨a, ha₁, ha₂⟩ := exists_symmetric_sum (entry G x.1.1) t (symmetricLast_comm x.1)
      (symmetricThree_comm x) ht
    exact ⟨⟨a, entry_ext fun i j k => sub_eq_zero.2 (ha₁ i j k)⟩,
      Subtype.ext (Subtype.ext (entry_ext ha₂))⟩
  · rintro ⟨y, rfl⟩
    refine funext fun i => (QuotientAddGroup.eq_zero_iff _).2 ⟨entry G y.1 i i i, ?_⟩
    exact (succ_nsmul (entry G y.1 i i i) 2).trans
      (congrArg (· + entry G y.1 i i i) (two_nsmul (entry G y.1 i i i)))

variable [HasExt.{w} (SegalGamma ⥤ AddCommGrpCat.{0})] {A : SegalGamma ⥤ AddCommGrpCat.{0}}

/-- Without torsion of order three, the symmetric tensors with three indices have no extensions of
degree one by an additive functor. -/
theorem subsingleton_ext_symmetricThree (hA : IsSeparated A) (hD : Injective (A.obj (1 : ℕ)))
    (h3 : ∀ (m : ℕ) (x : G.obj m), x + x + x = 0 → x = 0) :
    Subsingleton (Ext.{w} (symmetricThree G) A 1) := by
  refine subsingleton_of_ker (J := SegalGamma) (surjective_diagThree G) A 1 ?_
    (subsingleton_ext_tuples hA hD _ 0)
  refine subsingleton_kerFunctor (J := SegalGamma) (fun _ => Subtype.val_injective)
    (isExactAt_ι (symLastToThree G)) isExactAt_symLastToThree_diagThree A 0 ?_
    (subsingleton_ext_ker_tuples hA hD _ 0)
  refine subsingleton_ext_zero hA _ fun x => Subtype.ext (Subtype.ext (entry_ext fun i j k => ?_))
  obtain rfl := Subsingleton.elim (α := Fin 1) i j
  obtain rfl := Subsingleton.elim (α := Fin 1) i k
  exact h3 1 _ (congrFun (congrFun (congrFun (congrArg (fun t => t.1.1) x.2) i) i) i)

/-- Without torsion of order two and three, the alternating tensors with three indices have no
extensions of degree three by an additive functor. -/
theorem subsingleton_ext_alternatingThree (hA : IsSeparated A) (hD : Injective (A.obj (1 : ℕ)))
    (h2 : ∀ (m : ℕ) (x : G.obj m), x + x = 0 → x = 0)
    (h3 : ∀ (m : ℕ) (x : G.obj m), x + x + x = 0 → x = 0) :
    Subsingleton (Ext.{w} (alternatingThree G) A 3) := by
  refine subsingleton_of_surjective (J := SegalGamma) (surjective_altLastToThree h2) A 2 ?_
    (subsingleton_ext_ker_tuples hA hD _ 2)
  exact subsingleton_kerFunctor (κ := kerFunctor.ι _) (φ := symToAlt G)
    (fun _ => Subtype.val_injective) isExactAt_symmetricThree (isExactAt_symToAlt h2) A 1
    (subsingleton_ext_symmetricThree hA hD h3) (subsingleton_ext_ker_tuples hA hD _ 1)

end HigherCat.GammaExt
