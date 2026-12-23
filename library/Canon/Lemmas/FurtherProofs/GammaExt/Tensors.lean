import Canon.Lemmas.FurtherProofs.GammaExt.Acyclic

/-!
# Tensors with two indices and coefficients in a functor on finite pointed sets

For a functor `G` from finite pointed sets to abelian groups without torsion of order two, the
alternating tensors with two indices and coefficients in `G` have no extensions of degree four by an
additive functor.  The proof uses the exact sequences between tensors, symmetric tensors and
alternating tensors.

## Main definitions and results

* `HigherCat.GammaExt.swap`: the exchange of the two indices of a tensor.
* `HigherCat.GammaExt.subsingleton_ext_alternatingTwo`: extensions of alternating tensors with two
  indices.
-/

universe w

open CategoryTheory Limits Abelian

namespace HigherCat.GammaExt

section Sum

variable {ι M : Type*} [AddCommGroup M] [DecidableEq ι]

/-- The sum of a symmetric function of two variables is the sum of its values on the diagonal, up to
a multiple of two. -/
theorem exists_sum_sum_eq (S : Finset ι) (s : ι → ι → M) (h : ∀ i j, s i j = s j i) :
    ∃ t : M, ∑ i ∈ S, ∑ j ∈ S, s i j = ∑ i ∈ S, s i i + 2 • t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + ∑ j ∈ S, s a j, ?_⟩
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib, ht]
    rw [Finset.sum_congr rfl fun i _ => h i a]
    abel

/-- The sum of a symmetric function of three variables is the sum of its values on the diagonal, up
to a multiple of three. -/
theorem exists_sum_sum_sum_eq (S : Finset ι) (s : ι → ι → ι → M) (h₁ : ∀ i j k, s i j k = s j i k)
    (h₂ : ∀ i j k, s i j k = s i k j) :
    ∃ t : M, ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, s i j k = ∑ i ∈ S, s i i i + 3 • t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + ∑ j ∈ S, s a a j + ∑ i ∈ S, ∑ j ∈ S, s a i j, ?_⟩
    have e₁ : ∑ i ∈ S, s a i a = ∑ i ∈ S, s a a i := Finset.sum_congr rfl fun i _ => h₂ a i a
    have e₂ : ∑ i ∈ S, s i a a = ∑ i ∈ S, s a a i :=
      (Finset.sum_congr rfl fun i _ => h₁ i a a).trans e₁
    have e₃ : ∑ i ∈ S, ∑ j ∈ S, s i a j = ∑ i ∈ S, ∑ j ∈ S, s a i j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h₁ i a j
    have e₄ : ∑ i ∈ S, ∑ j ∈ S, s i j a = ∑ i ∈ S, ∑ j ∈ S, s a i j :=
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h₂ i j a).trans e₃
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib, ht, e₁, e₂, e₃, e₄]
    abel

end Sum

variable (G : SegalGamma ⥤ AddCommGrpCat.{0})

/-- The push-forward of a tensor with two indices. -/
theorem tuples_tuples_map_apply {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (a : Fin m → Fin m → G.obj m) (j l : Fin k) :
    ((tuples.obj (tuples.obj G)).map f).hom a j l =
      ∑ i : Fin m, ∑ i' : Fin m, if f.hom.toFun i.succ = j.succ then
        if f.hom.toFun i'.succ = l.succ then (G.map f).hom (a i i') else 0 else 0 := by
  change (∑ i : Fin m, if f.hom.toFun i.succ = j.succ then tuplePush G f (a i) else 0 :
    Fin k → G.obj k) l = _
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · exact Finset.sum_const_zero.symm

/-- The exchange of the two indices of a tensor. -/
def swap : tuples.obj (tuples.obj G) ⟶ tuples.obj (tuples.obj G) where
  app m := AddCommGrpCat.ofHom
    { toFun := fun (a : Fin m → Fin m → G.obj m) i j => a j i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  naturality m k f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a => funext fun j =>
    funext fun l => by
      refine (tuples_tuples_map_apply G f a l j).trans ?_
      refine Eq.trans ?_ (tuples_tuples_map_apply G f _ j l).symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
      split_ifs <;> rfl

/-- The sum of a tensor with two indices and its transpose. -/
def symSum : tuples.obj (tuples.obj G) ⟶ tuples.obj (tuples.obj G) :=
  𝟙 _ + swap G

/-- The difference of a tensor with two indices and its transpose. -/
def altDiff : tuples.obj (tuples.obj G) ⟶ tuples.obj (tuples.obj G) :=
  𝟙 _ - swap G

theorem symSum_apply (m : ℕ) (a : Fin m → Fin m → G.obj m) (i j : Fin m) :
    ((symSum G).app m).hom a i j = a i j + a j i :=
  rfl

theorem altDiff_apply (m : ℕ) (a : Fin m → Fin m → G.obj m) (i j : Fin m) :
    ((altDiff G).app m).hom a i j = a i j - a j i :=
  rfl

variable {G}

/-- Without torsion of order two, a tensor with two indices is alternating if and only if it is the
difference of a tensor and its transpose. -/
theorem isExactAt_altDiff_symSum (h2 : ∀ (m : ℕ) (x : G.obj m), x + x = 0 → x = 0) :
    IsExactAt (J := SegalGamma) (altDiff G) (symSum G) := fun m : ℕ => fun x => by
  constructor
  · intro hx
    have h : ∀ i j : Fin m, x i j + x j i = 0 := fun i j => congrFun (congrFun hx i) j
    refine ⟨fun i j => if i < j then x i j else 0, funext fun i => funext fun j => ?_⟩
    refine (altDiff_apply G m _ i j).trans ?_
    rcases lt_trichotomy i j with hij | hij | hij
    · rw [if_pos hij, if_neg hij.not_gt, sub_zero]
    · subst hij
      rw [sub_self]
      exact (h2 m _ (h i i)).symm
    · rw [if_neg hij.not_gt, if_pos hij, zero_sub]
      exact neg_eq_of_add_eq_zero_left (h i j)
  · rintro ⟨(y : Fin m → Fin m → G.obj m), rfl⟩
    refine funext fun i => funext fun j => ?_
    change y i j - y j i + (y j i - y i j) = 0
    rw [sub_add_sub_cancel, sub_self]

variable (G)

/-- The multiples of `p` in an abelian group. -/
abbrev multiples (M : Type*) [AddCommGroup M] (p : ℕ) : AddSubgroup M :=
  (nsmulAddMonoidHom p : M →+ M).range

theorem mk_add_nsmul {M : Type*} [AddCommGroup M] (p : ℕ) (x t : M) :
    ((x + p • t : M) : M ⧸ multiples M p) = x :=
  QuotientAddGroup.mk_add_of_mem x ⟨t, rfl⟩

/-- The reduction of a functor with values in abelian groups modulo `p`. -/
def modFunctor (p : ℕ) : SegalGamma ⥤ AddCommGrpCat.{0} where
  obj m := AddCommGrpCat.of (G.obj m ⧸ multiples (G.obj m) p)
  map f := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ (G.map f).hom (by
    rintro _ ⟨x, rfl⟩
    exact ⟨(G.map f).hom x, (map_nsmul (G.map f).hom p x).symm⟩))
  map_id m := AddCommGrpCat.hom_ext <| QuotientAddGroup.addMonoidHom_ext _ <|
    AddMonoidHom.ext fun x => congrArg
      (fun t : G.obj m ⟶ G.obj m => (t.hom x : G.obj m ⧸ multiples (G.obj m) p)) (G.map_id m)
  map_comp {m k l} f g := AddCommGrpCat.hom_ext <| QuotientAddGroup.addMonoidHom_ext _ <|
    AddMonoidHom.ext fun x => congrArg
      (fun t : G.obj m ⟶ G.obj l => (t.hom x : G.obj l ⧸ multiples (G.obj l) p)) (G.map_comp f g)

/-- The value of a symmetric tensor with two indices at its diagonal. -/
def diagTwoHom (m : ℕ) : (kerFunctor (altDiff G)).obj m →+
    (Fin m → G.obj m ⧸ multiples (G.obj m) 2) where
  toFun a i := ((a.1 : Fin m → Fin m → G.obj m) i i : G.obj m ⧸ multiples (G.obj m) 2)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem kerFunctor_altDiff_comm (m : ℕ) (a : (kerFunctor (altDiff G)).obj m) (i j : Fin m) :
    (a.1 : Fin m → Fin m → G.obj m) i j = (a.1 : Fin m → Fin m → G.obj m) j i :=
  sub_eq_zero.1 (congrFun (congrFun a.2 i) j)

/-- The diagonal of the push-forward of a symmetric tensor with two indices, modulo two. -/
theorem mk_map_diag_two {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (b : Fin m → Fin m → G.obj m) (hb : ∀ i j, b i j = b j i) (j : Fin k) :
    ((((tuples.obj (tuples.obj G)).map f).hom b j j : G.obj k) :
      G.obj k ⧸ multiples (G.obj k) 2) = ∑ i : Fin m, if f.hom.toFun i.succ = j.succ then
        (((G.map f).hom (b i i) : G.obj k) : G.obj k ⧸ multiples (G.obj k) 2) else 0 := by
  obtain ⟨t, ht⟩ := exists_sum_sum_eq Finset.univ (fun i i' : Fin m =>
    if f.hom.toFun i.succ = j.succ then if f.hom.toFun i'.succ = j.succ then
      (G.map f).hom (b i i') else 0 else 0) fun i i' => by
        rw [hb]
        split_ifs <;> rfl
  rw [tuples_tuples_map_apply, ht, mk_add_nsmul]
  refine (map_sum (QuotientAddGroup.mk' (multiples (G.obj k) 2)) _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  split_ifs <;> rfl

/-- The diagonal of a symmetric tensor with two indices, modulo two. -/
def diagTwo : kerFunctor (altDiff G) ⟶ tuples.obj (modFunctor G 2) where
  app m := AddCommGrpCat.ofHom (diagTwoHom G m)
  naturality {m k : ℕ} f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a =>
    funext fun j : Fin k => mk_map_diag_two G f a.1 (kerFunctor_altDiff_comm G m a) j

/-- The sum of a tensor with two indices and its transpose, as a symmetric tensor. -/
def symSumLift : tuples.obj (tuples.obj G) ⟶ kerFunctor (altDiff G) :=
  subFunctor.lift (hK := map_mem_ker _) (symSum G) fun m (a : Fin m → Fin m → G.obj m) =>
    funext fun i => funext fun j => by
      change a i j + a j i - (a j i + a i j) = 0
      rw [add_comm, sub_self]

theorem surjective_diagTwo (m : ℕ) : Function.Surjective ((diagTwo G).app m).hom := by
  intro c
  choose b hb using fun i : Fin m => QuotientAddGroup.mk_surjective
    ((c : Fin m → G.obj m ⧸ multiples (G.obj m) 2) i)
  refine ⟨⟨fun i j : Fin m => if i = j then b i else 0, ?_⟩, ?_⟩
  · refine funext fun i => funext fun j => ?_
    change (if i = j then b i else 0) - (if j = i then b j else 0) = 0
    rcases eq_or_ne i j with h | h
    · subst h
      exact sub_self _
    · rw [if_neg h, if_neg h.symm, sub_self]
  · refine funext fun i => (?_ : _ = _)
    refine Eq.trans ?_ (hb i)
    exact congrArg QuotientAddGroup.mk (if_pos rfl)

variable {G}

theorem isExactAt_symSumLift_diagTwo :
    IsExactAt (J := SegalGamma) (symSumLift G) (diagTwo G) := fun m : ℕ => fun x => by
  constructor
  · intro hx
    have h : ∀ i : Fin m, ∃ t : G.obj m, 2 • t = (x.1 : Fin m → Fin m → G.obj m) i i := fun i =>
      (QuotientAddGroup.eq_zero_iff _).1 (congrFun hx i)
    choose t ht using h
    refine ⟨fun i j : Fin m => if i < j then (x.1 : Fin m → Fin m → G.obj m) i j else
      if i = j then t i else 0, Subtype.ext (funext fun i => funext fun j => ?_)⟩
    refine (symSum_apply G m _ i j).trans ?_
    rcases lt_trichotomy i j with hij | hij | hij
    · rw [if_pos hij, if_neg hij.not_gt, if_neg hij.ne', add_zero]
    · subst hij
      rw [if_neg (lt_irrefl i), if_pos rfl, ← two_nsmul]
      exact ht i
    · rw [if_neg hij.not_gt, if_pos hij, if_neg hij.ne', zero_add]
      exact kerFunctor_altDiff_comm G m x j i
  · rintro ⟨(y : Fin m → Fin m → G.obj m), rfl⟩
    refine funext fun i => (QuotientAddGroup.eq_zero_iff _).2 ⟨y i i, ?_⟩
    exact two_nsmul (y i i)

variable [HasExt.{w} (SegalGamma ⥤ AddCommGrpCat.{0})] {A : SegalGamma ⥤ AddCommGrpCat.{0}}

/-- The extensions of symmetric tensors with two indices in degree `n + 1` vanish if those of
alternating tensors in degree `n` do. -/
theorem subsingleton_ext_symmetricTwo (hA : IsSeparated A) (hD : Injective (A.obj (1 : ℕ))) (n : ℕ)
    (h : Subsingleton (Ext.{w} (kerFunctor (symSum G)) A n)) :
    Subsingleton (Ext.{w} (kerFunctor (altDiff G)) A (n + 1)) := by
  refine subsingleton_of_ker (J := SegalGamma) (surjective_diagTwo G) A (n + 1) ?_
    (subsingleton_ext_tuples hA hD _ n)
  refine subsingleton_kerFunctor (κ := kerFunctor.ι (symSum G)) (φ := symSumLift G)
    (fun _ => Subtype.val_injective) (fun m x => ?_) isExactAt_symSumLift_diagTwo A n h
    (subsingleton_ext_tuples hA hD _ n)
  exact ⟨fun hx => ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩, fun ⟨y, hy⟩ => Subtype.ext (hy ▸ y.2)⟩

/-- The extensions of alternating tensors with two indices in degree `n + 1` vanish if those of
symmetric tensors in degree `n` do. -/
theorem subsingleton_ext_alternatingTwo_succ (hA : IsSeparated A) (hD : Injective (A.obj (1 : ℕ)))
    (h2 : ∀ (m : ℕ) (x : G.obj m), x + x = 0 → x = 0) (n : ℕ)
    (h : Subsingleton (Ext.{w} (kerFunctor (altDiff G)) A n)) :
    Subsingleton (Ext.{w} (kerFunctor (symSum G)) A (n + 1)) :=
  subsingleton_kerFunctor (J := SegalGamma) (fun _ => Subtype.val_injective)
    (isExactAt_ι (altDiff G)) (isExactAt_altDiff_symSum h2) A n h
    (subsingleton_ext_tuples hA hD _ n)

/-- Without torsion of order two, the alternating tensors with two indices have no extensions of
degree four by an additive functor. -/
theorem subsingleton_ext_alternatingTwo (hA : IsSeparated A) (hD : Injective (A.obj (1 : ℕ)))
    (h2 : ∀ (m : ℕ) (x : G.obj m), x + x = 0 → x = 0) :
    Subsingleton (Ext.{w} (kerFunctor (symSum G)) A 4) := by
  have h0 : Subsingleton (Ext.{w} (kerFunctor (symSum G)) A 0) :=
    subsingleton_ext_zero hA _ fun x => Subtype.ext <| funext fun i => funext fun j => by
      obtain rfl := Subsingleton.elim (α := Fin 1) i j
      exact h2 1 _ (congrFun (congrFun x.2 i) i)
  exact subsingleton_ext_alternatingTwo_succ hA hD h2 3 <|
    subsingleton_ext_symmetricTwo hA hD 2 <| subsingleton_ext_alternatingTwo_succ hA hD h2 1 <|
      subsingleton_ext_symmetricTwo hA hD 0 h0

end HigherCat.GammaExt
