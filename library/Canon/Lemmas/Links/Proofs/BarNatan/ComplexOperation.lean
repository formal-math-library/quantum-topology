import Canon.Lemmas.BarNatan.JonesWenzl.SlotColumns
import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Map

/-!
# Tensor products of complexes along functors of several variables

A functor of several variables that is additive in each of them turns complexes of formal direct
sums into one complex, by the rule for the tensor product of complexes.

## Main results

* `Published.Links.ComplexOperation.tensorIso`: the two complexes are isomorphic.
* `Published.Links.ComplexOperation.tensorIso_natural`: the isomorphism is natural.
-/

open CategoryTheory BarNatan

noncomputable section

namespace Published.Links.ComplexOperation

universe v v' u u'

section Single

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The degrees in which a complex of formal direct sums has summands. -/
def degrees (K : CochainComplex (Mat_ A) ℤ) [Finite (Σ s, (K.X s).ι)] : Finset ℤ :=
  (Set.finite_range (Sigma.fst : (Σ s, (K.X s).ι) → ℤ)).toFinset

theorem mem_degrees {K : CochainComplex (Mat_ A) ℤ} [Finite (Σ s, (K.X s).ι)]
    (a : Σ s, (K.X s).ι) : a.1 ∈ degrees K :=
  (Set.Finite.mem_toFinset _).2 ⟨a, rfl⟩

theorem isZero_of_notMem_degrees {K : CochainComplex (Mat_ A) ℤ} [Finite (Σ s, (K.X s).ι)]
    (q : ℤ) (hq : q ∉ degrees K) : Limits.IsZero (K.X q) := by
  have : IsEmpty (K.X q).ι := ⟨fun a => hq (mem_degrees ⟨q, a⟩)⟩
  exact (Limits.IsZero.iff_id_eq_zero _).2 (Mat_.hom_ext _ _ fun i => isEmptyElim i)

end Single

variable {d : ℕ} {C : Fin d → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  {E : Type u'} [Category.{v'} E] [Preadditive E] {F : (∀ i, C i) ⥤ E}

/-- The two conditions of additivity in each variable agree. -/
theorem isSlotAdditive_iff : IsSlotAdditive F ↔ F.IsMultiadditive :=
  ⟨fun h => ⟨fun f i g g' => h _ _ f i g g'⟩, fun h _ _ f i g g' => h.map_update_add f i g g'⟩

variable (K L : ∀ i, CochainComplex (Mat_ (C i)) ℤ) [∀ i, Finite (Σ s, ((K i).X s).ι)]
  [∀ i, Finite (Σ s, ((L i).X s).ι)]

/-- The choices of a summand in each complex, in the two forms. -/
def choice (x : ∀ i, (flatObj (K i) (degrees (K i))).ι) : ∀ i, Σ s, ((K i).X s).ι :=
  fun i => ⟨(x i).1, (x i).2⟩

/-- The choices of summands of a given total degree, in the two forms. -/
def choiceEquiv (r : ℤ) : (operationObj F K (fun i => degrees (K i)) r).ι ≃
    {x : ∀ i, Σ s, ((K i).X s).ι // ∑ i, (x i).1 = r} where
  toFun x := ⟨choice K x.1, x.2⟩
  invFun y := ⟨fun i => ⟨⟨(y.1 i).1, mem_degrees _⟩, (y.1 i).2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem id_apply_eq_identityEntry (i : Fin d) (a b : (flatObj (K i) (degrees (K i))).ι) :
    (𝟙 (flatObj (K i) (degrees (K i))) : Mat_.Hom _ _) a b =
      Functor.identityEntry K i ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ := by
  by_cases h : a = b
  · subst h
    exact (Mat_.id_apply_self _ a).trans (Functor.identityEntry_self (K := K) i ⟨a.1, a.2⟩).symm
  · refine (Mat_.id_apply_of_ne _ a b h).trans
      (Functor.identityEntry_of_ne (K := K) i (a := ⟨a.1, a.2⟩) (b := ⟨b.1, b.2⟩)
        fun e => h ?_).symm
    obtain ⟨⟨p, hp⟩, a⟩ := a
    obtain ⟨⟨q, hq⟩, b⟩ := b
    cases e
    rfl

/-- The differentials have the same entries. -/
theorem operationEntry_eq [F.IsMultiadditive] (x y : ∀ i, (flatObj (K i) (degrees (K i))).ι) :
    operationEntry F K (fun i => degrees (K i)) x y =
      F.tensorEntry K (choice K x) (choice K y) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : operationSign (fun l => ((x l).1 : ℤ)) i =
      ((∑ j ∈ Finset.Iio i, (choice K x j).1).negOnePow : ℤ) := by
    rw [operationSign, neg_one_pow_natAbs]
    congr 3
    ext j
    simp
  rw [hs, Units.smul_def]
  congr 2
  funext j
  simp only [id_apply_eq_identityEntry]
  rfl

variable [F.IsMultiadditive]

variable (F) in
/-- The complexes formed from all summands have the same summands in every degree. -/
def degreeIso (r : ℤ) :
    (operationComplex F K fun i => degrees (K i)).X r ≅ (F.tensorComplex K).X r :=
  matIsoOfEquiv (M := operationObj F K (fun i => degrees (K i)) r) (N := (F.tensorComplex K).X r)
    (choiceEquiv K r) fun _ => Iso.refl _

variable {K}

theorem degreeIso_hom_comp_apply {r : ℤ} {Z : Mat_ E} (f : (F.tensorComplex K).X r ⟶ Z)
    (x : (operationObj F K (fun i => degrees (K i)) r).ι) (z : Z.ι) :
    ((degreeIso F K r).hom ≫ f) x z = f (choiceEquiv K r x) z :=
  (matIsoOfEquiv_hom_comp_apply (M := operationObj F K (fun i => degrees (K i)) r)
    (N := (F.tensorComplex K).X r) (choiceEquiv K r) (fun _ => Iso.refl _) f x z).trans
      (Category.id_comp _)

theorem comp_degreeIso_hom_apply {r : ℤ} {Z : Mat_ E}
    (f : Z ⟶ (operationComplex F K fun i => degrees (K i)).X r) (z : Z.ι)
    (x : (operationObj F K (fun i => degrees (K i)) r).ι) :
    (f ≫ (degreeIso F K r).hom) z (choiceEquiv K r x) = f z x :=
  (comp_matIsoOfEquiv_hom_apply (M := operationObj F K (fun i => degrees (K i)) r)
    (N := (F.tensorComplex K).X r) (choiceEquiv K r) (fun _ => Iso.refl _) f z x).trans
      (Category.comp_id _)

variable (F K) in
/-- The complexes formed from all summands agree. -/
def degreesIso : operationComplex F K (fun i => degrees (K i)) ≅ F.tensorComplex K :=
  HomologicalComplex.Hom.isoOfComponents (degreeIso F K) (by
    rintro r _ (rfl : r + 1 = _)
    refine Mat_.hom_ext _ _ fun x z => ?_
    obtain ⟨y, rfl⟩ := (choiceEquiv (F := F) K (r + 1)).surjective z
    refine (degreeIso_hom_comp_apply _ x _).trans
      (Eq.trans ?_ (comp_degreeIso_hom_apply _ x y).symm)
    refine (F.tensorComplex_d_apply K r _ _).trans (Eq.trans ?_
      (operationComplex_d_apply (isSlotAdditive_iff.2 ‹_›) K _ r (r + 1) x y).symm)
    exact (operationEntry_eq K x.1 y.1).symm)

/-- The entries of a chain map between summands of any two degrees, in the two forms. -/
theorem homFamily_eq_degreeMatrix {A : Type u} [Category.{v} A] [Preadditive A]
    {K L : CochainComplex (Mat_ A) ℤ} (f : K ⟶ L) (p q : ℤ) :
    homFamily f p q = HomologicalComplex.degreeMatrix f p q := by
  by_cases h : p = q
  · subst h
    rw [homFamily_self, HomologicalComplex.degreeMatrix_self]
  · rw [homFamily_of_ne f h, HomologicalComplex.degreeMatrix_of_ne f h]

variable {L} in
/-- The isomorphism of the complexes formed from all summands is natural. -/
theorem operationMap_comp_degreesIso (f : ∀ i, K i ⟶ L i) :
    operationMap (isSlotAdditive_iff.2 ‹_›) f (fun i => degrees (K i)) (fun i => degrees (L i))
        (fun _ => isZero_of_notMem_degrees) (fun _ => isZero_of_notMem_degrees) ≫
      (degreesIso F L).hom = (degreesIso F K).hom ≫ F.tensorMap f := by
  refine HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun x z => ?_
  obtain ⟨y, rfl⟩ := (choiceEquiv (F := F) L r).surjective z
  refine (comp_degreeIso_hom_apply _ x y).trans
    (Eq.trans ?_ (degreeIso_hom_comp_apply _ x _).symm)
  refine congrArg F.map (funext fun i => ?_)
  exact congrFun (congrFun (homFamily_eq_degreeMatrix (f i) _ _) _) _

section Kom

variable {Ω Ω' : ∀ i, Kom (Mat_ (C i))} [∀ i, Finite (Σ s, ((Ω i).obj.X s).ι)]
  [∀ i, Finite (Σ s, ((Ω' i).obj.X s).ι)]

variable (F Ω) in
/-- Summands in degrees in which a complex is zero may be left out. -/
def nonzeroIso : (complexOperation F Ω).obj ≅
    operationComplex F (fun i => (Ω i).obj) fun i => degrees (Ω i).obj :=
  operationComplexIso (isSlotAdditive_iff.2 ‹_›) (fun i => (Ω i).obj)
    (fun i => nonzeroDegrees (Ω i)) (fun i => degrees (Ω i).obj)
    (fun i => isZero_of_notMem_nonzeroDegrees (Ω i)) fun _ => isZero_of_notMem_degrees

theorem complexOperationMap_comp_nonzeroIso (f : ∀ i, Ω i ⟶ Ω' i) :
    (complexOperationMap (isSlotAdditive_iff.2 ‹F.IsMultiadditive›) f).hom ≫
        (nonzeroIso F Ω').hom =
      (nonzeroIso F Ω).hom ≫ operationMap (isSlotAdditive_iff.2 ‹_›) (fun i => (f i).hom)
        (fun i => degrees (Ω i).obj) (fun i => degrees (Ω' i).obj)
        (fun _ => isZero_of_notMem_degrees) fun _ => isZero_of_notMem_degrees := by
  have hF : IsSlotAdditive F := isSlotAdditive_iff.2 ‹_›
  refine (operationMap_comp hF (fun i => (f i).hom) (fun i => 𝟙 (Ω' i).obj)
    (fun i => nonzeroDegrees (Ω i)) (fun i => nonzeroDegrees (Ω' i)) (fun i => degrees (Ω' i).obj)
    (fun i => isZero_of_notMem_nonzeroDegrees (Ω i))
    (fun i => isZero_of_notMem_nonzeroDegrees (Ω' i)) fun _ => isZero_of_notMem_degrees).trans
    (Eq.trans ?_ (operationMap_comp hF (fun i => 𝟙 (Ω i).obj) (fun i => (f i).hom)
      (fun i => nonzeroDegrees (Ω i)) (fun i => degrees (Ω i).obj) (fun i => degrees (Ω' i).obj)
      (fun i => isZero_of_notMem_nonzeroDegrees (Ω i)) (fun _ => isZero_of_notMem_degrees)
      fun _ => isZero_of_notMem_degrees).symm)
  simp only [Category.comp_id, Category.id_comp]

variable (F Ω) in
/-- **Tensor products of complexes along a functor of several variables**: for complexes of formal
direct sums with finitely many summands, the complex `BarNatan.complexOperation` is isomorphic to
`CategoryTheory.Functor.tensorComplex`. -/
def tensorIso : (complexOperation F Ω).obj ≅ F.tensorComplex fun i => (Ω i).obj :=
  nonzeroIso F Ω ≪≫ degreesIso F fun i => (Ω i).obj

/-- The isomorphism of the two tensor products of complexes carries the chain map
`BarNatan.complexOperationMap` to the chain map `CategoryTheory.Functor.tensorMap`. -/
theorem tensorIso_natural (f : ∀ i, Ω i ⟶ Ω' i) :
    (complexOperationMap (isSlotAdditive_iff.2 ‹F.IsMultiadditive›) f).hom ≫ (tensorIso F Ω').hom =
      (tensorIso F Ω).hom ≫ F.tensorMap fun i => (f i).hom := by
  rw [tensorIso, tensorIso, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    ← operationMap_comp_degreesIso, ← Category.assoc, complexOperationMap_comp_nonzeroIso,
    Category.assoc]

end Kom

end Published.Links.ComplexOperation
