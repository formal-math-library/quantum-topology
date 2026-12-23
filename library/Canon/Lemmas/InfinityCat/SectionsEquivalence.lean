import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.IntegralTransform.BaseChange.Product
import Canon.Lemmas.InfinityCat.FamiliesInvertible

/-!
# Restriction of coCartesian sections along a homotopy equivalence over the base

Let `q : X ⟶ S` be a coCartesian fibration over a quasicategory and `g : Q ⊗ Z ⟶ S`.  Let
`j : P ⟶ Q` and `k : Q ⟶ P` come with homotopies from the identities to `j ≫ k` and `k ≫ j`, and let `g`
take these to homotopies with a common left inverse `E`.  Then restriction of coCartesian sections
along `j` is an equivalence: a section `s` over `P` goes to the transport of `k ≫ s` along `E`, and
the composites with restriction differ from the identities by composites of coCartesian homotopies
over constant ones, which are invertible.  This applies to shifting a cosimplicial object by one
step, which has an extra degeneracy.

## Main results

* `InfinityCat.areNaturallyEquivalent_coCartesianSections`: homotopies of families give
  equivalences of maps to coCartesian sections.
* `InfinityCat.isEquivalence_coCartesianSectionsRestrict`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open TwoCells (timesHomotopy lift_const_timesHomotopy)

section Transport

variable {X S K : SSet.{u}} {q : X ⟶ S}

/-- Transport along a homotopy written as a map out of `K ⊗ Δ[1]`. -/
theorem IsCoCartesianFibration.exists_transport_cylinder (hq : IsCoCartesianFibration q)
    (a : K ⟶ X) (H : K ⊗ Δ[1] ⟶ S) (hH : ι₀ ≫ H = a ≫ q) :
    ∃ h : K ⊗ Δ[1] ⟶ X, h ≫ q = H ∧ ι₀ ≫ h = a ∧ ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) := by
  obtain ⟨l, hl, hl₀, hle⟩ := hq.exists_transport_homotopy a ((β_ _ _).hom ≫ H) (by
    rw [← hH, ← Category.assoc]
    congr 1)
  refine ⟨(β_ _ _).hom ≫ l, ?_, ?_, fun k => ?_⟩
  · rw [Category.assoc, hl, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  · rw [← hl₀, ← Category.assoc]
    congr 1
  · refine cast (congrArg (IsCoCartesianEdge q) (congrArg SSet.yonedaEquiv ?_)) (hle k)
    rw [← Category.assoc]
    congr 1

end Transport

variable {P Q S X Y Z : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

omit [Quasicategory S] in
/-- The family of a map to coCartesian sections. -/
noncomputable abbrev familyOf {g : P ⊗ Z ⟶ S}
    (f : Y ⟶ (coCartesianSections q g : SSet.{u})) : P ⊗ Y ⟶ X :=
  MonoidalClosed.uncurry (f ≫ (coCartesianSections q g).ι ≫ fst _ _)

/-- An invertible homotopy between the families of two maps to coCartesian sections, over the
constant homotopy, gives an invertible homotopy between the maps over the constant one. -/
theorem exists_invertibleTransformation_coCartesianSections [InnerFibration q] [Quasicategory Z]
    {g : P ⊗ Z ⟶ S} {f f' : Y ⟶ (coCartesianSections q g : SSet.{u})}
    (hf : f ≫ coCartesianSectionsProj q g = f' ≫ coCartesianSectionsProj q g)
    (c : (P ⊗ Y) ⊗ Δ[1] ⟶ X) (c₀ : ι₀ ≫ c = familyOf f) (c₁ : ι₁ ≫ c = familyOf f')
    (cq : c ≫ q = fst _ _ ≫ P ◁ (f ≫ coCartesianSectionsProj q g) ≫ g)
    (hc : IsInvertibleTransformation c) :
    ∃ h : Y ⊗ Δ[1] ⟶ (coCartesianSections q g : SSet.{u}), ι₀ ≫ h = f ∧ ι₁ ≫ h = f' ∧
      h ≫ coCartesianSectionsProj q g = fst _ _ ≫ f ≫ coCartesianSectionsProj q g ∧
      IsInvertibleTransformation h := by
  have : Quasicategory X := quasicategory_of_innerFibration q
  let z : Y ⊗ Δ[1] ⟶ Z := fst _ _ ≫ f ≫ coCartesianSectionsProj q g
  let l : P ⊗ (Y ⊗ Δ[1]) ⟶ X := (α_ _ _ _).inv ≫ c
  obtain ⟨h, hh, hz⟩ := exists_hom_coCartesianFamilies (q := q) (g := g) l z (by
    rw [Category.assoc, cq]
    ext d x
    rfl) (by
    rintro e ⟨y, v⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have he : ∀ (f : Y ⟶ (coCartesianSections q g : SSet.{u})) (φ : P ⊗ Y ⟶ X),
        φ = familyOf f → IsCoCartesianEdge q (φ.app _ (e, Y.σ 0 y)) := fun f φ hφ =>
      hφ ▸ isCoCartesianEdge_uncurry_coCartesianFamilies f e y
    fin_cases i
    · refine cast (congrArg (IsCoCartesianEdge q) ?_) (he f _ c₀)
      exact congrArg (c.app _) (Prod.ext rfl
        (const_app_one (A := P ⊗ Y) (K := Δ[1]) (stdSimplex.obj₀Equiv.symm 0)
          (e, Y.σ 0 y)))
    · refine cast (congrArg (IsCoCartesianEdge q) ?_) (he f' _ c₁)
      exact congrArg (c.app _) (Prod.ext rfl
        (const_app_one (A := P ⊗ Y) (K := Δ[1]) (stdSimplex.obj₀Equiv.symm 1)
          (e, Y.σ 0 y))))
  have hend : ∀ (v : (Δ[1] : SSet.{u}) _⦋0⦌) (f₁ : Y ⟶ (coCartesianSections q g : SSet.{u})),
      lift (𝟙 _) (SSet.const v) ≫ c = familyOf f₁ →
      f₁ ≫ coCartesianSectionsProj q g = f ≫ coCartesianSectionsProj q g →
      lift (𝟙 Y) (SSet.const v) ≫ h = f₁ := fun v f₁ hv hp => by
    refine coCartesianFamilies_hom_ext ?_ ?_
    · rw [Category.assoc, MonoidalClosed.uncurry_natural_left]
      refine (congrArg (P ◁ lift (𝟙 Y) (SSet.const v) ≫ ·) hh).trans (Eq.trans ?_ hv)
      ext d x
      rfl
    · rw [Category.assoc]
      refine (congrArg (lift (𝟙 Y) (SSet.const v) ≫ ·) hz).trans (Eq.trans ?_ hp.symm)
      rw [lift_fst_assoc, Category.id_comp]
  refine ⟨h, hend _ f c₀ rfl, hend _ f' c₁ hf.symm, hz, fun y => ?_⟩
  let ε : Edge _ _ := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ h))
  have hinv : (coCartesianSections q g : SSet.{u}).IsInvertibleEdge ε.edge := by
    refine isInvertibleEdge_coCartesianFamilies_of_forall ε
      (z := (f ≫ coCartesianSectionsProj q g).app _ y) ?_ fun x => ?_
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hz _)
        ((lift (SSet.const y) (𝟙 Δ[1])).app _ (SSet.yonedaEquiv (𝟙 Δ[1])))).trans ?_
      refine (congrArg ((f ≫ coCartesianSectionsProj q g).app _) ?_).trans
        (σ_naturality_apply _ 0 y)
      exact const_app_one (A := Δ[1]) y (SSet.yonedaEquiv (𝟙 Δ[1]))
    · obtain ⟨I⟩ := (hc (x, y)).nonempty_invStruct
      refine cast (congrArg X.IsInvertibleEdge ?_) (⟨I.ofEq rfl⟩ : X.IsInvertibleEdge _)
      let eh : (Y ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
        (lift (SSet.const y) (𝟙 Δ[1])).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))
      have e₁ : (MonoidalClosed.uncurry (h ≫ (coCartesianSections q g).ι ≫ fst _ _)).app _
          (P.σ 0 x, eh) = (lift (SSet.const x) (𝟙 _) ≫ MonoidalClosed.uncurry
              ((coCartesianSections q g).ι ≫ fst _ _)).app _ ε.edge := by
        rw [MonoidalClosed.uncurry_natural_left]
        exact congrArg ((MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)).app _)
          (Prod.ext (const_app_one (A := (coCartesianSections q g : SSet.{u})) (K := P)
            x ε.edge).symm rfl)
      refine Eq.trans ?_ e₁
      rw [hh]
      exact congrArg (c.app _) (Prod.ext (Prod.ext
        (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => P.map r.op x)
          (Subsingleton.elim _ _)) rfl) rfl)
  obtain ⟨I⟩ := hinv
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- An invertible homotopy between the families of two maps to coCartesian sections, over the
constant homotopy, makes the maps naturally equivalent. -/
theorem areNaturallyEquivalent_coCartesianSections [InnerFibration q] [Quasicategory Z]
    {g : P ⊗ Z ⟶ S} {f f' : Y ⟶ (coCartesianSections q g : SSet.{u})}
    (hf : f ≫ coCartesianSectionsProj q g = f' ≫ coCartesianSectionsProj q g)
    (c : (P ⊗ Y) ⊗ Δ[1] ⟶ X) (c₀ : ι₀ ≫ c = familyOf f) (c₁ : ι₁ ≫ c = familyOf f')
    (cq : c ≫ q = fst _ _ ≫ P ◁ (f ≫ coCartesianSectionsProj q g) ≫ g)
    (hc : IsInvertibleTransformation c) : AreNaturallyEquivalent f f' :=
  let ⟨h, h₀, h₁, _, hh⟩ :=
    exists_invertibleTransformation_coCartesianSections hf c c₀ c₁ cq hc
  ⟨h, h₀, h₁, hh⟩

omit [Quasicategory S] in
/-- The family of the composite with a map to coCartesian sections. -/
theorem familyOf_comp {g : P ⊗ Z ⟶ S} {Y' : SSet.{u}} (u : Y' ⟶ Y)
    (f : Y ⟶ (coCartesianSections q g : SSet.{u})) :
    familyOf (u ≫ f) = P ◁ u ≫ familyOf f := by
  rw [familyOf, Category.assoc, MonoidalClosed.uncurry_natural_left]

omit [Quasicategory S] in
/-- The family of the restriction of coCartesian sections along `j`. -/
theorem familyOf_coCartesianSectionsRestrict (g : Q ⊗ Z ⟶ S) (j : P ⟶ Q) :
    familyOf (coCartesianSectionsRestrict q g j) =
      j ▷ (coCartesianSections q g : SSet.{u}) ≫ familyOf (𝟙 _) := by
  have e : coCartesianSectionsRestrict q g j ≫
      (coCartesianSections q (j ▷ Z ≫ g)).ι ≫ fst _ _ =
      (𝟙 _ ≫ (coCartesianSections q g).ι ≫ fst _ _) ≫ (MonoidalClosed.pre j).app X := by
    rw [Category.id_comp, ← Category.assoc, Category.assoc _ (fst _ _), ← whiskerRight_fst,
      ← Category.assoc]
    rfl
  exact (congrArg MonoidalClosed.uncurry e).trans (MonoidalClosed.uncurry_pre_app _ _ j)

omit [Quasicategory S] in
/-- Moving the index of a family with coCartesian edges along a homotopy gives a homotopy with
coCartesian components. -/
theorem isCoCartesianEdge_component_timesHomotopy {A B Y' : SSet.{u}} (f : A ⊗ B ⟶ X)
    (W : Y' ⊗ Δ[1] ⟶ A)
    (hf : ∀ (e : A _⦋1⦌) (b : B _⦋0⦌), IsCoCartesianEdge q (f.app _ (e, B.σ 0 b)))
    (x : (Y' ⊗ B : SSet.{u}) _⦋0⦌) : IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ timesHomotopy W B ≫ f)) := by
  refine cast (congrArg (IsCoCartesianEdge q) ?_)
    (hf (SSet.yonedaEquiv (lift (SSet.const x.1) (𝟙 Δ[1]) ≫ W)) x.2)
  refine congrArg (f.app _) (Prod.ext rfl ?_)
  exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => B.map r.op x.2) (Subsingleton.elim _ _)

omit [Quasicategory S] in
/-- A homotopy with coCartesian components keeps them along a map of its parameters. -/
theorem isCoCartesianEdge_component_whiskerRight {A B : SSet.{u}} (f : A ⟶ B)
    {h : B ⊗ Δ[1] ⟶ X}
    (hh : ∀ y : B _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ h)))
    (x : A _⦋0⦌) :
    IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ f ▷ Δ[1] ≫ h)) := by
  rw [lift_whiskerRight_assoc, const_comp]
  exact hh _

/-- The transport of the sections over `k`, along a homotopy of families from `k` followed by
`j` to the identity, is a map of coCartesian sections over `g`. -/
theorem exists_transport_coCartesianSections (hq : IsCoCartesianFibration q) [Quasicategory Z]
    (g : Q ⊗ Z ⟶ S) (j : P ⟶ Q) (k : Q ⟶ P) (E : (Q ⊗ Z) ⊗ Δ[1] ⟶ S)
    (E₀ : ι₀ ≫ E = k ▷ Z ≫ j ▷ Z ≫ g) (E₁ : ι₁ ≫ E = g) :
    ∃ (L : (coCartesianSections q (j ▷ Z ≫ g) : SSet.{u}) ⟶ coCartesianSections q g)
      (h : (Q ⊗ (coCartesianSections q (j ▷ Z ≫ g) : SSet.{u})) ⊗ Δ[1] ⟶ X),
      L ≫ coCartesianSectionsProj q g = coCartesianSectionsProj q (j ▷ Z ≫ g) ∧
      familyOf L = ι₁ ≫ h ∧
      h ≫ q = (Q ◁ coCartesianSectionsProj q (j ▷ Z ≫ g)) ▷ Δ[1] ≫ E ∧
      ι₀ ≫ h = k ▷ _ ≫ familyOf (𝟙 _) ∧
      ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)) := by
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  let Δ' : SSet.{u} := coCartesianSections q (j ▷ Z ≫ g)
  let u : P ⊗ Δ' ⟶ X := familyOf (𝟙 Δ')
  let v : Δ' ⟶ Z := coCartesianSectionsProj q (j ▷ Z ≫ g)
  have hu : u ≫ q = P ◁ v ≫ j ▷ Z ≫ g := by
    refine (uncurry_coCartesianFamilies_comp (𝟙 Δ')).trans ?_
    rw [Category.id_comp]
  obtain ⟨h, hhq, hh₀, hhe⟩ := hq.exists_transport_cylinder (k ▷ Δ' ≫ u)
    ((Q ◁ v) ▷ Δ[1] ≫ E) (by
      rw [Category.assoc, hu, ← whisker_exchange_assoc, ← E₀]
      ext d x
      rfl)
  obtain ⟨L, hL, hLv⟩ := exists_hom_coCartesianFamilies (q := q) (g := g) (ι₁ ≫ h) v
    (by
      rw [Category.assoc, hhq]
      refine Eq.trans ?_ (congrArg (Q ◁ v ≫ ·) E₁)
      ext d x
      rfl)
    fun e y => isCoCartesianEdge_app_end hq.1 h (e, Δ'.σ 0 y) (by
      rw [hh₀]
      exact isCoCartesianEdge_uncurry_coCartesianFamilies (𝟙 Δ') (k.app _ e) y) hhe
  exact ⟨L, h, hLv, hL, hhq, hh₀, hhe⟩

/-- If a homotopy `W` from the identity to `j` followed by `k` composes with the homotopy of the
transport to a constant one, restricting the transported sections gives them back. -/
theorem areNaturallyEquivalent_comp_coCartesianSectionsRestrict (hq : IsCoCartesianFibration q)
    [Quasicategory Z] (g : Q ⊗ Z ⟶ S) (j : P ⟶ Q) (k : Q ⟶ P) (W : P ⊗ Δ[1] ⟶ P)
    (W₀ : ι₀ ≫ W = 𝟙 _) (W₁ : ι₁ ≫ W = j ≫ k) (E : (Q ⊗ Z) ⊗ Δ[1] ⟶ S)
    (π : (P ⊗ Z) ⊗ Δ[2] ⟶ S)
    (π₂ : _ ◁ stdSimplex.δ 2 ≫ π = timesHomotopy W Z ≫ j ▷ Z ≫ g)
    (π₀ : _ ◁ stdSimplex.δ 0 ≫ π = (j ▷ Z) ▷ Δ[1] ≫ E)
    (π₁ : _ ◁ stdSimplex.δ 1 ≫ π = fst _ _ ≫ j ▷ Z ≫ g)
    {L : (coCartesianSections q (j ▷ Z ≫ g) : SSet.{u}) ⟶ coCartesianSections q g}
    {h : (Q ⊗ (coCartesianSections q (j ▷ Z ≫ g) : SSet.{u})) ⊗ Δ[1] ⟶ X}
    (hLv : L ≫ coCartesianSectionsProj q g = coCartesianSectionsProj q (j ▷ Z ≫ g))
    (hL : familyOf L = ι₁ ≫ h)
    (hhq : h ≫ q = (Q ◁ coCartesianSectionsProj q (j ▷ Z ≫ g)) ▷ Δ[1] ≫ E)
    (hh₀ : ι₀ ≫ h = k ▷ _ ≫ familyOf (𝟙 _))
    (hhe : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h))) :
    AreNaturallyEquivalent (L ≫ coCartesianSectionsRestrict q g j) (𝟙 _) := by
  have := hq.1
  let Δ' : SSet.{u} := coCartesianSections q (j ▷ Z ≫ g)
  let R : (coCartesianSections q g : SSet.{u}) ⟶ Δ' := coCartesianSectionsRestrict q g j
  let u : P ⊗ Δ' ⟶ X := familyOf (𝟙 Δ')
  let v : Δ' ⟶ Z := coCartesianSectionsProj q (j ▷ Z ≫ g)
  have : Quasicategory Δ' := quasicategory_coCartesianSections_of_innerFibration q _
  have hu : u ≫ q = P ◁ v ≫ j ▷ Z ≫ g := by
    refine (uncurry_coCartesianFamilies_comp (𝟙 Δ')).trans ?_
    rw [Category.id_comp]
  refine AreNaturallyEquivalent.symm ?_
  obtain ⟨c, c₀, c₁, cq, hc⟩ := exists_invertible_composite
    (G := P ◁ v ≫ j ▷ Z ≫ g) hq.1 (timesHomotopy W Δ' ≫ u) ((j ▷ Δ') ▷ Δ[1] ≫ h)
    (by
      have : ι₀ ≫ (j ▷ Δ') ▷ Δ[1] ≫ h = j ▷ Δ' ≫ ι₀ ≫ h := by
        ext d x; rfl
      rw [this, hh₀, ← comp_whiskerRight_assoc, ← W₁]
      ext d x
      rfl)
    ((P ◁ v) ▷ Δ[2] ≫ π)
    (by
      rw [whisker_exchange_assoc, π₂, Category.assoc, hu]
      ext d x
      rfl)
    (by
      rw [whisker_exchange_assoc, π₀, Category.assoc, hhq, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, whisker_exchange])
    (by rw [whisker_exchange_assoc, π₁, whiskerRight_fst_assoc])
    (isCoCartesianEdge_component_timesHomotopy u W
      (isCoCartesianEdge_uncurry_coCartesianFamilies (𝟙 Δ')))
    (isCoCartesianEdge_component_whiskerRight (j ▷ Δ') hhe)
  refine areNaturallyEquivalent_coCartesianSections ?_ c ?_ ?_ (cq.trans (by
    rw [Category.id_comp])) hc
  · rw [Category.id_comp, Category.assoc, coCartesianSectionsRestrict_proj]
    exact hLv.symm
  · refine c₀.trans (Eq.trans ?_ (Category.id_comp u))
    rw [← Category.assoc]
    congr 1
    refine Eq.trans ?_ ((congrArg (· ▷ Δ') W₀).trans (MonoidalCategory.id_whiskerRight _ _))
    exact lift_const_timesHomotopy _ _ _
  · refine c₁.trans ?_
    rw [familyOf_comp, familyOf_coCartesianSectionsRestrict, whisker_exchange_assoc,
      ← familyOf_comp, Category.comp_id, hL]
    ext d x
    rfl

/-- **Restriction of coCartesian sections along a homotopy equivalence over the base.** -/
theorem isEquivalence_coCartesianSectionsRestrict (hq : IsCoCartesianFibration q)
    [Quasicategory Z] (g : Q ⊗ Z ⟶ S) (j : P ⟶ Q)
    (k : Q ⟶ P) (W : P ⊗ Δ[1] ⟶ P) (W₀ : ι₀ ≫ W = 𝟙 _)
    (W₁ : ι₁ ≫ W = j ≫ k) (W' : Q ⊗ Δ[1] ⟶ Q) (W₀' : ι₀ ≫ W' = 𝟙 _)
    (W₁' : ι₁ ≫ W' = k ≫ j) (E : (Q ⊗ Z) ⊗ Δ[1] ⟶ S)
    (E₀ : ι₀ ≫ E = k ▷ Z ≫ j ▷ Z ≫ g) (E₁ : ι₁ ≫ E = g)
    (π : (P ⊗ Z) ⊗ Δ[2] ⟶ S)
    (π₂ : _ ◁ stdSimplex.δ 2 ≫ π = timesHomotopy W Z ≫ j ▷ Z ≫ g)
    (π₀ : _ ◁ stdSimplex.δ 0 ≫ π = (j ▷ Z) ▷ Δ[1] ≫ E)
    (π₁ : _ ◁ stdSimplex.δ 1 ≫ π = fst _ _ ≫ j ▷ Z ≫ g)
    (π' : (Q ⊗ Z) ⊗ Δ[2] ⟶ S)
    (π₂' : _ ◁ stdSimplex.δ 2 ≫ π' = timesHomotopy W' Z ≫ g)
    (π₀' : _ ◁ stdSimplex.δ 0 ≫ π' = E)
    (π₁' : _ ◁ stdSimplex.δ 1 ≫ π' = fst _ _ ≫ g) :
    IsEquivalence (coCartesianSectionsRestrict q g j) := by
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  let Γ : SSet.{u} := coCartesianSections q g
  let Δ' : SSet.{u} := coCartesianSections q (j ▷ Z ≫ g)
  have : Quasicategory Γ := quasicategory_coCartesianSections_of_innerFibration q g
  have : Quasicategory Δ' := quasicategory_coCartesianSections_of_innerFibration q _
  let R : Γ ⟶ Δ' := coCartesianSectionsRestrict q g j
  let v' : Γ ⟶ Z := coCartesianSectionsProj q g
  let w : Q ⊗ Γ ⟶ X := familyOf (𝟙 Γ)
  have hw : w ≫ q = Q ◁ v' ≫ g := by
    refine (uncurry_coCartesianFamilies_comp (𝟙 Γ)).trans ?_
    rw [Category.id_comp]
  obtain ⟨L, h, hLv, hL, hhq, hh₀, hhe⟩ := exists_transport_coCartesianSections hq g j k E E₀ E₁
  have hR : R ≫ coCartesianSectionsProj q (j ▷ Z ≫ g) = v' := coCartesianSectionsRestrict_proj q g j
  refine ⟨‹_›, ‹_›, L, ?_, areNaturallyEquivalent_comp_coCartesianSectionsRestrict hq g j k W W₀
    W₁ E π π₂ π₀ π₁ hLv hL hhq hh₀ hhe⟩
  obtain ⟨c, c₀, c₁, cq, hc⟩ := exists_invertible_composite (G := Q ◁ v' ≫ g) hq.1
    (timesHomotopy W' Γ ≫ w) ((Q ◁ R) ▷ Δ[1] ≫ h)
    (by
      have : ι₀ ≫ (Q ◁ R) ▷ Δ[1] ≫ h = Q ◁ R ≫ ι₀ ≫ h := by
        ext d x; rfl
      rw [this, hh₀, whisker_exchange_assoc, ← familyOf_comp, Category.comp_id,
        familyOf_coCartesianSectionsRestrict, ← comp_whiskerRight_assoc, ← W₁']
      ext d x
      rfl)
    ((Q ◁ v') ▷ Δ[2] ≫ π')
    (by
      rw [whisker_exchange_assoc, π₂', Category.assoc, hw]
      ext d x
      rfl)
    (by
      rw [whisker_exchange_assoc, π₀', Category.assoc, hhq, ← comp_whiskerRight_assoc,
        ← MonoidalCategory.whiskerLeft_comp, hR])
    (by rw [whisker_exchange_assoc, π₁', whiskerRight_fst_assoc])
    (isCoCartesianEdge_component_timesHomotopy w W'
      (isCoCartesianEdge_uncurry_coCartesianFamilies (𝟙 Γ)))
    (isCoCartesianEdge_component_whiskerRight (Q ◁ R) hhe)
  refine areNaturallyEquivalent_coCartesianSections ?_ c ?_ ?_ (cq.trans (by
    rw [Category.id_comp])) hc
  · rw [Category.id_comp, Category.assoc]
    exact (hR.symm.trans (congrArg (R ≫ ·) hLv.symm))
  · refine c₀.trans (Eq.trans ?_ (Category.id_comp w))
    rw [← Category.assoc]
    congr 1
    refine Eq.trans ?_ ((congrArg (· ▷ Γ) W₀').trans (MonoidalCategory.id_whiskerRight _ _))
    exact lift_const_timesHomotopy _ _ _
  · refine c₁.trans ?_
    rw [familyOf_comp, hL]
    ext d x
    rfl

end InfinityCat
