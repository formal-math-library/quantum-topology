import Canon.Lemmas.InfinityCat.DerivedCategory.FilteredHomology.CoconeFiltration
import Canon.Lemmas.InfinityCat.DerivedCategory.FilteredHomology.ConeExact
import Canon.Lemmas.InfinityCat.DerivedCategory.FilteredHomology.SingleTarget
import Canon.Lemmas.InfinityCat.DerivedCategory.HomotopyCategory

/-!
# Homology of a universal apex on a shape with finite cones

A diagram of chain complexes in the differential graded nerve gives for every degree a
coefficient system on its shape: the homology at the first vertex.  With values in an injective
object its normalised complex is the complex of columns of the morphisms out of a universal apex
into that object placed in one degree.  So on a shape with cones on finite simplicial subsets the
apex has no homology in a degree in which no vertex has any.

## Main definitions and results

* `InfinityCat.FilteredHomology.elementsFunctor`: the functor on simplices of a map to a nerve.
* `InfinityCat.FilteredHomology.homologySystem`: the coefficient system.
* `InfinityCat.FilteredHomology.isZero_homology_of_isUniversal`: the vanishing.
* `InfinityCat.FilteredHomology.isZero_homology_of_isUniversal_of_le`: on any shape, the bound from
  below on homology.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet CochainComplex.HomComplex

noncomputable section

namespace InfinityCat.FilteredHomology

open EnrichedDGCategory DGNerve

section Elements

variable {S : SSet.{max u v}} {D : Type u} [Category.{v} D] (π : S ⟶ nerve D)

/-- The functor on simplices given by a map to a nerve: the value at the first vertex. -/
def elementsFunctor : S.Elements ⥤ D where
  obj x := (π.app x.1 x.2).obj 0
  map {x y} f := (π.app x.1 x.2).map (homOfLE (Fin.zero_le (f.1.unop.toOrderHom 0))) ≫
    eqToHom (congrArg (fun F : ComposableArrows D y.1.unop.len => F.obj 0)
      ((NatTrans.naturality_apply π f.1 x.2).symm.trans (congrArg (π.app y.1) f.2)))
  map_id x := by
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  map_comp {x y z} f g := by
    have key : ∀ (G : ComposableArrows D y.1.unop.len) (h : G = π.app y.1 y.2),
        G.map (homOfLE (Fin.zero_le (g.1.unop.toOrderHom 0))) ≫
          eqToHom (congrArg (fun F : ComposableArrows D y.1.unop.len =>
            F.obj (g.1.unop.toOrderHom 0)) h) =
        eqToHom (congrArg (fun F : ComposableArrows D y.1.unop.len => F.obj 0) h) ≫
          (π.app y.1 y.2).map (homOfLE (Fin.zero_le (g.1.unop.toOrderHom 0))) := by
      rintro _ rfl
      simp
    have hy : (nerve D).map f.1 (π.app x.1 x.2) = π.app y.1 y.2 :=
      (NatTrans.naturality_apply π f.1 x.2).symm.trans (congrArg (π.app y.1) f.2)
    rw [Category.assoc]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) ((reassoc_of% (key _ hy)) _))
    erw [eqToHom_trans, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
    rfl

/-- A map keeping the first vertex acts invertibly. -/
theorem invertsInitial_elementsFunctor {B : Type*} [Category B] (F : D ⥤ B) :
    InvertsInitial (elementsFunctor π ⋙ F) := fun x y f hf => by
  have key : ∀ (j : Fin (x.1.unop.len + 1)) (_ : j = 0) (Z : D)
      (e : (π.app x.1 x.2).obj j = Z),
      IsIso (F.map ((π.app x.1 x.2).map (homOfLE (Fin.zero_le j)) ≫ eqToHom e)) := by
    rintro _ rfl _ rfl
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact inferInstanceAs (IsIso (F.map (eqToHom rfl)))
  exact key _ hf _ _

end Elements

variable {A : Type u} [Category.{v} A] [Abelian A] {K : SSet.{max u v}}
  {q : K ⟶ dgNerve ℤ (ChainComplex A ℤ)} {T : ChainComplex A ℤ} (c : TopCocone q T)

/-- The diagram of a cocone in the homotopy category, read inside the cocone. -/
def baseDiagram : K ⟶ nerve (EnrichedDGCategory.HomotopyCategory ℤ (ChainComplex A ℤ)) where
  app X := ↾fun κ => (dgNerveToHomotopyCategory ℤ (ChainComplex A ℤ)).app X
    ((c.simplex (a := X.unop.len) κ).map Fin.castSuccOrderEmb.toOrderHom)
  naturality X Y f := ConcreteCategory.hom_ext _ _ fun κ => by
    show (dgNerveToHomotopyCategory ℤ (ChainComplex A ℤ)).app Y
        ((c.simplex (a := Y.unop.len) (K.map f κ)).map Fin.castSuccOrderEmb.toOrderHom) =
      (nerve _).map f ((dgNerveToHomotopyCategory ℤ (ChainComplex A ℤ)).app X
        ((c.simplex (a := X.unop.len) κ).map Fin.castSuccOrderEmb.toOrderHom))
    refine (congrArg _ (c.map_castSucc (a := Y.unop.len) (K.map f κ))).trans ?_
    rw [NatTrans.naturality_apply q f κ]
    exact (congrArg _ (congrArg _ (c.map_castSucc (a := X.unop.len) κ).symm)).trans
      (NatTrans.naturality_apply (dgNerveToHomotopyCategory ℤ (ChainComplex A ℤ)) f _)

variable (A) in
/-- Cohomology in one degree of the reindexed complex, on homotopy classes of cycles of degree
`0`. -/
def homologyAt (i : ℤ) : EnrichedDGCategory.HomotopyCategory ℤ (ChainComplex A ℤ) ⥤ A :=
  CategoryTheory.Quotient.lift _
    (DerivedHo.cyclesToCochain A ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i)
    fun M N f g ⟨z, hz⟩ => by
      refine Homotopy.homologyMap_eq ((Cochain.equivHomotopy _ _).symm ⟨z, ?_⟩) i
      erw [Cocycle.cochain_ofHom_homOf_eq_coe, Cocycle.cochain_ofHom_homOf_eq_coe]
      exact sub_eq_iff_eq_add.1 hz.symm

/-- The coefficient system of the cohomology in one degree of the first vertex. -/
def homologySystem (i : ℤ) : K.Elements ⥤ A :=
  elementsFunctor (baseDiagram c) ⋙ homologyAt A i

/-- The coefficient system inverts the maps keeping the first vertex. -/
theorem invertsInitial_homologySystem (i : ℤ) : InvertsInitial (homologySystem c i) :=
  invertsInitial_elementsFunctor _ _

/-- Classes of morphisms out of equal objects. -/
theorem isClass_castDom {U U' V : ChainComplex A ℤ} (h : U = U') {p i j : ℤ} {hi : i + -p = j}
    {z : (EnrichedDGCategory.hom (k := ℤ) U V).X p}
    {cl : (reindexUp A U).homology i ⟶ (reindexUp A V).X j} (hz : IsClass (p := -p) z hi cl) :
    IsClass (p := -p) (castDom (k := ℤ) h z) hi
      (eqToHom (congrArg (fun W => (reindexUp A W).homology i) h.symm) ≫ cl) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  exact hz

variable {a : ℕ} {V : ChainComplex A ℤ} {p i j : ℤ} (hi : i + -p = j)

/-- A face omitting a vertex other than the first acts by the identification of first vertices. -/
theorem homologySystem_map_succ (κ : K _⦋a + 1⦌) (t : Fin (a + 1)) :
    (homologySystem c i).map (CategoryOfElements.homMk (K.elementsMk (op ⦋a + 1⦌) κ)
        (K.elementsMk (op ⦋a⦌) (K.δ t.succ κ)) (SimplexCategory.δ t.succ).op rfl) =
      eqToHom (congrArg (fun W => (reindexUp A W).homology i)
        (c.obj_face_succ κ t).symm) := by
  have key : ∀ (w : Fin (a + 1 + 1)) (_ : w = 0),
      ∃ h, ((baseDiagram c).app (op ⦋a + 1⦌) κ).map (homOfLE (Fin.zero_le w)) = eqToHom h := by
    rintro _ rfl
    exact ⟨rfl, CategoryTheory.Functor.map_id _ _⟩
  obtain ⟨h, hh⟩ := key _ (Fin.succ_succAbove_zero t)
  show (homologyAt A i).map
    (_ ≫ eqToHom _) = _
  erw [hh, eqToHom_trans, eqToHom_map]
  rfl

/-- The face omitting the first vertex acts by the edge to the second one. -/
theorem homologySystem_map_zero (κ : K _⦋a + 1⦌) :
    ∃ φ : reindexUp A ((c.simplex κ).obj 0) ⟶ reindexUp A ((c.simplex κ).obj (midChain (a + 1) 0)),
      (Cochain.ofHom φ : Cochain _ _ 0) = c.firstEdge κ ∧
      (homologySystem c i).map (CategoryOfElements.homMk (K.elementsMk (op ⦋a + 1⦌) κ)
        (K.elementsMk (op ⦋a⦌) (K.δ 0 κ)) (SimplexCategory.δ 0).op rfl) =
      HomologicalComplex.homologyMap φ i ≫ eqToHom (congrArg (fun W => (reindexUp A W).homology i)
        (c.obj_face_zero κ).symm) := by
  let e := ((c.simplex κ).map Fin.castSuccOrderEmb.toOrderHom).edgeCycle
    0 ((0 : Fin (a + 1 + 1)).succAbove 0) (Fin.zero_le _)
  refine ⟨(DerivedHo.cyclesToCochain A).map e,
    (Cocycle.cochain_ofHom_homOf_eq_coe _).trans ?_, ?_⟩
  · refine Eq.trans ?_ ((c.simplex κ).rawValue_eq
      ⟨Fin.zero_le _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩).symm
    exact (c.simplex κ).f_zero_congr _ _ _ _ _ _
  · show (homologyAt A i).map
      (_ ≫ eqToHom _) = _
    exact ((homologyAt A i).map_comp _ _).trans (congrArg₂ (· ≫ ·) rfl (eqToHom_map _ _))

variable {c}

/-- The class of an alternating sum over faces is that of the differential of the coefficient
system. -/
theorem isClass_cob (Φ : ∀ l : K _⦋a⦌,
      (EnrichedDGCategory.hom (k := ℤ) ((c.simplex l).obj 0) V).X p)
    (cl : ∀ l : K _⦋a⦌, (reindexUp A ((c.simplex l).obj 0)).homology i ⟶ (reindexUp A V).X j)
    (hcl : ∀ l, IsClass (p := -p) (Φ l) hi (cl l)) (κ : K _⦋a + 1⦌) :
    IsClass (p := -p) (c.cob Φ κ) hi ((a : ℤ).negOnePow • ∑ t : Fin (a + 1 + 1),
      ((t : ℕ) : ℤ).negOnePow • ((homologySystem c i).map (CategoryOfElements.homMk
        (K.elementsMk (op ⦋a + 1⦌) κ) (K.elementsMk (op ⦋a⦌) (K.δ t κ))
        (SimplexCategory.δ t).op rfl) ≫ cl (K.δ t κ))) := by
  obtain ⟨φ, hφ, h0⟩ := homologySystem_map_zero c (i := i) κ
  have h1 : IsClass (p := -p) (comp (k := ℤ) p ((0 : ℕ) : ℤ) p (by simp)
      (castDom (k := ℤ) (c.obj_face_zero κ) (Φ (K.δ 0 κ))) (c.firstEdge κ)) hi
      ((homologySystem c i).map (CategoryOfElements.homMk (K.elementsMk (op ⦋a + 1⦌) κ)
        (K.elementsMk (op ⦋a⦌) (K.δ 0 κ)) (SimplexCategory.δ 0).op rfl) ≫ cl (K.δ 0 κ)) := by
    rw [h0, ← hφ]
    erw [Category.assoc]
    exact (isClass_castDom (c.obj_face_zero κ) (hcl _)).comp_left φ
  rw [Fin.sum_univ_succ, smul_add, Finset.smul_sum]
  simp only [smul_smul, ← Int.negOnePow_add, Fin.val_zero, Fin.val_succ, Nat.cast_zero, add_zero]
  unfold TopCocone.cob
  refine (congrArg (IsClass _ hi) ?_).mp ((IsClass.sum Finset.univ fun (t : Fin (a + 1)) _ =>
    (?_ : IsClass (p := -p) (((a + 1 - (t : ℕ) : ℕ) : ℤ).negOnePow •
        castDom (k := ℤ) (c.obj_face_succ κ t) (Φ (K.δ t.succ κ))) hi
      (((a : ℤ) + ((t : ℕ) + 1 : ℕ)).negOnePow • ((homologySystem c i).map
        (CategoryOfElements.homMk (K.elementsMk (op ⦋a + 1⦌) κ)
          (K.elementsMk (op ⦋a⦌) (K.δ t.succ κ)) (SimplexCategory.δ t.succ).op rfl) ≫
            cl (K.δ t.succ κ))))).sub (h1.units_smul _))
  · rw [sub_eq_add_neg]
    refine (add_comm _ _).trans (congrArg (· + _) ?_)
    rw [← Units.neg_smul, show -((a + 1 : ℕ) : ℤ).negOnePow = (a : ℤ).negOnePow by
      rw [Nat.cast_succ, Int.negOnePow_succ, neg_neg]]
    rfl
  · rw [homologySystem_map_succ]
    rw [show ((a + 1 - (t : ℕ) : ℕ) : ℤ).negOnePow = ((a : ℤ) + ((t : ℕ) + 1 : ℕ)).negOnePow from
      (Int.negOnePow_eq_iff _ _).2 ⟨-((t : ℕ) : ℤ), by omega⟩]
    exact (isClass_castDom (c.obj_face_succ κ t) (hcl _)).units_smul _

variable [∀ X, Limits.HasColimitsOfShape (Discrete (K.obj X)) A]
  [∀ n, Limits.HasColimitsOfShape (Discrete (K.nonDegenerate n)) A]

/-- The sum over the faces of a simplex of the components of a morphism on non-degenerate
summands is its composite with the differential of the normalised complex. -/
theorem sum_map_comp_eq {E : A} (f : nondegSum (homologySystem c i) a ⟶ E)
    (κ : K.nonDegenerate (a + 1)) :
    Sigma.ι (fun x : K.nonDegenerate (a + 1) =>
        (homologySystem c i).obj (K.elementsMk (op ⦋a + 1⦌) x.1)) κ ≫
        nondegD (homologySystem c i) a ≫ f =
      ∑ t : Fin (a + 1 + 1), ((t : ℕ) : ℤ).negOnePow • ((homologySystem c i).map
        (CategoryOfElements.homMk (K.elementsMk (op ⦋a + 1⦌) κ.1)
          (K.elementsMk (op ⦋a⦌) (K.δ t κ.1)) (SimplexCategory.δ t).op rfl) ≫
        summand (homologySystem c i) (K.δ t κ.1) ≫ nondegProj (homologySystem c i) a ≫ f) := by
  rw [nondegD, nondegIncl, Category.assoc, Category.assoc, Sigma.ι_desc_assoc,
    AlgebraicTopology.AlternatingFaceMapComplex.objD, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Units.smul_def, Int.coe_negOnePow_natCast,
    reassoc_of% (summand_δ (homologySystem c i) t κ.1)]

variable [IsGrothendieckAbelian.{w} A] [∀ n, Small.{w} (K _⦋n⦌)]

/-- The columns of a universal apex above the vertices are exact for a target concentrated in one
degree, on a shape with finite cones. -/
theorem isExactColumn (hK : HasFiniteCones K) (hW : ∀ l, l ≠ j → IsZero ((reindexUp A V).X l))
    [Injective ((reindexUp A V).X j)] (a : ℕ) : c.IsExactColumn V a := by
  classical
  intro Φ hΦdeg hΦ hcob
  obtain ⟨i, hi⟩ : ∃ i, i + -((a + 1 : ℕ) : ℤ) = j := ⟨j + (a + 1 : ℕ), by omega⟩
  let G := homologySystem c i
  have hG : InvertsInitial G := invertsInitial_homologySystem c i
  choose cl hcl using fun l => exists_isClass hW (z := (Φ l : Cochain _ _ (-((a + 1 : ℕ) : ℤ))))
    (m := -(a : ℤ)) (by omega) (hΦ l) hi
  let C₁ : nondegSum G (a + 1) ⟶ (reindexUp A V).X j := Sigma.desc fun l => cl l.1
  have hC₁ : ∀ l, summand G l ≫ nondegProj G (a + 1) ≫ C₁ = cl l := fun l => by
    by_cases hl : l ∈ K.nonDegenerate (a + 1)
    · rw [reassoc_of% (summand_nondegProj_of_mem G ⟨l, hl⟩)]
      exact Sigma.ι_desc _ _
    · rw [← SSet.mem_degenerate_iff_notMem_nonDegenerate] at hl
      rw [reassoc_of% (summand_nondegProj_of_degenerate G hl), zero_comp]
      refine IsClass.unique (isClass_zero hi) ?_
      have h := hcl l
      rw [hΦdeg l hl] at h
      exact h
  have h0 : nondegD G (a + 1) ≫ C₁ = 0 := Sigma.hom_ext _ _ fun κ => by
    obtain ⟨h, hh⟩ := hcob κ.1
    have h' := isClass_cob hi Φ cl hcl κ.1
    rw [← hh] at h'
    have h'' := h'.unique (isClass_δ hW (by omega) _ hi)
    have h₃ := (smul_eq_zero_iff_eq _).1 h''
    rw [comp_zero, sum_map_comp_eq]
    exact (Finset.sum_congr rfl fun t _ => by rw [hC₁]).trans h₃
  have hex := exactAt_normalizedComplex hG hK a
  rw [HomologicalComplex.exactAt_iff' _ (a + 1 + 1) (a + 1) a (by simp) (by simp)] at hex
  have h0' : ((normalizedComplex hG).sc' (a + 1 + 1) (a + 1) a).f ≫ C₁ = 0 := by
    show (normalizedComplex hG).d (a + 1 + 1) (a + 1) ≫ C₁ = 0
    exact (congrArg (· ≫ C₁) (ChainComplex.of_d (nondegSum G) (nondegD G) (a + 1))).trans h0
  let C₀ : nondegSum G a ⟶ (reindexUp A V).X j := hex.descToInjective C₁ h0'
  have hC₀ : nondegD G a ≫ C₀ = C₁ := by
    have h := hex.comp_descToInjective C₁ h0'
    change (normalizedComplex hG).d (a + 1) a ≫ C₀ = C₁ at h
    exact (congrArg (· ≫ C₀) (ChainComplex.of_d (nondegSum G) (nondegD G) a)).symm.trans h
  have hΘ : ∀ l : K _⦋a⦌, ∃ z : Cochain (reindexUp A ((c.simplex l).obj 0)) (reindexUp A V)
      (-((a + 1 : ℕ) : ℤ)), δ _ (-(a : ℤ)) z = 0 ∧ (l ∈ K.degenerate a → z = 0) ∧
        IsClass z hi ((a : ℤ).negOnePow • (summand G l ≫ nondegProj G a ≫ C₀)) := fun l => by
    by_cases hl : l ∈ K.degenerate a
    · refine ⟨0, δ_zero _ _, fun _ => rfl, ?_⟩
      rw [reassoc_of% (summand_nondegProj_of_degenerate G hl), zero_comp, smul_zero]
      exact isClass_zero hi
    · obtain ⟨z, hz, hz'⟩ := exists_cocycle_isClass hW hi
        ((a : ℤ).negOnePow • (summand G l ≫ nondegProj G a ≫ C₀)) (m := -(a : ℤ)) (by omega)
      exact ⟨z, hz, fun h => absurd h hl, hz'⟩
  choose Θ hΘd hΘdeg hΘcl using hΘ
  refine ⟨Θ, hΘdeg, hΘd, fun κ hκ => ?_⟩
  refine exists_eq_δ_of_isClass_zero hW hi ?_ (n := -((a + 1 + 1 : ℕ) : ℤ)) (by omega)
  have h := (hcl κ).sub (isClass_cob hi Θ _ hΘcl κ)
  refine (congrArg (IsClass _ hi) ?_).mp h
  refine sub_eq_zero.2 ?_
  rw [← hC₁ κ, reassoc_of% (summand_nondegProj_of_mem G ⟨κ, hκ⟩), ← hC₀,
    sum_map_comp_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Linear.comp_units_smul, smul_smul, smul_smul, mul_right_comm, Int.units_mul_self, one_mul]

omit [∀ X, Limits.HasColimitsOfShape (Discrete (K.obj X)) A]
  [∀ n, Limits.HasColimitsOfShape (Discrete (K.nonDegenerate n)) A]
  [∀ n, Small.{w} (K _⦋n⦌)] in
/-- A universal apex has no cohomology in a degree in which no vertex has any, when the columns
above the vertices are exact for the targets concentrated in that degree. -/
theorem isZero_homology_of_isExactColumn {P : Set (ChainComplex A ℤ)}
    (hc : c.IsUniversal P) (hP : ∀ M, IsFibrantComplex A M → M ∈ P) (j : ℤ)
    (hcol : ∀ V : ChainComplex A ℤ, (∀ l, l ≠ j → IsZero ((reindexUp A V).X l)) →
      Injective ((reindexUp A V).X j) → ∀ a, c.IsExactColumn V a)
    (h₀ : ∀ l : K _⦋0⦌, IsZero ((reindexUp A ((c.simplex l).obj 0)).homology j)) :
    IsZero ((reindexUp A T).homology j) := by
  let E := Injective.under ((reindexUp A T).homology j)
  let V := (HomologicalComplex.single A (ComplexShape.down ℤ) (-j)).obj E
  let e : (reindexUp A V).X j ≅ E := HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) (-j) E
  have hW : ∀ l, l ≠ j → IsZero ((reindexUp A V).X l) := fun l hl =>
    HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) _ _ _ (fun h => hl (neg_injective h))
  have : Injective ((reindexUp A V).X j) := Injective.of_iso e.symm inferInstance
  have : CochainComplex.IsStrictlyGE (reindexUp A V) j :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun l hl => hW l hl.ne
  have hI : ∀ l, Injective ((reindexUp A V).X l) := fun l => by
    by_cases hl : l = j
    · subst hl; infer_instance
    · exact (hW l hl).injective
  have hV : V ∈ P := hP V ((isFibrantComplex_iff_isKInjective V).2
    ⟨CochainComplex.isKInjective_of_injective _ j, hI⟩)
  obtain ⟨z, hz, hcl⟩ := exists_cocycle_isClass hW (X := reindexUp A T) (p := 0) (add_zero j)
    (Injective.ι _ ≫ e.inv) (m := 1) (zero_add 1)
  obtain ⟨η, hη⟩ := hc.exists_eq_d hV (ψ := z) hz (hcol V hW inferInstance) (fun l => by
    have hx := (TopCocone.d_comp_leg (c := c) (ψ := z) hz l (-1) (by norm_num)).trans
      ((congrArg _ (TopCocone.d_leg_zero l)).trans (map_zero _))
    obtain ⟨cl, hcl⟩ := exists_isClass hW (zero_add 1) hx (add_zero j)
    rw [(h₀ l).eq_of_src cl 0] at hcl
    exact exists_eq_δ_of_isClass_zero hW _ hcl (n := -1) (by norm_num))
  have h := hcl.unique ((congrArg (fun w : Cochain (reindexUp A T) (reindexUp A V) 0 =>
      IsClass w (add_zero j) 0) hη).mp (isClass_δ hW (neg_add_cancel 1) η (add_zero j)))
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (Injective.ι ((reindexUp A T).homology j) ≫ e.inv), h,
    comp_zero, comp_zero]

omit [∀ X, Limits.HasColimitsOfShape (Discrete (K.obj X)) A]
  [∀ n, Limits.HasColimitsOfShape (Discrete (K.nonDegenerate n)) A]
  [∀ n, Small.{w} (K _⦋n⦌)] in
/-- A universal apex has no cohomology in a degree from which on no vertex has any: the cycles
of positive degree out of the vertices into an injective object in that degree are boundaries. -/
theorem isZero_homology_of_isUniversal_of_le {P : Set (ChainComplex A ℤ)}
    (hc : c.IsUniversal P) (hP : ∀ M, IsFibrantComplex A M → M ∈ P) (j : ℤ)
    (h₀ : ∀ (a : ℕ) (l : K _⦋a⦌) (i : ℤ), j ≤ i →
      IsZero ((reindexUp A ((c.simplex l).obj 0)).homology i)) :
    IsZero ((reindexUp A T).homology j) := by
  refine isZero_homology_of_isExactColumn hc hP j (fun V hW _ a Φ _ hΦ _ => ?_)
    fun l => h₀ 0 l j le_rfl
  refine ⟨fun _ => 0, fun _ _ => rfl, fun _ => map_zero _, fun κ _ => ?_⟩
  rw [TopCocone.cob_eq_zero _ (fun _ => rfl), sub_zero]
  have hi : j + (a + 1 : ℕ) + -((a + 1 : ℕ) : ℤ) = j := by omega
  obtain ⟨cl, hcl⟩ := exists_isClass hW (z := (Φ κ : Cochain _ _ (-((a + 1 : ℕ) : ℤ))))
    (m := -(a : ℤ)) (by omega) (hΦ κ) hi
  rw [(h₀ (a + 1) κ _ (by omega)).eq_of_src cl 0] at hcl
  exact exists_eq_δ_of_isClass_zero hW hi hcl (n := -((a + 1 + 1 : ℕ) : ℤ)) (by omega)

/-- **A universal apex on a shape with finite cones has no cohomology in a degree in which no
vertex has any.** -/
theorem isZero_homology_of_isUniversal (hK : HasFiniteCones K) {P : Set (ChainComplex A ℤ)}
    (hc : c.IsUniversal P) (hP : ∀ M, IsFibrantComplex A M → M ∈ P) (j : ℤ)
    (h₀ : ∀ l : K _⦋0⦌, IsZero ((reindexUp A ((c.simplex l).obj 0)).homology j)) :
    IsZero ((reindexUp A T).homology j) :=
  isZero_homology_of_isExactColumn hc hP j (fun _ hW _ => isExactColumn hK hW) h₀

end InfinityCat.FilteredHomology

end
