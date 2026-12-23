import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable
import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreSign
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.NegationTuples
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TensorValues

/-!
# An even product of sections negated by loops is fixed by them

A coCartesian arrow from a tuple of sections of modules to their product commutes with the action
of a loop of points.  If the loop negates an even number of factors it is the identity on the
product, in the homotopy category at the point, so an involution of the points that is minus one
on the factors is the identity on the product of an even number of them.

## Main results

* `LanglandsTheory.edgeHoClass_eq_id_of_isNegationEdge`: at one point of any prestack;
* `LanglandsTheory.hoCentre_app_eq_id_of_tensor`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.Operators DerivedGeometry

namespace LanglandsTheory

/-- A loop with the edge of a loop whose class is the identity has identity class. -/
theorem homMk_eq_id_of_loop_edge_eq {E : SSet.{u}} [Quasicategory E] {a a' : E _⦋0⦌}
    {p : SSet.Edge a a} {p' : SSet.Edge a' a'} (h : p'.edge = p.edge)
    (hp : Truncated.HomotopyCategory.homMk p.toTruncated =
      𝟙 (Truncated.HomotopyCategory.mk (V := (truncation 2).obj E) a)) :
    Truncated.HomotopyCategory.homMk p'.toTruncated = 𝟙 _ := by
  obtain rfl : a' = a := p'.src_eq.symm.trans ((congrArg (E.δ 1) h).trans p.src_eq)
  rw [SSet.Edge.ext h]
  exact hp

/-- A family of coCartesian sections at an edge, as a value of the evaluation. -/
theorem homVertexEquiv_symm_app_one {K T E W : SSet.{u}} {q : E ⟶ T} {g : K ⊗ W ⟶ T}
    (f : K _⦋1⦌) (w : (coCartesianSections q g : SSet.{u}) _⦋0⦌) :
    ((homVertexEquiv K E).symm (((coCartesianSections q g).ι ≫ fst _ _).app _ w)).app _ f =
      (MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)).app _
        (f, (coCartesianSections q g : SSet.{u}).σ 0 w) := by
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, NatTrans.comp_app_apply, lift_id_const_app_one]

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- An endomorphism of a single module whose class among the tuples is the identity has identity
class among the modules. -/
theorem edgeHoClass_eq_id_of_homMk_ι {v : (DGAlgebra k) _⦋0⦌}
    [Quasicategory (Mod v : SSet.{u + 1})] [Quasicategory (underlying (modProj v) : SSet.{u + 1})]
    {x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌} (L : SSet.Edge x x)
    (h : Truncated.HomotopyCategory.homMk (L.map (underlying (modProj v)).ι).toTruncated =
      𝟙 (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (Mod v : SSet.{u + 1})) x.1)) :
    edgeHoClass L = 𝟙 _ := by
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff (L.map (underlying (modProj v)).ι)
    (SSet.Edge.id x.1) (SSet.Edge.id x.1)).2 ((congrArg (_ ≫ ·)
      (Truncated.HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans
        (h.trans (Truncated.HomotopyCategory.homMk_id _).symm)))
  have hm : c.simplex ∈ (underlying (modProj v)).obj _ :=
    mem_underlying_of_faces (c.d₂.symm ▸ L.edge.2)
      (c.d₀.symm ▸ (SSet.Edge.id x).edge.2)
  let c' : SSet.Edge.CompStruct L (SSet.Edge.id x) (SSet.Edge.id x) :=
    SSet.Edge.CompStruct.mk ⟨c.simplex, hm⟩ (Subtype.ext c.d₂) (Subtype.ext c.d₀)
      (Subtype.ext c.d₁)
  exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.comp_id _)).symm.trans (((TwoCells.nonempty_compStruct_iff L (SSet.Edge.id x) _).1
      ⟨c'⟩).trans (Truncated.HomotopyCategory.homMk_id _))

/-- **At a point a loop that negates an even number of factors fixes their product.** -/
theorem edgeHoClass_eq_id_of_isNegationEdge {Z : Prestack k}
    {y : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y y)
    (he : (Prestack.dgPoints.algebra Z).app _ e.edge =
      (DGAlgebra k).σ 0 ((Prestack.dgPoints.algebra Z).app _ y))
    {n : ℕ} (hn : Even n) {s : (Prestack.QCohTensor Z : SSet.{u + 1}) _⦋0⦌}
    {A : Fin n → (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {M : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (ρ : ∀ i, SSet.Edge s (A i).1)
    (hρ : ∀ i, IsCoCartesianEdge (Prestack.qcohProj Z) (ρ i).edge ∧
      (Prestack.qcohProj Z).app _ (ρ i).edge = (NFin.rho.{u + 1} n i).edge)
    (θ : SSet.Edge s M.1)
    (hθ : IsCoCartesianEdge (Prestack.qcohProj Z) θ.edge ∧
      (Prestack.qcohProj Z).app _ θ.edge = (NFin.fold.{u + 1} n).edge)
    (hA : ∀ i, Prestack.IsNegationEdge ((Prestack.dgPoints.algebra Z).app _ y)
      ((Prestack.sectionMap Z (A i)).app _ y) ((Prestack.sectionMap Z (A i)).app _ e.edge))
    [Quasicategory (underlying (modProj ((Prestack.dgPoints.algebra Z).app _ y)) : SSet.{u + 1})]
    (L : SSet.Edge ((Prestack.underlyingEvaluation Z y).app _ M)
      ((Prestack.underlyingEvaluation Z y).app _ M))
    (hL : L.edge.1.1 = (Prestack.sectionMap Z M).app _ e.edge) :
    edgeHoClass L = 𝟙 _ := by
  let a := Prestack.dgPoints.algebra Z
  let v := a.app _ y
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq v
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(Mod v : SSet.{u + 1}), modProj v, hR ▸ isSymmetricMonoidal_modProj R⟩
  have : Quasicategory (Mod v : SSet.{u + 1}) := Operators.quasicategory_total C
  let Q : SSet.{u + 1} := Prestack.QCohTensor Z
  let u₀ : (Prestack.dgPoints Z : SSet.{u + 1}) ⊗ Q ⟶ moduleFamily k :=
    MonoidalClosed.uncurry
      ((coCartesianSections (moduleFamilyProj k) (a ▷ NFin.{u + 1})).ι ≫ fst _ _)
  have hu : u₀ ≫ moduleFamilyProj k = _ ◁ Prestack.qcohProj Z ≫ a ▷ NFin.{u + 1} := by
    have h' : ((coCartesianSections (moduleFamilyProj k) (a ▷ NFin.{u + 1})).ι ≫ fst _ _) ≫
        (ihom (Prestack.dgPoints Z : SSet.{u + 1})).map (moduleFamilyProj k) =
        Prestack.qcohProj Z ≫ MonoidalClosed.curry (a ▷ NFin.{u + 1}) :=
      (Category.assoc _ _ _).trans (coCartesianSectionsFamily_comp _ _)
    exact (MonoidalClosed.uncurry_natural_right _ _).symm.trans
      ((congrArg MonoidalClosed.uncurry h').trans ((MonoidalClosed.uncurry_natural_left _ _).trans
        (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _))))
  let P := fibre a v
  have hP : ((P.ι ▷ Q) ≫ u₀) ≫ moduleFamilyToAlgebra k = SSet.const v := by
    rw [show moduleFamilyToAlgebra k = moduleFamilyProj k ≫ fst _ _ from (lift_fst _ _).symm,
      Category.assoc, ← Category.assoc u₀, hu]
    simp only [Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc]
    exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) (whiskerRight_fst _ _))).trans
      (Category.assoc _ _ _)).trans
        ((congrArg (fst _ _ ≫ ·) (InfinityCat.fibre_ι_comp a v)).trans (SSet.comp_const _ _))
  let F : (P : SSet.{u + 1}) ⊗ Q ⟶ (Mod v : SSet.{u + 1}) :=
    Subcomplex.lift ((P.ι ▷ Q) ≫ u₀) (range_le_fibre _ _ _ hP)
  have hFq : F ≫ modProj v = snd _ _ ≫ Prestack.qcohProj Z := by
    refine (Subcomplex.lift_ι_assoc _ _ _).trans ?_
    rw [show moduleFamilyToNFin k = moduleFamilyProj k ≫ snd _ _ from (lift_snd _ _).symm,
      Category.assoc, ← Category.assoc u₀, hu]
    simp only [Category.assoc, whiskerRight_snd]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Prestack.qcohProj Z) (whiskerRight_snd _ _))
  let y' : (P : SSet.{u + 1}) _⦋0⦌ := ⟨y, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  let e' : SSet.Edge y' y' := SSet.Edge.mk ⟨e.edge, by
    change a.app _ e.edge ∈ (Subcomplex.ofSimplex v).obj _
    rw [he]
    exact (Subcomplex.ofSimplex v).map _ (Subcomplex.mem_ofSimplex_obj v)⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  let ℓ (w : Q _⦋0⦌) : SSet.Edge (F.app _ (y', w)) (F.app _ (y', w)) :=
    (LocalizationExistence.pairEdge e' (SSet.Edge.id w)).map F
  let V {w w' : Q _⦋0⦌} (ε : SSet.Edge w w') :
      SSet.Edge (F.app _ (y', w)) (F.app _ (y', w')) :=
    (LocalizationExistence.pairEdge (SSet.Edge.id y') ε).map F
  let cl {p q : C.total _⦋0⦌} (ε : SSet.Edge p q) := Operators.edgeClass C ε
  have hℓ (B : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) :
      (ℓ B.1).edge.1 = (Prestack.sectionMap Z B).app _ e.edge := by
    refine Eq.symm (Eq.trans ?_ (homVertexEquiv_symm_app_one (q := moduleFamilyProj k)
      (g := a ▷ NFin.{u + 1}) e.edge B.1))
    rfl
  have hy (B : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) :
      (Prestack.sectionMap Z B).app _ y = (F.app _ (y', B.1)).1 :=
    ((congrArg _ e.src_eq.symm).trans
      (SSet.δ_naturality_apply (Prestack.sectionMap Z B) 1 e.edge)).trans
        ((congrArg ((moduleFamily k).δ 1) (hℓ B).symm).trans
          (congrArg Subtype.val (ℓ B.1).src_eq))
  -- the coCartesian values
  have hV {w w' : Q _⦋0⦌} (ε : SSet.Edge w w')
      (hε : IsCoCartesianEdge (Prestack.qcohProj Z) ε.edge) :
      IsCoCartesianEdge (modProj v) (V ε).edge := by
    refine IsCoCartesianEdge.of_isPullback (Prestack.isPullback_mod v) ?_
    exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k))
      (coCartesianSectionsEval_app_one y ε.edge)).mp (isCoCartesianEdge_eval ε hε y)
  have hVq {w w' : Q _⦋0⦌} (ε : SSet.Edge w w') {m l : FinPtd.{u + 1}} (g : m ⟶ l)
      (hg : (Prestack.qcohProj Z).app _ ε.edge = ComposableArrows.mk₁ g) :
      (modProj v).app _ (V ε).edge = ComposableArrows.mk₁ g :=
    (congrArg (fun φ : (P : SSet.{u + 1}) ⊗ Q ⟶ NFin.{u + 1} => φ.app _
      (LocalizationExistence.pairEdge (SSet.Edge.id y') ε).edge) hFq).trans hg
  let π (i : Fin n) := cl (V (ρ i))
  have hlift (i : Fin n) : (homotopyIndex C.proj).IsHomLift (FinPtd.rho.{u + 1} n i) (π i) :=
    isHomLift_homMk (projNerve C) _ _ (hVq (ρ i) _ (hρ i).2)
  have hπ : IsOperatorTuple (homotopyIndex C.proj) π := fun i =>
    (isUniversalArrow_edgeClass C (hV (ρ i) (hρ i).1)).isStronglyCocartesian (hlift i)
  have hfold : (homotopyIndex C.proj).IsHomLift (FinPtd.fold.{u + 1} n) (cl (V θ)) :=
    isHomLift_homMk (projNerve C) _ _ (hVq θ _ hθ.2)
  have hs : (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk (F.app _ (y', s))) =
      FinPtd.of n :=
    IsHomLift.domain_eq (homotopyIndex C.proj) (FinPtd.fold.{u + 1} n) (cl (V θ))
  -- negation and the loops on the factors
  obtain ⟨N, hN⟩ := exists_negEdge (F.app _ (y', s))
  have hloop (i : Fin n) : cl N ≫ π i = π i ≫ cl (ℓ (A i).1) := by
    obtain ⟨N', hN'⟩ := exists_negEdge (F.app _ (y', (A i).1))
    refine (homMk_negEdge_comp_of_odd (V (ρ i)) _ (hVq (ρ i) _ (hρ i).2) (fun j => ?_) N hN N'
      hN').trans (congrArg (π i ≫ ·) ?_)
    · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [show Koszul.fibre (FinPtd.rho.{u + 1} n i) (0 : Fin 1) = {i} from Finset.ext fun b => by
        simp [Koszul.mem_fibre, FinPtd.rho]]
      exact Finset.card_singleton i ▸ odd_one
    obtain ⟨σ, hσ, h₂, h₁, h₀⟩ := hA i
    rw [hy] at h₁ h₀
    let c : SSet.Edge.CompStruct (ℓ (A i).1) (SSet.Edge.id _) N' :=
      SSet.Edge.CompStruct.mk (⟨σ, hσ⟩ : (Mod v : SSet.{u + 1}) _⦋2⦌)
        (Subtype.ext (h₂.trans (hℓ (A i)).symm)) (Subtype.ext h₀)
        (Subtype.ext (h₁.trans hN'.symm))
    exact ((TwoCells.nonempty_compStruct_iff _ (SSet.Edge.id _) _).1 ⟨c⟩).symm.trans
      ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  have hτ : cl (ℓ s) = cl N :=
    hπ.hom_ext (isOperatorCategory_homotopyIndex C) hs fun i =>
      (LocalizationExistence.homMk_square F e' (ρ i)).trans (hloop i).symm
  have ht : cl (V θ) ≫ cl (ℓ M.1) = cl (V θ) ≫ 𝟙 _ := by
    refine ((LocalizationExistence.homMk_square F e' θ).symm.trans ?_).trans
      (Category.comp_id _).symm
    change cl (ℓ s) ≫ cl (V θ) = cl (V θ)
    rw [hτ]
    exact homMk_negEdge_comp_of_even (V θ) _ (hVq θ _ hθ.2) (fun j => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [show Koszul.fibre (FinPtd.fold.{u + 1} n) (0 : Fin 1) = Finset.univ from
        Finset.ext fun b => by simp [Koszul.mem_fibre, FinPtd.fold]]
      exact (Finset.card_fin n).symm ▸ hn) N hN
  refine edgeHoClass_eq_id_of_homMk_ι L (homMk_eq_id_of_loop_edge_eq (p := ℓ M.1)
    (Subtype.ext (hL.trans (hℓ M).symm)) ?_)
  refine (isUniversalArrow_edgeClass C (hV θ hθ.1)).hom_ext ?_ ht
  refine ((homotopyIndex_map_edgeClass C (ℓ M.1)).trans ?_).trans
    ((homotopyIndex C.proj).map_id _).symm
  refine (congrArg (nerve.homEquiv (C := FinPtd.{u + 1})) (SSet.Edge.ext ?_ :
    (ℓ M.1).map (projNerve C) = SSet.Edge.id _)).trans (nerve.homEquiv_id _)
  exact (congrArg (fun φ : (P : SSet.{u + 1}) ⊗ Q ⟶ NFin.{u + 1} => φ.app _
      (LocalizationExistence.pairEdge e' (SSet.Edge.id M.1)).edge) hFq).trans
    ((SSet.σ_naturality_apply (Prestack.qcohProj Z) 0 M.1).trans
      (congrArg (NFin.{u + 1}.σ 0) (congrArg (fun φ : (P : SSet.{u + 1}) ⊗ Q ⟶ NFin.{u + 1} =>
        φ.app _ (y', M.1)) hFq).symm))

variable (X : ClassicalPrestack k)
  [Preadditive (hoFunctor.obj (Prestack.QCoh (ClassicalPrestack.deRham X) : SSet.{u + 1}))]

/-- **An involution that is minus one on the factors is the identity on a product of evenly many
of them.** -/
theorem hoCentre_app_eq_id_of_tensor (β : X.baseCenter) (hβ : β * β = 1) {n : ℕ} (hn : Even n)
    {s : (Prestack.QCohTensor (ClassicalPrestack.deRham X) : SSet.{u + 1}) _⦋0⦌}
    {A : Fin n → (Prestack.QCoh (ClassicalPrestack.deRham X) : SSet.{u + 1}) _⦋0⦌}
    {M : (Prestack.QCoh (ClassicalPrestack.deRham X) : SSet.{u + 1}) _⦋0⦌}
    (ρ : ∀ i, SSet.Edge s (A i).1)
    (hρ : ∀ i, IsCoCartesianEdge (Prestack.qcohProj (ClassicalPrestack.deRham X)) (ρ i).edge ∧
      (Prestack.qcohProj (ClassicalPrestack.deRham X)).app _ (ρ i).edge =
        (NFin.rho.{u + 1} n i).edge)
    (θ : SSet.Edge s M.1)
    (hθ : IsCoCartesianEdge (Prestack.qcohProj (ClassicalPrestack.deRham X)) θ.edge ∧
      (Prestack.qcohProj (ClassicalPrestack.deRham X)).app _ θ.edge = (NFin.fold.{u + 1} n).edge)
    (hA : ∀ i, edgeHoClass (MonoidAction.actEdge X.centreAction X.lift_basePoint_centreAction β
        (A i)) =
      -𝟙 (SSet.hoObj (A i) :
        hoFunctor.obj (Prestack.QCoh (ClassicalPrestack.deRham X) : SSet.{u + 1}))) :
    edgeHoClass (MonoidAction.actEdge X.centreAction X.lift_basePoint_centreAction β M) =
      𝟙 (SSet.hoObj M :
        hoFunctor.obj (Prestack.QCoh (ClassicalPrestack.deRham X) : SSet.{u + 1})) := by
  let Z := ClassicalPrestack.deRham X
  have := (Prestack.isStableCategory_qcoh Z).quasicategory
  let L := MonoidAction.actEdge X.centreAction X.lift_basePoint_centreAction β M
  let t : (SSet.hoObj M : hoFunctor.obj (Prestack.QCoh Z : SSet.{u + 1})) ⟶ SSet.hoObj M :=
    edgeHoClass L
  let ev (y : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌) :=
    (hoFunctor.map (Prestack.underlyingEvaluation Z y)).toFunctor
  let _ (y : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌) : Preadditive (hoFunctor.obj
      (underlying (modProj ((Prestack.dgPoints.algebra Z).app _ y)) : SSet.{u + 1})) :=
    hoPreadditive isStableCategory_underlying_modProj
  have hadd (y) : (ev y).Additive := Prestack.additive_hoFunctor_map_underlyingEvaluation Z y
  have ht : t ≫ t = 𝟙 _ := by
    have e : X.hoCentre β * X.hoCentre β = 1 := by rw [← map_mul, hβ, map_one]
    exact (CatCenter.mul_app _ _ _).symm.trans (congrArg (fun z : CatCenter _ => z.app _) e)
  have key (y) : (ev y).map t = 𝟙 _ := by
    let e : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋1⦌ :=
      ((Prestack.dgPointsSHom Z Z).app _ (X.centreMaps.app _
        (MonoidAction.elementEdge β).edge)).app (op ⦋1⦌) (𝟙 _)
          ((Prestack.dgPoints Z : SSet.{u + 1}).σ 0 y)
    have he : e.1.1.1.1 = ComposableArrows.mk₁ (β.1.app (y.1.1.1.1.obj 0)) := by
      change X.centreMove ((nerve (SingleObj X.baseCenter)).map (𝟙 (op ⦋1⦌))
        (MonoidAction.elementEdge β).edge) _ = _
      rw [Functor.map_id_apply]
      refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      change β.1.app (y.1.1.1.1.obj 0) ≫ y.1.1.1.1.map (𝟙 0) = β.1.app (y.1.1.1.1.obj 0)
      exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
    have hends (j : Fin 2) : (Prestack.dgPoints Z : SSet.{u + 1}).δ j e = y := by
      refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
      · change X.points.δ j e.1.1.1.1 = _
        rw [he]
        fin_cases j <;> exact ComposableArrows.ext₀ rfl
      · fin_cases j
        · exact SSet.δ_comp_σ_self_apply (0 : Fin 1) y.1.1.1.2
        · exact SSet.δ_comp_σ_succ_apply (0 : Fin 1) y.1.1.1.2
      · fin_cases j
        · exact SSet.δ_comp_σ_self_apply (0 : Fin 1) y.1.2
        · exact SSet.δ_comp_σ_succ_apply (0 : Fin 1) y.1.2
    have := (isStableCategory_underlying_modProj (k := k)
      (v := (Prestack.dgPoints.algebra Z).app _ y)).quasicategory
    refine edgeHoClass_eq_id_of_isNegationEdge (SSet.Edge.mk e (hends 1) (hends 0)) rfl hn ρ hρ θ
      hθ (fun i => ?_) (L.map (Prestack.underlyingEvaluation Z y)) ?_
    · have h := (X.hoCentre_app_eq_neg_iff β hβ (A i)).1 (hA i) e
        ⟨_, y.1.1.1.2, y.1.2, Prod.ext he rfl, rfl⟩
      exact (congrArg (fun w => Prestack.IsNegationEdge ((Prestack.dgPoints.algebra Z).app _ w)
        ((Prestack.sectionMap Z (A i)).app _ w) ((Prestack.sectionMap Z (A i)).app _ e))
          (hends 1)).mp h
    · refine Eq.trans ?_ (X.sectionMap_actEdge β M y e he rfl rfl)
      change L.edge.1.1.1.app (op ⦋1⦌) (𝟙 _) ((Prestack.dgPoints Z : SSet.{u + 1}).map _ y)
        = _
      exact congrArg (fun g => L.edge.1.1.1.app (op ⦋1⦌) (𝟙 _)
        ((Prestack.dgPoints Z : SSet.{u + 1}).map g y))
        (Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))
  refine neg_inj.1 (eq_neg_id_of_detects_isIso ev
    (fun f hf => Prestack.isIso_of_forall_evaluation Z f hf) (-t) ?_ (fun y => ?_)
    fun y => StableSheaves.isIso_id_add_id _ _)
  · rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, ht]
  · rw [Functor.map_neg, key y]

end LanglandsTheory

end
