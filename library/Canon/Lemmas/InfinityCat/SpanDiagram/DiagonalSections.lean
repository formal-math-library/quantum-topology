import Canon.Lemmas.InfinityCat.CatElements.StrictDiagrams
import Canon.Lemmas.InfinityCat.MarkedDescent.InvertibleSections
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.Lemmas.InfinityCat.SpanDiagram.DiagonalPoints
import Canon.Lemmas.InfinityCat.SpanDiagram.EntrySections

/-!
# Constant tuples classify the sections on an object

For a family `q` of symmetric monoidal infinity-categories over `B` and an object `Y` over `B`,
the sections on the constant tuples of `Y` act on pointed maps by equivalences at identities.  So
their strict diagram classifies the symmetric monoidal infinity-category of sections of `q` on `Y`.

## Main results

* `InfinityCat.PointedTuple.isCoCartesianEdge_constantSections`.
* `InfinityCat.PointedTuple.map_constantValue`: the value at a pointed map is that at the
  identity after pushing forward.
* `InfinityCat.PointedTuple.isEquivalence_constantValue_id`.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits

noncomputable section

namespace InfinityCat.PointedTuple

variable {B : SSet.{w}} [Quasicategory B] (Y : Over B) {E : SSet.{w}} {q : E ⟶ B ⊗ NFin.{w}}

omit [Quasicategory B] in
/-- A family of diagonal form, read at one vertex of its second parameter. -/
theorem lift_const_comp_lift {P U S Pa : SSet.{w}} (da : P ⊗ U ⟶ Pa) (v : U _⦋0⦌)
    (F : Pa ⊗ S ⟶ E) :
    P ◁ lift (𝟙 S) (SSet.const v) ≫
        lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ da) (snd _ _ ≫ fst _ _) ≫ F =
      (lift (𝟙 P) (SSet.const v) ≫ da) ▷ S ≫ F := by
  rw [← Category.assoc]
  refine congrArg (· ≫ F) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    simp [comp_lift_assoc]

/-- A pointed map out of a pointed set, as a vertex of those under it. -/
def underVertex {a b : FinPtd.{w}} (f : a ⟶ b) : (nerve (Under a) : SSet.{w}) _⦋0⦌ :=
  nerveEquiv.symm (Under.mk f)

omit [Quasicategory B] in
/-- The action of the sections at one pointed map lies over its target. -/
theorem constantSections_underVertex_proj {a b : FinPtd.{w}} (f : a ⟶ b) :
    (lift (𝟙 _) (SSet.const (underVertex f)) ≫ constantSections Y q a) ≫
        coCartesianSectionsProj q (Y.hom ▷ NFin.{w}) =
      SSet.const (nerveEquiv.symm b : NFin.{w} _⦋0⦌) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (constantSections_proj Y q a)).trans
    ((lift_snd_assoc _ _ _).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ rfl)))))

/-- The value of the sections on constant tuples at a pointed map, in the fibre over its target. -/
def constantValue (q : E ⟶ B ⊗ NFin.{w}) {a b : FinPtd.{w}} (f : a ⟶ b) :
    (tupleSections q).obj ((constantTuples Y).obj a) ⟶
      (fibre (coCartesianSectionsProj q (Y.hom ▷ NFin.{w}))
        (nerveEquiv.symm b : NFin.{w} _⦋0⦌) : SSet.{w}) :=
  Subcomplex.lift (lift (𝟙 _) (SSet.const (underVertex f)) ≫ constantSections Y q a)
    (range_le_fibre (coCartesianSectionsProj q (Y.hom ▷ NFin.{w}))
      (nerveEquiv.symm b : NFin.{w} _⦋0⦌) _ (constantSections_underVertex_proj Y f))

omit [Quasicategory B] in
/-- The inclusion of a value. -/
theorem constantValue_ι {a b : FinPtd.{w}} (f : a ⟶ b) :
    constantValue Y q f ≫ (fibre (coCartesianSectionsProj q (Y.hom ▷ NFin.{w}))
        (nerveEquiv.symm b : NFin.{w} _⦋0⦌)).ι =
      lift (𝟙 _) (SSet.const (underVertex f)) ≫ constantSections Y q a :=
  Subcomplex.lift_ι _ _

omit [Quasicategory B] in
/-- The value at a pointed map is the value at the identity after pushing forward. -/
theorem map_constantValue {a b : FinPtd.{w}} (f : a ⟶ b) :
    (tupleSections q).map ((constantTuples Y).map f) ≫ constantValue Y q (𝟙 b) =
      constantValue Y q f := by
  refine (cancel_mono (fibre (coCartesianSectionsProj q (Y.hom ▷ NFin.{w}))
    (nerveEquiv.symm b : NFin.{w} _⦋0⦌)).ι).1 ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (constantValue_ι Y (𝟙 b))).trans (Eq.trans ?_
        (constantValue_ι Y f).symm)))
  have h₁ : (tupleSections q).map ((constantTuples Y).map f) ≫
      lift (𝟙 _) (SSet.const (underVertex (𝟙 b))) =
      lift (𝟙 _) (SSet.const (underVertex (𝟙 b))) ≫
        (tupleSections q).map ((constantTuples Y).map f) ▷ nerve (Under b) := by
    simp
  have h₂ : lift (𝟙 ((tupleSections q).obj ((constantTuples Y).obj a)))
        (SSet.const (underVertex (𝟙 b))) ≫
      (tupleSections q).obj ((constantTuples Y).obj a) ◁ nerveMap (Under.map f) =
      lift (𝟙 _) (SSet.const (underVertex f)) := by
    rw [lift_whiskerLeft, SSet.const_comp]
    refine congrArg (fun v => lift (𝟙 _) (SSet.const v)) (ComposableArrows.ext₀ ?_)
    exact congrArg Under.mk (Category.comp_id f)
  rw [reassoc_of% h₁, constantSections_map, reassoc_of% h₂]

/-- Invertible sections move along every map of pointed maps to coCartesian edges. -/
theorem isCoCartesianEdge_constantSections (hq : IsCoCartesianFibration q) (a : FinPtd.{w})
    (x : ((tupleSections q).obj ((constantTuples Y).obj a)) _⦋1⦌) (v : (nerve (Under a)) _⦋1⦌)
    (hx : ((tupleSections q).obj ((constantTuples Y).obj a)).IsInvertibleEdge x) :
    IsCoCartesianEdge (coCartesianSectionsProj q (Y.hom ▷ NFin.{w}))
      ((constantSections Y q a).app _ (x, v)) := by
  have := quasicategory_tensor_NFin B
  refine hq.isCoCartesianEdge_familiesProj _ fun k => ?_
  have e := (uncurry_eq_familiesMap (constantSections Y q a)).symm.trans
    (uncurry_constantSections Y q a)
  refine (congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom (NatTrans.congr_app e _)
    (show (Y.left ⊗ ((tupleSections q).obj ((constantTuples Y).obj a) ⊗ nerve (Under a)) :
      SSet.{w}) _⦋1⦌ from (Y.left.σ 0 k, (x, v))))).mpr ?_
  exact MarkedPair.isCoCartesianEdge_sectionFamily_of_isInvertibleEdge hq.1
    ((diagonalPoints Y a).app _ (show (Y.left ⊗ nerve (Under a) : SSet.{w}) _⦋1⦌ from
      (Y.left.σ 0 k, v))) x hx

/-- At a projection the diagonal points are the entry. -/
theorem diagonalPoints_rho (n : ℕ) (i : Fin n) :
    lift (𝟙 Y.left) (SSet.const (underVertex (FinPtd.rho.{w} n i))) ≫
        diagonalPoints Y (FinPtd.of n) =
      entryPoints ((constantTuples Y).obj (FinPtd.of n)) i := by
  refine livePoints.hom_ext ?_ rfl fun {d m} z j θ h h' => ?_
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    have hobj : FinPtd.rho.{w} n i = atLevelMap.{w} i ⟨0⟩ := funext fun j => by
      by_cases hj : j = i
      · refine (if_pos hj).trans (Eq.trans ?_ (if_pos hj).symm)
        exact (congrArg some (Subsingleton.elim (α := Fin 1) _ _)).trans
          (levelPoint?_of_eq (a := (⟨0⟩ : Level.{w})) rfl).symm
      · exact (if_neg hj).trans (if_neg hj).symm
    refine CategoryTheory.Functor.hext (fun _ => congrArg Under.mk hobj) fun _ _ _ => ?_
    have key : ∀ {p p' : Under (FinPtd.of.{w} n)} (_ : p = p') (g : p' ⟶ p') (_ : g = 𝟙 p'),
        HEq (𝟙 p) g := by
      rintro p _ rfl g rfl
      exact HEq.rfl
    exact key (congrArg Under.mk hobj) _
      (congrArg (fun g : (atLevel.{w} i).obj ⟨0⟩ ⟶ _ => g.hom) ((atLevel i).map_id _))
  · have hji : j = i := by
      obtain ⟨l, hl⟩ := h 0
      by_contra hne
      exact absurd ((if_neg hne).symm.trans hl) nofun
    subst hji
    exact (fromLevel_point ((constantTuples Y).obj (FinPtd.of n)) j
      ((aliveEnd _).app d z) θ h' fun _ => rfl).symm

/-- The transformation from the value at the identity to that at a projection. -/
theorem areNaturallyEquivalent_constantValue_associated (hq : IsCoCartesianFibration q)
    (n : ℕ) (i : Fin n)
    {F : (fibre (coCartesianSectionsProj q (Y.hom ▷ NFin.{w})) (NFin.pt n) : SSet.{w}) ⟶
      fibre (coCartesianSectionsProj q (Y.hom ▷ NFin.{w})) (NFin.pt 1)}
    (hF : IsAssociatedFunctor (coCartesianSectionsProj q (Y.hom ▷ NFin.{w})) (NFin.rho n i) F) :
    AreNaturallyEquivalent (constantValue Y q (𝟙 (FinPtd.of n)) ≫ F)
      (constantValue Y q (FinPtd.rho n i)) := by
  have := quasicategory_tensor_NFin B
  let G := (tupleSections q).obj ((constantTuples Y).obj (FinPtd.of n))
  let ε : (nerve (Under (FinPtd.of.{w} n))) _⦋1⦌ :=
    ComposableArrows.mk₁ (Under.homMk (U := Under.mk (𝟙 (FinPtd.of.{w} n)))
      (V := Under.mk (FinPtd.rho.{w} n i)) (FinPtd.rho.{w} n i) (Category.id_comp _))
  refine hF.areNaturallyEquivalent_comp_of_transformation hq.isCoCartesianFibration_familiesProj
    (h := G ◁ SSet.yonedaEquiv.symm ε ≫ constantSections Y q (FinPtd.of n)) ⟨?_, fun k => ?_⟩ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (constantSections_proj Y q _)).trans
      ((whiskerLeft_snd_assoc _ _ _).trans (congrArg (snd _ _ ≫ ·)
        ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
          (ComposableArrows.ext₁ rfl rfl
            ((Category.id_comp _).trans (Category.comp_id _)).symm))))))
  · refine (congrArg (IsCoCartesianEdge _) ?_).mpr (isCoCartesianEdge_constantSections Y hq
      (FinPtd.of n) (G.σ 0 k) ε (by
        have := quasicategory_tupleSections q hq ((constantTuples Y).obj (FinPtd.of n))
        exact (InfinityCat.isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id (X := G) k)))
    exact congrArg ((constantSections Y q (FinPtd.of n)).app _)
      (Prod.ext (const_app_one (A := (Δ[1] : SSet.{w})) k (SSet.yonedaEquiv (𝟙 Δ[1])))
        (Equiv.apply_symm_apply SSet.yonedaEquiv ε))
  · refine Eq.trans ?_ (constantValue_ι Y (𝟙 (FinPtd.of.{w} n))).symm
    rw [← Category.assoc]
    refine congrArg (· ≫ constantSections Y q (FinPtd.of n))
      (CartesianMonoidalCategory.hom_ext _ _ (by simp; exact ι₀_fst _) ?_)
    rw [Category.assoc, whiskerLeft_snd, lift_snd, ι₀_snd_assoc, SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · refine Eq.trans ?_ (constantValue_ι Y (FinPtd.rho.{w} n i)).symm
    rw [← Category.assoc]
    refine congrArg (· ≫ constantSections Y q (FinPtd.of n))
      (CartesianMonoidalCategory.hom_ext _ _ (by simp; exact ι₁_fst _) ?_)
    rw [Category.assoc, whiskerLeft_snd, lift_snd, ι₁_snd_assoc, SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

omit [Quasicategory B] in
/-- An entry of a constant tuple is the object, over one point. -/
theorem entryPoints_constantTuples_base (n : ℕ) (i : Fin n) :
    entryPoints ((constantTuples Y).obj (FinPtd.of.{w} n)) i ≫
        ((constantTuples Y).obj (FinPtd.of.{w} n)).pointsBase =
      CartesianMonoidalCategory.lift Y.hom (SSet.const (NFin.pt.{w} 1)) :=
  entryPoints_base ((constantTuples Y).obj (FinPtd.of.{w} n)) i

/-- At a projection the value is the sections on an entry, up to an isomorphism. -/
theorem exists_iso_constantValue_rho (n : ℕ) (i : Fin n) :
    ∃ Ψ : MarkedPair.sectionsOver q (lift Y.hom (SSet.const (NFin.pt 1))) ⟶
        (fibre (coCartesianSectionsProj q (Y.hom ▷ NFin.{w})) (NFin.pt 1) : SSet.{w}),
      IsIso Ψ ∧ constantValue Y q (FinPtd.rho n i) =
        MarkedPair.restriction q (entryPoints ((constantTuples Y).obj (FinPtd.of n)) i)
          (entryPoints_constantTuples_base Y n i) ≫ Ψ := by
  let u := lift Y.hom (SSet.const (NFin.pt.{w} 1))
  have hb : MarkedPair.baseAt (Y.hom ▷ NFin.{w}) (NFin.pt 1) = u :=
    (lift_whiskerRight _ _ _).trans (by rw [Category.id_comp])
  obtain ⟨Ψ, hΨ⟩ := MarkedPair.exists_restrict (q := q) (g := fst _ Δ[0] ≫ u)
    (t := stdSimplex.obj₀Equiv.symm 0) (g' := Y.hom ▷ NFin.{w}) (t' := NFin.pt 1) (𝟙 Y.left)
    (by rw [Category.id_comp, hb, MarkedPair.baseAt_fst])
  refine ⟨Ψ, MarkedPair.isIso_of_restrict_id (by rw [hb, MarkedPair.baseAt_fst]) hΨ,
    MarkedPair.sectionsAt_hom_ext ?_⟩
  let X := (constantTuples Y).obj (FinPtd.of.{w} n)
  refine Eq.trans ?_ (MarkedPair.whiskerLeft_comp_sectionFamily
    (MarkedPair.restriction_family (q := q) (entryPoints X i) (entryPoints_base X i)) hΨ).symm
  refine Eq.trans ?_ (congrArg (fun r => r ▷ _ ≫ _)
    ((diagonalPoints_rho Y n i).trans (Category.id_comp _).symm))
  have e₁ : Y.left ◁ constantValue Y q (FinPtd.rho n i) ≫
      MarkedPair.sectionFamily q (Y.hom ▷ NFin.{w}) (NFin.pt 1) =
      Y.left ◁ lift (𝟙 _) (SSet.const (underVertex (FinPtd.rho.{w} n i))) ≫
        constantFamily Y q (FinPtd.of n) := by
    refine (MonoidalClosed.uncurry_natural_left _ _).symm.trans (Eq.trans ?_
      ((MonoidalClosed.uncurry_natural_left _ _).trans
        (congrArg (_ ≫ ·) (uncurry_constantSections Y q (FinPtd.of.{w} n)))))
    exact congrArg MonoidalClosed.uncurry ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (constantValue_ι Y (FinPtd.rho.{w} n i))).trans (Category.assoc _ _ _)))
  refine e₁.trans ?_
  exact lift_const_comp_lift (diagonalPoints Y (FinPtd.of.{w} n))
    (underVertex (FinPtd.rho.{w} n i)) _

omit [Quasicategory B] in
/-- A map followed by a map to a product is the map to the product of the composites. -/
theorem comp_pi_lift {ι : Type} [Finite ι] {P Q : SSet.{w}} {f : ι → SSet.{w}} (h : P ⟶ Q)
    (p : ∀ i, Q ⟶ f i) : h ≫ Pi.lift p = Pi.lift fun i => h ≫ p i :=
  Pi.hom_ext _ _ fun i => by simp

omit [Quasicategory B] in
/-- A map to a product followed by a product of maps. -/
theorem pi_lift_comp_map {ι : Type} [Finite ι] {P : SSet.{w}} {f g : ι → SSet.{w}}
    (p : ∀ i, P ⟶ f i) (Ψ : ∀ i, f i ⟶ g i) :
    Pi.lift p ≫ Limits.Pi.map Ψ = Pi.lift fun i => p i ≫ Ψ i :=
  Pi.hom_ext _ _ fun i => by simp

/-- **The sections on constant tuples are the fibres of the sections on the object.** -/
theorem isEquivalence_constantValue_id (hq : IsCoCartesianFamily q) (a : FinPtd.{w}) :
    IsEquivalence (constantValue Y q (𝟙 a)) := by
  obtain ⟨n⟩ := a
  have := quasicategory_tensor_NFin B
  let p := coCartesianSectionsProj q (Y.hom ▷ NFin.{w})
  have := hq.1.isCoCartesianFibration_familiesProj (g := Y.hom ▷ NFin.{w})
  have : InnerFibration p := this.1
  have : Quasicategory (fibre p (NFin.pt 1) : SSet.{w}) := quasicategory_fibre _ _
  obtain ⟨F, hF, hFe⟩ := (hq.isSymmetricMonoidal_sections Y.hom).segal n
  choose Ψ hΨ hv using exists_iso_constantValue_rho Y (q := q) n
  let X := (constantTuples Y).obj (FinPtd.of.{w} n)
  have hR : IsEquivalence (Pi.lift fun i => constantValue Y q (FinPtd.rho n i)) := by
    have e : (Pi.lift fun i => constantValue Y q (FinPtd.rho n i)) =
        (Pi.lift fun i => MarkedPair.restriction q (entryPoints X i) (entryPoints_base X i)) ≫
          Limits.Pi.map Ψ :=
      (congrArg Pi.lift (funext hv)).trans (pi_lift_comp_map _ Ψ).symm
    rw [e]
    refine (hq.isEquivalence_pi_restriction_entryPoints X).comp (isEquivalence_piMap Ψ fun i => ?_)
    have := MarkedPair.quasicategory_sectionsOver hq.1.1 (lift Y.hom (SSet.const (NFin.pt.{w} 1)))
    have := hΨ i
    exact isEquivalence_of_isIso (Ψ i)
  have h : AreNaturallyEquivalent (Pi.lift fun i => constantValue Y q (FinPtd.rho n i))
      (constantValue Y q (𝟙 (FinPtd.of n)) ≫ Pi.lift F) := by
    have e : constantValue Y q (𝟙 (FinPtd.of n)) ≫ Pi.lift F =
        Pi.lift fun i => constantValue Y q (𝟙 (FinPtd.of n)) ≫ F i :=
      comp_pi_lift _ F
    exact (congrArg (AreNaturallyEquivalent _) e).mpr (AreNaturallyEquivalent.pi_lift fun i =>
      (areNaturallyEquivalent_constantValue_associated Y hq.1 n i (hF i)).symm)
  exact IsEquivalence.of_comp_right hFe (hR.of_areNaturallyEquivalent h)

end InfinityCat.PointedTuple
