import Canon.InfinityCat.GammaClassifyingDiagram
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.Segal.UnderlyingCriterion
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.FreeLinear.TrivialFibrationEquivalence

/-!
# Evaluation of the sections over the pointed maps out of `⟨m⟩`

For a coCartesian fibration `q` over pointed finite sets, evaluation at the identity of `⟨m⟩` is a
trivial fibration from the coCartesian sections over the pointed maps out of `⟨m⟩` to the fibre
over `⟨m⟩`, and precomposition with a pointed map becomes the functor associated to it.  For a
symmetric monoidal infinity-category the Segal maps of the sections are therefore equivalences.

## Main results

* `FurtherTheory.rlp_gammaSectionsEval`
* `FurtherTheory.areNaturallyEquivalent_map_gammaSectionsEval`
* `FurtherTheory.isEquivalence_segal_gammaSections`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat InfinityCat
open SSet

namespace FurtherTheory

variable {C : SSet.{u}} (q : C ⟶ NFin.{u})

/-- The identity of `⟨m⟩`, as a pointed map out of `⟨m⟩`. -/
abbrev identityArrow (m : SegalGamma) : (gammaUnder.{u}.obj (op m)) _⦋0⦌ :=
  nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m)))

/-- The value of a section at the identity of `⟨m⟩` lies over `⟨m⟩`. -/
theorem eval_identityArrow_comp (m : SegalGamma) :
    coCartesianSectionsEval q (gammaUnderTarget m) (identityArrow m) ≫ q =
      SSet.const (NFin.pt.{u} m) := by
  rw [coCartesianSectionsEval_comp, gammaUnderTarget, ← Category.assoc, lift_fst, SSet.const_comp]
  rfl

/-- Evaluation at the identity of `⟨m⟩`, into the fibre over `⟨m⟩`. -/
noncomputable def gammaSectionsEval (m : SegalGamma) :
    (gammaSections q).obj m ⟶ (fibre q (NFin.pt.{u} m) : SSet.{u}) :=
  Subcomplex.lift (coCartesianSectionsEval q (gammaUnderTarget m) (identityArrow m))
    (range_le_fibre q _ _ (eval_identityArrow_comp q m))

/-- Evaluation into the fibre is evaluation. -/
theorem gammaSectionsEval_ι (m : SegalGamma) :
    gammaSectionsEval q m ≫ (fibre q (NFin.pt.{u} m)).ι =
      coCartesianSectionsEval q (gammaUnderTarget m) (identityArrow m) :=
  rfl

variable {q}

/-- For a coCartesian fibration evaluation at the identity is a trivial fibration. -/
theorem rlp_gammaSectionsEval (hq : IsCoCartesianFibration q) (m : SegalGamma) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (gammaSectionsEval q m) := by
  have hpt : lift (SSet.const (identityArrow m)) (𝟙 (𝟙_ SSet.{u})) ≫ gammaUnderTarget m =
      SSet.const (NFin.pt.{u} m) := by
    rw [gammaUnderTarget, ← Category.assoc, lift_fst, SSet.const_comp]
    rfl
  have w : (fibre q (NFin.pt.{u} m)).ι ≫ q =
      toUnit _ ≫ lift (SSet.const (identityArrow m)) (𝟙 (𝟙_ SSet.{u})) ≫ gammaUnderTarget m := by
    rw [hpt, SSet.comp_const]
    exact fibre_ι_comp q _
  have sq : IsPullback (fibre q (NFin.pt.{u} m)).ι (toUnit _) q
      (lift (SSet.const (identityArrow m)) (𝟙 (𝟙_ SSet.{u})) ≫ gammaUnderTarget m) :=
    IsPullback.mk' w (fun _ _ _ h _ => (cancel_mono (fibre q (NFin.pt.{u} m)).ι).1 h)
      fun T a b hab => by
        rw [hpt, SSet.comp_const] at hab
        exact ⟨Subcomplex.lift a (range_le_fibre q _ a hab), Subcomplex.lift_ι _ _,
          toUnit_unique _ _⟩
  obtain ⟨e, -, he, hrlp⟩ := hq.exists_evaluation_trivialFibration
    (P := Under (FinPtd.ofGamma.{u}.obj m)) (g := gammaUnderTarget m) Under.mkIdInitial sq
  have : e = gammaSectionsEval q m :=
    (cancel_mono (fibre q (NFin.pt.{u} m)).ι).1 (he.trans (gammaSectionsEval_ι q m).symm)
  exact this ▸ hrlp

/-- The sections over the pointed maps out of `⟨m⟩` form a quasicategory. -/
theorem quasicategory_gammaSections (hq : IsCoCartesianFibration q) (m : SegalGamma) :
    Quasicategory ((gammaSections q).obj m) := by
  have := hq.1
  have := quasicategory_fibre q (NFin.pt.{u} m)
  exact quasicategory_of_rlp (rlp_gammaSectionsEval hq m)

/-- The family of sections over a source, read over the target by precomposition. -/
theorem uncurry_gammaSectionsMap {m k : SegalGamma} (f : m ⟶ k) :
    MonoidalClosed.uncurry (((gammaSections q).map f ≫
        (coCartesianSections q (gammaUnderTarget k)).ι) ≫ fst _ _) =
      gammaUnder.{u}.map f.op ▷ _ ≫
        MonoidalClosed.uncurry ((coCartesianSections q (gammaUnderTarget m)).ι ≫ fst _ _) := by
  rw [← MonoidalClosed.uncurry_pre_app]
  refine congrArg MonoidalClosed.uncurry ?_
  show (gammaSectionsMap q f ≫ _) ≫ _ = _
  rw [gammaSectionsMap_ι, Category.assoc, whiskerRight_fst, Category.assoc]

/-- Precomposition with a pointed map is, through evaluation, a functor associated to the map. -/
theorem areNaturallyEquivalent_map_gammaSectionsEval (hq : IsCoCartesianFibration q)
    {m k : SegalGamma} (f : m ⟶ k)
    {F : (fibre q (NFin.pt.{u} m) : SSet.{u}) ⟶ fibre q (NFin.pt.{u} k)}
    (hF : IsAssociatedFunctor q (nerve.edgeMk (FinPtd.ofGamma.{u}.map f)) F) :
    AreNaturallyEquivalent ((gammaSections q).map f ≫ gammaSectionsEval q k)
      (gammaSectionsEval q m ≫ F) := by
  obtain ⟨h, hh, h₀, h₁⟩ := hF
  -- the edge of the pointed maps out of `⟨m⟩` from the identity to `f`
  let u : (gammaUnder.{u}.obj (op m)) _⦋1⦌ := ComposableArrows.mk₁
    (Under.homMk (FinPtd.ofGamma.{u}.map f) (Category.id_comp _) :
      Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m)) ⟶ Under.mk (FinPtd.ofGamma.{u}.map f))
  let S : SSet.{u} := (coCartesianSections q (gammaUnderTarget m) : SSet.{u})
  let fam : gammaUnder.{u}.obj (op m) ⊗ S ⟶ C :=
    MonoidalClosed.uncurry ((coCartesianSections q (gammaUnderTarget m)).ι ≫ fst _ _)
  let G : S ⊗ Δ[1] ⟶ C := (β_ _ _).hom ≫ SSet.yonedaEquiv.symm u ▷ S ≫ fam
  have hfam : fam ≫ q = fst _ _ ≫ gammaUnderForget m := by
    have h := uncurry_coCartesianSections_comp (q := q) (g := gammaUnderTarget m) (𝟙 S)
    simp only [S, Category.id_comp] at h
    refine h.trans ?_
    exact whiskerLeft_fst_assoc _ _ _
  let E : S ⟶ (fibre q (nerveEquiv.symm (FinPtd.ofGamma.{u}.obj m)) : SSet.{u}) :=
    gammaSectionsEval q m
  refine Straightening.areNaturallyEquivalent_of_transformations hq
    (f := (nerve.edgeMk (FinPtd.ofGamma.{u}.map f)).edge)
    (nerve.edgeMk (FinPtd.ofGamma.{u}.map f)).tgt_eq
    (G := G) (G' := E ▷ Δ[1] ≫ h) ⟨?_, fun z => ?_⟩
    ⟨?_, fun z => ?_⟩ ?_ ?_ ?_
  · have hu : SSet.yonedaEquiv.symm u ≫ gammaUnderForget m =
        SSet.yonedaEquiv.symm ((nerve.edgeMk (FinPtd.ofGamma.{u}.map f)).edge) := by
      refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
      exact ComposableArrows.ext₁ rfl rfl
        ((Category.comp_id (FinPtd.ofGamma.{u}.map f)).symm.trans (Category.id_comp _).symm)
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hfam Δ)
      (((SSet.yonedaEquiv.symm u).app Δ s.2, s.1) : (gammaUnder.{u}.obj (op m) ⊗ S).obj Δ)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hu Δ) s.2)
  · have h' := isCoCartesianEdge_uncurry_coCartesianSections (q := q) (g := gammaUnderTarget m)
      (𝟙 S) u z
    simp only [S, Category.id_comp] at h'
    refine (congrArg (IsCoCartesianEdge q) ?_).mp h'
    change fam.app _ (u, S.σ 0 z) = fam.app _ ((SSet.yonedaEquiv.symm u).app _
      (SSet.yonedaEquiv (𝟙 Δ[1])), (SSet.const z : Δ[1] ⟶ S).app _ (SSet.yonedaEquiv (𝟙 Δ[1])))
    exact congrArg (fam.app _) (Prod.ext (Equiv.apply_symm_apply SSet.yonedaEquiv u).symm
      (const_app_one (A := Δ[1]) z _).symm)
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hh.1 Δ) ((E.app Δ s.1, s.2) :
      ((fibre q (nerveEquiv.symm (FinPtd.ofGamma.{u}.obj m)) : SSet.{u}) ⊗ Δ[1]).obj Δ)
  · refine (congrArg (IsCoCartesianEdge q) ?_).mp (hh.2 (E.app _ z))
    refine congrArg (h.app (op ⦋1⦌)) (Prod.ext ?_ rfl)
    refine (const_app_one (A := Δ[1]) (E.app _ z) (SSet.yonedaEquiv (𝟙 Δ[1]))).trans ?_
    refine (σ_naturality_apply E 0 z).symm.trans ?_
    exact congrArg (E.app _) (const_app_one (A := Δ[1]) z (SSet.yonedaEquiv (𝟙 Δ[1]))).symm
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ Δ) (E.app Δ s)).symm
    refine congrArg (fam.app Δ) (Prod.ext ?_ rfl)
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      (u.map_id 0).trans ((Category.id_comp _).trans (Category.id_comp _)).symm
  · have hev : (gammaSections q).map f ≫
        coCartesianSectionsEval q (gammaUnderTarget k) (identityArrow k) =
        lift (SSet.const (identityArrow k)) (𝟙 S) ≫ gammaUnder.{u}.map f.op ▷ S ≫ fam := by
      refine Eq.trans ?_ (congrArg (lift (SSet.const (identityArrow k)) (𝟙 S) ≫ ·)
        (uncurry_gammaSectionsMap (q := q) f))
      refine Eq.trans ?_ (congrArg (lift (SSet.const (identityArrow k)) (𝟙 S) ≫ ·)
        ((congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)).trans
          (MonoidalClosed.uncurry_natural_left _ _))).symm
      exact comp_lift_const_assoc _ _ _
    refine Eq.trans ?_ hev.symm
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_)
    refine congrArg (fam.app Δ) (Prod.ext ?_ rfl)
    refine (CategoryTheory.Functor.ext (fun _ => congrArg Under.mk (Category.comp_id _).symm)
      fun _ _ _ => ?_)
    refine (u.map_id 1).trans ?_
    show 𝟙 _ = eqToHom _ ≫ (Under.map (FinPtd.ofGamma.{u}.map f)).map
      (𝟙 (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj k)))) ≫ eqToHom _
    rw [CategoryTheory.Functor.map_id]
    refine Eq.trans (eqToHom_trans (C := Under (FinPtd.ofGamma.{u}.obj m))
      (congrArg Under.mk (Category.comp_id (FinPtd.ofGamma.{u}.map f)).symm)
      (congrArg Under.mk (Category.comp_id (FinPtd.ofGamma.{u}.map f)))).symm
      (congrArg (eqToHom _ ≫ ·) (Category.id_comp _).symm)
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ Δ) (E.app Δ s)

/-- The Segal morphisms are the maps `ρ^β`. -/
theorem ofGamma_map_segalMorphism (m : ℕ) (β : Fin m) :
    FinPtd.ofGamma.{u}.map (SegalGamma.segalMorphism m β) = FinPtd.rho.{u} m β := by
  funext i
  by_cases h : i = β
  · subst h
    refine (dif_neg ?_).trans (Eq.trans ?_ (if_pos rfl).symm)
    · exact fun e => absurd ((if_pos rfl).symm.trans e) (by decide)
    · exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  · exact (dif_pos (if_neg fun e => h (Fin.succ_injective _ (Fin.ext e)))).trans (if_neg h).symm

/-- For a coCartesian fibration evaluation at the identity is an equivalence of quasicategories. -/
theorem isEquivalence_gammaSectionsEval (hq : IsCoCartesianFibration q) (m : SegalGamma) :
    IsEquivalence (gammaSectionsEval q m) := by
  have := hq.1
  have := quasicategory_gammaSections hq m
  exact isEquivalence_of_trivialFibration _ fun k =>
    rlp_gammaSectionsEval hq m _ (MorphismProperty.monomorphisms.infer_property _)

/-- For a symmetric monoidal infinity-category the Segal maps of the sections are equivalences. -/
theorem isEquivalence_segal_gammaSections (hq : InfinityCat.IsSymmetricMonoidal q) (m : ℕ) :
    IsEquivalence (Pi.lift fun β : Fin m =>
      (gammaSections q).map (SegalGamma.segalMorphism m β)) := by
  obtain ⟨F, hF, hE⟩ := hq.segal m
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have := quasicategory_gammaSections hc ((1 : ℕ) : SegalGamma)
  have ha := (isEquivalence_gammaSectionsEval hc (m : SegalGamma)).comp hE
  have hb : IsEquivalence (Limits.Pi.map fun _ : Fin m =>
      gammaSectionsEval q ((1 : ℕ) : SegalGamma)) :=
    IsEquivalence.piMap (fun _ => isEquivalence_gammaSectionsEval hc _)
      (quasicategory_pi _) (quasicategory_pi _)
  refine hb.of_comp_right (ha.of_areNaturallyEquivalent ?_)
  have e₁ : gammaSectionsEval q (m : SegalGamma) ≫ Pi.lift F =
      Pi.lift fun β => gammaSectionsEval q (m : SegalGamma) ≫ F β :=
    Pi.hom_ext _ _ fun β => by simp
  have e₂ : (Pi.lift fun β : Fin m => (gammaSections q).map (SegalGamma.segalMorphism m β)) ≫
      Limits.Pi.map (fun _ : Fin m => gammaSectionsEval q ((1 : ℕ) : SegalGamma)) =
      Pi.lift fun β => (gammaSections q).map (SegalGamma.segalMorphism m β) ≫
        gammaSectionsEval q _ :=
    Pi.hom_ext _ _ fun β => by simp
  rw [e₁, e₂]
  refine AreNaturallyEquivalent.pi_lift fun β =>
    (areNaturallyEquivalent_map_gammaSectionsEval hc (SegalGamma.segalMorphism m β) ?_).symm
  rw [ofGamma_map_segalMorphism]
  exact hF β

end FurtherTheory
