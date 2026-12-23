import Canon.Lemmas.InfinityCat.LeftModuleFamily.Evaluation
import Canon.Lemmas.InfinityCat.ModuleUnit.MarkedMaps
import Canon.Lemmas.InfinityCat.NervePairArrow
import Canon.Lemmas.InfinityCat.TensorPairingExistence.ModuleArrows
import Canon.Lemmas.InfinityCat.TensorPairingExistence.TensorFamily

/-!
# The families of the pairing exist

For a module `(s, r)` over a symmetric monoidal infinity-category, a family of objects is the end of
natural coCartesian edges over maps of sets that send no point to the marked one, with any
coCartesian edges of `q` as images.  So a left module and an object of the module have a family
`(c, A, …, A, N, m)`: the two maps that forget the steps and then the left module are of that kind
(Lurie, *Higher algebra*, Definition 4.5.1.3).

## Main results

* `InfinityCat.IsCommutativeModule.exists_hasCoCartesianEdges`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  MorphismProperty
open MonoidalClosed

namespace InfinityCat

variable {C C' D E : Type u} [Category.{0} C] [Category.{0} C'] [Category.{0} D] [Category.{0} E]

/-- Transformations of functors of two variables with the same components give the same family
of edges. -/
theorem nervePairArrow_congr {F G F' G' : C × D ⥤ E} {α : F ⟶ G} {β : F' ⟶ G'} (hF : F = F')
    (hG : G = G') (h : ∀ x, HEq (α.app x) (β.app x)) : nervePairArrow α = nervePairArrow β := by
  subst hF hG
  exact congrArg nervePairArrow (NatTrans.ext (funext fun x => eq_of_heq (h x)))

/-- The map of a functor of two variables followed by the edges of a transformation. -/
theorem nervePairMap_comp_curry {F : C × D ⥤ C'} {H K : C' ⥤ E} (α : H ⟶ K) :
    nervePairMap F ≫ curry (lift (snd _ _) (fst _ _) ≫ nerveHomotopy α) =
      nervePairArrow (Functor.whiskerLeft F α) := by
  refine (curry_natural_left _ _).symm.trans (congrArg curry ?_)
  rw [← whiskerRight_nerveMap_comp_nerveHomotopy]
  rfl

/-- A functor that uses the first variable alone. -/
theorem nervePairMap_fst (F : C ⥤ E) :
    nervePairMap (CategoryTheory.Prod.fst C D ⋙ F) = snd _ _ ≫ nerveMap F :=
  rfl

/-- The map of a functor of two variables after a functor in the first variable. -/
theorem whiskerLeft_nervePairMap (A : C' ⥤ C) (F : C × D ⥤ E) :
    (nerve D ◁ nerveMap A) ≫ nervePairMap F = nervePairMap (A.prod (𝟭 D) ⋙ F) :=
  rfl

/-- The map of a functor of two variables followed by a functor. -/
theorem nervePairMap_comp {E' : Type u} [Category.{0} E'] (F : C × D ⥤ E) (P : E ⥤ E') :
    nervePairMap F ≫ nerveMap P = nervePairMap (F ⋙ P) :=
  rfl

namespace MarkedPos

/-- Renaming the marked points commutes with adding a block at a point that is kept. -/
theorem sumMap_relabel {a b c d : ℕ} (f : Fin a → MarkedPos (Fin 2) c)
    (g : Fin b → MarkedPos Unit d) (φ : Fin 2 → Option Unit) (hφ : φ 0 = some ())
    (i : Fin (a + b)) :
    (sumMap (0 : Fin 2) f g i).relabel φ = sumMap () (fun j => (f j).relabel φ) g i := by
  induction i using Fin.addCases with
  | left j =>
    rcases h : f j with _ | x | l
    · simp [sumMap, h, relabel, mapElem]
    · rcases hx : φ x with _ | _ <;> simp [sumMap, h, hx, relabel, mapElem]
    · simp [sumMap, h, relabel, mapElem]
  | right k => rcases h : g k with _ | x | l <;> simp [sumMap, h, hφ, relabel, mapElem]

/-- Keeping the first block, as a pointed map. -/
theorem elem?_fstPartPos (m n : ℕ) (i : Fin (m + n)) :
    fstPart m n i = (fstPartPos Unit m n i).elem? := by
  induction i using Fin.addCases with
  | left j => simp [fstPart, fstPartPos, elem?]
  | right k => simp [fstPart, fstPartPos, elem?]

/-- Forgetting the last point sends no point to the marked one. -/
theorem sendLast_base_ne_marked {n : ℕ} (i : Fin (n + 1)) :
    sendLast (base : MarkedPos Unit n) i ≠ marked () := by
  induction i using Fin.lastCases <;> simp [sendLast]

/-- Keeping the first block sends no point to the marked one. -/
theorem fstPartPos_ne_marked {m n : ℕ} (i : Fin (m + n)) :
    fstPartPos Unit m n i ≠ marked () := by
  induction i using Fin.addCases <;> simp [fstPartPos]

end MarkedPos

namespace MarkedFin

/-- Renaming the marked points commutes with adding the steps at a point that is kept. -/
theorem addSteps_relabel (φ : Fin 2 → Option Unit) (hφ : φ 0 = some ()) :
    addSteps.{u} (0 : Fin 2) ⋙ relabel φ =
      (relabel φ).prod (𝟭 (DeltaN.{u} 1)ᵒᵖ) ⋙ addSteps () :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (funext (MarkedPos.sumMap_relabel f.1 (cut.map f.2) φ hφ))

/-- The sets with added steps, the steps added at a point that is kept and then forgotten with
the other marked points. -/
theorem addSteps_relabel_collapse (φ : Fin 2 → Option Unit) (hφ : φ 0 = some ()) :
    (relabel φ).prod (𝟭 (DeltaN.{u} 1)ᵒᵖ) ⋙ addSteps.{u} () ⋙ collapse =
      addSteps.{u} (0 : Fin 2) ⋙ collapse := by
  rw [← Functor.assoc, ← addSteps_relabel φ hφ, Functor.assoc, relabel_collapse]

end MarkedFin

namespace pairingPairs

open MarkedFin

/-- Renaming after the sets with added steps. -/
theorem relabel_uncurry_addSteps (φ : Fin 2 → Option Unit) (hφ : φ 0 = some ()) :
    (NDelta.{u} 1 ◁ NMarked.relabel φ) ≫ uncurry (NMarked.addSteps.{u} ()) =
      nervePairMap (MarkedFin.addSteps (0 : Fin 2)) ≫ NMarked.relabel φ := by
  rw [leftModuleFamily.uncurry_addSteps]
  exact (whiskerLeft_nervePairMap _ _).trans
    ((congrArg nervePairMap (addSteps_relabel φ hφ).symm).trans (nervePairMap_comp _ _).symm)

/-- Forgetting the further point is forgetting the marked point of the set in which the second
marked point is forgotten, as pointed sets. -/
theorem forgetPromoted_collapse :
    nervePairArrow (Functor.whiskerLeft (addSteps.{u} (0 : Fin 2)) forgetPromoted) ≫
        (ihom (Δ[1] : SSet.{u})).map NMarked.collapse =
      ((NDelta.{u} 1 ◁ NMarked.relabel NMarked.keepFst) ≫ uncurry (NMarked.addSteps ())) ≫
        NMarked.forgetMarkedArrow := by
  rw [relabel_uncurry_addSteps _ (by simp [NMarked.keepFst]), ← nervePairMap_comp_curry]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (nervePairMap (MarkedFin.addSteps (0 : Fin 2)) ≫ ·) ?_
  refine (curry_natural_right _ _).symm.trans
    (Eq.trans (congrArg curry ?_) (curry_natural_left _ _))
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) NMarked.forgetPromoted_collapse).trans ?_)
  rfl

/-- Merging and forgetting the further point agree as pointed sets. -/
theorem mergePromoted_collapse :
    nervePairArrow (Functor.whiskerLeft (addSteps.{u} (0 : Fin 2)) mergePromoted) ≫
        (ihom (Δ[1] : SSet.{u})).map NMarked.collapse =
      nervePairArrow (Functor.whiskerLeft (addSteps.{u} (0 : Fin 2)) forgetPromoted) ≫
        (ihom (Δ[1] : SSet.{u})).map NMarked.collapse := by
  rw [← nervePairMap_comp_curry, ← nervePairMap_comp_curry]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (nervePairMap (MarkedFin.addSteps (0 : Fin 2)) ≫ ·) ?_
  refine (curry_natural_right _ _).symm.trans
    (Eq.trans (congrArg curry ?_) (curry_natural_right _ _))
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) NMarked.mergePromoted_collapse).trans (Category.assoc _ _ _).symm)

/-- Forgetting the steps glued to the first marked point is forgetting the steps glued to the one
marked point, as pointed sets. -/
theorem forgetStepsRight_collapse (φ : Fin 2 → Option Unit) (hφ : φ 0 = some ()) :
    (NDelta.{u} 1 ◁ NMarked.relabel φ) ≫ nervePairArrow (forgetSteps.{u} ()) =
      nervePairArrow forgetStepsRight.{u} ≫ (ihom (Δ[1] : SSet.{u})).map NMarked.collapse :=
  (whiskerLeft_nervePairArrow _ _).trans (Eq.trans (nervePairArrow_congr
    (β := Functor.whiskerRight forgetStepsRight.{u} collapse)
    ((addSteps_relabel_collapse φ hφ).trans (by rw [Functor.assoc, relabel_collapse]))
    (by
      change CategoryTheory.Prod.fst _ _ ⋙ MarkedFin.relabel φ ⋙ collapse =
        CategoryTheory.Prod.fst _ _ ⋙ MarkedFin.relabel NMarked.keepSnd ⋙ collapse
      rw [relabel_collapse, relabel_collapse])
    fun x => heq_of_eq (funext (MarkedPos.elem?_fstPartPos x.1.card (cut.obj x.2).card)))
    (nervePairArrow_map _ _).symm)

/-- Keeping only the steps does not see which marked points are kept. -/
theorem keepSteps_relabel (φ ψ : Fin 2 → Option Unit) (hφ : φ 0 = some ()) (hψ : ψ 0 = some ()) :
    (NDelta.{u} 1 ◁ NMarked.relabel φ) ≫ nervePairArrow (keepSteps.{u} ()) =
      (NDelta.{u} 1 ◁ NMarked.relabel ψ) ≫ nervePairArrow (keepSteps.{u} ()) :=
  (whiskerLeft_nervePairArrow _ _).trans (Eq.trans (nervePairArrow_congr
    ((addSteps_relabel_collapse φ hφ).trans (addSteps_relabel_collapse ψ hψ).symm)
    rfl fun _ => HEq.rfl) (whiskerLeft_nervePairArrow _ _).symm)

/-- The edge of a transformation between functors to the sets with one marked point sends no
point to the marked one if no component does. -/
theorem ne_marked_of_app {F G : C × D ⥤ MarkedFin.{u} Unit} {α : F ⟶ G}
    (h : ∀ x i, α.app x i ≠ MarkedPos.marked ()) (w : (nerve D ⊗ nerve C : SSet.{u}) _⦋0⦌)
    (m n : ℕ) (f : (MarkedFin.of m : MarkedFin.{u} Unit) ⟶ MarkedFin.of n)
    (hf : ihomEdge ((nervePairArrow α).app _ w) = (nerve.edgeMk f).edge) (i : Fin m) :
    f i ≠ MarkedPos.marked () := by
  obtain ⟨d, c⟩ := w
  obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective d
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective c
  have e : ComposableArrows.mk₁ (α.app (c, d)) = ComposableArrows.mk₁ f :=
    (ihomEdge_nervePairArrow α c d).symm.trans hf
  exact cast (congrArg (fun P : ComposableArrows (MarkedFin.{u} Unit) 1 =>
    ∀ j : Fin (P.obj 0).card, (P.map' 0 1 (by omega) (by omega)) j ≠ MarkedPos.marked ()) e)
    (h (c, d)) i

/-- Forgetting the further point sends no point to the marked one. -/
theorem forgetPromoted_ne_marked (x : MarkedFin.{u} (Fin 2) × (DeltaN.{u} 1)ᵒᵖ) (i) :
    (Functor.whiskerLeft (addSteps.{u} (0 : Fin 2)) forgetPromoted).app x i ≠
      MarkedPos.marked () :=
  MarkedPos.sendLast_base_ne_marked i

/-- Forgetting the steps sends no point to the marked one. -/
theorem forgetStepsRight_ne_marked (x : MarkedFin.{u} (Fin 2) × (DeltaN.{u} 1)ᵒᵖ) (i) :
    forgetStepsRight.{u}.app x i ≠ MarkedPos.marked () :=
  MarkedPos.fstPartPos_ne_marked i

end pairingPairs

variable {V M : SSet.{u}} (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

namespace algebraModules

/-- The two edges of a left module in `q` have coCartesian values. -/
theorem isCoCartesianEdge_edges (x : (NDelta.{u} 1 ⊗ algebraModules q A : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge q (ihomEdge ((markedEdge q A).app _ x)) ∧
      IsCoCartesianEdge q (ihomEdge ((coefficientEdge q A).app _ x)) :=
  ⟨(vertex_mem_fullSubcomplex_iff _).1
      ((pullback.fst _ _ : selfModule q ⟶ _).app _ ((evaluation q A).app _ x).1).2,
    (vertex_mem_fullSubcomplex_iff _).1
      (((uncurry (leftModuleData.edges q (selfModule.toBase q) (selfModule.toAlgebra q) A)).app _
        ((NDelta.{u} 1 ◁ (leftModuleVertices q (selfModule.toBase q) (selfModule.toAlgebra q) A).ι
          ).app _ x)).2).2⟩

/-- The edge that forgets the marked entry lies over forgetting the marked point after adding the
steps. -/
theorem markedEdge_map :
    markedEdge q A ≫ (ihom (Δ[1] : SSet.{u})).map q =
      ((NDelta.{u} 1 ◁ leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A) ≫
        uncurry (NMarked.addSteps ())) ≫ NMarked.forgetMarkedArrow := by
  have hc : selfModule.arrow q ≫ (ihom (Δ[1] : SSet.{u})).map q =
      selfModule.toBase q ≫ NMarked.forgetMarkedArrow :=
    (Category.assoc _ _ _).trans pullback.condition
  rw [markedEdge, evaluation, Category.assoc, Category.assoc, hc,
    ← leftModuleFamily.evaluation_fst_comp (q := q) (s := selfModule.toBase q)
      (r := selfModule.toAlgebra q) (A := A)]
  simp only [Category.assoc]

/-- The edge to the coefficients lies over forgetting the steps, starts at the end of the edge
that forgets the marked entry and ends at the coefficients. -/
theorem coefficientEdge_sides :
    coefficientEdge q A ≫ (ihom (Δ[1] : SSet.{u})).map q =
        (NDelta.{u} 1 ◁
            leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A) ≫
          nervePairArrow (MarkedFin.forgetSteps ()) ∧
      coefficientEdge q A ≫ arrowEnd V 0 = markedEdge q A ≫ arrowEnd V 1 ∧
      coefficientEdge q A ≫ arrowEnd V 1 =
        snd _ _ ≫
          leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A := by
  have h := (congrArg (· ≫ snd _ _) (leftModuleFamily.evaluation_edges (q := q)
    (s := selfModule.toBase q) (r := selfModule.toAlgebra q) (A := A))).trans (lift_snd _ _)
  simp only [Category.assoc, tensorHom_snd] at h
  refine ⟨?_, ?_, ?_⟩
  · have := (congrArg (· ≫ snd _ _ ≫ fst _ _) h).trans
      ((lift_snd_assoc _ _ _).trans (lift_fst _ _))
    simp only [Category.assoc, lift_snd_assoc, lift_fst] at this
    exact this
  · have := (congrArg (· ≫ fst _ _) h).trans (lift_fst _ _)
    simp only [Category.assoc, lift_fst] at this
    exact this.trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm)
  · have := (congrArg (· ≫ snd _ _ ≫ snd _ _) h).trans
      ((lift_snd_assoc _ _ _).trans (lift_snd _ _))
    simp only [Category.assoc, lift_snd_assoc, lift_snd] at this
    exact this

end algebraModules

namespace pairingPairs

/-- The left module of a pair lies over forgetting the second marked point. -/
theorem module_toBase :
    module q s r A ≫ leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A =
      set q s r A ≫ NMarked.relabel NMarked.keepFst :=
  bilinearDomain.fstVar_comp _ _ s r

/-- The object of a pair lies over forgetting the first marked point and over the image of the
left module. -/
theorem object_comp :
    object q s r A ≫ s = set q s r A ≫ NMarked.relabel NMarked.keepSnd ∧
      object q s r A ≫ r = module q s r A ≫
        leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A :=
  ⟨bilinearDomain.sndVar_comp _ _ s r, bilinearDomain.sndVar_comp_algebra _ _ s r⟩

end pairingPairs

namespace HasCoCartesianEdges

variable {q s r} {K L : SSet.{u}} {F G : K ⟶ M}
  {φ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)}
  {e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj V}

/-- The ends of natural coCartesian edges lie over the ends of their maps of sets. -/
theorem comp_base (h : HasCoCartesianEdges s r F G φ e) :
    F ≫ s = φ ≫ arrowEnd _ 0 ∧ G ≫ s = φ ≫ arrowEnd _ 1 := by
  obtain ⟨ε, -, rfl, rfl, rfl, -⟩ := h
  simp only [Category.assoc, map_arrowEnd, and_self]

/-- The ends of natural coCartesian edges lie over the ends of their images. -/
theorem comp_algebra (h : HasCoCartesianEdges s r F G φ e) :
    F ≫ r = e ≫ arrowEnd V 0 ∧ G ≫ r = e ≫ arrowEnd V 1 := by
  obtain ⟨ε, -, rfl, rfl, -, rfl⟩ := h
  simp only [Category.assoc, map_arrowEnd, and_self]

/-- Natural coCartesian edges can be taken along a map of parameters. -/
theorem precomp (h : HasCoCartesianEdges s r F G φ e) (w : L ⟶ K) :
    HasCoCartesianEdges s r (w ≫ F) (w ≫ G) (w ≫ φ) (w ≫ e) := by
  obtain ⟨ε, hε, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨w ≫ ε, fun x => hε _, Category.assoc _ _ _, Category.assoc _ _ _, Category.assoc _ _ _,
    Category.assoc _ _ _⟩

end HasCoCartesianEdges

variable {q s r}

/-- **Every family is the end of natural coCartesian edges** over maps that send no point to the
marked one, with given coCartesian images in `q`. -/
theorem IsCommutativeModule.exists_hasCoCartesianEdges {W K : SSet.{u}} [Quasicategory W]
    (h : IsCommutativeModule q s r) {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)}
    (hg : ∀ (w : W _⦋0⦌) (m n : ℕ) (f : (MarkedFin.of m : MarkedFin.{u} Unit) ⟶ MarkedFin.of n),
      ihomEdge (g.app _ w) = (nerve.edgeMk f).edge → ∀ i, f i ≠ MarkedPos.marked ())
    (τ : K ⟶ W) (y : K ⟶ (ihom (Δ[1] : SSet.{u})).obj V) (m : K ⟶ M)
    (hy : y ≫ (ihom (Δ[1] : SSet.{u})).map q =
      τ ≫ g ≫ (ihom (Δ[1] : SSet.{u})).map NMarked.collapse)
    (hyc : ∀ x : K _⦋0⦌, IsCoCartesianEdge q (ihomEdge (y.app _ x)))
    (hm : m ≫ s = τ ≫ g ≫ arrowEnd (NMarked.{u} Unit) 1) (hmr : m ≫ r = y ≫ arrowEnd V 1) :
    ∃ F : K ⟶ M, HasCoCartesianEdges s r F m (τ ≫ g) y := by
  have hb : ∀ {X : SSet.{u}} (f f' : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ X), f = f' :=
    fun f f' => SSet.Subcomplex.isInitialBot.hom_ext f f'
  obtain ⟨σ, -, hσs, hσr, hσm, hσc⟩ := h.exists_arrows hg (⊥ : K.Subcomplex).ι τ y m
    (SSet.Subcomplex.isInitialBot.to _) hy hyc hm hmr (hb _ _) (hb _ _) (hb _ _)
    fun x => x.2.elim
  exact ⟨σ ≫ arrowEnd M 0, σ, hσc, rfl, hσm, hσs, hσr⟩

end InfinityCat
