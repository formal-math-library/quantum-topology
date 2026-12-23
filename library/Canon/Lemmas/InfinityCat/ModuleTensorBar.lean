import Canon.Lemmas.InfinityCat.BarCorolla
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.TwoPointedCuts

/-!
# The tensor product of modules as a relative tensor product

The object under a tensor product `M ⊗_A N` of modules over a commutative algebra is the relative
tensor product of the right module `M` and the left module `N` over `A` in the monoidal
infinity-category underlying `C`.

## Main results

* `InfinityCat.exists_isRelativeTensorProduct_of_isOperadicColimit`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- In a prism in the nerve of a category whose face opposite to `0` is constant the other two
faces agree. -/
theorem whiskerLeft_δ_two_comp_eq {K : SSet.{u}} {D : Type u} [Category.{0} D]
    (τ : K ⊗ Δ[2] ⟶ nerve D) {d : (nerve D) _⦋0⦌} (h : K ◁ stdSimplex.δ 0 ≫ τ = SSet.const d) :
    K ◁ stdSimplex.δ 2 ≫ τ = K ◁ stdSimplex.δ 1 ≫ τ := by
  refine cylinder_hom_ext ?_ ?_ fun x => ?_
  · rw [← Category.assoc, ← Category.assoc, ι₀_whiskerLeft_δ_two]
  · rw [← Category.assoc, ← ι₀_whiskerLeft_δ_zero, Category.assoc, h, comp_const,
      ← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, h, comp_const]
  · let t : (nerve D) _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ τ)
    have ht : ∀ i : Fin 3, (K ◁ stdSimplex.δ i ≫ τ).app _
        (K.σ 0 x, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = (nerve D).δ i t := fun i => by
      rw [← component_eq_app_σ, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc,
        lift_whiskerLeft, comp_lift, comp_const, Category.id_comp, Category.comp_id]
    have h0 : (nerve D).δ 0 t = (nerve D).σ 0 d := by
      rw [← ht, h]
      exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => (nerve D).map g.op d) (Subsingleton.elim _ _)
    rw [ht, ht]
    have hσ : t = (nerve D).σ 1 ((nerve D).δ 2 t) := by
      refine eq_of_δ_two_of_δ_zero (δ_comp_σ_succ_apply (1 : Fin 2) _).symm ?_
      refine h0.trans (Eq.symm ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1))
        le_rfl _).trans (congrArg ((nerve D).σ 0) ?_)))
      refine (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).trans ?_
      exact (congrArg ((nerve D).δ 1) h0).trans (δ_comp_σ_succ_apply (0 : Fin 1) _)
    exact ((congrArg ((nerve D).δ 1) hσ).trans (δ_comp_σ_self_apply (1 : Fin 2) _)).symm

/-- The active morphisms from `[1]` into the bar construction go, under the cut functor, to the
active maps from the downward-closed subsets to `⟨1⟩`. -/
theorem nerveHomotopy_barToCorolla_comp_cut :
    nerveHomotopy barToCorolla ≫ NDelta.cut.{u} 1 =
      nerveMap TwoPointed.cuts ▷ Δ[1] ≫ nerveCocone TwoPointed.toPoint ≫
        semiInertArrows.target := by
  refine (nerveHomotopy_whiskerRight _ _).trans (Eq.trans ?_ (congrArg (_ ≫ ·)
    (nerveHomotopy_whiskerRight _ _)).symm)
  refine Eq.trans ?_ (nerveMap_whiskerRight_nerveHomotopy _ _).symm
  have hone : (DeltaN.cut.{u} 1).obj (op (DeltaN.corolla.{u} 1)) = FinPtd.of 1 :=
    congrArg FinPtd.of (DeltaN.numCells_corolla.{u} 1)
  have hsrc : barShape.{u} ⋙ DeltaN.cut 1 =
      TwoPointed.cuts ⋙ TwoPointed.toSemiInert ⋙ ObjectProperty.ι _ ⋙ Arrow.rightFunc :=
    (congrArg (fun Φ : (DeltaN.{u} 1)ᵒᵖ ⥤ FinPtd.SemiInertArrow.{u} =>
      Φ ⋙ ObjectProperty.ι _ ⋙ Arrow.rightFunc) TwoPointed.cuts_comp_toSemiInert).symm
  refine nerveHomotopy_congr hsrc (CategoryTheory.Functor.hext (fun _ => hone) fun _ _ _ => ?_)
    fun X => ?_
  · exact heq_of_ne_none _ _ hone hone (congrArg FinPtd.card hone) (fun i => ne_of_eq_of_ne
      (congrFun ((DeltaN.cut.{u} 1).map_id _) i) (Option.some_ne_none i))
        fun _ => Option.some_ne_none _
  · exact heq_of_ne_none _ _ (congrArg (fun Φ => Φ.obj X) hsrc) hone (congrArg FinPtd.card hone)
      (fun i ↦ DeltaN.cut_map_ne_none_of_isActive (fun _ ↦ isActiveMap_barActive _) i)
      fun _ => Option.some_ne_none _

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- **The tensor product of modules is a relative tensor product.**  If the bar construction of an
object over `⟨2⟩` has an operadic colimit, then its vertex is the relative tensor product of the
pair of bimodules. -/
theorem exists_isRelativeTensorProduct_of_isOperadicColimit [IsSymmetricMonoidal q]
    {X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌}
    {Y : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌} (f : Edge X.1 Y)
    (hf : (commutativeModulesOver.proj q A).app _ f.edge = (NFin.fold 2).edge)
    {y : (underlying q : SSet.{u}) _⦋0⦌}
    (h : IsOperadicColimit (nerveMap TwoPointed.cuts ≫ modulePair q A X)
      (nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone q A f hf) y) :
    ∃ z, IsRelativeTensorProduct (pullback.fst (NDelta.cut.{u} 1) q) (bimodulePair q A X) z ∧
      (pullback.snd (NDelta.cut.{u} 1) q).app _ z.1 = y.1 := by
  obtain ⟨hF, σ, c, hσ₁, hσ, hσ₀, hc, -⟩ := h
  have sq := (IsPullback.of_hasPullback (NDelta.cut.{u} 1) q).flip
  obtain ⟨e, he⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  have he' : e.inv ≫ (deltaUnderlying 1 (pullback.fst (NDelta.cut.{u} 1) q)).ι ≫
      pullback.snd (NDelta.cut.{u} 1) q = (underlying q).ι := by
    rw [← he, Iso.inv_hom_id_assoc]
  let G₀ : NDelta.{u} 1 ⊗ Δ[1] ⟶ C := NDelta.{u} 1 ◁ stdSimplex.δ 2 ≫ σ
  have hG₀ : nerveHomotopy barToCorolla ≫ NDelta.cut.{u} 1 = G₀ ≫ q := by
    refine nerveHomotopy_barToCorolla_comp_cut.trans ?_
    refine (congrArg (_ ≫ ·) (modulePairCocone_comp f hf)).symm.trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hσ₁).symm.trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.symm ((Category.assoc _ _ _).trans
      (whiskerLeft_δ_two_comp_eq (D := FinPtd.{u}) (σ ≫ q) (d := NFin.pt 1) ?_)))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hσ₀).trans ?_)
    exact (Category.assoc _ _ _).trans
      ((congrArg (c ≫ ·) (fibre_ι_comp q _)).trans (comp_const _ _))
  let G : NDelta.{u} 1 ⊗ Δ[1] ⟶ pullback (NDelta.cut.{u} 1) q := pullback.lift _ G₀ hG₀
  have hfst : G ≫ pullback.fst _ _ = nerveHomotopy barToCorolla := pullback.lift_fst _ _ _
  have hsnd : G ≫ pullback.snd _ _ = G₀ := pullback.lift_snd _ _ _
  refine ⟨e.inv.app _ y, ⟨isDeltaMonoidal_of_isPullback_cut sq inferInstance,
    isDeltaAlg_bimodulePair_of_pullback X, (ι₀ ≫ c) ≫ e.inv, G, c ≫ e.inv,
    fun k => ⟨?_, ?_⟩, ?_, ?_, (Category.assoc _ _ _).symm, hc.comp_iso e.symm⟩,
    congrArg (fun ψ => ψ.app (op ⦋0⦌) y) he'⟩
  · refine IsCoCartesianEdge.of_isPullback sq ?_
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hsnd]
    refine (congrArg (fun φ => IsCoCartesianEdge q (SSet.yonedaEquiv φ)) ?_).mpr (hσ k)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ)
      ((lift_whiskerLeft _ _ _).trans (congrArg (lift _) (Category.id_comp _))))
  · obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective k
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hfst]
    exact (congrArg NDelta.IsActiveEdge (component_nerveHomotopy barToCorolla X)).mpr
      fun _ => isActiveMap_barActive _
  · apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) hfst).trans ?_)
      exact (ι₀_nerveHomotopy _).trans ((Category.assoc _ _ _).trans
        (congrArg (NDelta.bar ≫ ·) (isDeltaAlg_bimodulePair_of_pullback X).1)).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) hsnd).trans ?_)
      refine Eq.trans ?_ ((hF.trans (nerveMap_cuts_comp_modulePair q A X)).trans
        (Category.assoc _ _ _).symm)
      rw [← hσ₁]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) (ι₀_whiskerLeft_δ_two _)).trans
        (Category.assoc _ _ _))
  · apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hfst).trans ?_)
      refine (ι₁_nerveHomotopy _).trans ((nerveMap_const _).trans ?_)
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans
        (comp_const _ _))).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hsnd).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ)
        (ι₀_whiskerLeft_δ_zero _)).symm.trans ((Category.assoc _ _ _).trans ?_))
      refine (congrArg (ι₀ ≫ ·) hσ₀).trans ?_
      exact (Category.assoc _ _ _).symm.trans (congrArg (fun φ => (ι₀ ≫ c) ≫ φ) he').symm

end InfinityCat
