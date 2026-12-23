import Canon.Lemmas.InfinityCat.CatElements.ReachedElements
import Canon.Lemmas.InfinityCat.CoherentSliceArrows
import Canon.Lemmas.InfinityCat.ColimitObjects
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.SectionsFunctor.MappingKan
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Objects of colimits in a left fibration over infinity-categories

Let a left fibration over infinity-categories have an initial object.  Then every object of the
infinity-category under a colimit in it comes from a member of the diagram, if there is one.

## Main results

* `InfinityCat.exists_under_of_isStronglyInitial`
* `InfinityCat.exists_isReached_of_isColimitCocone`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

/-- The fibre of a left fibration over a part of its base is a left fibration over this part. -/
theorem leftFibrations_of_fibre {N V W S : SSet.{u}} {U : W ⟶ V} (hU : leftFibrations U)
    {q : V ⟶ N} {n : N _⦋0⦌} {σ : S ⟶ V} [Mono σ] (hσ : σ ≫ q = SSet.const n)
    {π : (fibre (U ≫ q) n : SSet.{u}) ⟶ S} (hπ : π ≫ σ = (fibre (U ≫ q) n).ι ≫ U) :
    leftFibrations π := fun K L i hi => ⟨fun {a b} s => by
  have sq : CommSq (a ≫ (fibre (U ≫ q) n).ι) i U (b ≫ σ) :=
    ⟨by rw [Category.assoc, ← hπ, reassoc_of% s.w]⟩
  have := hU i hi
  have hl : Subcomplex.range sq.lift ≤ fibre (U ≫ q) n := range_le_fibre _ _ _ (by
    rw [← Category.assoc, sq.fac_right, Category.assoc, hσ, SSet.comp_const])
  refine ⟨⟨Subcomplex.lift sq.lift hl, ?_, ?_⟩⟩
  · rw [← cancel_mono (fibre (U ≫ q) n).ι, Category.assoc, Subcomplex.lift_ι, sq.fac_left]
  · rw [← cancel_mono σ, Category.assoc, hπ, Subcomplex.lift_ι_assoc, sq.fac_right]⟩

variable {N V W : SSet.{u + 1}} {U : W ⟶ V} {q : V ⟶ N} {n : N _⦋0⦌} {σ : CatInfty.{u} ⟶ V}

/-- A left fibration over infinity-categories with an initial object consists of infinity-categories
under a fixed one. -/
theorem exists_under_of_isStronglyInitial (hU : leftFibrations U) [Mono σ]
    (hσ : σ ≫ q = SSet.const n) {ρ : (fibre q n : SSet.{u + 1}) ⟶ CatInfty.{u}}
    (hρ : ρ ≫ σ = (fibre q n).ι) {x : (fibre (U ≫ q) n : SSet.{u + 1}) _⦋0⦌}
    (hx : IsStronglyInitial x) :
    ∃ (P : CatObj.{u}) (e : (fibre (U ≫ q) n : SSet.{u + 1}) ⟶
      altSliceUnder (CoherentNerve.vertexOf P)), IsEquivalence e ∧
        e ≫ altSlice.forget _ ≫ σ = (fibre (U ≫ q) n).ι ≫ U := by
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty.{u}
  have : ∀ X Y : CatObj.{u}, KanComplex (SimplicialCategory.sHom X Y) :=
    Straightening.kanComplex_mappingSpace
  let φ : (fibre (U ≫ q) n : SSet.{u + 1}) ⟶ (fibre q n : SSet.{u + 1}) :=
    Subcomplex.lift ((fibre (U ≫ q) n).ι ≫ U) (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans
      (fibre_ι_comp _ _)))
  have hπ : (φ ≫ ρ) ≫ σ = (fibre (U ≫ q) n).ι ≫ U := by
    rw [Category.assoc, hρ, Subcomplex.lift_ι]
  have hl := leftFibrations_of_fibre hU hσ hπ
  obtain ⟨P, hP⟩ := CoherentNerve.exists_eq_vertexOf ((φ ≫ ρ).app _ x)
  have hf := altSlice.leftFibrations_forget
    (SSet.const (CoherentNerve.vertexOf P) : Δ[0] ⟶ CatInfty.{u})
  obtain ⟨e, he, hex⟩ := hf.exists_map_of_isStronglyInitial (φ ≫ ρ) hx
    (CoherentNerve.sliceVertex (𝟙 P)) ((CoherentNerve.forget_sliceVertex (𝟙 P)).trans hP.symm)
  refine ⟨P, e, leftFibrations.isEquivalence_of_isStronglyInitial hl hf e he hx
    (hex.symm ▸ CoherentNerve.isStronglyInitial_sliceVertex_id P), ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) he).trans hπ)

/-- **Every object under a colimit comes from a member of the diagram.** -/
theorem exists_isReached_of_isColimitCocone {P : CatObj.{u}}
    {e : (fibre (U ≫ q) n : SSet.{u + 1}) ⟶ altSliceUnder (CoherentNerve.vertexOf P)}
    (he : IsEquivalence e) (heU : e ≫ altSlice.forget _ ≫ σ = (fibre (U ≫ q) n).ι ≫ U)
    {K : SSet.{u + 1}} (k₀ : K _⦋0⦌) {h : K ⊗ Δ[1] ⟶ (fibre (U ≫ q) n : SSet.{u + 1})}
    {x : (fibre (U ≫ q) n : SSet.{u + 1}) _⦋0⦌} (hx : IsColimitCocone h x) :
    ∃ m : CatInfty.{u} _⦋0⦌, σ.app _ m = U.app _ x.1 ∧ ∀ c : (CatInfty.obj m).obj _⦋0⦌,
      ∃ (k : K _⦋0⦌) (s : CatInfty.{u} _⦋0⦌) (a : Edge s m), CatInfty.IsReached a c ∧
        σ.app _ a.edge = U.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)).1 := by
  have hx' := (he.isColimitCocone_comp_iff hx.1).2 hx
  obtain ⟨m, hm⟩ := CoherentNerve.exists_eq_vertexOf ((altSlice.forget _).app _ (e.app _ x))
  have hU (d : SimplexCategoryᵒᵖ) (z : (fibre (U ≫ q) n : SSet.{u + 1}).obj d) :
      σ.app d ((altSlice.forget _).app d (e.app d z)) = U.app d z.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app heU d) z
  refine ⟨CoherentNerve.vertexOf m, (congrArg (σ.app _) hm).symm.trans (hU _ x), fun c => ?_⟩
  obtain ⟨k, hk⟩ := CatObj.exists_reaches_of_isColimitCocone hx' k₀ hm c
  let s : CatInfty.{u} _⦋1⦌ :=
    ((h ≫ e) ≫ altSlice.forget _).app (op ⦋1⦌) (K.σ 0 k, CatObj.unitEdge)
  have hs : CatInfty.{u}.δ 0 s = CoherentNerve.vertexOf m := by
    have hk : (K ⊗ Δ[1] : SSet.{u + 1}).δ 0 (K.σ 0 k, CatObj.unitEdge) = ι₁.app (op ⦋0⦌) k :=
      Prod.ext (SSet.δ_comp_σ_self_apply (n := 0) (0 : Fin 1) k)
        (stdSimplex.obj₀Equiv.injective rfl)
    have hG : ι₁ ≫ (h ≫ e) ≫ altSlice.forget _ =
        SSet.const ((altSlice.forget _).app _ (e.app _ x)) := by
      rw [← Category.assoc, hx'.1, SSet.const_comp]
    exact (SSet.δ_naturality_apply ((h ≫ e) ≫ altSlice.forget _) 0 _).symm.trans
      ((congrArg (((h ≫ e) ≫ altSlice.forget _).app (op ⦋0⦌)) hk).trans
        ((congrArg (fun f : K ⟶ _ => f.app (op ⦋0⦌) k) hG).trans
          ((SSet.const_app_vertex _ k).trans hm)))
  refine ⟨k, _, Edge.mk s rfl hs, CatObj.Reaches.isReached hk, ?_⟩
  have hk' : h.app (op ⦋1⦌) (K.σ 0 k, CatObj.unitEdge) =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) :=
    congrArg (h.app (op ⦋1⦌)) (Prod.ext (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op k)
      (Subsingleton.elim _ _)) rfl)
  exact (hU _ _).trans (congrArg (fun z : (fibre (U ≫ q) n : SSet.{u + 1}) _⦋1⦌ =>
    U.app _ z.1) hk')

end InfinityCat

end
