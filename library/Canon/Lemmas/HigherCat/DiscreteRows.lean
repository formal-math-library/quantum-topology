import Canon.HigherCat.PointedMorita
import Canon.Lemmas.HigherCat.AlgGammaNerve
import Canon.Lemmas.HigherCat.AlgRowsTruncation
import Canon.Lemmas.HigherCat.AlgUpleImage
import Canon.Lemmas.HigherCat.AlgUpleIso
import Canon.Lemmas.HigherCat.DeltaPowerPush
import Canon.Lemmas.HigherCat.GauntChains
import Canon.Lemmas.HigherCat.RowPresentationObjects

/-!
# Rows whose powers are categories without nontrivial isomorphisms

Let `π` be rows whose maps keep coCartesian edges and whose powers, with no tensor products,
are nerves of categories in which every isomorphism is an identity, every object of the power
of a row coming from the row at `(0, …, 0)`.  Then the powers with discrete levels form the
`Γ`-object of composite algebras in the rows: at the level `([j], l)` they hold the chains of
`j` maps of the row `π l`.

## Main definitions and results

* `HigherCat.rowPower`: the powers of the rows, as a functor of the row and of `⟨k⟩`.
* `HigherCat.rowsDiscrete`: their simplices, as discrete levels.
* `HigherCat.rowAlg_zero_eq_top`
* `HigherCat.isAlgRows_rowsDiscrete`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace HigherCat

section Category

variable {C : Type} [Category.{0} C]

/-- With no tensor products, every simplex of the simplicial set of maps from the point to the
nerve of a category is one of composite algebras. -/
theorem compositeAlg_zero_nerve_category (p : nerve C ⟶ NDelta.{0} 0)
    (I : Fin 0 → SimplexCategory) : compositeAlg p I = ⊤ := by
  refine top_le_iff.1 fun Δ y _ => ?_
  have := isDeltaMonoidal_zero_nerve p
  have hiso := isIso_curry_snd
    (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{0} I)))) : (NDelta.over.{0} I) _⦋0⦌)
    (NDelta.hom_over_zero_ext _) (nerve C)
  obtain ⟨z, rfl⟩ := ((isIso_iff_bijective
    ((MonoidalClosed.curry (snd (NDelta.over.{0} I) (nerve C))).app Δ)).1 inferInstance).2 y
  exact curry_snd_app_mem_compositeAlg_zero I z fun v => isCoCartesianEdge_zero_σ p _

/-- With no tensor products, every simplex of the simplicial set of maps from the point to a
simplicial set isomorphic to the nerve of a category is one of composite algebras. -/
theorem compositeAlg_zero_eq_top_of_iso {D : SSet.{0}} (e : D ≅ nerve C) (p : D ⟶ NDelta.{0} 0)
    (I : Fin 0 → SimplexCategory) : compositeAlg p I = ⊤ := by
  refine top_le_iff.1 fun Δ y _ => ?_
  have h := map_mem_compositeAlg (p := e.inv ≫ p) (q := p) e.symm rfl I
    (((ihom (NDelta.over.{0} I)).map e.hom).app Δ y)
    (by rw [compositeAlg_zero_nerve_category]; trivial)
  have hy : ((ihom (NDelta.over.{0} I)).map e.inv).app Δ
      (((ihom (NDelta.over.{0} I)).map e.hom).app Δ y) = y := by
    refine (congrArg (fun φ => φ.app Δ y)
      (((ihom (NDelta.over.{0} I)).map_comp e.hom e.inv).symm.trans
        ((congrArg _ e.hom_inv_id).trans ((ihom (NDelta.over.{0} I)).map_id D)))).trans rfl
  exact hy ▸ h

/-- With no tensor products, the map that sends a simplex to the chain that it classifies
embeds the nerve of a category in which every isomorphism is an identity, with discrete levels,
as the uple space of composite algebras. -/
theorem isAlgEmbedding_algChainMap_of_iso_eq_eqToHom
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)
    (p : nerve C ⟶ NDelta.{0} 0) : IsAlgEmbedding p (algChainMap (nerve C)) := by
  intro K
  have htop := compositeAlg_zero_nerve_category p ((initFunctor 0).obj K)
  refine ⟨mono_discreteVertexMap (algChainVertex_bijective _ K).1, le_antisymm ?_ ?_⟩
  · rintro Δ _ ⟨σ, rfl⟩
    change (nerve C).obj (op (K (Fin.last 0))) at σ
    refine (algLevel p ((initFunctor 0).obj K) (K (Fin.last 0))).map _ ?_
    let g : stdSimplex.{0}.obj (K (Fin.last 0)) ⟶
        (compositeAlg p ((initFunctor 0).obj K) : SSet.{0}) :=
      Subcomplex.lift (SSet.yonedaEquiv.symm σ ≫
        MonoidalClosed.curry (snd (NDelta.over.{0} ((initFunctor 0).obj K)) (nerve C)))
        (htop ▸ le_top)
    exact ⟨⟨homVertexEquiv _ _ g, vertex_mem_core _ _⟩, rfl⟩
  · rintro Δ _ ⟨s, rfl⟩
    let O := NDelta.over.{0} ((initFunctor 0).obj K)
    let W₁ := (ihom (stdSimplex.{0}.obj (K (Fin.last 0)))).obj ((ihom O).obj (nerve C))
    let x : W₁.obj Δ := ((ihom (stdSimplex.{0}.obj (K (Fin.last 0)))).map
      (compositeAlg p ((initFunctor 0).obj K)).ι).app Δ s.1
    have hiso := isIso_curry_snd
      (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{0} ((initFunctor 0).obj K))))) : O _⦋0⦌)
      (NDelta.hom_over_zero_ext _) (nerve C)
    let v := (ihom (stdSimplex.{0}.obj (K (Fin.last 0)))).map
      (inv (MonoidalClosed.curry (snd O (nerve C))))
    have hv : Function.Injective (v.app Δ) :=
      (mono_iff_injective _).1 (inferInstanceAs (Mono (v.app Δ)))
    have hs : x ∈ (core W₁).obj Δ := ((coreMap ((ihom (stdSimplex.{0}.obj (K (Fin.last 0)))).map
      (compositeAlg p ((initFunctor 0).obj K)).ι)).app Δ s).2
    have hd := eq_map_const_of_mem_core_ihom_nerve hC (v.app Δ x)
      ((coreMap v).app Δ ⟨x, hs⟩).2
    have hx : x = W₁.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
        (W₁.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x) := hv (hd.trans (by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]))
    obtain ⟨σ, hσ⟩ := (algChainVertex_bijective (nerve C) K).2
      (W₁.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x)
    exact ⟨σ, (congrArg _ hσ).trans hx.symm⟩

/-- With no tensor products, if the `m`-th power of `q` is isomorphic to the nerve of a category
in which every isomorphism is an identity, the map sending a simplex of the power to the chain
that it classifies is injective at every level, with image the chains of composite algebras. -/
theorem gammaChainMap_mono_range_of_iso_nerve {V : SSet.{0}} (q : V ⟶ NFin.{0}) (k : SegalGamma)
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)
    (e : nerve C ≅ (deltaPower q 0 k : SSet.{0})) (K : Fin (0 + 1) → SimplexCategory) :
    Mono (((gammaChainMap q).app k).app (op K)) ∧
      Subcomplex.range (((gammaChainMap q).app k).app (op K)) =
        (algLevel (deltaPower.proj q 0 k) ((initFunctor 0).obj K) (K (Fin.last 0))).image
          (((algAmbient 0).map (deltaPower q 0 k).ι).app (op K)) := by
  have h1 : (gammaChainMap q).app k =
      algChainMap _ ≫ (algAmbient 0).map (deltaPower q 0 k).ι :=
    (algChainMap_naturality _).symm
  have h2 : algChainMap (deltaPower q 0 k : SSet.{0}) =
      discreteSpace.map e.inv ≫ algChainMap (nerve C) ≫ (algAmbient 0).map e.hom := by
    rw [algChainMap_naturality, ← Functor.map_comp_assoc, e.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  obtain ⟨hm, hr⟩ := ((isAlgEmbedding_algChainMap_of_iso_eq_eqToHom hC
    (e.hom ≫ deltaPower.proj q 0 k)).comp_iso_over e rfl :
      IsAlgEmbedding (deltaPower.proj q 0 k) _) K
  have hiso : IsIso ((discreteSpace.map e.inv).app (op K)) := inferInstance
  have hmono := mono_algAmbient_map_app (deltaPower q 0 k).ι (op K)
  have h2K : (algChainMap (deltaPower q 0 k : SSet.{0})).app (op K) =
      (discreteSpace.map e.inv).app (op K) ≫
        (algChainMap (nerve C) ≫ (algAmbient 0).map e.hom).app (op K) :=
    congrArg (fun φ => φ.app (op K)) h2
  have h1K : ((gammaChainMap q).app k).app (op K) =
      (algChainMap (deltaPower q 0 k : SSet.{0})).app (op K) ≫
        ((algAmbient 0).map (deltaPower q 0 k).ι).app (op K) :=
    congrArg (fun φ => φ.app (op K)) h1
  have hm' : Mono ((algChainMap (deltaPower q 0 k : SSet.{0})).app (op K)) := by
    rw [h2K]
    infer_instance
  rw [h1K]
  refine ⟨@mono_comp _ _ _ _ _ _ hm' _ hmono, (Subcomplex.range_comp _ _).trans
    (congrArg (fun S => Subcomplex.image S
      (((algAmbient 0).map (deltaPower q 0 k).ι).app (op K))) ?_)⟩
  refine (congrArg Subcomplex.range h2K).trans ((Subcomplex.range_comp _ _).trans ?_)
  rw [Subcomplex.range_eq_top, Subcomplex.image_top]
  exact hr

end Category

section Rows

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (π : 𝒱 ⟶ (Functor.const _).obj NFin.{0})
  (hp : ∀ ⦃l l' : (Fin m → SimplexCategory)ᵒᵖ⦄ (f : l ⟶ l') (e : (𝒱.obj l) _⦋1⦌),
    IsCoCartesianEdge (π.app l) e → IsCoCartesianEdge (π.app l') ((𝒱.map f).app _ e))

/-- The powers of the rows, with no tensor products used, as a functor of the row and of
`⟨k⟩`. -/
noncomputable def rowPower : (Fin m → SimplexCategory)ᵒᵖ ⥤ SegalGamma ⥤ SSet.{0} where
  obj l := deltaPowerFunctor (π.app l) 0
  map {l l'} f :=
    { app := fun k => deltaPowerPush ((π.naturality f).trans (Category.comp_id _)) (hp f) 0 k
      naturality := fun _ _ g => deltaPowerMap_comp_deltaPowerPush _ _ 0 g }
  map_id l := by
    ext k : 2
    change deltaPowerPush ((π.naturality (𝟙 l)).trans (Category.comp_id _)) (hp (𝟙 l)) 0 k =
      𝟙 (deltaPower (π.app l) 0 k : SSet.{0})
    rw [← cancel_mono (deltaPower (π.app l) 0 k).ι, deltaPowerPush_ι, 𝒱.map_id,
      CategoryTheory.Functor.map_id, id_whiskerRight, Category.comp_id, Category.id_comp]
  map_comp {l l' l''} f g := by
    ext k : 2
    change deltaPowerPush ((π.naturality (f ≫ g)).trans (Category.comp_id _)) (hp (f ≫ g)) 0 k =
      deltaPowerPush ((π.naturality f).trans (Category.comp_id _)) (hp f) 0 k ≫
        deltaPowerPush ((π.naturality g).trans (Category.comp_id _)) (hp g) 0 k
    rw [← cancel_mono (deltaPower (π.app l'') 0 k).ι, deltaPowerPush_ι, Category.assoc,
      deltaPowerPush_ι, deltaPowerPush_ι_assoc, 𝒱.map_comp, Functor.map_comp, comp_whiskerRight]

/-- The simplices of the powers of the rows, with no tensor products used, as discrete levels:
at `([j], l)` the `j`-simplices of the power of the row `π l`. -/
noncomputable def rowsDiscrete : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1 + m) :=
  (rowPower π hp ⋙ (Functor.whiskeringRight _ _ _).obj discreteSpace).flip ⋙ Functor.uncurry ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (Functor.prod' (dropFunctor (0 + 1) m).op (takeFunctor (0 + 1) m).op)

/-- The chains classified by the simplices of the powers, natural in the row. -/
noncomputable def rowChainMap :
    rowPower π hp ⋙ (Functor.whiskeringRight _ _ _).obj discreteSpace ⟶
      𝒱 ⋙ gammaAmbientFunctor 0 where
  app l := gammaChainMap (π.app l)
  naturality l l' f := by
    ext k : 2
    change discreteSpace.map
        (deltaPowerPush ((π.naturality f).trans (Category.comp_id _)) (hp f) 0 k) ≫
        discreteSpace.map (deltaPower (π.app l') 0 k).ι ≫ algChainMap _ =
      (discreteSpace.map (deltaPower (π.app l) 0 k).ι ≫ algChainMap _) ≫
        (algAmbient 0).map ((ihom (gammaUnder.{0}.obj (op k))).map (𝒱.map f) ▷ NDelta.{0} 0)
    rw [← Functor.map_comp_assoc, deltaPowerPush_ι, Functor.map_comp_assoc, Category.assoc,
      algChainMap_naturality]

include hp in
/-- If every object of the power of a row comes from the row at `(0, …, 0)` and the powers are
nerves of categories, then with no tensor products every simplex of maps from the point to the
power of a row is one of algebras of the row at `(0, …, 0)` with maps in the row. -/
theorem rowAlg_zero_eq_top {C C₀ : Type} [Category.{0} C] [Category.{0} C₀] (k : SegalGamma)
    (l : Fin m → SimplexCategory) (e : nerve C ≅ (deltaPower (π.app (op l)) 0 k : SSet.{0}))
    (e₀ : nerve C₀ ≅ (deltaPower (π.app (op (zeroIndex m))) 0 k : SSet.{0}))
    (hv : Function.Surjective (((rowPower π hp).map (toZero l).op).app k |>.app (op ⦋0⦌)))
    (I : Fin 0 → SimplexCategory) : rowAlg π 0 k I l = ⊤ := by
  refine top_le_iff.1 (le_inf ?_ ?_)
  · exact (compositeAlg_zero_eq_top_of_iso e.symm (deltaPower.proj (π.app (op l)) 0 k) I).ge.trans
      inf_le_left
  · intro Δ y _
    refine (mem_fullSubcomplex_iff _).2 fun v => ?_
    obtain ⟨c, hc⟩ := NDelta.exists_eq_const_of_over_zero I
      ((homVertexEquiv (NDelta.over.{0} I) _).symm
        (((ihom (NDelta.over.{0} I)).obj _).map v.op y))
    obtain ⟨c₀, rfl⟩ := hv c
    have hy : ((ihom (NDelta.over.{0} I)).obj _).map v.op y = homVertexEquiv _ _ (SSet.const _) :=
      (Equiv.symm_apply_eq _).1 hc
    rw [hy]
    refine ⟨homVertexEquiv _ _ (SSet.const c₀), ?_, ?_⟩
    · rw [compositeAlg_zero_eq_top_of_iso e₀.symm]
      trivial
    · rw [← homVertexEquiv_comp, ← homVertexEquiv_comp]
      exact congrArg (homVertexEquiv _ _) ((const_comp c₀ _).trans ((congrArg
        (fun φ => SSet.const (φ.app (op ⦋0⦌) c₀))
        (deltaPowerPush_ι ((π.naturality (toZero l).op).trans (Category.comp_id _))
          (hp (toZero l).op) 0 k).symm).trans (const_comp _ _).symm))

/-- The simplices of the powers form the `Γ`-object of composite algebras in the rows, if the
powers are nerves of categories in which every isomorphism is an identity and every object of
the power of a row comes from the row at `(0, …, 0)`. -/
theorem isAlgRows_rowsDiscrete {C : (Fin m → SimplexCategory) → SegalGamma → Type}
    [∀ l k, Category.{0} (C l k)]
    (hC : ∀ l k (a b : C l k) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)
    (e : ∀ l k, nerve (C l k) ≅ (deltaPower (π.app (op l)) 0 k : SSet.{0}))
    (hv : ∀ l k, Function.Surjective
      (((rowPower π hp).map (toZero l).op).app k |>.app (op ⦋0⦌))) :
    IsAlgRows π 0 (rowsDiscrete π hp) := by
  refine ⟨Functor.whiskerRight ((flipFunctor _ _ _).map (rowChainMap π hp))
    (Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj
      (Functor.prod' (dropFunctor (0 + 1) m).op (takeFunctor (0 + 1) m).op)), fun k K => ?_⟩
  let l := (dropFunctor (0 + 1) m).obj K
  obtain ⟨hm, hr⟩ := gammaChainMap_mono_range_of_iso_nerve (π.app (op l)) k (hC l k) (e l k)
    ((takeFunctor (0 + 1) m).obj K)
  refine ⟨hm, hr.trans (congrArg (fun S => Subcomplex.image S _) ?_)⟩
  have h : rowAlg π 0 k ((initFunctor 0).obj ((takeFunctor (0 + 1) m).obj K)) l =
      compositeAlg (deltaPower.proj (π.app (op l)) 0 k) _ :=
    (rowAlg_zero_eq_top π hp k l (e l k) (e (zeroIndex m) k) (hv l k) _).trans
      (compositeAlg_zero_eq_top_of_iso (e l k).symm _ _).symm
  exact (congrArg (fun A : ((ihom (NDelta.over.{0} _)).obj
      (deltaPower (π.app (op l)) 0 k : SSet.{0})).Subcomplex =>
    Subcomplex.range ((core ((ihom (stdSimplex.{0}.obj _)).obj (A : SSet.{0}))).ι ≫
      (ihom (stdSimplex.{0}.obj _)).map A.ι)) h).symm

end Rows

end HigherCat
