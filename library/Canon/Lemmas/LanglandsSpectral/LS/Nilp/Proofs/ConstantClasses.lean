import Canon.Lemmas.DerivedGeometry.Proofs.DGPointsSurjective
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout
import Canon.Lemmas.InfinityCat.DiscreteValuedFunctors
import Canon.Lemmas.LanglandsSpectral.LS.PointLifts
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.FamilyRings

/-!
# Classes of points over the identity of a field of constants

The classes between points over one constant algebra that keep evaluations are those whose map of
rings is the identity of the algebra; they are the classes over the identity of the base, so they
are isomorphisms, images along maps of prestacks keep them, and in a family equivalent over the
algebras to the points they come from maps over the identity.

## Main results

* `LanglandsSpectral.preservesConstants_iff`
* `LanglandsSpectral.PreservesConstants.imageClass`
* `LanglandsSpectral.PreservesConstants.exists_edge`
* `LanglandsSpectral.exists_hom_of_preservesConstants`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack
open SSet (hoObj edgeClass)
open InfinityCat (imageClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] quasicategory_points

section

variable {k : Type u} [CommRing k] {X X' B : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}

/-- The ring of an image of a point. -/
theorem pointRing_map {f : X ⟶ X'} {q : X' ⟶ B} {q' : X ⟶ B} (h : f ≫ q = q') (x : X _⦋0⦌) :
    pointRing π q (f.app _ x) = pointRing π q' x := by
  subst h
  rfl

/-- The ring of a point over the point of another. -/
theorem pointRing_congr {q : X ⟶ B} {x y : X _⦋0⦌} (h : q.app _ x = q.app _ y) :
    pointRing π q x = pointRing π q y :=
  congrArg (fun z => nerveEquiv (π.app (op ⦋0⦌) z)) h

/-- The map of rings of the image of a class. -/
theorem classRingMap_imageClass [Quasicategory X] {f : X ⟶ X'} {q : X' ⟶ B} {q' : X ⟶ B}
    (h : f ≫ q = q') {x y : X _⦋0⦌} (a : hoObj x ⟶ hoObj y) :
    classRingMap π q (imageClass f a) =
      eqToHom (pointRing_map h x) ≫ classRingMap π q' a ≫
        eqToHom (pointRing_map h y).symm := by
  subst h
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq a
  refine (classRingMap_homMk π q (e.map f)).trans
    ((homEquiv_eq_of_edge_eq _ _ rfl rfl rfl).trans ?_)
  exact congrArg (fun z => eqToHom _ ≫ z ≫ eqToHom _) (classRingMap_homMk π (f ≫ q) e).symm

/-- An edge over an identity of the base has the identity map of rings. -/
theorem classRingMap_edgeClass_of_edge_over {q : X ⟶ B} {x y : X _⦋0⦌}
    (hxy : q.app _ y = q.app _ x) (e : Edge x y) (he : q.app _ e.edge = B.σ 0 (q.app _ x)) :
    classRingMap π q (edgeClass e) = eqToHom (pointRing_congr hxy.symm) := by
  refine (classRingMap_homMk π q e).trans (homEquiv_of_edge_eq_σ _ ?_ (congrArg (π.app _) hxy))
  exact (congrArg (π.app (op ⦋1⦌)) he).trans (σ_naturality_apply π 0 _)

end

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y Y' : Prestack k} {K : CommAlgCat.{u} k}
  {τ σ ρ : Y.points _⦋0⦌} {hτ : Y.proj.app _ τ = constantVertex K}
  {hσ : Y.proj.app _ σ = constantVertex K} {hρ : Y.proj.app _ ρ = constantVertex K}

/-- The constants, on elements. -/
theorem constantIso_hom_apply (hσ : Y.proj.app _ σ = constantVertex K) (c : K) :
    (constantIso hσ).hom.hom c = constantEquiv hσ c :=
  rfl

/-- The constants of two points over one constant algebra are the same. -/
theorem constantIso_hom_comp_eqToHom (hσ : Y.proj.app _ σ = constantVertex K)
    {τ' : Y'.points _⦋0⦌} (hτ' : Y'.proj.app _ τ' = constantVertex K)
    (e : pointRing (animatedAlgebras.piZero k) Y.proj σ =
      pointRing (animatedAlgebras.piZero k) Y'.proj τ') :
    (constantIso hσ).hom ≫ eqToHom e = (constantIso hτ').hom :=
  CommAlgCat.hom_ext (AlgHom.ext fun c => by
    rw [CommAlgCat.hom_comp, AlgHom.comp_apply, constantIso_hom_apply, constantIso_hom_apply]
    refine eq_of_heq ((eqToHom_apply_heq e _).trans ?_)
    rw [constantEquiv_apply, constantEquiv_apply]
    exact (cast_heq _ _).trans (cast_heq _ _).symm)

/-- Classes preserving constants compose. -/
theorem PreservesConstants.comp {n : hoObj τ ⟶ hoObj σ} {m : hoObj σ ⟶ hoObj ρ}
    (hn : PreservesConstants hτ hσ n) (hm : PreservesConstants hσ hρ m) :
    PreservesConstants hτ hρ (n ≫ m) := by
  refine (congrArg ((constantIso hτ).hom ≫ ·) (classRingMap_comp _ _ n m)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans hm)

/-- The inverse of a class preserving constants preserves them. -/
theorem PreservesConstants.inv {n : hoObj τ ≅ hoObj σ} (hn : PreservesConstants hτ hσ n.hom) :
    PreservesConstants hσ hτ n.inv := by
  refine (congrArg (· ≫ _) hn).symm.trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) ((classRingMap_comp _ _ n.hom n.inv).symm.trans
    ((congrArg _ n.hom_inv_id).trans (classRingMap_id _ _)))).trans (Category.comp_id _)

variable (hτ hσ) in
/-- **The classes that keep evaluations are those that preserve constants.** -/
theorem preservesConstants_iff (n : hoObj τ ⟶ hoObj σ) :
    PreservesConstants hτ hσ n ↔
      ∀ (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) b
        (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] K),
        dgPoints.IsEvaluationAlong b θ → dgPoints.IsEvaluationAlong (b ≫ n) θ := by
  refine ⟨fun hn v b θ hb => hn.isEvaluationAlong hb, fun h => ?_⟩
  obtain ⟨v, ⟨a⟩⟩ := Prestack.exists_dgPoint_iso Y τ
  let θ := dgPoints.evaluationEquiv hτ a
  have ha : dgPoints.IsEvaluationAlong a.hom θ.toAlgHom :=
    dgPoints.isEvaluationAlong_evaluationEquiv hτ a
  let M := (pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map n
  have key : ∀ z, M.hom (constantEquiv hτ (θ z)) = constantEquiv hσ (θ z) := fun z => by
    have h₁ := (isEvaluationAlong_iff hσ).1 (h v _ _ ha) z
    have h₂ := (isEvaluationAlong_iff hτ).1 ha z
    have hc := (pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map_comp a.hom n
    refine Eq.trans ?_ ((DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hc) _).symm.trans h₁)
    exact congrArg M.hom h₂.symm
  refine CommAlgCat.hom_ext (AlgHom.ext fun c => ?_)
  obtain ⟨z, rfl⟩ := θ.surjective c
  rw [CommAlgCat.hom_comp, AlgHom.comp_apply, constantIso_hom_apply, constantIso_hom_apply]
  exact key z

/-- A class preserving constants is that of an edge over the identity of the base, and an
isomorphism. -/
theorem PreservesConstants.exists_edge {n : hoObj τ ⟶ hoObj σ}
    (hn : PreservesConstants hτ hσ n) :
    IsIso n ∧ ∃ e : Edge τ σ,
      Y.proj.app _ e.edge = (animatedAlgebras k).σ 0 (constantVertex K) ∧ edgeClass e = n := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨r, rfl⟩ := TwoCells.exists_homMk_eq n
  have h : Y.proj.app _ τ = Y.proj.app _ σ := hτ.trans hσ.symm
  have himage : InfinityCat.imageClass Y.proj (edgeClass r) = eqToHom (congrArg hoObj h) := by
    let i : Edge (Y.proj.app _ τ) (Y.proj.app _ σ) := (Edge.id (Y.proj.app _ τ)).ofEq rfl h
    have hi : edgeClass i = eqToHom (congrArg hoObj h) := by
      have := edgeClass_comp_eqToHom (Edge.id (Y.proj.app _ τ)) i rfl rfl h
      exact (Category.id_comp _).symm.trans (this.symm.trans
        ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _)))
    refine (edgeClass_eq_of_piZero hσ (r.map Y.proj) i ?_).trans hi
    have hxy : pointRing (animatedAlgebras.piZero k) Y.proj τ =
        pointRing (animatedAlgebras.piZero k) Y.proj σ := pointRing_congr h
    have h₁ : classRingMap (animatedAlgebras.piZero k) Y.proj (edgeClass r) = eqToHom hxy :=
      (cancel_epi (constantIso hτ).hom).1
        (hn.trans (constantIso_hom_comp_eqToHom hτ hσ hxy).symm)
    refine (map_edgeClass_eq r).symm.trans (h₁.trans ?_)
    refine Eq.symm ((?_ : edgeMap (animatedAlgebras.piZero k) i = _).trans rfl)
    refine homEquiv_of_edge_eq_σ _ (σ_naturality_apply _ 0 _) ?_
    exact congrArg _ h.symm
  obtain ⟨e, he, hen⟩ := InfinityCat.exists_edge_over Y.property h (𝟙 (hoObj τ)) (edgeClass r)
    (((congrArg (· ≫ _) ((hoFunctor.map Y.proj).toFunctor.map_id _)).trans
      (Category.id_comp _)).trans himage.symm)
  have : IsIso (InfinityCat.imageClass Y.proj (edgeClass r)) := by
    rw [himage]
    infer_instance
  exact ⟨InfinityCat.isIso_of_isIso_imageClass Y.property _, e,
    he.trans (congrArg _ hτ), (Category.id_comp _).symm.trans hen⟩

omit [Algebra ℚ k] in
/-- A point over a constant algebra has its image over it. -/
theorem proj_points {τ' : Y'.points _⦋0⦌} (hτ' : Y'.proj.app _ τ' = constantVertex K)
    (F : Y' ⟶ Y) : Y.proj.app _ ((Hom.points F).app _ τ') = constantVertex K :=
  (congrArg (fun φ : Y'.points ⟶ animatedAlgebras k => φ.app _ τ') (Hom.points_proj F)).trans hτ'

/-- **Images along maps of prestacks preserve constants.** -/
theorem PreservesConstants.imageClass {τ' σ' : Y'.points _⦋0⦌}
    {hτ' : Y'.proj.app _ τ' = constantVertex K} {hσ' : Y'.proj.app _ σ' = constantVertex K}
    {n : hoObj τ' ⟶ hoObj σ'} (hn : PreservesConstants hτ' hσ' n) (F : Y' ⟶ Y) :
    PreservesConstants (proj_points hτ' F) (proj_points hσ' F)
      (InfinityCat.imageClass (Hom.points F) n) := by
  have h₁ := constantIso_hom_comp_eqToHom (proj_points hτ' F) hτ'
    (pointRing_map (Hom.points_proj F) τ')
  have h₂ := constantIso_hom_comp_eqToHom (proj_points hσ' F) hσ'
    (pointRing_map (Hom.points_proj F) σ')
  rw [PreservesConstants] at hn ⊢
  rw [classRingMap_imageClass (Hom.points_proj F) n, reassoc_of% h₁, reassoc_of% hn, ← h₂,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A class made of an isomorphism, an edge over an identity and an isomorphism preserves
constants when the identifications of the rings agree. -/
theorem preservesConstants_of_ringIso (F : Y' ⟶ Y) {τ' x' : Y'.points _⦋0⦌}
    (hτ' : Y'.proj.app _ τ' = constantVertex K) (a' : hoObj τ' ≅ hoObj x') {x : Y.points _⦋0⦌}
    (e : Edge ((Hom.points F).app _ x') x)
    (he : Y.proj.app _ e.edge = (animatedAlgebras k).σ 0 (Y.proj.app _ ((Hom.points F).app _ x')))
    (hx : Y.proj.app _ x = Y.proj.app _ ((Hom.points F).app _ x'))
    (a : hoObj σ ≅ hoObj x) {D : CommAlgCat.{u} k}
    (hD' : pointRing (animatedAlgebras.piZero k) Y'.proj x' = D)
    (hD : pointRing (animatedAlgebras.piZero k) Y.proj x = D)
    (h : (constantIso hτ').hom ≫ classRingMap (animatedAlgebras.piZero k) Y'.proj a'.hom ≫
        eqToHom hD' =
      (constantIso hσ).hom ≫ classRingMap (animatedAlgebras.piZero k) Y.proj a.hom ≫ eqToHom hD) :
    PreservesConstants (proj_points hτ' F) hσ
      (InfinityCat.imageClass (Hom.points F) a'.hom ≫ edgeClass e ≫ a.inv) := by
  subst hD
  rw [eqToHom_refl, Category.comp_id] at h
  have h₁ := constantIso_hom_comp_eqToHom (proj_points hτ' F) hτ'
    (pointRing_map (Hom.points_proj F) τ')
  let ι := classRingIso (animatedAlgebras.piZero k) Y.proj a
  refine Eq.trans (congrArg ((constantIso (proj_points hτ' F)).hom ≫ ·)
    ((classRingMap_comp _ _ _ _).trans (congrArg₂ (· ≫ ·)
      (classRingMap_imageClass (Hom.points_proj F) a'.hom) ((classRingMap_comp _ _ _ _).trans
        (congrArg (· ≫ ι.inv) (classRingMap_edgeClass_of_edge_over hx e he)))))) ?_
  refine Eq.trans ?_ ((Iso.comp_inv_eq ι).2 h)
  simp only [Category.assoc, eqToHom_trans_assoc, reassoc_of% h₁]

end

section Family

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {C : Type (u + 1)}
  [Category.{u} C] {P : ObjectProperty (CommAlgCat.{u} k)} (G : C ⥤ P.FullSubcategory)
  {e : (nerve C : SSet.{u + 1}) ⟶ pullback Y.proj
    (nerveMap (P.ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k)}

/-- **In a family equivalent to the points over algebras, a class preserving constants is the
class of a map over the identity.** -/
theorem exists_hom_of_preservesConstants (he : IsEquivalence e)
    (hsnd : e ≫ pullback.snd _ _ = nerveMap G) {A A' : C} (hA : G.obj A = G.obj A')
    {hσ : Y.proj.app _ ((e ≫ pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) =
      constantVertex (G.obj A).1}
    {hσ' : Y.proj.app _ ((e ≫ pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A')) =
      constantVertex (G.obj A).1}
    {n : hoObj ((e ≫ pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) ⟶
      hoObj ((e ≫ pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A'))}
    (hn : PreservesConstants hσ hσ' n) :
    ∃ m : A ⟶ A', G.map m = eqToHom hA ∧
      edgeClass ((nerve.edgeMk m).map (e ≫ pullback.fst _ _)) = n := by
  let d := nerveMap (P.ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k
  have : Quasicategory (pullback Y.proj d) := he.2.1
  obtain ⟨-, r, hr, rfl⟩ := hn.exists_edge
  have hd : d.app (op ⦋1⦌) ((nerve P.FullSubcategory).σ 0 (ComposableArrows.mk₀ (G.obj A))) =
      (animatedAlgebras k).σ 0 (constantVertex (G.obj A).1) :=
    (σ_naturality_apply d 0 _).trans (congrArg _
      (congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl)))
  let L : (Δ[1] : SSet.{u + 1}) ⟶ pullback Y.proj d :=
    pullback.lift (SSet.yonedaEquiv.symm r.edge)
      (SSet.yonedaEquiv.symm ((nerve P.FullSubcategory).σ 0 (ComposableArrows.mk₀ (G.obj A))))
      (SSet.yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans (((congrArg _
        (Equiv.apply_symm_apply _ _)).trans (hr.trans hd.symm)).trans
          ((yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))).symm)))
  have hf : (pullback.fst Y.proj d).app _ (SSet.yonedaEquiv L) = r.edge :=
    (yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ _))
  have hs : (pullback.snd Y.proj d).app _ (SSet.yonedaEquiv L) =
      (nerve P.FullSubcategory).σ 0 (ComposableArrows.mk₀ (G.obj A)) :=
    (yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)).trans (Equiv.apply_symm_apply _ _))
  have hext : ∀ z z' : (pullback Y.proj d) _⦋0⦌,
      (pullback.fst Y.proj d).app _ z = (pullback.fst Y.proj d).app _ z' →
      (pullback.snd Y.proj d).app _ z = (pullback.snd Y.proj d).app _ z' → z = z' :=
    fun z z' h₁ h₂ => SSet.yonedaEquiv.symm.injective (pullback.hom_ext
      ((yonedaEquiv_symm_comp _ _).trans
        ((congrArg SSet.yonedaEquiv.symm h₁).trans (yonedaEquiv_symm_comp _ _).symm))
      ((yonedaEquiv_symm_comp _ _).trans
        ((congrArg SSet.yonedaEquiv.symm h₂).trans (yonedaEquiv_symm_comp _ _).symm)))
  have hv : ∀ B : C, (pullback.snd Y.proj d).app _ (e.app (op ⦋0⦌) (ComposableArrows.mk₀ B)) =
      ComposableArrows.mk₀ (G.obj B) := fun B =>
    (congrArg (fun φ : (nerve C : SSet.{u + 1}) ⟶ nerve P.FullSubcategory =>
      φ.app (op ⦋0⦌) (ComposableArrows.mk₀ B)) hsnd).trans (ComposableArrows.ext₀ rfl)
  let g : Edge (e.app (op ⦋0⦌) (ComposableArrows.mk₀ A))
      (e.app (op ⦋0⦌) (ComposableArrows.mk₀ A')) :=
    Edge.mk (SSet.yonedaEquiv L)
      (hext _ _ ((δ_naturality_apply _ 1 _).trans ((congrArg _ hf).trans r.src_eq))
        ((δ_naturality_apply _ 1 _).trans (((congrArg _ hs).trans
          (δ_comp_σ_succ_apply (i := (0 : Fin 1)) _)).trans (hv A).symm)))
      (hext _ _ ((δ_naturality_apply _ 0 _).trans ((congrArg _ hf).trans r.tgt_eq))
        ((δ_naturality_apply _ 0 _).trans (((congrArg _ hs).trans
          (δ_comp_σ_self_apply (i := (0 : Fin 1)) _)).trans
            ((congrArg ComposableArrows.mk₀ hA).trans (hv A').symm))))
  have := InfinityCat.isEquivalence_hoFunctor_map he
  let vA : (nerve C : SSet.{u + 1}) _⦋0⦌ := ComposableArrows.mk₀ A
  let vA' : (nerve C : SSet.{u + 1}) _⦋0⦌ := ComposableArrows.mk₀ A'
  obtain ⟨z, hz⟩ : ∃ z : hoObj vA ⟶ hoObj vA', InfinityCat.imageClass e z = edgeClass g :=
    (hoFunctor.map e).toFunctor.map_surjective (X := hoObj vA) (Y := hoObj vA') (edgeClass g)
  obtain ⟨m₀, rfl⟩ := TwoCells.exists_homMk_eq z
  obtain ⟨m, rfl⟩ : ∃ m : A ⟶ A', nerve.edgeMk m = m₀ :=
    nerve.edgeMk_surjective m₀
  refine ⟨m, ?_, ?_⟩
  · have h := app_edge_eq_of_homMk_eq (pullback.snd Y.proj d)
      (e := (nerve.edgeMk m).map e) (e' := g) hz
    have h' : ((nerve.edgeMk m).map (nerveMap G)).edge =
        (nerve P.FullSubcategory).σ 0 (ComposableArrows.mk₀ (G.obj A)) :=
      ((congrArg (fun φ : (nerve C : SSet.{u + 1}) ⟶ nerve P.FullSubcategory =>
        φ.app (op ⦋1⦌) (nerve.edgeMk m).edge) hsnd).symm.trans h).trans hs
    refine (nerve.homEquiv_edgeMk (G.map m)).symm.trans
      (homEquiv_of_edge_eq_σ (nerve.edgeMk (G.map m)) ?_ (congrArg ComposableArrows.mk₀ hA.symm))
    exact (CategoryTheory.nerveMap_app_mk₁ G m).symm.trans h'
  · refine (congrArg (InfinityCat.imageClass (pullback.fst Y.proj d)) hz).trans ?_
    exact (congrArg edgeClass (Edge.ext hf))

end Family

end LanglandsSpectral

end
