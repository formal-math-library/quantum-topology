import Canon.HigherCat.AlgGamma
import Canon.InfinityCat.DeltaOfSymmetric
import Canon.Lemmas.HigherCat.DeltaPowerMap
import Canon.Lemmas.InfinityCat.ElementsOrder
import Canon.Lemmas.InfinityCat.ElementsPullback
import Canon.Lemmas.InfinityCat.MappingVertices

/-!
# The powers of the nerve of a category of elements

For a functor `G` from pointed finite sets to sets, the nerve of the category of elements of
`G`, over the nerve of the pointed finite sets, is a map all of whose edges are coCartesian.
Its `m`-th power is computed on the nose: a family of objects indexed by the pointed finite
sets under `⟨m⟩` and related by coCartesian edges is determined by its member at the identity
of `⟨m⟩`, so the power is the nerve of the category of elements of the functor
`I ↦ G(⟨m⟩ ∧ cells of I)` on the opposite of `Δⁿ`.

## Main definitions and results

* `InfinityCat.elements_hom_ext`: a map to the nerve of a category of elements is determined by
  its image in the nerve of the base and its values on vertices.
* `InfinityCat.powerEval`: the functor sending a map `⟨m⟩ ⟶ ⟨k⟩` and an element `x` of
  `G(⟨m⟩ ∧ cells of I)` to the image of `x` in `G(⟨k⟩ ∧ cells of I)`.
* `InfinityCat.deltaPowerElementsIso`: the isomorphism from the `m`-th power to the nerve of
  the category of elements of `I ↦ G(⟨m⟩ ∧ cells of I)`, over the base.
* `InfinityCat.isDeltaOfSymmetric_deltaPower_of_iso`,
  `InfinityCat.isDeltaOfSymmetric_deltaPower_elements`: the `m`-th power comes from the nerve
  of the category of elements of `⟨k⟩ ↦ G(⟨m⟩ ∧ ⟨k⟩)`, and of every functor isomorphic to it.
* `InfinityCat.isDeltaOfSymmetric_deltaPower_one`: the first power comes from the nerve of the
  category of elements of `G` itself.
* `InfinityCat.exists_partialOrder_iso_deltaPower_elements`: with no tensor products used, the
  powers are nerves of partial orders.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CategoryTheory.Prod

namespace InfinityCat

/-! ### Maps to the nerve of a category of elements -/

section Elements

variable {B : Type u} [Category.{v} B] (F : B ⥤ Type u)

/-- A map to the nerve of a category of elements is determined by its composite with the
projection to the nerve of the base and by its values on vertices. -/
theorem elements_hom_ext {X : SSet.{max u v}} {f g : X ⟶ nerve F.Elements}
    (h : f ≫ nerveMap (CategoryOfElements.π F) = g ≫ nerveMap (CategoryOfElements.π F))
    (h0 : ∀ x : X _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  ext Δ z
  induction Δ using Opposite.rec with | _ Δ =>
  induction Δ using SimplexCategory.rec with | _ d =>
  have hf : ∀ φ : X ⟶ nerve F.Elements, (φ.app (op ⦋d⦌) z).obj 0 =
      (φ.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op z)).obj 0 := fun φ =>
    (congrArg (fun s : ComposableArrows F.Elements 0 => s.obj 0)
      (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op z)).symm
  refine elements_simplex_ext F _ _ (congrArg (fun φ => φ.app (op ⦋d⦌) z) h) ?_
  exact (hf f).trans ((congrArg (fun s : ComposableArrows F.Elements 0 => s.obj 0)
    (h0 _)).trans (hf g).symm)

/-- Two maps to the nerve of a category of elements with the same composite with the
projection that agree at the source of an edge agree at its target. -/
theorem elements_app_eq_of_edge {X : SSet.{max u v}} {f g : X ⟶ nerve F.Elements}
    (h : f ≫ nerveMap (CategoryOfElements.π F) = g ≫ nerveMap (CategoryOfElements.π F))
    (e : X _⦋1⦌) (h0 : f.app _ (X.δ 1 e) = g.app _ (X.δ 1 e)) :
    f.app _ (X.δ 0 e) = g.app _ (X.δ 0 e) := by
  have hf : ∀ φ : X ⟶ nerve F.Elements, (φ.app (op ⦋1⦌) e).obj 0 =
      (φ.app (op ⦋0⦌) (X.δ 1 e)).obj 0 := fun φ =>
    (congrArg (fun s : ComposableArrows F.Elements 0 => s.obj 0)
      (δ_naturality_apply φ 1 e)).symm
  have he : f.app (op ⦋1⦌) e = g.app (op ⦋1⦌) e := by
    refine elements_simplex_ext F _ _ (congrArg (fun φ => φ.app (op ⦋1⦌) e) h) ?_
    exact (hf f).trans ((congrArg (fun s : ComposableArrows F.Elements 0 => s.obj 0)
      h0).trans (hf g).symm)
  exact (δ_naturality_apply f 0 e).trans ((congrArg ((nerve F.Elements).δ 0) he).trans
    (δ_naturality_apply g 0 e).symm)

end Elements

/-! ### Evaluation of maps of two variables at a vertex -/

section General

variable {A Z C D : SSet.{u}}

/-- The map of two variables given by a map to a simplicial set of maps, at a vertex of the
first variable. -/
theorem curry_comp_evAt (a : 𝟙_ SSet.{u} ⟶ A) (f : A ⊗ Z ⟶ C) :
    MonoidalClosed.curry f ≫ evAt a C = (λ_ Z).inv ≫ a ▷ Z ≫ f := by
  rw [evAt, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]

/-- Evaluation at a vertex is natural in the target. -/
theorem ihom_map_comp_evAt (a : 𝟙_ SSet.{u} ⟶ A) (φ : C ⟶ D) :
    (ihom A).map φ ≫ evAt a D = evAt a C ≫ φ := by
  rw [evAt, evAt, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, Category.assoc,
    Category.assoc, ihom.ev_naturality]

end General

/-! ### The functor of the power -/

section Functor

variable (G : FinPtd.{u} ⥤ Type u) (n : ℕ) (a : FinPtd.{u})

/-- The cut functor followed by the smash product with a pointed finite set on the left. -/
abbrev cutSmash : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u} :=
  DeltaN.cut.{u} n ⋙ (Functor.curry.obj FinPtd.smash.{u}).obj a

/-- The functor `I ↦ G(a ∧ cells of I)` on the opposite of `Δⁿ`, for a functor `G` on pointed
finite sets and a pointed finite set `a`: its category of elements is the power of the
category of elements of `G` indexed by `a`. -/
abbrev powerFunctor : (DeltaN.{u} n)ᵒᵖ ⥤ Type u :=
  cutSmash n a ⋙ G

/-- The nerve of the projection from the category of elements of a functor on pointed finite
sets, as a map to the nerve of the pointed finite sets. -/
def elementsProj : nerve G.Elements ⟶ NFin.{u} :=
  nerveMap (CategoryOfElements.π G)

/-- The functor that sends a pointed map `g` from `a` to `k` and an element `x` of
`G(a ∧ cells of I)` to the image of `x` in `G(k ∧ cells of I)` under the map induced by `g`:
the family of objects, indexed by the pointed finite sets under `a`, whose member at the
identity of `a` is `x`. -/
def powerEval : Under a × (powerFunctor G n a).Elements ⥤ G.Elements where
  obj gx := ⟨FinPtd.smash.obj (gx.1.right, (DeltaN.cut.{u} n).obj gx.2.1),
    G.map (FinPtd.smash.map (gx.1.hom ×ₘ 𝟙 ((DeltaN.cut.{u} n).obj gx.2.1))) gx.2.2⟩
  map {gx gx'} uf := ⟨FinPtd.smash.map (uf.1.right ×ₘ (DeltaN.cut.{u} n).map uf.2.1), by
    have h1 : G.map (FinPtd.smash.map (𝟙 a ×ₘ (DeltaN.cut.{u} n).map uf.2.1)) gx.2.2 = gx'.2.2 :=
      uf.2.2
    have h2 : gx.1.hom ≫ uf.1.right = gx'.1.hom := Under.w uf.1
    have key : FinPtd.smash.map (gx.1.hom ×ₘ 𝟙 ((DeltaN.cut.{u} n).obj gx.2.1)) ≫
        FinPtd.smash.map (uf.1.right ×ₘ (DeltaN.cut.{u} n).map uf.2.1) =
        FinPtd.smash.map (𝟙 a ×ₘ (DeltaN.cut.{u} n).map uf.2.1) ≫
          FinPtd.smash.map (gx'.1.hom ×ₘ 𝟙 ((DeltaN.cut.{u} n).obj gx'.2.1)) := by
      rw [← FinPtd.smash.map_comp, ← FinPtd.smash.map_comp, prod_comp, prod_comp]
      dsimp only
      rw [h2, Category.id_comp, Category.id_comp, Category.comp_id]
    exact (Functor.map_comp_apply G _ _ _).symm.trans
      ((congrArg (fun φ => G.map φ gx.2.2) key).trans
        ((Functor.map_comp_apply G _ _ _).trans (congrArg _ h1)))⟩
  map_id gx := by
    apply CategoryOfElements.ext
    change FinPtd.smash.map (𝟙 gx.1.right ×ₘ (DeltaN.cut.{u} n).map (𝟙 gx.2.1)) = 𝟙 _
    rw [(DeltaN.cut.{u} n).map_id]
    exact FinPtd.smash.map_id _
  map_comp {gx gy gz} uf vf := by
    apply CategoryOfElements.ext
    change FinPtd.smash.map ((uf.1.right ≫ vf.1.right) ×ₘ
        (DeltaN.cut.{u} n).map (uf.2.1 ≫ vf.2.1)) =
      FinPtd.smash.map (uf.1.right ×ₘ (DeltaN.cut.{u} n).map uf.2.1) ≫
        FinPtd.smash.map (vf.1.right ×ₘ (DeltaN.cut.{u} n).map vf.2.1)
    rw [(DeltaN.cut.{u} n).map_comp, ← FinPtd.smash.map_comp]
    rfl

end Functor

/-! ### The power and the nerve of the category of elements -/

section Power

variable (G : FinPtd.{u} ⥤ Type u) (n : ℕ) (m : HigherCat.SegalGamma)

/-- The map of two variables that sends a pointed map from `⟨m⟩` to `⟨k⟩` and an element of
`G(⟨m⟩ ∧ cells of I)` to its image in `G(⟨k⟩ ∧ cells of I)`. -/
def powerEvalMap : gammaUnder.{u}.obj (op m) ⊗
    nerve (powerFunctor G n (FinPtd.ofGamma.{u}.obj m)).Elements ⟶ nerve G.Elements :=
  nerveProd (Under (FinPtd.ofGamma.{u}.obj m))
    (powerFunctor G n (FinPtd.ofGamma.{u}.obj m)).Elements ≫
    nerveMap (powerEval G n (FinPtd.ofGamma.{u}.obj m))

/-- The projection from the nerve of the category of elements of `I ↦ G(⟨m⟩ ∧ cells of I)` to
the nerve of the opposite of `Δⁿ`. -/
def powerProj : nerve (powerFunctor G n (FinPtd.ofGamma.{u}.obj m)).Elements ⟶ NDelta.{u} n :=
  nerveMap (CategoryOfElements.π (powerFunctor G n (FinPtd.ofGamma.{u}.obj m)))

/-- The map from the nerve of the category of elements of `I ↦ G(⟨m⟩ ∧ cells of I)` to the
simplicial set containing the `m`-th power: an element goes to the family of its images, with
its object of `Δⁿ`. -/
noncomputable def toPowerAmbient :
    nerve (powerFunctor G n (FinPtd.ofGamma.{u}.obj m)).Elements ⟶
      (ihom (gammaUnder.{u}.obj (op m))).obj (nerve G.Elements) ⊗ NDelta.{u} n :=
  lift (MonoidalClosed.curry (powerEvalMap G n m)) (powerProj G n m)

/-- The family of the images of an element of `G(⟨m⟩ ∧ cells of I)` lies over the map sending
a pointed map from `⟨m⟩` to `⟨k⟩` to `⟨k⟩ ∧ cells of I`. -/
theorem powerEvalMap_comp :
    powerEvalMap G n m ≫ elementsProj G =
      (gammaUnder.{u}.obj (op m) ◁ powerProj G n m) ≫ gammaBase.{u} n m := by
  rfl

/-- The family of the images of an element lies over the base map of the power. -/
theorem toPowerAmbient_fst_comp :
    toPowerAmbient G n m ≫ fst _ _ ≫
      (ihom (gammaUnder.{u}.obj (op m))).map (elementsProj G) =
      toPowerAmbient G n m ≫ snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} n m) := by
  rw [toPowerAmbient, lift_fst_assoc, lift_snd_assoc, ← MonoidalClosed.curry_natural_right,
    ← MonoidalClosed.curry_natural_left, powerEvalMap_comp]

/-- The family of the images of an element is a simplex of the `m`-th power: it lies over the
base map, and every edge of the nerve of a category of elements is coCartesian. -/
theorem range_toPowerAmbient_le :
    Subcomplex.range (toPowerAmbient G n m) ≤
      deltaPower (elementsProj G) n m := by
  rintro Δ _ ⟨s, rfl⟩
  refine ⟨?_, fun v e => isCoCartesianEdge_nerveMap_π G _⟩
  change (toPowerAmbient G n m ≫ fst _ _ ≫
      (ihom (gammaUnder.{u}.obj (op m))).map (elementsProj G)).app Δ s =
    (toPowerAmbient G n m ≫ snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} n m)).app Δ s
  rw [toPowerAmbient_fst_comp]

/-- The map from the nerve of the category of elements of `I ↦ G(⟨m⟩ ∧ cells of I)` to the
`m`-th power. -/
noncomputable def toPower :
    nerve (powerFunctor G n (FinPtd.ofGamma.{u}.obj m)).Elements ⟶
      (deltaPower (elementsProj G) n m : SSet.{u}) :=
  Subcomplex.lift (toPowerAmbient G n m) (range_toPowerAmbient_le G n m)

/-- The vertex of the nerve of the pointed finite sets under `⟨m⟩` given by the identity of
`⟨m⟩`, as a map from the unit. -/
noncomputable def underIdPt : 𝟙_ SSet.{u} ⟶ gammaUnder.{u}.obj (op m) :=
  (unitHomEquiv _).symm (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m))))

/-- At the identity of `⟨m⟩` the base map of the `m`-th power is the nerve of the functor
`I ↦ ⟨m⟩ ∧ cells of I`. -/
theorem underIdPt_gammaBase :
    (λ_ (NDelta.{u} n)).inv ≫ underIdPt.{u} m ▷ NDelta.{u} n ≫ gammaBase.{u} n m =
      nerveMap (cutSmash n (FinPtd.ofGamma.{u}.obj m)) := by
  ext Δ t
  rfl

/-- Evaluation of the families of the `m`-th power at the identity of `⟨m⟩`. -/
noncomputable def powerAtId :
    (deltaPower (elementsProj G) n m : SSet.{u}) ⟶ nerve G.Elements :=
  (deltaPower (elementsProj G) n m).ι ≫ fst _ _ ≫
    evAt (underIdPt.{u} m) (nerve G.Elements)

/-- The member at the identity of `⟨m⟩` of a family of the `m`-th power lies over
`⟨m⟩ ∧ cells of I`. -/
theorem powerAtId_comp :
    powerAtId G n m ≫ elementsProj G =
      deltaPower.proj (elementsProj G) n m ≫
        nerveMap (cutSmash n (FinPtd.ofGamma.{u}.obj m)) := by
  have h1 : powerAtId G n m ≫ elementsProj G =
      ((deltaPower (elementsProj G) n m).ι ≫ fst _ _ ≫
          (ihom (gammaUnder.{u}.obj (op m))).map (elementsProj G)) ≫
            evAt (underIdPt.{u} m) NFin.{u} := by
    rw [powerAtId]
    simp only [Category.assoc]
    rw [ihom_map_comp_evAt]
  rw [h1, deltaPower_ι_fst_comp, Category.assoc, Category.assoc, curry_comp_evAt,
    underIdPt_gammaBase]
  rfl

/-- The map from the `m`-th power to the nerve of the category of elements of
`I ↦ G(⟨m⟩ ∧ cells of I)`: a family goes to its member at the identity of `⟨m⟩`. -/
noncomputable def fromPower :
    (deltaPower (elementsProj G) n m : SSet.{u}) ⟶
      nerve (powerFunctor G n (FinPtd.ofGamma.{u}.obj m)).Elements :=
  (isPullback_nerveMap_elements_precomp (cutSmash n (FinPtd.ofGamma.{u}.obj m)) G).lift
    (powerAtId G n m) (deltaPower.proj (elementsProj G) n m)
    (powerAtId_comp G n m)

/-- The member at the identity of `⟨m⟩` of a family, as an element of `G`. -/
@[reassoc]
theorem fromPower_precomp :
    fromPower G n m ≫ nerveMap (Functor.Elements.precomp
      (cutSmash n (FinPtd.ofGamma.{u}.obj m)) G) = powerAtId G n m :=
  IsPullback.lift_fst _ _ _ _

/-- The map from the `m`-th power lies over the base. -/
@[reassoc]
theorem fromPower_powerProj :
    fromPower G n m ≫ powerProj G n m = deltaPower.proj (elementsProj G) n m :=
  IsPullback.lift_snd _ _ _ _

/-- The member at the identity of `⟨m⟩` of the family of the images of an element is the
element. -/
theorem underIdPt_powerEvalMap :
    (λ_ _).inv ≫ underIdPt.{u} m ▷ _ ≫ powerEvalMap G n m =
      nerveMap (Functor.Elements.precomp (cutSmash n (FinPtd.ofGamma.{u}.obj m)) G) := by
  ext Δ s
  induction Δ using Opposite.rec with | _ Δ =>
  induction Δ using SimplexCategory.rec with | _ d =>
  refine elements_simplex_ext G _ _ rfl ?_
  change (powerEval G n (FinPtd.ofGamma.{u}.obj m)).obj
      (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m)), s.obj 0) =
    (Functor.Elements.precomp (cutSmash n (FinPtd.ofGamma.{u}.obj m)) G).obj (s.obj 0)
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact (congrArg (fun φ => G.map φ (s.obj 0).2) (FinPtd.smash.map_id _)).trans
    (Functor.map_id_apply G _ _)

/-- The map to the `m`-th power, followed by the inclusion of the power. -/
@[reassoc]
theorem toPower_ι :
    toPower G n m ≫ (deltaPower (elementsProj G) n m).ι = toPowerAmbient G n m :=
  Subcomplex.lift_ι _ _

/-- The member at the identity of `⟨m⟩` of the family of an element is the element. -/
@[reassoc]
theorem toPower_powerAtId :
    toPower G n m ≫ powerAtId G n m =
      nerveMap (Functor.Elements.precomp (cutSmash n (FinPtd.ofGamma.{u}.obj m)) G) := by
  rw [powerAtId, toPower_ι_assoc, toPowerAmbient, lift_fst_assoc, curry_comp_evAt,
    underIdPt_powerEvalMap]

/-- The map to the `m`-th power lies over the base. -/
theorem toPower_proj :
    toPower G n m ≫ deltaPower.proj (elementsProj G) n m = powerProj G n m := by
  rw [deltaPower.proj, toPower_ι_assoc, toPowerAmbient, lift_snd]

/-- The family of the images of an element has the element as its member at the identity of
`⟨m⟩`. -/
theorem toPower_fromPower : toPower G n m ≫ fromPower G n m = 𝟙 _ := by
  apply (isPullback_nerveMap_elements_precomp (cutSmash n (FinPtd.ofGamma.{u}.obj m)) G).hom_ext
  · rw [Category.assoc, fromPower_precomp, toPower_powerAtId, Category.id_comp]
  · rw [Category.assoc]
    exact (congrArg (toPower G n m ≫ ·) (fromPower_powerProj G n m)).trans
      ((toPower_proj G n m).trans (Category.id_comp _).symm)

/-- The value of the vertex of the identity of `⟨m⟩`. -/
theorem underIdPt_app :
    (underIdPt.{u} m).app (op ⦋0⦌) PUnit.unit =
      nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m))) :=
  (unitHomEquiv (gammaUnder.{u}.obj (op m))).apply_symm_apply _

/-- Two maps from the product of the nerve of the pointed finite sets under `⟨m⟩` with a
simplicial set to the nerve of a category of elements that have the same composite with the
projection and agree at the identity of `⟨m⟩` are equal. -/
theorem under_tensor_hom_ext {S : SSet.{u}}
    {f g : gammaUnder.{u}.obj (op m) ⊗ S ⟶ nerve G.Elements}
    (h : f ≫ elementsProj G = g ≫ elementsProj G)
    (h0 : (λ_ S).inv ≫ underIdPt.{u} m ▷ S ≫ f = (λ_ S).inv ≫ underIdPt.{u} m ▷ S ≫ g) :
    f = g := by
  refine elements_hom_ext G h fun w => ?_
  obtain ⟨g₀, hg₀⟩ := nerveEquiv.symm.surjective w.1
  let E := nerve.edgeMk (Under.homMk g₀.hom (Category.id_comp _) :
    Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m)) ⟶ g₀)
  let e : (gammaUnder.{u}.obj (op m) ⊗ S) _⦋1⦌ := (E.edge, S.σ 0 w.2)
  have h1 : (gammaUnder.{u}.obj (op m) ⊗ S).δ 1 e =
      ((underIdPt.{u} m).app (op ⦋0⦌) PUnit.unit, w.2) :=
    Prod.ext (E.src_eq.trans (underIdPt_app m).symm) (δ_comp_σ_succ_apply (i := 0) w.2)
  have h2 : (gammaUnder.{u}.obj (op m) ⊗ S).δ 0 e = w :=
    Prod.ext (E.tgt_eq.trans hg₀) (δ_comp_σ_self_apply (i := 0) w.2)
  have key := elements_app_eq_of_edge G h e (by
    rw [h1]
    exact congrArg (fun φ : S ⟶ nerve G.Elements => φ.app (op ⦋0⦌) w.2) h0)
  rw [h2] at key
  exact key

/-- A family of the `m`-th power is the family of the images of its member at the identity of
`⟨m⟩`: both lie over the same map to the nerve of the pointed finite sets and agree at the
identity. -/
theorem fromPower_toPower : fromPower G n m ≫ toPower G n m = 𝟙 _ := by
  rw [← cancel_mono (deltaPower (elementsProj G) n m).ι, Category.assoc, toPower_ι,
    Category.id_comp]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, toPowerAmbient, lift_fst]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    refine under_tensor_hom_ext G m ?_ ?_
    · rw [Category.assoc, powerEvalMap_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
        fromPower_powerProj, ← MonoidalClosed.uncurry_natural_right, Category.assoc,
        deltaPower_ι_fst_comp, ← Category.assoc, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry]
      rfl
    · rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, underIdPt_powerEvalMap,
        fromPower_precomp, ← curry_comp_evAt, MonoidalClosed.curry_uncurry, powerAtId,
        Category.assoc]
  · rw [Category.assoc, toPowerAmbient, lift_snd, fromPower_powerProj]
    rfl

/-- The `m`-th power of the nerve of the category of elements of `G` is the nerve of the
category of elements of the functor `I ↦ G(⟨m⟩ ∧ cells of I)`. -/
noncomputable def deltaPowerElementsIso :
    (deltaPower (elementsProj G) n m : SSet.{u}) ≅
      nerve (powerFunctor G n (FinPtd.ofGamma.{u}.obj m)).Elements where
  hom := fromPower G n m
  inv := toPower G n m
  hom_inv_id := fromPower_toPower G n m
  inv_hom_id := toPower_fromPower G n m

/-- The power, as the nerve of a category of elements, lies over the base. -/
theorem deltaPowerElementsIso_hom_comp :
    (deltaPowerElementsIso G n m).hom ≫ powerProj G n m =
      deltaPower.proj (elementsProj G) n m :=
  fromPower_powerProj G n m

/-- The `m`-th power of the nerve of the category of elements of a functor `G` on pointed
finite sets comes from the nerve of the category of elements of every functor isomorphic to
`⟨k⟩ ↦ G(⟨m⟩ ∧ ⟨k⟩)`: it is its pullback along the cut functor. -/
theorem isDeltaOfSymmetric_deltaPower_of_iso {F : FinPtd.{u} ⥤ Type u}
    (e : (Functor.curry.obj FinPtd.smash.{u}).obj (FinPtd.ofGamma.{u}.obj m) ⋙ G ≅ F) :
    IsDeltaOfSymmetric (V := nerve F.Elements) (nerveMap (CategoryOfElements.π F))
      (deltaPower.proj (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) n m) := by
  have left : IsPullback (fromPower G n m) (deltaPower.proj (elementsProj G) n m)
      (powerProj G n m) (𝟙 (NDelta.{u} n)) :=
    haveI : IsIso (fromPower G n m) := (deltaPowerElementsIso G n m).isIso_hom
    IsPullback.of_horiz_isIso ⟨by rw [fromPower_powerProj, Category.comp_id]⟩
  have right := isPullback_nerveMap_elements_of_iso (DeltaN.cut.{u} n) F
    (F := powerFunctor G n (FinPtd.ofGamma.{u}.obj m))
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (DeltaN.cut.{u} n) e)
  have e' : 𝟙 (NDelta.{u} n) ≫ NDelta.cut.{u} n = NDelta.cut n := Category.id_comp _
  refine ⟨fromPower G n m ≫ nerveMap (NatTrans.mapElements (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (DeltaN.cut.{u} n) e).hom) ≫
      nerveMap (Functor.Elements.precomp (DeltaN.cut.{u} n) F), ?_⟩
  rw [← e']
  exact left.paste_horiz right

/-- The `m`-th power of the nerve of the category of elements of a functor `G` on pointed
finite sets comes from the nerve of the category of elements of the functor
`⟨k⟩ ↦ G(⟨m⟩ ∧ ⟨k⟩)`: it is its pullback along the cut functor. -/
theorem isDeltaOfSymmetric_deltaPower_elements :
    IsDeltaOfSymmetric (V := nerve ((Functor.curry.obj FinPtd.smash.{u}).obj
        (FinPtd.ofGamma.{u}.obj m) ⋙ G).Elements)
      (nerveMap (CategoryOfElements.π ((Functor.curry.obj FinPtd.smash.{u}).obj
        (FinPtd.ofGamma.{u}.obj m) ⋙ G)))
      (deltaPower.proj (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) n m) :=
  isDeltaOfSymmetric_deltaPower_of_iso G n m (Iso.refl _)

/-- The smash product with `{*, 1}` on the left is isomorphic to the identity functor of the
category of pointed finite sets: the point `(0, y)` corresponds to `y`. -/
def FinPtd.oneSmashIso :
    (Functor.curry.obj FinPtd.smash.{u}).obj (FinPtd.of 1) ≅ 𝟭 FinPtd.{u} :=
  NatIso.ofComponents
    (fun b =>
      { hom := fun (i : Fin (1 * b.card)) => some (finProdFinEquiv.symm i).2
        inv := fun (y : Fin b.card) =>
          (some (finProdFinEquiv ((0 : Fin 1), y)) : Option (Fin (1 * b.card)))
        hom_inv_id := by
          funext (i : Fin (1 * b.card))
          change some (finProdFinEquiv ((0 : Fin 1), (finProdFinEquiv.symm i).2)) = some i
          rw [Subsingleton.elim (0 : Fin 1) (finProdFinEquiv.symm i).1, Prod.mk.eta,
            Equiv.apply_symm_apply]
        inv_hom_id := by
          funext (y : Fin b.card)
          change some (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 1), y))).2 = some y
          rw [Equiv.symm_apply_apply] })
    (by
      intro b b' f
      funext (i : Fin (1 * b.card))
      change ((some (finProdFinEquiv.symm i).1).bind fun x =>
          (f (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv (x, y)).bind
          (fun j => some (finProdFinEquiv.symm j).2) =
        (some (finProdFinEquiv.symm i).2).bind f
      rw [Option.bind_some, Option.bind_some]
      cases f (finProdFinEquiv.symm i).2 with
      | none => rfl
      | some y => simp only [Option.map_some, Option.bind_some, Equiv.symm_apply_apply])

/-- The first power of the nerve of the category of elements of a functor `G` on pointed
finite sets comes from that nerve itself: it is its pullback along the cut functor. -/
theorem isDeltaOfSymmetric_deltaPower_one :
    IsDeltaOfSymmetric (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G))
      (deltaPower.proj (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) n
        (1 : ℕ)) :=
  isDeltaOfSymmetric_deltaPower_of_iso G n (1 : ℕ)
    (Functor.isoWhiskerRight FinPtd.oneSmashIso.{u} G ≪≫ Functor.leftUnitor G)

/-- With no tensor products used (`n = 0`), every power of the nerve of the category of
elements of a functor `G` on pointed finite sets is isomorphic to the nerve of a partial
order: the elements of `G(⟨m⟩ ∧ ⟨1⟩)`, with the order in which `x ≤ y` only if `x = y`. -/
theorem exists_partialOrder_iso_deltaPower_elements :
    ∃ (P : Type u) (_ : PartialOrder P), Nonempty (nerve P ≅
      (deltaPower (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) 0 m :
        SSet.{u})) := by
  have : Subsingleton (DeltaN.{u} 0)ᵒᵖ :=
    ⟨fun X Y => Opposite.unop_injective (ULift.ext _ _ (funext fun k => k.elim0))⟩
  have : Quiver.IsThin (DeltaN.{u} 0)ᵒᵖ := fun X Y =>
    ⟨fun f g => Quiver.Hom.unop_inj (funext fun k => k.elim0)⟩
  exact ⟨ElementsOrder (powerFunctor G 0 (FinPtd.ofGamma.{u}.obj m)), inferInstance,
    ⟨(elementsOrderIso _).symm ≪≫ (deltaPowerElementsIso G 0 m).symm⟩⟩

end Power

end InfinityCat
