import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath
import Canon.Lemmas.InfinityCat.PathFibreProduct.Invariance
import Canon.Lemmas.InfinityCat.PathReplacementEquivalence
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal

/-!
# Fibre products by paths over the source of one of the maps

For `f : X ⟶ V` and `g : U ⟶ V` over `S`, the graph of `g` is a section of `V ×_S U ⟶ U`, and the
fibre product by paths over `U` of `f ×_S U` with this section is the fibre product by paths of
`f` and `g`, over `U` by its second projection.  If `g` factors through a terminal object, this is
the product with `U` of a fibre product by paths.

Equivalences over a base compose, and a map over `W` of left fibrations over `W`, itself left
fibred over `S`, is an equivalence over `W` when it is one over `S`.

## Main results

* `InfinityCat.IsEquivalenceOver.trans`, `InfinityCat.isEquivalenceOver_of_overIso`
* `InfinityCat.pathFibreProduct.isEquivalenceOver_changeBase`
* `InfinityCat.pathFibreProduct.graphFibreIso`, `InfinityCat.pathFibreProduct.unitFibreIso`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet
open SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

variable {S : SSet.{u}}

/-- An inverse of an equivalence over the base of left fibrations is an equivalence over it. -/
theorem IsEquivalenceOver.exists_overHom_inverse {X Y : Over S} {e : X ⟶ Y}
    (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom)
    (h : IsEquivalenceOver X.hom Y.hom e.left) :
    ∃ e' : Y ⟶ X, IsEquivalenceOver Y.hom X.hom e'.left :=
  ⟨Over.homMk h.2.choose h.2.choose_spec.1, h.2.choose_spec.1, e.left, Over.w e,
    CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hY)
      h.2.choose_spec.2.2,
    CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hX)
      h.2.choose_spec.2.1⟩

/-- Equivalences over the base of left fibrations compose. -/
theorem IsEquivalenceOver.trans {X Y Z : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
    {a : X ⟶ Y} {b : Y ⟶ Z} (hp : leftFibrations p) (hr : leftFibrations r)
    (ha : IsEquivalenceOver p q a) (hb : IsEquivalenceOver q r b) :
    IsEquivalenceOver p r (a ≫ b) := by
  obtain ⟨ha₀, a', ha', ha₁, ha₂⟩ := ha
  obtain ⟨hb₀, b', hb', hb₁, hb₂⟩ := hb
  have := hp.innerFibration
  have := hr.innerFibration
  refine ⟨by rw [Category.assoc, hb₀, ha₀], b' ≫ a', by rw [Category.assoc, ha', hb'], ?_, ?_⟩
  · refine CatTransfer.areNaturallyEquivalentOver_trans
      (leftFibrations.isCoCartesianFibration hp) ha₁ ?_
    simpa only [Category.assoc, Category.id_comp] using
      CatTransfer.areNaturallyEquivalentOver_comp_left a
        (CatTransfer.areNaturallyEquivalentOver_comp_right (r := p) a' ha' hb₁)
  · refine CatTransfer.areNaturallyEquivalentOver_trans
      (leftFibrations.isCoCartesianFibration hr) ?_ hb₂
    simpa only [Category.assoc, Category.id_comp] using
      CatTransfer.areNaturallyEquivalentOver_comp_left b'
        (CatTransfer.areNaturallyEquivalentOver_comp_right (r := r) b hb₀ ha₂)

/-- An isomorphism over the base of left fibrations is an equivalence over it. -/
theorem isEquivalenceOver_of_overIso {X Y : Over S} (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (i : X ≅ Y) : IsEquivalenceOver X.hom Y.hom i.hom.left := by
  have := hX.innerFibration
  have := hY.innerFibration
  refine ⟨Over.w _, i.inv.left, Over.w _, ?_, ?_⟩
  · rw [← Over.comp_left, i.hom_inv_id, Over.id_left]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  · rw [← Over.comp_left, i.inv_hom_id, Over.id_left]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _

namespace pathFibreProduct

/-- **Change of base.** A map over `W` of left fibrations over `W` that is an equivalence over `S`
is one over `W`. -/
theorem isEquivalenceOver_changeBase [Quasicategory S] {W : Over S} (hW : leftFibrations W.hom)
    {A B : Over W.left} (hA : leftFibrations A.hom) (hB : leftFibrations B.hom) (h : A ⟶ B)
    (he : IsEquivalenceOver (A.hom ≫ W.hom) (B.hom ≫ W.hom) h.left) :
    IsEquivalenceOver A.hom B.hom h.left := by
  have : Quasicategory W.left := DerivedGeometry.quasicategory_of_leftFibrations hW
  refine isEquivalenceOver_of_rlp_monomorphisms_fst_id h hA hB ?_
  let P := pathFibreProduct (𝟙 B) h
  have hP : leftFibrations P.hom := leftFibrations_hom _ _ hB hA hB
  have hp : leftFibrations (fst (𝟙 B) h).left := leftFibrations_fst_id h hA hB
  have w : h ≫ 𝟙 B = 𝟙 A ≫ h := by simp
  let c : A ⟶ P := lift h (𝟙 A) w
  have hc₂ : c.left ≫ (snd (𝟙 B) h).left = 𝟙 A.left := (lift_projections h (𝟙 A) w).2.1
  obtain ⟨H, hH, hH₀, hH₁, -⟩ :=
    LeftStraighten.exists_contraction_of_section (trivialFibrations_snd_id h hB) hc₂
  have hAS : leftFibrations (A.hom ≫ W.hom) := leftHornInclusions.{u}.rlp.comp_mem _ _ hA hW
  have hBS : leftFibrations (B.hom ≫ W.hom) := leftHornInclusions.{u}.rlp.comp_mem _ _ hB hW
  have hPS : leftFibrations (P.hom ≫ W.hom) := leftHornInclusions.{u}.rlp.comp_mem _ _ hP hW
  have := hAS.innerFibration
  -- the second projection is an equivalence over `S`
  have hsnd : IsEquivalenceOver (P.hom ≫ W.hom) (A.hom ≫ W.hom) (snd (𝟙 B) h).left := by
    refine ⟨Over.w_assoc _ _, c.left, Over.w_assoc c _, ?_, ?_⟩
    · refine areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (P.hom ≫ W.hom))
        (Q := Over.mk (P.hom ≫ W.hom)) hPS H hH₀ hH₁ ?_
      have e : H ≫ P.hom = CartesianMonoidalCategory.fst _ _ ≫ P.hom :=
        (congrArg (H ≫ ·) (Over.w (snd (𝟙 B) h)).symm).trans
          (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.hom) hH)).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w (snd (𝟙 B) h)))))
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ W.hom) e).trans (Category.assoc _ _ _))
    · rw [show c.left ≫ (snd (𝟙 B) h).left = 𝟙 _ from hc₂]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _
  have hcomp : AreNaturallyEquivalentOver (B.hom ≫ W.hom) (fst (𝟙 B) h).left
      ((snd (𝟙 B) h).left ≫ h.left) := by
    have e₁ : ι₁ ≫ homotopy (𝟙 B) h = (snd (𝟙 B) h).left ≫ h.left := ι₁_homotopy (𝟙 B) h
    have e₀ : ι₀ ≫ homotopy (𝟙 B) h = (fst (𝟙 B) h).left :=
      (ι₀_homotopy (𝟙 B) h).trans (Category.comp_id _)
    have e : homotopy (𝟙 B) h ≫ B.hom = CartesianMonoidalCategory.fst _ _ ≫ P.hom :=
      homotopy_hom (𝟙 B) h
    refine areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (P.hom ≫ W.hom))
      (Q := Over.mk (B.hom ≫ W.hom)) hBS (homotopy (𝟙 B) h) e₀ e₁ ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ W.hom) e).trans (Category.assoc _ _ _))
  obtain ⟨-, g, hg, hg₁, hg₂⟩ := hsnd.trans hPS hBS he
  have := hPS.innerFibration
  have := hBS.innerFibration
  refine rlp_monomorphisms_of_isEquivalenceOver hp hBS (p := P.hom ≫ W.hom)
    ⟨Over.w_assoc _ _, g, hg, ?_, ?_⟩
  · exact CatTransfer.areNaturallyEquivalentOver_trans (leftFibrations.isCoCartesianFibration hPS)
      hg₁ (CatTransfer.areNaturallyEquivalentOver_comp_right g hg
        (CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hBS)
          hcomp))
  · exact CatTransfer.areNaturallyEquivalentOver_trans (leftFibrations.isCoCartesianFibration hBS)
      (CatTransfer.areNaturallyEquivalentOver_comp_left g hcomp) hg₂

/-- The product with `U`, over `U`. -/
abbrev overSource (X U : Over S) : Over U.left := Over.mk (pullback.snd X.hom U.hom)

variable {X U V : Over S}

/-- The product with `U` of a map, over `U`. -/
def overSourceMap (f : X ⟶ V) (U : Over S) : overSource X U ⟶ overSource V U :=
  Over.homMk (U := overSource X U) (V := overSource V U)
    (pullback.lift (pullback.fst X.hom U.hom ≫ f.left) (pullback.snd X.hom U.hom)
      (by rw [Category.assoc, Over.w f]; exact pullback.condition))
    (pullback.lift_snd _ _ _)

theorem overSourceMap_left_fst (f : X ⟶ V) (U : Over S) :
    (overSourceMap f U).left ≫ pullback.fst V.hom U.hom = pullback.fst X.hom U.hom ≫ f.left :=
  pullback.lift_fst _ _ _

theorem overSourceMap_left_snd (f : X ⟶ V) (U : Over S) :
    (overSourceMap f U).left ≫ pullback.snd V.hom U.hom = pullback.snd X.hom U.hom :=
  pullback.lift_snd _ _ _

/-- The graph of a map out of `U`, as a section over `U`. -/
def graphSection (g : U ⟶ V) : Over.mk (𝟙 U.left) ⟶ overSource V U :=
  Over.homMk (U := Over.mk (𝟙 U.left)) (V := overSource V U)
    (pullback.lift g.left (𝟙 U.left) ((Over.w g).trans (Category.id_comp _).symm))
    (pullback.lift_snd _ _ _)

theorem graphSection_left_fst (g : U ⟶ V) :
    (graphSection g).left ≫ pullback.fst V.hom U.hom = g.left :=
  pullback.lift_fst _ _ _

theorem graphSection_left_snd (g : U ⟶ V) :
    (graphSection g).left ≫ pullback.snd V.hom U.hom = 𝟙 U.left :=
  pullback.lift_snd _ _ _

variable (f : X ⟶ V) (g : U ⟶ V)

/-- The fibre product by paths over `U` with a graph. -/
abbrev graphFibre : Over U.left := pathFibreProduct (overSourceMap f U) (graphSection g)

theorem graphFibre_snd :
    (snd (overSourceMap f U) (graphSection g)).left = (graphFibre f g).hom :=
  (Category.comp_id _).symm.trans (Over.w (snd (overSourceMap f U) (graphSection g)))

/-- The point of `X` in a point of the fibre product by paths with a graph. -/
def graphFibreFst : Over.mk ((graphFibre f g).hom ≫ U.hom) ⟶ X :=
  Over.homMk ((fst (overSourceMap f U) (graphSection g)).left ≫ pullback.fst X.hom U.hom)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ U.hom) (Over.w (fst (overSourceMap f U) (graphSection g)))))))

/-- The point of `U` in a point of the fibre product by paths with a graph. -/
def graphFibreSnd : Over.mk ((graphFibre f g).hom ≫ U.hom) ⟶ U :=
  Over.homMk (graphFibre f g).hom rfl

/-- The fibre product by paths with a graph, mapped to the fibre product by paths. -/
def graphFibreHom : Over.mk ((graphFibre f g).hom ≫ U.hom) ⟶ pathFibreProduct f g :=
  ofPath (graphFibreFst f g) (graphFibreSnd f g)
    (homotopy (overSourceMap f U) (graphSection g) ≫ pullback.fst V.hom U.hom)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ U.hom) (homotopy_hom (overSourceMap f U) (graphSection g))).trans
          (Category.assoc _ _ _)))))
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst V.hom U.hom)
        (ι₀_homotopy (overSourceMap f U) (graphSection g))).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (overSourceMap_left_fst f U)).trans
          (Category.assoc _ _ _).symm))))
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst V.hom U.hom)
        (ι₁_homotopy (overSourceMap f U) (graphSection g))).trans
        ((Category.assoc _ _ _).trans
          (congrArg₂ (· ≫ ·) (graphFibre_snd f g) (graphSection_left_fst g)))))

/-- The points of a point of the fibre product by paths, as one of the product with `U`. -/
def graphFibrePair : Over.mk (snd f g).left ⟶ overSource X U :=
  Over.homMk (pullback.lift (fst f g).left (snd f g).left
    ((Over.w (fst f g)).trans (Over.w (snd f g)).symm)) (pullback.lift_snd _ _ _)

/-- The path of a point of the fibre product by paths, in the product with `U`. -/
def graphFibrePath : (pathFibreProduct f g).left ⊗ Δ[1] ⟶ pullback V.hom U.hom :=
  pullback.lift (homotopy f g) (CartesianMonoidalCategory.fst _ _ ≫ (snd f g).left)
    ((homotopy_hom f g).trans
      ((congrArg (_ ≫ ·) (Over.w (snd f g)).symm).trans (Category.assoc _ _ _).symm))

theorem graphFibrePath_fst : graphFibrePath f g ≫ pullback.fst V.hom U.hom = homotopy f g :=
  pullback.lift_fst _ _ _

theorem graphFibrePath_snd : graphFibrePath f g ≫ pullback.snd V.hom U.hom =
    CartesianMonoidalCategory.fst _ _ ≫ (snd f g).left :=
  pullback.lift_snd _ _ _

/-- The fibre product by paths, mapped to the fibre product by paths with a graph. -/
def graphFibreInv : Over.mk (snd f g).left ⟶ graphFibre f g :=
  ofPath (graphFibrePair f g) (Over.homMk (snd f g).left (Category.comp_id _))
    (graphFibrePath f g) (graphFibrePath_snd f g)
    (pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (graphFibrePath_fst f g)).trans
        ((ι₀_homotopy f g).trans ((pullback.lift_fst_assoc _ _ _ _).symm.trans
          ((congrArg (_ ≫ ·) (overSourceMap_left_fst f U).symm).trans
            (Category.assoc _ _ _).symm)))))
      ((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (graphFibrePath_snd f g)).trans
        ((ι₀_fst_assoc _ _).trans ((pullback.lift_snd _ _ _).symm.trans
          ((congrArg (_ ≫ ·) (overSourceMap_left_snd f U).symm).trans
            (Category.assoc _ _ _).symm))))))
    (pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (graphFibrePath_fst f g)).trans
        ((ι₁_homotopy f g).trans ((congrArg (_ ≫ ·) (graphSection_left_fst g).symm).trans
          (Category.assoc _ _ _).symm))))
      ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (graphFibrePath_snd f g)).trans
        ((ι₁_fst_assoc _ _).trans ((Category.comp_id _).symm.trans
          ((congrArg (_ ≫ ·) (graphSection_left_snd g).symm).trans
            (Category.assoc _ _ _).symm))))))

theorem graphFibreHom_fst :
    (graphFibreHom f g).left ≫ (fst f g).left =
      (fst (overSourceMap f U) (graphSection g)).left ≫ pullback.fst X.hom U.hom := by
  have h : graphFibreHom f g ≫ fst f g = graphFibreFst f g := ofPath_fst ..
  exact congrArg CommaMorphism.left h

theorem graphFibreHom_snd :
    (graphFibreHom f g).left ≫ (snd f g).left = (graphFibre f g).hom := by
  have h : graphFibreHom f g ≫ snd f g = graphFibreSnd f g := ofPath_snd ..
  exact congrArg CommaMorphism.left h

theorem graphFibreHom_homotopy :
    ((graphFibreHom f g).left ▷ Δ[1]) ≫ homotopy f g =
      homotopy (overSourceMap f U) (graphSection g) ≫ pullback.fst V.hom U.hom :=
  ofPath_homotopy ..

theorem graphFibreInv_fst :
    (graphFibreInv f g).left ≫ (fst (overSourceMap f U) (graphSection g)).left =
      (graphFibrePair f g).left := by
  have h : graphFibreInv f g ≫ fst (overSourceMap f U) (graphSection g) = graphFibrePair f g :=
    ofPath_fst ..
  exact congrArg CommaMorphism.left h

theorem graphFibreInv_homotopy :
    ((graphFibreInv f g).left ▷ Δ[1]) ≫ homotopy (overSourceMap f U) (graphSection g) =
      graphFibrePath f g :=
  ofPath_homotopy ..

theorem graphFibreInv_hom : (graphFibreInv f g).left ≫ (graphFibre f g).hom = (snd f g).left :=
  Over.w (graphFibreInv f g)

theorem graphFibreHom_inv :
    (graphFibreHom f g).left ≫ (graphFibreInv f g).left = 𝟙 (graphFibre f g).left := by
  refine hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) (graphFibreInv_fst f g))).trans
      (Eq.trans ?_ (Category.id_comp _).symm))
    exact pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (graphFibreHom_fst f g)))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((graphFibreHom_snd f g).trans
          (Over.w (fst (overSourceMap f U) (graphSection g))).symm)))
  · refine (Category.assoc _ _ _).trans ((congrArg (fun m ↦ _ ≫ _ ≫ m) (graphFibre_snd f g)).trans
      ((congrArg (_ ≫ ·) (graphFibreInv_hom f g)).trans
        ((graphFibreHom_snd f g).trans
          ((graphFibre_snd f g).symm.trans (Category.id_comp _).symm))))
  · have e := (comp_whiskerRight_assoc (graphFibreHom f g).left (graphFibreInv f g).left Δ[1]
      (homotopy (overSourceMap f U) (graphSection g))).trans
        (congrArg ((graphFibreHom f g).left ▷ Δ[1] ≫ ·) (graphFibreInv_homotopy f g))
    refine e.trans (Eq.trans (pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (graphFibrePath_fst f g)).trans
        (graphFibreHom_homotopy f g)))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (graphFibrePath_snd f g)).trans
        ((whiskerRight_fst_assoc _ _ _).trans ((congrArg (_ ≫ ·) (graphFibreHom_snd f g)).trans
          (homotopy_hom (overSourceMap f U) (graphSection g)).symm)))))
      (((congrArg (· ≫ homotopy (overSourceMap f U) (graphSection g))
        (id_whiskerRight _ Δ[1])).trans (Category.id_comp _)).symm))

theorem graphFibreInv_graphFibreHom :
    (graphFibreInv f g).left ≫ (graphFibreHom f g).left = 𝟙 (pathFibreProduct f g).left := by
  refine hom_ext ?_ ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (graphFibreHom_fst f g)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst X.hom U.hom)
        (graphFibreInv_fst f g)).trans
          ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm))))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (graphFibreHom_snd f g)).trans
      ((graphFibreInv_hom f g).trans (Category.id_comp _).symm))
  · exact (comp_whiskerRight_assoc _ _ _ _).trans
      ((congrArg (_ ≫ ·) (graphFibreHom_homotopy f g)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ pullback.fst V.hom U.hom) (graphFibreInv_homotopy f g)).trans
            ((graphFibrePath_fst f g).trans
              ((congrArg (· ≫ homotopy f g) (id_whiskerRight _ Δ[1])).trans
                (Category.id_comp _)).symm))))

/-- **Fibre products with graphs.** -/
def graphFibreIso : graphFibre f g ≅ Over.mk (snd f g).left :=
  Over.isoMk ⟨(graphFibreHom f g).left, (graphFibreInv f g).left, graphFibreHom_inv f g,
    graphFibreInv_graphFibreHom f g⟩ (graphFibreHom_snd f g)

variable (U) (e : Over.mk (𝟙 S) ⟶ V)

/-- The map to the base, as a map to the terminal object. -/
abbrev toBase : U ⟶ Over.mk (𝟙 S) := Over.homMk U.hom (Category.comp_id _)

theorem snd_eq_hom : (snd f e).left = (pathFibreProduct f e).hom :=
  (Category.comp_id _).symm.trans (Over.w (snd f e))

/-- The product with `U` of the fibre product by paths over a point, mapped to the fibre product by
paths with a map factoring through the point. -/
def unitFibreHom :
    Over.mk (pullback.snd (pathFibreProduct f e).hom U.hom ≫ U.hom) ⟶
      pathFibreProduct f (toBase U ≫ e) :=
  ofPath
    (Over.homMk (pullback.fst _ _ ≫ (fst f e).left)
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Over.w (fst f e))).trans pullback.condition)))
    (Over.homMk (pullback.snd _ _) rfl)
    (pullback.fst (pathFibreProduct f e).hom U.hom ▷ Δ[1] ≫ homotopy f e)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (homotopy_hom f e)).trans
      ((whiskerRight_fst_assoc _ _ _).trans (congrArg (_ ≫ ·) pullback.condition))))
    ((ι₀_comp_assoc _ _).trans ((congrArg (_ ≫ ·) (ι₀_homotopy f e)).trans
      (Category.assoc _ _ _).symm))
    ((ι₁_comp_assoc _ _).trans ((congrArg (_ ≫ ·) ((ι₁_homotopy f e).trans
      (congrArg (· ≫ e.left) (snd_eq_hom f e)))).trans
        ((pullback.condition_assoc _).trans rfl)))

/-- Forgetting the point of `U`. -/
def unitFibreForget : pathFibreProduct f (toBase U ≫ e) ⟶ pathFibreProduct f e :=
  ofPath (fst f (toBase U ≫ e)) (snd f (toBase U ≫ e) ≫ toBase U) (homotopy f (toBase U ≫ e))
    (homotopy_hom _ _) (ι₀_homotopy _ _) ((ι₁_homotopy _ _).trans (Category.assoc _ _ _).symm)

/-- The inverse of `unitFibreHom`. -/
def unitFibreInv :
    (pathFibreProduct f (toBase U ≫ e)).left ⟶ pullback (pathFibreProduct f e).hom U.hom :=
  pullback.lift (unitFibreForget U f e).left (snd f (toBase U ≫ e)).left
    ((Over.w (unitFibreForget U f e)).trans (Over.w (snd f (toBase U ≫ e))).symm)

theorem unitFibreHom_fst : (unitFibreHom U f e).left ≫ (fst f (toBase U ≫ e)).left =
    pullback.fst _ _ ≫ (fst f e).left := by
  have h : unitFibreHom U f e ≫ fst f (toBase U ≫ e) = Over.homMk _ _ := ofPath_fst ..
  exact congrArg CommaMorphism.left h

theorem unitFibreHom_snd : (unitFibreHom U f e).left ≫ (snd f (toBase U ≫ e)).left =
    pullback.snd (pathFibreProduct f e).hom U.hom := by
  have h : unitFibreHom U f e ≫ snd f (toBase U ≫ e) = Over.homMk _ _ := ofPath_snd ..
  exact congrArg CommaMorphism.left h

theorem unitFibreHom_homotopy : (unitFibreHom U f e).left ▷ Δ[1] ≫ homotopy f (toBase U ≫ e) =
    pullback.fst (pathFibreProduct f e).hom U.hom ▷ Δ[1] ≫ homotopy f e :=
  ofPath_homotopy ..

theorem unitFibreForget_fst :
    (unitFibreForget U f e).left ≫ (fst f e).left = (fst f (toBase U ≫ e)).left := by
  have h : unitFibreForget U f e ≫ fst f e = fst f (toBase U ≫ e) := ofPath_fst ..
  exact congrArg CommaMorphism.left h

theorem unitFibreForget_homotopy :
    (unitFibreForget U f e).left ▷ Δ[1] ≫ homotopy f e = homotopy f (toBase U ≫ e) :=
  ofPath_homotopy ..

theorem unitFibreHom_inv : (unitFibreHom U f e).left ≫ unitFibreInv U f e = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ?_)).trans (Category.id_comp _).symm
    refine hom_ext ?_ ?_ ?_
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (unitFibreForget_fst U f e)).trans (unitFibreHom_fst U f e))
    · refine (Category.assoc _ _ _).trans ((congrArg (fun m ↦ _ ≫ _ ≫ m) (snd_eq_hom f e)).trans
        ((congrArg (_ ≫ ·) (Over.w (unitFibreForget U f e))).trans
          ((Over.w (unitFibreHom U f e)).trans (pullback.condition.symm.trans
            (congrArg (_ ≫ ·) (snd_eq_hom f e)).symm))))
    · exact (comp_whiskerRight_assoc _ _ _ _).trans
        ((congrArg (_ ≫ ·) (unitFibreForget_homotopy U f e)).trans (unitFibreHom_homotopy U f e))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((unitFibreHom_snd U f e).trans (Category.id_comp _).symm))

theorem unitFibreInv_hom : unitFibreInv U f e ≫ (unitFibreHom U f e).left = 𝟙 _ := by
  refine hom_ext ?_ ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (unitFibreHom_fst U f e)).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans
        ((unitFibreForget_fst U f e).trans (Category.id_comp _).symm)))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (unitFibreHom_snd U f e)).trans
      ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))
  · refine (comp_whiskerRight_assoc _ _ _ _).trans
      ((congrArg (_ ≫ ·) (unitFibreHom_homotopy U f e)).trans ?_)
    refine (comp_whiskerRight_assoc _ _ _ _).symm.trans
      ((congrArg (fun m ↦ m ▷ Δ[1] ≫ homotopy f e) (pullback.lift_fst _ _ _)).trans
        ((unitFibreForget_homotopy U f e).trans
          ((congrArg (· ≫ homotopy f (toBase U ≫ e)) (id_whiskerRight _ Δ[1])).trans
            (Category.id_comp _)).symm))

/-- **Maps through a terminal object.** The fibre product by paths with a map out of `U` that
factors through the base is the product with `U` of a fibre product by paths. -/
def unitFibreIso :
    overSource (pathFibreProduct f e) U ≅ Over.mk (snd f (toBase U ≫ e)).left :=
  Over.isoMk ⟨(unitFibreHom U f e).left, unitFibreInv U f e, unitFibreHom_inv U f e,
    unitFibreInv_hom U f e⟩ (unitFibreHom_snd U f e)

end pathFibreProduct

end InfinityCat
