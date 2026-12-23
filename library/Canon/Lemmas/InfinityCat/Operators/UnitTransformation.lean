import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.Operators.Evaluation
import Canon.Lemmas.InfinityCat.RestrictedCoCartesian

/-!
# Tensoring with a pointed object as a transformation

A map `e : 1 ⟶ E` in the homotopy category of a symmetric monoidal infinity-category `C` gives
an endofunctor of the underlying infinity-category with a transformation from the identity whose
component at `x` is, up to isomorphisms of the ends, `e ⊗ x : x ⟶ E ⊗ x`.  It is the morphism
`id ⟶ E ⊗ id` of the pointwise symmetric monoidal structure on endofunctors.

See more: Lurie, *Higher algebra*, Proposition 4.8.2.4.

## Main results

* `InfinityCat.Operators.exists_unit_transformation`: the transformation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MonoidalClosed (curry uncurry)
open MapEdge (component)

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- An object of the underlying infinity-category, in the monoidal homotopy category. -/
noncomputable abbrev colourOf (x : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    Colours (isOperatorCategory_homotopyIndex C) :=
  ⟨fibreObj C x, (mem_fibre_iff C x.1).1 x.2⟩

/-- Edges with the same simplex have classes that are equal as arrows. -/
theorem arrowMk_edgeClass_eq {a b a' b' : C.total _⦋0⦌} (c : Edge a b) (c' : Edge a' b')
    (h : c.edge = c'.edge) : Arrow.mk (edgeClass C c) = Arrow.mk (edgeClass C c') := by
  obtain rfl : a = a' := c.src_eq.symm.trans ((congrArg _ h).trans c'.src_eq)
  obtain rfl : b = b' := c.tgt_eq.symm.trans ((congrArg _ h).trans c'.tgt_eq)
  rw [Edge.ext h]

/-- The edge below the class of a vertical edge is degenerate. -/
theorem app_edge_eq_σ {X : SymmetricMonoidalInfinityCategory.{u}} {a b : X.total _⦋0⦌}
    (d : Edge a b) {n : ℕ} (ha : X.proj.app _ a = NFin.pt n)
    (hb : (homotopyIndex X.proj).obj (Truncated.HomotopyCategory.mk b) = FinPtd.of n)
    (h : (homotopyIndex X.proj).map (edgeClass X d) =
      eqToHom (((congrArg nerveEquiv ha).trans (nerveEquiv.apply_symm_apply _)).trans hb.symm)) :
    X.proj.app _ d.edge = NFin.{u}.σ 0 (NFin.pt n) := by
  rw [homotopyIndex_map_edgeClass] at h
  refine (edge_eq_σ_of_homEquiv_eq_eqToHom (d.map (projNerve X))
    (ha.trans ((nerveEquiv (C := FinPtd.{u})).symm_apply_eq.2 hb.symm)) h).trans ?_
  exact congrArg ((nerve FinPtd.{u}).σ 0) ha

/-- A monoidal functor, on a map out of the unit tensored with an object. -/
theorem map_unit_whiskerRight {A B : Type*} [Category A] [Category B] [MonoidalCategory A]
    [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal] {X : A} (f : 𝟙_ A ⟶ X) (Z : A) :
    F.map ((λ_ Z).inv ≫ f ▷ Z) = (λ_ (F.obj Z)).inv ≫
      (Functor.LaxMonoidal.ε F ≫ F.map f) ▷ F.obj Z ≫ Functor.LaxMonoidal.μ F X Z := by
  rw [F.map_comp, Functor.Monoidal.map_leftUnitor_inv, comp_whiskerRight]
  simp only [Category.assoc, ← Functor.LaxMonoidal.μ_natural_left]

/-- A map out of the unit tensored with equal objects. -/
theorem leftUnitor_inv_whiskerRight_congr {A : Type*} [Category A] [MonoidalCategory A] {X Z Z' : A}
    (h : Z = Z') (f : 𝟙_ A ⟶ X) :
    (λ_ Z).inv ≫ f ▷ Z =
      eqToHom h ≫ (λ_ Z').inv ≫ f ▷ Z' ≫ X ◁ eqToHom h.symm := by
  subst h
  simp

/-- A map `e : 1 ⟶ E` gives an endofunctor with a transformation from the identity with
components `e ⊗ x`. -/
theorem exists_unit_transformation {E : Colours (isOperatorCategory_homotopyIndex C)}
    (e : 𝟙_ (Colours (isOperatorCategory_homotopyIndex C)) ⟶ E) :
    ∃ (L : (underlying C.proj : SSet.{u}) ⟶ underlying C.proj)
      (η : (underlying C.proj : SSet.{u}) ⊗ Δ[1] ⟶ underlying C.proj) (h₀ : ι₀ ≫ η = 𝟙 _)
      (h₁ : ι₁ ≫ η = L), ∀ x : (underlying C.proj : SSet.{u}) _⦋0⦌,
        ∃ (i₀ : colourOf x ≅ colourOf x) (i₁ : E ⊗ colourOf x ≅ colourOf (L.app _ x)),
          fibreClass C (component η h₀ h₁ x) =
            (i₀.hom ≫ (λ_ (colourOf x)).inv ≫ e ▷ colourOf x ≫ i₁.hom).1 := by
  let U : SSet.{u} := underlying C.proj
  let P := pointwise C U
  let hP := isOperatorCategory_homotopyIndex C
  let hP' := isOperatorCategory_homotopyIndex (pointwise C U)
  let vm : (Δ[0] : SSet.{u}) ⟶ P.total :=
    pullback.lift (curry (fst U Δ[0] ≫ (underlying C.proj).ι)) (SSet.const (NFin.pt.{u} 1)) (by
      rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
        whiskerLeft_snd, Category.assoc, fibre_ι_comp, comp_const, comp_const])
  let a : P.total _⦋0⦌ := SSet.yonedaEquiv vm
  have ha : P.proj.app _ a = NFin.pt.{u} 1 :=
    (SSet.yonedaEquiv_comp vm P.proj).symm.trans
      ((congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)).trans
        (yonedaEquiv_const _))
  let idC : Colours hP' := ⟨Truncated.HomotopyCategory.mk a,
    (congrArg nerveEquiv ha).trans (nerveEquiv.apply_symm_apply _)⟩
  let Φ := colourFunctor hP hP' (pointwiseConst C U)
  let m : idC ⟶ Φ.obj E ⊗ idC :=
    (λ_ idC).inv ≫ (Functor.LaxMonoidal.ε Φ ≫ Φ.map e) ▷ idC
  let tgt : Colours hP' := Φ.obj E ⊗ idC
  let t : ((truncation 2).obj P.total).HomotopyCategory := tgt.1
  obtain ⟨w, hw⟩ : ∃ w : P.total _⦋0⦌, Truncated.HomotopyCategory.mk w = t :=
    Truncated.HomotopyCategory.mk_surjective t
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (x := a) (y := w)
    ((show idC ⟶ tgt from m).1 ≫ eqToHom hw.symm)
  have hw' : (homotopyIndex P.proj).obj (Truncated.HomotopyCategory.mk w) = FinPtd.of 1 :=
    (congrArg _ hw).trans tgt.2
  have hdeg : P.proj.app _ d.edge = NFin.{u}.σ 0 (NFin.pt 1) :=
    app_edge_eq_σ d ha hw' (by
      rw [show edgeClass P d = _ from hd, Functor.map_comp, eqToHom_map]
      exact (congrArg (· ≫ _) (map_colourHom (x := idC) (y := tgt) m)).trans
        (eqToHom_trans _ _))
  let H : U ⊗ Δ[1] ⟶ C.total :=
    uncurry (SSet.yonedaEquiv.symm d.edge ≫ pointwiseFun C U)
  have hH : H ≫ C.proj = SSet.const (NFin.pt.{u} 1) := by
    apply MonoidalClosed.curry_injective
    rw [MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry, Category.assoc,
      pointwiseFun_comp, ← Category.assoc, yonedaEquiv_symm_comp, hdeg]
    rw [show SSet.yonedaEquiv.symm (NFin.{u}.σ 0 (NFin.pt 1)) =
      (SSet.const (NFin.pt.{u} 1) : Δ[1] ⟶ _) from (Equiv.symm_apply_eq _).2
        (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => NFin.{u}.map r.op (NFin.pt 1)) (Subsingleton.elim _ _)),
      ← MonoidalClosed.curry_natural_left, whiskerLeft_snd, comp_const]
  let η : U ⊗ Δ[1] ⟶ U := Subcomplex.lift H (range_le_fibre _ _ _ hH)
  have hη₀ : ι₀ ≫ η = 𝟙 U := by
    rw [← cancel_mono (underlying C.proj).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    change ι₀ ≫ uncurry _ = _
    have : (ι₀ : U ⟶ U ⊗ Δ[1]) =
        lift (𝟙 U) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ U ◁ stdSimplex.δ (1 : Fin 2) := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      ext ⟨⟨k⟩⟩ p i
      rfl
    rw [this, Category.assoc, ← MonoidalClosed.uncurry_natural_left,
      ← Category.assoc (stdSimplex.δ 1),
      stdSimplex.δ_comp_yonedaEquiv_symm, d.src_eq]
    change lift (𝟙 U) _ ≫ uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv vm) ≫ _) = _
    rw [Equiv.symm_apply_apply]
    refine (congrArg (fun φ => lift (𝟙 U) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ uncurry φ)
      (pullback.lift_fst _ _ _)).trans ?_
    rw [MonoidalClosed.uncurry_curry, lift_fst_assoc, Category.id_comp]
  refine ⟨ι₁ ≫ η, η, hη₀, rfl, fun x => ?_⟩
  let R := pointwiseEval C U x
  let Ψ := colourFunctor hP' hP R
  -- the component is the evaluation of the edge
  have hcomp : Arrow.mk (fibreClass C (component η hη₀ rfl x)) =
      Arrow.mk (R.functor.map (edgeClass P d)) := by
    refine arrowMk_edgeClass_eq _ (d.map (pointwiseEvalMap C U x)) ?_
    change (underlying C.proj).ι.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ η)) = _
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, Subcomplex.lift_ι]
    refine Eq.trans ?_ (pointwiseEvalMap_app_edge C U x d.edge).symm
    refine Eq.trans ?_ (ev_app_component U (SSet.yonedaEquiv.symm d.edge ≫ pointwiseFun C U) x
      |>.trans ?_)
    · refine congrArg SSet.yonedaEquiv ?_
      change lift (SSet.const x) (𝟙 _) ≫ uncurry _ = _
      rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  -- evaluated, the morphism is `e ⊗ x`
  have hvm : vm ≫ pointwiseEvalMap C U x = SSet.const x.1 := by
    change vm ≫ lift (SSet.const x) (pointwiseFun C U) ≫ (ihom.ev U).app C.total = _
    rw [← Category.assoc, comp_lift, comp_const]
    refine (congrArg (fun φ => lift (SSet.const x) φ ≫ (ihom.ev U).app C.total)
      (pullback.lift_fst _ _ _)).trans ?_
    rw [← Category.id_comp (curry (fst U Δ[0] ≫ (underlying C.proj).ι)), ← lift_whiskerLeft,
      Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app, lift_fst_assoc, const_comp]
    rfl
  have hidx : Ψ.obj idC = colourOf x := Subtype.ext (congrArg
    (fun z : C.total _⦋0⦌ => Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) z)
    ((SSet.yonedaEquiv_comp vm (pointwiseEvalMap C U x)).symm.trans
      ((congrArg SSet.yonedaEquiv hvm).trans (yonedaEquiv_const _))))
  have hΦΨ : ∀ {y z : Colours hP} (f : y ⟶ z), Ψ.map (Φ.map f) =
      eqToHom (Functor.congr_obj (colourFunctor_const_eval C U x) y) ≫ f ≫
        eqToHom (Functor.congr_obj (colourFunctor_const_eval C U x) z).symm := fun f =>
    Functor.congr_hom (colourFunctor_const_eval C U x) f
  let j : 𝟙_ (Colours hP) ≅ 𝟙_ (Colours hP) :=
    asIso (Functor.LaxMonoidal.ε Ψ ≫ Ψ.map (Functor.LaxMonoidal.ε Φ) ≫
      eqToHom (Functor.congr_obj (colourFunctor_const_eval C U x) (𝟙_ (Colours hP))))
  let i₁' : E ⊗ colourOf x ≅ Ψ.obj (Φ.obj E ⊗ idC) :=
    whiskerRightIso (eqToIso (Functor.congr_obj (colourFunctor_const_eval C U x) E).symm) _ ≪≫
      whiskerLeftIso (Ψ.obj (Φ.obj E)) (eqToIso hidx.symm) ≪≫ Functor.Monoidal.μIso Ψ _ _
  have hm : Ψ.map m = eqToHom hidx ≫
      ((λ_ (colourOf x)).inv ≫ j.hom ▷ colourOf x ≫ (λ_ (colourOf x)).hom) ≫
      (λ_ (colourOf x)).inv ≫ e ▷ colourOf x ≫ i₁'.hom := by
    rw [map_unit_whiskerRight Ψ (Functor.LaxMonoidal.ε Φ ≫ Φ.map e) idC, ← Category.assoc,
      leftUnitor_inv_whiskerRight_congr hidx]
    simp [i₁', j, Functor.map_comp, hΦΨ]
  obtain ⟨hsrc, htgt, hc⟩ := (Arrow.mk_eq_mk_iff _ _).1 hcomp
  have hy : colourOf ((ι₁ ≫ η).app _ x) = Ψ.obj (Φ.obj E ⊗ idC) :=
    Subtype.ext (htgt.trans (congrArg R.functor.obj hw))
  let i₀ : colourOf x ≅ colourOf x := (λ_ _).symm ≪≫ whiskerRightIso j _ ≪≫ λ_ _
  refine ⟨i₀, i₁' ≪≫ eqToIso hy.symm, ?_⟩
  have hm' : eqToHom hidx.symm ≫ Ψ.map m ≫ eqToHom hy.symm = i₀.hom ≫ (λ_ (colourOf x)).inv ≫
      e ▷ colourOf x ≫ (i₁' ≪≫ eqToIso hy.symm).hom := by
    simp [hm, i₀]
    rfl
  rw [← hm', transport_colour_val, hc, show edgeClass P d = _ from hd, R.functor.map_comp,
    eqToHom_map]
  simp only [Category.assoc, eqToHom_trans]
  rfl

end Operators

end InfinityCat
