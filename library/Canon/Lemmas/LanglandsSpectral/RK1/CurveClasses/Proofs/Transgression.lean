import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.Proofs.FrameKernel

/-!
# Transgression of a class of degree two to the pairs of frames

Let `c` be a non-zero class of degree two on the de Rham prestack of `X`, a prestack with a point
reaching it smooth locally whose automorphisms are `𝔾ₘ`.  There is a non-zero class `t` of degree
one on the de Rham prestack of `𝔾ₘ` such that, whenever `c` vanishes on `Y` and two maps of `Y`
to `X` lift to frames on `P₁` and `P₂`, the pullback of `t` along the transition between the two
frames is a difference of classes on `P₁` and `P₂`.

Original citation: Bott, Tu, Differential Forms in Algebraic Topology.
See more: Stacks Project, Tag 0FUF.

## Main definitions and results

* `LanglandsSpectral.CurveClasses.pullHom`: pullback of maps between pullbacks;
* `LanglandsSpectral.FrameTorsor.exists_transgression`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
open InfinityCat InfinityCat.Operators InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
open LanglandsSpectral.RK1 AlgebraicGeometry
open LanglandsStatement.RankOne (gmSpec)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves
  preadditive_hoSheaves hasShift_hoSheaves hasZeroObject_hoSheaves
  additive_shift_hoSheaves pretriangulated_hoSheaves

namespace CurveClasses

variable {k : Type u} [Field k] [CharZero k] {Z Z' Z'' B : Prestack k} {z : Z ⟶ B} {z' : Z' ⟶ B}
  {z'' : Z'' ⟶ B} {x y : hoFunctor.obj (QCoh B : SSet.{u + 1})}

/-- A map between pullbacks, pulled back further. -/
def pullHom (w : Z' ⟶ Z) (hw : w ≫ z = z')
    (φ : (hoPullback z).obj x ⟶ (hoPullback z).obj y) :
    (hoPullback z').obj x ⟶ (hoPullback z').obj y :=
  eqToHom ((congrArg (fun f => (hoPullback f).obj x) hw.symm).trans
      (Functor.congr_obj (hoPullback_comp w z) x)) ≫ (hoPullback w).map φ ≫
    eqToHom ((Functor.congr_obj (hoPullback_comp w z) y).symm.trans
      (congrArg (fun f => (hoPullback f).obj y) hw))

/-- The pullback of a pullback is the pullback. -/
theorem pullHom_map (w : Z' ⟶ Z) (hw : w ≫ z = z') (f : x ⟶ y) :
    pullHom w hw ((hoPullback z).map f) = (hoPullback z').map f := by
  subst hw
  refine (map_congr_eqToHom (hoPullback_comp w z).symm f _ _).trans ?_
  simp

/-- Pullback of maps keeps composites. -/
theorem pullHom_comp {v : hoFunctor.obj (QCoh B : SSet.{u + 1})} (w : Z' ⟶ Z) (hw : w ≫ z = z')
    (φ : (hoPullback z).obj x ⟶ (hoPullback z).obj y)
    (ψ : (hoPullback z).obj y ⟶ (hoPullback z).obj v) :
    pullHom w hw (φ ≫ ψ) = pullHom w hw φ ≫ pullHom w hw ψ := by
  simp [pullHom]

/-- Pullback of maps keeps identities. -/
theorem pullHom_id (w : Z' ⟶ Z) (hw : w ≫ z = z') :
    pullHom w hw (𝟙 ((hoPullback z).obj x)) = 𝟙 _ := by
  simp [pullHom]

/-- Pullback of maps keeps differences. -/
theorem pullHom_sub (w : Z' ⟶ Z) (hw : w ≫ z = z')
    (φ ψ : (hoPullback z).obj x ⟶ (hoPullback z).obj y) :
    pullHom w hw (φ - ψ) = pullHom w hw φ - pullHom w hw ψ := by
  have := additive_hoPullback w
  simp [pullHom, Functor.map_sub, Preadditive.comp_sub, Preadditive.sub_comp]

/-- Successive pullbacks of maps. -/
theorem pullHom_pullHom (w : Z' ⟶ Z) (hw : w ≫ z = z') (v : Z'' ⟶ Z') (hv : v ≫ z' = z'')
    (u : Z'' ⟶ Z) (hu : v ≫ w = u) (φ : (hoPullback z).obj x ⟶ (hoPullback z).obj y) :
    pullHom v hv (pullHom w hw φ) =
      pullHom u (by rw [← hu, Category.assoc, hw, hv]) φ := by
  subst hu hw hv
  simp only [pullHom, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  exact (map_congr_eqToHom (hoPullback_comp v w).symm φ _ _).trans rfl

/-- Where the connecting map dies, the triangle splits. -/
theorem exists_pullback_retraction {L M : hoFunctor.obj (QCoh B : SSet.{u + 1})} {ι : L ⟶ M}
    {β : M ⟶ x} {h : x ⟶ L⟦(1 : ℤ)⟧} (hT : Triangle.mk ι β h ∈ distTriang _)
    (hh : (hoPullback z).map h = 0) :
    (∃ r, (hoPullback z).map ι ≫ r = 𝟙 _) ∧ Epi ((hoPullback z).map β) ∧
      ∀ d : (hoPullback z).obj M ⟶ (hoPullback z).obj L, (hoPullback z).map ι ≫ d = 0 →
        ∃ t, d = (hoPullback z).map β ≫ t := by
  obtain ⟨_, _⟩ := exists_isTriangulated_hoPullback z
  let F := hoPullback z
  have hT' := F.map_distinguished _ hT
  have h3 : (F.mapTriangle.obj (Triangle.mk ι β h)).mor₃ = 0 :=
    (congrArg (· ≫ _) hh).trans zero_comp
  refine ⟨?_, (Triangle.mor₃_eq_zero_iff_epi₂ _ hT').1 h3, fun d hd => ?_⟩
  · exact (Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT') (𝟙 (F.obj L))
      (by simp [h3]; exact zero_comp)).imp fun r hr => hr.symm
  · exact Triangle.yoneda_exact₂ _ hT' d hd

/-- A map of the pulled back unit to a pulled back object, as a class over the point. -/
def homClass {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})} (z : Z ⟶ B)
    (t : (hoPullback z).obj (unitSheaf B) ⟶
      (hoPullback z).obj ((hoPullback (toPoint B)).obj L)) :
    unitSheaf Z ⟶ (hoPullback (toPoint Z)).obj L :=
  eqToHom (hoPullback_obj_unitSheaf z).symm ≫ t ≫
    eqToHom (hoPullback_obj_base (toPoint_ext (z ≫ toPoint B) (toPoint Z)) L)

/-- Pullback of maps is pullback of classes. -/
theorem pointClassPullback_homClass {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    (w : Z' ⟶ Z) (hw : w ≫ z = z')
    (t : (hoPullback z).obj (unitSheaf B) ⟶
      (hoPullback z).obj ((hoPullback (toPoint B)).obj L)) :
    pointClassPullback w (homClass z t) = homClass z' (pullHom w hw t) := by
  simp [pointClassPullback, pullClass, homClass, pullHom, eqToHom_map]

/-- Classes of differences. -/
theorem homClass_sub {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    (t t' : (hoPullback z).obj (unitSheaf B) ⟶
      (hoPullback z).obj ((hoPullback (toPoint B)).obj L)) :
    homClass z (t - t') = homClass z t - homClass z t' := by
  simp [homClass, Preadditive.comp_sub, Preadditive.sub_comp]

end CurveClasses

namespace FrameTorsor

open CurveClasses

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
  (G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)
  (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G.obj R ⟶ G.obj R // X.p.map g = 𝟙 _} ≃
    ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).obj
      ((ClassicalPrestack.base k).p.obj R))
  (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G.obj R ⟶ G.obj R)
    (hg : X.p.map g = 𝟙 _) (g' : G.obj R' ⟶ G.obj R') (hg' : X.p.map g' = 𝟙 _),
    G.map m ≫ g' = g ≫ G.map m →
      e R' ⟨g', hg'⟩ = ((Scheme.schemePoints (CommRingCat.of k)).obj
        (gmSpec (CommRingCat.of k))).map
          ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))
  (hG : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
    ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G.obj z ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

omit hG in
/-- Classes of degree two die on the frames. -/
theorem eq_zero_of_class_bundle {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    (iL : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
    (a : unitSheaf (bundle G).deRham ⟶ (hoPullback (toPoint (bundle G).deRham)).obj L) : a = 0 := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : (ClassicalPrestack.base k).p.Faithful := inferInstanceAs (𝟭 (CommAlgCat.{u} k)).Faithful
  refine pointClassPullback_injective
    (ClassicalPrestack.deRhamMap (frameSection (V := X.toFinal) G.w))
    (isEquivalence_pullback_deRhamMap _
      fun R _ => isEquivalence_inducedFunctor_frameSection G.w R) ?_
  exact (eq_zero_of_class_base two_ne_zero iL _).trans (pointClassPullback_zero _).symm

set_option maxHeartbeats 800000 in
-- the maps between iterated pullbacks are compared by unfolding
/-- Transgression to pairs of frames whose transitions lie in a group `A` that pushes the unit
forward to the unit and its desuspension. -/
private theorem exists_transgression_of_pushforward
    {A : CommAlgCat.{u} k ⥤ Type u}
    (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G.obj R ⟶ G.obj R // X.p.map g = 𝟙 _} ≃
      A.obj ((ClassicalPrestack.base k).p.obj R))
    (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G.obj R ⟶ G.obj R)
      (hg : X.p.map g = 𝟙 _) (g' : G.obj R' ⟶ G.obj R') (hg' : X.p.map g' = 𝟙 _),
      G.map m ≫ g' = g ≫ G.map m →
        e R' ⟨g', hg'⟩ = A.map ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))
    (hG : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
      ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G.obj z ⟶ b) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
    {Gq : underlyingQCat (qcohMonoidal hq (ofFunctor A).deRham) ⟶
      underlyingQCat (qcohMonoidal hq (point k))}
    (adjq : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
      (D := qcohMonoidal hq (ofFunctor A).deRham)
      (isSymMonFunctor_pullback hq (toPoint (ofFunctor A).deRham))) Gq)
    (hGq : SSet.PreservesSmallColimits.{u} Gq.hom)
    (hs : ∀ {F₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (point k))) ⥤
        hoFunctor.obj (underlyingSSet (qcohMonoidal hq (ofFunctor A).deRham))}
      (_ : F₀ = HoCat.functor (underlyingFunctor (C := qcohMonoidal hq (point k))
        (D := qcohMonoidal hq (ofFunctor A).deRham)
        (isSymMonFunctor_pullback hq (toPoint (ofFunctor A).deRham))))
      {R₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (ofFunctor A).deRham)) ⥤
        hoFunctor.obj (underlyingSSet (qcohMonoidal hq (point k)))}
      (adj₀ : F₀ ⊣ R₀),
      letI e₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (point k))) :=
        SSet.hoObj (structureSheaf (point k))
      ∃ (p : R₀.obj (F₀.obj e₀) ⟶ e₀) (s : R₀.obj (F₀.obj e₀) ⟶ e₀⟦(-1 : ℤ)⟧)
        (j : e₀⟦(-1 : ℤ)⟧ ⟶ R₀.obj (F₀.obj e₀)),
        adj₀.unit.app e₀ ≫ p = 𝟙 e₀ ∧ j ≫ s = 𝟙 _ ∧
          (p ≫ adj₀.unit.app e₀ : _ ⟶ R₀.obj (F₀.obj e₀)) + s ≫ j = 𝟙 _)
    {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    (iL : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
    (c : unitSheaf X.deRham ⟶ (hoPullback (toPoint X.deRham)).obj L) (hc : c ≠ 0) :
    ∃ tG : unitSheaf (ofFunctor A).deRham ⟶
        (hoPullback (toPoint (ofFunctor A).deRham)).obj ((unitSheaf (point k))⟦(1 : ℤ)⟧),
      tG ≠ 0 ∧ ∀ {Y P₁ P₂ W : Prestack k} (g : Y ⟶ X.deRham), pointClassPullback g c = 0 →
        ∀ (g₁ : P₁ ⟶ (bundle G).deRham) (g₂ : P₂ ⟶ (bundle G).deRham) (j₁ : P₁ ⟶ Y) (j₂ : P₂ ⟶ Y)
          (w₁ : W ⟶ P₁) (w₂ : W ⟶ P₂) (q : W ⟶ (framePairs G A).deRham),
          g₁ ≫ ClassicalPrestack.deRhamMap (toTarget G) = j₁ ≫ g →
          g₂ ≫ ClassicalPrestack.deRhamMap (toTarget G) = j₂ ≫ g →
          w₁ ≫ j₁ = w₂ ≫ j₂ →
          q ≫ ClassicalPrestack.deRhamMap (pairFst G (A := A)) = w₁ ≫ g₁ →
          q ≫ ClassicalPrestack.deRhamMap (pairSnd G e he) = w₂ ≫ g₂ →
          ∃ ω₁ ω₂, pointClassPullback
              (q ≫ ClassicalPrestack.deRhamMap (pairElement G (A := A))) tG =
            pointClassPullback w₂ ω₂ - pointClassPullback w₁ ω₁ := by
  let B := X.deRham
  let L₁ : hoFunctor.obj (QCoh (point k) : SSet.{u + 1}) := (unitSheaf (point k))⟦(1 : ℤ)⟧
  let L' := (hoPullback (toPoint B)).obj L₁
  let p₁ := ClassicalPrestack.deRhamMap (pairFst G (A := A))
  let p₂ := ClassicalPrestack.deRhamMap (pairSnd G e he)
  let π := ClassicalPrestack.deRhamMap (toTarget G)
  -- the triangle of the class
  obtain ⟨_, _⟩ := exists_isTriangulated_hoPullback (toPoint B)
  let j : (hoPullback (toPoint B)).obj L ≅ L'⟦(1 : ℤ)⟧ :=
    (hoPullback (toPoint B)).mapIso
        (iL ≪≫ (shiftFunctorAdd' _ (1 : ℤ) 1 2 (by omega)).app (unitSheaf (point k))) ≪≫
      ((hoPullback (toPoint B)).commShiftIso (1 : ℤ)).app L₁
  let h : unitSheaf B ⟶ L'⟦(1 : ℤ)⟧ := c ≫ j.hom
  have h0 : h ≠ 0 := fun e' => hc ((cancel_mono j.hom).1 (e'.trans zero_comp.symm))
  obtain ⟨M, ι, β, hT⟩ := distinguished_cocone_triangle₂ h
  -- where the class dies, so does the connecting map
  have hdie : ∀ {Z : Prestack k} (z : Z ⟶ B), pointClassPullback z c = 0 →
      (hoPullback z).map h = 0 := fun {Z} z hz => by
    have := additive_hoPullback z
    have hz' : (hoPullback z).map c = 0 := by
      simpa [pointClassPullback, pullClass] using hz
    rw [Functor.map_comp, hz', zero_comp]
  have hπ : pointClassPullback π c = 0 := eq_zero_of_class_bundle G iL _
  obtain ⟨⟨r, hr⟩, -, -⟩ := exists_pullback_retraction hT (hdie π hπ)
  let zQ := p₁ ≫ π
  have hzQ : p₂ ≫ π = zQ := deRhamMap_congr (f := (pairSnd G e he).comp (toTarget G))
    (g := (pairFst G (A := A)).comp (toTarget G)) rfl
  have hQ : (hoPullback zQ).map h = 0 := hdie _ <| by
    rw [← pointClassPullback_comp, hπ, pointClassPullback_zero]
  obtain ⟨-, -, hQd⟩ := exists_pullback_retraction hT hQ
  obtain ⟨t, ht⟩ := hQd (pullHom p₁ rfl r - pullHom p₂ hzQ r) (by
    rw [Preadditive.comp_sub, sub_eq_zero]
    conv_lhs => rw [← pullHom_map p₁ rfl ι, ← pullHom_comp, hr, pullHom_id]
    conv_rhs => rw [← pullHom_map p₂ hzQ ι, ← pullHom_comp, hr, pullHom_id])
  have ht0 : t ≠ 0 := fun e' => by
    rw [e', comp_zero, sub_eq_zero] at ht
    refine map_retraction_pairs_ne G e he hG hq adjq hGq hs ⟨Iso.refl L₁⟩ hT h0 (hdie π hπ) hr ?_
    simp only [pullHom] at ht
    rw [← cancel_epi (eqToHom (Functor.congr_obj (hoPullback_comp p₁ π) M)),
      ← cancel_mono (eqToHom ((Functor.congr_obj (hoPullback_comp p₂ π) L').symm.trans
        (congrArg (fun f => (hoPullback f).obj L') hzQ)))]
    simpa using ht
  -- the class on `𝔾ₘ`
  let sec := ClassicalPrestack.deRhamMap (pairSection G (A := A))
  let el := ClassicalPrestack.deRhamMap (pairElement G (A := A))
  have hel : pointClassPullback el (pointClassPullback sec (homClass zQ t)) = homClass zQ t :=
    (pointClassPullback_comp el sec _).trans
      ((pointClassPullback_eq_of_iso (pairRetraction G (A := A)) _).trans
        (pointClassPullback_id _))
  refine ⟨pointClassPullback sec (homClass zQ t), fun e' => ht0 ?_, ?_⟩
  · have : homClass zQ t = 0 := by rw [← hel, e', pointClassPullback_zero]
    simpa [homClass] using this
  intro Y P₁ P₂ W g hg g₁ g₂ j₁ j₂ w₁ w₂ q h₁ h₂ hw hq₁ hq₂
  have hY := hdie g hg
  obtain ⟨⟨ρ, hρ⟩, -, -⟩ := exists_pullback_retraction hT hY
  have hres : ∀ {P : Prestack k} (gi : P ⟶ (bundle G).deRham) (ji : P ⟶ Y)
      (hi : gi ≫ π = ji ≫ g), ∃ ω, pullHom ji rfl ρ - pullHom gi hi r =
        (hoPullback (ji ≫ g)).map β ≫ ω := fun {P} gi ji hi => by
    obtain ⟨-, -, hd⟩ := exists_pullback_retraction hT (z := ji ≫ g) <| hdie _ <| by
      rw [← pointClassPullback_comp, hg, pointClassPullback_zero]
    refine hd _ ?_
    rw [Preadditive.comp_sub, sub_eq_zero]
    conv_lhs => rw [← pullHom_map ji rfl ι, ← pullHom_comp, hρ, pullHom_id]
    conv_rhs => rw [← pullHom_map gi hi ι, ← pullHom_comp, hr, pullHom_id]
  obtain ⟨ω₁, hω₁⟩ := hres g₁ j₁ h₁
  obtain ⟨ω₂, hω₂⟩ := hres g₂ j₂ h₂
  let zW := w₁ ≫ j₁ ≫ g
  have hz₂ : w₂ ≫ j₂ ≫ g = zW := by rw [← Category.assoc, ← hw, Category.assoc]
  have hzq : q ≫ zQ = zW := by rw [← Category.assoc, hq₁, Category.assoc, h₁]
  obtain ⟨-, _, -⟩ := exists_pullback_retraction hT (z := zW) <| hdie _ <| by
    rw [← pointClassPullback_comp, ← pointClassPullback_comp, hg, pointClassPullback_zero,
      pointClassPullback_zero]
  refine ⟨homClass (j₁ ≫ g) ω₁, homClass (j₂ ≫ g) ω₂, ?_⟩
  rw [← pointClassPullback_comp, hel, pointClassPullback_homClass q hzq,
    pointClassPullback_homClass w₂ hz₂, pointClassPullback_homClass w₁ rfl, ← homClass_sub]
  refine congrArg _ ((cancel_epi ((hoPullback zW).map β)).1 ?_)
  have e₁ := congrArg (pullHom q hzq) ht
  have e₂ := congrArg (pullHom w₁ (rfl : w₁ ≫ j₁ ≫ g = zW)) hω₁
  have e₃ := congrArg (pullHom w₂ hz₂) hω₂
  rw [pullHom_sub, pullHom_comp, pullHom_map, pullHom_pullHom _ _ _ _ (w₁ ≫ g₁) hq₁,
    pullHom_pullHom _ _ _ _ (w₂ ≫ g₂) hq₂] at e₁
  rw [pullHom_sub, pullHom_comp, pullHom_map, pullHom_pullHom _ _ _ _ (w₁ ≫ j₁) rfl,
    pullHom_pullHom _ _ _ _ (w₁ ≫ g₁) rfl] at e₂
  rw [pullHom_sub, pullHom_comp, pullHom_map, pullHom_pullHom _ _ _ _ (w₁ ≫ j₁) hw.symm,
    pullHom_pullHom _ _ _ _ (w₂ ≫ g₂) rfl] at e₃
  rw [Preadditive.comp_sub, ← e₁, ← e₂, ← e₃]
  abel

include e he hG in
/-- **Transgression**: a non-zero class of degree two gives a non-zero class of degree one on
`𝔾ₘ`, whose pullback along the transition of frames over a prestack killing the class is a
difference of classes on the two prestacks carrying the frames. -/
theorem exists_transgression {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    (iL : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
    (c : unitSheaf X.deRham ⟶ (hoPullback (toPoint X.deRham)).obj L) (hc : c ≠ 0) :
    ∃ tG : unitSheaf (ofFunctor
        ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k)))).deRham ⟶
        (hoPullback (toPoint (ofFunctor
            ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k)))
            ).deRham)).obj ((unitSheaf (point k))⟦(1 : ℤ)⟧),
      tG ≠ 0 ∧ ∀ {Y P₁ P₂ W : Prestack k} (g : Y ⟶ X.deRham), pointClassPullback g c = 0 →
        ∀ (g₁ : P₁ ⟶ (bundle G).deRham) (g₂ : P₂ ⟶ (bundle G).deRham) (j₁ : P₁ ⟶ Y) (j₂ : P₂ ⟶ Y)
          (w₁ : W ⟶ P₁) (w₂ : W ⟶ P₂) (q : W ⟶ (framePairs G
              ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k)))).deRham),
          g₁ ≫ ClassicalPrestack.deRhamMap (toTarget G) = j₁ ≫ g →
          g₂ ≫ ClassicalPrestack.deRhamMap (toTarget G) = j₂ ≫ g →
          w₁ ≫ j₁ = w₂ ≫ j₂ →
          q ≫ ClassicalPrestack.deRhamMap (pairFst G (A :=
              ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k)))
              )) = w₁ ≫ g₁ →
          q ≫ ClassicalPrestack.deRhamMap (pairSnd G e he) = w₂ ≫ g₂ →
          ∃ ω₁ ω₂, pointClassPullback
              (q ≫ ClassicalPrestack.deRhamMap (pairElement G (A :=
                  ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k)))))) tG =
            pointClassPullback w₂ ω₂ - pointClassPullback w₁ ω₁ := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Gq, ⟨adjq⟩, hGq⟩ := LanglandsSpectral.exists_pushforward_deRhamGm k hq
  exact exists_transgression_of_pushforward G e he hG hq adjq hGq
    (fun {F₀} hF₀ {R₀} adj₀ => LanglandsSpectral.exists_splitting_unit_deRhamGm k hq
      (suspensionShiftIso (isStableCategory_qcoh (point k))) (fun _ => Iff.rfl) hF₀ adj₀) iL c hc

end FrameTorsor

end LanglandsSpectral

end
