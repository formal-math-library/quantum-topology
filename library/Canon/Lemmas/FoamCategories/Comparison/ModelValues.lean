/-
The values of the functor of the factorizations on products of divided powers.
-/
import Canon.Lemmas.FoamCategories.Comparison.ModelFunctor

/-!
# Values on products of divided powers

A retract of foams of the idempotent of a product of divided powers turns its image under a
foamation into one shifted web.  The functor of the factorizations takes the product to the
piece of homology of that web, and a combination of diagrams between two products to the map
of its foam between their webs, conjugated by the foams of the retracts.

* `FoamCat.exists_iso_glDivPowObj`: the shifted web of a product with a retract.
* `FoamCat.iso_glDivPowObj_map`: the foam of a combination of diagrams between two products.
* `FoamCat.webSumEquiv`: the pieces of the sum of a web.
* `FoamCat.IsFoamation.modelValueEquiv`: **the value at a shifted web**.
* `FoamCat.IsFoamation.modelValueEquiv_map`: **foams act by their maps**.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory MvPolynomial PresentedBicategory KacMoody
  Idempotents FoamCat.FoamHomogeneous

noncomputable section

namespace FoamCat

section Retract

variable {k : Type u} [CommRing k] {M m : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k M)} {ι : FoamationIso Φ}
  {lam mu : Fin m → ℤ} {w w' : List (ℤˣ × Fin (m - 1) × ℕ)} {W W' : List WebStep}
  {u v u' v' : FoamCell k} {d d' t t' : ℤ}

/-- **A product of divided powers with a retract of foams goes to the shifted web.** -/
theorem exists_iso_glDivPowObj (hι : IsCoherent ι)
    (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu)
    (hx : wordAct (act (glRoot m)) (plainWord w) lam = mu) (t : ℤ)
    (hu : u ∈ foamCells k M (weightLabels M lam) W (rungWord M (plainWord w) lam))
    (hv : v ∈ foamCells k M (weightLabels M lam) (rungWord M (plainWord w) lam) W)
    (du : IsDeg u (-d)) (dv : IsDeg v d) (h₁ : FoamEq k M (weightLabels M lam) W W (u * v) 1)
    (h₂ : FoamEq k M (weightLabels M lam) (rungWord M (plainWord w) lam)
      (rungWord M (plainWord w) lam) (v * u)
      (diagramFoam M k lam (seqIdem k (glRoot m) lam w []))) :
    ∃ e : (completedFunctor Φ lam mu).obj (glDivPowObj (k := k) w lam mu hw t) ≅
        (toKaroubi _).obj (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) W
          (divShift (QuantumGroup.glCartan m) w + t - d)),
      e.hom.f = (ι (plainWord w) lam mu hx (divShift (QuantumGroup.glCartan m) w + t)).hom ≫
          foamMatrix v (webSum _ _ (rungWord M (plainWord w) lam) _) (webSum _ _ W _) ∧
        e.inv.f = foamMatrix u (webSum _ _ W _) (webSum _ _ (rungWord M (plainWord w) lam) _) ≫
          (ι (plainWord w) lam mu hx (divShift (QuantumGroup.glCartan m) w + t)).inv :=
  exists_iso_webSum_of_retract hι hx (seqIdem_mem_cells lam w [])
    (seqIdem_mem_homogeneousPart_zero lam w) (glDivPowObj (k := k) w lam mu hw t).idem
    (glDivPowObj_p_eq w hw hx t) hu hv du dv h₁ h₂

/-- **A combination of diagrams between two products goes to its foam between the webs.** -/
theorem iso_glDivPowObj_map (hι : IsCoherent ι)
    {hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu}
    {hw' : lam + QuantumGroup.Udot.wtDiv (glRoot m) w' = mu}
    {hx : wordAct (act (glRoot m)) (plainWord w) lam = mu}
    {hx' : wordAct (act (glRoot m)) (plainWord w') lam = mu}
    (hu : u ∈ foamCells k M (weightLabels M lam) W (rungWord M (plainWord w) lam))
    (du : IsDeg u (-d))
    (hv' : v' ∈ foamCells k M (weightLabels M lam) (rungWord M (plainWord w') lam) W')
    (dv' : IsDeg v' d')
    (e : (completedFunctor Φ lam mu).obj (glDivPowObj (k := k) w lam mu hw t) ≅
      (toKaroubi _).obj (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) W
        (divShift (QuantumGroup.glCartan m) w + t - d)))
    (he : e.inv.f = foamMatrix u (webSum _ _ W _) (webSum _ _ (rungWord M (plainWord w) lam) _) ≫
      (ι (plainWord w) lam mu hx (divShift (QuantumGroup.glCartan m) w + t)).inv)
    (e' : (completedFunctor Φ lam mu).obj (glDivPowObj (k := k) w' lam mu hw' t') ≅
      (toKaroubi _).obj (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) W'
        (divShift (QuantumGroup.glCartan m) w' + t' - d')))
    (he' : e'.hom.f = (ι (plainWord w') lam mu hx'
        (divShift (QuantumGroup.glCartan m) w' + t')).hom ≫
      foamMatrix v' (webSum _ _ (rungWord M (plainWord w') lam) _) (webSum _ _ W' _))
    {f : glDivPowObj (k := k) w lam mu hw t ⟶ glDivPowObj (k := k) w' lam mu hw' t'}
    {γ : GlCell k m} (hγ : γ ∈ glCells k lam (plainWord w) (plainWord w'))
    (hγd : γ ∈ PreCell.homogeneousPart k (glDegree m)
      (divShift (QuantumGroup.glCartan m) w + t - (divShift (QuantumGroup.glCartan m) w' + t')))
    (hf : f.f = glMatrix γ
      (glWord k (plainWord w) lam mu hx (divShift (QuantumGroup.glCartan m) w + t))
      (glWord k (plainWord w') lam mu hx' (divShift (QuantumGroup.glCartan m) w' + t'))) :
    e.inv ≫ (completedFunctor Φ lam mu).map f ≫ e'.hom =
      (toKaroubi _).map (foamMatrix (u * diagramFoam M k lam γ * v') (webSum _ _ W _)
        (webSum _ _ W' _)) := by
  obtain ⟨hgc, hgd, hg⟩ := isImage_diagramFoam hι hx hx' hγ hγd
  refine Karoubi.hom_ext _ _ ?_
  change e.inv.f ≫ Φ.map₂ f.f ≫ e'.hom.f = foamMatrix _ _ _
  rw [he, he', hf]
  set T := divShift (QuantumGroup.glCartan m) w + t
  set T' := divShift (QuantumGroup.glCartan m) w' + t'
  rw [← hι.eraseObject_obj] at hu hv'
  have du' : u ∈ PreCell.homogeneousPart k FoamGen.degree (T - d - T) := by
    rw [show T - d - T = -d by ring]; exact du.mem
  have dv'' : v' ∈ PreCell.homogeneousPart k FoamGen.degree (T' - (T' - d')) := by
    rw [sub_sub_cancel]; exact dv'.mem
  refine Eq.trans ?_ (((congrArg (· ≫ _) (foamMatrix_comp hu du' hgc hgd)).trans
    (foamMatrix_comp (mul_mem_cells hu hgc)
      (by rw [← sub_add_sub_cancel (T - d) T T']; exact mul_mem_homogeneousPart du' hgd)
      hv' dv'')))
  rw [← hg]
  have assoc : ∀ {A B C D E F : Φ.obj (glWeight k lam) ⟶ Φ.obj (glWeight k mu)} (a : A ⟶ B)
      (b : B ⟶ C) (c : C ⟶ D) (g : D ⟶ E) (r : E ⟶ F),
      (a ≫ b) ≫ c ≫ g ≫ r = (a ≫ b ≫ c ≫ g) ≫ r := fun _ _ _ _ _ => by
    simp only [Category.assoc]
  exact assoc _ _ _ _ _

end Retract

section Ranges

variable {k : Type u} [CommRing k] {C : Type*} [Category C] [Preadditive C]
  (F : C ⥤ ModuleCat.{u} k) [F.Additive]

/-- Isomorphic formal sums have isomorphic products of values. -/
def sumMapEquiv {X Y : Mat_ C} (e : X ≅ Y) :
    (∀ i, F.obj (X.X i)) ≃ₗ[k] ∀ j, F.obj (Y.X j) :=
  LinearEquiv.ofLinearMap (sumMap F e.hom) (sumMap F e.inv)
    (by rw [← sumMap_comp, e.inv_hom_id, sumMap_id])
    (by rw [← sumMap_comp, e.hom_inv_id, sumMap_id])

/-- A commutative square of formal sums gives one of the products of values. -/
theorem sumMap_square {X Y X' Y' : Mat_ C} {f : X ⟶ Y} {g : Y ⟶ Y'}
    {g₀ : X ⟶ X'} {f' : X' ⟶ Y'} (h : f ≫ g = g₀ ≫ f') (y : ∀ i, F.obj (X.X i)) :
    sumMap F g (sumMap F f y) = sumMap F f' (sumMap F g₀ y) := by
  rw [← LinearMap.comp_apply, ← sumMap_comp, h, sumMap_comp, LinearMap.comp_apply]

/-- A summand isomorphic to a formal sum has the product of values of that sum. -/
def rangeIsoEquiv (P : Karoubi (Mat_ C)) {X : Mat_ C} (e : P ≅ (toKaroubi (Mat_ C)).obj X)
    {V : Type*} [AddCommGroup V] [Module k V] (E : (∀ i, F.obj (X.X i)) ≃ₗ[k] V) :
    (rangeFunctor F).obj P ≃ₗ[k] V :=
  have h₁ : e.inv.f ≫ e.hom.f = 𝟙 X := congrArg Karoubi.Hom.f e.inv_hom_id
  have h₂ : e.hom.f ≫ e.inv.f = P.p := congrArg Karoubi.Hom.f e.hom_inv_id
  rangeFunctorEquiv F P (E.toLinearMap ∘ₗ sumMap F e.hom.f) (sumMap F e.inv.f ∘ₗ E.symm.toLinearMap)
    (fun y => by simp [← LinearMap.comp_apply (sumMap F e.hom.f), ← sumMap_comp, h₁, sumMap_id])
    (fun y => by simp [← h₂, sumMap_comp])

/-- Its values: the components in the sum, carried along. -/
theorem rangeIsoEquiv_apply (P : Karoubi (Mat_ C)) {X : Mat_ C}
    (e : P ≅ (toKaroubi (Mat_ C)).obj X) {V : Type*} [AddCommGroup V] [Module k V]
    (E : (∀ i, F.obj (X.X i)) ≃ₗ[k] V) (q : (rangeFunctor F).obj P) :
    rangeIsoEquiv F P e E q = E (sumMap F e.hom.f q.1) :=
  rfl

end Ranges

section Sums

variable {k : Type} [Field k] [CharZero k] {M : ℕ} {a b : NFoam k M} {l l' : List ℕ}
  (ha : eraseObject (FoamTwoCategory.label (underObj a)) = some l)
  (hb : eraseObject (FoamTwoCategory.label (underObj b)) = some l') {n : ℕ}
  (J : Ideal (MvPolynomial (Σ e, Fin (endColour l l' e)) k))
  {K : Type} [Field K] [Algebra k K] {x : Fin M → K} (hx : AlgebraicIndependent k x)
  (hl : l.sum ≤ M) (ε : ZMod 2) (j : ℤ) {W W' : List WebStep}
  (hW : wordAct (webAct M) W (some l) = some l')
  (hW' : wordAct (webAct M) W' (some l) = some l')

include ha hb hW in
omit [CharZero k] in
/-- The web leads from the image of the one weight to that of the other. -/
theorem leadsTo_of_wordAct : LeadsTo a b W :=
  ⟨by rw [ha, hb]; exact hW, by rw [hb]; exact Option.some_ne_none _⟩

/-- **The pieces of the sum of a web** are the piece of the web, moved by the shift. -/
def webSumEquiv (s : ℤ) :
    (∀ i, (homologyPieceFunctor ha hb n J hx hl ε j).obj
      ((webSum a b W s).X i)) ≃ₗ[k]
      (wordWeb hW).homologyPiece n (endPotential k l l' n) (isExact_rowRight_wordWeb hW)
        (sum_rowLeft_mul_rowRight_wordWeb hW n) J ε (j - s) :=
  (sumMapEquiv (homologyPieceFunctor ha hb n J hx hl ε j)
      (eqToIso (webSum_of_leadsTo s (leadsTo_of_wordAct ha hb hW)))).trans
    ((LinearEquiv.piUnique k fun i : PUnit => (homologyPieceFunctor ha hb n J hx hl ε j).obj
        ((Shifted.oneSum (Shifted.Hom.mk (FoamTwoCategory.web W
          (leadsTo_of_wordAct ha hb hW).1) s) : a ⟶ b).X i)).trans
      (homologyPieceEquiv ha hb n J hx hl ε j
        (u := Shifted.Hom.mk (FoamTwoCategory.web W (leadsTo_of_wordAct ha hb hW).1) s) hW))

omit [CharZero k] in
/-- Between sums with one summand a functor takes a matrix of foams to the map of its foam. -/
theorem sumMap_oneSum (F : Shifted.Hom (Shifted.mk (underObj a)) (Shifted.mk (underObj b)) ⥤
    ModuleCat.{0} k) {f g : underObj a ⟶ underObj b} {s s' : ℤ} {ρ : FoamCell k}
    (hd : ρ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s'))
    (y : ∀ i, F.obj ((Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b).X i)) (q : PUnit) :
    sumMap F (foamMatrix ρ (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b)
        (Shifted.oneSum (Shifted.Hom.mk g s'))) y q =
      F.map (X := Shifted.Hom.mk f s) (Y := Shifted.Hom.mk g s')
        ⟨FoamTwoCategory.foam f g ρ, NFoamDiagrams.foam_mem_deg hd⟩ (y PUnit.unit) := by
  rw [sumMap_apply]
  refine (Fintype.sum_unique _).trans ?_
  exact congrArg (fun η => F.map η (y PUnit.unit))
    (Subtype.ext (foamMatrix_oneSum_apply hd PUnit.unit q))

/-- Between sums with one summand a matrix of foams acts by the map of its foam. -/
theorem sumMap_foamMatrix_oneSum {f g : underObj a ⟶ underObj b} {s s' : ℤ}
    (hf : wordAct (webAct M) (FoamTwoCategory.word f) (some l) = some l')
    (hg : wordAct (webAct M) (FoamTwoCategory.word g) (some l) = some l') {ρ : FoamCell k}
    (hρ : ρ ∈ FoamTwoCategory.cellsBetween f g)
    (hd : ρ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s'))
    (y : ∀ i, (homologyPieceFunctor ha hb n J hx hl ε j).obj
      ((Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b).X i)) (q : PUnit) :
    (homologyPieceEquiv ha hb n J hx hl ε j (u := Shifted.Hom.mk g s') hg
      (sumMap (homologyPieceFunctor ha hb n J hx hl ε j)
        (foamMatrix ρ (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b)
          (Shifted.oneSum (Shifted.Hom.mk g s'))) y q)).1 =
      cellHomologyMap ha n J hx hl hf hg hρ
        (homologyPieceEquiv ha hb n J hx hl ε j (u := Shifted.Hom.mk f s) hf
          (y PUnit.unit)).1 := by
  refine (congrArg (fun z => (homologyPieceEquiv ha hb n J hx hl ε j (u := Shifted.Hom.mk g s')
    hg z).1) (sumMap_oneSum (homologyPieceFunctor ha hb n J hx hl ε j) hd y q)).trans ?_
  refine (homologyPieceEquiv_map ha hb n J hx hl ε j hf hg _ _).trans ?_
  exact LinearMap.congr_fun (foamHomologyMap_foam ha n J hx hl hf hg hρ) _

omit [CharZero k] in
/-- Matrices of foams do not see equalities of the sums. -/
theorem foamMatrix_comp_eqToHom {X Y X' Y' : a ⟶ b} (e : X = X') (e' : Y = Y')
    (ρ : FoamCell k) :
    foamMatrix ρ X Y ≫ eqToHom e' = eqToHom e ≫ foamMatrix ρ X' Y' := by
  subst e e'
  simp

/-- **A matrix of foams between the sums of two webs acts by the map of its foam.** -/
theorem webSumEquiv_foamMatrix {s s' : ℤ} {ρ : FoamCell k}
    (hρ : ρ ∈ cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod (some l) W W')
    (hd : ρ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s'))
    (y : ∀ i, (homologyPieceFunctor ha hb n J hx hl ε j).obj
      ((webSum a b W s).X i)) :
    (webSumEquiv ha hb J hx hl ε j hW' s' (sumMap (homologyPieceFunctor ha hb n J hx hl ε j)
        (foamMatrix ρ (webSum a b W s)
          (webSum a b W' s')) y)).1 =
      Koszul.Stabilisation.homologyMap J (foamQuotMap hW hW' hx hl n ρ hρ)
        (webSumEquiv ha hb J hx hl ε j hW s y).1 := by
  have h := leadsTo_of_wordAct ha hb hW
  have h' := leadsTo_of_wordAct ha hb hW'
  have hc : ρ ∈ FoamTwoCategory.cellsBetween (FoamTwoCategory.web W h.1)
      (FoamTwoCategory.web W' h'.1) := by
    show ρ ∈ cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod
      (eraseObject (FoamTwoCategory.label (underObj a))) W W'
    rw [ha]
    exact hρ
  refine (congrArg (fun z => (homologyPieceEquiv ha hb n J hx hl ε j
    (u := Shifted.Hom.mk (FoamTwoCategory.web W' h'.1) s') hW' (z PUnit.unit)).1) (sumMap_square
    (homologyPieceFunctor ha hb n J hx hl ε j)
    (foamMatrix_comp_eqToHom (webSum_of_leadsTo s h) (webSum_of_leadsTo s' h') ρ) y)).trans ?_
  exact sumMap_foamMatrix_oneSum ha hb J hx hl ε j (f := FoamTwoCategory.web W h.1)
    (g := FoamTwoCategory.web W' h'.1) hW hW' hc hd _ _

end Sums

section Values

variable {k : Type} [Field k] [CharZero k] {m M : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k M)} {lam mu : Fin m → ℤ} {l l' : List ℕ}
  (ha : eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k lam)))) = some l)
  (hb : eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k mu)))) = some l') {n : ℕ}
  (J : Ideal (MvPolynomial (Σ e, Fin (endColour l l' e)) k))
  {K : Type} [Field K] [Algebra k K] {x : Fin M → K} (hx : AlgebraicIndependent k x)
  (hl : l.sum ≤ M) (ε : ZMod 2) (j : ℤ) {W W' : List WebStep}
  (hW : wordAct (webAct M) W (some l) = some l')
  (hW' : wordAct (webAct M) W' (some l) = some l')

/-- **The value at a product with a shifted web**: the piece of the homology of its
factorization. -/
def IsFoamation.modelValueEquiv (h : IsFoamation M Φ) {P : GlCompletedHom (k := k) lam mu}
    {s : ℤ} (e : (completedFunctor Φ lam mu).obj P ≅
      (toKaroubi _).obj (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) W s)) :
    (h.modelPiece (n := n) ha hb J hx hl ε j).obj ((toKilled n lam mu).obj P) ≃ₗ[k]
      (wordWeb hW).homologyPiece n (endPotential k l l' n) (isExact_rowRight_wordWeb hW)
        (sum_rowLeft_mul_rowRight_wordWeb hW n) J ε (j - s) :=
  (@rangeIsoEquiv k _ _ _ _ (homologyPieceFunctor ha hb n J hx hl ε j)
    (homologyPieceFunctor_additive ha hb n J hx hl ε j) ((completedFunctor Φ lam mu).obj P)
    (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) W s) e
    ((wordWeb hW).homologyPiece n (endPotential k l l' n) (isExact_rowRight_wordWeb hW)
        (sum_rowLeft_mul_rowRight_wordWeb hW n) J ε (j - s))
    _ _ (webSumEquiv ha hb J hx hl ε j hW s) :)

/-- The value of an element, from its components. -/
theorem IsFoamation.modelValueEquiv_apply (h : IsFoamation M Φ)
    {P : GlCompletedHom (k := k) lam mu} {s : ℤ} (e : (completedFunctor Φ lam mu).obj P ≅
      (toKaroubi _).obj (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) W s))
    (q : (h.modelPiece (n := n) ha hb J hx hl ε j).obj ((toKilled n lam mu).obj P)) :
    h.modelValueEquiv ha hb J hx hl ε j hW e q =
      webSumEquiv ha hb J hx hl ε j hW s
        (sumMap (homologyPieceFunctor ha hb n J hx hl ε j) e.hom.f q.1) :=
  @rangeIsoEquiv_apply k _ _ _ _ (homologyPieceFunctor ha hb n J hx hl ε j)
    (homologyPieceFunctor_additive ha hb n J hx hl ε j) ((completedFunctor Φ lam mu).obj P)
    (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) W s) e _ _ _
    (webSumEquiv ha hb J hx hl ε j hW s) q

/-- The class of a 2-morphism acts on the components by its image. -/
theorem IsFoamation.modelPiece_map_val (h : IsFoamation M Φ)
    {P Q : GlCompletedHom (k := k) lam mu} (f : P ⟶ Q)
    (q : (h.modelPiece (n := n) ha hb J hx hl ε j).obj ((toKilled n lam mu).obj P)) :
    ((h.modelPiece (n := n) ha hb J hx hl ε j).map ((toKilled n lam mu).map f) q).1 =
      sumMap (homologyPieceFunctor ha hb n J hx hl ε j)
        ((completedFunctor Φ lam mu).map f).f q.1 :=
  rfl

/-- **A 2-morphism whose image is a foam between the webs acts by the map of that foam.** -/
theorem IsFoamation.modelValueEquiv_map (h : IsFoamation M Φ)
    {P Q : GlCompletedHom (k := k) lam mu} {s s' : ℤ}
    (e : (completedFunctor Φ lam mu).obj P ≅
      (toKaroubi _).obj (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) W s))
    (e' : (completedFunctor Φ lam mu).obj Q ≅
      (toKaroubi _).obj (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) W' s'))
    (f : P ⟶ Q) {ρ : FoamCell k}
    (hρ : ρ ∈ cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod (some l) W W')
    (hd : ρ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s'))
    (hf : e.inv ≫ (completedFunctor Φ lam mu).map f ≫ e'.hom =
      (toKaroubi _).map (foamMatrix ρ (webSum _ _ W s) (webSum _ _ W' s')))
    (q : (h.modelPiece (n := n) ha hb J hx hl ε j).obj ((toKilled n lam mu).obj P)) :
    (h.modelValueEquiv ha hb J hx hl ε j hW' e'
        ((h.modelPiece (n := n) ha hb J hx hl ε j).map ((toKilled n lam mu).map f) q)).1 =
      Koszul.Stabilisation.homologyMap J (foamQuotMap hW hW' hx hl n ρ hρ)
        (h.modelValueEquiv ha hb J hx hl ε j hW e q).1 := by
  have hsq : ((completedFunctor Φ lam mu).map f).f ≫ e'.hom.f = e.hom.f ≫
      foamMatrix ρ (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) W s)
        (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) W' s') :=
    congrArg Karoubi.Hom.f ((Iso.inv_comp_eq e).1 hf)
  refine (congrArg Subtype.val (h.modelValueEquiv_apply ha hb J hx hl ε j hW' e' _)).trans ?_
  refine (congrArg (fun y => (webSumEquiv ha hb J hx hl ε j hW' s'
    (sumMap (homologyPieceFunctor ha hb n J hx hl ε j) e'.hom.f y)).1)
    (h.modelPiece_map_val ha hb J hx hl ε j f q)).trans ?_
  refine (congrArg (fun y => (webSumEquiv ha hb J hx hl ε j hW' s' y).1)
    (@sumMap_square k _ _ _ _ (homologyPieceFunctor ha hb n J hx hl ε j)
      (homologyPieceFunctor_additive ha hb n J hx hl ε j) _ _ _ _ _ _ _ _ hsq q.1)).trans ?_
  refine (webSumEquiv_foamMatrix ha hb J hx hl ε j hW hW' hρ hd _).trans ?_
  exact congrArg (fun y => Koszul.Stabilisation.homologyMap J (foamQuotMap hW hW' hx hl n ρ hρ) y)
    (congrArg Subtype.val (h.modelValueEquiv_apply ha hb J hx hl ε j hW e q).symm)

end Values

end FoamCat

end
