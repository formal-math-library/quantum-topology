import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.DoubleStates
import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.DualBases

/-!
# The amplitude of a loop in the double

The amplitude of a loop around a plaquette looks only at the vertices of its boundary, so it is
the amplitude of the loop around the copy of the plaquette in a double along a set of vertices
that contains them.

## Main results

* `FurtherTheory.StringNet.loopAmplitude_double`: the two amplitudes agree.
* `FurtherTheory.StringNet.localMatrix_doubleIndexEquiv`: so do the matrices on the states.
-/

universe v u

namespace FurtherTheory.StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat TensorNetwork StateSum DaggerCategory
  _root_.StringNet
open scoped Classical

section Congr

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

omit [MonoidalCategory C] in
/-- A morphism between renamed objects is the morphism. -/
theorem eqToHom_comp_heq {X X' Y Y' : C} (hX : X = X') (hY : Y' = Y) (f : X' ⟶ Y') :
    HEq (eqToHom hX ≫ f ≫ eqToHom hY) f := by
  subst hX hY
  simp

/-- The inner product of morphisms from the unit object depends only on them. -/
theorem daggerInner_heq [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] {W W' : C}
    (hW : W = W') {f g : 𝟙_ C ⟶ W} {f' g' : 𝟙_ C ⟶ W'} (hf : HEq f f') (hg : HEq g g') :
    daggerInner f g = daggerInner f' g' := by
  subst hW
  rw [eq_of_heq hf, eq_of_heq hg]

omit [MonoidalCategory C] in
/-- Dual bases of equal objects. -/
theorem isDualPair_eqToHom [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] [PivotalCategoryB C]
    [IsFusion ℂ C] {X X' Y Y' : C} (hX : X = X')
    (hY : Y = Y') {ι : Type*} [Fintype ι] {f : ι → (X' ⟶ Y')} {g : ι → (Y' ⟶ X')}
    (h : IsDualPair (tracePairing (scalarTraceForm ℂ) X' Y') f g) :
    IsDualPair (tracePairing (scalarTraceForm ℂ) X Y)
      (fun i => eqToHom hX ≫ f i ≫ eqToHom hY.symm)
      (fun i => eqToHom hY ≫ g i ≫ eqToHom hX.symm) := by
  subst hX hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact h

/-- The identification of a strand next to unit loops depends only on the objects. -/
theorem farIso_heq [RightRigidCategory C] {X X' L L' Y Y' : C} (hX : X = X') (hL : L = L')
    (hY : Y = Y') {h₁ : L = (unitDual C ⊗ X) ⊗ 𝟙_ C} {h₁' : L' = (unitDual C ⊗ X') ⊗ 𝟙_ C}
    {h₂ : X = Y} {h₂' : X' = Y'} :
    HEq (eqToIso h₁ ≪≫ (unitLegIso C X).symm ≪≫ eqToIso h₂).hom
        (eqToIso h₁' ≪≫ (unitLegIso C X').symm ≪≫ eqToIso h₂').hom ∧
      HEq (eqToIso h₁ ≪≫ (unitLegIso C X).symm ≪≫ eqToIso h₂).inv
        (eqToIso h₁' ≪≫ (unitLegIso C X').symm ≪≫ eqToIso h₂').inv := by
  subst hX hL hY
  exact ⟨HEq.rfl, HEq.rfl⟩

end Congr

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C]
  {D V E F : Type} [Fintype D] [Fintype V] [Fintype E] {Γ : CombinatorialMapB D V E F} {p : F}
  {o : Orientation Γ.dual} {first : {a : V → D // ∀ v, Γ.vert (a v) = v}} {N : V → Prop}
  (hp : ∀ v, PlaquetteHasVertex Γ p v → N v) (A : C)
  {l₀ l l' : E → SimpleClass C} (hl : AgreesOutside Γ N l₀ l)
  (hl' : AgreesOutside Γ N l₀ l')

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [Fintype V] [Fintype E] in
include hp hl in
/-- The colour next to the loop at the copy of a half-edge. -/
theorem loopColour_double {d : D} (hd : IsNear Γ N (Γ.flip d)) :
    loopColour (doubleOrientation Γ N o) (loopAt (doublePlaquette Γ N p) A)
        (fun e => (doubleLabel Γ N l₀ l e).out) ((doubleMap Γ N).edge (doubleDart Γ N d)) =
      loopColour o (loopAt p A) (fun e => (l e).out) (Γ.edge d) := by
  have hn : ∀ x, Γ.dual.face x = Γ.dual.face d → IsNear Γ N (Γ.flip x) := fun x hx =>
    (congrArg N hx).mpr hd
  refine loopColour_rename (M := Γ.dual) (M' := (doubleMap Γ N).dual) (φ := doubleDart Γ N)
    (f := Γ.dual.face d) (fun x hx => doubleDart_next Γ N (hn x hx))
    (fun x _ => doubleOrientation_doubleDart Γ N o) (fun x hx => ?_)
    (fun x _ => congrArg (fun x : SimpleClass C => x.out) (doubleLabel_doubleDart Γ N hl x)) rfl
  change loopAt (doublePlaquette Γ N p) A ((doubleMap Γ N).face (doubleDart Γ N x)) =
    loopAt p A (Γ.face x)
  by_cases h : Γ.face x = p
  · rw [loopAt_of_eq h, loopAt_of_eq ((face_doubleDart_iff Γ N p (hn x hx) hp).2 h)]
  · rw [loopAt_of_ne h, loopAt_of_ne (mt (face_doubleDart_iff Γ N p (hn x hx) hp).1 h)]

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [Fintype V] [Fintype E] in
include hp hl in
/-- The colour next to the loop at a link of the boundary and at its copy. -/
theorem loopColour_boundaryLinkEquiv (e : {e // PlaquetteHasLink Γ p e}) :
    loopColour (doubleOrientation Γ N o) (loopAt (doublePlaquette Γ N p) A)
        (fun e => (doubleLabel Γ N l₀ l e).out) (boundaryLinkEquiv Γ N p hp e).1 =
      loopColour o (loopAt p A) (fun e => (l e).out) e.1 := by
  obtain ⟨e, he⟩ := e
  obtain ⟨d, rfl⟩ := Γ.edge_surjective e
  rw [boundaryLinkEquiv_apply Γ N p hp,
    loopColour_double hp A hl (isNear_of_plaquetteHasLink Γ N p hp he).2]

omit [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] [DaggerCategory C] [Fintype V]
  [Fintype E] in
/-- The label of a link of the boundary and of its copy. -/
theorem doubleLabel_boundaryLinkEquiv (hl : AgreesOutside Γ N l₀ l)
    (e : {e // PlaquetteHasLink Γ p e}) :
    doubleLabel Γ N l₀ l (boundaryLinkEquiv Γ N p hp e).1 = l e.1 := by
  obtain ⟨e, he⟩ := e
  obtain ⟨d, rfl⟩ := Γ.edge_surjective e
  rw [boundaryLinkEquiv_apply Γ N p hp, doubleLabel_doubleDart Γ N hl]

include hp hl hl' in
omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype E] in
/-- Merging the loop into the copy of the boundary gives the same pairing at its vertices. -/
theorem mergedPairing_double
    {ψ : ∀ v : {v // PlaquetteHasVertex Γ p v}, 𝟙_ C ⟶
      boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v.1}
    {χ : ∀ v : {v // PlaquetteHasVertex Γ p v}, 𝟙_ C ⟶
      boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l' e).out) v.1}
    {ψ' : ∀ v : {v // PlaquetteHasVertex (doubleMap Γ N) (doublePlaquette Γ N p) v}, 𝟙_ C ⟶
      boundaryWord (doubleMap Γ N).dual (doubleOrientation Γ N o)
        (fun v => (doubleMap Γ N).flip ((doubleFirst Γ N first).1 v))
        (fun e => (doubleLabel Γ N l₀ l e).out) v.1}
    {χ' : ∀ v : {v // PlaquetteHasVertex (doubleMap Γ N) (doublePlaquette Γ N p) v}, 𝟙_ C ⟶
      boundaryWord (doubleMap Γ N).dual (doubleOrientation Γ N o)
        (fun v => (doubleMap Γ N).flip ((doubleFirst Γ N first).1 v))
        (fun e => (doubleLabel Γ N l₀ l' e).out) v.1}
    (hψ : ∀ v, HEq (ψ v) (ψ' (boundaryVertexEquiv Γ N p hp first v)))
    (hχ : ∀ v, HEq (χ v) (χ' (boundaryVertexEquiv Γ N p hp first v)))
    (hd : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e)
    (hd' : ∀ e, ¬ PlaquetteHasLink (doubleMap Γ N) (doublePlaquette Γ N p) e →
      doubleLabel Γ N l₀ l' e = doubleLabel Γ N l₀ l e)
    [Fintype (DoubleVert Γ N)]
    (x : ∀ e : {e // PlaquetteHasLink Γ p e},
      loopColour o (loopAt p A) (fun e => (l e).out) e.1 ⟶ (l' e.1).out)
    (y : ∀ e : {e // PlaquetteHasLink Γ p e},
      (l' e.1).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e.1)
    (x' : ∀ e : {e // PlaquetteHasLink (doubleMap Γ N) (doublePlaquette Γ N p) e},
      loopColour (doubleOrientation Γ N o) (loopAt (doublePlaquette Γ N p) A)
        (fun e => (doubleLabel Γ N l₀ l e).out) e.1 ⟶ (doubleLabel Γ N l₀ l' e.1).out)
    (y' : ∀ e : {e // PlaquetteHasLink (doubleMap Γ N) (doublePlaquette Γ N p) e},
      (doubleLabel Γ N l₀ l' e.1).out ⟶ loopColour (doubleOrientation Γ N o)
        (loopAt (doublePlaquette Γ N p) A) (fun e => (doubleLabel Γ N l₀ l e).out) e.1)
    (hx : ∀ e, HEq (x e) (x' (boundaryLinkEquiv Γ N p hp e)))
    (hy : ∀ e, HEq (y e) (y' (boundaryLinkEquiv Γ N p hp e))) :
    mergedPairing A hd ψ χ x y = mergedPairing A hd' ψ' χ' x' y' := by
  unfold mergedPairing
  refine Fintype.prod_equiv (M := ℂ) (boundaryVertexEquiv Γ N p hp first) _ _ fun v => ?_
  have hn : ∀ d, Γ.dual.face d = v.1 → IsNear Γ N (Γ.flip d) := fun d hd =>
    (congrArg N hd).mpr (hp _ v.2)
  have hw := boundaryWord_double (o := o) (first := first) hl (hp _ v.2)
  have hw' := boundaryWord_double (o := o) (first := first) hl' (hp _ v.2)
  have hnext : ∀ d, Γ.dual.face d = v.1 → doubleDart Γ N ((Γ.dual.rot⁻¹ * Γ.dual.flip) d) =
      ((doubleMap Γ N).dual.rot⁻¹ * (doubleMap Γ N).dual.flip) (doubleDart Γ N d) :=
    fun d hd => doubleDart_next Γ N (hn d hd)
  have hfirst : doubleDart Γ N (Γ.flip (first.1 v.1)) =
      (doubleMap Γ N).flip
        ((doubleFirst Γ N first).1 (boundaryVertexEquiv Γ N p hp first v).1) := by
    refine Eq.trans ?_ (congrArg _ (doubleFirst_copy Γ N first (hp _ v.2)).symm)
    rw [doubleDart, Γ.flip_flip]
    rfl
  have ho : ∀ d, Γ.dual.face d = v.1 →
      (doubleOrientation Γ N o).1 (doubleDart Γ N d) = o.1 d :=
    fun d _ => doubleOrientation_doubleDart Γ N o
  have ha : ∀ d, Γ.dual.face d = v.1 → loopAt (doublePlaquette Γ N p) A
      ((doubleMap Γ N).dual.vert (doubleDart Γ N d)) = loopAt p A (Γ.dual.vert d) := by
    intro d hd
    change loopAt _ A ((doubleMap Γ N).face _) = loopAt p A (Γ.face d)
    by_cases h : Γ.face d = p
    · rw [loopAt_of_eq h, loopAt_of_eq ((face_doubleDart_iff Γ N p (hn d hd) hp).2 h)]
    · rw [loopAt_of_ne h, loopAt_of_ne (mt (face_doubleDart_iff Γ N p (hn d hd) hp).1 h)]
  have hX : ∀ d, Γ.dual.face d = v.1 →
      (doubleLabel Γ N l₀ l ((doubleMap Γ N).dual.edge (doubleDart Γ N d))).out =
        (l (Γ.dual.edge d)).out :=
    fun d _ => congrArg (fun x : SimpleClass C => x.out) (doubleLabel_doubleDart Γ N hl d)
  have hinj : ∀ d d', Γ.dual.face d = v.1 → Γ.dual.face d' = v.1 →
      doubleDart Γ N d = doubleDart Γ N d' → d = d' :=
    fun d d' _ _ h => Γ.flip.injective (congrArg Prod.fst ((doubleFlip Γ N).injective h))
  have hbase := dual_face_first (Γ := Γ) (first := first)
  have hc := cornerVertex_heq (base' := fun v => (doubleMap Γ N).flip ((doubleFirst Γ N first).1 v))
    hbase hnext hinj hfirst ho ha hX (hψ v)
  have hL : boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v))
        (loopColour o (loopAt p A) fun e => (l e).out) v.1 =
      boundaryWord (doubleMap Γ N).dual (doubleOrientation Γ N o)
        (fun v => (doubleMap Γ N).flip ((doubleFirst Γ N first).1 v))
        (loopColour (doubleOrientation Γ N o) (loopAt (doublePlaquette Γ N p) A)
          fun e => (doubleLabel Γ N l₀ l e).out) (boundaryVertexEquiv Γ N p hp first v).1 :=
    (boundaryWord_rename hbase hnext hinj hfirst ho fun d hd =>
      loopColour_double hp A hl (hn d hd)).symm
  refine daggerInner_heq hw'.symm (comp_heq rfl hL hw'.symm hc ?_) (hχ v)
  have h := listMap_iterate_heq (p := fun d => Γ.dual.face d = v.1)
    (fun d => face_next Γ.dual d) hnext
    (A := fun d => signed (o.1 d) (loopColour o (loopAt p A) (fun e => (l e).out) (Γ.edge d)))
    (A' := fun d => signed ((doubleOrientation Γ N o).1 d) (loopColour (doubleOrientation Γ N o)
      (loopAt (doublePlaquette Γ N p) A) (fun e => (doubleLabel Γ N l₀ l e).out)
      ((doubleMap Γ N).edge d)))
    (B := fun d => signed (o.1 d) (l' (Γ.edge d)).out)
    (B' := fun d => signed ((doubleOrientation Γ N o).1 d)
      (doubleLabel Γ N l₀ l' ((doubleMap Γ N).edge d)).out)
    (fun d hd => signed_eq (ho d hd).symm (loopColour_double hp A hl (hn d hd)).symm)
    (fun d hd => signed_eq (ho d hd).symm
      (congrArg (fun x : SimpleClass C => x.out) (doubleLabel_doubleDart Γ N hl' d)).symm)
    (g := fun d => signedMap (o.1 d) (mergeMaps A hd x y (Γ.edge d)).1
      (mergeMaps A hd x y (Γ.edge d)).2)
    (g' := fun d => signedMap ((doubleOrientation Γ N o).1 d)
      (mergeMaps A hd' x' y' ((doubleMap Γ N).edge d)).1
      (mergeMaps A hd' x' y' ((doubleMap Γ N).edge d)).2)
    (fun d hv => ?_) (Function.minimalPeriod (⇑(Γ.dual.rot⁻¹ * Γ.dual.flip))
      (Γ.flip (first.1 v.1))) (hbase v.1)
  · rw [hfirst] at h
    refine h.trans ?_
    rw [← minimalPeriod_rename (base' := fun v => (doubleMap Γ N).flip
      ((doubleFirst Γ N first).1 v)) hbase hnext hinj hfirst]
    rfl
  · have hlc := (loopColour_double (o := o) hp A hl (hn d hv)).symm
    have hlb := congrArg (fun x : SimpleClass C => x.out)
      (doubleLabel_doubleDart Γ N hl' d).symm
    refine signedMap_heq (ho d hv).symm hlc hlb ?_ ?_
    all_goals
      by_cases he : PlaquetteHasLink Γ p (Γ.edge d)
    · have key : ∀ e' (h : e' = (boundaryLinkEquiv Γ N p hp ⟨_, he⟩).1),
          HEq (x ⟨_, he⟩) (mergeMaps A hd' x' y' e').1 := by
        rintro _ rfl
        rw [mergeMaps, dif_pos (boundaryLinkEquiv Γ N p hp ⟨_, he⟩).2]
        exact hx _
      simp only [mergeMaps, dif_pos he] at key ⊢
      exact key _ (boundaryLinkEquiv_apply Γ N p hp d he).symm
    · have he' := (plaquetteHasLink_doubleDart_iff Γ N p hp d).not.2 he
      simp only [mergeMaps, dif_neg he, dif_neg he', farIso]
      exact farIso_heq (congrArg (fun x : SimpleClass C => x.out)
        (doubleLabel_doubleDart Γ N hl d)).symm hlc hlb |>.1
    · have key : ∀ e' (h : e' = (boundaryLinkEquiv Γ N p hp ⟨_, he⟩).1),
          HEq (y ⟨_, he⟩) (mergeMaps A hd' x' y' e').2 := by
        rintro _ rfl
        rw [mergeMaps, dif_pos (boundaryLinkEquiv Γ N p hp ⟨_, he⟩).2]
        exact hy _
      simp only [mergeMaps, dif_pos he] at key ⊢
      exact key _ (boundaryLinkEquiv_apply Γ N p hp d he).symm
    · have he' := (plaquetteHasLink_doubleDart_iff Γ N p hp d).not.2 he
      simp only [mergeMaps, dif_neg he, dif_neg he', farIso]
      exact farIso_heq (congrArg (fun x : SimpleClass C => x.out)
        (doubleLabel_doubleDart Γ N hl d)).symm hlc hlb |>.2

variable [IsUnitarySphericalFusion C]

include hp hl hl' in
/-- **The amplitude is that of the double.** -/
theorem loopAmplitude_double [Fintype (DoubleVert Γ N)] [Fintype (DoubleLink Γ N)]
    (hd : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e)
    (hd' : ∀ e, ¬ PlaquetteHasLink (doubleMap Γ N) (doublePlaquette Γ N p) e →
      doubleLabel Γ N l₀ l' e = doubleLabel Γ N l₀ l e)
    {ψ : ∀ v : {v // PlaquetteHasVertex Γ p v}, 𝟙_ C ⟶
      boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v.1}
    {χ : ∀ v : {v // PlaquetteHasVertex Γ p v}, 𝟙_ C ⟶
      boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l' e).out) v.1}
    {ψ' : ∀ v : {v // PlaquetteHasVertex (doubleMap Γ N) (doublePlaquette Γ N p) v}, 𝟙_ C ⟶
      boundaryWord (doubleMap Γ N).dual (doubleOrientation Γ N o)
        (fun v => (doubleMap Γ N).flip ((doubleFirst Γ N first).1 v))
        (fun e => (doubleLabel Γ N l₀ l e).out) v.1}
    {χ' : ∀ v : {v // PlaquetteHasVertex (doubleMap Γ N) (doublePlaquette Γ N p) v}, 𝟙_ C ⟶
      boundaryWord (doubleMap Γ N).dual (doubleOrientation Γ N o)
        (fun v => (doubleMap Γ N).flip ((doubleFirst Γ N first).1 v))
        (fun e => (doubleLabel Γ N l₀ l' e).out) v.1}
    (hψ : ∀ v, HEq (ψ v) (ψ' (boundaryVertexEquiv Γ N p hp first v)))
    (hχ : ∀ v, HEq (χ v) (χ' (boundaryVertexEquiv Γ N p hp first v))) :
    loopAmplitude (doubleMap Γ N) (doubleOrientation Γ N o) (doubleFirst Γ N first)
        (doublePlaquette Γ N p) (doubleLabel Γ N l₀ l) (doubleLabel Γ N l₀ l') hd' ψ' χ' =
      loopAmplitude Γ o first p l l' hd ψ χ := by
  unfold loopAmplitude
  refine congrArg _ (finsum_congr fun i => congrArg _ (congrArg₂ (· * ·) ?_ ?_))
  · rw [Finset.prod_subtype (Finset.univ.filter _)
        (p := PlaquetteHasLink (doubleMap Γ N) (doublePlaquette Γ N p)) (fun e => by simp),
      Finset.prod_subtype (Finset.univ.filter _) (p := PlaquetteHasLink Γ p) (fun e => by simp)]
    refine (Fintype.prod_equiv (M := ℂ) (boundaryLinkEquiv Γ N p hp) _ _ fun e => ?_).symm
    change _ = ((Real.sqrt (PivotalCategoryB.scalarDim ℂ
        (doubleLabel Γ N l₀ l (boundaryLinkEquiv Γ N p hp e).1).out).re : ℂ)) *
      (Real.sqrt (PivotalCategoryB.scalarDim ℂ
        (doubleLabel Γ N l₀ l' (boundaryLinkEquiv Γ N p hp e).1).out).re : ℂ)
    rw [doubleLabel_boundaryLinkEquiv hp hl, doubleLabel_boundaryLinkEquiv hp hl']
  · let n := fun e' : {e // PlaquetteHasLink (doubleMap Γ N) (doublePlaquette Γ N p) e} =>
      Module.finrank ℂ (loopColour (doubleOrientation Γ N o) (loopAt (doublePlaquette Γ N p) i.out)
        (fun e => (doubleLabel Γ N l₀ l e).out) e'.1 ⟶ (doubleLabel Γ N l₀ l' e'.1).out)
    have hX := fun e : {e // PlaquetteHasLink Γ p e} =>
      (loopColour_boundaryLinkEquiv (o := o) hp i.out hl e).symm
    have hY := fun e : {e // PlaquetteHasLink Γ p e} =>
      congrArg (fun x : SimpleClass C => x.out) (doubleLabel_boundaryLinkEquiv hp hl' e).symm
    refine (sum_prod_loopedVertex_eq (l := doubleLabel Γ N l₀ l)
      (l' := doubleLabel Γ N l₀ l') (ι := fun e' => Fin (n e')) i.out _ _ _
      (fun e' (j : Fin (n e')) => traceBasis ℂ _ _ j) (fun e' j => traceDualBasis ℂ _ _ j)
      fun e' => isDualPair_traceBasis ℂ _ _).trans ?_
    refine Eq.trans ?_ (sum_prod_loopedVertex_eq (l := l) (l' := l')
      (ι := fun e => Fin (n (boundaryLinkEquiv Γ N p hp e))) i.out _ _ _
      (fun e (j : Fin (n (boundaryLinkEquiv Γ N p hp e))) =>
        eqToHom (hX e) ≫ traceBasis ℂ _ _ j ≫ eqToHom (hY e).symm)
      (fun e j => eqToHom (hY e) ≫ traceDualBasis ℂ _ _ j ≫ eqToHom (hX e).symm)
      fun e => isDualPair_eqToHom (hX e) (hY e) (isDualPair_traceBasis ℂ _ _)).symm
    symm
    refine Finset.sum_equiv (M := ℂ)
      (Equiv.piCongrLeft (fun e' => Fin (n e')) (boundaryLinkEquiv Γ N p hp))
      (fun m => iff_of_true (@Finset.mem_univ _ (_) _) (@Finset.mem_univ _ (_) _)) ?_
    intro m _
    refine mergedPairing_double hp i.out hl hl' hψ hχ _ _ _ _ _ _ (fun e => ?_) fun e => ?_
    all_goals
      rw [Equiv.piCongrLeft_apply_apply]
      exact eqToHom_comp_heq _ _ _

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [IsFusion ℂ C]
  [DaggerCategory C] [IsUnitarySphericalFusion C] [Fintype V] [Fintype E] in
/-- A state of the copy of the boundary has the frame vectors of the state of the boundary. -/
theorem frame_doubleIndexEquiv
    (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))
    (a : LocalIndex Γ o first p l₀) (v : {v // PlaquetteHasVertex Γ p v}) :
    HEq (B _ (a.2 v))
      (B _ ((doubleIndexEquiv Γ N p o first hp l₀ a).2
        (boundaryVertexEquiv Γ N p hp first v))) := by
  have key : ∀ {W W' : C} (_ : W' = W) (h : Module.finrank ℂ (𝟙_ C ⟶ W) =
      Module.finrank ℂ (𝟙_ C ⟶ W')) (i : Fin (Module.finrank ℂ (𝟙_ C ⟶ W))),
      HEq (B W i) (B W' (finCongr h i)) := by
    rintro W _ rfl h i
    exact heq_of_eq rfl
  have e := (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W))
    (boundaryWord_double (o := o) (first := first)
      (agreesOutside_of_boundary Γ N p hp a.1.2) (hp _ v.2))).symm
  have h : (doubleIndexEquiv Γ N p o first hp l₀ a).2 (boundaryVertexEquiv Γ N p hp first v) =
      finCongr e (a.2 v) :=
    Equiv.piCongr_apply_apply _ _ _ _
  exact (key (boundaryWord_double (agreesOutside_of_boundary Γ N p hp a.1.2) (hp _ v.2)) _
    (a.2 v)).trans
    (heq_of_eq (congrArg (B _) h.symm))

variable (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

include hp in
/-- **The matrix on the states is that of the double.** -/
theorem localMatrix_doubleIndexEquiv [Fintype (DoubleVert Γ N)] [Fintype (DoubleLink Γ N)]
    (a b : LocalIndex Γ o first p l₀) :
    localMatrix (doubleMap Γ N) (doubleOrientation Γ N o) (doubleFirst Γ N first) B
        (doublePlaquette Γ N p) (doubleIndexEquiv Γ N p o first hp l₀ a)
        (doubleIndexEquiv Γ N p o first hp l₀ b) =
      localMatrix Γ o first B p a b := by
  unfold localMatrix
  exact loopAmplitude_double hp (agreesOutside_of_boundary Γ N p hp a.1.2)
    (agreesOutside_of_boundary Γ N p hp b.1.2) _ _ (frame_doubleIndexEquiv hp B.1 a)
    (frame_doubleIndexEquiv hp B.1 b)

end FurtherTheory.StringNet
