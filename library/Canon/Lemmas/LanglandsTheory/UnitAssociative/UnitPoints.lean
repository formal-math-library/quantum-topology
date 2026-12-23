import Canon.Lemmas.LanglandsTheory.UnitAssociative.FullParts
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepBracketings
import Canon.Lemmas.LanglandsTheory.UnitAssociative.UnitValues

/-!
# The middle step at a unit point is a line

At a point of three steps, bracketed both ways over one output, where the restrictions to the two
second operators are compared by an edge over a degenerate operation and a constant algebra, as at
the unit: if the moves of two steps are tensor products on homology and the outer steps have
homology, that of the middle step is in degree zero alone, and there at most a line.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.IsTensorMove`: the hypothesis on the first moves;
* `LanglandsTheory.UnitAssociative.exists_comparisonSquare`: the square of the comparison;
* `LanglandsTheory.UnitAssociative.middle_line_of_threePoints`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul CommDGAlgCat LanglandsStatement
  FactorisationOperad

namespace LanglandsTheory.UnitAssociative

/-- An edge of the family of modules like a move of steps: at two inputs a tensor product on
homology, at one input injective on homology. -/
structure IsTensorMove {k : Type u} [CommRing k] {v w : (moduleFamily k) _⦋0⦌}
    (φ : SSet.Edge v w) : Prop where
  /-- At two inputs it is a tensor product on homology. -/
  tensor : ∀ i, (fibre (levelEdgeMap φ).indexHom i).card = 2 → IsHomologyTensor (levelEdgeMap φ) i
  /-- At one input it is injective on homology. -/
  injective : ∀ i p (h : fibre (levelEdgeMap φ).indexHom i = {p}) (n : ℤ),
    Function.Injective (unaryClass (levelEdgeMap φ) i h n)

/-- At one input non-zero classes have non-zero images. -/
theorem IsTensorMove.unaryClass_ne_zero {k : Type u} [CommRing k] {v w : (moduleFamily k) _⦋0⦌}
    {φ : SSet.Edge v w} (H : IsTensorMove φ) {i : Fin (vertexTuple w).index.card}
    {p : Fin (vertexTuple v).index.card} (h : fibre (levelEdgeMap φ).indexHom i = {p}) {n : ℤ}
    {x : ((vertexTuple v).obj p).homology n} (hx : x ≠ 0) :
    unaryClass (levelEdgeMap φ) i h n x ≠ 0 :=
  (map_ne_zero_iff _ (H.injective i p h n)).2 hx

/-- **Over a field an edge that is a tensor product on homology everywhere is a tensor move.** -/
theorem IsTensorMove.of_isHomologyTensor {k : Type u} [CommRing k] {v w : (moduleFamily k) _⦋0⦌}
    {φ : SSet.Edge v w} (hA : IsField (vertexTuple v).alg.zeroHomology)
    (H : ∀ i, IsHomologyTensor (levelEdgeMap φ) i) : IsTensorMove φ where
  tensor i _ := H i
  injective i p h n := by
    classical
    refine (injective_iff_map_eq_zero _).2 fun x hx => by_contra fun hx₀ => ?_
    let ξ : ∀ c, ((vertexTuple v).obj c).homology n := Function.update (fun _ => 0) p x
    have hp : ξ p = x := Function.update_self ..
    have key := sigma_classValue_unary (levelEdgeMap φ) h ξ
    rw [hp, hx] at key
    have hzero : ∀ {a b : ℤ} {z : ((vertexTuple w).obj i).homology a},
        (⟨a, z⟩ : Σ m, ((vertexTuple w).obj i).homology m) = ⟨b, 0⟩ → z = 0 := fun e => by
      cases e
      rfl
    refine (H i).classValue_ne_zero hA (fun c hc => ?_) (hzero key)
    obtain rfl : c = p := Finset.mem_singleton.1 (h.subset hc)
    exact ne_of_eq_of_ne hp hx₀

theorem whiskerLeft_secondSteps :
    (leftSteps.{u + 1}).whiskerLeft (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor =
        pairSteps ∧
      (rightSteps.{u + 1}).whiskerLeft (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor =
        pairSteps :=
  ⟨ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm,
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- All positions are leaves over the single output of a chain of two convolutions of steps. -/
theorem leaves_stepsChain {p q : ℕ} (f : Fin p →o Fin q) (hf : Function.Surjective f)
    (g : Fin q →o Fin 1) (hg : Function.Surjective g) {i l : Fin 3} (hil : i ≤ l) :
    (partAtLevel toFinPtd.{u + 1} (ComposableArrows.mk₂ (stepsMap f hf) (stepsMap g hg)) (i := i)
      (l := l) (j := 2) hil (Fin.le_last l) (0 : Fin 1)).leaves = Finset.univ := by
  refine Finset.eq_univ_of_forall fun a => SubOperation.mem_leaves.2 ?_
  have h₁ : ∀ b : Fin 1, (some b : Option (Fin 1)) = some 0 :=
    fun b => congrArg some (Subsingleton.elim b 0)
  fin_cases l
  · exact h₁ _
  · exact h₁ _
  · exact h₁ _

/-- All positions are leaves over the output of the convolution of steps at once. -/
theorem leaves_pairSteps {i l : Fin 2} (hil : i ≤ l) :
    (partAtLevel toFinPtd.{u + 1} pairSteps (i := i) (l := l) (j := 1) hil (Fin.le_last l)
      (0 : Fin 1)).leaves = Finset.univ := by
  refine Finset.eq_univ_of_forall fun a => SubOperation.mem_leaves.2 ?_
  have h₁ : ∀ b : Fin 1, (some b : Option (Fin 1)) = some 0 :=
    fun b => congrArg some (Subsingleton.elim b 0)
  fin_cases l
  · exact h₁ _
  · exact h₁ _

variable {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation toFinPtd.{u + 1})} {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k}
  (F : nerve FactorisationOperad.{u + 1} ⟶ correspondenceFamily ω β (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)

/-- **The square of a comparison of the restrictions to the second operators**, with the triangle
to the output. -/
theorem exists_comparisonSquare (b b' y : W _⦋0⦌)
    (hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj
      (partAtLevel _ leftSteps (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) (0 : Fin 1))))
    (hb' : ω.app _ b' = ComposableArrows.mk₀ ((SubOperation.toOperation rightSteps).obj
      (partAtLevel _ rightSteps (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) (0 : Fin 1))))
    (hy : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj
      (partAtLevel _ leftSteps (i := 2) (l := 2) (j := 2) le_rfl le_rfl (0 : Fin 1))))
    (hy' : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation rightSteps).obj
      (partAtLevel _ rightSteps (i := 2) (l := 2) (j := 2) le_rfl le_rfl (0 : Fin 1))))
    (u : SSet.Edge b' b) (hu : ω.app _ u.edge = (nerve _).σ 0 (ω.app _ b'))
    (huβ : β.app _ u.edge = (DGAlgebra k).σ 0 (β.app _ b'))
    (tu : W _⦋2⦌) (htu : ω.app _ tu = (nerve _).σ 0 (ω.app _ (W.δ 1 tu)))
    (htu₂ : W.δ 2 tu = u.edge)
    (R' : SSet.Edge (pointOf (partAtLevel _ leftSteps (i := 1) (l := 2) (j := 2) (Fin.le_last _)
      le_rfl (0 : Fin 1)) b hb).point (pointOf _ y hy).point)
    (hR' : (pullback.fst (nerveMap (SubOperation.toOperation leftSteps)) ω).app _ R'.edge =
      ComposableArrows.mk₁ (toLast (π := toFinPtd) (σ := leftSteps) (0 : Fin 1)
        (Fin.le_last (1 : Fin 3))))
    (hRv' : (pullback.snd (nerveMap (SubOperation.toOperation leftSteps)) ω).app _ R'.edge =
      W.δ 0 tu)
    (R₁' : SSet.Edge (pointOf (partAtLevel _ rightSteps (i := 1) (l := 2) (j := 2) (Fin.le_last _)
      le_rfl (0 : Fin 1)) b' hb').point (pointOf _ y hy').point)
    (hR₁' : (pullback.fst (nerveMap (SubOperation.toOperation rightSteps)) ω).app _ R₁'.edge =
      ComposableArrows.mk₁ (toLast (π := toFinPtd) (σ := rightSteps) (0 : Fin 1)
        (Fin.le_last (1 : Fin 3))))
    (hRv₁' : (pullback.snd (nerveMap (SubOperation.toOperation rightSteps)) ω).app _ R₁'.edge =
      W.δ 1 tu) :
    ∃ (e : SSet.Edge
        ((sectionAt F hF rightSteps).app _ (pointOf _ b' hb').point)
        ((sectionAt F hF leftSteps).app _ (pointOf _ b hb).point))
      (ec : SSet.Edge
        ((sectionAt F hF rightSteps).app _ (pointOf (partAtLevel _ rightSteps (i := 1) (l := 2)
          (j := 2) (Fin.le_last _) le_rfl (0 : Fin 1)) b' hb').point)
        ((sectionAt F hF leftSteps).app _ (pointOf (partAtLevel _ leftSteps (i := 1) (l := 2)
          (j := 2) (Fin.le_last _) le_rfl (0 : Fin 1)) b hb).point))
      (eh : SSet.Edge
        ((sectionAt F hF rightSteps).app _ (pointOf _ b' hb').point)
        ((sectionAt F hF leftSteps).app _ (pointOf (partAtLevel _ leftSteps (i := 1) (l := 2)
          (j := 2) (Fin.le_last _) le_rfl (0 : Fin 1)) b hb).point))
      (R₂ : SSet.Edge
        ((sectionAt F hF rightSteps).app _ (pointOf (partAtLevel _ rightSteps (i := 1) (l := 2)
          (j := 2) (Fin.le_last _) le_rfl (0 : Fin 1)) b' hb').point)
        ((sectionAt F hF leftSteps).app _ (pointOf _ y hy).point)),
      Nonempty (SSet.Edge.CompStruct ((moveEdge (le_refl 1) (Fin.le_last 1) (le_refl 2) (0 : Fin 1)
        b' hb').map (sectionAt F hF rightSteps)) ec eh) ∧
      Nonempty (SSet.Edge.CompStruct e ((moveEdge (le_refl 1) (Fin.le_last 1) (le_refl 2)
        (0 : Fin 1) b hb).map (sectionAt F hF leftSteps)) eh) ∧
      Nonempty (SSet.Edge.CompStruct ec (R'.map (sectionAt F hF leftSteps)) R₂) ∧
      R₂.edge = (R₁'.map (sectionAt F hF rightSteps)).edge ∧
      (∀ (a : Fin _) (d : Fin _), (a : ℕ) = d → fibre (levelEdgeMap e).indexHom d = {a}) ∧
      (∀ (a : Fin _) (d : Fin _), (a : ℕ) = d → fibre (levelEdgeMap ec).indexHom d = {a}) ∧
      (∀ S v, crossing (levelEdgeMap e).indexHom S v = 0) ∧
      IsIso (levelEdgeMap e).algHom := by
  let x₀ := partAtLevel toFinPtd.{u + 1} pairSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _)
    (0 : Fin 1)
  let x₁ := partAtLevel toFinPtd.{u + 1} pairSteps (i := 0) (l := 1) (j := 1) (Fin.zero_le _) le_rfl
    (0 : Fin 1)
  let xy := partAtLevel toFinPtd.{u + 1} pairSteps (i := 1) (l := 1) (j := 1) le_rfl le_rfl
    (0 : Fin 1)
  have hl := whiskerLeft_secondSteps.{u}.1
  have hr := whiskerLeft_secondSteps.{u}.2
  let fy : x₁ ⟶ xy := ⟨Fin.zero_le _, le_rfl, le_rfl, by
    rw [show pairSteps.map (homOfLE (le_refl (1 : Fin 2))) = 𝟙 _ from pairSteps.map_id _]
    exact congrFun (positionMap_id toFinPtd (pairSteps.obj 1)) _⟩
  let f : x₀ ⟶ x₁ := moveHom (π := toFinPtd.{u + 1}) pairSteps (le_refl 0) (Fin.zero_le 1)
    (le_refl 1) x₀.root
  have gb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation pairSteps).obj x₀) :=
    hb.trans (congrArg _ (toOperation_obj_eq hl (x := x₀) rfl rfl rfl HEq.rfl))
  have gb' : ω.app _ b' = ComposableArrows.mk₀ ((SubOperation.toOperation pairSteps).obj x₀) :=
    hb'.trans (congrArg _ (toOperation_obj_eq hr (x := x₀) rfl rfl rfl HEq.rfl))
  have gy : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation pairSteps).obj xy) :=
    hy.trans (congrArg _ (toOperation_obj_eq hl (x := xy) rfl rfl rfl HEq.rfl))
  have hcond := fun (σ : ComposableArrows FactorisationOperad.{u + 1} 2)
    (e : (partPoints ω σ) _⦋1⦌) =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (SubOperation.toOperation σ)) (g := ω)) (op ⦋1⦌)) e
  have gR : ω.app _ (W.δ 0 tu) =
      ComposableArrows.mk₁ ((SubOperation.toOperation pairSteps).map fy) :=
    ((congrArg (ω.app _) hRv').symm.trans ((hcond _ R'.edge).symm.trans
      ((congrArg (fun e => (nerveMap (SubOperation.toOperation leftSteps)).app (op ⦋1⦌) e)
        hR').trans
        (show _ = ComposableArrows.mk₁ ((SubOperation.toOperation leftSteps).map
          (toLast (π := toFinPtd) (σ := leftSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3)))) from
        ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans
          (Category.comp_id _)).symm)))).trans
      (mk₁_toOperation_eq hl
      (x' := partAtLevel toFinPtd leftSteps (i := 1) (l := 2) (j := 2) (Fin.le_last _) le_rfl
        (0 : Fin 1))
      (y' := partAtLevel toFinPtd leftSteps (i := 2) (l := 2) (j := 2) le_rfl le_rfl (0 : Fin 1))
      rfl rfl rfl HEq.rfl rfl rfl rfl HEq.rfl fy
      (toLast (π := toFinPtd) (σ := leftSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3))))
  have gR₁ : ω.app _ (W.δ 1 tu) =
      ComposableArrows.mk₁ ((SubOperation.toOperation pairSteps).map fy) :=
    ((congrArg (ω.app _) hRv₁').symm.trans ((hcond _ R₁'.edge).symm.trans
      ((congrArg (fun e => (nerveMap (SubOperation.toOperation rightSteps)).app (op ⦋1⦌) e)
        hR₁').trans
        (show _ = ComposableArrows.mk₁ ((SubOperation.toOperation rightSteps).map
          (toLast (π := toFinPtd) (σ := rightSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3)))) from
        ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans
          (Category.comp_id _)).symm)))).trans
      (mk₁_toOperation_eq hr
      (x' := partAtLevel toFinPtd rightSteps (i := 1) (l := 2) (j := 2) (Fin.le_last _) le_rfl
        (0 : Fin 1))
      (y' := partAtLevel toFinPtd rightSteps (i := 2) (l := 2) (j := 2) le_rfl le_rfl (0 : Fin 1))
      rfl rfl rfl HEq.rfl rfl rfl rfl HEq.rfl fy
      (toLast (π := toFinPtd) (σ := rightSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3))))
  have gu : ω.app _ u.edge = ComposableArrows.mk₁ ((SubOperation.toOperation pairSteps).map
    (𝟙 x₀)) := by
    rw [hu, gb', CategoryTheory.Functor.map_id]
    exact nerve.σ₀_mk₀_eq _
  obtain ⟨ef, ec, eu, ef', eh, hef, hefr, heu, heur, hec, hecr, hef', hefr', ⟨T⟩, ⟨T'⟩⟩ :=
    exists_levelSquare f (𝟙 x₀) (𝟙 x₁) f u.edge rfl (toOperation_moveHom (π := toFinPtd.{u + 1})
      pairSteps _ _ _ _) rfl
      (toOperation_moveHom (π := toFinPtd.{u + 1}) pairSteps _ _ _ _) gu
      (pointOf x₀ b' gb') (pointOf x₁ b' gb') (pointOf x₀ b gb) (pointOf x₁ b gb)
      (u.src_eq.trans (val_pointOf ..).symm) (u.src_eq.trans (val_pointOf ..).symm)
      (u.tgt_eq.trans (val_pointOf ..).symm) (u.tgt_eq.trans (val_pointOf ..).symm)
  obtain ⟨Rτ, hRτ, hRτv⟩ := exists_edge fy (W.δ 0 tu) gR (pointOf x₁ b gb) (pointOf xy y gy)
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) tu).symm.trans
      ((congrArg (W.δ 0) htu₂).trans (u.tgt_eq.trans (val_pointOf ..).symm)))
    ((congrArg (W.δ 0) hRv').symm.trans ((SSet.δ_naturality_apply _ 0 R'.edge).symm.trans
      ((congrArg _ R'.tgt_eq).trans ((val_pointOf _ y hy).trans (val_pointOf _ y gy).symm))))
  obtain ⟨Rτ₁, hRτ₁, hRτ₁v⟩ := exists_edge fy (W.δ 1 tu) gR₁ (pointOf x₁ b' gb') (pointOf xy y gy)
    ((congrArg (W.δ 1) hRv₁').symm.trans ((SSet.δ_naturality_apply _ 1 R₁'.edge).symm.trans
      ((congrArg _ R₁'.src_eq).trans ((val_pointOf ..).trans (val_pointOf ..).symm))))
    ((congrArg (W.δ 0) hRv₁').symm.trans ((SSet.δ_naturality_apply _ 0 R₁'.edge).symm.trans
      ((congrArg _ R₁'.tgt_eq).trans ((val_pointOf _ y hy').trans (val_pointOf _ y gy).symm))))
  have htu' : ω.app _ tu = ComposableArrows.mk₂ ((SubOperation.toOperation pairSteps).map (𝟙 x₁))
      ((SubOperation.toOperation pairSteps).map fy) := by
    rw [htu, gR₁, CategoryTheory.Functor.map_id]
    exact σ₀_mk₁ rfl _
  obtain ⟨V⟩ := nonempty_compStruct (𝟙 x₁) fy tu htu' hec hRτ
    (hRτ₁.trans (congrArg ComposableArrows.mk₁ (Category.id_comp fy).symm))
    (htu₂.trans hecr.symm) hRτv.symm hRτ₁v.symm
  let s := sectionAt F hF pairSteps
  have hs := isCorrespondenceSection_sectionAt F hF pairSteps
  have v₀ : (sectionAt F hF rightSteps).app _ (pointOf _ b' hb').point =
      s.app _ (pointOf x₀ b' gb').point :=
    sectionAt_point_eq F hF hr rfl rfl rfl HEq.rfl _ _ ((val_pointOf ..).trans
      (val_pointOf ..).symm)
  have w₀ : (sectionAt F hF leftSteps).app _ (pointOf _ b hb).point =
      s.app _ (pointOf x₀ b gb).point :=
    sectionAt_point_eq F hF hl rfl rfl rfl HEq.rfl _ _ ((val_pointOf ..).trans
      (val_pointOf ..).symm)
  have v₁ : (sectionAt F hF rightSteps).app _ (pointOf (partAtLevel _ rightSteps (i := 1) (l := 2)
      (j := 2) (Fin.le_last _) le_rfl (0 : Fin 1)) b' hb').point =
      s.app _ (pointOf x₁ b' gb').point :=
    sectionAt_point_eq F hF hr rfl rfl rfl HEq.rfl _ _ ((val_pointOf ..).trans
      (val_pointOf ..).symm)
  have w₁ : (sectionAt F hF leftSteps).app _ (pointOf (partAtLevel _ leftSteps (i := 1) (l := 2)
      (j := 2) (Fin.le_last _) le_rfl (0 : Fin 1)) b hb).point =
      s.app _ (pointOf x₁ b gb).point :=
    sectionAt_point_eq F hF hl rfl rfl rfl HEq.rfl _ _ ((val_pointOf ..).trans
      (val_pointOf ..).symm)
  have wy : (sectionAt F hF leftSteps).app _ (pointOf _ y hy).point =
      s.app _ (pointOf xy y gy).point :=
    sectionAt_point_eq F hF hl rfl rfl rfl HEq.rfl _ _ ((val_pointOf ..).trans
      (val_pointOf ..).symm)
  have em' : (sectionAt F hF rightSteps).app _ (moveEdge (le_refl 1) (Fin.le_last 1) (le_refl 2)
      (0 : Fin 1) b' hb').edge = s.app _ ef.edge :=
    sectionAt_edge_eq F hF hr rfl rfl rfl HEq.rfl rfl rfl rfl HEq.rfl ef.edge _ hef
      (fst_moveEdge ..) ((snd_moveEdge ..).trans
        (hefr.trans (congrArg (W.σ 0) (val_pointOf ..))).symm)
  have em : (sectionAt F hF leftSteps).app _ (moveEdge (le_refl 1) (Fin.le_last 1) (le_refl 2)
      (0 : Fin 1) b hb).edge = s.app _ ef'.edge :=
    sectionAt_edge_eq F hF hl rfl rfl rfl HEq.rfl rfl rfl rfl HEq.rfl ef'.edge _ hef'
      (fst_moveEdge ..) ((snd_moveEdge ..).trans
        (hefr'.trans (congrArg (W.σ 0) (val_pointOf ..))).symm)
  have eR : (sectionAt F hF leftSteps).app _ R'.edge = s.app _ Rτ.edge :=
    sectionAt_edge_eq F hF hl rfl rfl rfl HEq.rfl rfl rfl rfl HEq.rfl Rτ.edge _ hRτ hR'
      (hRv'.trans hRτv.symm)
  have eR₁ : (sectionAt F hF rightSteps).app _ R₁'.edge = s.app _ Rτ₁.edge :=
    sectionAt_edge_eq F hF hr rfl rfl rfl HEq.rfl rfl rfl rfl HEq.rfl Rτ₁.edge _ hRτ₁ hR₁'
      (hRv₁'.trans hRτ₁v.symm)
  let T₁ := T.map s
  let T₁' := T'.map s
  let V₁ := V.map s
  refine ⟨(eu.map s).ofEq v₀.symm w₀.symm, (ec.map s).ofEq v₁.symm w₁.symm,
    (eh.map s).ofEq v₀.symm w₁.symm, (Rτ₁.map s).ofEq v₁.symm wy.symm,
    ⟨SSet.Edge.CompStruct.mk T₁.simplex (T₁.d₂.trans em'.symm) T₁.d₀ T₁.d₁⟩,
    ⟨SSet.Edge.CompStruct.mk T₁'.simplex T₁'.d₂ (T₁'.d₀.trans em.symm) T₁'.d₁⟩,
    ⟨SSet.Edge.CompStruct.mk V₁.simplex V₁.d₂ (V₁.d₀.trans eR.symm) V₁.d₁⟩,
    eR₁.symm, fun c d h => ?_, fun c d h => ?_, ?_, ?_⟩
  · have hd : (d : ℕ) < 2 :=
      d.isLt.trans_eq (card_eq_of_full hs (leaves_pairSteps _) w₀).symm
    have key := fibre_eq_of_full hs ((eu.map s).ofEq v₀.symm w₀.symm) v₀ w₀ rfl heu
      (leaves_pairSteps _) (leaves_pairSteps _) id
      (fun a => rfl) ⟨d, hd⟩
    refine key.trans (Finset.ext fun c' => ?_)
    rw [Finset.mem_map_equiv, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
      Finset.mem_singleton, id, Fin.ext_iff, Fin.ext_iff, h]
    rfl
  · have hd : (d : ℕ) < 1 :=
      d.isLt.trans_eq (card_eq_of_full hs (leaves_pairSteps _) w₁).symm
    have key := fibre_eq_of_full hs ((ec.map s).ofEq v₁.symm w₁.symm) v₁ w₁ rfl hec
      (leaves_pairSteps _) (leaves_pairSteps _) id
      (fun a => rfl) ⟨d, hd⟩
    refine key.trans (Finset.ext fun c' => ?_)
    rw [Finset.mem_map_equiv, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
      Finset.mem_singleton, id, Fin.ext_iff, Fin.ext_iff, h]
    rfl
  · exact fun S v => crossing_eq_zero_of_full hs _ v₀ w₀ rfl heu (leaves_pairSteps _)
      (leaves_pairSteps _) id (fun a => rfl) monotone_id S v
  · exact isIso_algHom_of_sectionEdge hs _ v₀ rfl (by
      rw [heur, huβ, val_pointOf])

/-- **The middle step at a unit point is a line in degree zero.**  At the points of both bracketings
over a point of three steps with a comparison `u` of the restrictions to the second operators, if
the moves are tensor products on homology and the first and the last step have homology, the
middle step has homology in degree zero alone, and there at most a line. -/
theorem middle_line_of_threePoints [Algebra ℚ k] (a y : W _⦋0⦌) (ρy : SSet.Edge a y)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation threeSteps).obj
      (partAtLevel _ threeSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _)
        (0 : Fin 1))))
    (ha₀ : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj
      (partAtLevel _ leftSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
    (hy : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj
      (partAtLevel _ leftSteps (i := 2) (l := 2) (j := 2) le_rfl le_rfl (0 : Fin 1))))
    (ha₀' : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation rightSteps).obj
      (partAtLevel _ rightSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
    (hy' : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation rightSteps).obj
      (partAtLevel _ rightSteps (i := 2) (l := 2) (j := 2) le_rfl le_rfl (0 : Fin 1))))
    (hρyβ : β.app _ ρy.edge = (DGAlgebra k).σ 0 (β.app _ a))
    (b : W _⦋0⦌) (hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj
      (partAtLevel _ leftSteps (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) (0 : Fin 1))))
    (ρ : SSet.Edge a b) (hρ : ω.app _ ρ.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation leftSteps).map
        (dropFirst (π := toFinPtd) (σ := leftSteps) (0 : Fin 1) (le_refl (1 : Fin 3)))))
    (hρβ : β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a))
    (t : W _⦋2⦌) (ht : ω.app _ t = ComposableArrows.mk₂
      ((SubOperation.toOperation leftSteps).map
        (dropFirst (π := toFinPtd) (σ := leftSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3))))
      ((SubOperation.toOperation leftSteps).map
        (toLast (π := toFinPtd) (σ := leftSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3)))))
    (ht₂ : W.δ 2 t = ρ.edge) (ht₁ : W.δ 1 t = ρy.edge)
    (b' : W _⦋0⦌) (hb' : ω.app _ b' = ComposableArrows.mk₀
      ((SubOperation.toOperation rightSteps).obj
      (partAtLevel _ rightSteps (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) (0 : Fin 1))))
    (ρ' : SSet.Edge a b') (hρ' : ω.app _ ρ'.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation rightSteps).map
        (dropFirst (π := toFinPtd) (σ := rightSteps) (0 : Fin 1) (le_refl (1 : Fin 3)))))
    (hρβ' : β.app _ ρ'.edge = (DGAlgebra k).σ 0 (β.app _ a))
    (t' : W _⦋2⦌) (ht' : ω.app _ t' = ComposableArrows.mk₂
      ((SubOperation.toOperation rightSteps).map
        (dropFirst (π := toFinPtd) (σ := rightSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3))))
      ((SubOperation.toOperation rightSteps).map
        (toLast (π := toFinPtd) (σ := rightSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3)))))
    (ht₂' : W.δ 2 t' = ρ'.edge) (ht₁' : W.δ 1 t' = ρy.edge)
    (u : SSet.Edge b' b) (hu : ω.app _ u.edge = (nerve _).σ 0 (ω.app _ b'))
    (huβ : β.app _ u.edge = (DGAlgebra k).σ 0 (β.app _ b'))
    (tu : W _⦋2⦌) (htu : ω.app _ tu = (nerve _).σ 0 (ω.app _ (W.δ 1 tu)))
    (htu₂ : W.δ 2 tu = u.edge) (htu₀ : W.δ 0 tu = W.δ 0 t) (htu₁ : W.δ 1 tu = W.δ 0 t')
    (H : IsTensorMove ((moveEdge (σ := leftSteps) (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1)
      (0 : Fin 1) a ha₀).map (sectionAt F hF leftSteps)))
    (H' : IsTensorMove ((moveEdge (σ := rightSteps) (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1)
      (0 : Fin 1) a ha₀').map (sectionAt F hF rightSteps)))
    (Hsmall : ∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (σ := leftSteps) (le_refl 1)
      (Fin.le_last 1) (le_refl 2)
      (0 : Fin 1) b hb).map (sectionAt F hF leftSteps))) i)
    (hA : IsField (vertexTuple ((sectionAt F hF leftSteps).app _
      (pointOf _ a ha₀).point)).alg.zeroHomology)
    (hA' : IsField (vertexTuple ((sectionAt F hF leftSteps).app _
      (pointOf _ b hb).point)).alg.zeroHomology)
    {p₁ p₂ p₃ : Fin (vertexTuple ((sectionAt F hF threeSteps).app _
      (pointOf _ a ha).point)).index.card} (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃)
    (h₁ : ∃ (n : ℤ) (x : ((vertexTuple ((sectionAt F hF threeSteps).app _
      (pointOf _ a ha).point)).obj p₁).homology n), x ≠ 0)
    (h₃ : ∃ (n : ℤ) (x : ((vertexTuple ((sectionAt F hF threeSteps).app _
      (pointOf _ a ha).point)).obj p₃).homology n), x ≠ 0) :
    (∀ q (x : ((vertexTuple ((sectionAt F hF threeSteps).app _
        (pointOf _ a ha).point)).obj p₂).homology q), x ≠ 0 → q = 0) ∧
      ∀ x : ((vertexTuple ((sectionAt F hF threeSteps).app _
        (pointOf _ a ha).point)).obj p₂).homology 0, x ≠ 0 → ∀ z,
        ∃ c : (vertexTuple ((sectionAt F hF threeSteps).app _
          (pointOf _ a ha).point)).alg.zeroHomology, c • x = z := by
  have hpt : (sectionAt F hF leftSteps).app _ (pointOf _ a ha₀).point =
      (sectionAt F hF threeSteps).app _ (pointOf _ a ha).point :=
    sectionAt_point_eq F hF whiskerLeft_bracketings.1 rfl rfl rfl HEq.rfl _ _
      ((val_pointOf ..).trans (val_pointOf ..).symm)
  revert p₁ p₂ p₃
  rw [← hpt]
  intro p₁ p₂ p₃ h₁₂ h₂₃ ⟨n₁, x₁, hx₁⟩ ⟨n₃, x₃, hx₃⟩
  have hs := isCorrespondenceSection_sectionAt F hF leftSteps
  have hs' := isCorrespondenceSection_sectionAt F hF rightSteps
  obtain ⟨eg, eg', eh, R, R', ⟨heg, hegv⟩, ⟨heg', hegv'⟩, ⟨hR, hRv⟩, ⟨hR', hRv'⟩, ⟨U⟩, ⟨U'⟩,
    ⟨V⟩⟩ := exists_topSquare (ω := ω) (σ := leftSteps) (r := (0 : Fin 1)) a b y ha₀ hb hy ρ hρ t
      ht ht₂
      ρy ht₁
  obtain ⟨eg₁, eg₁', eh₁, R₁, R₁', ⟨heg₁, hegv₁⟩, ⟨heg₁', -⟩, ⟨hR₁, hRv₁⟩, ⟨hR₁', hRv₁'⟩, ⟨U₁⟩,
    ⟨U₁'⟩, ⟨V₁⟩⟩ := exists_topSquare (ω := ω) (σ := rightSteps) (r := (0 : Fin 1)) a b' y ha₀' hb'
      hy' ρ'
      hρ' t' ht' ht₂' ρy ht₁'
  obtain ⟨T⟩ := nonempty_compStruct_moveEdge (π := toFinPtd.{u + 1}) (ω := ω) (j := (2 : Fin 3))
    (σ := leftSteps) (le_refl (0 : Fin 3)) (Fin.zero_le 1)
    (0 : Fin 1) a (Fin.le_last 1) (le_refl (2 : Fin 3)) ha₀
  obtain ⟨T₁⟩ := nonempty_compStruct_moveEdge (π := toFinPtd.{u + 1}) (ω := ω) (j := (2 : Fin 3))
    (σ := rightSteps) (le_refl (0 : Fin 3))
    (Fin.zero_le 1) (0 : Fin 1) a (Fin.le_last 1) (le_refl (2 : Fin 3)) ha₀'
  obtain ⟨ea, ec, ed, eh', eR⟩ := sectionAt_bracketings_eq (σ := leftSteps) (σ' := rightSteps)
    (τ := threeSteps) (θ := (SimplexCategory.δ (1 : Fin 3)).toOrderHom) F hF rfl rfl
    whiskerLeft_bracketings.1 whiskerLeft_bracketings.2 HEq.rfl HEq.rfl a y ρy ha₀ hy ha₀' hy'
    R hR hRv R₁ hR₁ hRv₁
  obtain ⟨e, e₂, e₃, R₂, ⟨Wc⟩, ⟨Wc'⟩, ⟨Vu⟩, hR₂, hfe, hfe₂, hce, hse⟩ :=
    exists_comparisonSquare F hF b b' y hb hb' hy hy' u hu huβ tu htu htu₂ R' hR'
      (hRv'.trans htu₀.symm) R₁' hR₁' (hRv₁'.trans htu₁.symm)
  have la : ∀ {i l : Fin 3} (hil : i ≤ l), (partAtLevel toFinPtd.{u + 1} leftSteps (i := i)
      (l := l) (j := 2) hil (Fin.le_last l) (0 : Fin 1)).leaves = Finset.univ :=
    leaves_stepsChain _ _ _ _
  have lb : ∀ {i l : Fin 3} (hil : i ≤ l), (partAtLevel toFinPtd.{u + 1} rightSteps (i := i)
      (l := l) (j := 2) hil (Fin.le_last l) (0 : Fin 1)).leaves = Finset.univ :=
    leaves_stepsChain _ _ _ _
  have hca := card_eq_of_full hs (P := pointOf _ a ha₀) (la (le_refl 0)) rfl
  have hlt : (p₃ : ℕ) < 3 := p₃.isLt.trans_eq hca.symm
  obtain rfl : p₁ = Fin.cast hca (0 : Fin 3) := Fin.ext (show (p₁ : ℕ) = 0 by omega)
  obtain rfl : p₂ = Fin.cast hca (1 : Fin 3) := Fin.ext (show (p₂ : ℕ) = 1 by omega)
  obtain rfl : p₃ = Fin.cast hca (2 : Fin 3) := Fin.ext (show (p₃ : ℕ) = 2 by omega)
  have hf := fibre_eq_of_full hs ((moveEdge (σ := leftSteps) (le_refl 0) (Fin.zero_le 1)
    (Fin.le_last 1) (0 : Fin 1)
    a ha₀).map (sectionAt F hF leftSteps)) rfl rfl rfl (fst_moveEdge ..) (la _) (la _) joinFirst
    (fun _ => rfl)
  have hf₁ := fibre_eq_of_full hs' ((moveEdge (σ := rightSteps) (le_refl 0) (Fin.zero_le 1)
    (Fin.le_last 1)
    (0 : Fin 1) a ha₀').map (sectionAt F hF rightSteps)) rfl rfl rfl (fst_moveEdge ..) (lb _) (lb _)
    joinLast (fun _ => rfl)
  have he := fibre_eq_of_full hs (eg.map (sectionAt F hF leftSteps)) rfl rfl rfl heg (la _) (la _)
    id (fun _ => rfl)
  have he' := fibre_eq_of_full hs (eg'.map (sectionAt F hF leftSteps)) rfl rfl rfl heg' (la _)
    (la _)
    id (fun _ => rfl)
  have he₁ := fibre_eq_of_full hs' (eg₁.map (sectionAt F hF rightSteps)) rfl rfl rfl heg₁ (lb _)
    (lb _) id (fun _ => rfl)
  have he₁' := fibre_eq_of_full hs' (eg₁'.map (sectionAt F hF rightSteps)) rfl rfl rfl heg₁' (lb _)
    (lb _) id (fun _ => rfl)
  have hfs := fibre_eq_of_full hs ((moveEdge (σ := leftSteps) (le_refl 1) (Fin.le_last 1)
    (le_refl 2) (0 : Fin 1)
    b hb).map (sectionAt F hF leftSteps)) rfl rfl rfl (fst_moveEdge ..) (la _) (la _) (all 2)
    (fun _ => rfl)
  have hfR := fibre_eq_of_full hs (R.map (sectionAt F hF leftSteps)) rfl rfl rfl hR (la _) (la _)
    id (fun _ => rfl)
  have hfR' := fibre_eq_of_full hs (R'.map (sectionAt F hF leftSteps)) rfl rfl rfl hR' (la _) (la _)
    id (fun _ => rfl)
  have hfR₁ := fibre_eq_of_full hs' (R₁.map (sectionAt F hF rightSteps)) rfl rfl rfl hR₁ (lb _)
    (lb _) id (fun _ => rfl)
  have hfR₁' := fibre_eq_of_full hs' (R₁'.map (sectionAt F hF rightSteps)) rfl rfl rfl hR₁' (lb _)
    (lb _) id (fun _ => rfl)
  have pair : ∀ {n m : ℕ} (h : n = m) {S : Finset (Fin n)} {i j : Fin n}, S = {i, j} →
      S.map (finCongr h).toEmbedding = {Fin.cast h i, Fin.cast h j} := by
    rintro n _ rfl S i j rfl
    simp
  have single : ∀ {n m : ℕ} (h : n = m) {S : Finset (Fin n)} {i : Fin n}, S = {i} →
      S.map (finCongr h).toEmbedding = {Fin.cast h i} := by
    rintro n _ rfl S i rfl
    simp
  have e₁₂ : ({c | joinFirst c = 0} : Finset (Fin 3)) = {0, 1} := by decide
  have e₃' : ({c | joinFirst c = 1} : Finset (Fin 3)) = {2} := by decide
  have e₁ : ({c | joinLast c = 0} : Finset (Fin 3)) = {0} := by decide
  have e₂₃ : ({c | joinLast c = 1} : Finset (Fin 3)) = {1, 2} := by decide
  have e₀ : ({c | all 2 c = 0} : Finset (Fin 2)) = {0, 1} := by decide
  have i₀ : ({c | id c = 0} : Finset (Fin 2)) = {0} := by decide
  have i₁ : ({c | id c = 1} : Finset (Fin 2)) = {1} := by decide
  have j₀ : ({c | id c = 0} : Finset (Fin 1)) = {0} := by decide
  have hf₁₂ := (hf (0 : Fin 2)).trans (pair _ e₁₂)
  have hf₃ := (hf (1 : Fin 2)).trans (single _ e₃')
  have hf₂₃ := (hf₁ (1 : Fin 2)).trans (pair _ e₂₃)
  have hval : ∀ {n m m' : ℕ} (i : Fin n) (h : n = m) (h' : n = m'),
      (Fin.cast h i : ℕ) = Fin.cast h' i := fun _ _ _ => rfl
  have hβ : ∀ {z : W _⦋1⦌}, β.app _ z = (DGAlgebra k).σ 0 (β.app _ a) →
      ∀ {x : SubOperation toFinPtd.{u + 1} leftSteps} (hx : ω.app _ a =
        ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj x)) {c},
      (pullback.snd (nerveMap (SubOperation.toOperation leftSteps)) ω).app _ c = z →
      β.app _ ((pullback.snd (nerveMap (SubOperation.toOperation leftSteps)) ω).app _ c) =
        (DGAlgebra k).σ 0 (β.app _ (pointOf x a hx).val) := fun hz _ hx _ hc =>
    (congrArg (β.app _) hc).trans (hz.trans (congrArg _ (congrArg _ (val_pointOf _ a hx).symm)))
  have he₀ := (he (0 : Fin 2)).trans (single _ i₀)
  have he₁₁ := (he (1 : Fin 2)).trans (single _ i₁)
  have he₀' := (he' (0 : Fin 1)).trans (single _ j₀)
  have hR₀ := (hfR (0 : Fin 1)).trans (single _ j₀)
  have hq₁₂ := bijective_unaryClass_of_isQuasiIsoAt (levelEdgeMap
    (eg.map (sectionAt F hF leftSteps)))
    he₀ (isQuasiIsoAt_of_levelEdge hs heg rfl (hβ hρβ _ hegv) he₀)
  have hq₃ := bijective_unaryClass_of_isQuasiIsoAt (levelEdgeMap
    (eg.map (sectionAt F hF leftSteps)))
    he₁₁ (isQuasiIsoAt_of_levelEdge hs heg rfl (hβ hρβ _ hegv) he₁₁)
  have hqj := bijective_unaryClass_of_isQuasiIsoAt (levelEdgeMap
    (eg'.map (sectionAt F hF leftSteps)))
    he₀' (isQuasiIsoAt_of_levelEdge hs heg' rfl (hβ hρβ _ hegv') he₀')
  have hqR := bijective_unaryClass_of_isQuasiIsoAt (levelEdgeMap (R.map (sectionAt F hF leftSteps)))
    hR₀ (isQuasiIsoAt_of_levelEdge hs hR rfl (hβ hρyβ _ hRv) hR₀)
  have hne := H.unaryClass_ne_zero hf₃ hx₃
  have hqj' := fun n => (hqj n).surjective
  have hqR' := fun n => (hqR n).injective
  -- Elaborated without the expected type: unifying the two under metavariables unfolds sections.
  have key := middle_line_of_isoSquares (n₁ := n₁) (x₁ := x₁) (n₃ := n₃) (x₃ := x₃) (T.map _)
    (U.map _) (U'.map _) (V.map _) (T₁.map _) (U₁.map _)
    (U₁'.map _) (V₁.map _) ea ec ed eh' eR Wc Wc' Vu hR₂
    (q₁ := Fin.cast (card_eq_of_full hs' (lb _) rfl) (0 : Fin 3))
    (q₂ := Fin.cast (card_eq_of_full hs' (lb _) rfl) (1 : Fin 3))
    (q₃ := Fin.cast (card_eq_of_full hs' (lb _) rfl) (2 : Fin 3))
    h₁₂.ne (h₁₂.trans h₂₃).ne h₂₃.ne (hval _ _ _) (hval _ _ _) (hval _ _ _)
    (k₁₂ := Fin.cast (card_eq_of_full hs (la _) rfl) (0 : Fin 2))
    (k₃ := Fin.cast (card_eq_of_full hs (la _) rfl) (1 : Fin 2)) (Fin.ne_of_val_ne Nat.zero_ne_one)
    (hval _ _ _)
    hf₁₂ hf₃
    he₀ he₁₁
    ((hfs (0 : Fin 1)).trans (pair _ e₀))
    he₀' hR₀
    ((hfR' (0 : Fin 1)).trans (single _ j₀))
    ((hf₁ (0 : Fin 2)).trans (single _ e₁)) hf₂₃
    ((he₁ (0 : Fin 2)).trans (single _ i₀))
    ((he₁ (1 : Fin 2)).trans (single _ i₁))
    ((he₁' (0 : Fin 1)).trans (single _ j₀))
    ((hfR₁ (0 : Fin 1)).trans (single _ j₀))
    ((hfR₁' (0 : Fin 1)).trans (single _ j₀))
    (hfe _ _ (hval _ _ _)) (hfe _ _ (hval _ _ _)) (hfe₂ _ _ (hval _ _ _))
    (crossing_eq_zero_of_full hs _ rfl rfl rfl (fst_moveEdge ..) (la _) (la _) joinFirst
      (fun _ => rfl) joinFirst.monotone)
    (crossing_eq_zero_of_full hs _ rfl rfl rfl (fst_moveEdge ..) (la _) (la _) (all 2)
      (fun _ => rfl) (all 2).monotone)
    (crossing_eq_zero_of_full hs _ rfl rfl rfl heg (la _) (la _) id (fun _ => rfl) monotone_id)
    (crossing_eq_zero_of_full hs' _ rfl rfl rfl (fst_moveEdge ..) (lb _) (lb _) joinLast
      (fun _ => rfl) joinLast.monotone)
    (crossing_eq_zero_of_full hs' _ rfl rfl rfl (fst_moveEdge ..) (lb _) (lb _) (all 2)
      (fun _ => rfl) (all 2).monotone)
    (crossing_eq_zero_of_full hs' _ rfl rfl rfl heg₁ (lb _) (lb _) id (fun _ => rfl) monotone_id)
    (crossing_eq_zero_of_full hs' _ rfl rfl rfl (fst_moveEdge ..) (lb _) (lb _) (all 2)
      (fun _ => rfl) (all 2).monotone)
    hce
    (by with_reducible exact hq₁₂) (by with_reducible exact hq₃) (by with_reducible exact hqj')
      (by with_reducible exact hqR')
    (isIso_algHom_of_sectionEdge hs' _ rfl rfl
      ((congrArg (β.app _) (snd_moveEdge ..)).trans ((SSet.σ_naturality_apply β 0 a).trans
        (congrArg _ (congrArg _ (val_pointOf ..).symm)))))
    (isIso_algHom_of_sectionEdge hs' _ rfl rfl ((congrArg (β.app _) hegv₁).trans
      (hρβ'.trans (congrArg _ (congrArg _ (val_pointOf ..).symm)))))
    hse
    (H.tensor _ ((congrArg Finset.card hf₁₂).trans
      (Finset.card_pair (Fin.ne_of_val_ne Nat.zero_ne_one))))
    (H'.tensor _ ((congrArg Finset.card hf₂₃).trans
      (Finset.card_pair (Fin.ne_of_val_ne (Nat.ne_of_lt one_lt_two)))))
    (Hsmall _) hA hA' hx₁
    (by with_reducible exact hne)
  with_reducible exact key

end LanglandsTheory.UnitAssociative

end
