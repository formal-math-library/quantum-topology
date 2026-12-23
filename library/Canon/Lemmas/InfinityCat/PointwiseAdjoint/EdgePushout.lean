import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialTriples
import Canon.Lemmas.InfinityCat.Stable.ConeConverse
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.Quasicategory.CurryEvaluation
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.HomSpaceKanComplex

/-!
# Pushout squares from initial triples at the two ends of an edge

Let `z : Z ⟶ K` be a left fibration over a quasicategory, `σ` an edge of `K` from `y` to `y'`, and
suppose that the triples at `y` and at `y'` have strongly initial vertices `(α, w)` and `(α', w')`.
Then `(α, w)` is strongly initial among the triples of the edge (`InitialTriples`), and
an edge to `(α', w')` is a square in `K` on the span `σ, α`.  This square is a pushout:
a cocone on the span lifts to `Z` along the side out of `w`, and then it is a family of triples at
`y'`.  Left fibrations preserve pushout squares, since squares lift from their spans.

## Main results

* `InfinityCat.isPushoutSquare_comp_leftFibration`: left fibrations preserve pushout squares.
* `InfinityCat.isPushoutSquare_of_initial_triples`: the square of an edge of triples is a pushout.
* `InfinityCat.isPushoutSquare_toHomotopy_of_initial_triples`: the same in the base of a left
  fibration.
* `InfinityCat.exists_edge_over_interval`: the edge of triples exists.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed Limits SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

variable {K S Z : SSet.{u}}

/-- The minimum with the time contracts the interval onto its start. -/
theorem ι₁_minMap : ι₁ ≫ (minMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1]) = 𝟙 _ := by
  ext d a
  exact SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.le_last _)

/-- At time `0` the minimum with the time is the start. -/
theorem ι₀_minMap : ι₀ ≫ (minMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1]) =
    SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext d a
  exact SSet.stdSimplex.ext _ _ fun l => min_eq_right (Fin.zero_le _)

/-- The minimum with the time keeps the start. -/
theorem whiskerRight_const_minMap {M : SSet.{u}} :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : M ⟶ Δ[1]) ▷ Δ[1] ≫ minMap =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext d a
  exact SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.zero_le _)

/-- The start of the interval is left anodyne. -/
theorem leftAnodyne_start : leftAnodyne
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    stdSimplex.isTerminalObj₀.mono_from _
  refine leftAnodyne_of_deformation _ (stdSimplex.isTerminalObj₀.from _) minMap (fst _ _) ?_
    ι₁_minMap ?_
  · rw [ι₀_minMap, comp_const]
  · rw [comp_const, whiskerRight_const_minMap]

/-- The span is left anodyne in the square. -/
theorem leftAnodyne_squareSpan : leftAnodyne (squareSpan.ι : (squareSpan : SSet.{u}) ⟶ _) := by
  let H : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ minMap) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ minMap)
  refine leftAnodyne_of_deformation _
    (SSet.const (X := (Δ[1] : SSet.{u}) ⊗ Δ[1])
      (⟨unitSquareVertex 0 0, Or.inl fun _ => rfl⟩ : (squareSpan : SSet.{u}) _⦋0⦌)) H
    (Subcomplex.lift (squareSpan.ι ▷ Δ[1] ≫ H) ?_) ?_ ?_ (Subcomplex.lift_ι _ _)
  · rintro d _ ⟨⟨⟨b, hb⟩, t⟩, rfl⟩
    exact hb.imp (fun h l => (congrArg (min · _) (h l)).trans (min_eq_left (Fin.zero_le _)))
      fun h l => (congrArg (min · _) (h l)).trans (min_eq_left (Fin.zero_le _))
  · ext d a <;> exact SSet.stdSimplex.ext _ _ fun l => min_eq_right (Fin.zero_le _)
  · ext d a <;> exact SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.le_last _)

/-- **Left fibrations preserve pushout squares.** -/
theorem isPushoutSquare_comp_leftFibration [Quasicategory K] [Quasicategory S] {v : K ⟶ S}
    (hv : leftFibrations v) (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K)
    (hz : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ v))
      ((unitSquareTriangle 1 0).map (z ≫ v)) := by
  refine isPushoutSquare_of_fillers (z ≫ v) fun n f hf₂ hf₀ => ?_
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let j : (Δ[0] : SSet.{u}) ⟶ (D : SSet.{u}) := SSet.const (boundaryVertex n 0)
  have : Mono j := stdSimplex.isTerminalObj₀.mono_from _
  let f₁ := Subcomplex.unionProd.ι₁ squareSpan D ≫ f
  have hf₁₂ : squareSpan.ι ▷ (D : SSet.{u}) ≫ f₁ = fst _ _ ≫ squareSpan.ι ≫ z ≫ v := by
    refine ((Subcomplex.unionProd.isPushout squareSpan D).toCommSq.w =≫ f).trans ?_
    rw [Category.assoc, hf₂, whiskerLeft_fst_assoc]
  obtain ⟨L, hL, hLu, hLv⟩ := hv.exists_lift_pushoutProduct squareSpan.ι j
    (leftAnodyne_pushoutObjObjι' _ leftAnodyne_squareSpan) f₁ (fst _ _ ≫ squareSpan.ι ≫ z)
    (fst _ _ ≫ z) (by rw [hf₁₂]; simp only [Category.assoc]) (by
      ext d ⟨b, o⟩
      exact (congrArg (fun φ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ S => φ.app d b) hf₀).symm)
    (by rw [whiskerRight_fst_assoc, whiskerLeft_fst_assoc])
  obtain ⟨f', hf'₁, hf'₂⟩ : ∃ f' : (squareSpan.unionProd D : SSet.{u}) ⟶ K,
      Subcomplex.unionProd.ι₁ squareSpan D ≫ f' = L ∧
        Subcomplex.unionProd.ι₂ squareSpan D ≫ f' = fst _ _ ≫ squareSpan.ι ≫ z := by
    have sq := Subcomplex.unionProd.isPushout squareSpan D
    exact ⟨sq.desc L (fst _ _ ≫ squareSpan.ι ≫ z) (by rw [hLu, whiskerLeft_fst_assoc]),
      sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩
  obtain ⟨F, hF⟩ := (isInitialExtension_iff_unionProd.1
    ((isPushoutSquare_iff_isInitialExtension z).1 hz)) n f' (by
      rw [hf'₁]
      ext d b
      exact congrArg (fun φ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[0] ⟶ K =>
        φ.app d (b, stdSimplex.objMk (OrderHom.const _ 0))) hLv)
  refine ⟨F ≫ v, (Subcomplex.unionProd.isPushout squareSpan D).hom_ext ?_ ?_⟩
  · rw [← Category.assoc (Subfunctor.ι _), hF, ← Category.assoc, hf'₁, hL]
  · rw [← Category.assoc (Subfunctor.ι _), hF, ← Category.assoc, hf'₂, hf₂]
    simp only [Category.assoc]

variable {z : Z ⟶ K} {y : (Δ[0] : SSet.{u}) ⟶ K} {σ : (Δ[1] : SSet.{u}) ⟶ K}

/-- Two maps to the interval with the same vertices are equal. -/
theorem hom_ext_interval {M : SSet.{u}} {f g : M ⟶ Δ[1]}
    (h : ∀ x : M _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  ext d a
  induction d using Opposite.rec with | _ d =>
  induction d using SimplexCategory.rec with | _ m =>
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  have e := congrArg (fun b : (Δ[1] : SSet.{u}) _⦋0⦌ => b 0)
    (((NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ ⦋m⦌ l).op a).symm.trans
      (h _)).trans (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ ⦋m⦌ l).op a))
  exact e

/-- **An edge of triples from the initial one at the start to the initial one at the end is a
pushout square.** -/
theorem isPushoutSquare_of_initial_triples [Quasicategory K] (hz : leftFibrations z)
    {y' : (Δ[0] : SSet.{u}) ⟶ K}
    (hy' : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ σ = y')
    {x₀ : (arrowTriples σ z) _⦋0⦌} (hx₀ : IsStronglyInitial x₀)
    {c' : (arrowTriples y' z) _⦋0⦌} (hc' : IsStronglyInitial c')
    (e : Δ[1] ⟶ arrowTriples σ z) (he₀ : e.app _ (stdSimplex.obj₀Equiv.symm 0) = x₀)
    (he₁ : e.app _ (stdSimplex.obj₀Equiv.symm 1) = (arrowTriplesMap _ hy' z).app _ c')
    (hept : e ≫ triplePoint σ z = 𝟙 _) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (uncurry (e ≫ tripleArrow σ z)))
      ((unitSquareTriangle 1 0).map (uncurry (e ≫ tripleArrow σ z))) := by
  let zq := uncurry (e ≫ tripleArrow σ z)
  let ua := uncurry (tripleArrow σ z)
  have hzq : ∀ d (s r : (Δ[1] : SSet.{u}).obj d), zq.app d (s, r) = ua.app d (s, e.app d r) :=
    fun d s r => congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K => φ.app d (s, r))
      (uncurry_natural_left e (tripleArrow σ z))
  have hua : ∀ (k : (Δ[1] : SSet.{u}) _⦋0⦌),
      tripleArrow σ z ≫ evalAt K k = lift (SSet.const k) (𝟙 _) ≫ ua := fun k => by
    conv_lhs => rw [← curry_uncurry (tripleArrow σ z), curry_comp_evalAt]
  have hsrc : ∀ d x, ua.app d ((SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      arrowTriples σ z ⟶ Δ[1]).app d x, x) = σ.app d ((triplePoint σ z).app d x) := fun d x =>
    (congrArg (fun φ : arrowTriples σ z ⟶ K => φ.app d x)
      ((triplePoint_comp σ z).trans (hua _))).symm
  refine isPushoutSquare_of_fillers zq fun n f hf₂ hf₀ => ?_
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let f₁ := Subcomplex.unionProd.ι₁ squareSpan D ≫ f
  have hf₁₂ : ∀ d (b : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d) (hb : b ∈ squareSpan.obj d)
      (t : (D : SSet.{u}).obj d), f₁.app d (b, t) = zq.app d b := fun d b hb t => by
    refine (congrArg (fun φ : (squareSpan : SSet.{u}) ⊗ (D : SSet.{u}) ⟶ K =>
      φ.app d (⟨b, hb⟩, t)) ((Subcomplex.unionProd.isPushout squareSpan D).toCommSq.w =≫ f)).trans
        ?_
    exact congrArg (fun φ : (squareSpan : SSet.{u}) ⊗ Δ[n + 1] ⟶ K =>
      φ.app d (⟨b, hb⟩, t.1)) hf₂
  let p : (D : SSet.{u}) _⦋0⦌ := boundaryVertex n 0
  have hf₁₀ : ∀ d b, f₁.app d (b, (D : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op p) =
      zq.app d b := fun d b =>
    congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K => φ.app d b) hf₀
  -- the family of arrows and its lift to `Z` along the side out of the first end
  let G : (Δ[1] : SSet.{u}) ⊗ (Δ[1] ⊗ (D : SSet.{u})) ⟶ K := (α_ _ _ _).inv ≫ f₁
  have hG : ∀ (k : (Δ[1] : SSet.{u}) _⦋0⦌) d (x : (Δ[1] ⊗ (D : SSet.{u}) : SSet.{u}).obj d),
      (curry G ≫ evalAt K k).app d x =
        f₁.app d (((SSet.const k : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app d
          (stdSimplex.objMk (OrderHom.const _ 0)), x.1), x.2) := fun k d x => by
    rw [curry_comp_evalAt]
    rfl
  have htgt : ∀ d r, zq.app d ((SSet.const (stdSimplex.obj₀Equiv.symm 1) :
      (Δ[1] : SSet.{u}) ⟶ Δ[1]).app d r, r) = z.app d ((tripleEnd σ z).app d (e.app d r)) :=
    fun d r => ((congrArg (fun φ : arrowTriples σ z ⟶ K => φ.app d (e.app d r))
      ((tripleArrow_comp σ z).symm.trans (hua (stdSimplex.obj₀Equiv.symm 1)))).trans
        (hzq d _ r).symm).symm
  let i₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let j : (Δ[0] : SSet.{u}) ⟶ (D : SSet.{u}) := SSet.const p
  have : Mono j := stdSimplex.isTerminalObj₀.mono_from _
  obtain ⟨w, hw, hw₀, hwp⟩ := hz.exists_lift_pushoutProduct i₀ j
    (leftAnodyne_pushoutObjObjι' _ leftAnodyne_start) (curry G ≫ target K)
    (SSet.const ((tripleEnd σ z).app _ (e.app _ (stdSimplex.obj₀Equiv.symm 0))))
    (fst _ _ ≫ e ≫ tripleEnd σ z)
    (by
      ext d ⟨o, t⟩
      refine Eq.trans ?_ ((hf₁₂ d (_, i₀.app d o) (Or.inr fun _ => rfl) t).symm.trans
        (hG _ d (i₀.app d o, t)).symm)
      refine Eq.trans ?_ (htgt d (i₀.app d o)).symm
      exact congrArg (z.app d) ((NatTrans.naturality_apply (e ≫ tripleEnd σ z) _ _).symm))
    (by
      ext d ⟨r, o⟩
      refine Eq.trans ?_ ((hf₁₀ d (_, r)).symm.trans (hG _ d (r, j.app d o)).symm)
      exact (htgt d r).symm)
    (by
      ext d ⟨o, o'⟩
      exact NatTrans.naturality_apply (e ≫ tripleEnd σ z) _ _)
  -- the triples of the edge over the boundary
  let a := triplesLift σ z (fst Δ[1] (D : SSet.{u})) (curry G) w (by
      ext d ⟨r, t⟩
      refine Eq.trans ?_ ((hf₁₂ d (_, r) (Or.inl fun _ => rfl) t).symm.trans (hG _ d (r, t)).symm)
      refine ((hzq d _ r).trans ((hsrc d (e.app d r)).trans ?_)).symm
      exact congrArg (σ.app d) (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ Δ[1] => φ.app d r) hept))
    hw.symm
  have hae : ∀ d (r : (Δ[1] : SSet.{u}).obj d) (t : (D : SSet.{u}).obj d),
      ((∀ l, stdSimplex.asOrderHom r l = 0) ∨
        t = (D : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op p) →
      a.app d (r, t) = e.app d r := by
    intro d r t hrt
    have key : ∀ {M : SSet.{u}} (m : M ⟶ Δ[1] ⊗ (D : SSet.{u})),
        (∀ d s x, G.app d (s, m.app d x) = zq.app d (s, (m.app d x).1)) →
        m ≫ w = m ≫ fst _ _ ≫ e ≫ tripleEnd σ z → m ≫ a = m ≫ fst _ _ ≫ e := by
      intro M m hm hmw
      refine triples_ext ?_ (uncurry_injective ?_) ?_
      · simp only [Category.assoc, a, triplesLift_point, hept, Category.comp_id]
      · simp only [Category.assoc, a, triplesLift_arrow, uncurry_natural_left, uncurry_curry]
        ext d ⟨s, x⟩
        exact (hm d s x).trans (hzq d s _)
      · simpa only [Category.assoc, a, triplesLift_end] using hmw
    rcases hrt with hr | rfl
    · have := congrArg (fun φ : (Δ[0] : SSet.{u}) ⊗ (D : SSet.{u}) ⟶ arrowTriples σ z =>
        φ.app d (stdSimplex.objMk (OrderHom.const _ 0), t)) (key (i₀ ▷ (D : SSet.{u}))
        (fun d s x => hf₁₂ d (s, _) (Or.inr fun _ => rfl) x.2) (hw₀.trans (by
          ext d ⟨o, t⟩
          exact (NatTrans.naturality_apply (e ≫ tripleEnd σ z) _ _).symm)))
      obtain rfl : r = i₀.app d (stdSimplex.objMk (OrderHom.const _ 0)) :=
        SSet.stdSimplex.ext _ _ fun l => hr l
      exact this
    · exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ arrowTriples σ z =>
        φ.app d (r, stdSimplex.objMk (OrderHom.const _ 0))) (key (_ ◁ j)
        (fun d s x => hf₁₀ d (s, x.1)) (hwp.trans (whiskerLeft_fst_assoc _ _ _).symm))
  -- the far end extends by initiality
  let i₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  have : Mono i₁ := stdSimplex.isTerminalObj₀.mono_from _
  let I₁ := arrowTriplesMap i₁ hy' z
  have : Mono I₁ := mono_arrowTriplesMap _ hy' z
  let a₁ := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (D : SSet.{u})) ≫ a
  let a₁' := triplesLift y' z (stdSimplex.isTerminalObj₀.from _) (a₁ ≫ tripleArrow σ z)
    (a₁ ≫ tripleEnd σ z) (by
      have hp : a₁ ≫ triplePoint σ z = stdSimplex.isTerminalObj₀.from _ ≫ i₁ := by
        simp only [a₁, a, Category.assoc, triplesLift_point, lift_fst, i₁, comp_const]
      rw [← hy', ← Category.assoc, ← hp]
      exact (Category.assoc _ _ _).trans
        ((congrArg (a₁ ≫ ·) (triplePoint_comp σ z)).trans (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans
      ((congrArg (a₁ ≫ ·) (tripleArrow_comp σ z)).trans (Category.assoc _ _ _).symm))
  have ha₁ : a₁' ≫ I₁ = a₁ := by
    refine triples_ext ?_ ?_ ?_
    · simp only [Category.assoc, I₁, arrowTriplesMap_point, a₁', i₁,
        comp_const, a₁, a, triplesLift_point, lift_fst]
    · simp only [Category.assoc, I₁, arrowTriplesMap_arrow, a₁', triplesLift_arrow]
    · simp only [Category.assoc, I₁, arrowTriplesMap_end, a₁', triplesLift_end]
  obtain ⟨τ, hτ⟩ := hc' n a₁' (by
    apply (mono_iff_injective (I₁.app (op ⦋0⦌))).1 inferInstance
    refine (congrArg (fun φ : (D : SSet.{u}) ⟶ _ => φ.app _ p) ha₁).trans ?_
    refine (hae _ _ p (Or.inr ?_)).trans he₁
    exact Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => rfl))
  -- fill the prism from the initial triple of the edge
  let B : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  obtain ⟨fA, hfA₁, hfA₂⟩ : ∃ fA : (B.unionProd D : SSet.{u}) ⟶ arrowTriples σ z,
      Subcomplex.unionProd.ι₁ B D ≫ fA = a ∧ Subcomplex.unionProd.ι₂ B D ≫ fA =
        HigherCat.boundaryOneTensorDesc (SSet.const x₀) (τ ≫ I₁) := by
    have sq := Subcomplex.unionProd.isPushout B D
    refine ⟨sq.desc a _ ?_, sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    obtain ⟨⟨r, hr⟩, t⟩ := x
    obtain ⟨k, hk⟩ := SSet.HomSpaceKan.exists_boundary_eq ⟨r, hr⟩
    change a.app d (r, t) = if stdSimplex.asOrderHom r 0 = 0 then
      (SSet.const x₀ : Δ[n + 1] ⟶ _).app d t.1 else (τ ≫ I₁).app d t.1
    obtain rfl | rfl : k = 0 ∨ k = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) k
    · rw [if_pos (hk 0), hae d r t (Or.inl hk)]
      obtain rfl := SSet.HomSpaceKan.eq_const_app (W := (Δ[0] : SSet.{u})) r 0 hk
        (stdSimplex.objMk (OrderHom.const _ 0))
      exact (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ _ => φ.app d _)
        ((const_comp _ e).trans (congrArg SSet.const he₀))).trans rfl
    · rw [if_neg (by rw [hk 0]; decide), SSet.HomSpaceKan.eq_const_app
        (W := (D : SSet.{u})) r 1 hk t]
      exact (congrArg (fun φ : (D : SSet.{u}) ⟶ _ => φ.app d t)
        ((ha₁.symm.trans (congrArg (· ≫ I₁) hτ.symm)).trans (Category.assoc _ _ _))).trans rfl
  have hAmem : ∀ x : ((Δ[1] : SSet.{u}) ⊗ Δ[n + 1]) _⦋0⦌, x ∈ (B.unionProd D).obj (op ⦋0⦌) :=
    fun x => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [D, boundary_obj_eq_univ]))
  obtain ⟨Gm, hGm⟩ := hx₀.exists_extension
    (B.unionProd D) hAmem fA fun m b _ hb => by
      have hr : ∀ l : Fin 1, stdSimplex.asOrderHom
          (((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op) b.1) l = 0 := by
        intro l
        rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) (stdSimplex.asOrderHom b.1 0) with h | h
        · exact h
        · refine absurd ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)) hb
          intro hu
          obtain ⟨i, hi⟩ := hu 0
          exact absurd ((h.symm.le.trans
            ((stdSimplex.asOrderHom b.1).monotone (Fin.zero_le i))).trans
            hi.le) (by decide)
      have hmem : ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op) b.1 ∈
          B.obj (op ⦋0⦌) := by simp [B, boundary_obj_eq_univ]
      refine (congrArg (fun φ : (B : SSet.{u}) ⊗ Δ[n + 1] ⟶ _ => φ.app _ (⟨_, hmem⟩,
        (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.2)) hfA₂).trans ?_
      exact (if_pos (hr 0)).trans (SSet.const_app_vertex x₀ _)
  have hGm₁ : (Δ[1] : SSet.{u}) ◁ D.ι ≫ Gm = a := by
    rw [← Subcomplex.unionProd.ι₁_ι B D, Category.assoc, hGm, hfA₁]
  have hGm₀ : ∀ d (r : (Δ[1] : SSet.{u}).obj d) (t : (Δ[n + 1] : SSet.{u}).obj d),
      (∀ l, stdSimplex.asOrderHom r l = 0) → Gm.app d (r, t) = e.app d r := by
    intro d r t hr
    have hmem : r ∈ B.obj d := fun hu => by
      obtain ⟨i, hi⟩ := hu 1
      exact absurd ((hr i).symm.trans hi) (by decide)
    have h₂ : B.ι ▷ Δ[n + 1] ≫ Gm = HigherCat.boundaryOneTensorDesc (SSet.const x₀) (τ ≫ I₁) := by
      rw [← Subcomplex.unionProd.ι₂_ι B D, Category.assoc, hGm, hfA₂]
    refine ((congrArg (fun φ : (B : SSet.{u}) ⊗ Δ[n + 1] ⟶ _ => φ.app d (⟨r, hmem⟩, t))
      h₂).trans (if_pos (hr 0))).trans ?_
    obtain rfl := SSet.HomSpaceKan.eq_const_app (W := (Δ[0] : SSet.{u})) r 0 hr
      (stdSimplex.objMk (OrderHom.const _ 0))
    exact ((congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ _ => φ.app d _)
      ((const_comp _ e).trans (congrArg SSet.const he₀))).trans rfl).symm
  have hGmpt : Gm ≫ triplePoint σ z = fst _ _ := hom_ext_interval fun x => by
    obtain ⟨x₁, x₂⟩ := x
    exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ (D : SSet.{u}) ⟶ Δ[1] =>
      φ.app _ (x₁, ⟨x₂, by simp [D, boundary_obj_eq_univ]⟩))
      ((congrArg (· ≫ triplePoint σ z) hGm₁).trans (triplesLift_point _ _ _ _ _ _ _))
  refine ⟨(α_ _ _ _).hom ≫ uncurry (Gm ≫ tripleArrow σ z),
    (Subcomplex.unionProd.isPushout squareSpan D).hom_ext ?_ ?_⟩
  · rw [Subcomplex.unionProd.ι₁_ι_assoc, associator_naturality_right_assoc,
      ← uncurry_natural_left, ← Category.assoc, hGm₁, triplesLift_arrow, uncurry_curry,
      Iso.hom_inv_id_assoc]
  · rw [Subcomplex.unionProd.ι₂_ι_assoc, hf₂, uncurry_natural_left]
    ext d ⟨⟨⟨s, r⟩, hb⟩, t⟩
    change ua.app d (s, Gm.app d (r, t)) = zq.app d (s, r)
    rcases hb with hs | hr
    · have hpt : (triplePoint σ z).app d (Gm.app d (r, t)) = (triplePoint σ z).app d (e.app d r) :=
        (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[n + 1] ⟶ Δ[1] => φ.app d (r, t)) hGmpt).trans
          (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ Δ[1] => φ.app d r) hept).symm
      obtain rfl := SSet.HomSpaceKan.eq_const_app (W := arrowTriples σ z) s 0 hs (Gm.app d (r, t))
      refine (hsrc d _).trans ((congrArg (σ.app d) hpt).trans ((hsrc d _).symm.trans ?_))
      rw [hzq]
      rfl
    · rw [hGm₀ d r t hr, hzq]

/-- **Initial triples at the ends of an edge give a pushout square in the base.** -/
theorem isPushoutSquare_toHomotopy_of_initial_triples [Quasicategory K] [Quasicategory S]
    {v : K ⟶ S} (hv : leftFibrations v) (hz : leftFibrations z) {y' : (Δ[0] : SSet.{u}) ⟶ K}
    (hy' : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ σ = y')
    {x₀ : (arrowTriples σ z) _⦋0⦌} (hx₀ : IsStronglyInitial x₀)
    {c' : (arrowTriples y' z) _⦋0⦌} (hc' : IsStronglyInitial c')
    (e : Δ[1] ⟶ arrowTriples σ z) (he₀ : e.app _ (stdSimplex.obj₀Equiv.symm 0) = x₀)
    (he₁ : e.app _ (stdSimplex.obj₀Equiv.symm 1) = (arrowTriplesMap _ hy' z).app _ c')
    (hept : e ≫ triplePoint σ z = 𝟙 _) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (e ▷ Δ[1] ≫ toHomotopy (tripleArrow σ z) ≫ v))
      ((unitSquareTriangle 1 0).map (e ▷ Δ[1] ≫ toHomotopy (tripleArrow σ z) ≫ v)) := by
  rw [show e ▷ Δ[1] ≫ toHomotopy (tripleArrow σ z) ≫ v =
      ((β_ _ _).hom ≫ uncurry (e ≫ tripleArrow σ z)) ≫ v by
    rw [← Category.assoc, ← toHomotopy_comp, toHomotopy]]
  exact isPushoutSquare_comp_leftFibration hv _ (isPushoutSquare_transposition _
    (isPushoutSquare_of_initial_triples hz hy' hx₀ hc' e he₀ he₁ hept))

/-- An edge of triples from one over the start to one over the end lies over the edge. -/
theorem exists_edge_over_interval [Quasicategory K] (hz : leftFibrations z)
    {y' : (Δ[0] : SSet.{u}) ⟶ K}
    (hy : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ σ = y)
    (hy' : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ σ = y')
    {c : (arrowTriples y z) _⦋0⦌} (hc : IsStronglyInitial c)
    (c' : (arrowTriples y' z) _⦋0⦌) :
    ∃ e : Δ[1] ⟶ arrowTriples σ z,
      e.app _ (stdSimplex.obj₀Equiv.symm 0) = (arrowTriplesMap _ hy z).app _ c ∧
      e.app _ (stdSimplex.obj₀Equiv.symm 1) = (arrowTriplesMap _ hy' z).app _ c' ∧
      e ≫ triplePoint σ z = 𝟙 _ := by
  subst hy
  have h := LocalComma.isStronglyInitial_edgeStart z σ hz _ hc.leftAnodyne
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  obtain ⟨E⟩ := h.nonempty_edge ((arrowTriplesMap _ hy' z).app _ c')
  have h₀ := (SSet.yonedaEquiv_symm_app_vertex_zero E.edge).trans E.src_eq
  have h₁ := (SSet.yonedaEquiv_symm_app_vertex_one E.edge).trans E.tgt_eq
  refine ⟨SSet.yonedaEquiv.symm E.edge, h₀, h₁, hom_ext_interval fun x => ?_⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  change (triplePoint σ z).app _ ((SSet.yonedaEquiv.symm E.edge).app _ _) = _
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  · rw [h₀]
    exact congrArg (fun φ => φ.app _ c) (arrowTriplesMap_point _ rfl z)
  · rw [h₁]
    exact congrArg (fun φ => φ.app _ c') (arrowTriplesMap_point _ hy' z)

end InfinityCat
