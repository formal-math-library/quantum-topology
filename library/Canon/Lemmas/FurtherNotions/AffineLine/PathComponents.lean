import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.FurtherNotions.AffineLine.ConeMap
import Canon.Lemmas.FurtherNotions.AffineLine.Paths

/-!
# Components of the paths of points of the affine line

For a family of simplicial algebras with maps to a constant one, the elements of a member with
image `x` are the starts of paths of points of the affine line that end at `x`.  Elements of a
constant algebra lie in different components, so a functor with one point at that member is not
equivalent to these paths when there are two such elements.

## Main results

* `FurtherNotions.eq_of_isEquivalenceOver`.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat DerivedGeometry

noncomputable section

namespace FurtherNotions

/-- The ends of a map from the interval lie in one component. -/
theorem π₀_mk_ends {X : SSet.{u}} (p : Δ[1] ⟶ X) :
    π₀.mk (p.app _ (stdSimplex.obj₀Equiv.symm 0)) =
      π₀.mk (p.app _ (stdSimplex.obj₀Equiv.symm (Fin.last 1))) := by
  refine congrArg (mapπ₀ p) (?_ : π₀.mk _ = π₀.mk _)
  exact π₀.sound (Edge.mk (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) (by ext i; fin_cases i; rfl)
    (by ext i; fin_cases i; rfl))

/-- Points joined by no edge are the components. -/
theorem eq_of_π₀_mk_eq {X : SSet.{u}} (h : ∀ e : X _⦋1⦌, X.δ 0 e = X.δ 1 e) {x y : X _⦋0⦌}
    (hxy : π₀.mk x = π₀.mk y) : x = y :=
  congrArg (π₀.lift (fun z => z) fun _ _ e =>
    e.src_eq.symm.trans ((h e.edge).symm.trans e.tgt_eq)) hxy

variable {k : Type u} [CommRing k] {A : Type (u + 1)} [Category.{u} A]
  {P : A ⥤ SimplicialObject (CommAlgCat.{u} k)} {K : CommAlgCat.{u} k}
  (τ : P ⟶ (Functor.const A).obj ((Functor.const SimplexCategoryᵒᵖ).obj K)) (x : K)

/-- The edges of animated algebras of a family of maps of simplicial algebras. -/
abbrev familyEdges :
    (nerve A : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (animatedAlgebras k) :=
  MonoidalClosed.curry ((β_ _ _).hom ≫ nerveHomotopy τ ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k)

/-- The paths of points of the line over a family of maps of algebras that end at an element. -/
abbrev linePaths : SSet.{u + 1} :=
  pathsTo (familyEdges τ) (affineLine k) (linePoint x)

variable {x} (a : A)

/-- The edges of one member of the family. -/
theorem whiskerLeft_uncurry_familyEdges (R : SSet.{u + 1}) :
    (Δ[1] : SSet.{u + 1}) ◁ (SSet.const (ComposableArrows.mk₀ a : (nerve A : SSet.{u + 1}) _⦋0⦌) :
      R ⟶ _) ≫ MonoidalClosed.uncurry (familyEdges τ) =
      fst _ _ ≫ lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌)) ≫ (β_ _ _).hom ≫
        nerveHomotopy τ ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k := by
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc (fst _ _)]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  rw [whiskerLeft_snd, Category.assoc, lift_snd]
  exact (comp_const _ _).trans (comp_const _ _).symm

variable {a} {r : ((elementSpaces k).obj (ULiftHom.up.obj (P.obj a))) _⦋0⦌}
  (hr : ((elementSpaces k).map (ULiftHom.up.map (τ.app a))).app _ r = constantElement x)

include hr in
/-- An element over `x` is the start of a path to the point. -/
theorem exists_linePath : ∃ d : (linePaths τ x) _⦋0⦌,
    ((pathsTo (familyEdges τ) (affineLine k) (linePoint x)).ι ≫ pullback.snd _ _).app _ d =
      ComposableArrows.mk₀ a ∧
    (pathsTo.start (familyEdges τ) (affineLine k) (linePoint x)).app _ d =
      (elementsFibre (P.obj a) ≫ pullback.fst _ _).app _ r := by
  let c : (Δ[1] : SSet.{u + 1}) ⊗ Δ[0] ⟶ (affineLine k).points :=
    Δ[1] ◁ SSet.const r ≫ coneEdges τ a
  have hl : ∀ o : (Δ[1] : SSet.{u + 1}) _⦋0⦌, lift (SSet.const o) (𝟙 _) ≫ c =
      SSet.const r ≫ lift (SSet.const o) (𝟙 _) ≫ coneEdges τ a := fun o => by
    rw [lift_whiskerLeft_assoc, comp_lift_assoc, Category.id_comp]
    exact congrArg (fun z => lift z (SSet.const r) ≫ coneEdges τ a) (comp_const _ _).symm
  let d : Δ[0] ⟶ linePaths τ x := toPaths
    (SSet.const (ComposableArrows.mk₀ a : (nerve A : SSet.{u + 1}) _⦋0⦌)) c (by
      rw [whiskerLeft_uncurry_familyEdges, Category.assoc, coneEdges_proj, whiskerLeft_fst_assoc])
    (show _ = SSet.const (linePoint x) by
      rw [hl, lift_one_coneEdges, ← Category.assoc, const_comp, hr, elementsFibre_fst]
      exact const_comp _ _)
  refine ⟨yonedaEquiv d, ?_, ?_⟩
  · exact (yonedaEquiv_comp _ _).symm.trans
      ((congrArg yonedaEquiv (toPaths_snd _ _ _ _)).trans (yonedaEquiv_const _))
  · refine (yonedaEquiv_comp _ _).symm.trans ((congrArg yonedaEquiv ?_).trans (yonedaEquiv_const _))
    rw [toPaths_start, hl, lift_zero_coneEdges, const_comp]

/-- **If a functor with one point over `a` is equivalent to the paths over the family, the elements
of the algebra at `a` over `x` lie in one component.** -/
theorem π₀_mk_eq_of_isEquivalenceOver {F : SSet.{u + 1}} {q : F ⟶ nerve A} {e : linePaths τ x ⟶ F}
    (he : IsEquivalenceOver ((pathsTo (familyEdges τ) (affineLine k) (linePoint x)).ι ≫
      pullback.snd _ _) q e)
    (hq : ∀ v w : F _⦋0⦌, q.app _ v = ComposableArrows.mk₀ a → q.app _ w = ComposableArrows.mk₀ a →
      v = w)
    (hr : ((elementSpaces k).map (ULiftHom.up.map (τ.app a))).app _ r = constantElement x)
    {s : ((elementSpaces k).obj (ULiftHom.up.obj (P.obj a))) _⦋0⦌}
    (hs : ((elementSpaces k).map (ULiftHom.up.map (τ.app a))).app _ s = constantElement x) :
    π₀.mk r = π₀.mk s := by
  obtain ⟨heq, g, -, ⟨-, h, h₀, h₁, hh, -⟩, -⟩ := he
  let o : (nerve A : SSet.{u + 1}) _⦋0⦌ := ComposableArrows.mk₀ a
  let p : linePaths τ x ⟶ nerve A := (pathsTo (familyEdges τ) (affineLine k) (linePoint x)).ι ≫
    pullback.snd _ _
  let S : linePaths τ x ⟶ (affineLine k).points := pathsTo.start _ _ _
  let b := algebraVertex (P.obj a)
  let Φ := pullback (affineLine k).proj (SSet.const (X := Δ[0]) b)
  let j : Φ ⟶ (affineLine k).points := pullback.fst _ _
  obtain ⟨d, hd, hdr⟩ := exists_linePath τ hr
  obtain ⟨d', hd', hds⟩ := exists_linePath τ hs
  have hinj : ∀ {z z' : Φ _⦋0⦌}, j.app _ z = j.app _ z' → z = z' := fun hz =>
    InfinityCat.app_ext_of_isPullback (IsPullback.of_hasPullback _ _) hz
      ((stdSimplex.objEquiv (m := op ⦋0⦌)).injective (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hh' : h ≫ p = fst _ _ ≫ p := hh.trans (congrArg (fst _ _ ≫ ·) (Category.id_comp _))
  have hS : S ≫ (affineLine k).proj = p ≫ familyEdges τ ≫
      SSet.evalAt (animatedAlgebras k) (stdSimplex.obj₀Equiv.symm 0) := pathsTo.start_proj _ _ _
  have hb : (familyEdges τ ≫ SSet.evalAt (animatedAlgebras k)
      (stdSimplex.obj₀Equiv.symm 0)).app _ o = b := by
    have h₂ : (S ≫ (affineLine k).proj).app _ d = b := by
      refine (congrArg ((affineLine k).proj.app _) hdr).trans ?_
      have h₃ : (elementsFibre (P.obj a) ≫ j) ≫ (affineLine k).proj = SSet.const b := by
        rw [Category.assoc, pullback.condition, comp_const, comp_const]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₃ (op ⦋0⦌)) r).trans
        (MapSpace.const_app_vertex _ _)
    rw [hS] at h₂
    exact (congrArg ((familyEdges τ ≫ SSet.evalAt (animatedAlgebras k)
      (stdSimplex.obj₀Equiv.symm 0)).app _) hd).symm.trans h₂
  have key : ∀ y : (linePaths τ x) _⦋0⦌, p.app _ y = o → ∃ E : Δ[1] ⟶ Φ,
      j.app _ (E.app _ (stdSimplex.obj₀Equiv.symm 0)) = S.app _ y ∧
        j.app _ (E.app _ (stdSimplex.obj₀Equiv.symm (Fin.last 1))) =
          S.app _ (g.app _ (e.app _ y)) := by
    intro y hy
    have hE : (lift (SSet.const y) (𝟙 Δ[1]) ≫ h ≫ S) ≫ (affineLine k).proj =
        stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (X := Δ[0]) b := by
      rw [Category.assoc, Category.assoc, hS, reassoc_of% hh', lift_fst_assoc,
        ← Category.assoc (SSet.const y), const_comp, hy, const_comp, hb, comp_const]
    have hj : ∀ v : (Δ[1] : SSet.{u + 1}) _⦋0⦌,
        j.app _ ((pullback.lift _ _ hE : Δ[1] ⟶ Φ).app _ v) = S.app _ (h.app _ (y, v)) := fun v =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ hE) (op ⦋0⦌)) v).trans
        (congrArg (fun z => S.app _ (h.app _ (z, v))) (MapSpace.const_app_vertex y v))
    refine ⟨pullback.lift _ _ hE, (hj _).trans (congrArg (S.app _) ?_),
      (hj _).trans (congrArg (S.app _) ?_)⟩
    · exact (congrArg (fun z => h.app _ (y, z)) (MapSpace.const_app_vertex _ y)).symm.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) y)
    · exact (congrArg (fun z => h.app _ (y, z)) (MapSpace.const_app_vertex _ y)).symm.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) y)
  obtain ⟨E, hE₀, hE₁⟩ := key d hd
  obtain ⟨E', hE₀', hE₁'⟩ := key d' hd'
  have he : e.app _ d = e.app _ d' :=
    hq _ _ ((ConcreteCategory.congr_hom (NatTrans.congr_app heq (op ⦋0⦌)) d).trans hd)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app heq (op ⦋0⦌)) d').trans hd')
  have e₀ : (elementsFibre (P.obj a)).app _ r = E.app _ (stdSimplex.obj₀Equiv.symm 0) :=
    hinj (hdr.symm.trans hE₀.symm)
  have e₁ : (elementsFibre (P.obj a)).app _ s = E'.app _ (stdSimplex.obj₀Equiv.symm 0) :=
    hinj (hds.symm.trans hE₀'.symm)
  have e₂ : E.app _ (stdSimplex.obj₀Equiv.symm (Fin.last 1)) =
      E'.app _ (stdSimplex.obj₀Equiv.symm (Fin.last 1)) :=
    hinj (hE₁.trans ((congrArg (fun z => S.app _ (g.app _ z)) he).trans hE₁'.symm))
  refine (isWeakEquivalence_elementsFibre (P.obj a)).bijective_mapπ₀.1 ?_
  change π₀.mk _ = π₀.mk _
  rw [e₀, e₁, π₀_mk_ends, π₀_mk_ends, e₂]

/-- **If a functor with one point over `a` is equivalent to the paths over the family, and the
algebra at `a` is constant, then it has at most one element over `x`.** -/
theorem eq_of_isEquivalenceOver {F : SSet.{u + 1}} {q : F ⟶ nerve A} {e : linePaths τ x ⟶ F}
    (he : IsEquivalenceOver ((pathsTo (familyEdges τ) (affineLine k) (linePoint x)).ι ≫
      pullback.snd _ _) q e)
    (hq : ∀ v w : F _⦋0⦌, q.app _ v = ComposableArrows.mk₀ a → q.app _ w = ComposableArrows.mk₀ a →
      v = w)
    (hP : (P.obj a).δ (0 : Fin 2) = (P.obj a).δ 1) {r s : (P.obj a) _⦋0⦌}
    (hr : ((τ.app a).app (op ⦋0⦌)).hom r = x) (hs : ((τ.app a).app (op ⦋0⦌)).hom s = x) :
    r = s := by
  let R := (elementSpaces k).obj (ULiftHom.up.obj (P.obj a))
  let r' : R _⦋0⦌ := ULift.up fun _ => r
  let s' : R _⦋0⦌ := ULift.up fun _ => s
  have h : r' = s' := eq_of_π₀_mk_eq (fun t => ?_) (π₀_mk_eq_of_isEquivalenceOver τ
    (r := r') (s := s') he hq (congrArg ULift.up (funext fun _ => hr))
      (congrArg ULift.up (funext fun _ => hs)))
  · exact congrFun (congrArg ULift.down h) 0
  · let t' : ULift.{u + 1} (Fin 1 → (P.obj a) _⦋1⦌) := t
    exact congrArg ULift.up (funext fun i => congr($(hP).hom (t'.down i)))

end FurtherNotions
