import Canon.Lemmas.InfinityCat.AbelianCones.AugmentedTotalization

/-!
# Cones over a discrete category

On a category with no arrows but identities the chains are constant, so a coherent diagram of
simplicial abelian groups is just a family of groups and a cone is a natural family of simplices,
one at each object.  In particular the cones at a vertex are the families of vertices of the
values, and the map from the value at an adjoined initial object to the cones is a
quasi-isomorphism as soon as the actions of the arrows out of that object together induce a
bijection from its homology to the product of the homologies of the values.

## Main results

* `CoherentNerve.AbDiagram.cones.ext_of_discrete`, `CoherentNerve.AbDiagram.vertexFamily`;
* `CoherentNerve.AbComplex.isQuasiIsoAtVertices_apexConeMap_of_discrete`.
-/

universe v

open CategoryTheory SSet Simplicial Opposite DerivedGeometry

namespace CoherentNerve

variable {P : Type v} [Category.{v} P]

/-- The category has no arrows but identities. -/
structure IsDiscreteCategory (P : Type v) [Category.{v} P] : Prop where
  /-- An arrow joins equal objects. -/
  eq_of_hom : ∀ {p q : P}, (p ⟶ q) → p = q
  /-- Parallel arrows are equal. -/
  subsingleton : ∀ p q : P, Subsingleton (p ⟶ q)

namespace IsDiscreteCategory

variable (hP : IsDiscreteCategory P)
include hP

/-- Every chain is the constant chain at one of its objects. -/
theorem eq_whiskerLeft_mk₀ {n : ℕ} (σ : ComposableArrows P n) (j : Fin (n + 1)) :
    σ = (ComposableArrows.mk₀ (σ.obj j)).whiskerLeft
      (SimplexCategory.toCat.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toFunctor := by
  have h : ∀ i, σ.obj i = σ.obj j := fun i => by
    rcases le_total i j with hij | hij
    · exact hP.eq_of_hom (σ.map (homOfLE hij))
    · exact (hP.eq_of_hom (σ.map (homOfLE hij))).symm
  exact CategoryTheory.Functor.ext h fun a b f => @Subsingleton.elim _ (hP.subsingleton _ _) _ _

end IsDiscreteCategory

namespace AbDiagram

variable {D : AbDiagram P} (hP : IsDiscreteCategory P)
include hP

/-- The chains of paths move a family indexed by the objects to itself. -/
theorem act_family (y : ∀ p, ∀ d, (D.obj p).obj d) {n : ℕ} (σ : ComposableArrows P n)
    (i j : Level.{v} n) (d : SimplexCategoryᵒᵖ) (t : (Chains i j).obj d) :
    D.act σ i j d t (y (σ.obj i.down) d) = y (σ.obj j.down) d := by
  have key : ∀ (p : P) (σ : ComposableArrows P n), σ = (ComposableArrows.mk₀ p).whiskerLeft
      (SimplexCategory.toCat.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toFunctor →
      D.act σ i j d t (y (σ.obj i.down) d) = y (σ.obj j.down) d := by
    rintro p _ rfl
    rw [← D.act_comap (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) (ComposableArrows.mk₀ p) i j d t]
    have e : Chains.push (levelMap.{v} (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)) t =
        Chains.id (⟨0⟩ : Level.{v} 0) d := Chains.ext fun l => Set.ext fun x => by
      have hx : x = (⟨0⟩ : Level.{v} 0) := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
      subst hx
      exact ⟨fun _ => rfl, fun _ => ⟨i, (t.obj l).left, rfl⟩⟩
    exact (congrArg (fun s => D.act (ComposableArrows.mk₀ p) ⟨0⟩ ⟨0⟩ d s (y p d)) e).trans
      (DFunLike.congr_fun (D.act_id (ComposableArrows.mk₀ p) ⟨0⟩ d) (y p d))
  exact key _ σ (hP.eq_whiskerLeft_mk₀ σ i.down)

/-- Cones agree when their values at the points do. -/
theorem cones.ext_of_discrete {B : SSet.{v}}
    {h h' : D.cones (⊤ : (nerve P).Subcomplex) B}
    (e : ∀ (p : P) (d : SimplexCategoryᵒᵖ) (b : B.obj d)
      (s : (Chains (apex 0) (aboveApex 0 ⟨0⟩)).obj d),
      h.1 0 ⟨ComposableArrows.mk₀ p, trivial⟩ ⟨0⟩ d b s =
        h'.1 0 ⟨ComposableArrows.mk₀ p, trivial⟩ ⟨0⟩ d b s) : h = h' := by
  refine Subtype.ext ?_
  funext n σ j d b s
  obtain ⟨σ, hσ⟩ := σ
  have key : ∀ (p : P) (τ : ComposableArrows P n) (hτ : τ ∈ (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌)),
      τ = (ComposableArrows.mk₀ p).whiskerLeft
        (SimplexCategory.toCat.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toFunctor →
      h.1 n ⟨τ, hτ⟩ j d b s = h'.1 n ⟨τ, hτ⟩ j d b s := by
    rintro p _ hτ rfl
    refine (cones.val_comap h (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
      ⟨ComposableArrows.mk₀ p, trivial⟩ j b s).symm.trans (Eq.trans ?_
        (cones.val_comap h' (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
          ⟨ComposableArrows.mk₀ p, trivial⟩ j b s))
    exact e p d b (Chains.push (coneMap (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)) s)
  exact key _ σ hσ (hP.eq_whiskerLeft_mk₀ σ j.down)

variable (D) in
/-- The cone with parameters in a point given by a vertex of each value. -/
def vertexFamily (x : ∀ p, (D.obj p).obj (op ⦋0⦌)) :
    (D.coneObj (⊤ : (nerve P).Subcomplex)).obj (op ⦋0⦌) :=
  ⟨fun n σ j d _ _ => (D.obj _).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (x ((σ.1 : ComposableArrows P n).obj j.down)),
    fun n σ j d d' θ b s => by
      refine Eq.trans ?_ (ConcreteCategory.congr_hom
        ((D.obj _).map_comp (SimplexCategory.const d.unop ⦋0⦌ 0).op θ) _)
      exact congrArg (fun g => (D.obj _).map g _)
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _)),
    fun m n f σ j d b s => rfl,
    fun n σ i j d b s t => (act_family hP
      (fun p d => (D.obj p).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (x p))
        σ.1 i j d t).symm⟩

end AbDiagram

namespace AbDiagram

variable {D : AbDiagram P} (hP : IsDiscreteCategory P)
include hP

/-- The cone of a family of vertices has these values. -/
theorem vertexValue_vertexFamily (x : ∀ p, (D.obj p).obj (op ⦋0⦌)) (p : P) :
    D.vertexValue p (vertexFamily D hP x) = x p := by
  have e : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ := Subsingleton.elim _ _
  exact (congrArg (fun g => (D.obj p).map g.op (x p)) e).trans
    (ConcreteCategory.congr_hom ((D.obj p).map_id _) (x p))

/-- Cones at a vertex agree when their values do. -/
theorem ext_vertexValue {h h' : (D.coneObj (⊤ : (nerve P).Subcomplex)).obj (op ⦋0⦌)}
    (e : ∀ p, D.vertexValue p h = D.vertexValue p h') : h = h' := by
  refine cones.ext_of_discrete hP fun p d b s => ?_
  obtain rfl := eq_pointSimplex b
  obtain rfl := eq_coneEdge s
  let g : op ⦋0⦌ ⟶ d := (SimplexCategory.isTerminalZero.from d.unop).op
  have hv : ∀ h₀ : D.cones (⊤ : (nerve P).Subcomplex) (Δ[0] : SSet.{v}),
      h₀.1 0 ⟨ComposableArrows.mk₀ p, trivial⟩ ⟨0⟩ d (pointSimplex d) (coneEdge 0 ⟨0⟩ d) =
        (D.obj p).map g (D.vertexValue p h₀) := fun h₀ =>
    (congrArg₂ (h₀.1 0 ⟨ComposableArrows.mk₀ p, trivial⟩ ⟨0⟩ d) (eq_pointSimplex _).symm
      (eq_coneEdge _).symm).trans
      (cones.val_map h₀ ⟨ComposableArrows.mk₀ p, trivial⟩ ⟨0⟩ g (pointSimplex (op ⦋0⦌))
        (coneEdge 0 _ _))
  exact (hv h).trans ((congrArg ((D.obj p).map g) (e p)).trans (hv h').symm)

end AbDiagram

namespace AbComplex

open AbDiagram

variable {V : AbComplex (WithInitial P)}

/-- If a cycle at the adjoined object whose images are boundaries is a boundary, and every family
of cycles is the image of one up to boundaries, the map to the cones is a quasi-isomorphism. -/
theorem isQuasiIsoAtVertices_apexConeMap_of_discrete (hP : IsDiscreteCategory P)
    (hinj : ∀ (e : ℤ) (z : ((V.obj e).obj .star).obj (op ⦋0⦌)),
      (∀ e'', ((V.d e e'').app .star).app (op ⦋0⦌) z = 0) →
      (∀ p, ∃ y, ((V.d (e + 1) e).app (.of p)).app (op ⦋0⦌) y =
        (V.obj e).edgeAct (WithInitial.starInitial.to (WithInitial.of p)) z) →
        ∃ w, ((V.d (e + 1) e).app .star).app (op ⦋0⦌) w = z)
    (hsurj : ∀ (e : ℤ) (z' : ∀ p, ((V.obj e).obj (.of p)).obj (op ⦋0⦌)),
      (∀ p e'', ((V.d e e'').app (.of p)).app (op ⦋0⦌) (z' p) = 0) →
        ∃ z, (∀ e'', ((V.d e e'').app .star).app (op ⦋0⦌) z = 0) ∧
          ∀ p, ∃ y, ((V.d (e + 1) e).app (.of p)).app (op ⦋0⦌) y =
            z' p - (V.obj e).edgeAct (WithInitial.starInitial.to (WithInitial.of p)) z) :
    IsQuasiIsoAtVertices V.apexConeMap where
  injective := by
    rintro _ e rfl z y hz hy
    exact hinj e z hz fun p =>
      ⟨((V.obj (e + 1)).comap WithInitial.incl).vertexValue p y,
        (congrArg (((V.obj e).comap WithInitial.incl).vertexValue p) hy).symm.trans
          (vertexValue_apexConeApp (V.obj e) p z)⟩
  surjective := by
    rintro _ e rfl z' hz'
    obtain ⟨z, hz, hy⟩ := hsurj e (fun p => ((V.obj e).comap WithInitial.incl).vertexValue p z')
      fun p e'' => congrArg (((V.obj e'').comap WithInitial.incl).vertexValue p) (hz' e'')
    choose y hy using hy
    refine ⟨z, hz, vertexFamily _ hP y, ext_vertexValue hP fun p => ?_⟩
    refine Eq.trans ?_ ((hy p).trans
      ((congrArg (((V.obj e).comap WithInitial.incl).vertexValue p z' - ·)
        (vertexValue_apexConeApp (V.obj e) p z)).symm.trans
          (map_sub (((V.obj e).comap WithInitial.incl).vertexValue p) z'
            ((V.apexConeMap.f e).app (op ⦋0⦌) z)).symm))
    exact congrArg (((V.d (e + 1) e).app (.of p)).app (op ⦋0⦌))
      (vertexValue_vertexFamily (D := (V.obj (e + 1)).comap WithInitial.incl) hP y p)

end AbComplex

end CoherentNerve
