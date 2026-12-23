import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.DiscreteCoproductCriterion
import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.InfinityCat.OppositeProducts
import Canon.Lemmas.InfinityCat.PrLLimits.DualityCones
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# Products given by cofans of a category

A functor on the opposite of a category that turns a cofan into a cone which, read in the
opposite, is a colimit cocone turns it into a product of the homotopy category; where discrete
diagrams have limits the converse holds.

## Main results

* `InfinityCat.DiscreteDiagram.discreteNerveIso`: nerves of discrete categories.
* `InfinityCat.cofanLeg`: the legs of the image of a cofan.
* `InfinityCat.nonempty_isLimit_fan_cofanLeg`: they form a product.
* `InfinityCat.isColimitCocone_of_isLimit_fan_cofanLeg`: and back.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits Opposite SSet

noncomputable section

namespace InfinityCat

namespace DiscreteDiagram

/-- The nerve of a discrete category is the discrete simplicial set on its objects. -/
def discreteNerveIso (T : Type u) : sset T ≅ (nerve (Discrete T) : SSet.{u}) :=
  NatIso.ofComponents (fun d => Equiv.toIso
    { toFun := fun s => ((Functor.const (Fin (d.unop.len + 1))).obj (Discrete.mk s) :
        ComposableArrows (Discrete T) d.unop.len)
      invFun := fun x => ((x : ComposableArrows (Discrete T) d.unop.len).obj 0).as
      left_inv := fun _ => rfl
      right_inv := fun x => by
        let y : ComposableArrows (Discrete T) d.unop.len := x
        change (Functor.const (Fin (d.unop.len + 1))).obj (Discrete.mk (y.obj 0).as) = y
        have e : ∀ i, Discrete.mk (y.obj 0).as = y.obj i := fun i =>
          Discrete.ext (Discrete.eq_of_hom (y.map (homOfLE (Fin.zero_le i))))
        exact Functor.hext e fun i j f =>
          Subsingleton.helim (congrArg₂ (· ⟶ ·) (e i) (e j)) _ _ })
    fun _ => by
      ext s
      rfl

end DiscreteDiagram

variable {J : Type u} [Category.{u} J] {B : SSet.{u}} {T : Type u} {A : T → J}

/-- The leg at a point of the image of a cofan under a functor on the opposite category. -/
def cofanLeg (c : Cofan A) (G : nerve Jᵒᵖ ⟶ B) (i : T) :
    SSet.Edge (G.app _ (nerveEquiv.symm (op c.pt))) (G.app _ (nerveEquiv.symm (op (A i)))) :=
  (nerve.edgeMk (c.inj i).op).map G

/-- Edges on the same simplices exhibit coproducts together. -/
private theorem nonempty_isColimit_cofan_of_edge_eq {X : SSet.{u}} [Quasicategory X]
    {a b : T → X _⦋0⦌} {x : X _⦋0⦌} (h : a = b)
    (e : ∀ s, SSet.Edge (a s) x) (e' : ∀ s, SSet.Edge (b s) x)
    (he : ∀ s, (e s).edge = (e' s).edge)
    (L : Nonempty (IsColimit (Cofan.mk _ fun s => homotopyHom (e s)))) :
    Nonempty (IsColimit (Cofan.mk _ fun s => homotopyHom (e' s))) := by
  subst h
  rwa [show e = e' from funext fun s => SSet.Edge.ext (he s)] at L

/-- **Images of cofans that are limit cones are products in the homotopy category.** -/
theorem nonempty_isLimit_fan_cofanLeg [Quasicategory B] (c : Cofan A) {G : nerve Jᵒᵖ ⟶ B}
    (hG : IsColimitCocone (nerveCocone c ≫ nerveReverse J ≫ opFunctor.map G)
      (opObjEquiv.symm (G.app _ (nerveEquiv.symm (op c.pt))))) :
    Nonempty (IsLimit (Fan.mk _ fun i => homotopyHom (cofanLeg c G i))) := by
  have : Quasicategory B.op := JoyalHorn.quasicategory_op
  refine (nonempty_isLimit_fan_iff_oppositeEdge _).2 ?_
  have hh := (isColimitCocone_whiskerRight_iff (DiscreteDiagram.discreteNerveIso T) _ _ hG.1).2 hG
  refine nonempty_isColimit_cofan_of_edge_eq
    (a := fun i => (ι₀ ≫ (DiscreteDiagram.discreteNerveIso T).hom ▷ Δ[1] ≫ nerveCocone c ≫
      nerveReverse J ≫ opFunctor.map G).app (op ⦋0⦌) i)
    (b := fun i => opObjEquiv.symm (G.app (op ⦋0⦌) (nerveEquiv.symm (op (A i)))))
    (funext fun i => congrArg (fun z => opObjEquiv.symm (G.app (op ⦋0⦌) z))
      (ComposableArrows.ext₀ rfl)) (fun i => DiscreteDiagram.leg hh i)
    (fun i => oppositeEdge (cofanLeg c G i)) (fun i => ?_)
    (DiscreteDiagram.nonempty_isColimit_cofan hh)
  refine congrArg (fun z => opObjEquiv.symm (G.app (op ⦋1⦌) z)) ?_
  refine (congrArg (fun w => opObjEquiv ((nerveReverse J).app (op ⦋1⦌) w))
    (Eq.trans ?_ (component_nerveHomotopy c.ι (Discrete.mk i)))).trans ?_
  · refine congrArg ((nerveCocone c).app (op ⦋1⦌)) (Prod.ext ?_ rfl)
    exact Functor.hext (fun _ => rfl) fun _ _ _ => Subsingleton.helim rfl _ _
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Images of cofans that are products in the homotopy category are limit cones** where
discrete diagrams have limits. -/
theorem isColimitCocone_of_isLimit_fan_cofanLeg [Quasicategory B]
    (hlim : ∀ q : (DiscreteDiagram.sset T).op ⟶ B,
      ∃ (h : (DiscreteDiagram.sset T).op ⊗ Δ[1] ⟶ B) (y : B _⦋0⦌),
        ι₁ ≫ h = q ∧ ι₀ ≫ h = SSet.const y ∧ IsFinalCone h y)
    (c : Cofan A) {G : nerve Jᵒᵖ ⟶ B}
    (hG : Nonempty (IsLimit (Fan.mk _ fun i => homotopyHom (cofanLeg c G i)))) :
    IsColimitCocone (nerveCocone c ≫ nerveReverse J ≫ opFunctor.map G)
      (opObjEquiv.symm (G.app _ (nerveEquiv.symm (op c.pt)))) := by
  have : Quasicategory B.op := JoyalHorn.quasicategory_op
  let z : B.op _⦋0⦌ := opObjEquiv.symm (G.app _ (nerveEquiv.symm (op c.pt)))
  let d := nerveCocone c ≫ nerveReverse J ≫ opFunctor.map G
  let e := DiscreteDiagram.discreteNerveIso T
  have d₁ : ι₁ ≫ d = SSet.const z := by
    refine (ι₁_nerveCocone_assoc _ _).trans ((const_comp _ _).trans ?_)
    exact congrArg SSet.const (congrArg (fun v => opObjEquiv.symm (G.app (op ⦋0⦌) v))
      (ComposableArrows.ext₀ rfl))
  let p := ι₀ ≫ e.hom ▷ Δ[1] ≫ d
  obtain ⟨k, y, k₁, k₀, hk⟩ := hlim (opFunctor.map p ≫ opFunctorCompOpFunctorIso.hom.app B)
  obtain ⟨w, hw, hwy⟩ := exists_coneCylinder_eq k y k₀ k₁
  obtain ⟨h, hh₀, hh⟩ := exists_isColimitCocone_of_diagramLimit
    ⟨w, (isLimitCone_iff_isFinalCone w).2 (by rw [hw, hwy]; exact hk)⟩
  have hp : ι₀ ≫ h = p := by
    rw [hh₀, Functor.map_comp]
    ext m x
    rfl
  refine (isColimitCocone_whiskerRight_iff e _ _ d₁).1 ?_
  obtain ⟨L⟩ := nonempty_isColimit_cofan_of_edge_eq
    (funext fun i => (show p.app _ i =
        opObjEquiv.symm (G.app (op ⦋0⦌) (nerveEquiv.symm (op (A i)))) from
          congrArg (fun v => opObjEquiv.symm (G.app (op ⦋0⦌) v))
            (ComposableArrows.ext₀ rfl)).symm.trans (congrArg (fun φ => φ.app (op ⦋0⦌) i) hp.symm))
    (fun i => oppositeEdge (cofanLeg c G i))
    (fun i => DiscreteDiagram.edgeAt (e.hom ▷ Δ[1] ≫ d) i (a := (ι₀ ≫ h).app _ i) (b := z)
      (by rw [hp]) (by rw [ι₁_comp_assoc, d₁, comp_const, SSet.const_app_vertex]))
    (fun i => by
      refine (congrArg (fun v => opObjEquiv.symm (G.app (op ⦋1⦌) v)) ?_).symm
      refine (congrArg (fun w => opObjEquiv ((nerveReverse J).app (op ⦋1⦌) w))
        (Eq.trans ?_ (component_nerveHomotopy c.ι (Discrete.mk i)))).trans ?_
      · refine congrArg ((nerveCocone c).app (op ⦋1⦌)) (Prod.ext ?_ rfl)
        exact Functor.hext (fun _ => rfl) fun _ _ _ => Subsingleton.helim rfl _ _
      · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    ((nonempty_isLimit_fan_iff_oppositeEdge _).1 hG)
  exact DiscreteDiagram.isColimitCocone_of_isColimit_cofan hh hp.symm
    (by rw [ι₁_comp_assoc, d₁, comp_const]) L

end InfinityCat

end
