import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwoPoints

/-!
# Edges of sheaves glued along components

On a prestack whose dg points are divided in two in a way that every map of points respects, two
edges of sheaves with the same ends are glued to one that restricts to each on its part.  The
constant prestack with two points is divided so by the name of the point.

## Main results

* `LanglandsTheory.RankOne.exists_edge_glue`: the glued edge.
* `LanglandsTheory.RankOne.exists_edge_glue_sect`: for two points.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.RankOne

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- **Edges of sheaves glue along components.** -/
theorem exists_edge_glue (v : ∀ Δ, (dgPoints Y : SSet.{u + 1}).obj Δ → Bool)
    (hv : ∀ {Δ Δ'} (φ : Δ ⟶ Δ') (y : (dgPoints Y : SSet.{u + 1}).obj Δ),
      v Δ' ((dgPoints Y : SSet.{u + 1}).map φ y) = v Δ y)
    {s t : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (E : Bool → SSet.Edge s t) :
    ∃ G : SSet.Edge s t, ∀ {W : Prestack k} (f : W ⟶ Y) (b : Bool),
      (∀ Δ y, v Δ ((dgPointsMap f).app Δ y) = b) →
        (underlyingPullback f).app _ G.edge = (underlyingPullback f).app _ (E b).edge := by
  let x : Bool → ((ihom (dgPoints Y : SSet.{u + 1})).obj (moduleFamily k)) _⦋1⦌ :=
    fun b => (E b).edge.1.1.1
  let h : ((ihom (dgPoints Y : SSet.{u + 1})).obj (moduleFamily k)) _⦋1⦌ :=
    { app := fun c a => ↾ fun y => (x (v c y)).app c a y
      naturality := fun {c d} φ a => by
        ext y
        exact (congrArg (fun b => (x b).app d _ ((dgPoints Y : SSet.{u + 1}).map φ y))
          (hv φ y)).trans (ConcreteCategory.congr_hom ((x (v c y)).naturality φ a) y) }
  let τ := (E true).edge.1.1.2
  have hp := fun z : (QCoh Y : SSet.{u + 1}) _⦋1⦌ => ConcreteCategory.congr_hom
    (NatTrans.congr_app (fibre_ι_comp (qcohProj Y) (NFin.pt 1)) (op ⦋1⦌)) z
  have hτ : ∀ b, (E b).edge.1.1.2 = τ := fun b => (hp (E b).edge).trans (hp (E true).edge).symm
  have hend : ∀ i, ((ihom (dgPoints Y : SSet.{u + 1})).obj (moduleFamily k)).δ i h =
      ((ihom (dgPoints Y : SSet.{u + 1})).obj (moduleFamily k)).δ i (x true) := by
    intro i
    have he : (QCoh Y : SSet.{u + 1}).δ i (E false).edge =
        (QCoh Y : SSet.{u + 1}).δ i (E true).edge := by
      fin_cases i
      · exact (E false).tgt_eq.trans (E true).tgt_eq.symm
      · exact (E false).src_eq.trans (E true).src_eq.symm
    refine Functor.HomObj.ext (funext fun c => funext fun a => ?_)
    ext y
    change (x (v c y)).app c _ y = (x true).app c _ y
    cases v c y
    · exact ConcreteCategory.congr_hom (congrFun (congrFun (congrArg Functor.HomObj.app
        (congrArg (fun z : (QCoh Y : SSet.{u + 1}) _⦋0⦌ => z.1.1.1) he)) c) a) y
    · rfl
  have hmem : ((h, τ) : (((ihom (dgPoints Y : SSet.{u + 1})).obj (moduleFamily k)) ⊗
      InfinityCat.NFin.{u + 1}) _⦋1⦌) ∈ (QCohTensor Y).obj (op ⦋1⦌) := by
    refine ⟨?_, fun w => ?_⟩
    · refine Functor.HomObj.ext (funext fun c => funext fun a => ?_)
      ext y
      have hb := (E (v c y)).edge.1.2.1
      refine (ConcreteCategory.congr_hom (congrFun (congrFun (congrArg Functor.HomObj.app
        hb) c) a) y).trans ?_
      exact congrArg (fun z => ((MonoidalClosed.curry
        (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1})).app _ z).app c a y) (hτ _)
    · have hw := (E true).edge.1.2.2 w
      obtain ⟨i, rfl⟩ : ∃ i : Fin 2, w = SimplexCategory.δ i := by
        refine ⟨(w.toOrderHom 0).rev, ?_⟩
        ext i
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        generalize hj : w.toOrderHom 0 = j
        fin_cases j <;> simp_all <;> rfl
      exact (hend i).symm ▸ hw
  let g : (QCoh Y : SSet.{u + 1}) _⦋1⦌ :=
    ⟨⟨(h, τ), hmem⟩, (E true).edge.2⟩
  have hg : ∀ i, (QCoh Y : SSet.{u + 1}).δ i g = (QCoh Y : SSet.{u + 1}).δ i (E true).edge :=
    fun i => Subtype.ext (Subtype.ext (Prod.ext (hend i) rfl))
  refine ⟨SSet.Edge.mk g ((hg 1).trans (E true).src_eq) ((hg 0).trans (E true).tgt_eq),
    fun {W} f b hb => Subtype.ext (Subtype.ext (Prod.ext ?_ (hτ b).symm))⟩
  refine Functor.HomObj.ext (funext fun c => funext fun a => ?_)
  ext y
  change (x (v c ((dgPointsMap f).app c y))).app c _ ((dgPointsMap f).app c y) =
    (x b).app c _ ((dgPointsMap f).app c y)
  rw [hb c y]

/-- Two edges of sheaves on two points with the same ends glue. -/
theorem exists_edge_glue_sect {s t : (Prestack.QCoh (twoPointPrestack k) : SSet.{u + 1}) _⦋0⦌}
    (E : Bool → SSet.Edge s t) :
    ∃ G : SSet.Edge s t, ∀ b,
      (Prestack.underlyingPullback (twoPointPrestack.sect k b)).app _ G.edge =
        (Prestack.underlyingPullback (twoPointPrestack.sect k b)).app _ (E b).edge := by
  let name : ∀ Δ, (Prestack.dgPoints (twoPointPrestack k) : SSet.{u + 1}).obj Δ → Bool :=
    fun _ y => (y.1.1.2.obj 0).as.down
  obtain ⟨G, hG⟩ := exists_edge_glue name
    (fun {Δ Δ'} φ y => congrArg ULift.down (Discrete.eq_of_hom
      (y.1.1.2.map (homOfLE (Fin.zero_le (φ.unop.toOrderHom 0))))).symm) E
  exact ⟨G, fun b => hG _ b fun _ _ => rfl⟩

end LanglandsTheory.RankOne

end
