import Canon.Lemmas.HigherCat.FullSubcomplexComparison
import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.InfinityCat.PathFibreProduct.RigidifiedFibreMap

/-!
# The points transported to a point along a map with a retraction

Let `f : X ⟶ Y` have a retraction over the base. A family `g` of points of a fibre of `X`, all in
one component, reaches exactly the points that are transported to `x` as soon as it reaches one of
them and the points of `Y` transported to `f x` are reached by `g ≫ f`: the retraction brings
these back. So the two descriptions of a component give one restriction of `f`.

## Main results

* `InfinityCat.isWeakEquivalence_restrictFull_transports`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet
open HigherCat (restrictFull reached)
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace InfinityCat

variable {B : SSet.{u}} [Quasicategory B] {X Y : Over B} {u₀ v : B _⦋0⦌}

/-- **Components described by transport along a map with a retraction.** -/
theorem isWeakEquivalence_restrictFull_transports (hX : leftFibrations X.hom)
    (hY' : leftFibrations Y.hom) {f : X ⟶ Y}
    {r : Y ⟶ X} (hfr : f ≫ r = 𝟙 X) {a : hoObj u₀ ⟶ hoObj v}
    {x : (pullback X.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌} {M : SSet.{u}}
    [Subsingleton (M _⦋0⦌)] (g : M ⟶ pullback X.hom (SSet.const (X := Δ[0]) u₀))
    (hg : ∃ x₀ ∈ reached g, Transports a x₀ x)
    (hY : ∀ y, Transports a y ((overFibreMap f v).app _ x) →
      y ∈ reached (g ≫ overFibreMap f u₀))
    (hw : HigherCat.IsWeakEquivalence (restrictFull (overFibreMap f u₀)
      (HigherCat.app_mem_reached_comp g (overFibreMap f u₀)))) :
    HigherCat.IsWeakEquivalence (restrictFull (overFibreMap f u₀)
      (S := {z | Transports a z x}) (T := {y | Transports a y ((overFibreMap f v).app _ x)})
      fun _ hz => hz.map f) := by
  obtain ⟨x₀, ⟨m₀, hm₀⟩, hx₀⟩ := hg
  have hS : {z | Transports a z x} = reached g := by
    refine Set.ext fun z => ⟨fun hz => ?_, fun ⟨m, hm⟩ => ?_⟩
    · obtain ⟨m, hm⟩ := hY _ (hz.map f)
      refine ⟨m, ?_⟩
      have h := congrArg (SSet.mapπ₀ (overFibreMap r u₀)) hm
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
      have hid : ∀ p, (overFibreMap r u₀).app _ ((overFibreMap f u₀).app _ p) = p := fun p =>
        fibre_point_ext (((fst_app_overFibreMap r _).trans
          (congrArg (r.left.app _) (fst_app_overFibreMap f p))).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app
              (congrArg CommaMorphism.left hfr) _) _))
      exact ((congrArg SSet.π₀.mk (hid _)).symm.trans h).trans (congrArg SSet.π₀.mk (hid _))
    · exact hx₀.congr hX ((hm₀.symm.trans
        (congrArg (fun p => SSet.π₀.mk (g.app _ p)) (Subsingleton.elim m₀ m))).trans hm) rfl
  have hT : {y | Transports a y ((overFibreMap f v).app _ x)} =
      reached (g ≫ overFibreMap f u₀) := by
    refine Set.ext fun y => ⟨hY y, fun ⟨m, hm⟩ => ?_⟩
    have hz : Transports a (g.app _ m) x :=
      (Set.ext_iff.1 hS (g.app _ m)).2 (HigherCat.app_mem_reached g m)
    exact (hz.map f).congr hY' hm rfl
  have key : ∀ (S : Set _) (T : Set _), S = reached g → T = reached (g ≫ overFibreMap f u₀) →
      ∀ h : ∀ z ∈ S, (overFibreMap f u₀).app _ z ∈ T,
        HigherCat.IsWeakEquivalence (restrictFull (S := S) (T := T) (overFibreMap f u₀) h) := by
    rintro _ _ rfl rfl h
    exact hw
  exact key _ _ hS hT _

end InfinityCat

end
