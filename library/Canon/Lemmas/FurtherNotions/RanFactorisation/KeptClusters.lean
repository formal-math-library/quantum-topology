import Canon.Lemmas.LanglandsTheory.Family.LiftsAlongParts
import Canon.Lemmas.FurtherNotions.RanFactorisation.ClusterOperad

/-!
# Operators that keep the clusters of some positions

An operator may forget positions and keep the clusters of the others.  The maps between its parts do
the same, so they do not change the clusters of outputs.

## Main definitions and results

* `FurtherNotions.ClusterOperad.KeepsClusters`: the operator forgets positions and keeps clusters.
* `FurtherNotions.ClusterOperad.KeepsClusters.output_map_eq`: the clusters of outputs.
-/

universe u

open CategoryTheory InfinityCat LanglandsTheory

noncomputable section

namespace FurtherNotions

/-- A partial surjection that matches clusters with the same number is trivial. -/
theorem ClusterNumber.exists_eq_eqToHom {m n : ClusterNumber.{u}} (p : m ⟶ n)
    (h : m.last = n.last) (hp : ∀ c d, p.GoesTo c d ↔ c.1 = d.1) : ∃ e : m = n, p = eqToHom e := by
  obtain ⟨m⟩ := m
  obtain ⟨n⟩ := n
  obtain rfl : m = n := h
  exact ⟨rfl, Hom.ext (funext fun c => funext fun d => propext ((hp c d).trans Fin.val_inj))⟩

namespace ClusterOperad

variable {X Y : ClusterOperad.{u}}

/-- An operator forgets positions and keeps the clusters of the others. -/
structure KeepsClusters (f : X ⟶ Y) : Prop where
  last_eq {a b} : Hom.index f a = some b → Y.last b = X.last a
  origin_eq_iff {a b} : Hom.index f a = some b → ∀ {c c'},
    Hom.origin f ⟨b, c⟩ = ⟨a, c'⟩ ↔ c.1 = c'.1

/-- The identity keeps all clusters. -/
theorem keepsClusters_id (X : ClusterOperad.{u}) : KeepsClusters (𝟙 X) where
  last_eq h := congrArg X.last (Option.some_injective _ h).symm
  origin_eq_iff {a b} h c c' := by
    obtain rfl : a = b := Option.some_injective _ h
    exact ⟨fun h' => congrArg Fin.val (eq_of_heq (Sigma.mk.inj h').2), fun h' =>
      congrArg (Sigma.mk a) (Fin.ext h')⟩

theorem keepsClusters_eqToHom (h : X = Y) : KeepsClusters (eqToHom h) := by
  subst h
  exact keepsClusters_id X

variable {ρ ρ' : Operation toFinPtd.{u}} {f : ρ ⟶ ρ'}

/-- **The clusters of the output do not change** along operators that keep clusters. -/
theorem KeepsClusters.output_map_eq (h : KeepsClusters f.post) :
    ∃ e : output.obj ρ = output.obj ρ', output.map f = eqToHom e :=
  ClusterNumber.exists_eq_eqToHom _ (h.last_eq f.map_root) fun _ _ => h.origin_eq_iff f.map_root

/-- They do not change with the inputs. -/
theorem output_map_eq (f : ρ ⟶ ρ') (h : ρ'.tgt = ρ.tgt) (hf : f.post = eqToHom h) :
    ∃ e : output.obj ρ = output.obj ρ', output.map f = eqToHom e :=
  KeepsClusters.output_map_eq (hf ▸ keepsClusters_eqToHom h)

/-- The maps between the parts of an operator that keeps clusters keep clusters. -/
theorem KeepsClusters.post_of_isPartArrow {g : X ⟶ Y} (hg : KeepsClusters g)
    {a : Arrow (Operation toFinPtd.{u})} (ha : IsPartArrow (ComposableArrows.mk₁ g) a) :
    KeepsClusters a.hom.post := by
  obtain ⟨x, y, h, rfl⟩ := ha
  have key : ∀ {i j : Fin 2} (h : i ≤ j),
      KeepsClusters ((ComposableArrows.mk₁ g).map (homOfLE h)) := fun {i j} h => by
    rcases h.eq_or_lt with rfl | hlt
    · exact (ComposableArrows.mk₁ g).map_id i ▸ keepsClusters_id _
    · obtain ⟨rfl, rfl⟩ := (by decide : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1) i j hlt
      exact hg
  exact key h.last_le

end ClusterOperad

end FurtherNotions

end
