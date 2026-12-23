/-
Homotopies of homotopy colimits through strict maps of diagrams.
-/
import Canon.Lemmas.HomotopyCoherent.HocolimMap
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic

/-!
# Homotopies of homotopy colimits through strict maps

A family of strict maps from a homotopy coherent diagram `F` to itself that depends continuously
on a time in `[0, 1]` induces a homotopy of maps of the homotopy colimit of `F`. More generally,
a family of maps out of the homotopy colimit that is given on the pieces by maps depending
continuously on a parameter of a locally compact space is continuous in the parameter and the
point together.

As an application, let `α : F → P` and `β : P → F` be strict maps of diagrams such that the
composite `β ∘ α` is joined to the identity of `F` by a homotopy through strict maps. If the
homotopy colimit of `P` is contracted to its base point by a homotopy that fixes the base
point, so is the homotopy colimit of `F`.

## Main results

* `HomotopyCoherentDiagram.Hocolim.continuous_lift_prod`: maps out of the product of a locally
  compact space and a homotopy colimit.
* `HomotopyCoherentDiagram.Hocolim.exists_homotopy_of_strict`: the homotopy of the homotopy
  colimit induced by a homotopy through strict maps.
* `HomotopyCoherentDiagram.Hocolim.exists_contraction_of_strictMap`: the contraction of the
  homotopy colimit of a diagram that is a retract, up to a homotopy through strict maps, of a
  diagram with a contractible homotopy colimit.
-/

universe v u w w'

open CategoryTheory

namespace HomotopyCoherentDiagram

namespace Hocolim

variable {C : Type u} [Category.{v} C] {X : C → Type w} {X' : C → Type w'}
  [∀ c, TopologicalSpace (X c)] [∀ c, TopologicalSpace (X' c)]
  {pt : ∀ c, X c} {pt' : ∀ c, X' c}
  {F : HomotopyCoherentDiagram X pt} {P : HomotopyCoherentDiagram X' pt'}

/-- **Maps out of the product of a locally compact space and a homotopy colimit.** Let `T` be a
locally compact space. A family, indexed by `T`, of maps out of the homotopy colimit, each given
by a point `z₀ τ` and by functions `φ τ` on the pieces, is continuous in the parameter and the
point together if `z₀` is continuous and the functions on the pieces are continuous in the
parameter and the point of the piece together. -/
theorem continuous_lift_prod {T : Type*} {Z : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace Z] (z₀ : T → Z)
    (φ : T → ∀ ⦃x y : C⦄ (p : Quiver.Path x y), (Fin p.length → unitInterval) → X x → Z)
    (hφ : ∀ τ c c', HocolimRel F c c' → cellsLift (z₀ τ) (φ τ) c = cellsLift (z₀ τ) (φ τ) c')
    (hz : Continuous z₀)
    (hc : ∀ ⦃x y : C⦄ (p : Quiver.Path x y),
      Continuous fun q : T × ((Fin p.length → unitInterval) × X x) => φ q.1 p q.2.1 q.2.2) :
    Continuous fun q : T × (Hocolim F).right => lift F (z₀ q.1) (φ q.1) (hφ q.1) q.2 := by
  have hcell : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (t : Fin p.length → unitInterval) (a : X x),
      Continuous fun τ => φ τ p t a := fun x y p t a =>
    (hc p).comp (Continuous.prodMk_left (t, a))
  let ψ : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), (Fin p.length → unitInterval) → X x → C(T, Z) :=
    fun x y p t a => ⟨fun τ => φ τ p t a, hcell p t a⟩
  have hψ : ∀ c c', HocolimRel F c c' →
      cellsLift (⟨z₀, hz⟩ : C(T, Z)) ψ c = cellsLift ⟨z₀, hz⟩ ψ c' := by
    intro c c' h
    ext τ
    have key : ∀ c, (cellsLift (⟨z₀, hz⟩ : C(T, Z)) ψ c) τ = cellsLift (z₀ τ) (φ τ) c := by
      rintro (_ | ⟨⟨x, y, p⟩, t, a⟩) <;> rfl
    rw [key, key]
    exact hφ τ c c' h
  have hΦ : Continuous (lift F (⟨z₀, hz⟩ : C(T, Z)) ψ hψ) :=
    continuous_lift F _ _ _ fun x y p =>
      ContinuousMap.continuous_of_continuous_uncurry _
        ((hc p).comp (continuous_snd.prodMk continuous_fst))
  have h2 : Continuous fun q : T × (Hocolim F).right =>
      (lift F (⟨z₀, hz⟩ : C(T, Z)) ψ hψ q.2) q.1 :=
    (ContinuousMap.continuous_uncurry_of_continuous ⟨_, hΦ⟩).comp continuous_swap
  refine h2.congr ?_
  rintro ⟨τ, z⟩
  induction z using induction_on F with
  | base => rfl
  | mk p t a => rfl

/-- **The homotopy of a homotopy colimit induced by a homotopy through strict maps.** Let `φ` be
a family of maps `[0, 1] × F c → F c` that keep the base points and commute, at every time,
with the maps of the diagram `F`. Then the maps of the homotopy colimit of `F` induced at the
times `u` form a homotopy: there is a map on `[0, 1] × hocolim F` that sends the time `u` and
the point `(fₙ, …, f₁; t₁, …, tₙ; a)` to the point `(fₙ, …, f₁; t₁, …, tₙ; φ (u, a))`, and keeps
the base point at every time. -/
theorem exists_homotopy_of_strict (φ : ∀ c, C(unitInterval × X c, X c))
    (hpt : ∀ c u, φ c (u, pt c) = pt c)
    (hmap : ∀ (u : unitInterval) {x y : C} (p : Quiver.Path x y)
      (t : Fin (p.length - 1) → unitInterval) (a : X x),
      F.map p (t, φ x (u, a)) = φ y (u, F.map p (t, a))) :
    ∃ H : C(unitInterval × (Hocolim F).right, (Hocolim F).right),
      (∀ (u : unitInterval) {x y : C} (p : Quiver.Path x y) (t : Fin p.length → unitInterval)
        (a : X x), H (u, mk F p t a) = mk F p t (φ x (u, a))) ∧
      ∀ u, H (u, (Hocolim F).pt) = (Hocolim F).pt := by
  let σ : unitInterval → StrictMap F F := fun u =>
    ⟨fun c => (φ c).comp ((ContinuousMap.const _ u).prodMk (ContinuousMap.id _)),
      fun c => hpt c u, fun p t a => hmap u p t a⟩
  refine ⟨⟨fun q => map (σ q.1) q.2, ?_⟩, fun u x y p t a => rfl, fun u => rfl⟩
  exact continuous_lift_prod (fun _ => (Hocolim F).pt)
    (fun u x y p t a => mk F p t (φ x (u, a)))
    (fun u => cellsLift_map_eq_of_hocolimRel (σ u)) continuous_const fun x y p =>
      (continuous_mk F p).comp ((continuous_fst.comp continuous_snd).prodMk
        ((φ x).continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))

/-- **A retract, up to a homotopy through strict maps, of a diagram with a contractible
homotopy colimit.** Let `α : F → P` and `β : P → F` be strict maps of homotopy coherent
diagrams, and let `φ` be a homotopy through strict maps of `F`, fixing the base points, from
the identity to `β ∘ α`. If the homotopy colimit of `P` is contracted to its base point by a
homotopy that fixes the base point, then so is the homotopy colimit of `F`: first by the
homotopy induced by `φ`, then by the contraction of the homotopy colimit of `P` between the
maps induced by `α` and `β`. -/
theorem exists_contraction_of_strictMap (α : StrictMap F P) (β : StrictMap P F)
    (φ : ∀ c, C(unitInterval × X c, X c)) (hφ0 : ∀ c a, φ c (0, a) = a)
    (hφ1 : ∀ c a, φ c (1, a) = β.toFun c (α.toFun c a)) (hφpt : ∀ c u, φ c (u, pt c) = pt c)
    (hφmap : ∀ (u : unitInterval) {x y : C} (p : Quiver.Path x y)
      (t : Fin (p.length - 1) → unitInterval) (a : X x),
      F.map p (t, φ x (u, a)) = φ y (u, F.map p (t, a)))
    (K : C(unitInterval × (Hocolim P).right, (Hocolim P).right)) (hK0 : ∀ z, K (0, z) = z)
    (hK1 : ∀ z, K (1, z) = (Hocolim P).pt) (hKpt : ∀ u, K (u, (Hocolim P).pt) = (Hocolim P).pt) :
    ∃ K' : C(unitInterval × (Hocolim F).right, (Hocolim F).right),
      (∀ z, K' (0, z) = z) ∧ (∀ z, K' (1, z) = (Hocolim F).pt) ∧
        ∀ u, K' (u, (Hocolim F).pt) = (Hocolim F).pt := by
  obtain ⟨H, hH, hHpt⟩ := exists_homotopy_of_strict φ hφpt hφmap
  have hH0 : ∀ z, H (0, z) = z := fun z => by
    induction z using induction_on F with
    | base => exact hHpt 0
    | mk p t a => rw [hH, hφ0]
  have hH1 : ∀ z, H (1, z) = map β (map α z) := fun z => by
    induction z using induction_on F with
    | base => exact hHpt 1
    | mk p t a =>
      rw [hH, hφ1]
      rfl
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id (Hocolim F).right)
      ((map β).comp (map α)) :=
    { toContinuousMap := H
      map_zero_left := hH0
      map_one_left := hH1 }
  let H₂ : ContinuousMap.Homotopy ((map β).comp (map α))
      (ContinuousMap.const (Hocolim F).right (Hocolim F).pt) :=
    { toContinuousMap := (map β).comp
        (K.comp (ContinuousMap.fst.prodMk ((map α).comp ContinuousMap.snd)))
      map_zero_left := fun z => congrArg (map β) (hK0 _)
      map_one_left := fun z => (congrArg (map β) (hK1 _)).trans (map_pt β) }
  refine ⟨(H₁.trans H₂).toContinuousMap, fun z => (H₁.trans H₂).apply_zero z,
    fun z => (H₁.trans H₂).apply_one z, fun u => ?_⟩
  have h := ContinuousMap.Homotopy.trans_apply H₁ H₂ (u, (Hocolim F).pt)
  refine h.trans ?_
  split_ifs
  · exact hHpt _
  · exact (congrArg (map β) ((congrArg (fun z => K (_, z)) (map_pt α)).trans (hKpt _))).trans
      (map_pt β)

end Hocolim

end HomotopyCoherentDiagram
