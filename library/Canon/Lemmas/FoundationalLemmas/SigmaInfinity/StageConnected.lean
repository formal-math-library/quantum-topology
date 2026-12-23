import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.InfinityCat.EilenbergMacLaneSquares

/-!
# The stages of positive degree are connected

A cocycle of positive degree on a point is a coboundary and cochains contract, so any two points
of a stage `n + 1` are homotopic: the stage has one class of points in the homotopy category of
spaces.

## Main results

* `FoundationalLemmas.SigmaInfinity.nonempty_homotopy_stage_succ`
* `FoundationalLemmas.SigmaInfinity.homotopyHom_eq_of_stage_succ`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
  SSet.cofreeCochains
open InfinityCat.EilenbergMacLaneSquares (stage)

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

/-- Any two maps from the point into a stage of positive degree are homotopic. -/
theorem nonempty_homotopy_stage_succ (A : Type u) [AddCommGroup A] (n : ℕ)
    (f g : (Δ[0] : SSet.{u}) ⟶ cocycleSpace A (n + 1) ⊗ allDegrees A) :
    Nonempty (SSet.Homotopy f g) := by
  have hz : ∀ h : (Δ[0] : SSet.{u}) ⟶ cocycleSpace A (n + 1),
      ∃ e, coboundary e = pullCochain h cocycleSpace.gen := fun h =>
    exists_coboundary_eq_of_stdSimplex _ (cocycleSpace.coboundary_pullCochain_gen h)
  obtain ⟨e, he⟩ := hz (f ≫ fst _ _)
  obtain ⟨e', he'⟩ := hz (g ≫ fst _ _)
  let p : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[0] := fst _ _
  let F : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ cocycleSpace A (n + 1) := cocycleSpace.lift
    (coboundary (pullCochain p e + coneCochain (e' - e))) (coboundary_coboundary _)
  let G : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ allDegrees A := cofreeCochains.lift fun i =>
    pullCochain p (pullCochain (f ≫ snd _ _) (gen i)) +
      coneCochain (pullCochain (g ≫ snd _ _) (gen i) - pullCochain (f ≫ snd _ _) (gen i))
  have hadd : ∀ {X Y : SSet.{u}} (k : X ⟶ Y) {m : ℕ} (c d : Y _⦋m⦌ → A),
      pullCochain k (c + d) = pullCochain k c + pullCochain k d  := fun {_ _} _ {_} _ _ => rfl
  have hp₀ : ∀ {m : ℕ} (c : (Δ[0] : SSet.{u}) _⦋m⦌ → A),
      pullCochain ι₀ (pullCochain p c) = c := fun c => by
    rw [← pullCochain_comp, ι₀_fst, pullCochain_id]
  have hp₁ : ∀ {m : ℕ} (c : (Δ[0] : SSet.{u}) _⦋m⦌ → A),
      pullCochain ι₁ (pullCochain p c) = c := fun c => by
    rw [← pullCochain_comp, ι₁_fst, pullCochain_id]
  have h₀ : ι₀ ≫ CartesianMonoidalCategory.lift F G = f := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst]
      refine cocycleSpace.hom_ext ?_
      rw [pullCochain_comp, cocycleSpace.pullCochain_lift, ← coboundary_pullCochain, hadd, hp₀,
        pullCochain_ι₀_coneCochain, add_zero, he]
    · rw [Category.assoc, lift_snd]
      refine cofreeCochains.hom_ext fun i => ?_
      rw [pullCochain_comp, cofreeCochains.pullCochain_lift, hadd, hp₀,
        pullCochain_ι₀_coneCochain, add_zero]
  have h₁ : ι₁ ≫ CartesianMonoidalCategory.lift F G = g := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst]
      refine cocycleSpace.hom_ext ?_
      rw [pullCochain_comp, cocycleSpace.pullCochain_lift, ← coboundary_pullCochain, hadd, hp₁,
        pullCochain_ι₁_coneCochain, add_sub_cancel, he']
    · rw [Category.assoc, lift_snd]
      refine cofreeCochains.hom_ext fun i => ?_
      rw [pullCochain_comp, cofreeCochains.pullCochain_lift, hadd, hp₁,
        pullCochain_ι₁_coneCochain, add_sub_cancel]
  exact ⟨{ h := CartesianMonoidalCategory.lift F G
           h₀ := h₀
           h₁ := h₁
           rel := by ext m ⟨⟨y, hy⟩, t⟩ <;> exact hy.elim }⟩

/-- A stage of positive degree has one homotopy class of points. -/
theorem homotopyHom_eq_of_stage_succ (A : Type u) [AddCommGroup A] (n : ℕ)
    (a b : Edge (X := kanComplexNerve.{u}) kanComplexNerve.point.{u}
      (CoherentNerve.vertexOf (stage A (n + 1)))) : homotopyHom a = homotopyHom b := by
  have hp : kanComplexNerve.point.{u} = CoherentNerve.vertexOf SpacesProduct.pointKan.{u} :=
    SpacesPoint.vertex_ext _ _ rfl
  have key : homotopyHom (a.ofEq hp rfl) = homotopyHom (b.ofEq hp rfl) := by
    obtain ⟨f, hf⟩ := SpacesProduct.exists_edgeOfHom_eq (a.ofEq hp rfl)
    obtain ⟨g, hg⟩ := SpacesProduct.exists_edgeOfHom_eq (b.ofEq hp rfl)
    rw [← hf, ← hg]
    exact DerivedGeometry.homotopyHom_edgeOfHom_eq_of_homotopy
      (nonempty_homotopy_stage_succ A n f.hom g.hom).some
  have down : ∀ {x : kanComplexNerve.{u} _⦋0⦌} (c d : Edge kanComplexNerve.point.{u}
      (CoherentNerve.vertexOf (stage A (n + 1)))) (h : kanComplexNerve.point.{u} = x),
      homotopyHom (c.ofEq h rfl) = homotopyHom (d.ofEq h rfl) → homotopyHom c = homotopyHom d := by
    rintro x c d rfl e
    exact e
  exact down a b hp key

end FoundationalLemmas.SigmaInfinity
