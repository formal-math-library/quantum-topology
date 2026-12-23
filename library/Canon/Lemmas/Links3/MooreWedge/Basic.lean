/-
Properties of wedges of Moore spectra of cyclic groups.
-/
import Canon.Lemmas.BoxMap.WedgeMap
import Canon.Lemmas.Links3.CyclicMoore.WellPointed
import Canon.Lemmas.Links3.MooreWedge.Cohomology
import Canon.Published3.StableHomotopy.MooreWedge

/-!
# Wedges of Moore spectra

A wedge of one suspended Moore space is a formal suspension of the Moore space, the reduced
cohomology of a wedge is the product of those of the summands, and the square `Sq²` vanishes.

## Main results

* `Published3.MooreWedge.stablyEquivalent_single`: one summand.
* `Published3.MooreWedge.nonempty_reducedCohomology`: the reduced cohomology.
* `Published3.MooreWedge.sq_two_eq_zero`: the vanishing of `Sq²`.
* `Published3.MooreWedge.isWedgeOfMooreSpectra_of_homeomorph`: wedges of spheres.
-/

open CategoryTheory Limits AlgebraicTopology Topology

universe u v w

noncomputable section

namespace Published3.MooreWedge

/-- A wedge with one summand is the `(N - d)`-fold formal suspension of the Moore space. -/
theorem stablyEquivalent_single (m N : ℕ) (d : ℤ) :
    (mooreWedge (r := 1) (fun _ => m) (fun _ => N) d).StablyEquivalent
      ⟨cyclicMooreSpace m, N - d⟩ := by
  have h := CyclicMoore.stablyEquivalent_iWedge (fun _ : Fin 1 =>
    (PointedTopCat.iteratedSuspension N).obj (cyclicMooreSpace m)) (-d)
  have h' := FormalSuspension.stablyEquivalent_iteratedSuspension (cyclicMooreSpace m) N (-d)
  rw [neg_add_eq_sub] at h'
  exact h.trans h'

variable {r : ℕ} (m N : Fin r → ℕ) (d : ℤ)

/-- The suspended Moore spaces of the summands are well-pointed. -/
theorem isWellPointed_suspension (a : Fin r) :
    ((PointedTopCat.iteratedSuspension (N a)).obj (cyclicMooreSpace (m a))).IsWellPointed :=
  (CyclicMoore.isWellPointed (m a)).iteratedSuspension (N a)

/-- **The reduced cohomology of a wedge of Moore spectra** is the product of those of the
summands. -/
theorem nonempty_reducedCohomology (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A]
    [Module R A] (i : ℤ) : Nonempty ((mooreWedge m N d).reducedCohomology R A i ≃ₗ[R]
      ∀ a, (⟨cyclicMooreSpace (m a), N a - d⟩ :
        FormalSuspension.{0}).reducedCohomology R A i) := by
  have hs : ∀ a, Nonempty ((⟨(PointedTopCat.iteratedSuspension (N a)).obj
      (cyclicMooreSpace (m a)), -d⟩ : FormalSuspension.{0}).reducedCohomology R A i ≃ₗ[R]
      (⟨cyclicMooreSpace (m a), N a - d⟩ : FormalSuspension.{0}).reducedCohomology R A i) := by
    intro a
    have h := FormalSuspension.stablyEquivalent_iteratedSuspension (cyclicMooreSpace (m a)) (N a)
      (-d)
    rw [neg_add_eq_sub] at h
    exact h.nonempty_reducedCohomology_linearEquiv R A (isWellPointed_suspension m N a)
      (CyclicMoore.isWellPointed (m a)) i
  let X : Fin r → PointedTopCat.{0} := fun a =>
    (PointedTopCat.iteratedSuspension (N a)).obj (cyclicMooreSpace (m a))
  let e₁ : (mooreWedge m N d).reducedCohomology R A i ≃ₗ[R]
      ∀ a, (⟨X a, -d⟩ : FormalSuspension.{0}).reducedCohomology R A i :=
    (LinearEquiv.piCongrRight fun k : {k : ℕ // (k : ℤ) + -d = i} =>
      LinearEquiv.ofBijective _ (bijective_restrict X R A k (isWellPointed_suspension m N))).trans
      { toFun := fun c a k => c k a
        invFun := fun c k a => c a k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact ⟨e₁.trans (LinearEquiv.piCongrRight fun a => (hs a).some)⟩

/-- The square `Sq²` of a suspended Moore space relative to the base point is zero. -/
theorem steenrodSq_two_suspension (m N : ℕ) {l k : ℕ} (hlk : l + 2 = k)
    (c : relativeCohomology (ZMod 2)
      ((PointedTopCat.iteratedSuspension N).obj (cyclicMooreSpace m)).right (ZMod 2)
      {((PointedTopCat.iteratedSuspension N).obj (cyclicMooreSpace m)).pt} l) :
    steenrodSq 2 {((PointedTopCat.iteratedSuspension N).obj (cyclicMooreSpace m)).pt} hlk c =
      0 := by
  subst hlk
  by_contra hc
  obtain ⟨x, hx⟩ := FormalSuspension.exists_sq_ne_zero 2
    ⟨(PointedTopCat.iteratedSuspension N).obj (cyclicMooreSpace m), 0⟩ (i := l) (add_zero _)
    ⟨c, hc⟩
  obtain ⟨G, _, n, hG⟩ := CyclicMoore.exists_isMooreSpace m
  obtain ⟨e, he⟩ := FormalSuspension.StablyEquivalent.exists_linearEquiv_sq
    ((CyclicMoore.isWellPointed m).iteratedSuspension N) (CyclicMoore.isWellPointed m)
    (FormalSuspension.stablyEquivalent_iteratedSuspension (cyclicMooreSpace m) N 0)
  have hz : FormalSuspension.sq 2 (⟨cyclicMooreSpace m, 0 + N⟩ : FormalSuspension.{0}) l = 0 :=
    FormalSuspension.sq_eq_zero_of_forall_steenrodSq 2
      (fun h y => by rw [hG.steenrodSq_two_eq_zero, LinearMap.zero_apply]) _
  refine hx ((e (l + (2 : ℕ))).injective ?_)
  rw [he, hz, LinearMap.zero_apply, map_zero]

/-- A Steenrod square that is zero on the summands is zero on the wedge. -/
theorem steenrodSq_two_iWedge {J : Type} (X : J → PointedTopCat.{0})
    (hX : ∀ j, (X j).IsWellPointed) {l k : ℕ} (hlk : l + 2 = k)
    (h : ∀ j (c : relativeCohomology (ZMod 2) (X j).right (ZMod 2) {(X j).pt} l),
      steenrodSq 2 {(X j).pt} hlk c = 0)
    (c : relativeCohomology (ZMod 2) (PointedTopCat.iWedge X).right (ZMod 2)
      {(PointedTopCat.iWedge X).pt} l) :
    steenrodSq 2 {(PointedTopCat.iWedge X).pt} hlk c = 0 := by
  refine PointedTopCat.eq_zero_of_forall_pointedMap_ι_eq_zero (ZMod 2) (ZMod 2) hX fun j => ?_
  rw [relativeCohomology.pointedMap, map_steenrodSq, h]

/-- The square `Sq²` of the wedge of suspended Moore spaces is zero. -/
theorem steenrodSq_two_mooreWedge {l k : ℕ} (hlk : l + 2 = k)
    (c : relativeCohomology (ZMod 2) (mooreWedge m N d).space.right (ZMod 2)
      {(mooreWedge m N d).space.pt} l) :
    steenrodSq 2 {(mooreWedge m N d).space.pt} hlk c = 0 :=
  steenrodSq_two_iWedge
    (fun a => (PointedTopCat.iteratedSuspension (N a)).obj (cyclicMooreSpace (m a)))
    (isWellPointed_suspension m N) hlk
    (fun a c => steenrodSq_two_suspension (m a) (N a) hlk c) c

/-- **The square `Sq²` vanishes on wedges of Moore spectra.** -/
theorem sq_two_eq_zero {E : FormalSuspension.{0}} (hE : E.space.IsWellPointed)
    (h : IsWedgeOfMooreSpectra E) (i : ℤ) : FormalSuspension.sq 2 E i = 0 := by
  obtain ⟨r, m, N, d, h⟩ := h
  have hF : (mooreWedge m N d).space.IsWellPointed :=
    PointedTopCat.IsWellPointed.iWedge (isWellPointed_suspension m N)
  obtain ⟨e, he⟩ := FormalSuspension.StablyEquivalent.exists_linearEquiv_sq hE hF h
  have hz : FormalSuspension.sq 2 (mooreWedge m N d) i = 0 :=
    FormalSuspension.sq_eq_zero_of_forall_steenrodSq 2
      (fun hlk c => steenrodSq_two_mooreWedge m N d hlk c) _
  refine LinearMap.ext fun x => (e (i + (2 : ℕ))).injective ?_
  rw [he, hz, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- **Wedges of spheres.**  A formal suspension of a finite wedge of spheres of one dimension is a
wedge of Moore spectra. -/
theorem isWedgeOfMooreSpectra_of_homeomorph {X : Type} [Finite X] {k : ℕ}
    (E : FormalSuspension.{0}) (e : BoxMap.Wedge X k ≃ₜ E.space.right)
    (he : e BoxMap.Wedge.base = E.space.pt) : IsWedgeOfMooreSpectra E := by
  obtain ⟨e', he'⟩ := CyclicMoore.exists_homeomorph_wedge (Fin (Nat.card X))
  have h₁ := E.stablyEquivalent_of_homeomorph_wedge e he
  have h₂ := (mooreWedge (r := Nat.card X) (fun _ => 0) (fun _ => 0)
    (2 - (E.degree + k))).stablyEquivalent_of_homeomorph_wedge (X := Fin (Nat.card X)) (m := 2)
    e'.symm (e'.symm_apply_eq.2 he'.symm)
  have h₃ : (⟨BoxMap.Wedge.pointed X 0, E.degree + k⟩ : FormalSuspension.{0}).StablyEquivalent
      ⟨BoxMap.Wedge.pointed (Fin (Nat.card X)) 0, -(2 - (E.degree + k)) + (2 : ℕ)⟩ :=
    FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv (by push_cast; ring)
      (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph
        (BoxMap.Wedge.homeomorphOfEquiv (Finite.equivFin X)) rfl)
  exact ⟨_, _, _, _, (h₁.trans h₃).trans h₂.symm⟩

end Published3.MooreWedge

end
