import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.Family
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.StableNeighbourhood

/-!
# Schemes with stable affine neighbourhoods are glued from diagrams of graded rings

A smooth separated scheme with an action of the multiplicative group that is covered by stable
affine opens is covered by finitely many of them that meet in basic opens. So it is glued, with its
action, from a diagram of graded rings.

## Main results

* `FurtherTheory.EquivariantSheaf.exists_cover_basicOpen_eq_inf`: the cover.
* `FurtherTheory.EquivariantSheaf.exists_isModHom_of_isLocallyLinearAction`: the diagram.
-/

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe u

namespace FurtherTheory.EquivariantSheaf

variable {X : Scheme.{u}}

/-- If an affine open meets another open in a basic open, it also meets the basic opens of that
open in basic opens. -/
theorem exists_basicOpen_eq_inf {W U : X.Opens} (hW : IsAffineOpen W) {g : Γ(X, W)}
    (hg : X.basicOpen g = W ⊓ U) (f : Γ(X, U)) :
    ∃ g' : Γ(X, W), X.basicOpen g' = W ⊓ X.basicOpen f := by
  have hU : X.basicOpen g ≤ U := hg.le.trans inf_le_right
  have := hW.isLocalization_basicOpen g
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g (X.presheaf.map (homOfLE hU).op f)
  have h1 : X.basicOpen g ⊓ X.basicOpen a = X.basicOpen g ⊓ X.basicOpen f := by
    have h2 := X.basicOpen_res a (homOfLE (X.basicOpen_le g)).op
    have h3 := X.basicOpen_res f (homOfLE hU).op
    rw [← h2, ← h3]
    refine (congrArg X.basicOpen ha.symm).trans ((X.basicOpen_mul _ _).trans ?_)
    refine inf_eq_left.2 ((X.basicOpen_le _).trans ?_)
    exact (X.basicOpen_of_isUnit ((IsLocalization.Away.algebraMap_isUnit g).pow n)).ge
  refine ⟨g * a, ?_⟩
  rw [X.basicOpen_mul, h1, hg, inf_assoc, inf_eq_right.2 (X.basicOpen_le f)]

/-- A compact scheme is covered by finitely many members of a family of neighbourhoods. -/
theorem exists_fin_iSup_eq_top [CompactSpace X] {U : X → X.Opens} (hU : ∀ x, x ∈ U x) :
    ∃ (n : ℕ) (y : Fin n → X), ⨆ i, U (y i) = ⊤ := by
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => (U x : Set X))
    fun x => (U x).isOpen.mem_nhds (hU x)
  refine ⟨t.card, fun i => t.equivFin.symm i, top_unique fun x _ => ?_⟩
  obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ x))
  exact Opens.mem_iSup.2 ⟨t.equivFin ⟨y, hy⟩,
    (congrArg (fun y : t => x ∈ U y) (t.equivFin.symm_apply_apply ⟨y, hy⟩)).mpr hx⟩

/-- **A cover by affine opens that meet in basic opens.** Let the affine opens with a property cover
a compact scheme, and let them have small basic opens with the property which meet finitely many
given ones in basic opens. Then finitely many of them cover and meet in basic opens. -/
theorem exists_cover_basicOpen_eq_inf [CompactSpace X] {S : X.Opens → Prop}
    (hcov : ∀ x, ∃ U, x ∈ U ∧ IsAffineOpen U ∧ S U)
    (hloc : ∀ {U : X.Opens}, IsAffineOpen U → S U → ∀ {x}, x ∈ U → ∀ {n : ℕ} {V : Fin n → X.Opens},
      (∀ i, IsAffineOpen (V i)) → (∀ i, S (V i)) → ∃ f : Γ(X, U), x ∈ X.basicOpen f ∧
        S (X.basicOpen f) ∧ ∀ i, ∃ g : Γ(X, X.basicOpen f), X.basicOpen g = X.basicOpen f ⊓ V i) :
    ∃ (n : ℕ) (W : Fin n → X.Opens), (∀ i, IsAffineOpen (W i)) ∧ (∀ i, S (W i)) ∧ ⨆ i, W i = ⊤ ∧
      ∀ i j, ∃ g : Γ(X, W i), X.basicOpen g = W i ⊓ W j := by
  choose U hxU hU hS using hcov
  obtain ⟨m, y, hy⟩ := exists_fin_iSup_eq_top hxU
  choose k hk using fun x => Opens.mem_iSup.1 (hy.ge (Opens.mem_top x))
  choose f hxf hSf hf using fun x => hloc (hU (y (k x))) (hS _) (hk x)
    (V := fun i => U (y i)) (fun i => hU _) fun i => hS _
  obtain ⟨n, z, hz⟩ := exists_fin_iSup_eq_top hxf
  refine ⟨n, fun i => X.basicOpen (f (z i)), fun i => (hU _).basicOpen _, fun i => hSf _, hz,
    fun i j => ?_⟩
  obtain ⟨g, hg⟩ := hf (z i) (k (z j))
  exact exists_basicOpen_eq_inf ((hU _).basicOpen _) hg (f (z j))

/-- **A smooth variety with an action of `ℂˣ` that is locally linear is glued from a diagram.** -/
theorem exists_isModHom_of_isLocallyLinearAction {X : Over (Spec (.of ℂ))}
    [ModObj multiplicativeGroup X] [Smooth X.hom] [IsSeparated X.hom] [CompactSpace X.left]
    (h : IsLocallyLinearAction multiplicativeGroup X) :
    ∃ (ι : Type) (Y : GradedRingDiagram {s : Finset ι // s.Nonempty}) (_ : IsSmoothVariety Y)
      (e : overScheme Y ≅ X), IsModHom multiplicativeGroup e.hom := by
  obtain ⟨n, W, hW, hs, htop, hinf⟩ := exists_cover_basicOpen_eq_inf
    (S := fun U => IsStableOpen multiplicativeGroup U)
    (fun x => let ⟨U, hU, hx, hs⟩ := h x; ⟨U, hx, hU, hs⟩)
    fun hU hs _ hy _ V hV hsV => exists_stable_basicOpen hU hs V hV hsV hy
  let W' : Option (Fin n) → X.left.Opens := fun i => i.elim ⊥ W
  have hW' : ∀ i, IsAffineOpen (W' i) := by
    rintro (_ | i)
    exacts [isAffineOpen_bot _, hW i]
  have hs' : ∀ i, IsStableOpen multiplicativeGroup (W' i) := by
    rintro (_ | i)
    exacts [fun _ hx => hx.elim, hs i]
  have hinf' : ∀ i j, ∃ g : Γ(X.left, W' i), X.left.basicOpen g = W' i ⊓ W' j := by
    rintro (_ | i) (_ | j)
    exacts [⟨0, (Scheme.basicOpen_zero _ _).trans (bot_inf_eq _).symm⟩,
      ⟨0, (Scheme.basicOpen_zero _ _).trans (bot_inf_eq _).symm⟩,
      ⟨0, (Scheme.basicOpen_zero _ _).trans (inf_bot_eq _).symm⟩, hinf i j]
  have := isSmoothVariety_familyDiagram hW' hs' hinf'
  obtain ⟨e, he⟩ := exists_isModHom_familyDiagram hW' hs'
    ((iSup_option W').trans ((bot_sup_eq _).trans htop))
  exact ⟨_, _, this, e, he⟩

end FurtherTheory.EquivariantSheaf
