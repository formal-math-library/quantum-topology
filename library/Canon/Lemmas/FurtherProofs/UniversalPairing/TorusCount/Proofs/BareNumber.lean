/-
The number of bare tori of a manifold that is cut along a surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceTori

/-!
# The number of bare tori

A closed three-manifold is cut into two parts along a surface.  The number of its bare tori is the
sum of the numbers of inner tori of the two parts, the number of thin pairs of one part and the
number of the tori of the surface without classes at their sides.

## Main results

* `UniversalPairing.IsSurfaceTree.ncard_bare`: the number of bare tori.
-/

open SimpleGraph MulAction Function Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

attribute [local instance] conjSubgroup

variable {Γ V : Type*} [Group Γ] [MulAction Γ V] {T : SimpleGraph V}
  {J : Type*} {L : J → Type*} [∀ t, Group (L t)] {θ : ∀ t, L t →* Γ} {p q : J → V}
  {G E G' E' : Type*} [Group G] [MulAction G E] [Group G'] [MulAction G' E']
  {f : G →* Γ} {ε : E → V} {f' : G' →* Γ} {ε' : E' → V} {v w : V}

namespace IsSurfaceTree

/-- A vertex of the other side is no translate. -/
theorem smul_ne_smul (hT : IsSurfaceTree Γ T) (hvw : Odd (T.dist v w)) (γ δ : Γ) :
    γ • v ≠ δ • w := fun e => by
  have := hT.even_dist (δ⁻¹ * γ) v
  rw [mul_smul, e, inv_smul_smul] at this
  exact Nat.not_even_iff_odd.2 hvw this

/-- One end of every edge is a translate. -/
theorem exists_smul_eq_or (hT : IsSurfaceTree Γ T)
    (hcov : ∀ x : V, (∃ γ : Γ, γ • v = x) ∨ ∃ γ : Γ, γ • w = x) {x y : V} (hxy : T.Adj x y) :
    (∃ γ : Γ, γ • v = x) ∨ ∃ γ : Γ, γ • v = y := by
  rcases hcov x with h1 | ⟨γ, h1⟩
  · exact .inl h1
  rcases hcov y with h2 | ⟨δ, h2⟩
  · exact .inr h2
  refine absurd ?_ (hT.smul_ne_of_adj hxy (δ * γ⁻¹))
  rw [mul_smul, ← h1, inv_smul_smul, h2]

variable (hT : IsSurfaceTree Γ T) (h : IsTorusSystem T θ p q) (hv : IsVertexModel T v f ε)
  (hw : IsVertexModel T w f' ε') (hvw : Odd (T.dist v w))
  (hcov : ∀ x : V, (∃ γ : Γ, γ • v = x) ∨ ∃ γ : Γ, γ • w = x)
include hT h hv hw hvw hcov

/-- **The number of bare tori.** -/
theorem ncard_bare (hfin : (orbit Γ '' {P : Subgroup Γ | IsBareTorus P}).Finite) :
    bareTorusNumber Γ =
      (orbit G '' innerTori G E).ncard + ((orbit G' '' innerTori G' E').ncard +
        ((orbit G '' thinPairs G E).ncard + {t | sideClasses T (θ t) (p t) (q t) = ∅ ∧
          sideClasses T (θ t) (q t) (p t) = ∅}.ncard)) := by
  set Z : V → Set (Subgroup Γ) := fun v =>
    {P | IsBareTorus P ∧ ∃ γ : Γ, ∀ u : V, P ≤ stabilizer Γ u ↔ u = γ • v}
  set X : Set (Subgroup Γ) := {P | IsBareTorus P ∧ ∀ u : V, ¬ P ≤ stabilizer Γ u}
  set Y : Set (Subgroup Γ) := {P | IsBareTorus P ∧
      ∃ x y : V, T.Adj x y ∧ P ≤ stabilizer Γ x ⊓ stabilizer Γ y}
  have hle : ∀ (γ : Γ) (P : Subgroup Γ) (u : V), γ • P ≤ stabilizer Γ u ↔
      P ≤ stabilizer Γ (γ⁻¹ • u) := fun γ P u => by
    constructor
    · intro h
      have := smul_le_stabilizer (γ := γ⁻¹) h
      rwa [inv_smul_smul] at this
    · intro h
      have := smul_le_stabilizer (γ := γ) h
      rwa [smul_inv_smul] at this
  have hZ : ∀ v, ∀ γ : Γ, ∀ P ∈ Z v, γ • P ∈ Z v := fun v γ P ⟨hP, δ, hδ⟩ =>
    ⟨hP.smul γ, γ * δ, fun u => by rw [hle, hδ, inv_smul_eq_iff, mul_smul]⟩
  have hX : ∀ γ : Γ, ∀ P ∈ X, γ • P ∈ X := fun γ P ⟨hP, hu⟩ =>
    ⟨hP.smul γ, fun u h => hu _ ((hle γ P u).1 h)⟩
  have e : {P : Subgroup Γ | IsBareTorus P} = Z v ∪ (Z w ∪ (X ∪ Y)) := by
    refine subset_antisymm (fun P hP => ?_) ?_
    · by_cases h1 : ∀ u : V, ¬ P ≤ stabilizer Γ u
      · exact .inr (.inr (.inl ⟨hP, h1⟩))
      push Not at h1
      obtain ⟨u, hu⟩ := h1
      by_cases h2 : ∀ u' : V, P ≤ stabilizer Γ u' → u' = u
      · rcases hcov u with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
        · exact .inl ⟨hP, γ, fun u' => ⟨h2 u', fun e => e ▸ hu⟩⟩
        · exact .inr (.inl ⟨hP, γ, fun u' => ⟨h2 u', fun e => e ▸ hu⟩⟩)
      push Not at h2
      obtain ⟨u', hu', hne⟩ := h2
      obtain ⟨x, hx, hx'⟩ := exists_adj_between hT.isTree hne.symm
      exact .inr (.inr (.inr ⟨hP, u, x, hx, fun y hy => ⟨hu hy,
        smul_eq_of_between hT.isTree hT.adj_smul (hu hy) (hu' hy) hx'⟩⟩))
    · rintro P (hP | hP | hP | hP)
      exacts [hP.1, hP.1, hP.1, hP.1]
  rw [bareTorusNumber]
  rw [e] at hfin ⊢
  rw [ncard_image_orbit_union (hZ v) ?_ hfin, ncard_image_orbit_union (hZ w) ?_
    (hfin.subset (Set.image_mono Set.subset_union_right)), ncard_image_orbit_union hX ?_
    (hfin.subset (Set.image_mono (Set.subset_union_right.trans Set.subset_union_right))),
    hT.ncard_innerTori hv, hT.ncard_innerTori hw, hT.ncard_bare_edges h,
    hT.ncard_thinPairs hv fun x y => hT.exists_smul_eq_or hcov]
  · rintro P ⟨-, hP⟩ ⟨-, x, y, -, hxy⟩
    exact hP x (hxy.trans inf_le_left)
  · rintro P ⟨-, γ, hγ⟩ (⟨-, hP⟩ | ⟨-, x, y, hxy, hP⟩)
    · exact hP _ ((hγ _).2 rfl)
    · exact hxy.ne (((hγ x).1 (hP.trans inf_le_left)).trans ((hγ y).1 (hP.trans inf_le_right)).symm)
  · rintro P ⟨-, γ, hγ⟩ (⟨-, δ, hδ⟩ | ⟨-, hP⟩ | ⟨-, x, y, hxy, hP⟩)
    · exact hT.smul_ne_smul hvw γ δ ((hδ _).1 ((hγ _).2 rfl))
    · exact hP _ ((hγ _).2 rfl)
    · exact hxy.ne (((hγ x).1 (hP.trans inf_le_left)).trans ((hγ y).1 (hP.trans inf_le_right)).symm)

end IsSurfaceTree

end UniversalPairing
