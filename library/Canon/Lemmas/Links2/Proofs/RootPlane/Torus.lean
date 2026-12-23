import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.RootPlanes
import Canon.Published2.RootPlane
import Mathlib.Algebra.Lie.Semisimple.Basic

/-!
# The root planes of a maximal torus in the proofs

The proofs work in the Lie algebra `𝔤` of a compact Lie group with a maximal abelian subspace `t`.
Their planes of `t` are the non-zero subspaces of `𝔤` that meet `t` only in zero and are minimal
among the subspaces invariant under the bracket with `t`.  They are the official root planes of `t`.

## Main results

* `Published2.Links.RootPlane.isRootPlane_iff_minimal`: root planes as minimal subspaces.
* `Published2.Links.RootPlane.isRootPlane_iff`: the planes of the proofs.
-/

open LieGroup.ChartCalculus
open scoped Manifold ContDiff

namespace Published2.Links.RootPlane

open Published2.RootPlane (IsRootPlane)

section Lie

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {t : LieSubalgebra ℝ L}

/-- For a maximal abelian subalgebra `t` a root plane is a non-zero invariant subspace that meets
`t` only in zero and has no smaller one inside. -/
theorem isRootPlane_iff_minimal (habel : ∀ x ∈ t, ∀ y ∈ t, ⁅x, y⁆ = 0)
    (hmax : ∀ y, (∀ x ∈ t, ⁅x, y⁆ = 0) → y ∈ t) (Q : LieSubmodule ℝ t L) :
    IsRootPlane t Q ↔ Q ≠ ⊥ ∧ Disjoint Q.toSubmodule t.toSubmodule ∧
      ∀ N : LieSubmodule ℝ t L, N ≠ ⊥ → N ≤ Q → N = Q := by
  constructor
  · intro h
    have := h.isIrreducible
    have hmem (N : LieSubmodule ℝ t L) : Disjoint Q.toSubmodule N.toSubmodule ∨ Q ≤ N := by
      refine (eq_bot_or_eq_top (N.comap Q.incl)).imp (fun hN => ?_) fun hN u hu => ?_
      · refine Submodule.disjoint_def.2 fun u hu hu' => ?_
        have : (⟨u, hu⟩ : Q) ∈ N.comap Q.incl := hu'
        rw [hN, LieSubmodule.mem_bot] at this
        exact congrArg Subtype.val this
      · have : (⟨u, hu⟩ : Q) ∈ N.comap Q.incl := hN ▸ LieSubmodule.mem_top _
        exact this
    let T : LieSubmodule ℝ t L := { t.toSubmodule with lie_mem := fun {x _} hy => t.lie_mem x.2 hy }
    refine ⟨(LieSubmodule.nontrivial_iff_ne_bot ℝ t L).1
      (LieModule.nontrivial_of_isIrreducible ℝ t Q), (hmem T).resolve_right fun hT =>
        h.not_isTrivial ⟨fun x u => Subtype.ext (habel x x.2 u (hT u.2))⟩, fun N hN hNQ =>
      le_antisymm hNQ ((hmem N).resolve_left fun hd => hN ?_)⟩
    exact (LieSubmodule.eq_bot_iff N).2 fun u hu => Submodule.disjoint_def.1 hd u (hNQ hu) hu
  · rintro ⟨hQ, hd, hmin⟩
    have := (LieSubmodule.nontrivial_iff_ne_bot ℝ t L).2 hQ
    have hinj := LieSubmodule.map_injective_of_injective (f := Q.incl) Subtype.coe_injective
    refine ⟨.mk fun N hN => ?_, fun h => hQ ?_⟩
    · exact hinj ((hmin _ (fun h => hN (hinj (h.trans LieSubmodule.map_bot.symm)))
        LieSubmodule.map_incl_le).trans Q.map_incl_top.symm)
    · refine (LieSubmodule.eq_bot_iff Q).2 fun u hu => Submodule.disjoint_def.1 hd u hu
        (hmax u fun x hx => congrArg Subtype.val (h.trivial ⟨x, hx⟩ (⟨u, hu⟩ : Q)))

end Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]

/-- **The planes of a maximal torus.**  Let `t` be a maximal abelian subalgebra of the Lie algebra
of a Lie group.  A subspace is a plane of `t` in the sense of the proofs, for the bracket read in
the chart at the identity, exactly if it is an official root plane of `t`. -/
theorem isRootPlane_iff {t : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
    (habel : ∀ x ∈ t, ∀ y ∈ t, ⁅x, y⁆ = 0) (hmax : ∀ y, (∀ x ∈ t, ⁅x, y⁆ = 0) → y ∈ t)
    (P : Submodule ℝ E) :
    Goldman.CompactErgodicity.IsRootPlane (structureForm 𝓘(ℝ, E) G) t.toSubmodule P ↔
      ∃ Q : LieSubmodule ℝ t (GroupLieAlgebra 𝓘(ℝ, E) G), Q.toSubmodule = P ∧ IsRootPlane t Q := by
  have hbr (x u : GroupLieAlgebra 𝓘(ℝ, E) G) : ⁅x, u⁆ = -structureForm 𝓘(ℝ, E) G x u :=
    bracket_eq_neg_structureForm 𝓘(ℝ, E) x u
  let toLie (N : Submodule ℝ E) (hN : ∀ x ∈ t, ∀ u ∈ N, structureForm 𝓘(ℝ, E) G x u ∈ N) :
      LieSubmodule ℝ t (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    { N with lie_mem := fun {x u} hu => hbr x.1 u ▸ N.neg_mem (hN x.1 x.2 u hu) }
  have hinv (Q : LieSubmodule ℝ t (GroupLieAlgebra 𝓘(ℝ, E) G)) (x) (hx : x ∈ t) (u) (hu : u ∈ Q) :
      structureForm 𝓘(ℝ, E) G x u ∈ Q :=
    neg_eq_iff_eq_neg.2 (hbr x u) ▸ Q.toSubmodule.neg_mem (Q.lie_mem (x := ⟨x, hx⟩) hu)
  constructor
  · intro h
    refine ⟨toLie P h.invariant, rfl, (isRootPlane_iff_minimal habel hmax _).2
      ⟨fun h' => h.ne_bot (congrArg LieSubmodule.toSubmodule h'), h.disjoint, fun N hN hNP => ?_⟩⟩
    exact LieSubmodule.toSubmodule_injective (h.minimal N.toSubmodule
      (fun h' => hN (LieSubmodule.toSubmodule_injective h')) hNP (hinv N))
  · rintro ⟨Q, rfl, hQ⟩
    obtain ⟨h1, h2, h3⟩ := (isRootPlane_iff_minimal habel hmax _).1 hQ
    refine ⟨fun h => h1 (LieSubmodule.toSubmodule_injective h), h2, hinv Q, fun N hN hNQ hN' => ?_⟩
    exact congrArg LieSubmodule.toSubmodule
      (h3 (toLie N hN') (fun h => hN (congrArg LieSubmodule.toSubmodule h)) hNQ)

end Published2.Links.RootPlane
