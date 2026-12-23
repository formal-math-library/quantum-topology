/-
A character of the group of an outer piece that sees one boundary torus.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Tree
import Canon.Lemmas.FurtherProofs.UniversalPairing.VisibleTorus.Proofs.BoundaryClass

/-!
# Characters of outer pieces

Let a compact oriented three-manifold have a boundary component that is no torus, and let an element
of the group of this component fix a lifted boundary torus.  Then an integral character of the
fundamental group vanishes on this element and on the groups of all other boundary tori, and not on
the group of the lifted torus.

## Main results

* `UniversalPairing.exists_character_of_smul_eq`: the character.
-/

noncomputable section

open Set Function Topology MulAction AlgebraicTopology
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece manifoldBoundary)
open LowDimensionalTopology.Chambers

namespace UniversalPairing

/-- An element fixes a lifted set if it is the class of a loop in the set. -/
theorem smul_of_eq_iff_exists_loop {X : Type*} [TopologicalSpace X] {x₀ z : X} {W : Set X}
    (hz : z ∈ W) (q : Path x₀ z) (g : FundamentalGroup X x₀) :
    g • Piece.of hz (qmk q) = Piece.of hz (qmk q) ↔ ∃ δ : Path (⟨z, hz⟩ : W) ⟨z, hz⟩,
      FundamentalGroup.fromPath
        (qmk (q.trans ((δ.map continuous_subtype_val).trans q.symm))) = g := by
  rw [Piece.smul_mk_eq_iff]
  constructor
  · rintro ⟨δ, rfl⟩
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
    exact ⟨δ, rfl⟩
  · rintro ⟨δ, rfl⟩
    exact ⟨FundamentalGroup.fromPath (qmk δ), rfl⟩

/-- A boundary component that meets a boundary torus is this torus. -/
theorem mem_torusBoundary_of_mem_connectedComponent {P : Type*} [TopologicalSpace P]
    {x y : manifoldBoundary 3 P} (hx : (x : P) ∈ torusBoundary P) (hy : y ∈ connectedComponent x) :
    (y : P) ∈ torusBoundary P :=
  subset_torusBoundary
    (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
    (by rintro _ ⟨a, -, rfl⟩; exact a.2)
    ⟨(x : P), ⟨x, mem_connectedComponent, rfl⟩, hx⟩ ⟨y, hy, rfl⟩

/-- The group of a boundary torus. -/
theorem nonempty_mulEquiv_connectedComponent {P : Type*} [TopologicalSpace P]
    {x : manifoldBoundary 3 P} (hx : (x : P) ∈ torusBoundary P) :
    Nonempty (FundamentalGroup (connectedComponent x) ⟨x, mem_connectedComponent⟩ ≃*
      Multiplicative (ℤ × ℤ)) := by
  obtain ⟨-, ⟨e⟩⟩ := hx
  let e' : connectedComponent x ≃ₜ Circle × Circle :=
    ((IsEmbedding.subtypeVal.homeomorphImage (connectedComponent x)).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image x.2).symm)).trans e
  obtain ⟨f⟩ := NormalSurfaces.TorusUniqueness.nonempty_mulEquiv_torus
    (e' ⟨x, mem_connectedComponent⟩)
  exact ⟨(MulEquiv.ofBijective _ (Canon.fundamentalGroup_map_bijective_of_homeomorph e' _)).trans f⟩

variable {P : Type} [TopologicalSpace P] [CompactSpace P] [ConnectedSpace P]

/-- **A character that sees one boundary torus.** -/
theorem exists_character_of_smul_eq (hP : Canon.IsOrientableManifold 3 P) {p₀ : P}
    (hp₀ : p₀ ∈ manifoldBoundary 3 P) (hp₀' : p₀ ∉ torusBoundary P)
    (c : Path (⟨p₀, hp₀⟩ : manifoldBoundary 3 P) ⟨p₀, hp₀⟩) {g : FundamentalGroup P p₀}
    (hg : FundamentalGroup.fromPath (qmk (c.map continuous_subtype_val)) = g) (hg1 : g ≠ 1)
    {w : Piece p₀ (torusBoundary P)} (hw : g • w = w) :
    ∃ χ : FundamentalGroup P p₀ →* Multiplicative ℤ, χ g = 1 ∧ (∃ k, k • w = w ∧ χ k ≠ 1) ∧
      ∀ w' : Piece p₀ (torusBoundary P), (∀ k : FundamentalGroup P p₀, k • w ≠ w') →
        ∀ k : FundamentalGroup P p₀, k • w' = w' → χ k = 1 := by
  have hM := TopManifold.IsTopologicalManifold.ofOther hP.1
  obtain ⟨o⟩ := Export.nonempty_orientation_of_isOrientableManifold hP
  have key := @exists_class_of_boundary_loop P _ _ hM o
  have hloc := hM.isTopologicalManifold_boundary.locallyPathConnectedSpace
  rw [hM.boundary_eq_other] at key hloc
  obtain ⟨z, hz, q, rfl⟩ := w.exists_of
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  obtain ⟨δ, hδ⟩ := (smul_of_eq_iff_exists_loop hz q g).1 hw
  let δ' : Path (⟨z, hz.1⟩ : manifoldBoundary 3 P) ⟨z, hz.1⟩ :=
    δ.map (continuous_inclusion fun _ h => h.1)
  obtain ⟨Ω, hΩ, ⟨d, hd⟩, hΩ0⟩ := key (x := ⟨z, hz.1⟩) (y := ⟨p₀, hp₀⟩)
    (nonempty_mulEquiv_connectedComponent hz)
    (fun h => hp₀' (mem_torusBoundary_of_mem_connectedComponent hz h)) (c := δ') (c' := c)
    (fun h => hg1 (by
      have h1 : qmk (δ.map continuous_subtype_val) = .refl z := Path.Homotopic.Quotient.eq.2 h
      rw [← hδ, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, h1,
        Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_symm]
      rfl)) (p := q.symm) (Path.Homotopic.Quotient.eq.1 (by
      have h1 : qmk (c.map continuous_subtype_val) =
        qmk (q.trans ((δ.map continuous_subtype_val).trans q.symm)) := hg.trans hδ.symm
      simp only [Path.symm_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        h1, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
      rfl))
  obtain ⟨χ, hχ⟩ := exists_character_of_class hM p₀ Ω
  refine ⟨χ, ?_, ⟨_, ?_, fun h => one_ne_zero (hd.symm.trans ((hχ z q _).1 h))⟩,
    fun w' hw' k hk => ?_⟩
  · rw [← hδ]
    exact (hχ z q _).2 hΩ
  · have hmem : ∀ t, (d t : P) ∈ torusBoundary P := fun t =>
      mem_torusBoundary_of_mem_connectedComponent hz
        ((isPreconnected_range d.continuous).subset_connectedComponent ⟨0, d.source⟩ ⟨t, rfl⟩)
    have hs : (d 0 : P) = z := congrArg Subtype.val d.source
    have ht : (d 1 : P) = z := congrArg Subtype.val d.target
    exact (smul_of_eq_iff_exists_loop hz q _).2 ⟨⟨⟨fun t => ⟨d t, hmem t⟩, by fun_prop⟩,
      Subtype.ext hs, Subtype.ext ht⟩, rfl⟩
  · obtain ⟨z', hz', q', rfl⟩ := w'.exists_of
    obtain ⟨q', rfl⟩ := Path.Homotopic.Quotient.mk_surjective q'
    obtain ⟨δ₁, rfl⟩ := (smul_of_eq_iff_exists_loop hz' q' k).1 hk
    refine (hχ z' q' _).2 (hΩ0 ⟨z', hz'.1⟩ (fun h => ?_) (fun h => ?_)
      (δ₁.map (continuous_inclusion fun _ h => h.1)))
    · obtain ⟨l, hl⟩ := ((isClopen_connectedComponent.isOpen.isConnected_iff_isPathConnected.1
        isConnected_connectedComponent).joinedIn _ mem_connectedComponent _ h)
      obtain ⟨k, hk⟩ := exists_smul_of_joinedIn ⟨l.map continuous_subtype_val, fun t =>
        mem_torusBoundary_of_mem_connectedComponent hz (hl t)⟩ hz hz' (qmk q) (qmk q')
      exact hw' k hk
    · exact hp₀' (mem_torusBoundary_of_mem_connectedComponent (x := ⟨z', hz'.1⟩) hz'
        (connectedComponent_eq h ▸ mem_connectedComponent))

end UniversalPairing
