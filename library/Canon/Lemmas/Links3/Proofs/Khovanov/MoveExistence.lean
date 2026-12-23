import Canon.Lemmas.Khovanov.BatsonSeedComplex
import Canon.Lemmas.Khovanov.SpectrumRelabel
import Canon.Lemmas.Links3.Khovanov.IsotopyComposition
import Canon.Lemmas.Links3.Proofs.Khovanov.OfficialMove

/-!
# Every Reidemeister move has a chain map

Khovanov's isomorphism of a Reidemeister move is given on the chains of a subcomplex, or on the dual
of one.  It is induced by a chain map between the whole complexes, and so is its inverse.

## Main results

* `Published3.Khovanov.isGradedChainMap_isotopyMap`: the chain map of an isotopy has bidegree
  `(0, 0)`.
* `Published3.Khovanov.IsMove.exists_maps`: the chain maps of a Reidemeister move and of its inverse
  exist.
-/

noncomputable section

namespace Published3.Khovanov

open Diagram KhovanovB CubeRelabel

universe u

variable {R : Type u} [CommRing R] {X Y Z : Σ D : PD, D.Orientation}

/-- An isotopy keeps the height and the degree of an enhanced state. -/
theorem CodeIsotopy.height_qDegree_carry {D D' : PD} (φ : CodeIsotopy D D')
    (S : EnhancedState D) :
    (φ.carry S).height = S.height ∧ (φ.carry S).qDegree = S.qDegree := by
  rw [height_eq_cube, height_eq_cube, qDegree_eq_cube, qDegree_eq_cube]
  simp [carry, height_enhancedEquiv, qDegree_enhancedEquiv]

/-- An isotopy made backwards keeps the directions of the strands. -/
theorem CodeIsotopy.out_symm (φ : CodeIsotopy X.1 Y.1)
    (hφ : ∀ c i, Y.2.out (φ.crossing c, i + φ.turn c) = X.2.out (c, i)) (c : Y.1.Crossing)
    (i : ZMod 4) : X.2.out (φ.symm.crossing c, i + φ.symm.turn c) = Y.2.out (c, i) := by
  refine (hφ _ _).symm.trans (congrArg Y.2.out (Prod.ext (φ.crossing.apply_symm_apply c) ?_))
  exact neg_add_cancel_right i _

/-- The chain map of an isotopy that keeps the directions of the strands is a chain map of
bidegree `(0, 0)`. -/
theorem isGradedChainMap_isotopyMap (φ : CodeIsotopy X.1 Y.1)
    (hφ : ∀ c i, Y.2.out (φ.crossing c, i + φ.turn c) = X.2.out (c, i)) :
    IsGradedChainMap R X Y (isotopyMap R φ) := by
  refine ⟨LinearMap.ext (differential_isotopyMap φ), fun i j => ?_⟩
  have hc := fun ε => φ.isIsoVia.card_filter_sign_eq hφ ε
  rw [bigradedCochains_eq_shiftedBracketPiece, bigradedCochains_eq_shiftedBracketPiece, ← hc,
    ← hc]
  rintro _ ⟨z, hz, rfl⟩ S' hS'
  obtain ⟨S, rfl⟩ := φ.carry.surjective S'
  rw [isotopyMap_apply_carry] at hS'
  obtain ⟨h1, h2⟩ := φ.height_qDegree_carry S
  rw [h1, h2]
  exact hz S (left_ne_zero_of_mul hS')

/-- The composite of two chain maps of bidegree `(0, 0)`. -/
theorem IsGradedChainMap.comp {f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)}
    {g : (EnhancedState Y.1 → R) →ₗ[R] (EnhancedState Z.1 → R)} (hg : IsGradedChainMap R Y Z g)
    (hf : IsGradedChainMap R X Y f) : IsGradedChainMap R X Z (g ∘ₗ f) := by
  refine ⟨by rw [← LinearMap.comp_assoc, hg.1, LinearMap.comp_assoc, hf.1, LinearMap.comp_assoc],
    fun i j => ?_⟩
  rw [Submodule.map_comp]
  exact (Submodule.map_mono (hf.2 i j)).trans (hg.2 i j)

/-- A chain map of bidegree `(0, 0)` multiplied by a sign. -/
theorem IsGradedChainMap.units_smul (ε : ℤˣ)
    {f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)} (hf : IsGradedChainMap R X Y f) :
    IsGradedChainMap R X Y (ε • f) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    refine ⟨by rw [LinearMap.comp_neg, LinearMap.neg_comp, hf.1], fun i j => ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact neg_mem (hf.2 i j ⟨z, hz, rfl⟩)

open Published3.Links in
/-- **Every Reidemeister move has a chain map, and so has its inverse.**  There are chain maps of
bidegree `(0, 0)` between the complexes of the two diagrams that induce the isomorphism of the move
and its inverse. -/
theorem IsMove.exists_maps {ρ : (EnhancedState X.1 → R) → (EnhancedState Y.1 → R) → Prop}
    (h : IsMove R X Y ρ) :
    ∃ (f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R))
      (g : (EnhancedState Y.1 → R) →ₗ[R] (EnhancedState X.1 → R)),
      IsGradedChainMap R X Y f ∧ IsGradedChainMap R Y X g ∧ ∀ z w, ρ z w →
        differential R X.1 z = 0 → differential R Y.1 w = 0 →
          (∃ y, f z = w + differential R Y.1 y) ∧ ∃ x, g w = z + differential R X.1 x := by
  obtain ⟨A, B, m, ε, hm⟩ := exists_models h
  obtain ⟨φ, ψ, hφ, hψ, ⟨l, hl⟩, -⟩ := m.exists_maps (R := R) A.isPlanar B.isPlanar
  have hf := ((isGradedChainMap_isotopyMap B.isotopy B.out_eq).comp
    ((MoveMap.isGradedChainMap A.isPlanar B.isPlanar hφ.1).comp
      (isGradedChainMap_isotopyMap (Y := MarkedMoves.ofPlanar A.diagram A.isPlanar)
        A.isotopy.symm (A.isotopy.out_symm A.out_eq)))).units_smul ε
  have hg := ((isGradedChainMap_isotopyMap A.isotopy A.out_eq).comp
    ((MoveMap.isGradedChainMap B.isPlanar A.isPlanar hψ.1).comp
      (isGradedChainMap_isotopyMap (Y := MarkedMoves.ofPlanar B.diagram B.isPlanar)
        B.isotopy.symm (B.isotopy.out_symm B.out_eq)))).units_smul ε
  refine ⟨_, _, hf, hg, fun z w hzw hz hw => ?_⟩
  obtain ⟨v, rfl⟩ := (A.chains R).surjective z
  obtain ⟨w, rfl⟩ := (B.chains R).surjective w
  rw [A.differential_eq_zero_iff] at hz
  rw [B.differential_eq_zero_iff] at hw
  obtain ⟨y, hy⟩ := hm φ hφ v w hzw hz hw
  have h1 : ∀ v, isotopyMap R A.isotopy.symm (A.chains R v) =
      Khovanov.chainsEquiv R A.diagram A.isPlanar v := fun v => isotopyMap_symm _ _
  have h2 : ∀ w, isotopyMap R B.isotopy.symm (B.chains R w) =
      Khovanov.chainsEquiv R B.diagram B.isPlanar w := fun w => isotopyMap_symm _ _
  constructor
  · refine ⟨ε • B.chains R y, ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h1,
      LinearEquiv.symm_apply_apply]
    show ε • B.chains R (φ v) = _
    simp only [hy, Units.smul_def, map_add, map_zsmul, smul_add, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul, B.differential_chains]
  · refine ⟨-A.chains R (l v + ψ y), ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h2,
      LinearEquiv.symm_apply_apply]
    show ε • A.chains R (ψ w) = _
    have hψd := LinearMap.congr_fun hψ.1.2 y
    have hlv := LinearMap.congr_fun hl v
    have hψφ := congrArg ψ hy
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      hz, map_zero, add_zero, Units.smul_def, map_add, map_zsmul] at hψd hlv hψφ
    rw [← hψd] at hψφ
    have h3 := congrArg (A.chains R) (sub_eq_iff_eq_add.1 hlv)
    rw [hψφ] at h3
    simp only [map_add, map_neg, map_zsmul, A.differential_chains, Units.smul_def] at h3 ⊢
    rw [h3]
    abel

end Published3.Khovanov
