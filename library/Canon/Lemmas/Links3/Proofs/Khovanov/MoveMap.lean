import Canon.Lemmas.Links3.Proofs.Khovanov.BigonMove
import Canon.Lemmas.Links3.Proofs.Khovanov.NegativeCurl
import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.Existence

/-!
# The chain maps of Reidemeister moves

In the proofs a Reidemeister move comes in a given form, and its chain maps are those that agree
with Khovanov's isomorphism on a summand of the complex.  The official ones may be any chain maps
that induce the isomorphism of the move.  Between planar diagrams the chain maps of the proofs are
official ones, and so is every chain map that induces the same map of homology.  The same holds for
the inverse moves.

## Main results

* `Published3.Links.MoveMap.isMoveMap`, `Published3.Links.MoveMap.isMoveMap_of_homologous`: chain
  maps of moves.
* `Published3.Links.MoveMap.isInverseMoveMap`,
  `Published3.Links.MoveMap.isInverseMoveMap_of_homologous`: chain maps of inverse moves.
-/

noncomputable section

namespace Published3.Links.MoveMap

open Canon.LinkHomology KhovanovB Diagram MarkedMoves
open Canon (LinkDiagram)
open Published3.Khovanov (IsMove IsGradedChainMap)

variable {R : Type*} [CommRing R] {D D' : LinkDiagram}

/-- A cycle is a boundary if it pairs to zero with all chains that a move of the mirror images
leads to. -/
theorem exists_eq_differential (hD' : D'.IsPlanar)
    {C : (KhovanovGenerator D.mirror.toUnorientedDiagram → R) →
      (KhovanovGenerator D'.mirror.toUnorientedDiagram → R) → Prop} {F G}
    (h : IsExtensionPair C F G) {w : KhovanovGenerator D'.toUnorientedDiagram → R}
    (hw : khovanovDifferential R D' w = 0)
    (hC : ∀ v' w', C v' w' → mirrorDual R D' w ⬝ᵥ w' = 0) :
    ∃ y, w = khovanovDifferential R D' y := by
  obtain ⟨l, hl⟩ := h.homotopic_right.mirrorAdjoint hD' hD'
  have h₀ : mirrorAdjoint (F ∘ₗ G) w = 0 := by
    refine (mirrorEquiv R D').injective (Eq.trans (dotProduct_eq_zero _ fun y => ?_)
      (map_zero (mirrorEquiv R D')).symm)
    obtain ⟨w', hw'⟩ := h.exists_left y
    have hp := mirrorAdjoint_pairing (F ∘ₗ G) w y
    rw [mirrorDual_eq] at hp
    refine hp.trans ?_
    rw [LinearMap.comp_apply, h.map_eq _ _ hw', ← mirrorDual_eq]
    exact hC _ _ hw'
  have := LinearMap.congr_fun hl w
  rw [mirrorAdjoint_id, LinearMap.sub_apply, h₀, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hw, map_zero, add_zero, sub_zero, LinearMap.id_apply] at this
  exact ⟨_, this⟩

/-- Two cycles differ by a boundary if they pair in the same way with all chains that a move of the
mirror images leads to. -/
theorem exists_eq_add (hD' : D'.IsPlanar)
    {C : (KhovanovGenerator D.mirror.toUnorientedDiagram → R) →
      (KhovanovGenerator D'.mirror.toUnorientedDiagram → R) → Prop}
    (h : ∃ F G, IsExtensionPair C F G) {u w : KhovanovGenerator D'.toUnorientedDiagram → R}
    (hu : khovanovDifferential R D' u = 0) (hw : khovanovDifferential R D' w = 0)
    (hC : ∀ v' w', C v' w' → mirrorDual R D' u ⬝ᵥ w' = mirrorDual R D' w ⬝ᵥ w') :
    ∃ y, u = w + khovanovDifferential R D' y := by
  obtain ⟨F, G, h⟩ := h
  obtain ⟨y, hy⟩ := exists_eq_differential hD' h (w := u - w) (by rw [map_sub, hu, hw, sub_zero])
    fun v' w' hvw => by rw [map_sub, sub_dotProduct, hC v' w' hvw, sub_self]
  exact ⟨y, (add_eq_of_eq_sub' hy.symm).symm⟩

/-- **The isomorphism of a move.**  A move of the proofs is an official one, and its chain maps
take a cycle to every cycle that corresponds to it under the official move, up to a boundary. -/
theorem exists_isMove (m : ReidemeisterMove D D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    ∃ ρ, IsMove R (ofPlanar D hD) (ofPlanar D' hD') ρ ∧ ∀ φ, m.IsMoveMap R φ → ∀ v w,
      ρ (Khovanov.chainsEquiv R D hD v) (Khovanov.chainsEquiv R D' hD' w) →
        khovanovDifferential R D v = 0 → khovanovDifferential R D' w = 0 →
          ∃ y, φ v = w + khovanovDifferential R D' y := by
  have hm := Khovanov.isPlanar_linkMirror hD
  have hm' := Khovanov.isPlanar_linkMirror hD'
  have heq : ∀ {u w : KhovanovGenerator D'.toUnorientedDiagram → R}, u = w →
      ∃ y, u = w + khovanovDifferential R D' y := fun h => ⟨0, by rw [map_zero, add_zero, h]⟩
  have hcycle : ∀ φ, m.IsMoveMap R φ → ∀ v, khovanovDifferential R D v = 0 →
      khovanovDifferential R D' (φ v) = 0 := fun φ hφ v hv => by
    rw [← LinearMap.comp_apply, hφ.1.2, LinearMap.comp_apply, hv, map_zero]
  cases m with
  | one M =>
    rcases Nat.mod_two_eq_zero_or_one (M.s : ℕ) with hs | hs
    · obtain ⟨ρ, h, hρ⟩ := StandardMoves.exists_isStandardMove_curl (R := R) M hD hD' hs
      exact ⟨ρ, .standard h, fun φ hφ v w hvw _ _ => heq (hφ.2 v w ((hρ v w).1 hvw))⟩
    · obtain ⟨ρ, h, hρ⟩ := NegativeCurl.exists_isMove (R := R) M hD hD' hs
      refine ⟨ρ, h, fun φ hφ v w hvw hv hw => ?_⟩
      refine exists_eq_add hD' (M.mirror.exists_extensionPair hm hm') (hcycle φ hφ v hv) hw
        fun v' w' h' => ?_
      rw [hφ.2 v _ ((if_neg (by omega)).mpr rfl)]
      exact hρ v w hvw v' w' h'
  | two M =>
    obtain ⟨ρ, h, hρ⟩ := BigonMove.exists_isMove (R := R) M hD hD'
    exact ⟨ρ, h, fun φ hφ v w hvw _ _ => heq (hφ.2 v w (hρ v w hvw))⟩
  | three M =>
    obtain ⟨ρ, h, hρ⟩ := StandardMoves.exists_isStandardMove_triangle (R := R) M hD hD'
    exact ⟨ρ, .standard h, fun φ hφ v w hvw _ _ => heq (hφ.2 v w ((hρ v w).1 hvw))⟩
  | mirrorThree M =>
    obtain ⟨ρ₀, h₀, hρ₀⟩ := StandardMoves.exists_isStandardMove_triangle (R := R) M hm hm'
    have hn : D.numCrossings = D'.numCrossings := M.numCrossings_eq
    obtain ⟨ρ, h, hρ⟩ := StandardMoves.exists_isMove_mirror hD hD' h₀ (by omega)
    refine ⟨ρ, h, fun φ hφ v w hvw hv hw => ?_⟩
    refine exists_eq_add hD' (M.exists_extensionPair hm hm') (hcycle φ hφ v hv) hw
      fun v' w' h' => ?_
    have := hρ v w hvw v' w' ((hρ₀ v' w').2 h')
    have hκ : (-1 : R) ^ D'.numCrossings.choose 2 = (-1) ^ D.numCrossings.choose 2 := by rw [hn]
    rw [hκ] at this
    exact (hφ.2 v v' w' h').trans ((isUnit_one.neg.pow _).mul_left_cancel this)

variable (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- **Chain maps** of Khovanov complexes in the sense of the proofs are official ones. -/
theorem isGradedChainMap {φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D'.toUnorientedDiagram → R)} (hφ : IsKhovanovChainMap R D D' 0 φ) :
    IsGradedChainMap R (ofPlanar D hD) (ofPlanar D' hD')
      (Khovanov.chainsEquiv R D' hD' ∘ₗ φ ∘ₗ (Khovanov.chainsEquiv R D hD).symm) := by
  have key : ∀ {D : LinkDiagram} (hD : D.IsPlanar) (v : KhovanovGenerator D.toUnorientedDiagram → R)
      (i j : ℤ), Khovanov.chainsEquiv R D hD v ∈
        bigradedCochains R (ofPlanar D hD).1 (ofPlanar D hD).2 i j ↔ v ∈ khovanovChains R D i j :=
    fun {D} hD v i j => by
      refine (and_congr (Khovanov.homologicalDegree_agreement R D hD v i)
        (Khovanov.quantumDegree_agreement R D hD v j)).trans ?_
      rw [← forall_and]
      exact forall_congr' fun g => by tauto
  refine ⟨LinearMap.ext fun z => ?_, fun i j => ?_⟩
  · obtain ⟨v, rfl⟩ := (Khovanov.chainsEquiv R D hD).surjective z
    have h := Khovanov.khovanovDifferential_agreement R D hD v
    have h' := Khovanov.khovanovDifferential_agreement R D' hD' (φ v)
    have hc := LinearMap.congr_fun hφ.2 v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hc ⊢
    refine h'.symm.trans ((congrArg (Khovanov.chainsEquiv R D' hD') hc).trans ?_)
    exact congrArg (fun z => Khovanov.chainsEquiv R D' hD' (φ z))
      ((LinearEquiv.eq_symm_apply _).2 h)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, rfl⟩ := (Khovanov.chainsEquiv R D hD).surjective z
    have h := hφ.1 i j ⟨v, (key hD v i j).1 hz, rfl⟩
    rw [add_zero] at h
    simpa using (key hD' (φ v) i j).2 h

/-- A chain of a planar diagram is a cycle exactly when the official one is. -/
theorem differential_eq_zero_iff {v : KhovanovGenerator D.toUnorientedDiagram → R} :
    differential R (ofPlanar D hD).1 (Khovanov.chainsEquiv R D hD v) = 0 ↔
      khovanovDifferential R D v = 0 := by
  rw [← (Khovanov.chainsEquiv R D hD).map_eq_zero_iff, Khovanov.khovanovDifferential_agreement]

/-- A chain map that induces the same map of homology as a chain map of a move in the sense of the
proofs is an official chain map of a Reidemeister move. -/
theorem isMoveMap_of_homologous {m : ReidemeisterMove D D'}
    {φ φ' : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)} (hφ : m.IsMoveMap R φ)
    (hφ' : IsKhovanovChainMap R D D' 0 φ') (hφφ' : ∀ v, khovanovDifferential R D v = 0 →
      ∃ y, φ' v = φ v + khovanovDifferential R D' y) :
    Published3.Khovanov.IsMoveMap R (ofPlanar D hD) (ofPlanar D' hD')
      (Khovanov.chainsEquiv R D' hD' ∘ₗ φ' ∘ₗ (Khovanov.chainsEquiv R D hD).symm) := by
  obtain ⟨ρ, h, hρ⟩ := exists_isMove (R := R) m hD hD'
  refine ⟨isGradedChainMap hD hD' hφ', ρ, h, fun z w hzw hz hw => ?_⟩
  obtain ⟨v, rfl⟩ := (Khovanov.chainsEquiv R D hD).surjective z
  obtain ⟨w, rfl⟩ := (Khovanov.chainsEquiv R D' hD').surjective w
  have hv := (differential_eq_zero_iff hD).1 hz
  obtain ⟨x, hx⟩ := hφφ' v hv
  obtain ⟨y, hy⟩ := hρ φ hφ v w hzw hv ((differential_eq_zero_iff hD').1 hw)
  have hw' : φ' v = w + khovanovDifferential R D' (y + x) := by
    rw [hx, hy, map_add, add_assoc]
  refine ⟨Khovanov.chainsEquiv R D' hD' (y + x), ?_⟩
  refine Eq.trans ?_ (congrArg (_ + ·) (Khovanov.khovanovDifferential_agreement R D' hD' _))
  rw [← map_add, ← hw']
  simp

/-- **The chain maps of a move** in the sense of the proofs are official chain maps of a
Reidemeister move. -/
theorem isMoveMap {m : ReidemeisterMove D D'}
    {φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)} (hφ : m.IsMoveMap R φ) :
    Published3.Khovanov.IsMoveMap R (ofPlanar D hD) (ofPlanar D' hD')
      (Khovanov.chainsEquiv R D' hD' ∘ₗ φ ∘ₗ (Khovanov.chainsEquiv R D hD).symm) :=
  isMoveMap_of_homologous hD hD' hφ hφ.1 fun _ _ => ⟨0, by rw [map_zero, add_zero]⟩

/-- A chain map that induces the same map of homology as a chain map of an inverse move in the sense
of the proofs is an official chain map of the inverse of a Reidemeister move. -/
theorem isInverseMoveMap_of_homologous {m : ReidemeisterMove D D'}
    {ψ ψ' : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.toUnorientedDiagram → R)} (hψ : m.IsInverseMoveMap R ψ)
    (hψ' : IsKhovanovChainMap R D' D 0 ψ') (hψψ' : ∀ w, khovanovDifferential R D' w = 0 →
      ∃ x, ψ' w = ψ w + khovanovDifferential R D x) :
    Published3.Khovanov.IsInverseMoveMap R (ofPlanar D hD) (ofPlanar D' hD')
      (Khovanov.chainsEquiv R D hD ∘ₗ ψ' ∘ₗ (Khovanov.chainsEquiv R D' hD').symm) := by
  obtain ⟨φ, -, hφ, -⟩ := m.exists_maps (R := R) hD hD'
  obtain ⟨l, hl⟩ := (hφ.inverse_comp hD hD' hψ).1
  obtain ⟨ρ, h, hρ⟩ := exists_isMove (R := R) m hD hD'
  refine ⟨isGradedChainMap hD' hD hψ', ρ, h, fun z w hzw hz hw => ?_⟩
  obtain ⟨v, rfl⟩ := (Khovanov.chainsEquiv R D hD).surjective z
  obtain ⟨w, rfl⟩ := (Khovanov.chainsEquiv R D' hD').surjective w
  have hv := (differential_eq_zero_iff hD).1 hz
  obtain ⟨x, hx⟩ := hψψ' w ((differential_eq_zero_iff hD').1 hw)
  obtain ⟨y, hy⟩ := hρ φ hφ v w hzw hv ((differential_eq_zero_iff hD').1 hw)
  have hlv := LinearMap.congr_fun hl v
  have hc := LinearMap.congr_fun hψ.1.2 y
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hv,
    map_zero, add_zero, hy, map_add] at hlv hc
  have hw' : ψ' w = v + khovanovDifferential R D (x - (l v + ψ y)) := by
    rw [hx, map_sub, map_add, ← hlv, hc]
    abel
  refine ⟨Khovanov.chainsEquiv R D hD (x - (l v + ψ y)), ?_⟩
  refine Eq.trans ?_ (congrArg (_ + ·) (Khovanov.khovanovDifferential_agreement R D hD _))
  rw [← map_add, ← hw']
  simp

/-- **The chain maps of an inverse move** in the sense of the proofs are official chain maps of the
inverse of a Reidemeister move. -/
theorem isInverseMoveMap {m : ReidemeisterMove D D'}
    {ψ : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.toUnorientedDiagram → R)} (hψ : m.IsInverseMoveMap R ψ) :
    Published3.Khovanov.IsInverseMoveMap R (ofPlanar D hD) (ofPlanar D' hD')
      (Khovanov.chainsEquiv R D hD ∘ₗ ψ ∘ₗ (Khovanov.chainsEquiv R D' hD').symm) :=
  isInverseMoveMap_of_homologous hD hD' hψ hψ.1 fun _ _ => ⟨0, by rw [map_zero, add_zero]⟩

end Published3.Links.MoveMap
