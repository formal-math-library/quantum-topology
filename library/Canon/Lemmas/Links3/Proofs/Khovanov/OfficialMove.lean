import Canon.Lemmas.Links3.Khovanov.MoveMap
import Canon.Lemmas.Links3.Proofs.Khovanov.MirrorIsotopy
import Canon.Lemmas.Links3.Proofs.Khovanov.MoveMap
import Canon.Lemmas.Links3.Proofs.Khovanov.StandardMoveData

/-!
# Every official Reidemeister move is one of the proofs

The proofs give Khovanov's isomorphism of a Reidemeister move for diagrams in which the crossings of
the move come last.  Up to isotopies of the two diagrams and a sign, the isomorphism of every
official move is one of these.

## Main definitions

* `Published3.Links.DiagramModel`: a diagram of the proofs that is isotopic to an official one.
* `Published3.Links.SameClasses`: two linear maps give the same map of homology, up to a sign.

## Main results

* `Published3.Links.exists_isMoveMap`, `Published3.Links.exists_isInverseMoveMap`: the chain maps of
  official moves and of their inverses.
-/

noncomputable section

namespace Published3.Links

open Canon.LinkHomology Diagram KhovanovB IsotopyMap MarkedMoves
open Canon (LinkDiagram)
open Published3.Khovanov (CodeIsotopy IsMove KeepsDirections bijective_isotopyMap
  differential_differential differential_isotopyMap isotopyMap isotopyMap_symm isotopyMap_trans
  mirrorImage)

universe u

/-- A planar diagram of the proofs with an isotopy from it to the oriented diagram `X`, which keeps
the directions of the strands. -/
structure DiagramModel (X : Σ D : PD, D.Orientation) where
  /-- The diagram of the proofs. -/
  diagram : LinkDiagram
  isPlanar : diagram.IsPlanar
  /-- The isotopy from its code. -/
  isotopy : CodeIsotopy (ofPlanar diagram isPlanar).1 X.1
  out_eq : ∀ c i, X.2.out (isotopy.crossing c, i + isotopy.turn c) = diagram.isOutgoing (c, i)

namespace DiagramModel

variable {X X' Y : Σ D : PD, D.Orientation} (R : Type u) [CommRing R]

/-- The chains of the diagram of the proofs, carried along the isotopy. -/
def chains (A : DiagramModel X) :
    (KhovanovGenerator A.diagram.toUnorientedDiagram → R) ≃ₗ[R] (EnhancedState X.1 → R) :=
  (Khovanov.chainsEquiv R A.diagram A.isPlanar).trans
    (LinearEquiv.ofBijective _ (bijective_isotopyMap A.isotopy))

variable {R}

/-- The differentials agree. -/
theorem differential_chains (A : DiagramModel X)
    (v : KhovanovGenerator A.diagram.toUnorientedDiagram → R) :
    differential R X.1 (A.chains R v) = A.chains R (khovanovDifferential R A.diagram v) :=
  (differential_isotopyMap A.isotopy _).trans (congrArg (isotopyMap R A.isotopy)
    (Khovanov.khovanovDifferential_agreement R A.diagram A.isPlanar v).symm)

/-- An isotopy after that of the model. -/
abbrev trans (A : DiagramModel X) (φ : CodeIsotopy X.1 X'.1) (hφ : KeepsDirections φ) :
    DiagramModel X' where
  diagram := A.diagram
  isPlanar := A.isPlanar
  isotopy := A.isotopy.trans φ
  out_eq c i := (congrArg (fun j => X'.2.out (_, j)) (add_assoc _ _ _).symm).trans
    ((hφ.1 _ _).trans (A.out_eq c i))

/-- An isotopy after that of the model carries the chains further along. -/
theorem chains_trans (A : DiagramModel X) (φ : CodeIsotopy X.1 X'.1) (hφ : KeepsDirections φ)
    (v : KhovanovGenerator A.diagram.toUnorientedDiagram → R) :
    (A.trans φ hφ).chains R v = isotopyMap R φ (A.chains R v) :=
  isotopyMap_trans A.isotopy φ _

/-- The mirror image of a diagram that is isotopic to that of `D` is isotopic to `D`. -/
abbrev mirror {D : LinkDiagram} (hD : D.IsPlanar)
    (α : CodeIsotopy (MirrorPairing.mirrorCode D hD) X.1)
    (hα : ∀ c i, X.2.out (α.crossing c, i + α.turn c) = D.mirror.isOutgoing (c, i)) :
    DiagramModel (mirrorImage X) where
  diagram := D
  isPlanar := hD
  isotopy := (ofIsIsoVia (MirrorPairing.isIsoVia D hD)).symm.trans α.mirror
  out_eq c i := by
    have key : ∀ (b : Bool) (i : Fin 4), (![false, !b, true, !!b] : Fin 4 → Bool)
        (i + -if b = true then 3 else 1) = (![false, b, true, !b] : Fin 4 → Bool) i := by
      decide
    refine (congrArg (fun j => X.2.out (α.crossing c, j)) (add_assoc _ _ _).symm).trans ?_
    exact (hα c _).trans (key (D.isPositive c) i)

/-- **The pairing** of the chains of the mirror image with those of the diagram. -/
theorem exists_pairing_chains {D : LinkDiagram} (hD : D.IsPlanar)
    (α : CodeIsotopy (MirrorPairing.mirrorCode D hD) X.1)
    (hα : ∀ c i, X.2.out (α.crossing c, i + α.turn c) = D.mirror.isOutgoing (c, i)) :
    ∃ ε : ℤˣ, ∀ v v', (Published3.Khovanov.mirrorDual R X.1).symm ((mirror hD α hα).chains R v)
      (isotopyMap R α (Khovanov.chainsEquiv R D.mirror (Khovanov.isPlanar_linkMirror hD) v')) =
        ε • (mirrorDual R D v ⬝ᵥ v') := by
  refine ⟨(-1) ^ (CubeRelabel.inversions α.crossing (fun _ => true) + D.numCrossings.choose 2),
    fun v v' => ?_⟩
  obtain ⟨u, hu⟩ := (bijective_isotopyMap (R := R) (ofIsIsoVia (MirrorPairing.isIsoVia D hD))).2
    (Khovanov.chainsEquiv R D hD v)
  have h : (mirror hD α hα).chains R v = isotopyMap R α.mirror u := by
    refine (isotopyMap_trans _ _ _).trans (congrArg _ ?_)
    exact (congrArg _ hu.symm).trans (isotopyMap_symm _ u)
  rw [h, Published3.Khovanov.symm_mirrorDual_isotopyMap, MirrorPairing.symm_mirrorDual_apply hu,
    CubeRelabel.reorderSign, pow_add, Units.smul_def, zsmul_eq_mul]
  push_cast
  ring

end DiagramModel

/-- A diagram is the mirror image of its mirror image. -/
private theorem mirror_mirror (D : LinkDiagram) : D.mirror.mirror = D := by
  have key : ∀ (e : Equiv.Perm (Fin D.numCrossings × Fin 4)) (p : Fin D.numCrossings → Bool)
      (h₁ : ∀ x, e (e x) = x) (h₂ : ∀ x, e x ≠ x) h₃, e = D.edge → p = D.isPositive →
      LinkDiagram.mk ⟨D.numCrossings, D.numFreeCircles, e, h₁, h₂⟩ p h₃ = D := by
    rintro _ _ _ _ _ rfl rfl
    rfl
  refine key _ _ _ _ _ (Equiv.ext fun x => ?_) (funext fun c => Bool.not_not _)
  have hadd : ∀ (p : Bool) (i : Fin 4),
      i + (if (!p) = true then 3 else 1) + (if p = true then 3 else 1) = i := by decide
  have hsub : ∀ (p : Bool) (i : Fin 4),
      i - (if p = true then 3 else 1) - (if (!p) = true then 3 else 1) = i := by decide
  exact (congrArg (fun y : Fin D.numCrossings × Fin 4 => (y.1, y.2 -
    (if D.isPositive y.1 = true then 3 else 1) - (if (!D.isPositive y.1) = true then 3 else 1)))
      (congrArg (fun i => D.edge (x.1, i)) (hadd (D.isPositive x.1) x.2))).trans
        (congrArg (Prod.mk _) (hsub _ _))

/-- Every curl in a mirror image is the mirror image of a curl. -/
theorem exists_mirror_eq {D D' : LinkDiagram} (M : ReidemeisterOneData D.mirror D'.mirror) :
    ∃ N : ReidemeisterOneData D D', N.mirror = M := by
  have H : ∀ {E E' : LinkDiagram} (_ : E = D) (_ : E' = D') (M' : ReidemeisterOneData E E'),
      ∃ N : ReidemeisterOneData D D', N.s = M'.s := by
    rintro _ _ rfl rfl M'
    exact ⟨M', rfl⟩
  obtain ⟨N, hN⟩ := H (mirror_mirror D) (mirror_mirror D') M.mirror
  refine ⟨N, ?_⟩
  have hs : N.mirror.s = M.s := by
    have key : ∀ (p : Bool) (i : Fin 4), i - (if (!p) = true then 3 else 1) -
        (if p = true then 3 else 1) = i := by decide
    show N.s - _ = _
    rw [hN]
    exact key _ _
  generalize N.mirror = N' at hs
  cases N'
  cases M
  cases hs
  rfl

section Moves

variable {R : Type u} [CommRing R] {X Y : Σ D : PD, D.Orientation}
  {ρ : (EnhancedState X.1 → R) → (EnhancedState Y.1 → R) → Prop}

/-- A move of the proofs between two models gives the isomorphism of homology that an official move
gives, up to a sign. -/
def Models (R : Type u) [CommRing R] (A : DiagramModel X) (B : DiagramModel Y)
    (m : ReidemeisterMove A.diagram B.diagram)
    (ρ : (EnhancedState X.1 → R) → (EnhancedState Y.1 → R) → Prop) : Prop :=
  ∃ ε : ℤˣ, ∀ φ, m.IsMoveMap R φ → ∀ v w, ρ (A.chains R v) (B.chains R w) →
    khovanovDifferential R A.diagram v = 0 → khovanovDifferential R B.diagram w = 0 →
      ∃ y, φ v = ε • w + khovanovDifferential R B.diagram y

/-- The mirror image of a move of the proofs. -/
theorem models_mirror {D D' : LinkDiagram} {hD : D.IsPlanar} {hD' : D'.IsPlanar}
    {α : CodeIsotopy (MirrorPairing.mirrorCode D hD) X.1}
    {β : CodeIsotopy (MirrorPairing.mirrorCode D' hD') Y.1}
    (hα : ∀ c i, X.2.out (α.crossing c, i + α.turn c) = D.mirror.isOutgoing (c, i))
    (hβ : ∀ c i, Y.2.out (β.crossing c, i + β.turn c) = D'.mirror.isOutgoing (c, i))
    {C : (KhovanovGenerator D.mirror.toUnorientedDiagram → R) →
      (KhovanovGenerator D'.mirror.toUnorientedDiagram → R) → Prop}
    (hρ : ∀ v w, C v w → ρ
      (isotopyMap R α (Khovanov.chainsEquiv R D.mirror (Khovanov.isPlanar_linkMirror hD) v))
      (isotopyMap R β (Khovanov.chainsEquiv R D'.mirror (Khovanov.isPlanar_linkMirror hD') w)))
    (hC : ∃ F G, IsExtensionPair C F G) (m : ReidemeisterMove D D') (δ : ℤˣ)
    (hm : ∀ φ, m.IsMoveMap R φ → ∀ v v' w', C v' w' →
      mirrorDual R D' (φ v) ⬝ᵥ w' = δ • (mirrorDual R D v ⬝ᵥ v')) :
    Models R (.mirror hD α hα) (.mirror hD' β hβ) m fun u v => ∀ z w, ρ z w →
      (Published3.Khovanov.mirrorDual R X.1).symm u z =
        (Published3.Khovanov.mirrorDual R Y.1).symm v w := by
  obtain ⟨ε, hε⟩ := DiagramModel.exists_pairing_chains (R := R) hD α hα
  obtain ⟨ε', hε'⟩ := DiagramModel.exists_pairing_chains (R := R) hD' β hβ
  refine ⟨δ * ε * ε', fun φ hφ v w hvw hv hw => ?_⟩
  refine MoveMap.exists_eq_add hD' hC ?_ ?_ fun v' w' h' => ?_
  · rw [← LinearMap.comp_apply, hφ.1.2, LinearMap.comp_apply, hv, map_zero]
  · rw [Units.smul_def, map_zsmul, hw, smul_zero]
  · have h := hvw _ _ (hρ v' w' h')
    rw [hε, hε'] at h
    rw [hm φ hφ v v' w' h', Units.smul_def (δ * ε * ε'), map_zsmul, smul_dotProduct,
      ← Units.smul_def, mul_smul, ← h, mul_smul, smul_smul ε, Int.units_mul_self, one_smul]

/-- **Every official move is one of the proofs**, up to isotopies of the two diagrams and a sign. -/
theorem exists_models (h : IsMove R X Y ρ) :
    ∃ (A : DiagramModel X) (B : DiagramModel Y) (m : ReidemeisterMove A.diagram B.diagram),
      Models R A B m ρ := by
  induction h with
  | standard h =>
    obtain ⟨D, D', ⟨M, -, hD, hD', α, β, hα, hβ, hρ⟩ | ⟨M, hD, hD', α, β, hα, hβ, hρ⟩ |
      ⟨M, hD, hD', α, β, hα, hβ, hρ⟩⟩ := StandardPositions.exists_agree h
    · exact ⟨⟨D, hD, α, hα⟩, ⟨D', hD', β, hβ⟩, .one M, 1, fun φ hφ v w hvw _ _ =>
        ⟨0, by rw [map_zero, add_zero, one_smul]; exact hφ.2 v w ((hρ v w).1 hvw)⟩⟩
    · exact ⟨⟨D, hD, α, hα⟩, ⟨D', hD', β, hβ⟩, .two M, 1, fun φ hφ v w hvw _ _ =>
        ⟨0, by rw [map_zero, add_zero, one_smul]; exact hφ.2 v w ((hρ v w).1 hvw)⟩⟩
    · exact ⟨⟨D, hD, α, hα⟩, ⟨D', hD', β, hβ⟩, .three M, 1, fun φ hφ v w hvw _ _ =>
        ⟨0, by rw [map_zero, add_zero, one_smul]; exact hφ.2 v w ((hρ v w).1 hvw)⟩⟩
  | @mirror X Y ρ h hn =>
    obtain ⟨D, D', H⟩ := StandardPositions.exists_agree h
    obtain ⟨D, rfl⟩ : ∃ E : LinkDiagram, E.mirror = D := ⟨_, mirror_mirror D⟩
    obtain ⟨D', rfl⟩ : ∃ E : LinkDiagram, E.mirror = D' := ⟨_, mirror_mirror D'⟩
    have hp : ∀ {D : LinkDiagram}, D.mirror.IsPlanar → D.IsPlanar := fun {D} h => by
      rw [← mirror_mirror D]
      exact Khovanov.isPlanar_linkMirror h
    obtain ⟨M, hs, hD, hD', α, β, hα, hβ, hρ⟩ | ⟨M, hD, hD', α, β, -⟩ |
      ⟨M, hD, hD', α, β, hα, hβ, hρ⟩ := H
    · obtain ⟨N, rfl⟩ := exists_mirror_eq M
      have hs' : (N.s : ℕ) % 2 = 1 := (by decide : ∀ u k : Fin 4, (k : ℕ) % 2 = 1 →
        ((u - k : Fin 4) : ℕ) % 2 = 0 → (u : ℕ) % 2 = 1) _ _ (LinkDiagram.mirrorShift_mod _) hs
      refine ⟨_, _, _, models_mirror (hD := hp hD) (hD' := hp hD') hα hβ (fun v w => (hρ v w).2)
        (N.mirror.exists_extensionPair hD hD') (.one N) ((-1) ^ (D.numCrossings + D.numNegative))
        fun φ hφ v v' w' h' => ?_⟩
      rw [hφ.2 v _ ((if_neg (by omega)).mpr rfl), NegativeCurl.unitOnLoop_pairing N hs' v h',
        Units.smul_def, zsmul_eq_mul]
      push_cast
      rfl
    · have h₁ : D.numCrossings = X.1.numCrossings := Fin.equiv_iff_eq.1 ⟨α.crossing⟩
      have h₂ : D'.numCrossings = Y.1.numCrossings := Fin.equiv_iff_eq.1 ⟨β.crossing⟩
      exact absurd (h₂.symm.trans (M.numCrossings_eq.symm.trans (congrArg (· + 2) h₁))) hn
    · exact ⟨_, _, _, models_mirror (hD := hp hD) (hD' := hp hD') hα hβ (fun v w => (hρ v w).2)
        (M.exists_extensionPair hD hD') (.mirrorThree M) 1
        fun φ hφ v v' w' h' => (hφ.2 v v' w' h').trans (one_smul _ _).symm⟩
  | isotopy φ ψ hφ hψ h ih =>
    obtain ⟨A, B, m, ε, hε⟩ := ih
    refine ⟨A.trans φ hφ, B.trans ψ hψ, m, ε, fun f hf v w ⟨a, b, hab, ha, hb⟩ => ?_⟩
    rw [DiagramModel.chains_trans, (bijective_isotopyMap _).1.eq_iff] at ha hb
    exact hε f hf v w (ha ▸ hb ▸ hab)

/-- The linear map `φ` between the chains of two diagrams of the proofs and the linear map `f`
between the official chains send cycles to the same classes, up to a sign. -/
def SameClasses (A : DiagramModel X) (B : DiagramModel Y)
    (φ : (KhovanovGenerator A.diagram.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator B.diagram.toUnorientedDiagram → R))
    (f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)) : Prop :=
  ∃ ε : ℤˣ, ∀ v, khovanovDifferential R A.diagram v = 0 →
    ∃ y, f (A.chains R v) = ε • B.chains R (φ v) + differential R Y.1 y

/-- The cycles agree. -/
theorem DiagramModel.differential_eq_zero_iff (A : DiagramModel X)
    {v : KhovanovGenerator A.diagram.toUnorientedDiagram → R} :
    differential R X.1 (A.chains R v) = 0 ↔ khovanovDifferential R A.diagram v = 0 := by
  rw [A.differential_chains, (A.chains R).map_eq_zero_iff]

/-- **The chain maps of official moves.**  Up to isotopies and a sign, an official chain map of a
Reidemeister move is a chain map of a move of the proofs, in homology. -/
theorem exists_isMoveMap {f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)}
    (h : Published3.Khovanov.IsMoveMap R X Y f) :
    ∃ (A : DiagramModel X) (B : DiagramModel Y) (m : ReidemeisterMove A.diagram B.diagram) (φ : _),
      m.IsMoveMap R φ ∧ SameClasses A B φ f := by
  obtain ⟨hf, ρ, hρ, hfρ⟩ := h
  obtain ⟨A, B, m, ε, hm⟩ := exists_models hρ
  obtain ⟨φ, -, hφ, -⟩ := m.exists_maps (R := R) A.isPlanar B.isPlanar
  refine ⟨A, B, m, φ, hφ, ε, fun v hv => ?_⟩
  obtain ⟨x, w, hxw, hw⟩ := hρ.relatesHomology.left _ (A.differential_eq_zero_iff.2 hv)
  obtain ⟨x, rfl⟩ := (A.chains R).surjective x
  obtain ⟨w, rfl⟩ := (B.chains R).surjective w
  rw [A.differential_chains, ← map_add] at hxw
  have hx : khovanovDifferential R A.diagram (v + khovanovDifferential R A.diagram x) = 0 := by
    rw [← A.differential_eq_zero_iff, map_add, ← A.differential_chains, map_add,
      A.differential_eq_zero_iff.2 hv, differential_differential, add_zero]
  obtain ⟨y, hy⟩ := hm φ hφ _ _ hxw hx (B.differential_eq_zero_iff.1 hw)
  obtain ⟨y', hy'⟩ := hfρ _ _ hxw (A.differential_eq_zero_iff.2 hx) hw
  have hφx := LinearMap.congr_fun hφ.1.2 x
  have hfx := LinearMap.congr_fun hf.1 (A.chains R x)
  simp only [LinearMap.comp_apply] at hφx hfx
  rw [map_add, ← hφx] at hy
  rw [map_add, ← A.differential_chains, map_add, ← hfx] at hy'
  have hw' : w = ε • φ v + khovanovDifferential R B.diagram (ε • (φ x - y)) := by
    have h := congrArg (ε • ·) hy
    simp only [smul_add, smul_smul, Int.units_mul_self, one_smul] at h
    rw [Units.smul_def ε (φ x - y), map_zsmul, ← Units.smul_def, map_sub, smul_sub, ← add_sub_assoc,
      h, add_sub_cancel_right]
  refine ⟨B.chains R (ε • (φ x - y)) + y' - f (A.chains R x), ?_⟩
  rw [map_sub, map_add, B.differential_chains, ← add_sub_assoc, ← add_assoc, eq_sub_iff_add_eq, hy',
    hw', map_add, Units.smul_def ε (φ v), map_zsmul, ← Units.smul_def]

/-- **The chain maps of inverse official moves.**  Up to isotopies and a sign, an official chain map
of the inverse of a Reidemeister move is a chain map of an inverse move of the proofs, in
homology. -/
theorem exists_isInverseMoveMap {g : (EnhancedState Y.1 → R) →ₗ[R] (EnhancedState X.1 → R)}
    (h : Published3.Khovanov.IsInverseMoveMap R X Y g) :
    ∃ (A : DiagramModel X) (B : DiagramModel Y) (m : ReidemeisterMove A.diagram B.diagram) (ψ : _),
      m.IsInverseMoveMap R ψ ∧ SameClasses B A ψ g := by
  obtain ⟨hg, ρ, hρ, hgρ⟩ := h
  obtain ⟨A, B, m, ε, hm⟩ := exists_models hρ
  obtain ⟨φ, ψ, hφ, hψ, -⟩ := m.exists_maps (R := R) A.isPlanar B.isPlanar
  obtain ⟨l, hl⟩ := (hφ.inverse_comp A.isPlanar B.isPlanar hψ).1
  refine ⟨A, B, m, ψ, hψ, ε, fun w hw => ?_⟩
  obtain ⟨y, v, hvy, hv⟩ := hρ.relatesHomology.right _ (B.differential_eq_zero_iff.2 hw)
  obtain ⟨y, rfl⟩ := (B.chains R).surjective y
  obtain ⟨v, rfl⟩ := (A.chains R).surjective v
  rw [B.differential_chains, ← map_add] at hvy
  have hy : khovanovDifferential R B.diagram (w + khovanovDifferential R B.diagram y) = 0 := by
    rw [← B.differential_eq_zero_iff, map_add, ← B.differential_chains, map_add,
      B.differential_eq_zero_iff.2 hw, differential_differential, add_zero]
  obtain ⟨y', hy'⟩ := hm φ hφ _ _ hvy (A.differential_eq_zero_iff.1 hv) hy
  obtain ⟨x, hx⟩ := hgρ _ _ hvy hv (B.differential_eq_zero_iff.2 hy)
  have hψd := LinearMap.congr_fun hψ.1.2
  have hgy := LinearMap.congr_fun hg.1 (B.chains R y)
  have hlv := LinearMap.congr_fun hl v
  have hψφ := congrArg ψ hy'
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    A.differential_eq_zero_iff.1 hv, map_zero, add_zero, Units.smul_def, map_add, map_zsmul,
    ← B.differential_chains] at hψd hgy hlv hψφ hx
  rw [← hψd, ← hψd] at hψφ
  have h := congrArg (A.chains R) (sub_eq_iff_eq_add.1 hlv)
  rw [hψφ] at h
  refine ⟨A.chains R (ε • ψ y + ψ y' + l v) + x - g (B.chains R y), ?_⟩
  simp only [Units.smul_def, map_add, map_sub, map_zsmul, A.differential_chains] at h ⊢
  rw [hgy]
  linear_combination hx + h

end Moves

end Published3.Links
