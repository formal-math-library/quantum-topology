/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.RepresentationClass.Ring

/-!
# Twisted representations and the twisted group of a point

At a frame of a twisting of a point the extension of the group acts on the Hilbert space.  As a
twisting for the extension the twisting is split.  So the representations of the extension on which
the scalars act as scalars are the images of the equivariant idempotent matrices of compact
operators, and their classes are the twisted group of the point.

## Main results

* `FurtherNotions.RepresentationClass.exists_isTwisted`: a splitting twists representations.
* `FurtherNotions.RepresentationClass.exists_twistedIdempotent`: a twisted representation is an image.
* `FurtherNotions.RepresentationClass.k0Equiv_of_twistedIdempotent`: the class of its idempotent.
-/

noncomputable section

open KTheory CompactOperatorBundle

namespace FurtherNotions.RepresentationClass

variable {G Z H Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Z] [MulAction G Z]
  [ContinuousSMul G Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace Q] [MulAction G Q] (σ : CompactOperatorBundle G Z H Q) (p : Q)

/-! ### The twisting for the extension of a frame -/

/-- The extension of a frame acts on the base through the group. -/
local instance : MulAction (σ.FrameExtension p) Z :=
  MulAction.compHom Z (σ.frameHom p)

/-- The extension of a frame acts on the frames through the group. -/
local instance : MulAction (σ.FrameExtension p) Q :=
  MulAction.compHom Q (σ.frameHom p)

/-- Its action on the base is continuous. -/
local instance : ContinuousSMul (σ.FrameExtension p) Z :=
  ⟨((σ.continuous_frameHom p).comp continuous_fst).smul continuous_snd⟩

/-- A twisting as one for the extension of a frame. -/
abbrev overExtension : CompactOperatorBundle (σ.FrameExtension p) Z H Q :=
  σ.comapGroup (σ.frameHom p) (σ.continuous_frameHom p) (fun _ _ => rfl) fun _ _ => rfl

variable {σ p}

/-- The representation on the Hilbert space splits it. -/
theorem smul_eq_act_frameUnitary (z : σ.FrameExtension p) :
    z • p = (overExtension σ p).act p (σ.frameUnitary p z) :=
  σ.frameHom_smul p z

/-- The extension acts on the sections through the group. -/
theorem action_overExtension (z : σ.FrameExtension p) :
    (overExtension σ p).action z = σ.action (σ.frameHom p z) := by
  have h : (overExtension σ p).translate z = σ.translate (σ.frameHom p z) :=
    NonUnitalAlgHom.ext fun f => Subtype.ext (funext fun q =>
      congrArg (fun g : G => f.1 (g • q)) (map_inv (σ.frameHom p) z))
  exact congrArg (fun t : σ.sectionAlgebra →ₙₐ[ℂ] σ.sectionAlgebra =>
    Unitization.lift ((Unitization.inrNonUnitalAlgHom ℂ σ.sectionAlgebra).comp t)) h

/-- **The twisted representation of a representation.**  When the group moves the frame through a
unitary representation `π`, each representation `V` of the group is one of the extension on which
the scalars act as scalars, the same as `V` on the elements that `π` gives. -/
theorem exists_isTwisted {π : G →* unitary (H →L[ℂ] H)} {k : ℕ}
    {V : G →* Matrix (Fin k) (Fin k) ℂ}
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = σ.act p (π g))
    (hV : Continuous V) :
    ∃ W : σ.FrameExtension p →* Matrix (Fin k) (Fin k) ℂ, Continuous W ∧
      IsTwisted (σ.frameHom p) (σ.frameScalar p) W ∧
      ∀ z, σ.frameUnitary p z = π (σ.frameHom p z) → W z = V (σ.frameHom p z) := by
  obtain ⟨χ, hχc, hχ⟩ := exists_character (σ := overExtension σ p) (p := p)
    (π := σ.frameUnitary p) (π' := π.comp (σ.frameHom p)) (w := 1)
    (σ.continuous_frameRep_apply p) smul_eq_act_frameUnitary
    (fun v => (hπc v).comp (σ.continuous_frameHom p)) fun z => by
      rw [(overExtension σ p).act_one]
      exact hπ (σ.frameHom p z)
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hχ' : ∀ z, σ.frameRep p z v = (χ z : ℂ) • (π (σ.frameHom p z) : H →L[ℂ] H) v := fun z =>
    hχ z v
  refine ⟨smulRep χ (V.comp (σ.frameHom p)), continuous_smulRep hχc
    (hV.comp (σ.continuous_frameHom p)), fun z hz => ?_, fun z hz => ?_⟩
  · have h : (χ z : ℂ) • v = σ.frameScalar p z • v := by
      have h := (hχ' z).symm.trans
        (congrArg (fun T : H →L[ℂ] H => T v) (σ.frameRep_eq_frameScalar_smul_one p hz))
      rwa [hz, map_one] at h
    show (χ z : ℂ) • V (σ.frameHom p z) = _
    rw [hz, map_one, smul_left_injective ℂ hv h]
  · have h : (χ z : ℂ) • (π (σ.frameHom p z) : H →L[ℂ] H) v =
        (1 : ℂ) • (π (σ.frameHom p z) : H →L[ℂ] H) v := by
      rw [← hχ' z, one_smul, ← hz]
      rfl
    show (χ z : ℂ) • V (σ.frameHom p z) = _
    rw [smul_left_injective ℂ (fun h0 => hv ?_) h, one_smul]
    rw [← norm_eq_zero, ← Unitary.norm_map (π (σ.frameHom p z)) v, h0, norm_zero]

/-- An idempotent for the group as one for the extension. -/
def toExtension (e : EquivariantIdempotent σ.action) :
    EquivariantIdempotent (overExtension σ p).action where
  rank := e.rank
  rep := e.rep.comp (σ.frameHom p)
  continuous_rep := e.continuous_rep.comp (σ.continuous_frameHom p)
  matrix := e.matrix
  isIdempotentElem := e.isIdempotentElem
  equivariant z := by
    rw [action_overExtension]
    exact e.equivariant (σ.frameHom p z)

/-- An idempotent for the extension whose representation is one of the group, as one for the
group. -/
def ofExtension (e : EquivariantIdempotent (overExtension σ p).action)
    {ρ : G →* Matrix (Fin e.rank) (Fin e.rank) ℂ} (hρ : Continuous ρ)
    (h : ∀ z, ρ (σ.frameHom p z) = e.rep z) (hs : Function.Surjective (σ.frameHom p)) :
    EquivariantIdempotent σ.action where
  rank := e.rank
  rep := ρ
  continuous_rep := hρ
  matrix := e.matrix
  isIdempotentElem := e.isIdempotentElem
  equivariant g := by
    obtain ⟨z, rfl⟩ := hs g
    rw [h, ← action_overExtension]
    exact e.equivariant z

/-! ### The idempotent of a twisted representation -/

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {Y : Type*} [TopologicalSpace Y]
  [Unique Y] [MulAction G Y] [ContinuousSMul G Y] {τ : CompactOperatorBundle G Y H Q} {k : ℕ}
  {V : τ.FrameExtension p →* Matrix (Fin k) (Fin k) ℂ}

/-- **A twisted representation is the image of an idempotent** of the compact operators at a
frame. -/
theorem exists_twistedIdempotent (hV : Continuous V)
    (hs : IsTwisted (τ.frameHom p) (τ.frameScalar p) V) :
    ∃ (e : EquivariantIdempotent τ.action) (T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → H)),
      (∀ i j, (e.matrix i j).fst = 0) ∧ Function.Injective T ∧
      Set.range T = Set.range (matrixOperator p e.matrix) ∧
      ∀ z w, T ((V z).mulVec w) =
        tensorAction (e.rep.comp (τ.frameHom p)) (τ.frameUnitary p) z (T w) := by
  obtain ⟨e, T, he, hT, hr, hVT, htriv⟩ := exists_equivariantIdempotent (σ := overExtension τ p)
    (τ.continuous_frameRep_apply p) smul_eq_act_frameUnitary V hV
  have hsurj := (τ.isCompactOperatorModel p).surjective_proj
  obtain ⟨ρ, hρ, h⟩ := exists_rep_comp_eq hsurj (τ.continuous_frameHom p) e.rep e.continuous_rep
    fun z hz => htriv z _ (τ.frameRep_eq_frameScalar_smul_one p hz) (hs z hz)
  refine ⟨ofExtension e hρ h hsurj, T, he, hT, hr, fun z w => (hVT z w).trans ?_⟩
  exact congrArg (fun ρ => tensorAction ρ (τ.frameUnitary p) z (T w)) (MonoidHom.ext h).symm

/-- **The class of the idempotent is that of the representation** in the representation ring of the
extension. -/
theorem k0Equiv_of_twistedIdempotent (hV : Continuous V) {e : EquivariantIdempotent τ.action}
    {T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → H)} (he : ∀ i j, (e.matrix i j).fst = 0)
    (hT : Function.Injective T) (hr : Set.range T = Set.range (matrixOperator p e.matrix))
    (hVT : ∀ z w, T ((V z).mulVec w) =
      tensorAction (e.rep.comp (τ.frameHom p)) (τ.frameUnitary p) z (T w))
    (hc : equivariantK0.of e ∈ τ.sectionsAction.k0) :
    ((τ.isCompactOperatorModel p).k0Equiv ⟨equivariantK0.of e, hc⟩ :
        equivariantK0 (1 : τ.FrameExtension p →* (ℂ →ₐ[ℂ] ℂ))) =
      equivariantK0.of (EquivariantIdempotent.ofRep 1 V hV) := by
  refine equivariantK0.eq_of_character_eq fun z => ?_
  rw [equivariantK0.character_of_ofRep]
  let τ' := overExtension τ p
  have hE := τ.isEquivariant_restrictGroup (τ.frameHom p) (τ.continuous_frameHom p)
    (fun (_ : τ.FrameExtension p) (_ : Y) => rfl) fun (_ : τ.FrameExtension p) (_ : Q) => rfl
  let x := AlgAction.k0Map (τ.restrictGroup _ _ _ _) hE
    (τ.sectionsAction.k0Restrict (τ.frameHom p) (τ.continuous_frameHom p) ⟨equivariantK0.of e, hc⟩)
  have hx : x.1 = equivariantK0.of (toExtension (p := p) e) := by
    refine (AlgAction.unitK0Map_of _ hE
      (τ.sectionsAction.restrictIdempotent (τ.frameHom p) (τ.continuous_frameHom p) e)).trans ?_
    refine congrArg equivariantK0.of ?_
    simp only [EquivariantIdempotent.map, AlgAction.restrictIdempotent, toExtension]
    congr 1
    exact Matrix.ext fun i j => Unitization.ext (by simp) (by simp; rfl)
  have key := (τ.isCompactOperatorModel p).k0Equiv_k0Map_k0Restrict
    (τ'.isCompactOperatorModel p) (τ.continuous_frameHom p)
    (τ.continuous_frameExtensionMap p _ _ _ _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hE ⟨equivariantK0.of e, hc⟩
  let f : τ'.FrameExtension p := splittingHom (σ := τ') smul_eq_act_frameUnitary z
  have h := congrArg (equivariantK0.character f) key
  rw [equivariantK0.character_restrictMap] at h
  refine h.symm.trans ?_
  have hx' : x = ⟨equivariantK0.of (toExtension (p := p) e), hx ▸ x.2⟩ := Subtype.ext hx
  refine (congrArg (fun y => equivariantK0.character f ((τ'.isCompactOperatorModel p).k0Equiv y :
    equivariantK0 (1 : τ'.FrameExtension p →* (ℂ →ₐ[ℂ] ℂ)))) hx').trans ?_
  refine (character_k0Equiv_of_realisation smul_eq_act_frameUnitary (e := toExtension (p := p) e) he
    hT hr hVT _ f (z := 1) (one_smul ℂ _).symm).trans ?_
  rw [one_mul]
  rfl

end FurtherNotions.RepresentationClass

end
