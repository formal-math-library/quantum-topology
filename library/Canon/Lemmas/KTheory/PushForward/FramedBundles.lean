/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ConjugationContinuity
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Universal
import Canon.Lemmas.FurtherProofs.PushPull.ExteriorTwisting

/-!
# Bundles of algebras of compact operators from representations

The compact operators of a unitary representation form a bundle over every space, with the group
acting by conjugation.  It has a family of frames that the group moves as the representation does,
and this determines it.

## Main definitions

* `KTheory.CompactOperatorBundle.ofRep`: the bundle of a representation.
* `KTheory.CompactOperatorBundle.IsFramedBy`: a family of frames moved by a representation.

## Main results

* `KTheory.CompactOperatorBundle.IsFramedBy.exists_isBundleMap`: such bundles are isomorphic.
* `KTheory.CompactOperatorBundle.IsFramedBy.nonempty_pairing`: their tensor products.
-/

noncomputable section

open Topology

namespace KTheory

/-- The projective representation that a unitary representation is. -/
def ProjectiveRep.ofRep {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : G →* unitary (H →L[ℂ] H)) : ProjectiveRep G H :=
  ⟨π, ⟨1, by simp⟩, fun g h => ⟨1, norm_one, by simp⟩⟩

namespace CompactOperatorBundle

section ofRep

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (X : Type*) [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {π : G →* unitary (H →L[ℂ] H)}

/-- The product bundle with the algebra of compact operators of a representation as its fibre, on
which the group acts by conjugation. -/
def ofRep (hπ : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) :
    CompactOperatorBundle G X H ((ProjectiveRep.ofRep π).Frames X) :=
  (ProjectiveRep.ofRep π).twisting (Frame.continuous_conj_of_strong fun v => by
    have h : (fun g => star (π g : H →L[ℂ] H) v) = fun g => (π g⁻¹ : H →L[ℂ] H) v :=
      funext fun g => by rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star]
    exact h ▸ (hπ v).comp continuous_inv)

end ofRep

variable {G X Y H H₁ H₂ P P₁ P₂ Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁] [MulAction G P₁]
  [TopologicalSpace P₂] [MulAction G P₂] [TopologicalSpace Q] [MulAction G Q]

/-- A continuous family of frames, one over each point, that the group moves by the operators of a
representation. -/
structure IsFramedBy (τ : CompactOperatorBundle G X H P) (π : G →* unitary (H →L[ℂ] H))
    (s : X → P) : Prop where
  /-- The family is continuous. -/
  continuous_frame : Continuous s
  /-- There is one frame over each point. -/
  proj_frame : ∀ x, τ.proj (s x) = x
  /-- The group moves it by the representation. -/
  smul_frame : ∀ (g : G) x, g • s x = τ.act (s (g • x)) (π g)

/-- The frames of the bundle of a representation. -/
theorem isFramedBy_ofRep [IsTopologicalGroup G] {π : G →* unitary (H →L[ℂ] H)}
    (hπ : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) :
    (ofRep X hπ).IsFramedBy π fun x => (x, Frame.one) where
  continuous_frame := continuous_id.prodMk continuous_const
  proj_frame _ := rfl
  smul_frame _ _ := rfl

/-- The frames of a trivial bundle. -/
theorem isFramedBy_trivialTwisting :
    (trivialTwisting G X H).IsFramedBy 1 fun x => (x, Frame.one) where
  continuous_frame := continuous_id.prodMk continuous_const
  proj_frame _ := rfl
  smul_frame _ _ := rfl

namespace IsFramedBy

variable {ρ : CompactOperatorBundle G X H P} {τ : CompactOperatorBundle G X H Q}
  {π : G →* unitary (H →L[ℂ] H)} {s : X → P} {t : X → Q}

/-- Two bundles with frames moved by one representation are isomorphic. -/
theorem exists_isBundleMap (hs : ρ.IsFramedBy π s) (ht : τ.IsFramedBy π t) :
    ∃ F, IsBundleMap ρ τ id F := by
  choose u hu using fun p => ρ.exists_act_eq (s (ρ.proj p)) p (hs.proj_frame _)
  have key : ∀ p x v, ρ.proj p = x → ρ.act (s x) v = p → τ.act (t (ρ.proj p)) (u p) =
      τ.act (t x) v := by
    rintro p _ v rfl h
    exact (τ.act_eq_act_iff _ _ _).2 ((ρ.act_eq_act_iff _ _ _).1 ((hu p).trans h.symm))
  refine ⟨fun p => τ.act (t (ρ.proj p)) (u p), continuous_iff_continuousAt.2 fun p₀ => ?_,
    fun p => (τ.proj_act _ _).trans (ht.proj_frame _), fun p v => ?_, fun g p => ?_⟩
  · obtain ⟨O, hO, hpO, -, v, hv, hv'⟩ := ρ.exists_act_lift_near (f := id)
      (g := fun p => s (ρ.proj p)) isOpen_univ continuous_id.continuousOn
      (hs.continuous_frame.comp ρ.continuous_proj).continuousOn
      (fun p _ => (hs.proj_frame _).symm) (y₀ := p₀) trivial
    exact ((τ.continuousOn_act_of_strong hv
      (ht.continuous_frame.comp ρ.continuous_proj).continuousOn).congr
        fun p h => key p _ _ rfl (hv' p h)).continuousAt (hO.mem_nhds hpO)
  · rw [key _ (ρ.proj p) (u p * v) (ρ.proj_act p v) (by rw [← ρ.act_mul, hu]), ← τ.act_mul]
  · rw [key _ (g • ρ.proj p) (π g * u p) (ρ.proj_smul g p)
      (by rw [← ρ.act_mul, ← hs.smul_frame, ← ρ.smul_act, hu]), ← τ.act_mul, ← ht.smul_frame,
      ← τ.smul_act]

/-- An element of the group that fixes a frame acts by a scalar. -/
theorem exists_eq_smul_one (ht : τ.IsFramedBy π t) {g : G} {q : Q} (hq : g • q = q) :
    ∃ z : ℂ, (π g : H →L[ℂ] H) = z • (1 : H →L[ℂ] H) := by
  obtain ⟨u, hu⟩ := τ.exists_act_eq (t (τ.proj q)) q (ht.proj_frame _)
  have hx : g • τ.proj q = τ.proj q := by rw [← τ.proj_smul, hq]
  have h : τ.act (t (τ.proj q)) (π g * u) = τ.act (t (τ.proj q)) u := by
    rw [← τ.act_mul, ← congrArg t hx, ← ht.smul_frame, ← τ.smul_act, hu, hx, hu, hq]
  obtain ⟨z, hz⟩ := (τ.act_eq_act_iff _ _ _).1 h
  have h := congrArg (fun A => A * star (u : H →L[ℂ] H)) hz
  rw [Submonoid.coe_mul, smul_mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem u.2, mul_one] at h
  exact ⟨z, h⟩

end IsFramedBy

section tensor

variable {G X Y H H₁ H₂ P₁ P₂ Q : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [Unique Y] [MulAction G Y]
  [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace Q] [MulAction G Q] {τ₁ : CompactOperatorBundle G X H₁ P₁}
  {τ₂ : CompactOperatorBundle G Y H₂ P₂} {τ : CompactOperatorBundle G X H Q}
  {π₁ : G →* unitary (H₁ →L[ℂ] H₁)} {π₂ : G →* unitary (H₂ →L[ℂ] H₂)}
  {π : G →* unitary (H →L[ℂ] H)} {s₁ : X → P₁} {s₂ : Y → P₂} {t : X → Q}

/-- **The tensor product of two representations** gives the tensor product of their bundles. -/
theorem IsFramedBy.nonempty_pairing (h₁ : τ₁.IsFramedBy π₁ s₁) (h₂ : τ₂.IsFramedBy π₂ s₂)
    (h : τ.IsFramedBy π t) {T : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : H₁ × H₂ => T q.1 q.2)).topologicalClosure = ⊤)
    (hπ : ∀ g v w, T ((π₁ g : H₁ →L[ℂ] H₁) v) ((π₂ g : H₂ →L[ℂ] H₂) w) =
      (π g : H →L[ℂ] H) (T v w)) : Nonempty (Pairing τ₁ τ₂ τ EquivariantMap.fst) := by
  obtain ⟨P, _, _, ρ, ⟨μ₀⟩⟩ := exists_pairing_of_tensor τ₁ τ₂ hT hd EquivariantMap.fst
    (Homeomorph.prodUnique X Y).isHomeomorph
  obtain ⟨μ, hμ⟩ := μ₀.exists_tensor_eq hT hd
  have hρ : ρ.IsFramedBy π fun x => μ.frame (s₁ x) (s₂ default) :=
    { continuous_frame := μ.continuous_frame.comp (h₁.continuous_frame.prodMk continuous_const)
      proj_frame := fun x => (μ.proj_frame _ _).trans (h₁.proj_frame x)
      smul_frame := fun g x => by
        obtain ⟨w₁, hw₁, e₁⟩ := μ.frame_act_left (s₁ (g • x)) (τ₂.act (s₂ default) (π₂ g)) (π₁ g)
        obtain ⟨w₂, hw₂, e₂⟩ := μ.frame_act_right (s₁ (g • x)) (s₂ default) (π₂ g)
        have hw : w₂ * w₁ = π g := Subtype.ext (μ.ext_of_tensor fun v w => by
          rw [Submonoid.coe_mul, hw₁, hw₂, mul_apply_eq_comp, μ.left_tensor,
            μ.right_tensor, hμ, hπ])
        rw [← μ.frame_smul, h₁.smul_frame, h₂.smul_frame, Subsingleton.elim (g • default) default,
          e₁, e₂, ρ.act_mul, hw] }
  obtain ⟨F, hF⟩ := hρ.exists_isBundleMap h
  exact ⟨μ.mapTarget hF fun _ => rfl⟩

end tensor

end CompactOperatorBundle

end KTheory
