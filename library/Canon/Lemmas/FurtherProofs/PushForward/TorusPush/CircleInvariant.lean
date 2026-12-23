/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.ChangeGroup
import Canon.Lemmas.KTheory.Sections.MapsAlong
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.FixedCircle

/-!
# Classes of sections that a circle of linear maps leaves fixed

A circle acts on a representation `V` by linear maps.  The classes of an algebra that maps to
sections over `B × V` which are fixed by the circle, and zero at its fixed points, go to zero.

## Main results

* `KTheory.CompactOperatorBundle.k0Map_eq_zero_of_circle`: this vanishing.
-/

noncomputable section

open Topology

namespace KTheory

/-- The change of group to a product and back. -/
theorem AlgAction.k0Map_k0Restrict_fst {K S A : Type*} [Group K] [TopologicalSpace K] [Group S]
    [TopologicalSpace S] [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] (α : AlgAction K A) (hc : Continuous (MonoidHom.inl K S))
    (hf : ((α.comap (MonoidHom.fst K S) continuous_fst).comap (MonoidHom.inl K S) hc).IsEquivariant
      α (NonUnitalAlgHom.id ℂ A)) (y : α.k0) :
    k0Map (NonUnitalAlgHom.id ℂ A) hf ((α.comap (MonoidHom.fst K S) continuous_fst).k0Restrict
      (MonoidHom.inl K S) hc (α.k0Restrict (MonoidHom.fst K S) continuous_fst y)) = y := by
  have h := α.k0Restrict_k0Restrict (φ := MonoidHom.fst K S) continuous_fst hc y
  refine (congrArg (k0Map (NonUnitalAlgHom.id ℂ A) hf) h).trans ?_
  exact α.k0Map_k0Restrict_id (f := NonUnitalAlgHom.id ℂ A) (fun _ _ => rfl) (fun _ => rfl) y

namespace CompactOperatorBundle

variable {K B H P V A : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [IsMulCommutative K] [ConnectedSpace K] [TopologicalSpace B] [MulAction K B]
  [ContinuousSMul K B] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction K P] (τ : CompactOperatorBundle K B H P)
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] [DistribMulAction K V]
  [SMulCommClass K ℝ V] [ContinuousSMul K V] (ρ : Circle →* (V →L[ℝ] V))
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {α : AlgAction K A} {φ : A →ₙₐ[ℂ] (τ.prodSpace V).Sections}

/-- **Classes that come from sections fixed by a circle** of linear maps of `V`, and zero at its
fixed points, are zero. -/
theorem k0Map_eq_zero_of_circle (hρ : Continuous fun q : Circle × V => ρ q.1 q.2)
    (hρk : ∀ s (k : K) v, ρ s (k • v) = k • ρ s v)
    (hφ : α.IsEquivariant (τ.prodSpace V).sectionsAction φ)
    (hinv : ∀ a p v s, φ a (p, ρ s v) = φ a (p, v))
    (h₀ : ∀ a p v, (∀ s, ρ s v = v) → φ a (p, v) = 0) (y : α.k0) :
    AlgAction.k0Map φ hφ y = 0 := by
  let _ : MulAction (K × Circle) B := MulAction.compHom B (MonoidHom.fst K Circle)
  let _ : MulAction (K × Circle) P := MulAction.compHom P (MonoidHom.fst K Circle)
  let _ : DistribMulAction (K × Circle) V :=
    { smul := fun g v => g.1 • ρ g.2 v
      one_smul := fun v => by
        change (1 : K) • ρ 1 v = v
        simp
      mul_smul := fun g h v => by
        change (g.1 * h.1) • ρ (g.2 * h.2) v = g.1 • ρ g.2 (h.1 • ρ h.2 v)
        rw [hρk, map_mul, mul_smul]
        rfl
      smul_zero := fun g => by
        change g.1 • ρ g.2 0 = 0
        simp
      smul_add := fun g v w => by
        change g.1 • ρ g.2 (v + w) = g.1 • ρ g.2 v + g.1 • ρ g.2 w
        simp }
  have : ContinuousSMul (K × Circle) B :=
    ⟨(continuous_fst.comp continuous_fst).smul continuous_snd⟩
  have : ContinuousSMul (K × Circle) V := ⟨(continuous_fst.comp continuous_fst).smul
    (hρ.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  have : SMulCommClass (K × Circle) ℝ V := ⟨fun g c v => by
    change g.1 • ρ g.2 (c • v) = c • g.1 • ρ g.2 v
    rw [map_smul, smul_comm]⟩
  let τ' := τ.comapGroup (MonoidHom.fst K Circle) continuous_fst (fun _ _ => rfl) fun _ _ => rfl
  let i : (τ.prodSpace V).Sections →ₙₐ[ℂ] (τ'.prodSpace V).Sections :=
    { toFun := fun s => Sections.mk s s.isSection
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  let i' : (τ'.prodSpace V).Sections →ₙₐ[ℂ] (τ.prodSpace V).Sections :=
    { toFun := fun s => Sections.mk s s.isSection
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  have hi : (α.comap (MonoidHom.fst K Circle) continuous_fst).IsEquivariant
      (τ'.prodSpace V).sectionsAction (i.comp φ) := fun g a => Sections.ext fun p => by
    refine (congrArg (fun s : (τ.prodSpace V).Sections => s p) (hφ g.1 a)).trans ?_
    change φ a (g.1⁻¹ • p) = φ a (g.1⁻¹ • p.1, g.1⁻¹ • ρ g.2⁻¹ p.2)
    rw [← hρk, hinv]
    rfl
  have hc : Continuous (MonoidHom.inl K Circle) := continuous_id.prodMk continuous_const
  have hi' : ((τ'.prodSpace V).sectionsAction.comap (MonoidHom.inl K Circle) hc).IsEquivariant
      (τ.prodSpace V).sectionsAction i' := fun k s => Sections.ext fun p => by
    change s ((k⁻¹ : K) • p.1, (k⁻¹ : K) • ρ 1⁻¹ p.2) = s (k⁻¹ • p)
    rw [inv_one, map_one]
    rfl
  have h := k0Map_eq_zero_of_fixed τ' (α.comap (MonoidHom.fst K Circle) continuous_fst) ?_ _ hi ?_
    (α.k0Restrict (MonoidHom.fst K Circle) continuous_fst y)
  · have h' := AlgAction.k0Map_k0Restrict_k0Map hc hi hφ hi' (g := NonUnitalAlgHom.id ℂ A)
      (fun _ _ => rfl) (fun _ => rfl) (α.k0Restrict (MonoidHom.fst K Circle) continuous_fst y)
    rw [h, map_zero, map_zero] at h'
    exact (congrArg (AlgAction.k0Map φ hφ) (α.k0Map_k0Restrict_fst hc _ y)).symm.trans h'.symm
  · exact fun s p => one_smul K p
  · refine fun a p v hv => h₀ a p v fun s => ?_
    have h := hv s
    exact (one_smul K (ρ s v)).symm.trans h

end CompactOperatorBundle

end KTheory

end
