/-
The Chern–Simons class of conjugate cusped structures.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Independence

/-!
# One class for conjugate groups

A Möbius transformation carries coordinates of the cusps of a structure to coordinates of the
cusps of every structure with the conjugate group, and admissible data to admissible data with
the same shapes and signs. So all gauges and fundamental domains of structures of finite volume
with conjugate groups give one class.

## Main results

* `FurtherTheory.ChernSimons.exists_isCuspCoordinates_of_map`
* `FurtherTheory.ChernSimons.chernSimonsClass_eq_of_map`
-/

noncomputable section

open Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.CompleteStructure MeasureTheory
  FiniteTypeFoundations Set
open scoped MatrixGroups

namespace FurtherTheory.ChernSimons

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : CompleteStructure X}
  {T : CompleteStructure Y} {A : SL(2, ℂ)} {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)}
  {a b : Fin k → ℂ}

/-- A structure whose group is conjugate to an oriented one by a Möbius transformation is
oriented. -/
theorem isOriented_of_map (hΓ : S.IsOriented)
    (hA : T.Γ = S.Γ.map (MulAut.conj (moebius A)).toMonoidHom) : T.IsOriented := by
  intro δ hδ
  rw [hA] at hδ
  obtain ⟨γ, hγ, rfl⟩ := hδ
  obtain ⟨B, rfl⟩ := hΓ hγ
  exact ⟨A * B * A⁻¹, by simp⟩

/-- The image of a horoball is the horoball of the product. -/
theorem moebius_image_horoball (A h : SL(2, ℂ)) :
    moebius A '' horoball h = horoball (A * h) := by
  rw [horoball, horoball, image_image]
  exact image_congr fun p _ => (mul_smul A h p).symm

/-- **The cusps of a conjugate group.** -/
theorem exists_isCuspCoordinates_of_map (h : S.IsCuspCoordinates m l g a b)
    (hA : T.Γ = S.Γ.map (MulAut.conj (moebius A)).toMonoidHom) :
    ∃ m' l' : Fin k → T.Γ, T.IsCuspCoordinates m' l' (fun i => A * g i) a b := by
  set c := (MulAut.conj (moebius A)).toMonoidHom
  have hmem : ∀ γ : S.Γ, c γ.1 ∈ T.Γ := fun γ => hA ▸ Subgroup.mem_map_of_mem c γ.2
  have happ : ∀ (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p, c γ (moebius A p) = moebius A (γ p) :=
    fun γ p => by
      show moebius A (γ ((moebius A)⁻¹ (moebius A p))) = _
      rw [IsometryEquiv.inv_apply_self]
  refine ⟨fun i => ⟨_, hmem (m i)⟩, fun i => ⟨_, hmem (l i)⟩,
    h.linearIndependent, fun i p => ?_, fun i p => ?_, fun i j δ hδ hne => ?_, ?_⟩
  · show c (m i).1 ((A * g i) • p) = (A * g i) • _
    rw [mul_smul, mul_smul, ← moebius_apply A, happ, h.shift_meridian, moebius_apply]
  · show c (l i).1 ((A * g i) • p) = (A * g i) • _
    rw [mul_smul, mul_smul, ← moebius_apply A, happ, h.shift_longitude, moebius_apply]
  · rw [hA] at hδ
    obtain ⟨γ, hγ, rfl⟩ := hδ
    have hne' : (γ '' horoball (g i) ∩ horoball (g j)).Nonempty := by
      obtain ⟨_, ⟨_, hq, rfl⟩, hq'⟩ := hne
      rw [← moebius_image_horoball] at hq hq'
      obtain ⟨q, hq, rfl⟩ := hq
      obtain ⟨q', hq', e⟩ := hq'
      rw [happ] at e
      exact ⟨q', ⟨q, hq, ((moebius A).injective e).symm⟩, hq'⟩
    obtain ⟨rfl, hcl⟩ := h.eq_of_nonempty i j γ hγ hne'
    refine ⟨rfl, ?_⟩
    have := Subgroup.mem_map_of_mem c hcl
    rwa [MonoidHom.map_closure, image_pair] at this
  · obtain ⟨K, hK, hcov⟩ := h.exists_cover
    refine ⟨moebius A '' K, hK.image (moebius A).continuous, fun p => ?_⟩
    obtain ⟨γ, hγ, hp⟩ := hcov ((moebius A)⁻¹ p)
    refine ⟨c γ, hA ▸ Subgroup.mem_map_of_mem c hγ, ?_⟩
    have e : c γ p = moebius A (γ ((moebius A)⁻¹ p)) := rfl
    rw [e]
    rcases hp with hp | hp
    · exact Or.inl ⟨_, hp, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      exact Or.inr (mem_iUnion.2 ⟨i, moebius_image_horoball A (g i) ▸ ⟨_, hi, rfl⟩⟩)

/-- **One class for conjugate groups.** -/
theorem chernSimonsClass_eq_of_map (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hvol : S.volume ≠ ⊤) (hvolT : T.volume ≠ ⊤)
    (hA : T.Γ = S.Γ.map (MulAut.conj (moebius A)).toMonoidHom)
    {f f' : UpperHalfSpace → SL(2, ℂ)} {F F' : Set UpperHalfSpace}
    (hf : S.IsGauge f) (hF : IsFundamentalDomain S.Γ F) (hf' : T.IsGauge f')
    (hF' : IsFundamentalDomain T.Γ F') :
    chernSimonsClass f F = chernSimonsClass f' F' := by
  have hT := isOriented_of_map hΓ hA
  obtain ⟨m', l', h'⟩ := exists_isCuspCoordinates_of_map h hA
  obtain ⟨D⟩ := exists_admissibleData hΓ h
  obtain ⟨G, hG, hGs⟩ := D.exists_strongFlattening hΓ h
  have hsign : (D.conj hA).sign = D.sign := funext (D.sign_conj hA)
  have hG' : FlattenedBloch.IsStrongFlattening D.gluing (D.conj hA).sign G := hsign ▸ hGs
  refine chernSimonsClass_eq_of_mk_eq ((sum_extendedRogers_eq_chernSimonsIntegral hΓ h hvol hf hF
    (D.hasDegreeOne hΓ h) D.idealization hG hGs).symm.trans ?_)
  rw [← sum_extendedRogers_eq_chernSimonsIntegral hT h' hvolT hf' hF'
    ((D.conj hA).hasDegreeOne hT h') (D.conj hA).idealization
    (fun t => (hG t).trans (D.shape_conj hA t).symm) hG']
  show ∑ t, D.sign t • extendedRogers (G t) = ∑ t, (D.conj hA).sign t • extendedRogers (G t)
  rw [hsign]
  rfl

end FurtherTheory.ChernSimons

end
