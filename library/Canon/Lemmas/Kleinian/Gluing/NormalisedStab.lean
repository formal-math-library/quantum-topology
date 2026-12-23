/-
The discs and stabilisers of gluing data in a normalisation.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscImage
import Canon.Lemmas.Kleinian.Gluing.Normalisation

/-!
# Discs and stabilisers in a normalisation

In a setting that is a normalisation of gluing data the translate of a disc by one is the disc of
the data moved by the normalisation of its group, and so its stabiliser is that of the data.

## Main results

* `Kleinian.Gluing.Setup.IsNormalisation.translate_one`: the discs.
* `Kleinian.Gluing.Setup.IsNormalisation.mem_glued_iff`: the stabilisers.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller
open scoped MatrixGroups OnePoint

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J} {ℋ : GluingData I J} {n : I → SL(2, ℂ)}
  {Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ}

/-- The translate of a disc is the disc of the data in the normalisation. -/
theorem IsNormalisation.translate_one (hN : S.IsNormalisation ℋ n Φ) (j : J) :
    S.translate j 1 = moebiusAtInfinity (n (S.piece j)) '' ℋ.U j := by
  rw [translate, mul_one, ← hN.disc_eq j, hN.piece_eq j, ← image_image (sphereMoebius (S.chart j)),
    preimage_image_eq _ (sphereMoebius (S.chart j)).injective]

/-- An element of a group stabilises a disc of the setting exactly when its preimage in the data
does. -/
theorem IsNormalisation.mem_glued_iff (hS : S.IsValid) (hv : ℋ.IsValid)
    (hN : S.IsNormalisation ℋ n Φ) (j : J) (g : SL(2, ℂ)) :
    S.chart j * ((n (S.piece j) * g * (n (S.piece j))⁻¹ : SL(2, ℂ)) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) * (S.chart j)⁻¹ ∈ (S.glued j).group ↔
      moebius g ∈ ℋ.stab j := by
  set m := n (S.piece j)
  set a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
    ((m * g * m⁻¹ : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
  have ha : ∀ p, Hyperbolic.sphereMoebius a (moebiusAtInfinity m p) =
      moebiusAtInfinity m (sphereMap (moebius g) p) := fun p => by
    rw [Hyperbolic.sphereMoebius_mk, sphereMap_moebius, moebiusAtInfinity_mul,
      moebiusAtInfinity_inv_apply, moebiusAtInfinity_mul]
  obtain ⟨x, hx⟩ := (hv.isJordanDisc j).isConnected.nonempty
  constructor
  · intro h
    have hag : moebius g ∈ ℋ.G (ℋ.piece j) := by
      rw [← hN.piece_eq j, ← hN.mem_group]
      exact ((hS.carries j).mem_group a).1 (by simpa [mul_assoc] using hS.glued_le j h)
    refine (hv.precise j j rfl _ hag ⟨sphereMap (moebius g) x, mem_image_of_mem _ hx, ?_⟩).2
    obtain ⟨p, hp, hpe⟩ := (hN.translate_one j).subset (mem_translate_of_mem hS h
      ((hN.translate_one j).symm.subset (mem_image_of_mem _ hx)))
    rw [ha] at hpe
    rwa [← (moebiusHomeomorph m).injective hpe]
  · intro h
    obtain ⟨hG, hU⟩ := Subgroup.mem_inf.1 h
    have hag : a ∈ (S.frame (S.piece j)).group := by
      rw [hN.mem_group, hN.piece_eq j]
      exact hG
    refine (hS.precise j j rfl a hag ⟨moebiusAtInfinity m x, ?_, ?_⟩).2
    · rw [hN.translate_one]
      exact mem_image_of_mem _ hx
    · rw [← one_mul a, S.mem_translate_mul, ha, hN.translate_one]
      exact mem_image_of_mem _ ((mem_setStabiliser.1 hU).subset (mem_image_of_mem _ hx))

end Kleinian.Gluing.Setup
