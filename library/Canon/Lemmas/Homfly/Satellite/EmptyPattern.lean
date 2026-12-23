/-
The satellite with the closed idempotent of the empty diagram.
-/
import Canon.Homfly.IdempotentClosure
import Canon.Homfly.Satellite
import Canon.Lemmas.Homfly.AistonMorton
import Canon.Lemmas.Homfly.Satellite.ClosureSatellite
import Canon.Lemmas.Homfly.SkeinPush
import Canon.Lemmas.Homfly.TorusPlethysm.IdempotentExists

/-!
# The empty pattern

The closed idempotent of a diagram without cells gives every satellite the value of the empty
link.
-/

noncomputable section

namespace Homfly

open Set

/-- **The satellite of the closed idempotent of a diagram without cells has the value of the empty
link.** -/
theorem value_pushMap_isIdempotentClosure_of_card_eq_zero {K : Type*} [Field K] {x v s : Kˣ}
    {μ : YoungDiagram} (hμ : μ.cells.card = 0)
    {Q : ClosedSkein Annulus.region x v ((s : K) - ((s⁻¹ : Kˣ) : K))}
    (hQ : Annulus.IsIdempotentClosure x v s μ Q) {k : ℕ}
    {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily (fun _ => Annulus.region) univ E)
    {X : ClosedSkein (univ : Set ℂ) x v ((s : K) - ((s⁻¹ : Kˣ) : K)) →ₗ[K] K}
    (hX : X (ClosedSkein.mk x v _ (ClosedLink.empty univ)) = 1) :
    X (ClosedSkein.pushMap hE x v _ fun _ => Q) = 1 := by
  obtain ⟨α, hα, hQ⟩ := hQ
  have key : ∀ (l : ℕ) (hl : μ.cells.card = l), l = 0 →
      braidSkeinClass ((x⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) l
        (aistonMortonAt x s μ hl) = 1 := by
    rintro l hl rfl
    exact braidSkeinClass_aistonMortonAt_zero x s μ hl
  have he : aistonMortonElement x s μ = 1 := by
    have e := key _ rfl hμ
    rwa [aistonMortonAt_self, ← mkAlgHom_eq_skeinClass] at e
  rw [he, mul_one] at hα
  rw [he] at hQ
  have hclo : Annulus.closure x v ((s : K) - ((s⁻¹ : Kˣ) : K)) μ.cells.card 1 =
      ClosedSkein.mk x v _ (ClosedLink.empty Annulus.region) := by
    have : ∀ l : ℕ, l = 0 → Annulus.closure x v ((s : K) - ((s⁻¹ : Kˣ) : K)) l 1 =
        ClosedSkein.mk x v _ (ClosedLink.empty Annulus.region) := by
      rintro l rfl
      rw [← map_one (SkeinAlgebra.ofBraid ((x⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K))),
        Annulus.closure_ofBraid, Annulus.braidClosure_zero]
    exact this _ hμ
  rw [hclo] at hQ
  have hQ' : Q = ((α⁻¹ : Kˣ) : K) • ClosedSkein.mk x v _ (ClosedLink.empty Annulus.region) := by
    rw [← hQ, smul_smul, Units.inv_mul, one_smul]
  have hempty : ClosedSkein.pushMap hE x v ((s : K) - ((s⁻¹ : Kˣ) : K))
      (fun _ => ClosedSkein.mk x v _ (ClosedLink.empty Annulus.region)) =
      ClosedSkein.mk x v _ (ClosedLink.empty univ) := by
    rw [ClosedSkein.pushMap_mk]
    refine congrArg (fun q => ClosedSkein.proj univ x v _ (Finsupp.single q 1))
      (IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_)
    refine (hE.points_pushUnion fun _ => (ClosedLink.empty Annulus.region).2).trans ?_
    simp [ClosedLink.empty, FramedCurves.points]
  have hval : X (ClosedSkein.pushMap hE x v _ fun _ => Q) = ((α⁻¹ : Kˣ) : K) ^ k := by
    simp only [hQ']
    rw [(ClosedSkein.pushMap hE x v _).map_smul_univ fun _ => ((α⁻¹ : Kˣ) : K), hempty,
      map_smul, hX, smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hone : (α : K) = 1 := by
    have h1 := congrArg (Annulus.closure x v ((s : K) - ((s⁻¹ : Kˣ) : K)) μ.cells.card) hα
    rw [map_smul, hclo] at h1
    have hE1 := isEmbeddingFamily_id_univ
    have h2 := congrArg (fun P => X (ClosedSkein.pushMap hE1 x v _ fun _ => P)) h1.symm
    have hempty' : ClosedSkein.pushMap hE1 x v ((s : K) - ((s⁻¹ : Kˣ) : K))
        (fun _ => ClosedSkein.mk x v _ (ClosedLink.empty Annulus.region)) =
        ClosedSkein.mk x v _ (ClosedLink.empty univ) := by
      rw [ClosedSkein.pushMap_mk]
      refine congrArg (fun q => ClosedSkein.proj univ x v _ (Finsupp.single q 1))
        (IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_)
      refine (hE1.points_pushUnion fun _ => (ClosedLink.empty Annulus.region).2).trans ?_
      simp [ClosedLink.empty, FramedCurves.points]
    rw [(ClosedSkein.pushMap hE1 x v _).map_smul_univ fun _ => (α : K), hempty', map_smul, hX,
      smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h2
    exact h2
  rw [hval, Units.val_inv_eq_inv_val, hone, inv_one, one_pow]

end Homfly
