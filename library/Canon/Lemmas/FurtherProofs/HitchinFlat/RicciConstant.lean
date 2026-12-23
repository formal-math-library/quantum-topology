/-
The constant in the equation of the Ricci potentials of a closed moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.QuantumDensity
import Canon.Lemmas.FurtherProofs.HitchinFlat.RicciForm

/-!
# The constant of the Ricci potentials

The moduli space of flat `SU(n)`-connections with holonomy `exp (2πi d/n)` around a point is a
closed manifold when all its points are irreducible.  For each of its complex structures the
equation `Ric = 2lω + 2√-1 ∂∂̄F`, with the curvature form `ω` of the line bundle, then has a
solution `F` for no number `l` but `gcd(n, d)`.

## Main results

* `FurtherProofs.eq_gcd_of_solvesRicciEquation`
-/

open FurtherTheory.Faithful FlatConnection Manifold QuantumRep.SUn FurtherProofs.HitchinFlat
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherProofs

variable {g n : ℕ} {d : ZMod n}

/-- The function `F` on the moduli space solves the equation `Ric = 2lω + 2√-1 ∂∂̄F` for the complex
structure of the point `h` of Teichmüller space and the curvature form `ω` of the line bundle. -/
def SolvesRicciEquation (Q : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (l : ℝ) (F : irreducibleModuli g n d → ℝ) : Prop :=
  letI := Q.charted
  letI := Q.isManifold
  ∃ (K : KahlerStructure (𝓡 (moduliDim g n)) fun m => (2 * Real.pi) • Q.symplecticForm m)
    (ric : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ]
      TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] ℝ),
    K.J = Q.J h hh ∧ IsRicciForm K ric ∧ ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ F ∧
    ∀ X Y : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m,
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        (fun m => (⟨m, X m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) →
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        (fun m => (⟨m, Y m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) →
      ∀ m, ric m (X m) (Y m) = 2 * l * ((2 * Real.pi) • Q.symplecticForm m) (X m) (Y m) +
        ddc K F X Y m

/-- **The constant of Ricci potentials.** On a moduli space of irreducible representations the
equation `Ric = 2lω + 2√-1 ∂∂̄F`, for the curvature form `ω` of the line bundle, has a solution `F`
only for `l = gcd(n, d)`. -/
theorem eq_gcd_of_solvesRicciEquation {Q : QuantumModuli g n d}
    (hirr : irreducibleModuli g n d = Set.univ) (hn : 2 ≤ n)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) {l : ℝ}
    {F : irreducibleModuli g n d → ℝ} (hF : SolvesRicciEquation Q h hh l F) :
    l = Nat.gcd n d.val := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have := compactSpace_moduli (g := g) (n := n) (d := d)
  have : CompactSpace (irreducibleModuli g n d) :=
    isCompact_iff_compactSpace.1 (hirr ▸ isCompact_univ)
  have := connectedSpace_irreducibleModuli Q.two_le_genus Q.rank_pos hirr
  obtain ⟨K, ric, hKJ, hric, hFs, hR⟩ := hF
  obtain ⟨Φ, hΦ, hlevi⟩ := exists_quantumDensity (Q := Q) hirr (V := ℝ) (c := fun _ => h)
    (fun _ => hh) (fun _ _ _ => contDiff_const) (m := (n ^ 2 - 1) * (g - 1)) rfl
  have hm : 0 < (n ^ 2 - 1) * (g - 1) :=
    Nat.mul_pos (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hn))
      (Nat.sub_pos_of_lt Q.two_le_genus)
  have hK : IsKahlerForm (𝓡 (moduliDim g n)) (fun x => K.J x) Q.form := by
    rw [hKJ]
    exact isKahlerForm_form Q hh
  refine eq_of_ricciEquation hK (fun _ _ _ => rfl) (Φ := Φ 0)
    (hΦ.comp (contMDiff_const.prodMk contMDiff_id)) (fun p => ?_) hric hFs hR ⟨0, hm⟩
  obtain ⟨c, hp, hc⟩ := exists_isHolomorphicChart
    (HasHolomorphicCoordinates.hasHolomorphicFunctionsAt
      (hasHolomorphicFamilies_charted Q.toPrequantumModuli).hasHolomorphicCoordinates hh p)
    (finrank_euclideanSpace_fin.trans rfl)
  refine ⟨c, hp, fun x hx => (contMDiffAt_pi_space.2 fun a =>
    (hc.holomorphic x hx a).1).contMDiffWithinAt, hc.contMDiffOn_symm, fun q hq v => ?_, ?_⟩
  · have h1 := hc.rawDeriv_symm_I_smul (c.map_source hq) v
    rw [c.left_inv hq] at h1
    rw [hKJ]
    exact h1
  · have h1 := hlevi 0 c.symm (c p) (hc.isHolomorphicParam (c.map_source hp))
    push_cast at h1
    exact h1

end FurtherProofs

end
