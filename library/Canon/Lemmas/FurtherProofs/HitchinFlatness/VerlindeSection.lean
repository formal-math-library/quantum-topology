/-
Smooth sections of the Verlinde bundle in coordinates on Teichmüller space.
-/
import Canon.Lemmas.FurtherProofs.HitchinFlatness.SmoothAlongPaths
import Canon.QuantumRep.SUn.HitchinFlatness

/-!
# Smooth sections of the Verlinde bundle

A section of the Verlinde bundle that is smooth along all smooth two-parameter families of points of
Teichmüller space is smooth in all smooth families of such points, so in all smooth coordinates.

## Main result

* `QuantumRep.SUn.QuantumModuli.isSmoothVerlindeSection_iff_contMDiff`
-/

open FlatConnection
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) (k : ℕ+)

/-- **A smooth section of the Verlinde bundle** is a holomorphic section `S h` of `L_h^k` for every
point `h` of Teichmüller space, the same for two markings of one point, such that `S` is smooth as a
function on the product with the moduli space in all smooth parameters of Teichmüller space: when
the matrices of the marked Fuchsian representations `h z` depend smoothly on `z ∈ F`, for instance
in coordinates, `(z, p) ↦ S (h z) p` is smooth. -/
theorem isSmoothVerlindeSection_iff_contMDiff
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ} :
    Q.IsSmoothVerlindeSection k S ↔
      (∀ h hh, S h ∈ Q.verlindeFibre k h hh) ∧
      (∀ h h', SameMarkedStructure h h' → S h' = S h) ∧
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        (h : F → SurfaceGroupExtension g →* SL(2, ℝ)), (∀ z, IsTeichmullerPoint (h z)) →
        (∀ x i j, ContDiff ℝ ∞ fun z => (markedGenerator (h z) x).1 i j) →
          ContMDiff (𝓘(ℝ, F).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
            fun q : F × {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} => S (h q.1) q.2 := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun H F _ _ _ h hh hs => ?_,
    fun H Γ hΓ => H (ℝ × ℝ) (fun z => Γ z.1 z.2) (fun z => (hΓ.1 z.1).1 z.2) hΓ.2.2⟩
  refine FurtherProofs.HitchinFlatness.contMDiff_of_smooth_paths fun z hz => ?_
  have h1 := H (fun _ t => h (z t)) ⟨fun _ => ⟨fun t => hh _, fun x i j => (hs x i j).comp hz⟩,
    fun t => ⟨fun _ => hh _, fun x i j =>
      contDiff_const (c := (markedGenerator (h (z t)) x).1 i j)⟩,
    fun x i j => ((hs x i j).comp hz).comp contDiff_snd⟩
  exact h1.comp (((contMDiff_const (c := (0 : ℝ))).prodMk_space contMDiff_fst).prodMk
    contMDiff_snd)

end QuantumRep.SUn.QuantumModuli

end
