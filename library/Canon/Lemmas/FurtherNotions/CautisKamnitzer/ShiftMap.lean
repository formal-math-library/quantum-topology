/-
The nilpotent endomorphism as a map of line bundles.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.FlatCover
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CrossingFlat
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedChart
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelSheavesCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.StepTransfer
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CapCoefficient
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.HomogeneousBases
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientHom

/-!
# The nilpotent endomorphism as a map of line bundles

The endomorphism `z` lowers the members of a chain by one, so it gives a map from each line bundle
`E` to the previous one.  It changes the weights and is not zero.

## Main definitions

* `FurtherNotions.CautisKamnitzer.shiftLinearHom`: the map.
-/

noncomputable section

open CautisKamnitzer CategoryTheory AlgebraicGeometry GradedRingDiagram

namespace FurtherNotions.CautisKamnitzer

variable {N n : ℕ} (hn : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- The endomorphism `z` as a map from a line bundle to the previous one, which raises the weights
by `-d`. -/
def shiftLinearHom : (lineData hn d w i.succ).LinearHom (lineData hn d w i.castSucc) (-d) where
  lin U := shift _ N
  mem_num U v hv := (chartChain hn U).map_shift_member (k := i + 1) (by omega) ⟨v, hv, rfl⟩
  mem_den U v _ hv := (chartChain hn U).map_shift_member (k := i) (by omega) ⟨v, hv, rfl⟩
  piece U v k _ hv := shift_mem_piece d w hv
  natural {U V} h v hv := by
    convert Submodule.zero_mem ((lineData hn d w i.castSucc).den V) using 1
    exact sub_eq_zero.2 (shift_comp (chartRes hn h).toRingHom v)

/-- It is not zero. -/
theorem shiftLinearHom_ne_zero : (shiftLinearHom hn d w i).toHomTwist ≠ 0 := fun h => by
  let U : ChartSet (n + 2) := ⟨Finset.univ, Finset.univ_nonempty⟩
  have := isDomain_chartOverlap hn U
  refine (isUniversalFor_chartChain hn U).not_map_shift_member_le (w := chartWord U) (hn := hn)
    (Finset.mem_image_of_mem (wordFrame hn) U.2.choose_spec) (a := i) (by omega)
    (Submodule.map_le_iff_le_comap.2 ?_)
  refine ((isQuasicoherent_lineData hn d w i.succ).num (le_refl U)).trans (Submodule.span_le.2 ?_)
  rintro _ ⟨v, ⟨hv, k, hk⟩, rfl⟩
  let A : (chartDiagram hn d w).Site := ⟨U, k - d⟩
  have hA : k = ((Site.shiftWeight (-d)).obj A).wt := by
    show k = k - d - -d
    ring
  let x : (lineData hn d w i.succ).weightPart ((Site.shiftWeight (-d)).obj A) := ⟨v, hv, hA ▸ hk⟩
  have h1 := ((shiftLinearHom hn d w i).toHomTwist_eq_zero_iff x).1 (by rw [h]; rfl)
  have h2 : (chartDiagram hn d w).res (le_refl U) ∘ v = v :=
    funext fun p => (chartDiagram hn d w).res_self U (v p)
  have h3 : v ∈ ((chartChain hn U).member i).comap (shift (chartOverlap hn U) N) := h1
  exact (congrArg (· ∈ ((chartChain hn U).member i).comap (shift (chartOverlap hn U) N)) h2).mpr h3

end FurtherNotions.CautisKamnitzer

end
