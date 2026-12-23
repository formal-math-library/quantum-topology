/-
The logarithms of the ends of a slide of a word path in hierarchical position are tempered.
-/
import Canon.Lemmas.Kontsevich.Plat.HierParameters
import Canon.Lemmas.KZAssociator.AsymptoticMaps

/-!
# Tempered logarithms of the hierarchical parameters

In the scale of the base point `x (p + 1)`, the slide of a letter at the place `p` of a word
path with the hierarchical parameters `Kontsevich.Plat.hierBase`, `Kontsevich.Plat.hierRadius`
starts at `ε` and stops at the distance `2 * ε ^ 2` from `1`.  The complex logarithms of these
two numbers are tempered functions of `ε` (`KZAssociator.tempered`):
`Kontsevich.Plat.log_id_mem_tempered` and `Kontsevich.Plat.log_two_mul_sq_mem_tempered`.
-/

open Filter Topology KZAssociator

namespace Kontsevich.Plat

/-- The complex logarithm of `ε` is tempered. -/
theorem log_id_mem_tempered : (fun ε : ℝ => Complex.log (ε : ℂ)) ∈ tempered :=
  mem_tempered_congr log_mem_tempered (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (Complex.ofReal_log (le_of_lt hε)).symm)

/-- The complex logarithm of `2 * ε ^ 2` is tempered. -/
theorem log_two_mul_sq_mem_tempered :
    (fun ε : ℝ => Complex.log ((2 * ε ^ 2 : ℝ) : ℂ)) ∈ tempered :=
  mem_tempered_congr (log_const_mul_pow_mem_tempered (r := 2) two_pos 2) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (Complex.ofReal_log (by positivity)).symm)

end Kontsevich.Plat
