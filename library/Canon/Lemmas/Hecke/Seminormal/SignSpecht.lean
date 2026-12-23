import Canon.Lemmas.Hecke.Seminormal.Bridge
import Canon.Lemmas.Hecke.Seminormal.ColumnShape
import Canon.Lemmas.Hecke.Seminormal.ColumnTableau
import Canon.Lemmas.Hecke.Seminormal.SignIdem

/-!
# The sign idempotent on the Specht modules

The standard tableau with all cells in one column is the only standard tableau of its shape
(`YoungDiagram.Std.eq_column_of_shape_eq`). Hence the sign idempotent of the Hecke algebra on
`n` strands at a generic parameter, which is the diagonal matrix unit of this tableau, acts as
the identity on the Specht module of the column with `n` cells
(`HeckeAlgebraB.Seminormal.Specht.signIdem_smul_of_eq`) and by zero on the Specht modules of the
other Young diagrams with `n` cells (`HeckeAlgebraB.Seminormal.Specht.signIdem_smul_of_ne`).
-/

namespace HeckeAlgebraB

namespace Seminormal

open YoungDiagram

variable {k : Type*} [Field k] {n : ℕ} {t : kˣ} (ht : ContentRep.Admissible t)
  (hq : IsGeneric (t : k))

/-- The sign idempotent acts by zero on the Specht module of a Young diagram that is not the
column. -/
theorem Specht.signIdem_smul_of_ne (μ : YD n) (hμ : μ.1 ≠ (Std.column n).shape)
    (v : Specht hq μ) : ContentRep.signIdem ht n • v = 0 := by
  refine (Specht.forall_smul_eq_zero_iff_seminormalRep ht hq μ _).2 (fun U V hU _ => ?_) v
  rw [ContentRep.seminormalRep_signIdem, Matrix.single_apply, if_neg]
  rintro ⟨rfl, -⟩
  exact hμ hU.symm

/-- The sign idempotent acts as the identity on the Specht module of the column. -/
theorem Specht.signIdem_smul_of_eq (μ : YD n) (hμ : μ.1 = (Std.column n).shape)
    (v : Specht hq μ) : ContentRep.signIdem ht n • v = v := by
  have h : (ContentRep.signIdem ht n - 1) • v = 0 := by
    refine (Specht.forall_smul_eq_zero_iff_seminormalRep ht hq μ _).2 (fun U V hU hV => ?_) v
    rw [Std.eq_column_of_shape_eq (hU.trans hμ), Std.eq_column_of_shape_eq (hV.trans hμ),
      map_sub, map_one, ContentRep.seminormalRep_signIdem, Matrix.sub_apply,
      Matrix.single_apply_same, Matrix.one_apply_eq, sub_self]
  rwa [sub_smul, one_smul, sub_eq_zero] at h

end Seminormal

end HeckeAlgebraB
