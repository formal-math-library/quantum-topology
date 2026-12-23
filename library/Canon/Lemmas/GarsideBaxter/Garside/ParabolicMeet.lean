import Canon.Lemmas.GarsideBaxter.AffineKPiOne.ParabolicInterval
import Canon.Lemmas.GarsideBaxter.NonCrossing.Meet

/-!
# Meets below a finite parabolic Coxeter element

For a set `T` of indices with finite parabolic subgroup the elements below the parabolic Coxeter
element of `T` are the non-crossing partitions of the subsystem on `T`, with the same lengths, so
any two of them have a greatest common lower element in the whole interval.

* `GarsideBaxter.exists_meet_belowParabolic`: the meet.
-/

namespace GarsideBaxter

open Module

variable {B : Type*} {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] {l : List B}
  (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
variable (hker : finrank ℝ (LinearMap.ker (cartanForm M)) ≤ 1) (T : Set B)

include hl hmem hker in
/-- Below `c_T` the order of the whole group is that of the subsystem. -/
theorem restrictHom_le_iff {a e : (M.restrict T).Group}
    (ha : a ∈ reflectionInterval (M.restrict T).toCoxeterSystem
      ((M.restrict T).toCoxeterSystem.wordProd (restrictList T l)))
    (he : e ∈ reflectionInterval (M.restrict T).toCoxeterSystem
      ((M.restrict T).toCoxeterSystem.wordProd (restrictList T l))) :
    reflectionLength M.toCoxeterSystem (M.toCoxeterSystem.restrictHom T e) +
          reflectionLength M.toCoxeterSystem
            ((M.toCoxeterSystem.restrictHom T e)⁻¹ * M.toCoxeterSystem.restrictHom T a) =
        reflectionLength M.toCoxeterSystem (M.toCoxeterSystem.restrictHom T a) ↔
      reflectionLength (M.restrict T).toCoxeterSystem e +
          reflectionLength (M.restrict T).toCoxeterSystem (e⁻¹ * a) =
        reflectionLength (M.restrict T).toCoxeterSystem a := by
  obtain ⟨hla, haT⟩ := reflectionLength_restrictHom_of_mem hl hmem hker T ha
  rw [(reflectionLength_restrictHom_of_mem hl hmem hker T he).1, hla, ← map_inv, ← map_mul]
  constructor
  · intro h
    -- the quotient lies below `c_T`, so it has the same length in the subsystem
    have hq : M.toCoxeterSystem.restrictHom T (e⁻¹ * a) ∈ belowParabolic M l T := by
      refine mem_reflectionInterval_of_mul M.toCoxeterSystem
        (w := parabolicCoxeter M l T) (a := M.toCoxeterSystem.restrictHom T e)
        (b := M.toCoxeterSystem.restrictHom T (e⁻¹ * a)) (c := 1) ?_ ?_
      · rw [mul_one, ← map_mul, mul_inv_cancel_left]
        exact haT
      · rw [mul_one, ← map_mul, mul_inv_cancel_left, reflectionLength_one, add_zero,
          (reflectionLength_restrictHom_of_mem hl hmem hker T he).1, hla]
        exact h.le
    obtain ⟨w, hw, hlw⟩ := exists_restrictHom_eq_of_mem hl hmem hker T hq
    rw [M.restrictHom_injective T hw] at hlw
    rwa [hlw]
  · intro h
    have hq : e⁻¹ * a ∈ reflectionInterval (M.restrict T).toCoxeterSystem
        ((M.restrict T).toCoxeterSystem.wordProd (restrictList T l)) :=
      mem_reflectionInterval_of_mul (M.restrict T).toCoxeterSystem (a := e) (b := e⁻¹ * a) (c := 1)
        (by simpa using ha) (by simpa using h.le)
    rwa [(reflectionLength_restrictHom_of_mem hl hmem hker T hq).1]

include hl hmem hker in
/-- **Meets below a finite parabolic Coxeter element.** -/
theorem exists_meet_belowParabolic [Finite (M.restrict T).Group] {u v : M.Group}
    (hu : u ∈ belowParabolic M l T) (hv : v ∈ belowParabolic M l T) :
    ∃ d, reflectionLength M.toCoxeterSystem d + reflectionLength M.toCoxeterSystem (d⁻¹ * u) =
        reflectionLength M.toCoxeterSystem u ∧
      reflectionLength M.toCoxeterSystem d + reflectionLength M.toCoxeterSystem (d⁻¹ * v) =
        reflectionLength M.toCoxeterSystem v ∧
      ∀ e, reflectionLength M.toCoxeterSystem e + reflectionLength M.toCoxeterSystem (e⁻¹ * u) =
          reflectionLength M.toCoxeterSystem u →
        reflectionLength M.toCoxeterSystem e + reflectionLength M.toCoxeterSystem (e⁻¹ * v) =
          reflectionLength M.toCoxeterSystem v →
        reflectionLength M.toCoxeterSystem e + reflectionLength M.toCoxeterSystem (e⁻¹ * d) =
          reflectionLength M.toCoxeterSystem d := by
  classical
  have hu' := hu
  rw [belowParabolic_eq_image hl hmem hker T] at hu' hv
  obtain ⟨a, ha, rfl⟩ := hu'
  obtain ⟨b, hb, rfl⟩ := hv
  obtain ⟨d, hda, hdb, hd⟩ := NonCrossing.exists_meet (M := M.restrict T)
    (nodup_restrictList T hl) (fun t => (mem_restrictList T).2 (hmem t)) ha hb
  have hdi := mem_reflectionInterval_of_le hda ha
  refine ⟨M.toCoxeterSystem.restrictHom T d, (restrictHom_le_iff hl hmem hker T ha hdi).2 hda,
    (restrictHom_le_iff hl hmem hker T hb hdi).2 hdb, fun e hea heb => ?_⟩
  have he : e ∈ belowParabolic M l T :=
    mem_reflectionInterval_of_le (c := parabolicCoxeter M l T) hea hu
  rw [belowParabolic_eq_image hl hmem hker T] at he
  obtain ⟨e', he', rfl⟩ := he
  exact (restrictHom_le_iff hl hmem hker T hdi he').2 (hd e'
    ((restrictHom_le_iff hl hmem hker T ha he').1 hea)
    ((restrictHom_le_iff hl hmem hker T hb he').1 heb))

end GarsideBaxter
