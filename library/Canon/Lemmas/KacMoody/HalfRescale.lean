/-
Units on the dots and crossings of the category `B`.
-/
import Canon.KacMoody.Half
import Canon.Lemmas.Bicategory.PresentedRescale
import Canon.Lemmas.KLR.EvalUnits

/-!
# Units on the dots and crossings of the category `B`

Multiplying the dots `x_s` of Rouquier's category `B` by units `a_s` and the crossings `τ_st` by
units `b_st` leads from the quiver Hecke relations with a matrix `P` to those with a matrix `Q`,
when `a_s b_ss = 1` and `P_st(a_s u, a_t v) = b_st b_ts Q_st(u, v)` for `s ≠ t`.

## Main definitions

* `KacMoody.HalfGen.unit`: the unit of a dot or a crossing.

## Main results

* `KacMoody.rescaling_halfRel`: the relations go to multiples of relations.
-/

universe u w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {k : Type w} [CommRing k] {a : I → kˣ} {b : I → I → kˣ}
  {P Q : I → I → MvPolynomial (Fin 2) k}

/-- The unit of a generator of `B`: the unit `a_s` for the dot `x_s`, and the unit `b_st` for the
crossing `τ_st`. -/
def HalfGen.unit (a : I → kˣ) (b : I → I → kˣ) : HalfGen I → kˣ
  | (s, none) => a s
  | (s, some t) => b s t

/-- A dot goes to its multiple. -/
theorem rescale_halfDot (u : List I) (s : I) (v : List I) :
    rescale (HalfGen.unit a b) (halfDot k u s v) = (a s : k) • halfDot k u s v :=
  rescale_ι _ _

/-- A crossing goes to its multiple. -/
theorem rescale_halfCross (u : List I) (s t : I) (v : List I) :
    rescale (HalfGen.unit a b) (halfCross k u s t v) = (b s t : k) • halfCross k u s t v :=
  rescale_ι _ _

/-- The trivial units do not change the diagrams. -/
theorem rescale_unit_one (m : PreCell k I (HalfGen I)) : rescale (HalfGen.unit 1 1) m = m := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun l => ?_) :
    rescale (HalfGen.unit 1 1) = AlgHom.id k (PreCell k I (HalfGen I))) m
  obtain ⟨u, ⟨s, _ | t⟩, v⟩ := l <;> simp [HalfGen.unit]

/-- The quiver Hecke relations with the matrix `P` go to multiples of those with the matrix `Q`. -/
theorem rescaling_halfRel (hab : ∀ s, a s * b s s = 1)
    (hPQ : ∀ s t, s ≠ t → MvPolynomial.aeval ![MvPolynomial.C (a s : k) * MvPolynomial.X 0,
        MvPolynomial.C (a t : k) * MvPolynomial.X 1] (P s t) =
      MvPolynomial.C ((b s t * b t s : kˣ) : k) * Q s t) :
    Rescaling (HalfGen.unit a b) (fun (_ : Unit) x y => halfRel k P x y)
      fun _ x y => halfRel k Q x y := by
  intro _ x y ρ hρ
  have ha (s : I) : (a s : k) * b s s = 1 := by rw [← Units.val_mul, hab s, Units.val_one]
  rcases hρ with ⟨s, t, hst, hx, hy, rfl⟩ | ⟨s, hx, hy, rfl⟩ | ⟨s, t, hst, hx, hy, rfl⟩ |
    ⟨s, t, hst, hx, hy, rfl⟩ | ⟨s, hx, hy, rfl⟩ | ⟨s, hx, hy, rfl⟩ | ⟨s, t, r, hst, hx, hy, rfl⟩ |
    ⟨s, t, hst, hx, hy, rfl⟩
  · refine ⟨b s t * b t s, _, Or.inl ⟨s, t, hst, hx, hy, rfl⟩, ?_⟩
    rw [map_sub, map_mul, KLRAlgebra.map_evalTwo, map_one, rescale_halfCross, rescale_halfCross,
      rescale_halfDot, rescale_halfDot, KLRAlgebra.evalTwo_smul_smul (hPQ s t hst), smul_sub,
      smul_mul_smul_comm, Units.val_mul]
  · refine ⟨b s s * b s s, _, Or.inr (Or.inl ⟨s, hx, hy, rfl⟩), ?_⟩
    rw [map_mul, rescale_halfCross, smul_mul_smul_comm, Units.val_mul]
  · refine ⟨a s * b s t, _, Or.inr (Or.inr (Or.inl ⟨s, t, hst, hx, hy, rfl⟩)), ?_⟩
    rw [map_sub, map_mul, map_mul, rescale_halfCross, rescale_halfDot, rescale_halfDot, smul_sub,
      smul_mul_smul_comm, smul_mul_smul_comm, Units.val_mul, mul_comm (b s t : k)]
  · refine ⟨a t * b s t, _, Or.inr (Or.inr (Or.inr (Or.inl ⟨s, t, hst, hx, hy, rfl⟩))), ?_⟩
    rw [map_sub, map_mul, map_mul, rescale_halfCross, rescale_halfDot, rescale_halfDot, smul_sub,
      smul_mul_smul_comm, smul_mul_smul_comm, Units.val_mul, mul_comm (b s t : k)]
  · refine ⟨1, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hx, hy, rfl⟩)))), ?_⟩
    rw [map_sub, map_sub, map_mul, map_mul, map_one, rescale_halfCross, rescale_halfDot,
      rescale_halfDot, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (b s s : k), ha,
      Units.val_one, one_smul, one_smul, one_smul]
  · refine ⟨1, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hx, hy, rfl⟩))))), ?_⟩
    rw [map_add, map_sub, map_mul, map_mul, map_one, rescale_halfCross, rescale_halfDot,
      rescale_halfDot, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (b s s : k), ha,
      Units.val_one, one_smul, one_smul, one_smul]
  · refine ⟨b s t * b s r * b t r, _,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, t, r, hst, hx, hy, rfl⟩)))))), ?_⟩
    simp only [map_sub, map_mul, rescale_halfCross, smul_mul_smul_comm, smul_sub, Units.val_mul]
    rw [show (b t r : k) * b s r * b s t = b s t * b s r * b t r by ring]
  · refine ⟨b s s * (b s t * b t s), _,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, t, hst, hx, hy, rfl⟩)))))), ?_⟩
    have h1 := congrArg ((b s s : k) • ·) (KLRAlgebra.divDiff_smul_smul (hPQ s t hst)
      (1 : PreCell k I (HalfGen I)) (halfDot k [] s [t, s]) (halfDot k [s] t [s])
      (halfDot k [s, t] s []))
    simp only [smul_smul, mul_comm (b s s : k) (a s), ha, one_smul] at h1
    simp only [map_sub, map_mul, KLRAlgebra.map_divDiff, map_one, rescale_halfCross,
      rescale_halfDot, smul_mul_smul_comm, smul_sub, h1, Units.val_mul]
    congr 2 <;> congr 1 <;> ring

end KacMoody
