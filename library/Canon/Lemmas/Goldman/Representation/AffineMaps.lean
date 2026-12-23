import Canon.Lemmas.Goldman.Representation.RealLine
import Canon.Lemmas.FurtherTheorems.PickrellXia.Coordinates
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Representations of `ℤ` in the affine group of the line

The maps `t ↦ e ^ s * t + b` of the line form a Lie group.  In it `t ↦ e ^ s * t + 1` and
`t ↦ e ^ s * t - 1` are conjugate for `s ≠ 0`, but not for `s = 0`: orbits of conjugation cannot
be separated.

## Main definitions

* `Goldman.AffineMaps.Aff`: the affine group.
* `Goldman.AffineMaps.nontrivialReps`: the non-trivial representations of `ℤ` in it.
* `Goldman.AffineMaps.pairParam`: their parametrisation by the punctured plane.
-/

open TopologicalSpace Goldman.RealLine
open scoped Manifold ContDiff

noncomputable section

namespace Goldman.AffineMaps

/-- The maps `t ↦ e ^ s * t + b` of the line, as the pairs `(s, b)`. -/
def Aff : Type := ℝ × ℝ

/-- The map `t ↦ e ^ s * t + b`. -/
def Aff.mk (s b : ℝ) : Aff := (s, b)

instance : Group Aff where
  mul a b := (a.1 + b.1, a.2 + Real.exp a.1 * b.2)
  one := ((0 : ℝ), (0 : ℝ))
  inv a := (-a.1, -(Real.exp (-a.1) * a.2))
  mul_assoc a b c := by
    refine Prod.ext (add_assoc a.1 b.1 c.1) ?_
    show a.2 + _ * b.2 + Real.exp (a.1 + b.1) * c.2 = a.2 + _ * (b.2 + _ * c.2)
    rw [Real.exp_add]
    ring
  one_mul a := Prod.ext (zero_add a.1) (show (0 : ℝ) + Real.exp 0 * a.2 = a.2 by simp)
  mul_one a := Prod.ext (add_zero a.1) (show a.2 + Real.exp a.1 * 0 = a.2 by simp)
  inv_mul_cancel a := Prod.ext (neg_add_cancel a.1) (neg_add_cancel (Real.exp (-a.1) * a.2))

instance : TopologicalSpace Aff := inferInstanceAs (TopologicalSpace (ℝ × ℝ))

instance : T2Space Aff := inferInstanceAs (T2Space (ℝ × ℝ))

instance : ChartedSpace (ℝ × ℝ) Aff := inferInstanceAs (ChartedSpace (ℝ × ℝ) (ℝ × ℝ))

instance : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ Aff := inferInstanceAs (IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ))

theorem contMDiff_fst_aff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun a : Aff => a.1 :=
  (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff

theorem contMDiff_snd_aff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun a : Aff => a.2 :=
  (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff

instance : LieGroup 𝓘(ℝ, ℝ × ℝ) ∞ Aff := by
  have h1 := contMDiff_fst_aff
  have h2 := contMDiff_snd_aff
  have he : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.exp := Real.contDiff_exp.contMDiff
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · exact ((h1.comp contMDiff_fst).add (h1.comp contMDiff_snd)).prodMk_space
      ((h2.comp contMDiff_fst).add
        ((he.comp (h1.comp contMDiff_fst)).mul (h2.comp contMDiff_snd)))
  · exact h1.neg.prodMk_space ((he.comp h1.neg).mul h2).neg

/-- The non-trivial representations of `ℤ` in the affine group. -/
def nontrivialReps : Set (Multiplicative ℤ →* Aff) := {φ | φ ≠ 1}

/-- The punctured plane. -/
def puncturedPlane : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The representation with the value `(x₀, x₁)` at the generator. -/
def pairParam (x : puncturedPlane) : Multiplicative ℤ →* Aff := ofGen (Aff.mk (x.1 0) (x.1 1))

theorem pairParam_gen (x : puncturedPlane) : pairParam x gen = Aff.mk (x.1 0) (x.1 1) :=
  ofGen_gen _

theorem ofGen_one : ofGen (1 : Aff) = 1 := MonoidHom.ext_mint (by simp)

theorem range_pairParam : Set.range pairParam = nontrivialReps := by
  ext φ
  constructor
  · rintro ⟨x, rfl⟩ h
    have h1 : Aff.mk (x.1 0) (x.1 1) = 1 :=
      (pairParam_gen x).symm.trans (DFunLike.congr_fun h gen)
    exact x.2 (PiLp.ext fun i => by
      fin_cases i
      exacts [congrArg Prod.fst h1, congrArg Prod.snd h1])
  · intro h
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(φ gen).1, (φ gen).2]
    have hv : v ≠ 0 := fun h0 => h <| by
      rw [← ofGen_apply_gen φ, show φ gen = 1 from Prod.ext
        (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h0)
        (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h0)]
      exact ofGen_one
    exact ⟨⟨v, hv⟩, ofGen_apply_gen φ⟩

/-- The punctured plane parametrises the non-trivial representations. -/
theorem isLocalParametrization_pairParam :
    IsLocalParametrization 𝓘(ℝ, ℝ × ℝ) pairParam := by
  have hc : ∀ i : Fin 2, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞
      fun x : puncturedPlane => x.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp contMDiff_subtype_val
  have hg : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun x : puncturedPlane => Aff.mk (x.1 0) (x.1 1) := (hc 0).prodMk_space (hc 1)
  refine FurtherTheorems.PickrellXia.isLocalParametrization_of_coordinates (fun γ => ?_) ?_
    (fun _ => gen) ![fun a : Aff => a.1, fun a : Aff => a.2] (fun x j => ?_) fun x j => ?_
  · simp only [pairParam, ofGen, zpowersHom_apply]
    obtain ⟨k, hk | hk⟩ := (Multiplicative.toAdd γ).eq_nat_or_neg
    · simp only [hk, zpow_natCast]
      exact (contMDiff_pow k).comp hg
    · simp only [hk, zpow_neg, zpow_natCast]
      exact ((contMDiff_pow k).comp hg).inv
  · rw [range_pairParam]
    let _ := homTopology (Multiplicative ℤ) Aff
    have h : nontrivialReps = (fun φ : Multiplicative ℤ →* Aff => φ gen) ⁻¹' {1}ᶜ := by
      ext φ
      refine not_congr ⟨fun h => by simp [h], fun h => ?_⟩
      rw [← ofGen_apply_gen φ, show φ gen = 1 from h]
      exact ofGen_one
    rw [h]
    exact isOpen_compl_singleton.preimage
      ((continuous_apply (A := fun _ : Multiplicative ℤ => Aff) gen).comp continuous_induced_dom)
  · fin_cases j
    exacts [contMDiff_fst_aff.mdifferentiable (by simp) _,
      contMDiff_snd_aff.mdifferentiable (by simp) _]
  · rw [pairParam_gen]
    fin_cases j <;> rfl

/-- For `s ≠ 0` the maps `t ↦ e ^ s * t + 1` and `t ↦ e ^ s * t - 1` are conjugate. -/
theorem exists_conj {s : ℝ} (hs : s ≠ 0) :
    ∃ g : Aff, g * Aff.mk s 1 * g⁻¹ = Aff.mk s (-1) := by
  have h : 1 - Real.exp s ≠ 0 := sub_ne_zero.2 fun h => hs (Real.exp_eq_one_iff s |>.1 h.symm)
  refine ⟨((0 : ℝ), -2 / (1 - Real.exp s)), Prod.ext ?_ ?_⟩
  · show 0 + s + -0 = s
    ring
  · show -2 / (1 - Real.exp s) + Real.exp 0 * 1 +
      Real.exp (0 + s) * -(Real.exp (-0) * (-2 / (1 - Real.exp s))) = -1
    simp only [neg_zero, Real.exp_zero, zero_add]
    field_simp
    ring

/-- The translations by `1` and by `-1` are not conjugate. -/
theorem not_conj (g : Aff) :
    g * Aff.mk 0 1 * g⁻¹ ≠ Aff.mk 0 (-1) := by
  intro h
  have h2 : g.2 + Real.exp g.1 * 1 + Real.exp (g.1 + 0) * -(Real.exp (-g.1) * g.2) = -1 :=
    congrArg Prod.snd h
  rw [add_zero, mul_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  linarith [Real.exp_pos g.1]

end Goldman.AffineMaps

end
