/-
The monodromy around a puncture fixes the flag of the framing.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem
import Canon.Lemmas.Topology.WindingHom
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Monodromy around a puncture

The transport along a small loop around a puncture fixes the flag of the framing, so in a frame of
that flag it is upper triangular.  On the punctured plane the unipotent local system has a
non-trivial monodromy on loops as small as one likes, and its only framing is the fixed line.

## Main statements

* `FockGoncharov.FramedLocalSystem.exists_monodromy_smul_flag_eq`: small loops fix the flag.
* `FockGoncharov.projGenLinGroup_smul_flag_eq_iff`: a flag is fixed by the class of `A` iff `A`
  is upper triangular in a frame of it.
* `FockGoncharov.UnipotentPuncture.exists_monodromy_ne_one`,
  `FockGoncharov.UnipotentPuncture.eventually_flag_eq`: the example.
-/

open scoped MatrixGroups
open CategoryTheory Filter Topology Matrix HigherTeichmuller

noncomputable section

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}

/-- A loop near a puncture has a monodromy that fixes the flag of the framing there. -/
theorem FramedLocalSystem.exists_monodromy_smul_flag_eq (L : FramedLocalSystem K m P) (p : P) :
    ∃ U ∈ 𝓝 (p : M), ∀ (x : ↥((P : Set M)ᶜ)) (γ : Path x x), (∀ t, (γ t : M) ∈ U) →
      L.monodromy x (FundamentalGroupoid.fromPath ⟦γ⟧) • L.flag p x = L.flag p x := by
  obtain ⟨U, hU, hflat⟩ := L.flag_flat p
  exact ⟨U, hU, fun x γ hγ => (hflat x x γ hγ).symm⟩

/-- The class of `A` fixes the flag with frame `g` iff `A` is upper triangular in that frame. -/
theorem projGenLinGroup_smul_flag_eq_iff (A g : GL (Fin m) K) :
    ProjGenLinGroup.mk A • (g : Flag K m) = g ↔ g⁻¹ * A * g ∈ borelUpper m K := by
  show ((A * g : GL (Fin m) K) : Flag K m) = g ↔ _
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

namespace UnipotentPuncture

/-- The unipotent matrices, as a copy of the additive complex numbers. -/
def shift : Multiplicative ℂ →* PGL(2, ℂ) :=
  ProjGenLinGroup.mk.comp
    { toFun := fun c => GeneralLinearGroup.mkOfDetNeZero !![1, c.toAdd; 0, 1]
        (by simp [det_fin_two])
      map_one' := Units.ext (by simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.one_fin_two])
      map_mul' := fun s t => Units.ext (by
        simp [GeneralLinearGroup.mkOfDetNeZero, add_comm]) }

/-- The puncture at the origin. -/
abbrev origin : Finset ℂ := {0}

theorem val_ne_zero (z : ↥((origin : Set ℂ)ᶜ)) : (z : ℂ) ≠ 0 := by
  simpa using z.2

/-- The local system of the punctured plane whose transport is the value of `φ` at the change of
a logarithm. -/
def windingSystem {G : Type*} [Group G] (φ : Multiplicative ℂ →* G) :
    FundamentalGroupoid ↥((origin : Set ℂ)ᶜ) ⥤ SingleObj G where
  obj _ := SingleObj.star _
  map {x y} ψ := Quotient.lift
    (fun γ : Path x.as y.as => φ (.ofAdd (Complex.pathLogChange Subtype.val γ)))
    (fun γ γ' h => by
      simp only [Complex.pathLogChange_eq_of_homotopic continuous_subtype_val val_ne_zero h]) ψ
  map_id x := by
    show φ (.ofAdd (Complex.pathLogChange Subtype.val (Path.refl x.as))) = 1
    rw [Complex.pathLogChange_refl val_ne_zero, ofAdd_zero, map_one]
  map_comp {x y z} ψ χ := by
    induction ψ using Quotient.inductionOn with
    | _ γ =>
      induction χ using Quotient.inductionOn with
      | _ γ' =>
        show φ (.ofAdd (Complex.pathLogChange Subtype.val (γ.trans γ'))) =
          φ (.ofAdd (Complex.pathLogChange Subtype.val γ')) *
            φ (.ofAdd (Complex.pathLogChange Subtype.val γ))
        rw [← map_mul, Complex.pathLogChange_trans continuous_subtype_val val_ne_zero, ofAdd_add,
          mul_comm]

/-- The unipotent local system of the punctured plane: transport shifts by the change of a
logarithm. -/
def localSystem : FundamentalGroupoid ↥((origin : Set ℂ)ᶜ) ⥤ SingleObj PGL(2, ℂ) :=
  windingSystem shift

theorem shift_smul_standard (c : Multiplicative ℂ) :
    shift c • ((1 : GL (Fin 2) ℂ) : Flag ℂ 2) = (1 : GL (Fin 2) ℂ) := by
  refine (projGenLinGroup_smul_flag_eq_iff _ 1).2 ?_
  intro i j hij
  change j < i at hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
    simp [GeneralLinearGroup.mkOfDetNeZero]

/-- The unipotent system framed by the fixed line. -/
def system : FramedLocalSystem ℂ 2 origin where
  localSystem := localSystem
  flag _ _ := (1 : GL (Fin 2) ℂ)
  flag_flat _ := ⟨Set.univ, univ_mem, fun _ _ _ _ => (shift_smul_standard _).symm⟩

/-- The circle through `z` around the origin. -/
def circle (z : ↥((origin : Set ℂ)ᶜ)) : Path z z where
  toFun t := ⟨z * Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I),
    by simp [val_ne_zero z, Complex.exp_ne_zero]⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp [Complex.exp_two_pi_mul_I])

theorem pathLogChange_circle (z : ↥((origin : Set ℂ)ᶜ)) :
    Complex.pathLogChange Subtype.val (circle z) = 2 * Real.pi * Complex.I := by
  refine (Complex.logChange_eq
    (ℓ := fun t : unitInterval => Complex.log z + 2 * Real.pi * (t : ℝ) * Complex.I)
    (by fun_prop) fun t => ?_).trans (by simp)
  rw [Complex.exp_add, Complex.exp_log (val_ne_zero z)]
  rfl

theorem norm_circle (z : ↥((origin : Set ℂ)ᶜ)) (t : unitInterval) :
    ‖(circle z t : ℂ)‖ = ‖(z : ℂ)‖ := by
  show ‖(z : ℂ) * Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I)‖ = _
  simp [Complex.norm_exp]

theorem shift_ne_one {c : ℂ} (hc : c ≠ 0) : shift (.ofAdd c) ≠ 1 := fun h => by
  simp only [shift, MonoidHom.comp_apply, ProjGenLinGroup.mk_eq_one,
    GeneralLinearGroup.center_eq_range_scalar] at h
  obtain ⟨u, hu⟩ := h
  have := congrArg (fun A : GL (Fin 2) ℂ => (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hu
  simp [GeneralLinearGroup.mkOfDetNeZero] at this
  exact hc this.symm

/-- Real example: loops as small as one likes around the puncture have non-trivial monodromy. -/
theorem exists_monodromy_ne_one {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    ∃ (x : ↥((origin : Set ℂ)ᶜ)) (γ : Path x x), (∀ t, (γ t : ℂ) ∈ U) ∧
      system.monodromy x (FundamentalGroupoid.fromPath ⟦γ⟧) ≠ 1 := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨⟨(ε / 2 : ℝ), by simp [hε.ne']⟩, circle _, fun t => hεU ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_circle, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  · show shift (.ofAdd (Complex.pathLogChange Subtype.val _)) ≠ 1
    rw [pathLogChange_circle]
    exact shift_ne_one (by simp [Real.pi_ne_zero])

/-- A flag moved by the monodromy is no framing: every framing of the unipotent system is the
fixed line near the puncture. -/
theorem eventually_flag_eq (L : FramedLocalSystem ℂ 2 origin)
    (hL : L.localSystem = system.localSystem) :
    ∀ᶠ z in comap Subtype.val (𝓝 (0 : ℂ)),
      L.flag ⟨0, Finset.mem_singleton_self 0⟩ z = ((1 : GL (Fin 2) ℂ) : Flag ℂ 2) := by
  obtain ⟨U, hU, hfix⟩ := L.exists_monodromy_smul_flag_eq ⟨0, Finset.mem_singleton_self 0⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine mem_comap.2 ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun z hz => ?_⟩
  have h := hfix z (circle z) fun t => hεU (by
    rw [Metric.mem_ball, dist_zero_right, norm_circle]
    simpa using hz)
  show L.flag _ z = _
  generalize L.flag _ z = F at h ⊢
  induction F using QuotientGroup.induction_on with
  | H g =>
    have hm : L.monodromy z (FundamentalGroupoid.fromPath ⟦circle z⟧) =
        shift (.ofAdd (2 * Real.pi * Complex.I)) := by
      show L.localSystem.map _ = _
      rw [hL, ← pathLogChange_circle z]
      rfl
    rw [hm] at h
    set c : ℂ := 2 * Real.pi * Complex.I
    let u : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero !![1, c; 0, 1]
      (by simp [det_fin_two])
    have hb : g⁻¹ * u * g ∈ borelUpper 2 ℂ := (projGenLinGroup_smul_flag_eq_iff u g).1 h
    have h10 : ((g⁻¹ * u * g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
      hb (show (0 : Fin 2) < 1 by decide)
    have hu : (u * g : GL (Fin 2) ℂ) = g * (g⁻¹ * u * g) := by group
    generalize g⁻¹ * u * g = b at hb h10 hu
    have e := congrArg (fun A : GL (Fin 2) ℂ => (A : Matrix (Fin 2) (Fin 2) ℂ)) hu
    have e0 := congrFun (congrFun e 0) 0
    have e1 := congrFun (congrFun e 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, u, GeneralLinearGroup.mkOfDetNeZero, h10] at e0 e1
    refine (QuotientGroup.eq (s := borelUpper 2 ℂ)).2 ?_
    rw [mul_one]
    refine (borelUpper 2 ℂ).inv_mem fun i j hij => ?_
    change j < i at hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
    by_contra hg
    have hg' : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := hg
    rw [← mul_left_cancel₀ hg' ((mul_one _).trans e1), mul_one] at e0
    have : c * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by linear_combination e0
    exact (mul_ne_zero (by simp [c, Real.pi_ne_zero]) hg') this

end UnipotentPuncture

end FockGoncharov
