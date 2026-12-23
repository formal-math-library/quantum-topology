/-
Framings of a local system of the punctured plane by eigenlines.
-/
import Canon.Lemmas.FockGoncharov.WeylImage
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.LimitFlag
import Canon.Lemmas.GarsideBaxter.GroupImage.PlaneSystems
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Framings by eigenlines at a puncture

For a frame `g` the transport `g diag (exp (j c / 2πi)) g⁻¹`, for `c` the change of a logarithm,
gives a local system of the punctured plane whose monodromy has the eigenvalues `exp j` on the
columns of `g`.  Its framings are the orderings of these columns.

## Main definitions and statements

* `GarsideBaxter.Eigenlines.system g σ`: the system framed by the columns in the order `σ`.
* `GarsideBaxter.Eigenlines.exists_eq_permuted_of_fixed`: the fixed flags of a regular matrix.
* `GarsideBaxter.Eigenlines.isWeylImage_iff`, `GarsideBaxter.Eigenlines.exists_isWeylImage`: the
  Weyl group permutes these framings simply transitively.
* `GarsideBaxter.Eigenlines.eq_of_isIsomorphic`: no two of them are isomorphic.
-/

open Filter Topology Matrix FockGoncharov HigherTeichmuller GarsideBaxter.DonaldsonThomas
open GarsideBaxter.PlaneSystems (permGL_mul permFlag permFlag_injective)
open FockGoncharov.UnipotentPuncture (origin windingSystem circle norm_circle pathLogChange_circle)
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.Eigenlines

variable {K : Type*} [Field K] {m : ℕ}

/-- **The fixed flags of a matrix with different eigenvalues** are spanned by its eigenlines in
some order. -/
theorem exists_eq_permuted_of_fixed {d : Fin m → Kˣ} (hd : Function.Injective d) {g : GL (Fin m) K}
    {F : Flag K m} (hfix : ProjGenLinGroup.mk (g * diagonalGL d * g⁻¹) • F = F) :
    ∃ σ : Equiv.Perm (Fin m), F = ((g * permGL σ : GL (Fin m) K) : Flag K m) := by
  classical
  induction F using QuotientGroup.induction_on with
  | H h =>
    rw [smul_mk_eq_iff] at hfix
    set k := g⁻¹ * h with hk
    set u := k⁻¹ * diagonalGL d * k with hu
    have hub : (u : Matrix (Fin m) (Fin m) K).BlockTriangular id := by
      have : u = h⁻¹ * (g * diagonalGL d * g⁻¹) * h := by rw [hu, hk]; group
      exact this ▸ hfix
    have hinj : Function.Injective fun i => (u : Matrix (Fin m) (Fin m) K) i i := by
      have hc : (∏ i, (Polynomial.X - Polynomial.C ((u : Matrix (Fin m) (Fin m) K) i i))) =
          ∏ i, (Polynomial.X - Polynomial.C (d i : K)) := by
        rw [← charpoly_of_isUpperTriangular _ hub, hu, Units.val_mul, Units.val_mul,
          Matrix.coe_units_inv, charpoly_units_conj', coe_diagonalGL, charpoly_diagonal]
      have hroots : ∀ f : Fin m → K, (∏ i, (Polynomial.X - Polynomial.C (f i))).roots =
          Finset.univ.val.map f := fun f => by
        rw [Finset.prod_eq_multiset_prod, ← Polynomial.roots_multiset_prod_X_sub_C
          (Finset.univ.val.map f), Multiset.map_map]
        rfl
      have hc' := congrArg Polynomial.roots hc
      rw [hroots, hroots] at hc'
      have hnd : (Finset.univ.val.map fun i => (d i : K)).Nodup :=
        Finset.univ.nodup.map fun i j hij => hd (Units.ext hij)
      rw [← hc'] at hnd
      exact fun i j hij =>
        Multiset.inj_on_of_nodup_map hnd i (Finset.mem_univ i) j (Finset.mem_univ j) hij
    let E := eigenMatrix (u : Matrix (Fin m) (Fin m) K)
    have hE : E.BlockTriangular id := fun _ _ h => eigenMatrix_of_lt _ h
    let e : GL (Fin m) K := GeneralLinearGroup.mkOfDetNeZero E (by
      rw [det_of_isUpperTriangular hE]
      simp [E, eigenMatrix_self])
    have hFe : (h : Flag K m) = ((g * (k * e) : GL (Fin m) K) : Flag K m) := by
      rw [show g * (k * e) = h * e by rw [hk]; group]
      exact (QuotientGroup.mk_mul_of_mem h (show e ∈ borelUpper m K from hE)).symm
    have heig : ∀ i j, ((d i : K) - (u : Matrix (Fin m) (Fin m) K) j j) *
        ((k * e : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j = 0 := fun i j => by
      have h1 : (diagonalGL d : Matrix (Fin m) (Fin m) K) * (k : Matrix (Fin m) (Fin m) K) =
          (k : Matrix (Fin m) (Fin m) K) * (u : Matrix (Fin m) (Fin m) K) := by
        rw [← Units.val_mul, ← Units.val_mul, show diagonalGL d * k = k * u by rw [hu]; group]
      have h2 : (diagonalGL d : Matrix (Fin m) (Fin m) K) *
            ((k * e : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
          ((k * e : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
            diagonal fun i => (u : Matrix (Fin m) (Fin m) K) i i := by
        rw [Units.val_mul, ← Matrix.mul_assoc, h1, Matrix.mul_assoc,
          show (u : Matrix (Fin m) (Fin m) K) * (e : Matrix (Fin m) (Fin m) K) = E * _ from
            mul_eigenMatrix hub fun i j hij h => hij.ne (hinj h), ← Matrix.mul_assoc]
        rfl
      have h3 := congrFun (congrFun h2 i) j
      rw [coe_diagonalGL, diagonal_mul, mul_diagonal] at h3
      rw [sub_mul, h3]
      ring
    have hcol : ∀ j, ∃ i, ((k * e : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j ≠ 0 := fun j => by
      by_contra hz
      push Not at hz
      exact ((Matrix.isUnit_iff_isUnit_det _).1 (k * e).isUnit).ne_zero
        (det_eq_zero_of_column_eq_zero j hz)
    choose σ hσ using hcol
    have hval : ∀ j, (d (σ j) : K) = (u : Matrix (Fin m) (Fin m) K) j j := fun j =>
      sub_eq_zero.1 ((mul_eq_zero.1 (heig (σ j) j)).resolve_right (hσ j))
    have hσi : Function.Injective σ := fun a b hab => hinj (by simp only [← hval, hab])
    let π := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)
    refine ⟨π, hFe.trans (QuotientGroup.eq.2 ?_)⟩
    rw [show (g * (k * e))⁻¹ * (g * permGL π) = ((permGL π)⁻¹ * (k * e))⁻¹ by group]
    refine inv_mem fun i j (hij : j < i) => ?_
    have hinv : (permGL π : GL (Fin m) K)⁻¹ = permGL π.symm := inv_eq_of_mul_eq_one_right (by
      rw [permGL_mul, show π * π.symm = 1 from Equiv.ext fun x => by simp]
      exact Units.ext (by simp [permGL]))
    rw [hinv, Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : i = π.symm l
    · refine mul_eq_zero_of_right _ ((mul_eq_zero.1 (heig l j)).resolve_left ?_)
      intro h0
      have hlj : l = σ j := hd (Units.ext ((sub_eq_zero.1 h0).trans (hval j).symm))
      exact hij.ne (by rw [hl, hlj]; exact (π.symm_apply_apply j).symm)
    · refine mul_eq_zero_of_left ?_ _
      show (1 : Matrix (Fin m) (Fin m) K) i (π.symm l) = 0
      rw [Matrix.one_apply, if_neg hl]

/-- The eigenvalues `exp (j c / 2πi)`. -/
def eigenvalues : Multiplicative ℂ →* (Fin m → ℂˣ) where
  toFun c j := Units.mk0 (Complex.exp ((j : ℕ) * c.toAdd / (2 * Real.pi * Complex.I)))
    (Complex.exp_ne_zero _)
  map_one' := funext fun j => by simp
  map_mul' s t := funext fun j => Units.ext (by simp [← Complex.exp_add, mul_add, add_div])

theorem eigenvalues_turn (j : Fin m) :
    (eigenvalues (.ofAdd (2 * Real.pi * Complex.I)) j : ℂ) = (Real.exp (j : ℕ) : ℝ) := by
  simp [eigenvalues, Real.pi_ne_zero, Complex.ofReal_exp]

theorem eigenvalues_injective :
    Function.Injective (eigenvalues (m := m) (.ofAdd (2 * Real.pi * Complex.I))) := fun i j h => by
  have := congrArg (fun u : ℂˣ => (u : ℂ)) h
  simp only [eigenvalues_turn, Complex.ofReal_inj, Real.exp_eq_exp, Nat.cast_inj] at this
  exact Fin.ext this

variable (g : GL (Fin m) ℂ)

/-- The transport with these eigenvalues on the columns of `g`. -/
def rotor : Multiplicative ℂ →* PGL(m, ℂ) :=
  ((MulAut.conj (ProjGenLinGroup.mk g)).toMonoidHom.comp
    (ProjGenLinGroup.mk.comp diagonalGL)).comp eigenvalues

theorem rotor_apply (c : Multiplicative ℂ) :
    rotor g c = ProjGenLinGroup.mk (g * diagonalGL (eigenvalues c) * g⁻¹) := by
  simp [rotor, map_mul, map_inv]

theorem rotor_smul (σ : Equiv.Perm (Fin m)) (c : Multiplicative ℂ) :
    rotor g c • ((g * permGL σ : GL (Fin m) ℂ) : Flag ℂ m) = (g * permGL σ : GL (Fin m) ℂ) := by
  rw [rotor_apply, smul_mk_eq_iff,
    show (g * permGL σ)⁻¹ * (g * diagonalGL (eigenvalues c) * g⁻¹) * (g * permGL σ) =
      (permGL σ)⁻¹ * diagonalGL (eigenvalues c) * permGL σ by group]
  show Matrix.BlockTriangular _ id
  rw [permGL_conj_diagonal σ (coe_diagonalGL _)]
  exact blockTriangular_diagonal _

/-- The local system framed by the columns of `g` in the order `σ`. -/
def system (σ : Equiv.Perm (Fin m)) : FramedLocalSystem ℂ m origin where
  localSystem := windingSystem (rotor g)
  flag _ _ := ((g * permGL σ : GL (Fin m) ℂ) : Flag ℂ m)
  flag_flat _ := ⟨Set.univ, univ_mem, fun _ _ _ _ => (rotor_smul g σ _).symm⟩

/-- The puncture is inside the plane. -/
theorem notMem_boundary (p : origin) : (p : ℂ) ∉ TopManifold.boundary 2 ℂ :=
  PlaneSystems.notMem_boundary _

theorem transport_circle (σ : Equiv.Perm (Fin m)) (z : ↥((origin : Set ℂ)ᶜ)) :
    transport (system g σ).localSystem (circle z) =
      rotor g (.ofAdd (2 * Real.pi * Complex.I)) := by
  show rotor g (.ofAdd (Complex.pathLogChange Subtype.val (circle z))) = _
  rw [pathLogChange_circle]

theorem neBot (p : origin) :
    NeBot (comap (Subtype.val : ↥((origin : Set ℂ)ᶜ) → ℂ) (𝓝 (p : ℂ))) :=
  mem_closure_iff_comap_neBot.1 ((origin.finite_toSet.countable).dense_compl ℂ (p : ℂ))

/-- Near the puncture the circles are as small as one likes. -/
theorem eventually_circle_mem (p : origin) {U : Set ℂ} (hU : U ∈ 𝓝 (p : ℂ)) :
    ∀ᶠ z in comap Subtype.val (𝓝 (p : ℂ)), ∀ t, (circle z t : ℂ) ∈ U := by
  have hp : (p : ℂ) = 0 := Finset.mem_singleton.1 p.2
  rw [hp] at hU ⊢
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine mem_comap.2 ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun z hz t => hεU ?_⟩
  rw [Metric.mem_ball, dist_zero_right, norm_circle]
  simpa using hz

/-- The monodromy of the small circles is regular semisimple at every one of the framings. -/
theorem isRegularAt (σ : Equiv.Perm (Fin m)) :
    IsRegularAt (rotor g (.ofAdd (2 * Real.pi * Complex.I)))
      ((g * permGL σ : GL (Fin m) ℂ) : Flag ℂ m) := by
  refine ⟨g * permGL σ, _, rfl, (rotor_apply g _).symm,
    smul_mk_eq_iff.1 ((rotor_apply g _) ▸ rotor_smul g σ _), ?_⟩
  rw [show (g * permGL σ)⁻¹ * (g * diagonalGL _ * g⁻¹) * (g * permGL σ) =
    (permGL σ)⁻¹ * diagonalGL (eigenvalues (.ofAdd (2 * Real.pi * Complex.I))) * permGL σ by group]
  intro i j hij
  simp only [permGL_conj_diagonal σ (coe_diagonalGL _), diagonal_apply_eq, Function.comp_apply]
    at hij
  exact σ.injective (eigenvalues_injective (Units.ext hij))

theorem position (σ w : Equiv.Perm (Fin m)) :
    HasRelativePosition ((g * permGL σ : GL (Fin m) ℂ) : Flag ℂ m)
      ((g * permGL (σ * w) : GL (Fin m) ℂ) : Flag ℂ m) w :=
  ⟨g * permGL σ, g * permGL (σ * w), rfl, rfl, by rw [← permGL_mul, ← mul_assoc, mul_permGL]⟩

/-- **The Weyl element `w` takes the framing `σ` to the framing `σ * w` and to no other.** -/
theorem isWeylImage_iff {σ τ : Equiv.Perm (Fin m)} {w : origin → Equiv.Perm (Fin m)} :
    IsWeylImage w (system g σ) (system g τ) ↔ ∀ p, τ = σ * w p := by
  refine ⟨fun h p => ?_, fun h => ⟨rfl, fun p => Eventually.of_forall fun _ =>
    ⟨fun hp => absurd hp (notMem_boundary p), fun _ => h p ▸ position g σ (w p)⟩⟩⟩
  have := neBot p
  obtain ⟨z, hz⟩ := (h.2 p).exists
  have heq := (existsUnique_fixed_relativePosition (isRegularAt g σ) (w p)).unique
    ⟨rotor_smul g τ _, hz.2 (notMem_boundary p)⟩ ⟨rotor_smul g _ _, position g σ (w p)⟩
  refine permFlag_injective (K := ℂ) ?_
  have := congrArg (ProjGenLinGroup.mk g⁻¹ • ·) heq
  show ((permGL τ : GL (Fin m) ℂ) : Flag ℂ m) = (permGL (σ * w p) : GL (Fin m) ℂ)
  simpa only [show ∀ h k : GL (Fin m) ℂ,
    ProjGenLinGroup.mk h • ((k : GL (Fin m) ℂ) : Flag ℂ m) = ((h * k : GL (Fin m) ℂ) : Flag ℂ m)
    from fun _ _ => rfl, inv_mul_cancel_left] using this

/-- A punctured disc about the origin is path connected. -/
theorem isPathConnected_punctured_ball {ε : ℝ} (hε : 0 < ε) :
    IsPathConnected (Metric.ball (0 : ℂ) ε \ {0}) := by
  have heq : Metric.ball (0 : ℂ) ε \ {0} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' Set.Ioo 0 ε ×ˢ Set.univ := by
    ext z
    simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff, Set.mem_image,
      Set.mem_prod, Set.mem_Ioo, Set.mem_univ, and_true]
    refine ⟨fun ⟨hz, h0⟩ => ⟨(‖z‖, z.arg), ⟨norm_pos_iff.2 h0, hz⟩,
      Complex.norm_mul_exp_arg_mul_I z⟩, ?_⟩
    rintro ⟨⟨r, t⟩, ⟨hr, hr'⟩, rfl⟩
    simp [Complex.norm_exp, abs_of_pos hr, hr', hr.ne', Complex.exp_ne_zero]
  rw [heq]
  refine (((convex_Ioo 0 ε).prod convex_univ).isPathConnected
    ⟨((ε / 2, 0) : ℝ × ℝ), show ((ε / 2, 0) : ℝ × ℝ) ∈ Set.Ioo (0 : ℝ) ε ×ˢ Set.univ from
      Set.mk_mem_prod ⟨by linarith, by linarith⟩ (Set.mem_univ _)⟩).image ?_
  fun_prop

/-- **Every framing of this local system is the image of the first under one Weyl element.** -/
theorem exists_isWeylImage {L : FramedLocalSystem ℂ m origin}
    (hL : L.localSystem = (system g 1).localSystem) :
    ∃! u : Equiv.Perm (Fin m), IsWeylImage (fun _ => u) (system g 1) L := by
  set p : origin := ⟨0, Finset.mem_singleton_self 0⟩
  obtain ⟨U, hU, hflat⟩ := L.flag_flat p
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  let z₀ : ↥((origin : Set ℂ)ᶜ) := ⟨(ε / 2 : ℝ), by simp [hε.ne']⟩
  have htr : ∀ {x y} (γ : Path x y), transport L.localSystem γ =
      rotor g (.ofAdd (Complex.pathLogChange Subtype.val γ)) := fun γ => by rw [hL]; rfl
  have hfixed : ∀ z : ↥((origin : Set ℂ)ᶜ), ‖(z : ℂ)‖ < ε →
      ∃ σ, L.flag p z = ((g * permGL σ : GL (Fin m) ℂ) : Flag ℂ m) := fun z hz => by
    refine exists_eq_permuted_of_fixed eigenvalues_injective
      (d := eigenvalues (.ofAdd (2 * Real.pi * Complex.I))) ?_
    rw [← rotor_apply, ← pathLogChange_circle z, ← htr]
    exact (hflat z z _ fun t => hεU (by rwa [Metric.mem_ball, dist_zero_right, norm_circle])).symm
  obtain ⟨σ, hσ⟩ := hfixed z₀ (by simp [z₀, abs_of_pos hε]; linarith)
  have hball : IsPathConnected (Metric.ball (0 : ℂ) ε \ {0}) :=
    isPathConnected_punctured_ball hε
  have hall : ∀ z : ↥((origin : Set ℂ)ᶜ), ‖(z : ℂ)‖ < ε →
      L.flag p z = ((g * permGL σ : GL (Fin m) ℂ) : Flag ℂ m) := fun z hz => by
    obtain ⟨γ, hγ⟩ := hball.joinedIn z₀ ⟨by simp [z₀, abs_of_pos hε]; linarith,
      by simpa using z₀.2⟩ z ⟨by simpa using hz, by simpa using z.2⟩
    let γ' : Path z₀ z :=
      { toFun := fun t => ⟨γ t, by simpa using (hγ t).2⟩
        continuous_toFun := γ.continuous.subtype_mk (fun t => by simpa using (hγ t).2)
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    rw [hflat z₀ z γ' fun t => hεU (hγ t).1, hσ, htr, rotor_smul]
  have himage : IsWeylImage (fun _ => σ) (system g 1) L := by
    refine ⟨hL, fun q => ?_⟩
    obtain rfl : q = p := Subtype.ext (Finset.mem_singleton.1 q.2)
    refine mem_comap.2 ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun z hz =>
      ⟨fun hp => absurd hp (notMem_boundary p), fun _ => ?_⟩⟩
    rw [hall z (by simpa using hz)]
    show HasRelativePosition ((g * permGL 1 : GL (Fin m) ℂ) : Flag ℂ m) _ σ
    simpa using position g 1 σ
  refine ⟨σ, himage, fun u hu => ?_⟩
  have := neBot p
  have hnear : ∀ᶠ z : ↥((origin : Set ℂ)ᶜ) in comap Subtype.val (𝓝 (p : ℂ)), ‖(z : ℂ)‖ < ε :=
    Filter.mem_comap.2 ⟨Metric.ball (0 : ℂ) ε, by
      rw [show (p : ℂ) = 0 from rfl]; exact Metric.ball_mem_nhds 0 hε,
      fun z hz => by simpa using hz⟩
  obtain ⟨z, hz, hz'⟩ := ((hu.2 p).and hnear).exists
  have h := hz.2 (notMem_boundary p)
  rw [hall z hz'] at h
  have hiff := (isWeylImage_iff g (σ := 1) (τ := σ) (w := fun _ => u)).1 ⟨rfl, fun q =>
    Eventually.of_forall fun _ => ⟨fun hp => absurd hp (notMem_boundary q), fun _ => h⟩⟩ p
  simpa using hiff.symm

/-- **No two of the framed systems are isomorphic**: as the eigenvalues are positive, no element
of `PGL_m` commutes with the monodromy and moves an eigenline. -/
theorem eq_of_isIsomorphic {σ τ : Equiv.Perm (Fin m)}
    (h : (system g σ).IsIsomorphic (system g τ)) : σ = τ := by
  obtain ⟨η, ht, hf⟩ := h
  set p : origin := ⟨0, Finset.mem_singleton_self 0⟩
  have := neBot p
  obtain ⟨z, hz⟩ := (hf p).exists
  obtain ⟨b, hb⟩ := ProjGenLinGroup.mk_surjective (η z)
  set D := diagonalGL (eigenvalues (m := m) (.ofAdd (2 * Real.pi * Complex.I)))
  have hc := ht z z (circle z)
  rw [transport_circle, transport_circle, ← hb, rotor_apply] at hc
  obtain ⟨x, hx⟩ : ∃ x : GL (Fin m) ℂ, x = g⁻¹ * b * g := ⟨_, rfl⟩
  have hcomm : ProjGenLinGroup.mk (x * D) = ProjGenLinGroup.mk (D * x) := by
    rw [hx, show g⁻¹ * b * g * D = g⁻¹ * (b * (g * D * g⁻¹)) * g by group,
      show D * (g⁻¹ * b * g) = g⁻¹ * ((g * D * g⁻¹) * b) * g by group]
    simp only [map_mul, map_inv]
    congr 2
    simp only [map_mul, map_inv] at hc
    exact (eq_mul_inv_iff_mul_eq.1 hc).symm
  obtain ⟨c, hc'⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 hcomm
  have hent : ∀ i j, (x : Matrix (Fin m) (Fin m) ℂ) i j ≠ 0 → i ≠ j →
      (c : ℂ) * Real.exp (j : ℕ) = Real.exp (i : ℕ) := by
    intro i j hij _
    have h1 := congrArg (fun A : GL (Fin m) ℂ => (A : Matrix (Fin m) (Fin m) ℂ) i j) hc'
    simp [D, coe_diagonalGL, mul_diagonal, diagonal_mul, eigenvalues_turn] at h1
    rw [Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_natCast, Complex.ofReal_natCast]
    exact mul_left_cancel₀ hij (by linear_combination h1)
  have hdet : (c : ℂ) ^ m = 1 := by
    have h1 := congrArg (fun A : GL (Fin m) ℂ => (A : Matrix (Fin m) (Fin m) ℂ).det) hc'
    simp at h1
    have h0 : ((x : Matrix (Fin m) (Fin m) ℂ).det * (D : Matrix (Fin m) (Fin m) ℂ).det) ≠ 0 :=
      mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero
        ((Matrix.isUnit_iff_isUnit_det _).1 D.isUnit).ne_zero
    exact mul_right_cancel₀ h0 (by linear_combination h1)
  have hoff : ∀ i j, i ≠ j → (x : Matrix (Fin m) (Fin m) ℂ) i j = 0 := fun i j hij => by
    by_contra hne
    have h1 := hent i j hne hij
    have hr : (c : ℂ) = ((Real.exp (i : ℕ) / Real.exp (j : ℕ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast (Real.exp_pos _).ne')]
      exact h1
    rw [hr, ← Complex.ofReal_pow, Complex.ofReal_eq_one, ← Real.exp_sub,
      ← Real.exp_nat_mul, Real.exp_eq_one_iff, mul_eq_zero, sub_eq_zero, Nat.cast_inj,
      Nat.cast_eq_zero] at hdet
    rcases hdet with hm | he
    · exact i.pos.ne' hm
    · exact hij (Fin.ext he)
  change ((g * permGL τ : GL (Fin m) ℂ) : Flag ℂ m) = η z • ((g * permGL σ : GL _ ℂ) : Flag ℂ m)
    at hz
  rw [← hb] at hz
  have hxf : ((g * permGL τ : GL (Fin m) ℂ) : Flag ℂ m) =
      ((g * permGL σ : GL (Fin m) ℂ) : Flag ℂ m) := by
    refine hz.trans (smul_mk_eq_iff.2 ?_)
    rw [show (g * permGL σ)⁻¹ * b * (g * permGL σ) = (permGL σ)⁻¹ * x * permGL σ by rw [hx]; group]
    show Matrix.BlockTriangular _ id
    rw [permGL_conj_diagonal σ (d := fun i => (x : Matrix (Fin m) (Fin m) ℂ) i i)
      (by ext i j; by_cases h : i = j <;> simp [h, hoff])]
    exact blockTriangular_diagonal _
  refine (permFlag_injective (K := ℂ) ?_).symm
  have h2 := congrArg (ProjGenLinGroup.mk g⁻¹ • ·) hxf
  show ((permGL τ : GL (Fin m) ℂ) : Flag ℂ m) = (permGL σ : GL (Fin m) ℂ)
  simpa only [show ∀ h k : GL (Fin m) ℂ,
    ProjGenLinGroup.mk h • ((k : GL (Fin m) ℂ) : Flag ℂ m) = ((h * k : GL (Fin m) ℂ) : Flag ℂ m)
    from fun _ _ => rfl, inv_mul_cancel_left] using h2

end GarsideBaxter.Eigenlines

end
