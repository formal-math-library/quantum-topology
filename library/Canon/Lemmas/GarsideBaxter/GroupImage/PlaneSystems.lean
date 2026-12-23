import Canon.Lemmas.FockGoncharov.ConstantSystem
import Canon.Lemmas.FockGoncharov.DualFlag
import Canon.Lemmas.FockGoncharov.FlagMinor
import Canon.Lemmas.FockGoncharov.GaugeSystem
import Canon.Lemmas.TopManifold.Boundary

/-!
# Framed local systems on the plane with four punctures

The plane with the punctures `1, i, -1, -i` and the quarter turn about the origin: trivial
transport and constant flags give framed local systems on which the three group actions are seen.

## Main definitions and statements

* `GarsideBaxter.PlaneSystems.plane Φ`: trivial transport and the flag `Φ z` at the puncture `z`.
* `GarsideBaxter.PlaneSystems.isWeylImage_plane_iff`, `isDualSystem_plane_iff`: Weyl images and
  duals of such systems among such systems.
-/

open Filter Topology Matrix FockGoncharov HigherTeichmuller
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.PlaneSystems

/-- The four punctures. -/
def quad : Finset ℂ := {1, Complex.I, -1, -Complex.I}

/-- The quarter turn about the origin. -/
def turn : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero

theorem turn_mem (x : ℂ) : turn x ∈ quad ↔ x ∈ quad := by
  have h : ∀ a b : ℂ, Complex.I * a = b → (Complex.I * x = b ↔ x = a) := fun a b hab => by
    rw [← hab]
    exact mul_right_inj' Complex.I_ne_zero
  simp only [quad, turn, Homeomorph.coe_mulLeft₀, Finset.mem_insert, Finset.mem_singleton,
    h (-Complex.I) 1 (by simp), h 1 Complex.I (by simp), h Complex.I (-1) (by simp),
    h (-1) (-Complex.I) (by simp)]
  tauto

theorem notMem_boundary (z : ℂ) : z ∉ TopManifold.boundary 2 ℂ :=
  TopManifold.notMem_boundary_of_mem_source
    Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph (Set.mem_univ z)

theorem neBot (p : quad) :
    NeBot (comap (Subtype.val : ↥((quad : Set ℂ)ᶜ) → ℂ) (𝓝 (p : ℂ))) :=
  mem_closure_iff_comap_neBot.1 ((quad.finite_toSet.countable).dense_compl ℂ (p : ℂ))

variable {K : Type*} [Field K] {m : ℕ}

/-- Trivial transport and the flag `Φ z` at the puncture `z`. -/
def plane (Φ : ℂ → Flag K m) : FramedLocalSystem K m quad :=
  constantSystem fun p => Φ p

theorem pushforward_turn (Φ : ℂ → Flag K m) :
    (plane Φ).pushforward turn turn_mem = plane fun z => Φ (turn.symm z) :=
  rfl

theorem pushforward_refl (Φ : ℂ → Flag K m) :
    (plane Φ).pushforward (Homeomorph.refl ℂ) (fun _ => Iff.rfl) = plane Φ :=
  rfl

theorem isWeylImage_plane_iff {Φ Ψ : ℂ → Flag K m} {w : quad → Equiv.Perm (Fin m)} :
    IsWeylImage w (plane Φ) (plane Ψ) ↔ ∀ p : quad, HasRelativePosition (Φ p) (Ψ p) (w p) := by
  refine ⟨fun h p => ?_, fun h => ⟨rfl, fun p => Eventually.of_forall fun _ =>
    ⟨fun hp => absurd hp (notMem_boundary _), fun _ => h p⟩⟩⟩
  have := neBot p
  exact (h.2 p).exists.choose_spec.2 (notMem_boundary _)

/-- A Weyl image of a system with constant flags has, near each puncture, flags in the prescribed
position to the constant ones. -/
theorem eventually_position {Φ : ℂ → Flag K m} {w : quad → Equiv.Perm (Fin m)}
    {L : FramedLocalSystem K m quad} (h : IsWeylImage w (plane Φ) L) (p : quad) :
    ∀ᶠ z in comap Subtype.val (𝓝 (p : ℂ)), HasRelativePosition (Φ p) (L.flag p z) (w p) :=
  (h.2 p).mono fun _ hz => hz.2 (notMem_boundary _)

theorem isDualSystem_plane_iff {Φ Ψ : ℂ → Flag K m} :
    IsDualSystem (plane Φ) (plane Ψ) ↔ ∀ p : quad, IsDualFlag (Φ p) (Ψ p) := by
  refine ⟨fun h p => ?_, fun h => ⟨fun _ _ _ => (map_one _).symm,
    fun p => Eventually.of_forall fun _ => h p⟩⟩
  have := neBot p
  exact (h.2 p).exists.choose_spec

theorem isWeylImage_turn_iff {Φ Ψ : ℂ → Flag K m} {w : quad → Equiv.Perm (Fin m)} :
    IsWeylImage w ((plane Φ).pushforward turn turn_mem) (plane Ψ) ↔
      ∀ p : quad, HasRelativePosition (Φ (turn.symm p)) (Ψ p) (w p) := by
  rw [pushforward_turn, isWeylImage_plane_iff]

theorem isWeylImage_refl_iff {Φ Ψ : ℂ → Flag K m} {w : quad → Equiv.Perm (Fin m)} :
    IsWeylImage w ((plane Φ).pushforward (Homeomorph.refl ℂ) fun _ => Iff.rfl) (plane Ψ) ↔
      ∀ p : quad, HasRelativePosition (Φ p) (Ψ p) (w p) := by
  rw [pushforward_refl, isWeylImage_plane_iff]

theorem eq_of_position_one {F G : Flag K m} (h : HasRelativePosition F G 1) : G = F := by
  obtain ⟨g, a, rfl, rfl, e⟩ := h
  exact congrArg QuotientGroup.mk (Units.ext (e.trans (by simp)))

/-- The class of a permutation matrix. -/
def permFlag (σ : Equiv.Perm (Fin m)) : Flag K m :=
  ((permGL σ : GL (Fin m) K) : Flag K m)

theorem permGL_mul (σ τ : Equiv.Perm (Fin m)) :
    (permGL σ * permGL τ : GL (Fin m) K) = permGL (σ * τ) :=
  Units.ext (by rw [mul_permGL]; rfl)

theorem position_permFlag (σ τ : Equiv.Perm (Fin m)) :
    HasRelativePosition (permFlag σ : Flag K m) (permFlag (σ * τ)) τ :=
  ⟨permGL σ, permGL (σ * τ), rfl, rfl, by rw [← permGL_mul, mul_permGL]⟩

theorem smul_permFlag (τ σ : Equiv.Perm (Fin m)) :
    Matrix.ProjGenLinGroup.mk (permGL τ : GL (Fin m) K) • (permFlag σ : Flag K m) =
      permFlag (τ * σ) := by
  rw [permFlag, permFlag, ← permGL_mul]
  rfl

theorem contragredientGL_permGL (σ : Equiv.Perm (Fin m)) :
    contragredientGL (permGL σ) = (permGL σ : GL (Fin m) K) :=
  Units.ext (by
    change ((1 : Matrix (Fin m) (Fin m) K).submatrix σ id)ᵀ =
      (1 : Matrix (Fin m) (Fin m) K).submatrix id σ
    rw [transpose_submatrix, transpose_one])

theorem isDualFlag_permFlag (σ : Equiv.Perm (Fin m)) :
    IsDualFlag (permFlag σ : Flag K m) (permFlag (σ * Fin.revPerm)) := by
  have := isDualFlag_contragredientGL (permGL σ : GL (Fin m) K)
  rwa [contragredientGL_permGL, permGL_mul] at this

theorem permFlag_injective {σ τ : Equiv.Perm (Fin m)}
    (h : (permFlag σ : Flag K m) = permFlag τ) : σ = τ := by
  have hb : permGL (K := K) (σ⁻¹ * τ) ∈ borelUpper m K := by
    have h' := QuotientGroup.eq.1 h
    have hinv : (permGL σ : GL (Fin m) K)⁻¹ = permGL σ⁻¹ := inv_eq_of_mul_eq_one_right (by
      rw [permGL_mul, mul_inv_cancel]; exact Units.ext (by simp [permGL]))
    rwa [hinv, permGL_mul] at h'
  generalize hw : σ⁻¹ * τ = w at hb
  have hle : ∀ j, w j ≤ j := fun j => le_of_not_gt fun hlt => by
    have := hb (show id j < id (w j) from hlt)
    rw [show ((permGL w : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) (w j) j =
      (1 : Matrix (Fin m) (Fin m) K) (w j) (w j) from rfl, Matrix.one_apply_eq] at this
    exact one_ne_zero this
  have hw1 : w = 1 := Equiv.ext fun j => by
    rw [Equiv.Perm.coe_one, id_eq]
    by_contra hne
    have hsum : ∑ j, ((w j : Fin m) : ℕ) < ∑ j : Fin m, (j : ℕ) :=
      Finset.sum_lt_sum (fun i _ => hle i)
        ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) fun e => hne (Fin.ext e)⟩
    exact hsum.ne (Equiv.sum_comp w fun j : Fin m => (j : ℕ))
  rw [hw1] at hw
  exact inv_mul_eq_one.1 hw

/-- A permutation flag is in no position but `1` to itself. -/
theorem eq_one_of_position_self {σ u : Equiv.Perm (Fin m)}
    (h : HasRelativePosition (permFlag σ : Flag K m) (permFlag σ) u) : u = 1 := by
  obtain ⟨g, a, hg, ha, e⟩ := h
  obtain rfl : a = g * permGL u := Units.ext (e.trans (mul_permGL g u).symm)
  have hq := QuotientGroup.eq.1 (hg.trans ha.symm)
  rw [← mul_assoc, inv_mul_cancel, one_mul] at hq
  refine (permFlag_injective (K := K) (σ := 1) (τ := u) (QuotientGroup.eq.2 ?_)).symm
  rwa [show (permGL (1 : Equiv.Perm (Fin m)) : GL (Fin m) K) = 1 from Units.ext (by simp [permGL]),
    inv_one, one_mul]

/-- The flag spanned by the last coordinate vector first, `e 2, e 0, e 1`, is not in the position
of the cycle `0 ↦ 1 ↦ 2` to the standard flag. -/
theorem not_position_cycle :
    ¬ HasRelativePosition (permFlag 1 : Flag ℚ 3) (permFlag (finRotate 3)⁻¹) (finRotate 3) := by
  rintro ⟨g, a, hg, ha, e⟩
  have hg' : g ∈ borelUpper 3 ℚ := by
    have h := QuotientGroup.eq.1 hg.symm
    rwa [show (permGL (1 : Equiv.Perm (Fin 3)) : GL (Fin 3) ℚ) = 1 from
      Units.ext (by simp [permGL]), inv_one, one_mul] at h
  obtain ⟨b, hb, rfl⟩ : ∃ b ∈ borelUpper 3 ℚ, a = permGL (finRotate 3)⁻¹ * b :=
    ⟨_, QuotientGroup.eq.1 ha.symm, (mul_inv_cancel_left _ a).symm⟩
  have h20 := congrFun (congrFun e 2) 0
  have hd := HigherTeichmuller.diagProd_ne_zero hb 1
  have h1 : (b : Matrix (Fin 3) (Fin 3) ℚ) 1 0 = 0 := hb (by decide)
  have h2 : (b : Matrix (Fin 3) (Fin 3) ℚ) 2 0 = 0 := hb (by decide)
  have hc : ((permGL (finRotate 3)⁻¹ : GL (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) 2 0 = 1 := by
    decide +kernel
  have hg2 : (g : Matrix (Fin 3) (Fin 3) ℚ) 2 (finRotate 3 0) = 0 :=
    hg' (show id (finRotate 3 0) < id (2 : Fin 3) by decide)
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three, submatrix_apply, id_eq, hg2, h1, h2,
    hc] at h20
  have h00 : (b : Matrix (Fin 3) (Fin 3) ℚ) 0 0 = 0 := by simpa using h20
  exact hd (Finset.prod_eq_zero (Finset.mem_univ 0) (by simpa using h00))

end GarsideBaxter.PlaneSystems

end
