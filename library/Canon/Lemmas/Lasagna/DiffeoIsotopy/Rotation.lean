/-
Rotations of the three-sphere that carry the pole to a given point, and links seen from a point.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Lasagna.DiffeoIsotopy.FamilyIsotopy
import Canon.Lemmas.Lasagna.Pole.Rotation

/-!
# Links seen from a point of the sphere

For `c` in `ℝ³` a quaternion gives a rotation `poleTurn c` of `ℝ⁴`, smooth in `c`, the identity
at `c = 0`; every point of the sphere other than the south pole is `poleTurn c` of the pole
for one `c`.  A link that misses this point, seen from it, comes from a link of `ℝ³`.

## Main definitions and results

* `Lasagna.poleTurn`, `Lasagna.turnedPole`: the rotation and the image of the pole;
* `Lasagna.contDiff_poleTurn`, `Lasagna.exists_turnedPole_eq`;
* `Lasagna.seen`, `Lasagna.isLinkFamily_seen`: the links of a family seen from turned poles;
* `Lasagna.exists_family_toSphere_eq`: families that miss the pole come from `ℝ³`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Module Knot

noncomputable section

namespace Lasagna

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The point of the sphere for the parameter `c`, never the south pole: the reflected inverse
stereographic projection of `c`. -/
def turnedPole (c : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨(‖c‖ ^ 2 + 1)⁻¹ • !₂[2 * c 0, 2 * c 1, 2 * c 2, 1 - ‖c‖ ^ 2], by
    have hw : ‖(!₂[2 * c 0, 2 * c 1, 2 * c 2, 1 - ‖c‖ ^ 2] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
        (‖c‖ ^ 2 + 1) ^ 2 := by
      have h := EuclideanSpace.real_norm_sq_eq c
      rw [Fin.sum_univ_three] at h
      rw [EuclideanSpace.real_norm_sq_eq _, Fin.sum_univ_four]
      simp
      rw [h]
      ring
    have hpos : 0 < ‖c‖ ^ 2 + 1 := by positivity
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
      (sq_eq_sq₀ (norm_nonneg _) hpos.le).1 hw, inv_mul_cancel₀ hpos.ne']⟩

theorem turnedPole_zero : turnedPole 0 = Pole.pole := by
  ext i
  fin_cases i <;> simp [turnedPole, Pole.pole]

theorem spherePole_eq_pole : spherePole = Pole.pole := by
  ext i
  fin_cases i <;> simp [spherePole, Pole.pole]

theorem contDiff_coe_turnedPole :
    ContDiff ℝ ∞ fun c => (turnedPole c : EuclideanSpace ℝ (Fin 4)) := by
  have h : ContDiff ℝ ∞ fun c : EuclideanSpace ℝ (Fin 3) =>
      (!₂[2 * c 0, 2 * c 1, 2 * c 2, 1 - ‖c‖ ^ 2] : EuclideanSpace ℝ (Fin 4)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp
    all_goals first
      | fun_prop
      | exact contDiff_const.sub (contDiff_id.norm_sq ℝ)
  exact (((contDiff_id.norm_sq ℝ).add contDiff_const).inv fun c =>
    (by positivity : (0 : ℝ) < ‖c‖ ^ 2 + 1).ne').smul h

/-- Every point of the sphere but the south pole is a turned pole. -/
theorem exists_turnedPole_eq {b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hb : (b : EuclideanSpace ℝ (Fin 4)) 3 ≠ -1) : ∃ c, turnedPole c = b := by
  set x : EuclideanSpace ℝ (Fin 4) := (b : EuclideanSpace ℝ (Fin 4)) with hx
  have hs : 1 + x 3 ≠ 0 := fun h => hb (by linarith)
  have hn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.1 b.2
    have h2 := EuclideanSpace.real_norm_sq_eq x
    rw [hx, h, one_pow, Fin.sum_univ_four] at h2
    linarith
  refine ⟨!₂[x 0 / (1 + x 3), x 1 / (1 + x 3), x 2 / (1 + x 3)], Subtype.ext ?_⟩
  set c : EuclideanSpace ℝ (Fin 3) :=
    !₂[x 0 / (1 + x 3), x 1 / (1 + x 3), x 2 / (1 + x 3)] with hcdef
  have hc : ‖c‖ ^ 2 + 1 = 2 / (1 + x 3) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [hcdef]
    field_simp
    linarith
  have hc' : ‖c‖ ^ 2 = 2 / (1 + x 3) - 1 := by linarith
  ext i
  simp only [turnedPole, PiLp.smul_apply, smul_eq_mul, hc']
  fin_cases i <;> simp [hcdef] <;> field_simp <;> simp [hx]
  ring

/-- The rotation that carries the pole to `turnedPole c`. -/
def poleTurn (c : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Pole.turn (turnedPole c)).symm

theorem poleTurn_zero : poleTurn 0 = LinearIsometryEquiv.refl ℝ _ := by
  rw [poleTurn, turnedPole_zero, Pole.turn_pole]
  rfl

theorem poleTurn_spherePole (c : EuclideanSpace ℝ (Fin 3)) :
    Manifold.sphereEquiv (poleTurn c) spherePole = turnedPole c := by
  refine Subtype.ext ?_
  rw [Manifold.coe_sphereEquiv, poleTurn, LinearIsometryEquiv.symm_apply_eq, Pole.turn_self,
    spherePole_eq_pole]

/-- The turn depends smoothly on its parameter and on the point. -/
theorem contDiff_poleTurn :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4) =>
      poleTurn p.1 p.2 := by
  have hconj : ContDiff ℝ ∞ Pole.conj := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [Pole.conj] <;> fun_prop
  exact Pole.contDiff_mulConj.comp
    ((hconj.comp (contDiff_coe_turnedPole.comp contDiff_fst)).prodMk contDiff_snd)

/-- The inverse turn depends smoothly on its parameter and on the point. -/
theorem contDiff_poleTurn_symm :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4) =>
      (poleTurn p.1).symm p.2 := by
  simp only [poleTurn, LinearIsometryEquiv.symm_symm]
  exact Pole.contDiff_mulConj.comp
    ((contDiff_coe_turnedPole.comp contDiff_fst).prodMk contDiff_snd)

variable {n : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The inverse stereographic projection is injective on links. -/
theorem toSphere_injective :
    Function.Injective (Link.toSphere (n := n)) := fun _ _ h =>
  Link.ext fun i t => stereoInv_injective
    (congrArg (fun L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n => L i t) h)

/-- A link that misses the pole comes from space. -/
theorem exists_toSphere_eq (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hL : ∀ i t, L i t ≠ spherePole) :
    ∃ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, M.toSphere = L := by
  have hισ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ≠ spherePole →
      stereoInv (stereoProj x) = x := fun _ => stereoInv_stereoProj_of_ne_spherePole
  obtain ⟨K, -, hK⟩ := Link.exists_isSmoothFamily_comp contMDiffOn_stereoProj_coe
    (fun x hx y hy h => by rw [← hισ x hx, ← hισ y hy, h])
    (Link.injective_mfderiv_of_rightInverse contMDiff_stereoInv contMDiffOn_stereoProj_coe hισ)
    (Link.isSmoothFamily_const L) fun _ => hL
  exact ⟨K 0, Link.ext fun i t => by rw [Link.toSphere_apply, hK, hισ _ (hL i t)]⟩

/-- A family of links that miss the pole comes from a family in space. -/
theorem exists_family_toSphere_eq
    {U : P → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hU : Link.IsLinkFamily U)
    (hmiss : ∀ p i t, U p i t ≠ spherePole) :
    ∃ Q : P → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      Link.IsLinkFamily Q ∧ ∀ p, (Q p).toSphere = U p := by
  choose Q hQ using fun p => exists_toSphere_eq (U p) (hmiss p)
  refine ⟨Q, fun i => ?_, hQ⟩
  refine (contMDiffOn_stereoProj_coe.comp_contMDiff (hU i) fun x => hmiss x.1 i x.2).congr
    fun x => ?_
  rw [Function.comp_apply, ← hQ x.1, Link.toSphere_apply, stereoProj_stereoInv]

/-- A family of links in space gives one in the sphere. -/
theorem isLinkFamily_toSphere {Q : P → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hQ : Link.IsLinkFamily Q) : Link.IsLinkFamily fun p => (Q p).toSphere := fun i =>
  contMDiff_stereoInv.comp (hQ i)

/-- The links of a family seen from turned poles. -/
def seen (U : P → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (p : EuclideanSpace ℝ (Fin 3) × P) : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
  (U p.2).rotate (poleTurn p.1).symm

/-- A family of links, rotated smoothly, is smooth. -/
theorem isLinkFamily_rotate {T : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hT : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4) => T p.1 p.2)
    {U : P → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hU : Link.IsLinkFamily U) :
    Link.IsLinkFamily fun p : EuclideanSpace ℝ (Fin 3) × P => (U p.2).rotate (T p.1) := by
  intro i
  have h1 : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × P)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun x : (EuclideanSpace ℝ (Fin 3) × P) × ℝ =>
        ((U x.1.2 i x.2 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) :=
    (contMDiff_coe_sphere (n := 3)).comp
      ((hU i).comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  have h2 : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × P)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun x : (EuclideanSpace ℝ (Fin 3) × P) × ℝ => x.1.1 :=
    contDiff_fst.contMDiff.comp contMDiff_fst
  have h : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × P)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun x : (EuclideanSpace ℝ (Fin 3) × P) × ℝ => (T x.1.1)
        ((U x.1.2 i x.2 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) :=
    hT.contMDiff.comp (h2.prodMk_space h1)
  have hm : ∀ x : (EuclideanSpace ℝ (Fin 3) × P) × ℝ, (T x.1.1)
      ((U x.1.2 i x.2 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) ∈
      sphere 0 1 := fun x => mem_sphere_zero_iff_norm.2
    (((T x.1.1).norm_map _).trans (mem_sphere_zero_iff_norm.1 (U x.1.2 i x.2).2))
  exact (h.codRestrict_sphere (n := 3) hm).congr fun x =>
    Subtype.ext (Link.coe_rotate_apply _ _ _ _)

/-- A smooth family seen from turned poles is smooth. -/
theorem isLinkFamily_seen {U : P → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hU : Link.IsLinkFamily U) : Link.IsLinkFamily (seen U) :=
  isLinkFamily_rotate (T := fun c => (poleTurn c).symm) contDiff_poleTurn_symm hU

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The link seen from a turned pole misses the pole exactly when the link misses the turned
pole. -/
theorem seen_apply_ne_spherePole_iff
    (U : P → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (p : EuclideanSpace ℝ (Fin 3) × P) (i : Fin n) (t : ℝ) :
    seen U p i t ≠ spherePole ↔ U p.2 i t ≠ turnedPole p.1 := by
  show (Manifold.sphereEquiv (poleTurn p.1).symm) (U p.2 i t) ≠ spherePole ↔ _
  rw [← Manifold.sphereEquiv_symm, ne_eq, Equiv.symm_apply_eq, poleTurn_spherePole]

end Lasagna

end
