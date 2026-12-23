import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.RadialCollar

/-!
# The radial collar of the unit sphere

The map `(s, z) ↦ (1 + s) • z` is an orientation-preserving diffeomorphism from `(-1, ∞) × Sⁿ`
onto `ℝⁿ⁺¹` without the origin.

## Main results

* `FurtherProofs.DInvariant.Manifold.isLocalDiffeomorphAt_radial`,
  `FurtherProofs.DInvariant.Manifold.preservesAt_radial`. -/

open Set Function Metric Module

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {n : ℕ}

/-- The radial map `(s, z) ↦ (1 + s) • z`. -/
def radial (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (1 + p.1) • (p.2 : EuclideanSpace ℝ (Fin (n + 1)))

/-- The norm of a radial point is one plus its first coordinate. -/
theorem norm_radial {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hp : -1 < p.1) :
    ‖radial p‖ = 1 + p.1 := by
  rw [radial, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)]

/-- The radial map is smooth. -/
theorem contMDiff_radial :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (radial (n := n)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  exact (contMDiff_const.add contMDiff_fst).smul (contMDiff_coe_sphere.comp contMDiff_snd)

/-- A non-zero vector is the radial point of its norm less one and its direction. -/
theorem radial_sub_one_retraction {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0) :
    radial (‖y‖ - 1, Schoenflies.sphereRetraction n y) = y := by
  rw [radial, Schoenflies.coe_sphereRetraction hy, add_sub_cancel, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]

/-- The radial map is a local diffeomorphism where the first coordinate exceeds `-1`. -/
theorem isLocalDiffeomorphAt_radial {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hp : -1 < p.1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (radial (n := n)) p := by
  have hpos : ∀ q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, -1 < q.1 →
      radial q ≠ 0 := fun q hq h => by
    have := norm_radial hq
    rw [h, norm_zero] at this
    linarith
  let Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (EuclideanSpace ℝ (Fin (n + 1))) ∞ :=
    { toFun := radial
      invFun := fun y => (‖y‖ - 1, Schoenflies.sphereRetraction n y)
      source := {q | -1 < q.1}
      target := {0}ᶜ
      map_source' := hpos
      map_target' := fun y (hy : y ≠ 0) => by
        show -1 < ‖y‖ - 1
        linarith [norm_pos_iff.2 hy]
      left_inv' := fun q (hq : -1 < q.1) => by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · show ‖radial q‖ - 1 = q.1
          rw [norm_radial hq]
          ring
        · show (Schoenflies.sphereRetraction n (radial q) : EuclideanSpace ℝ (Fin (n + 1))) = q.2
          rw [Schoenflies.coe_sphereRetraction (hpos q hq), norm_radial hq, radial, smul_smul,
            inv_mul_cancel₀ (by linarith), one_smul]
      right_inv' := fun y hy => radial_sub_one_retraction hy
      open_source := isOpen_lt continuous_const continuous_fst
      open_target := isOpen_compl_singleton
      contMDiffOn_toFun := contMDiff_radial.contMDiffOn
      contMDiffOn_invFun := fun y (hy : y ≠ 0) =>
        (((contDiffAt_norm ℝ hy).sub contDiffAt_const).contMDiffAt.prodMk
          (contMDiffAt_sphereRetraction hy)).contMDiffWithinAt }
  exact ⟨Φ, hp, fun _ _ => rfl⟩

/-- The differential of the radial map. -/
theorem mfderiv_radial (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (a : ℝ)
    (v : TangentSpace (𝓡 n) p.2) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) radial p (a, v) =
      a • (p.2 : EuclideanSpace ℝ (Fin (n + 1))) + (1 + p.1) •
        mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) p.2 v := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) p.2 :=
    (contMDiff_coe_sphere (m := 1) p.2).mdifferentiableAt one_ne_zero
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (fun q => (1 + q.1) • q.2)
      (Prod.map id Subtype.val p) _ :=
    (((hasFDerivAt_fst (p := Prod.map id Subtype.val p)).const_add (1 : ℝ)).smul
      (hasFDerivAt_snd (p := Prod.map id Subtype.val p))).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        (q.1, (q.2 : EuclideanSpace ℝ (Fin (n + 1))))) p _ :=
    (hasMFDerivAt_fst p).prodMk (HasMFDerivAt.comp p hι.hasMFDerivAt (hasMFDerivAt_snd p))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
  have h3 := HasMFDerivAt.comp (g := fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => (1 + q.1) • q.2)
    p h1 h2
  rw [show mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) radial p = _ from
    h3.mfderiv]
  exact add_comm _ _

/-- The radial map preserves orientation, the radial direction coming first. -/
theorem preservesAt_radial (hn : 0 < n)
    {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hp : -1 < p.1) :
    (lineOrientation.prod (sphereOrientation n)).PreservesAt (Orientation.euclidean (n + 1))
      radial p := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := by rw [hfr]; infer_instance
  let c' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (finBasis ℝ (EuclideanSpace ℝ (Fin n))).adjustToOrientation ((sphereOrientation n).toFun p.2)
  have hc' : c'.orientation = (sphereOrientation n).toFun p.2 :=
    Basis.orientation_adjustToOrientation _ _
  have hdet := (basis_orientation_eq_sphereOrientation_iff n p.2 c').1 hc'
  let c : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := c'.reindex (finCongr hfr)
  have hcc : c.reindex (finCongr hfr.symm) = c' := by ext i; simp [c]
  have hfp : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin n)) = 1 + n := by
    rw [finrank_prod, finrank_self, hfr]
  let b : Basis (Fin (n + 1)) ℝ (ℝ × EuclideanSpace ℝ (Fin n)) :=
    (((Basis.singleton (Fin 1) ℝ).prod c
      ).reindex finSumFinEquiv).reindex (finCongr (Nat.add_comm 1 n))
  have hbeq : ((((Basis.singleton (Fin 1) ℝ).prod c).reindex finSumFinEquiv).reindex
      (finCongr hfp.symm)) = b.reindex (finCongr (hfp.trans (Nat.add_comm 1 n)).symm) := by
    ext i : 1
    simp only [b, Basis.reindex_apply]
    rfl
  refine Orientation.preservesAt_of_basis_det_pos (n := n + 1) (hfp.trans (Nat.add_comm 1 n))
    finrank_euclideanSpace_fin b (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis ?_ ?_ ?_
  · have h := _root_.Orientation.prod_reindex_orientation (finrank_self ℝ) hfr
      (Basis.singleton (Fin 1) ℝ) c
      hfp.symm
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg (fun o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) => _root_.Orientation.prod
            (((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation) o)
        (hc'.symm.trans (congrArg Basis.orientation hcc.symm))
    · exact congrArg Basis.orientation hbeq
  · exact (Basis.orientation_reindex _ _).symm
  · have hfam : (fun i => mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        radial p (b i)) = fun i => (Fin.cons 1 (fun _ : Fin n => 1 + p.1) : Fin (n + 1) → ℝ) i •
        (Fin.cons (p.2 : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
          mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) p.2 (c' (finCongr finrank_euclideanSpace_fin.symm j)) :
              Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) i := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · have h : (finSumFinEquiv.symm (((finCongr (Nat.add_comm 1 n)).symm (0 : Fin (n + 1))))) =
            (Sum.inl 0 : Fin 1 ⊕ Fin n) := by
          rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]; ext; simp
        rw [show b 0 = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) by
          simp only [b, Basis.reindex_apply, h, Basis.prod_apply]; simp]
        exact (mfderiv_radial p 1 0).trans (by simp; rfl)
      · have h : (finSumFinEquiv.symm (((finCongr (Nat.add_comm 1 n)).symm (j.succ)))) =
            (Sum.inr j : Fin 1 ⊕ Fin n) := by
          rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]; ext; simp
        rw [show b j.succ = ((0 : ℝ), c j) by
          simp only [b, Basis.reindex_apply, h, Basis.prod_apply]; simp]
        exact (mfderiv_radial p 0 (c j)).trans (by simp [c]; rfl)
    have key : 0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det fun i =>
        (Fin.cons 1 (fun _ : Fin n => 1 + p.1) : Fin (n + 1) → ℝ) i •
        (Fin.cons (p.2 : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
          mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) p.2 (c' (finCongr finrank_euclideanSpace_fin.symm j)) :
              Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) i := by
      rw [AlternatingMap.map_smul_univ, Fin.prod_cons, smul_eq_mul, one_mul, Finset.prod_const]
      exact mul_pos (pow_pos (by linarith) _) hdet
    exact key.trans_eq (congrArg (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det hfam).symm

end FurtherProofs.DInvariant.Manifold
