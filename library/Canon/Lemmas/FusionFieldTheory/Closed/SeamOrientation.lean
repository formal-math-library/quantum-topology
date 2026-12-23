/-
Positive bases along the seam of a gluing of bordisms of dimension three.
-/
import Canon.Bordism.Gluing
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.GroupTheory.Perm.Fin

/-!
# Positive bases along the seam of a gluing

The bicollar of a gluing preserves orientation from the product of the upward oriented line with
the middle surface, also on the seam, as it does so on both sides of it. So a positive basis of
the surface followed by the upward vector goes to a positive basis of the gluing: in dimension
three moving the first vector to the end does not change the orientation.

## Main results

* `FusionFieldTheory.preserves_bicollar`: the bicollar preserves orientation.
* `FusionFieldTheory.exists_positive_basis_bicollar`: the bases.
-/

open Set Function Filter Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FusionFieldTheory

open BordismB

/-- The line, oriented upwards. -/
def upwardLine : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ)
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation

/-- The unit vector of the line is a positive basis at every point. -/
theorem upwardLine_toFun (s : ℝ) : upwardLine.toFun s =
    (((Basis.singleton (Fin 1) ℝ : Basis (Fin 1) ℝ ℝ) :
        Basis (Fin 1) ℝ (TangentSpace 𝓘(ℝ, ℝ) s)).reindex
      (finCongr (finrank_self ℝ).symm)).orientation :=
  rfl

/-- At positive points the line is the half line with its orientation. -/
theorem preservesAt_halfLineMk {s : ℝ} (hs : 0 < s) :
    upwardLine.PreservesAt halfLine halfLineMk s := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (finrank_self ℝ)
    finrank_euclideanSpace_fin (Basis.singleton (Fin 1) ℝ)
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis rfl rfl ?_
  rw [(hasMFDerivAt_halfLineMk hs).mfderiv]
  have key : 0 < (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.det
      fun i => (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm
        ((Basis.singleton (Fin 1) ℝ) i) := by
    rw [Basis.det_apply, Matrix.det_fin_one, Basis.toMatrix_apply]
    simp
  exact key

/-- At negative points the line is the half line with the opposite orientation. -/
theorem preservesAt_halfLineMk_neg {s : ℝ} (hs : s < 0) :
    upwardLine.PreservesAt (-halfLine) (fun t : ℝ => halfLineMk (-t)) s := by
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg (finrank_self ℝ)
    finrank_euclideanSpace_fin (Basis.singleton (Fin 1) ℝ)
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis rfl rfl ?_
  rw [(hasMFDerivAt_halfLineMk_neg hs).mfderiv]
  have key : (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.det
      (fun i => -(PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm
        ((Basis.singleton (Fin 1) ℝ) i)) < 0 := by
    rw [Basis.det_apply, Matrix.det_fin_one, Basis.toMatrix_apply]
    simp
  exact key

variable {P' P'' N : ClosedOrientedManifold 2} {W₁ : BordismB P' N} {W₂ : BordismB N P''}
  {X : BordismB P' P''} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- **The bicollar preserves orientation.** -/
theorem preserves_bicollar (h : IsGluing W₁ W₂ X j₁ j₂) :
    (upwardLine.prod N.orientation).Preserves X.orientation (bicollar W₁ W₂ j₁ j₂) := by
  have hB := h.isLocalDiffeomorph_bicollar
  have hneg : ∀ p : ℝ × N.carrier, p.1 < 0 →
      (upwardLine.prod N.orientation).PreservesAt X.orientation (bicollar W₁ W₂ j₁ j₂) p := by
    intro p hp
    have h₁ : (upwardLine.prod N.orientation).PreservesAt (-(halfLine.prod N.orientation))
        (fun q : ℝ × N.carrier => (halfLineMk (-q.1), q.2)) p := by
      rw [← Manifold.Orientation.neg_prod]
      exact Manifold.Orientation.PreservesAt.prodMap (g := id) (preservesAt_halfLineMk_neg hp)
        (Manifold.Orientation.preservesAt_id N.orientation p.2)
        (hasMFDerivAt_halfLineMk_neg hp).mdifferentiableAt mdifferentiableAt_id
    have h₂ : (-(halfLine.prod N.orientation)).PreservesAt W₁.orientation W₁.outCollar
        (halfLineMk (-p.1), p.2) := by
      obtain ⟨D, hD, hDo⟩ := W₁.reverses_outCollar (halfLineMk (-p.1), p.2)
      exact ⟨D, hD, (_root_.Orientation.congr_neg D _).trans
        ((congrArg Neg.neg hDo).trans (neg_neg (W₁.orientation.toFun _)))⟩
    have hw : W₁.outCollar (halfLineMk (-p.1), p.2) ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := by
      rw [BordismB.IsGluing.mem_outSeam_iff]
      rintro ⟨y, hy⟩
      have h1 := congrArg halfLineCoord (Prod.mk.inj (W₁.injective_outCollar hy)).1
      rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 hp.le), halfLineCoord_mk_of_nonneg le_rfl] at h1
      linarith
    have hd₁ := mdifferentiableAt_halfLineMk_neg_prod (J := 𝓡 2) hp
    have hd₂ := W₁.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)
      (halfLineMk (-p.1), p.2)
    refine ((Manifold.Orientation.PreservesAt.comp
      (f := W₁.outCollar ∘ fun q : ℝ × N.carrier => (halfLineMk (-q.1), q.2))
      (h.preservesAt_left _ hw)
      (Manifold.Orientation.PreservesAt.comp (f := fun q : ℝ × N.carrier =>
        (halfLineMk (-q.1), q.2)) h₂ h₁ hd₂ hd₁)
      ((h.isLocalDiffeomorphAt_left _ hw).mdifferentiableAt (by simp))
      (hd₂.comp p hd₁))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
    exact (BordismB.bicollar_of_nonpos (le_of_lt hq) q.2).symm
  have hpos : ∀ p : ℝ × N.carrier, 0 < p.1 →
      (upwardLine.prod N.orientation).PreservesAt X.orientation (bicollar W₁ W₂ j₁ j₂) p := by
    intro p hp
    have h₁ : (upwardLine.prod N.orientation).PreservesAt (halfLine.prod N.orientation)
        (fun q : ℝ × N.carrier => (halfLineMk q.1, q.2)) p :=
      Manifold.Orientation.PreservesAt.prodMap (g := id) (preservesAt_halfLineMk hp)
        (Manifold.Orientation.preservesAt_id N.orientation p.2)
        (hasMFDerivAt_halfLineMk hp).mdifferentiableAt mdifferentiableAt_id
    have hw : W₂.inCollar (halfLineMk p.1, p.2) ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := by
      rw [BordismB.IsGluing.mem_inSeam_iff]
      rintro ⟨y, hy⟩
      have h1 := congrArg halfLineCoord (Prod.mk.inj (W₂.injective_inCollar hy)).1
      rw [halfLineCoord_mk_of_nonneg hp.le, halfLineCoord_mk_of_nonneg le_rfl] at h1
      linarith
    have hd₁ := mdifferentiableAt_halfLineMk_prod (J := 𝓡 2) hp
    have hd₂ := W₂.isLocalDiffeomorph_inCollar.mdifferentiable (by simp) (halfLineMk p.1, p.2)
    refine ((Manifold.Orientation.PreservesAt.comp
      (f := W₂.inCollar ∘ fun q : ℝ × N.carrier => (halfLineMk q.1, q.2))
      (h.preservesAt_right _ hw)
      (Manifold.Orientation.PreservesAt.comp (f := fun q : ℝ × N.carrier =>
        (halfLineMk q.1, q.2)) (W₂.preserves_inCollar _) h₁ hd₂ hd₁)
      ((h.isLocalDiffeomorphAt_right _ hw).mdifferentiableAt (by simp))
      (hd₂.comp p hd₁))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
    exact (BordismB.bicollar_of_pos hq q.2).symm
  rintro ⟨s, y⟩
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exact hneg _ hs
  · subst hs
    refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) (hB (0, y)) (mem_closure_iff_frequently.2 ?_)
    have hι : Tendsto (fun t : ℝ => (t, y)) (𝓝 0) (𝓝 ((0 : ℝ), y)) :=
      (by fun_prop : Continuous fun t : ℝ => (t, y)).tendsto 0
    exact hι.frequently ((frequently_lt_nhds 0).mono fun t ht => hneg (t, y) ht)
  · exact hpos _ hs

/-- **Positive bases along the seam.** A positive basis of the surface followed by the upward
vector goes to a positive basis of the gluing. -/
theorem exists_positive_basis_bicollar (h : IsGluing W₁ W₂ X j₁ j₂) (p : ℝ × N.carrier)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p.2))
    (hb : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      N.orientation.toFun p.2) :
    ∃ c : Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) (bicollar W₁ W₂ j₁ j₂ p)),
      (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        X.orientation.toFun (bicollar W₁ W₂ j₁ j₂ p) ∧
      c 0 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) (bicollar W₁ W₂ j₁ j₂) p ((0 : ℝ), b 0) ∧
      c 1 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) (bicollar W₁ W₂ j₁ j₂) p ((0 : ℝ), b 1) ∧
      c 2 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) (bicollar W₁ W₂ j₁ j₂) p
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨A, hA, hAo⟩ := preserves_bicollar h p
  let b₁ : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let b₂ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    b.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hE : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3 := by simp
  let P : Basis (Fin 3) ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    ((b₁.prod b₂).reindex (_root_.Orientation.finSumFinrankEquiv ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).reindex
      (finCongr hE)
  let c₀ : Basis (Fin 3) ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) := P.reindex (finRotate 3).symm
  have hc₀ : ∀ i, c₀ i = P (finRotate 3 i) := fun i => by simp [c₀]
  have hP : (P.reindex (finCongr hE.symm)).orientation =
      (upwardLine.prod N.orientation).toFun p := by
    have e : P.reindex (finCongr hE.symm) =
        (b₁.prod b₂).reindex (_root_.Orientation.finSumFinrankEquiv ℝ ℝ (EuclideanSpace ℝ (Fin 2))) := by
      ext i <;> simp [P]
    rw [e, ← _root_.Orientation.prod_basis_orientation]
    exact congrArg (_root_.Orientation.prod _) hb
  have hc₀P : (c₀.reindex (finCongr hE.symm)).orientation =
      (upwardLine.prod N.orientation).toFun p := by
    rw [← hP, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
    have e : (c₀.reindex (finCongr hE.symm)) ∘ (finCongr hE.symm) = P ∘ finRotate 3 :=
      funext fun i => by simp [hc₀]
    rw [e, AlternatingMap.map_perm, Basis.det_self, sign_finRotate]
    norm_num
  let c : Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) (bicollar W₁ W₂ j₁ j₂ p)) :=
    (c₀ : Basis (Fin 3) ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p)).map A
  refine ⟨c, ?_, ?_⟩
  · rw [← hAo, ← hc₀P]
    refine ((reindex_map_orientation_eq_iff hE finrank_euclideanSpace_fin A.finrank_eq
      (c₀ : Basis (Fin 3) ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p)) c A).2 ?_).symm
    exact lt_of_lt_of_eq one_pos ((Basis.det_self c).symm.trans
      (congrArg c.det (funext fun i => Basis.map_apply _ _ _)))
  · let e := _root_.Orientation.finSumFinrankEquiv ℝ ℝ (EuclideanSpace ℝ (Fin 2))
    have he₀ : e.symm (Fin.cast hE.symm 0) = Sum.inl (Fin.cast (finrank_self ℝ).symm 0) :=
      (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [e, _root_.Orientation.finSumFinrankEquiv]))
    have he : ∀ i : Fin 2, e.symm (Fin.cast hE.symm i.succ) =
        Sum.inr (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm i) := fun i =>
      (Equiv.symm_apply_eq _).2 (Fin.ext (by
        simp [e, _root_.Orientation.finSumFinrankEquiv]; omega))
    have hP0 : P 0 = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) := by
      simp only [P, Basis.reindex_apply, finCongr_symm, finCongr_apply]
      rw [show _ = Sum.inl _ from he₀]
      simp [b₁]
    have hPs : ∀ i : Fin 2, P i.succ = ((0 : ℝ), b i) := fun i => by
      simp only [P, Basis.reindex_apply, finCongr_symm, finCongr_apply]
      rw [show _ = Sum.inr _ from he i]
      exact Prod.ext (Basis.prod_apply_inr_fst b₁ b₂ _)
        ((Basis.prod_apply_inr_snd b₁ b₂ _).trans
          ((Basis.reindex_apply b _ _).trans (congrArg b (Fin.ext rfl))))
    have hP1 : P 1 = ((0 : ℝ), b 0) := hPs 0
    have hP2 : P 2 = ((0 : ℝ), b 1) := hPs 1
    refine ⟨?_, ?_, ?_⟩ <;>
    · refine (hA _).trans (congrArg _ ((hc₀ _).trans ?_))
      first | exact hP1 | exact hP2 | exact hP0

end FusionFieldTheory
