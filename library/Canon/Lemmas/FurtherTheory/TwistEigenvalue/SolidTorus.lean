/-
The solid tori of the Clifford torus as bordisms.
-/
import Canon.Lemmas.Bordism.CutBoth
import Canon.Lemmas.CGP.UnitBall.Halves
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.WRT.CliffordVectors

/-!
# Solid tori in the 3-sphere as bordisms

The Clifford torus cuts the 3-sphere into two solid tori.  They are bordisms from and to the empty
surface, with any surface as boundary that is identified with the Clifford torus, and the two-sided
collar of `WRT.Clifford` gives the collars of this boundary.

## Main results

* `FurtherTheory.TwistEigenvalue.preserves_neg_bicollar`: the collar of the Clifford torus reverses
  the orientation of the 3-sphere.
* `FurtherTheory.TwistEigenvalue.exists_solidTorus`: the two solid tori, glued to the 3-sphere.
-/

open scoped Manifold ContDiff Topology
open Module BordismB Set Metric Function WRT WRT.Clifford

noncomputable section

namespace FurtherTheory.TwistEigenvalue

/-- A continuous height on the 3-sphere which near the Clifford torus is the height of its
two-sided collar. -/
theorem exists_height :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ, Continuous g ∧
      (∀ p t, |t| < 1 / 2 → g (bicollar (p, t)) = t) ∧
      (∀ x, |g x| < 1 / 2 → ∃ p, bicollar (p, g x) = x) ∧ ∀ x, g x ≤ 0 ↔ x ∉ upper := by
  let h : ℝ → ℝ := OpenPartialHomeomorph.univUnitBall.symm
  let c : ℝ → ℝ := fun u => max (-1 / 2) (min (2 * u - 1) (1 / 2))
  have hc : ∀ u, |c u| ≤ 1 / 2 := fun u =>
    abs_le.2 ⟨le_max_of_le_left (by norm_num), max_le (by norm_num) (min_le_right _ _)⟩
  have hw : ∀ t, OpenPartialHomeomorph.univUnitBall t = 2 * weight t - 1 := fun t => by
    rw [OpenPartialHomeomorph.univUnitBall_apply, weight, Real.norm_eq_abs, sq_abs, smul_eq_mul]
    ring
  have hhw : ∀ t, h (2 * weight t - 1) = t := fun t => by
    rw [← hw]
    exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ t)
  have hwh : ∀ u, |u| ≤ 1 / 2 → 2 * weight (h u) - 1 = u := fun u hu => by
    rw [← hw]
    exact OpenPartialHomeomorph.univUnitBall.right_inv
      (mem_ball_zero_iff.2 (by rw [Real.norm_eq_abs]; linarith))
  have hle : ∀ t, |2 * weight t - 1| ≤ |t| := fun t => by
    have h1 : 1 ≤ √(1 + t ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
    rw [show 2 * weight t - 1 = t / √(1 + t ^ 2) by rw [weight]; ring, abs_div,
      abs_of_pos (sqrt_one_add_sq_pos t)]
    exact div_le_self (abs_nonneg t) h1
  let n : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun x => normSq₂ x.1
  have hn : Continuous n := contDiff_normSq₂.continuous.comp continuous_subtype_val
  -- the height of a point in the middle
  have hmid : ∀ x, |h (c (n x))| < 1 / 2 → weight (h (c (n x))) = n x := fun x hx => by
    have h1 := hwh _ (hc (n x))
    have h2 : |c (n x)| < 1 / 2 := by
      rw [← h1]
      exact (hle _).trans_lt hx
    have h3 : c (n x) = 2 * n x - 1 := by
      rw [abs_lt] at h2
      have h4 : max (-1 / 2) (min (2 * n x - 1) (1 / 2)) < 1 / 2 := h2.2
      have h5 : -(1 / 2) < max (-1 / 2) (min (2 * n x - 1) (1 / 2)) := h2.1
      show max (-1 / 2) (min (2 * n x - 1) (1 / 2)) = 2 * n x - 1
      rcases lt_max_iff.1 h5 with h | h
      · norm_num at h
      · rw [max_eq_right (by linarith)]
        rcases min_lt_iff.1 ((le_max_right _ _).trans_lt h4) with h' | h'
        · exact min_eq_left h'.le
        · exact absurd h' (lt_irrefl _)
    linarith
  refine ⟨fun x => h (c (n x)), ?_, fun p t ht => ?_, fun x hx => ?_, fun x => ?_⟩
  · have hcc : Continuous c := by fun_prop
    refine OpenPartialHomeomorph.univUnitBall.symm.continuousOn.comp_continuous (hcc.comp hn)
      fun x => mem_ball_zero_iff.2 ?_
    rw [Real.norm_eq_abs]
    exact (hc _).trans_lt (by norm_num)
  · have h1 : |2 * weight t - 1| ≤ 1 / 2 := (hle t).trans ht.le
    have h2 : c (weight t) = 2 * weight t - 1 := by
      rw [abs_le] at h1
      show max _ (min _ _) = _
      rw [min_eq_left h1.2, max_eq_right (by linarith [h1.1])]
    show h (c (normSq₂ (bicollar (p, t)).1)) = t
    rw [normSq₂_bicollar, h2, hhw]
  · have h1 := hmid x hx
    obtain ⟨q, rfl⟩ : x ∈ range bicollar := by
      rw [range_bicollar]
      have h2 := normSq_add x
      have h3 : normSq₂ x.1 = weight _ := h1.symm
      exact ⟨(normSq₁_pos_iff _).1 (by linarith [weight_lt_one (h (c (n x)))]),
        (normSq₂_pos_iff _).1 (h3 ▸ weight_pos _)⟩
    refine ⟨q.1, ?_⟩
    have h2 : h (c (n (bicollar q))) = q.2 := strictMono_weight.injective
      (h1.trans (normSq₂_bicollar q))
    exact congrArg bicollar (Prod.ext rfl h2)
  · rw [mem_upper_iff, not_lt]
    have h1 := hwh _ (hc (n x))
    have h2 : h (c (n x)) ≤ 0 ↔ c (n x) ≤ 0 := by
      rw [← not_lt, ← half_lt_weight_iff, not_lt]
      constructor <;> intro h3 <;> linarith
    have h3 : c (n x) ≤ 0 ↔ n x ≤ 1 / 2 := by
      show max (-1 / 2) (min (2 * n x - 1) (1 / 2)) ≤ 0 ↔ _
      rw [max_le_iff, min_le_iff]
      constructor
      · rintro ⟨-, h | h⟩
        · linarith
        · norm_num at h
      · exact fun h => ⟨by norm_num, Or.inl (by linarith)⟩
    exact h2.trans h3

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

private theorem hasDerivAt_mul_self {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun s => s * g s) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field]
  field_simp [show s ≠ 0 from hs]
  ring

private theorem fderiv_coverFun {i : Fin 4} {j : Fin 3} {c : ℝ}
    (h : HasDerivAt (fun s : ℝ => coverFun (EuclideanSpace.single j s) i) c 0) :
    fderiv ℝ coverFun 0 (EuclideanSpace.single j 1) i = c := by
  have hl : HasDerivAt (fun s : ℝ => (EuclideanSpace.single j s : EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace.single j 1) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 3))
    rw [one_smul] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    ext k
    simp
  have hd : HasFDerivAt coverFun (fderiv ℝ coverFun 0)
      (EuclideanSpace.single j 0 : EuclideanSpace ℝ (Fin 3)) := by
    rw [show (EuclideanSpace.single j 0 : EuclideanSpace ℝ (Fin 3)) = 0 by simp]
    exact (contDiff_coverFun.differentiable (by simp) 0).hasFDerivAt
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0
    (hd.comp_hasDerivAt 0 hl)).unique h

/-- **The sign of the Clifford torus.**  The two-sided collar of the Clifford torus, the torus
before the height, reverses the orientation of the 3-sphere as the boundary of the unit ball. -/
theorem preserves_neg_bicollar :
    (Skein.thickenedOrientation Surface.torusOrientation).Preserves (-Manifold.sphereOrientation 3)
      Clifford.bicollar := by
  obtain ⟨oN, hB⟩ := exists_preserves_bicollar Surface.torusOrientation
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
        zero_le_one).isPreconnected
  rcases Manifold.Orientation.eq_or_eq_neg oN (Manifold.sphereOrientation 3) with rfl | rfl
  · exfalso
    have h := preserves_cover ((Manifold.sphereOrientation 3).restrictOpens_preserves _) hB 0
    have hval : ContMDiff (𝓡 3) (𝓡 3) ∞
        (Subtype.val : lower → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := contMDiff_subtype_val
    have h' := (((Manifold.sphereOrientation 3).restrictOpens_preserves lower (cover 0)).comp h
      (hval.mdifferentiableAt (by simp)) (contMDiff_cover.mdifferentiableAt (by simp)))
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
    have hb : b.orientation = (Manifold.Orientation.euclidean 3).toFun 0 :=
      Basis.orientation_reindex _ _
    rw [Manifold.Orientation.preservesAt_sphere_iff_det_pos (n := 3) (by simp)
      ((hval.comp contMDiff_cover).mdifferentiableAt (by simp)) b hb] at h'
    have hbj : ∀ j : Fin 3, b (Fin.cast (by simp) j) = EuclideanSpace.single j 1 := fun j => by
      simp [b]
    let v : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
      Fin.cons (coverFun 0) fun j : Fin 3 => fderiv ℝ coverFun 0 (EuclideanSpace.single j 1)
    have hv : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det v := by
      refine lt_of_lt_of_eq h' (congrArg _ (funext fun j => ?_))
      refine Fin.cases rfl (fun j => ?_) j
      exact (DFunLike.congr_fun (mfderiv_eq_fderiv (f := coverFun) (x := 0)) _).trans
        (congrArg (fderiv ℝ coverFun 0) (hbj j))
    have hM : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix v =
        !![1, v 1 0, v 2 0, v 3 0; 0, 1, 0, 0; 0, 0, 1 / 2, 0; 0, 0, 0, -(1 / 2)] := by
      have h0 : coverFun 0 = EuclideanSpace.single 0 1 := by
        ext i
        fin_cases i <;> simp [coverFun, coverScale]
      let g : ℝ → ℝ := fun s => (√(2 * √(1 + s ^ 2) * (√(1 + s ^ 2) + 1)))⁻¹
      have hg : HasDerivAt (fun s => s * g s) (1 / 2) 0 := by
        have hc : ContinuousAt g 0 := ContinuousAt.inv₀ (by fun_prop) (by simp)
        have h0 : g 0 = 1 / 2 := by
          simp only [g]
          rw [show (2 * √(1 + (0 : ℝ) ^ 2) * (√(1 + (0 : ℝ) ^ 2) + 1)) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
          norm_num
        exact h0 ▸ hasDerivAt_mul_self hc
      have hz : ∀ {i : Fin 4} {j : Fin 3} (f : ℝ → ℝ) (c : ℝ)
          (_ : ∀ s, coverFun (EuclideanSpace.single j s) i = f s) (_ : HasDerivAt f c 0),
          v j.succ i = c := fun f c h h' =>
        fderiv_coverFun (h'.congr_of_eventuallyEq (Filter.Eventually.of_forall h))
      ext i j
      rw [Basis.toMatrix_apply]
      show v j i = _
      refine Fin.cases ?_ (fun j => ?_) j
      · show coverFun 0 i = _
        rw [h0]
        fin_cases i <;> simp
      · fin_cases i
        · fin_cases j <;> rfl
        · fin_cases j
          · exact hz Real.sin 1 (fun s => by simp [coverFun, coverScale])
              (by simpa using Real.hasDerivAt_sin 0)
          · exact hz (fun _ => 0) 0 (fun s => by simp [coverFun, coverScale])
              (hasDerivAt_const _ _)
          · exact hz (fun _ => 0) 0 (fun s => by simp [coverFun, coverScale])
              (hasDerivAt_const _ _)
        · fin_cases j
          · exact hz (fun _ => 0) 0 (fun s => by simp [coverFun, coverScale])
              (hasDerivAt_const _ _)
          · exact hz _ _ (fun s => by simp [coverFun, coverScale, g, div_eq_mul_inv]) hg
          · exact hz (fun _ => 0) 0 (fun s => by simp [coverFun, coverScale])
              (hasDerivAt_const _ _)
        · fin_cases j
          · exact hz (fun _ => 0) 0 (fun s => by simp [coverFun, coverScale])
              (hasDerivAt_const _ _)
          · exact hz (fun _ => 0) 0 (fun s => by simp [coverFun, coverScale])
              (hasDerivAt_const _ _)
          · exact hz _ _ (fun s => by simp [coverFun, coverScale, g, div_eq_mul_inv]) hg.neg
    rw [Basis.det_apply, hM] at hv
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ] at hv
    norm_num at hv
  · exact hB

/-- **The solid tori of the Clifford torus as bordisms.**  If `e` carries a surface to the Clifford
torus, reversing orientation, the solid torus below the Clifford torus is a bordism from the empty
surface to this surface, its collar is the collar of the Clifford torus, and the 3-sphere is its
gluing with another bordism. -/
theorem exists_solidTorus {T : ClosedOrientedManifold 2}
    (e : T.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ Circle × Circle)
    (he : T.orientation.Preserves (-Surface.torusOrientation) e) :
    ∃ (H : BordismB (ClosedOrientedManifold.empty 2) T)
      (N : BordismB T (ClosedOrientedManifold.empty 2))
      (j₁ : H.carrier → (BordismB.sphere 2).carrier) (j₂ : N.carrier → (BordismB.sphere 2).carrier),
      BordismB.IsGluing H N (BordismB.sphere 2) j₁ j₂ ∧
      range j₁ = CGP.UnitBall.s3Diffeo ''
        (upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × T.carrier, q.1.1 0 < ε →
        j₁ (H.outCollar q) = CGP.UnitBall.s3Diffeo (Clifford.bicollar (e q.2, -(q.1.1 0))) := by
  let J := CGP.UnitBall.s3Diffeo
  have hJ : (Manifold.sphereOrientation 3).Preserves (BordismB.sphere 2).orientation J :=
    Manifold.ModelChange.preserves_equiv _ _ _
  obtain ⟨g, hg, hgb, hbg, hgu⟩ := exists_height
  let σ : ℝ × T.carrier → (Circle × Circle) × ℝ := Prod.map e id ∘ Prod.swap
  let β : ℝ × T.carrier → (BordismB.sphere 2).carrier := J ∘ Clifford.bicollar ∘ σ
  have hσ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ σ :=
    ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ T.carrier ∞).trans
      (e.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞))).isLocalDiffeomorph
  have hσo : (Manifold.lineOrientation.prod T.orientation).Preserves
      (-Skein.thickenedOrientation Surface.torusOrientation) σ := fun p => by
    rw [Skein.thickenedOrientation, ← Manifold.Orientation.neg_prod]
    exact (Skein.preserves_prodMap_id_of_contMDiff e.contMDiff he p.swap).comp
      (Manifold.Orientation.preserves_prod_swap_of_even Manifold.lineOrientation T.orientation
        (by simp) p)
      ((Skein.contMDiff_prodMap_id e.contMDiff).mdifferentiableAt (by simp))
      (((contMDiff_snd (n := ∞)).prodMk contMDiff_fst).mdifferentiableAt (by simp))
  have hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β := fun p =>
    ((hσ p).comp _ _ (isLocalDiffeomorph_bicollar (σ p))).comp _ _ (J.isLocalDiffeomorph _)
  have hβi : Injective β := J.injective.comp (injective_bicollar.comp
    ((e.injective.prodMap injective_id).comp Prod.swap_injective))
  have hβo : (Manifold.lineOrientation.prod T.orientation).Preserves
      (BordismB.sphere 2).orientation β := fun p => by
    have h := Manifold.Orientation.preservesAt_neg_left_iff.2 (preserves_neg_bicollar (σ p))
    exact (hJ _).comp (h.comp (hσo p) (contMDiff_bicollar.mdifferentiableAt (by simp))
        ((hσ p).mdifferentiableAt (by simp))) (J.contMDiff.mdifferentiableAt (by simp))
      (((isLocalDiffeomorph_bicollar (σ p)).mdifferentiableAt (by simp)).comp p
        ((hσ p).mdifferentiableAt (by simp)))
  obtain ⟨H, N, j₁, j₂, hG, -, -, hr, -, hc, -⟩ := exists_isGluing_both_of_bicollar
    (BordismB.sphere 2) β (g ∘ J.symm) (δ := 1 / 2) (by norm_num) (hg.comp J.symm.continuous)
    (fun p _ => hβ p) hβi.injOn (fun p _ => hβo p)
    (fun p hp => by
      show g (J.symm (J (Clifford.bicollar (e p.2, p.1)))) = p.1
      rw [J.symm_apply_apply, hgb _ _ hp])
    (fun x hx => by
      obtain ⟨q, hq⟩ := hbg _ hx
      refine ⟨(g (J.symm x), e.symm q), hx, ?_⟩
      show J (Clifford.bicollar (e (e.symm q), g (J.symm x))) = x
      rw [e.apply_symm_apply, hq, J.apply_symm_apply])
    ⟨1, one_pos, fun p => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) p.2⟩
    ⟨1, one_pos, fun p => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) p.2⟩
  refine ⟨H, N, j₁, j₂, hG, hr.trans (Set.ext fun x => ?_), hc⟩
  constructor
  · exact fun hx => ⟨J.symm x, (hgu _).1 hx, J.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    exact (hgu _).2 (by rwa [J.symm_apply_apply])

end FurtherTheory.TwistEigenvalue
