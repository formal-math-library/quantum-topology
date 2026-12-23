/-
Flat strips and annuli of variable length.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.CollarPieces
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.CompositeOfPieces
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.RadialContraction
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.HalfTurn
import Canon.Lemmas.StatementNotions.OpenModuli.HalfPlaneDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.AnnulusCohomology
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Finiteness
import Canon.Lemmas.Topology.HomotopyEquivPathConnected

/-!
# Flat strips and annuli

A flat strip or annulus is a part `1 < |z| < 8 l` of the half-plane or the plane whose incoming
collar is its inner part and whose outgoing collar is its outer part.  The length `l ≥ 1` can vary
in a family, so that the thinnest strips and annuli, with `l = 1`, are joined to longer ones.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_flat`
-/

open Set Filter Topology Function Manifold TopologicalSpace StatementNotions.OpenModuli
open ChainFactorization
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {c o : ℕ} (k : Fin c ⊕ Fin o)

instance : PreconnectedSpace (collar k) := by
  rcases k with k | k
  · have : PathConnectedSpace ↥({0}ᶜ : Set ℂ) := isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_compl_singleton_of_one_lt_rank (by simp) 0)
    have := ((collarAnnulus (o := o) k).toHomotopyEquiv.trans annulusEquiv).pathConnectedSpace
    infer_instance
  · exact inferInstanceAs (PreconnectedSpace halfAnnulus)

variable {n : ℕ} {q : ExtendedSimplex n → ℝ}

/-- A strip or annulus whose length `1 + q²` varies. -/
theorem exists_flatPiece (hq : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ q) :
    ∃ (I : ExtendedSimplex n → ∀ x : collar k, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)
      (f g : ExtendedSimplex n → collar k → collar k), IsComplexFamily I ∧
      IsCollar I f {z | collarRadius k z < 2} ∧ IsCollar I g {z | 4 < collarRadius k z} ∧
      (∀ b (z : collar k), collarRadius k z < 2 → f b z = z) ∧
      (∀ b (z : collar k), 4 < collarRadius k z → g b z = z) ∧
      (∀ b z, ∃ t : ℝ, 0 < t ∧ z.1.1 - collarCentre k = t • ((f b z).1.1 - collarCentre k)) ∧
      (∀ b z, ∃ t : ℝ, 0 < t ∧ z.1.1 - collarCentre k = t • ((g b z).1.1 - collarCentre k)) ∧
      (∀ b z w, f b z = g b w ↔
        z.1.1 - collarCentre k = (1 + q b ^ 2) • (w.1.1 - collarCentre k)) ∧
      ∀ b, q b = 0 → ∀ z, f b z = z := by
  have hl : ∀ b, 0 < 1 + q b ^ 2 := fun b => by positivity
  have hsm : ∀ a c : ℝ, ContDiff ℝ ∞ fun r => Real.smoothTransition ((r - a) / c) := fun a c =>
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hmono : ∀ a c : ℝ, 0 < c → Monotone fun r => Real.smoothTransition ((r - a) / c) :=
    fun a c hc r r' h => Real.smoothTransition.monotone (by gcongr)
  obtain ⟨G, hG, hGs, hG'⟩ := exists_contraction k (hsm 2 2) (hmono 2 2 two_pos) two_pos
    (fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith))
    (fun r hr => Real.smoothTransition.one_of_one_le (by linarith)) hq
  obtain ⟨M, hM, -, hM'⟩ := exists_contraction k (hsm 8 1) (hmono 8 1 one_pos) (a := 8)
    (by norm_num) (fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith))
    (fun r hr => Real.smoothTransition.one_of_one_le (by linarith)) hq
  have hG2 : ∀ b x, collarRadius k x ≤ 2 → (1 + q b ^ 2) • ((G b x).1 - collarCentre k) =
      x.1 - collarCentre k := fun b x hx => by
    rw [hG', Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero, one_smul]
  have hG4 : ∀ b x, 4 ≤ collarRadius k x → (1 + q b ^ 2) • ((G b x).1 - collarCentre k) =
      (1 + q b ^ 2) • (x.1 - collarCentre k) := fun b x hx => by
    rw [hG', Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hM8 : ∀ b x, collarRadius k x ≤ 8 → (1 + q b ^ 2) • ((M b x).1 - collarCentre k) =
      x.1 - collarCentre k := fun b x hx => by
    rw [hM', Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero, one_smul]
  have hext : ∀ b (x y : EuclideanHalfSpace 2), (1 + q b ^ 2) • (x.1 - collarCentre k) =
      (1 + q b ^ 2) • (y.1 - collarCentre k) → x = y := fun b x y h =>
    Subtype.ext (sub_left_injective (smul_right_injective _ (hl b).ne' h))
  have hv : IsEmbeddingFamily fun _ : ExtendedSimplex n =>
      (Subtype.val : collar k → EuclideanHalfSpace 2) :=
    .const n (isLocalDiffeomorph_subtype_val (collar k)) Subtype.val_injective
  have hψ := hG.comp hv
  obtain ⟨I, hI, hIψ⟩ := IsComplexFamily.exists_pullback hψ
    (isComplexFamily_planeI n (M := EuclideanHalfSpace 2) fun _ _ => rfl)
  have hσ : ∀ b r, 0 < 1 + q b ^ 2 * Real.smoothTransition r := fun b r => by
    have := Real.smoothTransition.nonneg r
    positivity
  have hn : ∀ {r s : ℝ} {x y : EuclideanHalfSpace 2}, 0 < r → 0 < s →
      r • (x.1 - collarCentre k) = s • (y.1 - collarCentre k) →
      r * collarRadius k x = s * collarRadius k y := fun {r s x y} hr hs h => by
    rw [collarRadius_eq, collarRadius_eq, ← Real.norm_of_nonneg hr.le, ← norm_smul, h, norm_smul,
      Real.norm_of_nonneg hs.le]
  have hrange : ∀ b y, 1 < (1 + q b ^ 2) * collarRadius k y → collarRadius k y < 8 →
      y ∈ range (G b ∘ (Subtype.val : collar k → EuclideanHalfSpace 2)) := fun b y h1 h8 => by
    obtain ⟨x, rfl⟩ := hGs b y
    refine ⟨⟨x, ?_, ?_⟩, rfl⟩ <;> by_contra! hx
    · rw [hn (hl b) one_pos ((hG2 b x (hx.trans one_le_two)).trans (one_smul _ _).symm),
        one_mul] at h1
      exact hx.not_gt h1
    · have h := hn (hl b) (hl b) (hG4 b x (le_trans (by norm_num) hx))
      exact (hx.trans_eq (mul_left_cancel₀ (hl b).ne' h).symm).not_gt h8
  obtain ⟨f, hf, hf'⟩ := hψ.exists_lift (hM.comp hv) fun b z => by
    have h := hn (hl b) one_pos ((hM8 b z.1 z.2.2.le).trans (one_smul _ _).symm)
    rw [one_mul] at h
    have h0 : 0 ≤ collarRadius k (M b z.1) := (norm_nonneg _).trans_eq (collarRadius_eq k _).symm
    exact hrange b _ (z.2.1.trans_eq h.symm) ((le_mul_of_one_le_left h0
      (le_add_of_nonneg_right (sq_nonneg _))).trans_lt (h.trans_lt z.2.2))
  obtain ⟨g, hg, hg'⟩ := hψ.exists_lift hv fun b z => hrange b _
    (z.2.1.trans_le (le_mul_of_one_le_left (zero_le_one.trans z.2.1.le)
      (le_add_of_nonneg_right (sq_nonneg _)))) z.2.2
  replace hf' : ∀ b z, G b (f b z).1 = M b z.1 := hf'
  replace hg' : ∀ b z, G b (g b z).1 = z.1 := hg'
  have hinj : ∀ b (x y : collar k), G b x.1 = G b y.1 → x = y := fun b x y h => hψ.injective b h
  have hcol : ∀ {N : ExtendedSimplex n → EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
      {C : ExtendedSimplex n → collar k → collar k} {E : Set (collar k)}
      (t : ExtendedSimplex n → ℝ), IsEmbeddingFamily C → IsEmbeddingFamily N →
      (∀ b z, G b (C b z).1 = N b z.1) →
      (∀ b x, collarRadius k x ≤ 8 → (N b x).1 = collarCentre k + t b • (x.1 - collarCentre k)) →
      (∀ b, ∀ z ∈ E, C b z = z) → IsCollar I C E := by
    intro N C E t hC hN h ht hE
    refine ⟨hC, fun b z v => ?_, fun b b' z hz => by rw [hE b z hz, hE b' z hz]⟩
    have h1 := mfderiv_comp z (hψ.mdifferentiableAt b (C b z)) (hC.mdifferentiableAt b z)
    have h2 : ∀ v : Plane, (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G b ∘ Subtype.val) (C b z)
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (C b) z v) : Plane) = t b • v := fun v => by
      have h3 : HasDerivAt (fun w => toComplex (collarCentre k) + (t b : ℂ) *
          (w - toComplex (collarCentre k))) (t b * 1) (toComplex z.1.1) :=
        (((hasDerivAt_id _).sub_const _).const_mul _).const_add _
      have h4 := hasMFDerivAt_of_hasDerivAt (f := N b) h3 <| by
        filter_upwards [(collar k).isOpen.mem_nhds z.2] with y hy
        rw [ht b y hy.2.le, map_add, map_smul, map_sub, Complex.real_smul]
      rw [show (G b ∘ Subtype.val) ∘ C b = N b ∘ Subtype.val from funext (h b),
        mfderiv_comp z (hN.mdifferentiableAt b z.1) (hv.mdifferentiableAt b z), h4.mfderiv,
        mfderiv_opens_subtype_val] at h1
      refine (DFunLike.congr_fun h1 v).symm.trans (toComplex.injective ?_)
      show toComplex (toComplex.symm ((t b * 1 : ℂ) * toComplex v)) = toComplex (t b • v)
      rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, mul_one, Complex.real_smul]
    refine ((hψ.isLocalDiffeomorph_apply b (C b z)).mfderivToContinuousLinearEquiv
      (by simp)).injective ?_
    exact (h2 _).trans ((map_smul planeI (t b) v).symm.trans
      ((congrArg planeI (h2 v)).symm.trans (hIψ b _ _).symm))
  have hf2 : ∀ b (z : collar k), collarRadius k z < 2 → f b z = z := fun b z hz =>
    hinj b _ _ ((hf' b z).trans (hext b _ _ ((hM8 b z.1 z.2.2.le).trans (hG2 b z.1 hz.le).symm)))
  have hg4 : ∀ b (z : collar k), 4 < collarRadius k z → g b z = z := fun b z hz =>
    hinj b _ _ ((hg' b z).trans (hext b _ _ (hG4 b z.1 hz.le).symm))
  refine ⟨I, f, g, hI, hcol (fun b => (1 + q b ^ 2)⁻¹) hf hM hf' (fun b x hx => ?_) hf2,
    hcol (fun _ => 1) hg (.refl _) hg' (fun b x _ => ?_) hg4, hf2, hg4,
    fun b z => ⟨_, hσ b ((collarRadius k (f b z) - 2) / 2), ?_⟩,
    fun b z => ⟨_, mul_pos (inv_pos.2 (hl b)) (hσ b ((collarRadius k (g b z) - 2) / 2)), ?_⟩,
    fun b z w => ?_, fun b hb z => ?_⟩
  · rw [← hM8 b x hx, inv_smul_smul₀ (hl b).ne', add_sub_cancel]
  · rw [one_smul, add_sub_cancel]
  · rw [← hG', hf', hM8 b z.1 z.2.2.le]
  · rw [mul_smul, ← hG', hg', inv_smul_smul₀ (hl b).ne']
  · rw [← hM8 b z.1 z.2.2.le, ← hf', ← hg' b w]
    exact ⟨fun h => by rw [h], fun h => hinj b _ _ (hext b _ _ h)⟩
  · refine hinj b _ _ ((hf' b z).trans (hext b _ _ ((hM8 b z.1 z.2.2.le).trans ?_)))
    rw [hG', hb]
    simp

variable {L : Type u}

/-- **Flat strips and annuli** of variable length `1 + q²`. -/
theorem exists_flat (α : OpenClosedBoundary L) (hq : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ q) :
    ∃ X : OpenClosedFamily α α n,
      (∀ k k' b z w, X.incoming k b z = X.outgoing k' b w ↔ k = k' ∧
        z.1.1 - collarCentre k = (1 + q b ^ 2) • (w.1.1 - collarCentre k')) ∧
      ∀ b, q b = 0 → ∀ x, ∃ k, x ∈ range (X.incoming k b) := by
  choose I f g hI hf hg hf2 hg4 hfr hgr hfg h0 using
    fun k : Fin α.numClosed ⊕ Fin α.numOpen => exists_flatPiece k hq
  have hbd : ((𝓡∂ 2).boundary halfAnnulus).Nonempty := by
    have h : ‖(!₂[0, 3] : Plane)‖ = 3 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    exact ⟨⟨⟨!₂[0, 3], le_rfl⟩, by rw [h]; norm_num, by rw [h]; norm_num⟩,
      mem_boundary_halfAnnulus.2 rfl⟩
  let l : ∀ k : Fin α.numClosed ⊕ Fin α.numOpen, (𝓡∂ 2).boundary (collar k) → L
    | .inl k, x => (isEmpty_boundary_collar k).elim x
    | .inr k, x => if x.1.1.1 1 < 0 then α.src k else α.tgt k
  have hl : ∀ k, IsLocallyConstant (l k) := by
    rintro (k | k)
    · have : IsEmpty ((𝓡∂ 2).boundary (collar (.inl k : Fin α.numClosed ⊕ Fin α.numOpen))) :=
        isEmpty_boundary_collar k
      exact .of_discrete _
    · exact isLocallyConstant_side _ _
  have hlh : ∀ (k : Fin α.numOpen) (z w : collar (.inr k : Fin α.numClosed ⊕ Fin α.numOpen)) hw,
      (∃ t : ℝ, 0 < t ∧ z.1.1 - 0 = t • (w.1.1 - 0)) →
        l (.inr k) ⟨w, hw⟩ = if z.1.1 1 < 0 then α.src k else α.tgt k := by
    rintro k z w hw ⟨t, ht, h⟩
    have h1 : z.1.1 1 = t * w.1.1 1 := by simpa using congrArg (fun v : Plane => v 1) h
    refine if_congr ?_ rfl rfl
    rw [h1]
    exact ⟨mul_neg_of_pos_of_neg ht, fun h => by_contra fun h' =>
      (mul_nonneg ht.le (not_lt.1 h')).not_gt h⟩
  have hr : ∀ k : Fin α.numClosed ⊕ Fin α.numOpen,
      Continuous fun z : collar k => collarRadius k z :=
    fun k => (continuous_collarRadius k).comp continuous_subtype_val
  have h1 : ∀ (k : Fin α.numClosed ⊕ Fin α.numOpen) b,
      Tendsto (f k b) (comap (fun z => collarRadius k z) (𝓝[>] 1)) (cocompact (collar k)) :=
    fun k b => (HalfDiscs.tendsto_cocompact_of_comp (f := id) (Ioi 1) (hr k) (fun x => x.2.1.ne')
      fun _ => rfl).congr' <| by
        filter_upwards [preimage_mem_comap (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_lt_two))]
          with z hz
        exact (hf2 k b z hz).symm
  have h8 : ∀ (k : Fin α.numClosed ⊕ Fin α.numOpen) b,
      Tendsto (g k b) (comap (fun z => collarRadius k z) (𝓝[<] 8)) (cocompact (collar k)) :=
    fun k b => (HalfDiscs.tendsto_cocompact_of_comp (f := id) (Iio 8) (hr k) (fun x => x.2.2.ne)
      fun _ => rfl).congr' <| by
        filter_upwards [preimage_mem_comap (mem_nhdsWithin_of_mem_nhds
          (Ioi_mem_nhds (by norm_num : (4 : ℝ) < 8)))] with z hz
        exact (hg4 k b z hz).symm
  have hK : ∀ (k : Fin α.numClosed ⊕ Fin α.numOpen) b, IsCompact
      (f k b '' {z | collarRadius k z < 2} ∪ g k b '' {z | 4 < collarRadius k z})ᶜ := fun k b => by
    convert isCompact_collarRadius_mem_Icc k one_lt_two (by norm_num : (4 : ℝ) < 8) using 1
    rw [image_congr (s := {z : collar k | collarRadius k z < 2}) (hf2 k b),
      image_congr (s := {z : collar k | 4 < collarRadius k z}) (hg4 k b), image_id', image_id']
    ext z
    simp
  have hle : ∀ (k : Fin α.numClosed ⊕ Fin α.numOpen) b z w, f k b z = g k b w →
      collarRadius k w ≤ collarRadius k z := fun k b z w h => by
    rw [collarRadius_eq, collarRadius_eq, (hfg k b z w).1 h, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨X, a, -, ha, ha', -, hin, hout⟩ := exists_of_pieces (β := α) (Equiv.refl _)
    (U := fun k => collar k) (fun _ => hbd) hI hf hg h1 h8 hle hK hl
    (fun k b z ⟨x, hx⟩ h => by
      obtain rfl : x = f (.inr k) b z := h
      exact hlh k z _ hx (hfr (.inr k) b z))
    (fun k b z ⟨x, hx⟩ h => by
      obtain rfl : x = g (.inr k) b z := h
      exact hlh k z _ hx (hgr (.inr k) b z))
  refine ⟨X, fun k k' b z w => ?_, fun b hb x => ?_⟩
  · rw [hin, hout]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj (ha _ _ _ _ h)
      exact ⟨rfl, (hfg k b z w).1 (eq_of_heq h)⟩
    · rintro ⟨rfl, h⟩
      exact congrArg (a k) ((hfg k b z w).2 h)
  · obtain ⟨k, z, rfl⟩ := ha' x
    exact ⟨k, z, (hin k b z).trans (by rw [h0 k b hb])⟩

end FurtherNotions.OpenClosedModuli

end
