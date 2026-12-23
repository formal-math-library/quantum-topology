/-
Thick pieces of surfaces in an oriented three-manifold.
-/
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherNotions.KirbySlide.Piece
import Canon.Lemmas.FurtherNotions.KirbySlide.TransverseField
import Canon.Lemmas.Skein.BallExistence

/-!
# Thick pieces of surfaces

A piece of the plane embedded in an oriented three-manifold may be thickened: the flow of a
transverse vector field extends the embedding to an embedding of its product with an interval.

## Main definitions and results

* `FurtherNotions.KirbySlide.thick W`: the product of a plane region with the interval `(-1, 1)`.
* `FurtherNotions.KirbySlide.IsPiece.exists_thick`: the extension.
-/

open Set Function Filter Topology Module Bundle TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbySlide

/-- The product of the plane region `W` with the interval `(-1, 1)`. -/
def thick (W : Opens ℂ) : Opens (ℂ × ℝ) where
  carrier := (W : Set ℂ) ×ˢ Ioo (-1) 1
  is_open' := W.isOpen.prod isOpen_Ioo

/-- A point lies in the product exactly if it lies over the plane region at a height of absolute
value less than `1`. -/
theorem mem_thick {W : Opens ℂ} {x : ℂ × ℝ} : x ∈ thick W ↔ x.1 ∈ W ∧ |x.2| < 1 := by
  rw [abs_lt]
  rfl

/-- A larger plane region has a larger product with the interval. -/
theorem thick_mono {W V : Opens ℂ} (h : W ≤ V) : thick W ≤ thick V := fun _ hx => ⟨h hx.1, hx.2⟩

/-- Disjoint plane regions have disjoint products with the interval. -/
theorem disjoint_thick {W V : Opens ℂ} (h : Disjoint (W : Set ℂ) V) :
    Disjoint (thick W : Set (ℂ × ℝ)) (thick V) :=
  disjoint_left.2 fun _ hx hx' => disjoint_left.1 h hx.1 hx'.1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] {p : ℂ → M} {V W : Opens ℂ} {K : Set ℂ} {C : FramedLink I M}

/-- The flow of a transverse vector field extends a piece of the plane to a map of its product with
the line that is an immersion along the piece. -/
theorem exists_thickMap (o : Manifold.Orientation I M) (hE : finrank ℝ E = 3)
    (h : IsPiece p V C) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ P : ℂ × ℝ → M, (∀ z, P (z, 0) = p z) ∧ ContMDiffOn 𝓘(ℝ, ℂ × ℝ) I ∞ P ((V : Set ℂ) ×ˢ univ) ∧
      ∀ z ∈ K, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) I P (z, 0)) := by
  let B : Basis (Fin 3) ℝ E := finBasisOfFinrankEq ℝ E hE
  let u : Orientation ℝ E (Fin (finrank ℝ E)) := (finBasis ℝ E).orientation
  obtain ⟨X, D, hX, hD, hXD, hside⟩ := exists_transverseField o u B V.isOpen h.contMDiffOn
    (fun z hz => h.injective_mfderiv z (hKV hz)) (h.injOn.mono hKV) hK hKV
  obtain ⟨Θ, hΘ, hΘ0, hΘX, -⟩ := Manifold.exists_contMDiff_flow hX hD
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hXD
  let P : ℂ × ℝ → M := fun x => Θ x.2 (p x.1)
  have hP0 : ∀ z, P (z, 0) = p z := fun z => hΘ0 _
  have hPV : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) I ∞ P ((V : Set ℂ) ×ˢ univ) :=
    hΘ.comp_contMDiffOn (contDiff_snd.contMDiff.contMDiffOn.prodMk
      (h.contMDiffOn.comp contDiff_fst.contMDiff.contMDiffOn fun x hx => hx.1))
  refine ⟨P, hP0, hPV, fun z hz => ?_⟩
  let L : ℂ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ × ℝ) I P (z, 0)
  let l : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I p z
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) I P (z, 0) :=
    (hPV.contMDiffAt ((V.isOpen.prod isOpen_univ).mem_nhds ⟨hKV hz, mem_univ _⟩)).mdifferentiableAt
      (by simp)
  have h1 : ∀ a : ℂ, L (a, 0) = l a := fun a => by
    have hj : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) (fun w : ℂ => (w, (0 : ℝ))) z
        (ContinuousLinearMap.inl ℝ ℂ ℝ) := (hasFDerivAt_prodMk_left z (0 : ℝ)).hasMFDerivAt
    have h' : ∀ f : ℂ → M, P ∘ (fun w : ℂ => (w, (0 : ℝ))) = f →
        (mfderiv 𝓘(ℝ, ℂ) I f z : ℂ →L[ℝ] E) = L.comp (ContinuousLinearMap.inl ℝ ℂ ℝ) := by
      rintro _ rfl
      exact (hd.hasMFDerivAt.comp z hj).mfderiv
    exact (DFunLike.congr_fun (h' p (funext hP0)) a).symm
  have h2 : L (0, 1) = X (p z) := by
    have hj : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) (fun t : ℝ => (z, t)) 0
        (ContinuousLinearMap.inr ℝ ℂ ℝ) := (hasFDerivAt_prodMk_right z (0 : ℝ)).hasMFDerivAt
    have e : ∀ x, x = p z → (X x : E) = X (p z) := by
      rintro _ rfl
      rfl
    exact (DFunLike.congr_fun ((hd.hasMFDerivAt.comp 0 hj).mfderiv.symm.trans
      (hΘX (p z) 0).mfderiv) (1 : ℝ)).trans ((one_smul ℝ _).trans (e _ (hΘ0 _)))
  refine (injective_iff_map_eq_zero L).2 fun x hx => ?_
  let w : E := X (p z)
  have h3 : l x.1 + x.2 • w = 0 := by
    rw [← h1, ← show L (0, 1) = w from h2, ← map_smul, ← map_add, ← hx]
    congr 1
    ext <;> simp
  have h4 : x.2 = 0 := by
    by_contra hne
    have h5 : w = (-x.2⁻¹ * x.1.re) • l 1 + (-x.2⁻¹ * x.1.im) • l Complex.I := by
      have e : x.1 = x.1.re • (1 : ℂ) + x.1.im • Complex.I := by
        apply Complex.ext <;> simp
      rw [mul_smul, mul_smul, ← smul_add, ← map_smul, ← map_smul, ← map_add, ← e,
        eq_neg_of_add_eq_zero_left h3, smul_neg, neg_smul, neg_neg, inv_smul_smul₀ hne]
    have h6 : 0 < o.sign u (p z) * B.det ![l 1, l Complex.I, w] := hside z hz
    rw [h5, det_triple_self, mul_zero] at h6
    exact lt_irrefl _ h6
  have h7 : l x.1 = 0 := by rw [← h3, h4, zero_smul, add_zero]
  exact Prod.ext ((injective_iff_map_eq_zero l).1 (h.injective_mfderiv z (hKV hz)) _ h7) h4

/-- **Thick pieces.**  A piece of the plane embedded in an oriented three-manifold extends to an
embedding of its product with an interval. -/
theorem IsPiece.exists_thick (o : Manifold.Orientation I M) (hE : finrank ℝ E = 3)
    (h : IsPiece p V C) (hK : IsCompact K) (hWK : (W : Set ℂ) ⊆ K) (hKV : K ⊆ V) :
    ∃ P : ℂ × ℝ → M, (∀ z, P (z, 0) = p z) ∧ IsPiece P (thick W) C := by
  obtain ⟨P, hP0, hP, hPd⟩ := exists_thickMap o hE h hK hKV
  have hO : IsOpen ((V : Set ℂ) ×ˢ (univ : Set ℝ)) := V.isOpen.prod isOpen_univ
  have hmem : ∀ {x : ℂ × ℝ}, x ∈ K ×ˢ ({0} : Set ℝ) → x.1 ∈ K ∧ x = (x.1, 0) := fun {x} hx =>
    ⟨hx.1, Prod.ext rfl hx.2⟩
  have hat : ∀ x ∈ K ×ˢ ({0} : Set ℝ), ContMDiffAt 𝓘(ℝ, ℂ × ℝ) I ∞ P x := fun x hx =>
    hP.contMDiffAt (hO.mem_nhds ⟨hKV hx.1, mem_univ _⟩)
  have hinj : InjOn P (K ×ˢ ({0} : Set ℝ)) := fun x hx y hy e => by
    rw [(hmem hx).2, (hmem hy).2, hP0, hP0] at e
    rw [(hmem hx).2, (hmem hy).2, h.injOn (hKV hx.1) (hKV hy.1) e]
  obtain ⟨T, hTo, hKT, hT⟩ := hinj.exists_isOpen_superset (hK.prod isCompact_singleton)
    (fun x hx => (hat x hx).continuousAt) fun x hx =>
      Manifold.exists_mem_nhds_injOn_of_injective_mfderiv ((hat x hx).of_le (by simp)) (by
        rw [(hmem hx).2]
        exact hPd _ hx.1)
  have hC : IsClosed (C : Set M) := C.isClosed_coe
  obtain ⟨A, B, hA, hB, hKA, h0B, hAB⟩ := generalized_tube_lemma hK isCompact_singleton
    (((isOpen_setOf_injective_mfderiv hO hP).inter hTo).inter
      (hP.continuousOn.isOpen_inter_preimage hO hC.isOpen_compl)) fun x hx =>
        ⟨⟨⟨⟨hKV hx.1, mem_univ _⟩, by
          rw [(hmem hx).2]
          exact hPd _ hx.1⟩, hKT hx⟩, ⟨hKV hx.1, mem_univ _⟩, fun hx' => by
            rw [(hmem hx).2, hP0] at hx'
            exact disjoint_left.1 h.disjoint hx' (mem_image_of_mem p (hKV hx.1))⟩
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.1 hB 0 (h0B rfl)
  have hm : ∀ x ∈ thick W, (x.1, δ * x.2) ∈ A ×ˢ B := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_thick.1 hx
    refine ⟨hKA (hWK h1), hδB ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ h2
  let O : Opens (ℂ × ℝ) := ⟨A ×ˢ B, hA.prod hB⟩
  have hpiece : IsPiece P O C :=
    { contMDiffOn := hP.mono fun x hx => (hAB hx).1.1.1
      injective_mfderiv := fun x hx => (hAB hx).1.1.2
      injOn := hT.mono fun x hx => (hAB hx).1.2
      disjoint := disjoint_left.2 (by
        rintro _ hx ⟨x, hx', rfl⟩
        exact (hAB hx').2.2 hx) }
  let q : ℂ × ℝ →L[ℝ] ℂ × ℝ := (ContinuousLinearMap.id ℝ ℂ).prodMap (δ • ContinuousLinearMap.id ℝ ℝ)
  have hq : Injective q := fun x y e => by
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    exact Prod.ext h1 (mul_left_cancel₀ hδ.ne' h2)
  refine ⟨P ∘ q, fun z => ?_, hpiece.comp q.contDiff.contDiffOn (fun x _ => ?_) hq.injOn hm⟩
  · rw [comp_apply, show q (z, 0) = (z, 0) from Prod.ext rfl (mul_zero δ), hP0]
  · rwa [q.fderiv]

end FurtherNotions.KirbySlide

end
