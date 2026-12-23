/-
Bands along rings round an axis.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.MeridianBands
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorDrawings

/-!
# Bands along rings

In coordinates of a manifold the rings round an axis are the bands of a family.  The radial vectors
make a field along these bands, so that their framed middle lines are the meridians.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_ringBands`
-/

noncomputable section

open Function GilmerMasbaum Set
open Canon.Skein.BoxAlgebra (IsFieldAlong coreSet)
open Canon.Skein.Encircling (circlePt graphPt meridianAt polarPt)
open Canon.Skein.LineKink (Space framed)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The points of the bands at the levels `σ` are the rings. -/
theorem mem_ringSet_iff {σ : Finset ℝ} {η : ℝ} (hη : 0 < η) {q : Space} :
    q ∈ ringSet σ η ↔ ∃ t ∈ σ, ∃ u w, |w| ≤ 1 ∧ axialPt t η (u, w) = q := by
  constructor
  · rintro ⟨hq, t, ht, hqt⟩
    let z : ℂ := ⟨q 0, -q 2⟩
    have hz : ‖z‖ = 3 / 4 := by
      rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq, neg_sq,
        hq]
      exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
    refine ⟨t, ht, z.arg / (2 * Real.pi), (q 1 - t) / η, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hη]
      exact div_le_one_of_le₀ hqt hη.le
    · have h0 := Complex.norm_mul_cos_arg z
      have h2 := Complex.norm_mul_sin_arg z
      rw [hz] at h0 h2
      ext i
      fin_cases i
      · simpa [axialPt, graphPt, polarPt, mul_div_cancel₀ _ Real.two_pi_pos.ne'] using h0
      · simp [axialPt, graphPt, mul_div_cancel₀ _ hη.ne']
      · simpa [axialPt, graphPt, polarPt, mul_div_cancel₀ _ Real.two_pi_pos.ne', neg_eq_iff_eq_neg]
          using h2
  · rintro ⟨t, ht, u, w, hw, rfl⟩
    refine ⟨?_, t, ht, ?_⟩
    · show (3 / 4 * Real.cos (2 * Real.pi * u)) ^ 2 +
        (-(3 / 4 * Real.sin (2 * Real.pi * u))) ^ 2 = _
      linear_combination (9 / 16 : ℝ) * Real.sin_sq_add_cos_sq (2 * Real.pi * u)
    · show |t + η * w - t| ≤ η
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hη]
      exact mul_le_of_le_one_right hη.le hw

/-- **Bands along rings.**  The rings in coordinates of a manifold are the bands of a family, and a
field along them frames their middle lines as the meridians. -/
theorem exists_ringBands [IsManifold I ∞ M] {ψ : Space → M} (hψ : ContMDiff (𝓡 3) I ∞ ψ)
    (hinj : Injective ψ) (himm : ∀ p, Injective (mfderiv (𝓡 3) I ψ p))
    (hI : ∀ p, I.IsInteriorPoint (ψ p)) {σ : Finset ℝ} {η : ℝ} (hη : 0 < η)
    (hσ : ∀ t ∈ σ, ∀ t' ∈ σ, t ≠ t' → 2 * η < |t - t'|) :
    ∃ (k : ℕ) (b : Fin k → ℝ × ℝ → M) (W : M → E), Skein.IsBandFamily I b ∧
      Skein.bandSet b = ψ '' ringSet σ η ∧ (∀ j u, IsFieldAlong I (b j) u W) ∧
      (fun x => (⟨x, W x⟩ : TangentBundle I M)) '' coreSet b =
        framed I ψ '' ⋃ t ∈ σ, meridianAt t := by
  -- the field
  let W : M → E := fun x => mfderiv (𝓡 3) I ψ (invFun ψ x) (radialVec (invFun ψ x))
  have hW : ∀ q, W (ψ q) = mfderiv (𝓡 3) I ψ q (radialVec q) := fun q => by
    show (mfderiv (𝓡 3) I ψ (invFun ψ (ψ q)) (radialVec (invFun ψ (ψ q))) : E) = _
    rw [leftInverse_invFun hinj q]
  let x : Fin σ.card → σ := σ.equivFin.symm
  let b : Fin σ.card → ℝ × ℝ → M := fun j p => ψ (axialPt (x j) η p)
  have hb : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b j) := fun j =>
    hψ.comp (contDiff_axialPt _ _).contMDiff
  have hmd : ∀ j p v, (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b j) p v : E) =
      mfderiv (𝓡 3) I ψ (axialPt (x j) η p) (fderiv ℝ (axialPt (x j) η) p v) := fun j p v => by
    have h := mfderiv_comp p (hψ.mdifferentiableAt (by simp))
      ((contDiff_axialPt (x j) η).contMDiff.mdifferentiableAt (n := ∞) (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] E => A v) h
  have hcore : ∀ j u, (⟨b j (u, 0), W (b j (u, 0))⟩ : TangentBundle I M) =
      framed I ψ (axialPt (x j) η (u, 0), circlePt 1 (2 * Real.pi * u)) := fun j u => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show W (b j (u, 0)) = _
    rw [hW, radialVec_axialPt]
    rfl
  refine ⟨_, b, W, ⟨hb, fun j u w => ?_, fun j u w _ => ?_, fun j j' u w u' w' hw hw' heq => ?_,
    fun j u w _ => hI _⟩, ?_, fun j u => ⟨hb j _, ?_, ?_⟩, ?_⟩
  · simp [b, axialPt, mul_add, polarPt]
  · rw [injective_iff_map_eq_zero]
    intro (v : ℝ × ℝ) hv
    have h0 : fderiv ℝ (axialPt (x j) η) (u, w) v = 0 :=
      (injective_iff_map_eq_zero _).1 (himm (axialPt (x j) η (u, w))) _
        ((hmd j (u, w) v).symm.trans hv)
    rw [fderiv_axialPt] at h0
    have e0 := congrArg (fun p : Space => p 0) h0
    have e1 := congrArg (fun p : Space => p 1) h0
    have e2 := congrArg (fun p : Space => p 2) h0
    simp [hη.ne'] at e0 e1 e2
    refine Prod.ext ?_ e1
    by_contra hne
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
    simp [e0.resolve_right hne, e2.resolve_right hne] at this
  · obtain ⟨hl, hk⟩ := axialPt_inj (hinj heq)
    have ht : (x j : ℝ) = x j' := by
      by_contra hne
      have h1 := hσ _ (x j).2 _ (x j').2 hne
      have h2 : |(x j : ℝ) - x j'| ≤ 2 * η := by
        rw [show (x j : ℝ) - x j' = η * (w' - w) by simp at hl; linarith, abs_mul, abs_of_pos hη]
        nlinarith [abs_sub w' w]
      linarith
    refine ⟨σ.equivFin.symm.injective (Subtype.ext ht),
      mul_left_cancel₀ hη.ne' (by simp at hl; linarith), hk⟩
  · ext z
    constructor
    · rintro ⟨j, u, w, hw, rfl⟩
      exact mem_image_of_mem ψ ((mem_ringSet_iff hη).2 ⟨_, (x j).2, u, w, hw, rfl⟩)
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨t, ht, u, w, hw, rfl⟩ := (mem_ringSet_iff hη).1 hq
      refine ⟨σ.equivFin ⟨t, ht⟩, u, w, hw, ?_⟩
      simp [b, x]
  · simp only [funext (hcore j)]
    have hF : ContMDiff 𝓘(ℝ, Space × Space) I.tangent ∞ (framed I ψ) :=
      (hψ.contMDiff_tangentMap (by simp)).comp
        (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞))
    refine (hF.comp (ContDiff.contMDiff ?_)) _
    exact ((contDiff_axialPt _ _).comp (contDiff_id.prodMk contDiff_const)).prodMk
      (contDiff_euclidean.2 fun i => by fin_cases i <;> simp [circlePt] <;> fun_prop)
  · let L : Space →L[ℝ] E := mfderiv (𝓡 3) I ψ (axialPt (x j) η (u, 0))
    show LinearIndependent ℝ (M := E) ![Canon.Skein.BoxAlgebra.pieceVel I (b j) u,
      Canon.Skein.BoxAlgebra.pieceWidth I (b j) u, W (b j (u, 0))]
    rw [show Canon.Skein.BoxAlgebra.pieceVel I (b j) u =
        L (fderiv ℝ (axialPt (x j) η) (u, 0) (1, 0)) from hmd j (u, 0) (1, 0),
      show Canon.Skein.BoxAlgebra.pieceWidth I (b j) u =
        L (fderiv ℝ (axialPt (x j) η) (u, 0) (0, 1)) from hmd j (u, 0) (0, 1),
      show W (b j (u, 0)) = L (circlePt 1 (2 * Real.pi * u)) by
        rw [hW, radialVec_axialPt]; rfl]
    have hcomp : (![L (fderiv ℝ (axialPt (x j) η) (u, 0) (1, 0)),
        L (fderiv ℝ (axialPt (x j) η) (u, 0) (0, 1)),
        L (circlePt 1 (2 * Real.pi * u))] : Fin 3 → E) = L.toLinearMap ∘
          ![fderiv ℝ (axialPt (x j) η) (u, 0) (1, 0),
            fderiv ℝ (axialPt (x j) η) (u, 0) (0, 1), circlePt 1 (2 * Real.pi * u)] := by
      funext i
      fin_cases i <;> rfl
    rw [hcomp]
    exact (linearIndependent_axialPt (t := x j) hη.ne' u).map' L.toLinearMap
      (LinearMap.ker_eq_bot.2 (himm _))
  · have hrange : ∀ j, (range fun u => framed I ψ
        (axialPt (x j) η (u, 0), circlePt 1 (2 * Real.pi * u))) =
        framed I ψ '' meridianAt (x j) := fun j => by
      rw [meridianAt, ← range_comp]
      refine Eq.trans (congrArg range (funext fun u => ?_))
        (Surjective.range_comp (f := fun u : ℝ => 2 * Real.pi * u)
          (fun t => ⟨t / (2 * Real.pi), mul_div_cancel₀ t Real.two_pi_pos.ne'⟩) _)
      simp only [comp_apply, axialPt, mul_zero, add_zero]
      rfl
    ext z
    constructor
    · rintro ⟨_, ⟨j, u, rfl⟩, rfl⟩
      obtain ⟨q, hq, hqz⟩ := (hrange j).le (mem_range_self u)
      exact ⟨q, mem_iUnion₂.2 ⟨x j, (x j).2, hq⟩, hqz.trans (hcore j u).symm⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨t, ht, hq⟩ := mem_iUnion₂.1 hq
      obtain ⟨u, hu⟩ := (hrange (σ.equivFin ⟨t, ht⟩)).ge
        (mem_image_of_mem _ (by simpa [x] using hq))
      exact ⟨_, ⟨_, u, rfl⟩, (hcore _ u).trans hu⟩

end FurtherTheorems.GraphLikeBasis

end
