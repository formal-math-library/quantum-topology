/-
The lines and the shifted submanifold are transverse.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.StraightProduct
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Vertices

/-!
# The shifted submanifold is transverse to the lines

Near a vertex the shifted submanifold is a product with lines parallel to the axes, and these cross
the lines `x + y = 0` transversally.

## Main results

* `SeidelSmith.isStraightPair_of_linear`: complementary affine subspaces.
* `SymplecticKhovanov.IsResolved.isStraightPair_shift`: the shifted submanifold and the lines.
-/

open Function Set HeegaardFloer FloerAnalysis SeidelSmith
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

/-- The affine subspaces that are the real and the imaginary vectors in some linear coordinates are
a straight pair. -/
theorem isStraightPair_of_linear {n : ℕ} (e : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ)) (v : Fin n → ℂ)
    {T T' : Set (Fin n → ℂ)} (hT : ∀ z, z ∈ T ↔ e (z - v) ∈ realVectors n)
    (hT' : ∀ z, z ∈ T' ↔ Complex.I • e (z - v) ∈ realVectors n) :
    IsStraightPair (d := n) T T' := by
  have key (f : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ)) : ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℂ)
      (∞ : ℕ∞ω) (Fin n → ℂ), φ.source = univ ∧ ∀ z, φ z = f (z - v) := by
    let φ := ((Homeomorph.subRight v).trans f.toHomeomorph).toOpenPartialHomeomorph
    refine ⟨φ, φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_, rfl, fun _ => rfl⟩
    · exact (f.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffOn
    · exact (f.symm.contDiff.add contDiff_const).contMDiff.contMDiffOn
  obtain ⟨φ, hφ, hs, hφe⟩ := key e
  obtain ⟨ψ, hψ, hs', hψe⟩ := key (e.trans (ContinuousLinearEquiv.smulLeft (R₁ := ℝ)
    (Units.mk0 Complex.I Complex.I_ne_zero)))
  refine ⟨fun x _ => ⟨φ, hφ, hs ▸ mem_univ x, fun z _ => hφe z ▸ hT z⟩,
    fun x _ => ⟨ψ, hψ, hs' ▸ mem_univ x, fun z _ => hψe z ▸ hT' z⟩,
    fun x hx => ⟨φ, hφ, hs ▸ mem_univ x, ?_, fun z _ => ⟨hφe z ▸ hT z, hφe z ▸ hT' z⟩⟩⟩
  rw [hφe]
  funext k
  exact Complex.ext (by simpa using (hT' x).1 hx.2 k) ((hT x).1 hx.1 k)

end SeidelSmith

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {N : ℕ}

/-- In some linear coordinates the lines `x + y = 0` are real and the axes imaginary. -/
theorem exists_axes_coordinates (S : Fin N → Bool) :
    ∃ e : (Fin N → ℂ) ≃L[ℝ] (Fin N → ℂ), ∀ w, (w ∈ antidiagonal N ↔ e w ∈ realVectors N) ∧
      (w ∈ axes S ↔ Complex.I • e w ∈ realVectors N) := by
  let e : (Fin N → ℂ) ≃ₗ[ℝ] (Fin N → ℂ) :=
    { toFun w k := ⟨if S k then (w k).im else (w k).re, (w k).re + (w k).im⟩
      map_add' v w := by
        funext k
        apply Complex.ext
        · by_cases h : S k <;> simp [h]
        · simp
          ring
      map_smul' c w := by
        funext k
        apply Complex.ext
        · by_cases h : S k <;> simp [h]
        · simp
          ring
      invFun v k := if S k then ⟨(v k).im - (v k).re, (v k).re⟩ else
        ⟨(v k).re, (v k).im - (v k).re⟩
      left_inv w := by
        funext k
        apply Complex.ext <;> by_cases h : S k <;> simp [h]
      right_inv v := by
        funext k
        apply Complex.ext <;> by_cases h : S k <;> simp [h] }
  refine ⟨e.toContinuousLinearEquiv, fun w => ⟨Iff.rfl, forall_congr' fun k => ?_⟩⟩
  change _ ↔ (Complex.I * (⟨if S k then (w k).im else (w k).re, (w k).re + (w k).im⟩ : ℂ)).im = 0
  by_cases h : S k <;> simp [h]

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {L₀ : Set M} {L : (Fin N → Bool) → Set M}
  {V : Set (M × (Fin N → ℂ))}

/-- **The lines and the shifted submanifold are a straight pair.** -/
theorem IsResolved.isStraightPair_shift (hV : IsResolved (d := d) L V)
    (hs : ∀ S, IsStraightPair (d := d) L₀ (L S)) :
    IsStraightPair (d := d + N) (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) := by
  have hv (S : Fin N → Bool) (k : Fin N) : (vertex S k).re + (vertex S k).im = 0 := by
    rw [vertex_apply, corner]
    split_ifs <;> norm_num
  have hpair (S : Fin N → Bool) : IsStraightPair (d := N) (antidiagonal N)
      {z | z - vertex S ∈ axes S} := by
    obtain ⟨e, he⟩ := exists_axes_coordinates S
    refine isStraightPair_of_linear e (vertex S) (fun z => Iff.trans ?_ (he _).1) fun z => (he _).2
    refine forall_congr' fun k => ?_
    rw [Pi.sub_apply, Complex.sub_re, Complex.sub_im, sub_add_sub_comm, hv, sub_zero]
  refine ⟨isFlattened_prod (hs fun _ => true).flattened_fst (hpair fun _ => true).flattened_fst,
    ?_, fun x hx => ?_⟩
  · have h (r : ℝ) : ContMDiff 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, Fin (d + N) → ℂ) ∞
        (shiftPlanes r : M × (Fin N → ℂ) → M × (Fin N → ℂ)) :=
      contMDiff_shiftPlanes.comp (contMDiff_const.prodMk contMDiff_id)
    have h1 : LeftInverse (shiftPlanes 1 : M × (Fin N → ℂ) → M × (Fin N → ℂ)) (shiftPlanes (-1)) :=
      fun p => by simpa using shiftPlanes_neg_shiftPlanes (-1) p
    have h2 := shiftPlanes_neg_shiftPlanes (M := M) (N := N) 1
    rw [image_eq_preimage_of_inverse h2 h1]
    exact isFlattened_preimage (h (-1)) (h 1) h1 h2 hV.isFlattened
  · have hx' := hx
    rw [hV.inter_shift] at hx'
    obtain ⟨S, hS, hm⟩ := hx'
    have hU : IsOpen {p : M × (Fin N → ℂ) | ∀ k, ‖p.2 k - vertex S k‖ < 1 / 4} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const
    obtain ⟨c, hc, hxc, hc0, hcT⟩ := ((hs S).prod (hpair S)).exists_chart x
      ⟨⟨hm.1, hx.1.2⟩, hm.2, by rw [mem_ofPred_eq, hS, sub_self]; exact zero_mem _⟩
    refine ⟨c.restrOpen _ hU, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_,
      ⟨hxc, fun k => ?_⟩, hc0, fun q hq => ⟨(hcT q hq.1).1,
        (hV.mem_shift_iff fun k => (hq.2 k).le).trans (hcT q hq.1).2⟩⟩
    · exact (contMDiffOn_of_mem_maximalAtlas hc).mono fun z hz => hz.1
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).mono fun z hz => hz.1
    · rw [hS, sub_self, norm_zero]
      norm_num

end SymplecticKhovanov
