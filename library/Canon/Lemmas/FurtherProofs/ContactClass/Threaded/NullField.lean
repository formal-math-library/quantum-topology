/-
The framing of a threaded knot that bounds a disc.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.ContactFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.ForwardTwist
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Knot

/-!
# Null fields that move a knot forward

A field that moves a knot forward is nowhere tangent to the knot, and the forward vectors at a point
are a convex set.  So all fields that move the knot forward lie on the same side of the knot, and if
one of them is a null field, they all are.

## Main results

* `ContactClass.ne_smul_of_mem_forwardVectors`: forward vectors are not tangent to the knot.
* `ContactClass.IsNullField.of_isForward`: null fields that move the knot forward.
-/

open Set Function Filter Topology ContactClass
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {B : Set M} {π : M → ℂ} {φ : M → ℝ}

/-- Vectors that move a curve forward are not tangent to it, if on an interval the angle is given by
the phase off the binding and the curve is transverse to the binding. -/
theorem ne_smul_of_mem_forwardVectors {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) {u : ℝ} (huJ : u ∈ J) (hB : IsClosed B)
    (hπ : c u ∉ B → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π (c u)) (hφ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ (c u))
    (hK : ∀ s ∈ J, c s ∉ B →
      π (c s) = Complex.exp (φ (c s) * Complex.I) ∨ π (c s) = -Complex.exp (φ (c s) * Complex.I))
    (htr : c u ∈ B → ∃ f, IsAcross π f (c u) ∧ (show ℂ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (c u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c u (1 : ℝ))) ≠ 0)
    {y : TangentSpace (𝓡 3) (c u)} (hy : y ∈ forwardVectors o B π φ (c u)) (b : ℝ) :
    y ≠ b • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c u (1 : ℝ) := by
  rintro rfl
  by_cases hu : c u ∈ B
  · obtain ⟨f, hf, hf0, z, w, -, -, e, -, hd⟩ := hy.2 hu
    obtain ⟨g, hg, hg0⟩ := htr hu
    obtain ⟨κ, hκ, hgf⟩ := hg.exists_mfderiv_eq hf
    have h1 : b • (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g (c u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c u (1 : ℝ))) =
        0 := (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g (c u)) b _).symm.trans
      ((mul_eq_zero.1 ((hgf _).symm.trans hf0)).resolve_left (Complex.ofReal_ne_zero.2 hκ.ne'))
    rw [(smul_eq_zero.1 h1).resolve_right hg0, zero_smul] at hd
    exact hd.ne' (e.det.map_coord_zero 0 rfl)
  · have hd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F},
        ContMDiffAt (𝓡 3) 𝓘(ℝ, F) ∞ f (c u) → HasDerivAt (fun s => f (c s))
          (show F from mfderiv (𝓡 3) 𝓘(ℝ, F) f (c u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c u (1 : ℝ))) u :=
      fun {F} _ _ _ hf => HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := F) (hasMFDerivAt_iff_hasFDerivAt.1
        ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp u
          (hc.mdifferentiable (by simp) u).hasMFDerivAt))
    have h1 := hd (hπ hu)
    have h2 := hd hφ
    have h3 := hy.1 hu
    set p : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (c u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c u (1 : ℝ))
    set r : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ (c u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c u (1 : ℝ))
    have h4 : b * r < (conj (π (c u)) * (b * p)).im := by
      refine lt_of_eq_of_lt (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ (c u)) b _).symm (h3.trans_eq ?_)
      exact congrArg (fun z : ℂ => (conj (π (c u)) * z).im)
        (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (c u)) b _)
    have h5 : ∀ᶠ s in 𝓝[J] u, π (c s) ^ 2 = Complex.exp (2 * φ (c s) * Complex.I) := by
      filter_upwards [self_mem_nhdsWithin, hc.continuous.continuousWithinAt.eventually
        (hB.isOpen_compl.mem_nhds hu)] with s hs hsB
      rw [mul_assoc, two_mul, Complex.exp_add]
      rcases hK s hs hsB with h | h <;> rw [h] <;> ring
    have h5' := h5.self_of_nhdsWithin huJ
    have h6 := (hJ u huJ).eq_deriv _ (h1.pow 2).hasDerivWithinAt
      ((((h2.ofReal_comp.const_mul 2).mul_const Complex.I).cexp
        ).hasDerivWithinAt.congr_of_eventuallyEq h5 h5')
    rw [← h5'] at h6
    have h7 : π (c u) ≠ 0 := fun h => Complex.exp_ne_zero _
      (h5'.symm.trans (by rw [h, zero_pow two_ne_zero]))
    have h8 : p = π (c u) * (r * Complex.I) := by
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero h7) ?_
      linear_combination h6
    have h9 : ‖π (c u)‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← norm_pow, h5']
      exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * φ (c u))
    have h10 : conj (π (c u)) * (b * p) = (b * r : ℝ) * Complex.I := by
      rw [h8, mul_left_comm, ← mul_assoc (conj _), Complex.conj_mul', h9]
      push_cast
      ring
    rw [h10] at h4
    simp at h4

variable [T2Space M] [CompactSpace M]

/-- **Null fields and forward fields.**  If a field that moves the knot forward is a null field, so
is every other such field. -/
theorem IsNullField.of_isForward {K : Knot.Link (𝓡 3) M 1}
    {N N' : (x : M) → TangentSpace (𝓡 3) x} (hB : IsClosed B)
    (hπ : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
    (hφ : ∀ᶠ x in 𝓝ˢ (range (K 0)), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ x)
    (hK : ∀ x ∈ range (K 0), x ∉ B →
      π x = Complex.exp (φ x * Complex.I) ∨ π x = -Complex.exp (φ x * Complex.I))
    (htr : ∀ u, K 0 u ∈ B → ∃ f, IsAcross π f (K 0 u) ∧ (show ℂ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (K 0 u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) u (1 : ℝ))) ≠ 0)
    (hN : IsForward o B π (range (K 0)) φ N) (hN' : IsForward o B π (range (K 0)) φ N')
    (h : IsNullField K N) : IsNullField K N' := by
  obtain ⟨A, hA, hpA, hA0, hAN, hA'⟩ := h
  obtain ⟨Θ, hΘ, hΘ0, hΘc, -⟩ := Manifold.exists_contMDiff_flow hN'.contMDiff isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  have hc := K.contMDiff 0
  have hA₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => Θ p.2 (K 0 p.1) :=
    hΘ.comp (contDiff_snd.contMDiff.prodMk (hc.comp contDiff_fst.contMDiff))
  have hd : ∀ u, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p : ℝ × ℝ => Θ p.2 (K 0 p.1)) (u, 0)
      ((0, 1) : ℝ × ℝ) = N' (K 0 u) := fun u => by
    rw [mfderiv_surface_snd hA₁]
    exact ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
      (hΘc (K 0 u) 0).mfderiv).trans (one_smul ℝ _)).trans
        (congrArg (fun x => (show EuclideanSpace ℝ (Fin 3) from N' x)) (hΘ0 _))
  have ht : ∀ u, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) A (u, 0) ((1, 0) : ℝ × ℝ) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) u (1 : ℝ) := fun u => by
    rw [mfderiv_surface_fst hA]
    exact congrArg (fun f : ℝ → M => (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f u (1 : ℝ))) (funext hA0)
  refine ⟨_, hA₁, fun u s => congrArg (Θ s) (K.periodic 0 u), fun u => hΘ0 _, hd, ?_⟩
  refine hA'.of_sameSide hA hA₁ hpA (fun u s => congrArg (Θ s) (K.periodic 0 u))
    (fun u => (hΘ0 _).trans (hA0 u).symm) (fun u v huv => (K.injective ((hA0 u).symm.trans
      (huv.trans (hA0 v)))).2) ht
    (fun u h => K.mfderiv_ne_zero 0 u (ContinuousLinearMap.ext_ring h)) hAN hd fun u a ha b => ?_
  have hu : K 0 u ∈ range (K 0) := ⟨u, rfl⟩
  exact ne_smul_of_mem_forwardVectors hc uniqueDiffOn_univ (mem_univ u) hB (hπ _)
    (hφ.self_of_nhdsSet _ hu) (fun s _ => hK _ ⟨s, rfl⟩) (htr u)
    (convex_forwardVectors o B π φ _ ⟨hN.phase_lt _ hu, hN.isBindingVector _ hu⟩
      ⟨hN'.phase_lt _ hu, hN'.isBindingVector _ hu⟩ (sub_nonneg.2 ha.2) ha.1
      (sub_add_cancel _ _)) b

end FurtherProofs.ContactClass
