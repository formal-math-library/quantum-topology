/-
A closed form whose support can be moved off itself is exact near its support.
-/
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Closed forms with displaceable support

Let `M` be an open part of a manifold `W`, and `η` a closed form on `M` which is zero outside a
compact set `K`.  If a homotopy of the inclusion in `W` moves `K` off itself, then there is a form
`ζ` on `M` with `dζ = -η` on `K`: the form `η`, extended by zero to `W`, is pulled back by the
homotopy, and the slices of a closed form on `M × ℝ` differ by an exact form.

## Main results

* `FurtherProofs.PropertyP.exists_extDeriv_eq_neg_of_homotopy`: the general case.
* `FurtherProofs.PropertyP.exists_extDeriv_eq_neg`: an open part of `N × V`, where `V` is a vector
  space; the homotopy is a translation of `V`.
-/

open Set Manifold Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {K : Set M} {q : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ}

/-- **A closed form whose support can be moved off itself** by a homotopy of an embedding `j` as an
open set is exact near its support. -/
theorem exists_extDeriv_eq_neg_of_homotopy {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J ∞ W] [T2Space W]
    {j : M → W} (hj : ContMDiff I J ∞ j) (hinj : Injective j)
    (hbij : ∀ x, Bijective (mfderiv I J j x)) {Ψ : M × ℝ → W}
    (hΨ : ContMDiff (I.prod 𝓘(ℝ)) J ∞ Ψ) (h0 : ∀ x, Ψ (x, 0) = j x) (hK : IsCompact K)
    (h1 : ∀ x ∈ K, Ψ (x, 1) ∉ j '' K) (hη : IsSmoothForm I η) (hd : Manifold.extDeriv I η = 0)
    (hηK : ∀ x ∉ K, η x = 0) :
    ∃ ζ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm I ζ ∧
      ∀ x ∈ K, Manifold.extDeriv I ζ x = -η x := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, isSmoothForm_zero, fun x => isEmptyElim x⟩
  -- the inverse of the embedding
  set g : W → M := invFun j
  have hloc : ∀ x, IsLocalDiffeomorphAt I J ∞ j x := fun x =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => hj.contMDiffAt) (hbij x)
  have hg : ∀ x, ContMDiffAt J I ∞ g (j x) ∧ range j ∈ 𝓝 (j x) := fun x => by
    have hsrc : (hloc x).localInverse.source ∈ 𝓝 (j x) :=
      (hloc x).localInverse.open_source.mem_nhds (hloc x).localInverse_mem_source
    refine ⟨((hloc x).localInverse_contMDiffOn.contMDiffAt hsrc).congr_of_eventuallyEq ?_,
      mem_of_superset hsrc fun y hy => ⟨_, (hloc x).localInverse_right_inv hy⟩⟩
    filter_upwards [hsrc] with y hy
    refine hinj ?_
    rw [(hloc x).localInverse_right_inv hy]
    exact invFun_eq ⟨_, (hloc x).localInverse_right_inv hy⟩
  have hopen : IsOpen (range j) := isOpen_iff_mem_nhds.2 (by rintro _ ⟨x, rfl⟩; exact (hg x).2)
  have hgj : ∀ x, g (j x) = x := leftInverse_invFun hinj
  -- the form on the cylinder
  set U : Set (M × ℝ) := Ψ ⁻¹' range j
  have hU : IsOpen U := hopen.preimage hΨ.continuous
  have hC : IsClosed (Ψ ⁻¹' (j '' K)) :=
    (hK.image hj.continuous).isClosed.preimage hΨ.continuous
  have hCU : Ψ ⁻¹' (j '' K) ⊆ U := preimage_mono (image_subset_range j K)
  have hf : ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ (g ∘ Ψ) U := fun p ⟨x, hx⟩ =>
    ((hx ▸ (hg x).1 : ContMDiffAt J I ∞ g (Ψ p)).comp p hΨ.contMDiffAt).contMDiffWithinAt
  set σ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ := fun p =>
    if p ∈ U then pullback (I.prod 𝓘(ℝ)) I (g ∘ Ψ) η p else 0 with hσdef
  have hσU : ∀ p ∈ U, σ p = pullback (I.prod 𝓘(ℝ)) I (g ∘ Ψ) η p := fun p hp => if_pos hp
  have hσC : ∀ p ∉ Ψ ⁻¹' (j '' K), σ p = 0 := fun p hp => by
    by_cases hpU : p ∈ U
    · obtain ⟨x, hx⟩ := hpU
      have hxK : x ∉ K := fun h => hp ⟨x, h, hx⟩
      have hz : η ((g ∘ Ψ) p) = 0 := by
        rw [comp_apply, ← hx, hgj]
        exact hηK x hxK
      rw [hσU p ⟨x, hx⟩]
      ext v
      rw [pullback_apply, hz]
      rfl
    · exact if_neg hpU
  have hσ : IsSmoothForm (I.prod 𝓘(ℝ)) σ := isSmoothForm_of_pullback_on_open hU hC hCU hf hη hσU hσC
  have hfU : ∀ p ∈ U, ContMDiffAt (I.prod 𝓘(ℝ)) I ∞ (g ∘ Ψ) p := fun p hp =>
    hf.contMDiffAt (hU.mem_nhds hp)
  have hdσ : Manifold.extDeriv (I.prod 𝓘(ℝ)) σ = 0 := by
    funext p
    by_cases hp : p ∈ U
    · rw [extDeriv_congr_of_eqOn hU hσU hp, extDeriv_pullback_apply
        (eventually_of_mem (hU.mem_nhds hp) hfU) (hη.differentiableWithinAt _), hd, pullback_zero]
    · rw [extDeriv_congr_of_eqOn (η' := 0) hC.isOpen_compl hσC fun h => hp (hCU h),
        CechDeRham.extDeriv_zero]
  obtain ⟨ζ, hζ, h⟩ := exists_extDeriv_eq_pullback_slice_sub hσ hdσ 0 1
  refine ⟨ζ, hζ, fun x hx => ?_⟩
  have h2 : pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, (1 : ℝ))) σ x = 0 := by
    ext v
    rw [pullback_apply, hσC (x, 1) (h1 x hx)]
    rfl
  have hx0 : (x, (0 : ℝ)) ∈ U := ⟨x, (h0 x).symm⟩
  have h3 : pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, (0 : ℝ))) σ x = η x := by
    have h4 : (g ∘ Ψ) ∘ (fun y : M => (y, (0 : ℝ))) = id := funext fun y => by
      rw [comp_apply, comp_apply, h0, hgj, id]
    ext v
    have h5 : pullback I I ((g ∘ Ψ) ∘ fun y : M => (y, (0 : ℝ))) η x v = η x v := by
      rw [h4, pullback_id]
    rw [pullback_apply, mfderiv_comp x ((hfU _ hx0).mdifferentiableAt (by simp))
      ((contMDiff_slice 0).contMDiffAt.mdifferentiableAt (by simp))] at h5
    rw [pullback_apply, hσU _ hx0]
    exact h5
  rw [h, Pi.sub_apply, h2, h3, zero_sub]

/-- **On an open part of `N × V`**, where `V` is a vector space, a closed form of compact support is
exact near its support. -/
theorem exists_extDeriv_eq_neg {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {j : M → N × V} (hj : ContMDiff I (J.prod 𝓘(ℝ, V)) ∞ j) (hinj : Injective j)
    (hbij : ∀ x, Bijective (mfderiv I (J.prod 𝓘(ℝ, V)) j x)) (hK : IsCompact K)
    (hη : IsSmoothForm I η) (hd : Manifold.extDeriv I η = 0) (hηK : ∀ x ∉ K, η x = 0) :
    ∃ ζ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm I ζ ∧
      ∀ x ∈ K, Manifold.extDeriv I ζ x = -η x := by
  obtain ⟨R, hR⟩ := (hK.image (continuous_snd.comp hj.continuous)).isBounded.exists_norm_le
  obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ V (2 * R)
  refine exists_extDeriv_eq_neg_of_homotopy hj hinj hbij
    (Ψ := fun p => ((j p.1).1, (j p.1).2 + p.2 • v)) ?_ (fun x => by simp) hK ?_ hη hd hηK
  · have h : ContMDiff (I.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ, V)) ∞ fun p : M × ℝ => j p.1 :=
      hj.comp contMDiff_fst
    exact h.fst.prodMk (h.snd.add (contMDiff_snd.smul contMDiff_const))
  · rintro x hx ⟨y, hy, h⟩
    have h1 : (j y).2 = (j x).2 + v := by simpa using congrArg Prod.snd h
    have h2 : v = (j y).2 - (j x).2 := by rw [h1, add_sub_cancel_left]
    have h3 := (norm_sub_le (j y).2 (j x).2).trans
      (add_le_add (hR _ (mem_image_of_mem _ hy)) (hR _ (mem_image_of_mem _ hx)))
    rw [← h2] at h3
    linarith

end FurtherProofs.PropertyP
