import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Crossing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Transport

/-!
# Fields given in pieces

A field is given on the sets of an open cover of a closed set, agreeing on their overlaps; a
pseudo-gradient is changed to it near the closed set.  A parametrisation in which a field is
linear gives a linear chart.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_isPseudoGradient_pieces`: the
  changed field;
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_isLinearChart_of_param`: the chart.
  -/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin n)}

/-- A pseudo-gradient is changed near a closed set to a field given in pieces that agree where
they meet and raise the function. -/
theorem exists_isPseudoGradient_pieces [CompactSpace M] (hX : IsPseudoGradient f X) {ι : Type*}
    {P : ι → Set M} {C : ι → M → EuclideanSpace ℝ (Fin n)} (hP : ∀ i, IsOpen (P i))
    (hC : ∀ i, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, C i x⟩ : TangentBundle (𝓡 n) M)) (P i))
    (hagree : ∀ i k, ∀ x ∈ P i, x ∈ P k → C i x = C k x)
    (hzero : ∀ i, ∀ x ∈ P i, Canon.IsCriticalPoint (𝓡 n) f x → C i x = 0)
    (hpos : ∀ i, ∀ x ∈ P i, ¬Canon.IsCriticalPoint (𝓡 n) f x →
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (C i x))
    {K : Set M} (hK : IsClosed K) (hKP : K ⊆ ⋃ i, P i) :
    ∃ (Y : M → EuclideanSpace ℝ (Fin n)) (S : Set M), IsPseudoGradient f Y ∧ IsOpen S ∧ K ⊆ S ∧
      ∀ i, ∀ x ∈ S, x ∈ P i → Y x = C i x := by
  classical
  set C' : M → EuclideanSpace ℝ (Fin n) := fun x =>
    if h : ∃ i, x ∈ P i then C h.choose x else 0
  have heq : ∀ {i x}, x ∈ P i → C' x = C i x := fun {i x} hx => by
    have h : ∃ k, x ∈ P k := ⟨i, hx⟩
    simp only [C', dif_pos h]
    exact hagree _ _ x h.choose_spec hx
  have hC' : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, C' x⟩ : TangentBundle (𝓡 n) M)) (⋃ i, P i) := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    refine ((hC i).contMDiffAt ((hP i).mem_nhds hi)).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
    filter_upwards [(hP i).mem_nhds hi] with y hy
    rw [heq hy]
  obtain ⟨Y, hY, hev, -⟩ := exists_isPseudoGradient_eventuallyEq hX (isOpen_iUnion hP) hK hKP hC'
    (fun x hx hc => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [heq hi]; exact hzero i x hi hc)
    (fun x hx hc => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [heq hi]; exact hpos i x hi hc)
  obtain ⟨S, hS, hKS, hSY⟩ := mem_nhdsSet_iff_exists.1 hev
  exact ⟨Y, S, hY, hS, hKS, fun i x hx hi => (hSY hx).trans (heq hi)⟩

/-- An injective local diffeomorphism of an open set of space in which a field is linear is the
inverse of a linear chart. -/
theorem exists_isLinearChart_of_param {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    {X : M → EuclideanSpace ℝ (Fin 4)} {Θ : EuclideanSpace ℝ (Fin 4) → M}
    {U : Set (EuclideanSpace ℝ (Fin 4))} {i : ℕ} (hU : IsOpen U)
    (h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ U)
    (hl : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ Θ y) (hi : InjOn Θ U)
    (hX : ∀ y ∈ U, X (Θ y) = differential (𝓡 4) (𝓡 4) Θ y (rateMap i y)) :
    ∃ χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)), IsLinearChart X (Θ 0) i χ ∧
      χ.target = U ∧ ∀ y, χ.symm y = Θ y := by
  have : Nonempty M := ⟨Θ 0⟩
  obtain ⟨e, he, heU, heΘ⟩ := exists_chart_symm_eq hU hl hi
  have hsrc : ∀ {y}, y ∈ U → Θ y ∈ e.source ∧ e (Θ y) = y := fun {y} hy => by
    have hy' : y ∈ e.target := heU ▸ hy
    rw [← heΘ]
    exact ⟨e.map_target hy', e.right_inv hy'⟩
  refine ⟨e, ⟨he, (hsrc h0).1, (hsrc h0).2, fun x hx l => ?_⟩, heU, heΘ⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ U, Θ y = x :=
    ⟨e x, heU ▸ e.map_source hx, (heΘ _).symm.trans (e.left_inv hx)⟩
  rw [(hsrc hy).2]
  have hed : MDifferentiableAt (𝓡 4) (𝓡 4) e (Θ y) :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hev : e ∘ Θ =ᶠ[𝓝 y] id := by
    filter_upwards [hU.mem_nhds hy] with z hz using (hsrc hz).2
  have hd : differential (𝓡 4) (𝓡 4) e (Θ y) (X (Θ y)) = rateMap i y := by
    rw [hX y hy]
    exact (DFunLike.congr_fun
      ((mfderiv_comp y hed ((hl y hy).mdifferentiableAt (by simp))).symm.trans
      (hev.mfderiv_eq.trans mfderiv_id)) _)
  rw [hd]
  simp [rateMap]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
