/-
Coverings of product ends.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverTube

/-!
# Coverings of product ends

Let an end of a framed four-manifold `W` be a product, and let functions on `W` and on its slice `N`
without zeros be given which differ by squares on the end.  Then the end of the covering of `W` on
which the functions have square roots is a product with the covering of `N`.

## Main results

* `FurtherProofs.PropertyP.RootData.exists_isProductEnd_of_mfderiv`
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP.RootData

variable {ι W N : Type*} [TopologicalSpace W] [TopologicalSpace N] {a : RootData ι W}
  {b : RootData ι N} {Φ : ℝ × N → W} {s : ι → ℝ × N → ℂ} [Finite ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' N]
  [IsManifold I ∞ W] [IsManifold J ∞ N] [J.Boundaryless] [Nonempty N]

/-- A linear map which takes a basis to a basis. -/
theorem bijective_of_apply_eq {κ V V' : Type*} [Fintype κ] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] {v : κ → V} {v' : κ → V'} (hv : ⊤ ≤ Submodule.span ℝ (range v))
    (hv' : LinearIndependent ℝ v') (hv'' : ⊤ ≤ Submodule.span ℝ (range v')) {L : V →ₗ[ℝ] V'}
    (hL : ∀ i, L (v i) = v' i) : Bijective L := by
  have h1 : ∀ c : κ → ℝ, L (∑ i, c i • v i) = ∑ i, c i • v' i := fun c => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hL]
  refine ⟨(injective_iff_map_eq_zero L).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (hv (Submodule.mem_top (x := x)))
    have h2 := Fintype.linearIndependent_iff.1 hv' c ((h1 c).symm.trans hx)
    simp [h2]
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (hv'' (Submodule.mem_top (x := y)))
    exact ⟨_, h1 c⟩

/-- **The covering of a product end** is a product end. -/
theorem exists_isProductEnd_of_mfderiv
    (h : ∀ i p, 0 < p.1 → a.toFun i (Φ p) = s i p ^ 2 * b.toFun i p.2)
    (hs : ∀ i, ContinuousOn (s i) {p | 0 < p.1})
    (h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ Φ {p | 0 < p.1}) (h3 : InjOn Φ {p | 0 < p.1})
    {e : Fin 4 → (w : W) → TangentSpace I w} (he : IsLocalFrameOn I E ∞ e univ)
    {f : Fin 3 → (y : N) → TangentSpace J y} (hf : IsLocalFrameOn J E' ∞ f univ)
    {R : N → Matrix (Fin 4) (Fin 4) ℝ} (hR : ∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => R y i k)
    (hR' : ∀ y, R y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hΦ : ∀ (p : ℝ × N) i, 0 < p.1 → mfderiv (𝓘(ℝ, ℝ).prod J) I Φ p (cylinderFrame f i p) =
      ∑ k, R p.2 i k • e k (Φ p))
    {τ : W → ℝ} (hτc : Continuous τ) (hτ : ∀ p : ℝ × N, 0 < p.1 → τ (Φ p) = p.1)
    (hτ' : ∀ w, 0 < τ w → w ∈ Φ '' {p | 0 < p.1}) :
    ∃ j : OpenPartialHomeomorph (ℝ × b.Cover) a.Cover, ⇑j = liftTube h ∧
      IsProductEnd (ι → ℤˣ) (b.liftFrame f) (a.liftFrame e) (fun x => τ (a.proj x))
        (fun y => R (b.proj y)) j := by
  let K := 𝓘(ℝ, ℝ).prod J
  have h2 : ∀ p : ℝ × N, 0 < p.1 → Bijective (mfderiv K I Φ p) := fun p hp => by
    have h5 := isLocalFrameOn_matrix_smul he (A := R p.2) (by
      rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (hR' p.2)).2]
      exact isUnit_one)
    exact bijective_of_apply_eq ((isLocalFrameOn_cylinderFrame hf).generating (mem_univ p))
      (h5.linearIndependent (mem_univ (Φ p))) (h5.generating (mem_univ (Φ p)))
      (L := (mfderiv K I Φ p).toLinearMap) fun i => hΦ p i hp
  have h4 : ∀ c : ℝ, 0 < c → IsClosed (Φ '' {p | c ≤ p.1}) := fun c hc => by
    have h5 : Φ '' {p | c ≤ p.1} = {w | c ≤ τ w} := by
      ext w
      refine ⟨?_, fun hw => ?_⟩
      · rintro ⟨p, hp, rfl⟩
        exact (show c ≤ p.1 from hp).trans_eq (hτ p (hc.trans_le hp)).symm
      · obtain ⟨p, hp, rfl⟩ := hτ' w (hc.trans_le hw)
        exact ⟨p, (show c ≤ τ (Φ p) from hw).trans_eq (hτ p hp), rfl⟩
    rw [h5]
    exact isClosed_le continuous_const hτc
  have ht := isProductTube_liftTube h hs h1 h2 h3 h4
  obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := ht.exists_chart isOpen_Ioi
  have hj : ⇑j = liftTube h := funext hj3
  refine ⟨j, hj, hj1, ?_, hj4, hj5, fun i k => (hR i k).comp contMDiff_proj, fun y => hR' _,
    fun p i hp => ?_, fun p hp => ?_, fun g t y ht0 => ?_⟩
  · rw [hj2, image_liftTube h subset_rfl]
    ext x
    refine ⟨?_, fun hx => hτ' _ hx⟩
    rintro ⟨p, hp, hpx⟩
    show 0 < τ (a.proj x)
    rw [← hpx, hτ p hp]
    exact hp
  · rw [hj]
    refine (isInvertible_mfderiv_proj (I := I) (liftTube h p)).injective ?_
    refine (mfderiv_proj_liftTube h ht h1 hp _).trans ?_
    have h5 : mfderiv I I a.proj (liftTube h p)
        (∑ k, R (b.proj p.2) i k • a.liftFrame e k (liftTube h p)) =
          ∑ k, R (b.proj p.2) i k • e k (a.proj (liftTube h p)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, mfderiv_proj_liftFrame]
    rw [h5, proj_liftTube h hp]
    refine Eq.trans ?_ (hΦ (p.1, b.proj p.2) i hp)
    refine congrArg (mfderiv K I Φ (p.1, b.proj p.2)) ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Prod.ext rfl (map_zero (mfderiv J J b.proj p.2))
    · exact Prod.ext rfl (mfderiv_proj_liftFrame i p.2)
  · rw [hj, proj_liftTube h hp, hτ _ hp]
  · rw [hj]
    exact ht.smul g t y ht0

end FurtherProofs.PropertyP.RootData
