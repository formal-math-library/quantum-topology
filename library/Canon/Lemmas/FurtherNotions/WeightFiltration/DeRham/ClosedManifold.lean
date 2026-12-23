/-
The de Rham theorem on chains for manifolds without boundary.
-/
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DeRhamPeriods.Exhaustion
import Canon.Lemmas.Manifold.DeRhamPeriods.Naturality
import Canon.Lemmas.Manifold.LocalCohomology.Contraction
import Canon.Lemmas.SingularHomology.HomotopyBoundary
import Canon.Manifold.ModelChangeEuclidean

/-!
# Manifolds without boundary are determined by periods

A σ-compact manifold `M` without boundary, of any dimension, is a smooth retract of `[0, 1] × M`,
which is a manifold with boundary over the half-space.  Forms are pulled back and chains are pushed
forward along the two maps, so the de Rham theorem on chains for `[0, 1] × M`, with no condition on
the boundary, gives that for `M`.

## Main results

* `FurtherNotions.WeightFiltration.isPeriodDetermined_of_retract`
* `FurtherNotions.WeightFiltration.isPeriodDetermined_manifold`
-/

open Set SingularSubdivision Finsupp
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace FurtherNotions.WeightFiltration

open Manifold Manifold.DeRhamPeriods Manifold.LocalCohomology

section Retract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]
  {q : ℕ} {s : M → N} {p : N → M}

/-- The image of a smooth chain is smooth. -/
theorem push_mem_relSmoothChains_empty (hs : ContMDiff I J ∞ s) {c : SChain M q}
    (hc : c ∈ relSmoothChains I ∅ q) : push ⟨s, hs.continuous⟩ q c ∈ relSmoothChains J ∅ q := by
  classical
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  rcases hc hσ with h | h
  · exact Or.inl (SmoothSimplex.map hs (⟨σ, h⟩ : SmoothSimplex I M q)).2
  · exact (h ⟨stdSimplex.vertex 0, rfl⟩).elim

/-- The image of a smooth boundary is a smooth boundary. -/
theorem push_mem_relBoundaries_empty (hs : ContMDiff I J ∞ s) {c : SChain M q}
    (hc : c ∈ relBoundaries I ∅ univ q) :
    push ⟨s, hs.continuous⟩ q c ∈ relBoundaries J ∅ univ q := by
  obtain ⟨_, ⟨a, ha, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 hc
  have hr0 : r = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem fun σ hσ =>
    (hr.2 hσ ⟨stdSimplex.vertex 0, rfl⟩).2
  rw [hr0, add_zero, push_sbdry]
  refine sbdry_mem_relBoundaries ⟨?_, fun _ _ => subset_univ _⟩
  classical
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  exact (SmoothSimplex.map hs (⟨σ, ha.1 hσ⟩ : SmoothSimplex I M (q + 1))).2

/-- With no condition the closed forms are all closed forms. -/
theorem mem_cocyclesOn_unrestricted [IsManifold I ∞ M]
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} :
    η ∈ cocyclesOn (I := I) unrestricted univ q ↔ IsSmoothForm I η ∧ extDeriv I η = 0 :=
  ⟨fun h => ⟨isSmoothForm_of_forall_contDiffWithinAt fun x => (h.1 x (mem_univ x)).1,
    funext fun x => h.2 x (mem_univ x)⟩,
    fun h => ⟨fun x _ => ⟨h.1.contDiffWithinAt x, trivial⟩, fun x _ => congrFun h.2 x⟩⟩

variable [IsManifold I ∞ M] [IsManifold J ∞ N]
  {P : (q : ℕ) → (y : N) → Submodule ℝ (TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ)}

/-- **A smooth retract of a manifold determined by periods is determined by periods**, if there is
no condition on the forms. -/
theorem isPeriodDetermined_of_retract (hs : ContMDiff I J ∞ s) (hp : ContMDiff J I ∞ p)
    (hps : ∀ x, p (s x) = x) (hP : ∀ q y, P q y = ⊤)
    (h : IsPeriodDetermined P (∅ : Set N) univ) :
    IsPeriodDetermined (I := I) unrestricted (∅ : Set M) univ := by
  have hid : (⟨p, hp.continuous⟩ : C(N, M)).comp ⟨s, hs.continuous⟩ = ContinuousMap.id M :=
    ContinuousMap.ext hps
  refine ⟨fun q U hU hKU η hη hz => ?_, fun q U hU hKU c hc => ?_, fun U hU hKU => ?_⟩
  · -- a closed form with zero periods
    obtain rfl := univ_subset_iff.1 hKU
    refine ⟨univ, isOpen_univ, subset_rfl, subset_rfl, ?_⟩
    obtain ⟨hη, hd⟩ := mem_cocyclesOn_unrestricted.1 hη
    have hback : ∀ x, pullback I J s (pullback J I p η) x = η x := fun x => by
      rw [← pullback_comp (hp.mdifferentiable (by simp)) (hs.mdifferentiable (by simp)),
        show p ∘ s = id from funext hps, pullback_id]
    have hd' : extDeriv J (pullback J I p η) = 0 := by
      rw [extDeriv_pullback hη hp, hd, pullback_zero]
    have hex := h.mem_coboundariesOn_univ (q := q) (η := pullback J I p η)
      ⟨fun y _ => ⟨(hη.pullback hp).contDiffWithinAt y, by rw [hP]; trivial⟩,
        fun y _ => congrFun hd' y⟩ fun z hz' => by
        rw [← schainIntegral_push hp η (relCycles_le_smoothIn hz').1]
        exact hz _ (push_mem_relCycles hp (mapsTo_empty p ∅) hz')
    cases q with
    | zero =>
      intro x _
      rw [← hback, show pullback J I p η = 0 from funext fun y => hex y (mem_univ y), pullback_zero]
      rfl
    | succ q =>
      obtain ⟨α, hα, hαd⟩ := hex
      have hαs : IsSmoothForm J α :=
        isSmoothForm_of_forall_contDiffWithinAt fun y => (hα y (mem_univ y)).1
      refine ⟨pullback I J s α, fun x _ => ⟨(hαs.pullback hs).contDiffWithinAt x, trivial⟩,
        fun x _ => ?_⟩
      rw [extDeriv_pullback hαs hs, funext fun y => hαd y (mem_univ y), hback]
  · -- a function on chains that vanishes on boundaries
    obtain rfl := univ_subset_iff.1 hKU
    obtain ⟨W, -, hW, -, η, hη, hper⟩ := h.exists_form q univ isOpen_univ subset_rfl
      (c ∘ₗ push ⟨p, hp.continuous⟩ q) fun z hz => hc _ (push_mem_relBoundaries_empty hp hz)
    obtain rfl := univ_subset_iff.1 hW
    have hηs : IsSmoothForm J η :=
      isSmoothForm_of_forall_contDiffWithinAt fun y => (hη.1 y (mem_univ y)).1
    refine ⟨univ, isOpen_univ, subset_rfl, subset_rfl, pullback I J s η,
      mem_cocyclesOn_unrestricted.2 ⟨hηs.pullback hs, ?_⟩, fun z hz => ?_⟩
    · rw [extDeriv_pullback hηs hs, show extDeriv J η = 0 from funext fun y => hη.2 y (mem_univ y),
        pullback_zero]
    · rw [← schainIntegral_push hs η (relCycles_le_smoothIn hz).1,
        hper _ (push_mem_relCycles hs (mapsTo_empty s ∅) hz), LinearMap.comp_apply, push_push,
        hid, push_id]
  · -- a chain with smooth boundary
    obtain rfl := univ_subset_iff.1 hKU
    refine ⟨univ, isOpen_univ, subset_rfl, subset_rfl, fun k c _ hcd => ?_⟩
    obtain ⟨w, hw⟩ := h.exists_sbdry_add_mem (c := push ⟨s, hs.continuous⟩ (k + 1) c) (by
      rw [← push_sbdry]
      exact push_mem_relSmoothChains_empty hs hcd)
    refine ⟨push ⟨p, hp.continuous⟩ (k + 2) w,
      ⟨fun _ _ => subset_univ _, fun _ _ => mem_univ _⟩, ?_⟩
    have := push_mem_relSmoothChains_empty hp hw
    rwa [map_add, push_push, hid, push_id, push_sbdry] at this

end Retract

/-- **A σ-compact manifold without boundary, of any dimension, is determined by periods.** -/
theorem isPeriodDetermined_manifold {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [SigmaCompactSpace M] : IsPeriodDetermined (I := 𝓡 n) unrestricted (∅ : Set M) univ := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set Φ := ProdOverHalfSpace.diffeomorph n (Icc (0 : ℝ) 1 × M) ∞
  have hT (q : ℕ) (y : ProdOverHalfSpace n (Icc (0 : ℝ) 1 × M)) :
      tangentialZero (n := n + 1) ∅ q y = ⊤ := eq_top_iff.2 fun a _ h => h.elim
  have : SigmaCompactSpace (ProdOverHalfSpace n (Icc (0 : ℝ) 1 × M)) :=
    inferInstanceAs (SigmaCompactSpace (Icc (0 : ℝ) 1 × M))
  exact isPeriodDetermined_of_retract (J := 𝓡∂ (n + 1))
    (s := fun x => Φ (0, x)) (p := fun y => (Φ.symm y).2)
    (Φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
    (contMDiff_snd.comp Φ.symm.contMDiff) (fun x => by rw [Φ.symm_apply_apply]) hT
    (isPeriodDetermined_univ_of_sigmaCompactSpace isClosed_empty (empty_subset _) fun _ h => h.elim)

end FurtherNotions.WeightFiltration
