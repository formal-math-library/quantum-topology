/-
Functionals on the sections along a disc that are carried by one of its sheets.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.SheetReading

/-!
# Functionals carried by a sheet

A disc in a symmetric product is, off the diagonal, a family of sheets in the surface.  A
functional on the sections along it is carried by a sheet near a point if it kills the sections that
do not move this sheet.

## Main definitions

* `FurtherProofs.FloerNaturality.FixesPoint`: a tangent vector at a tuple fixes one of its points.
* `FurtherProofs.FloerNaturality.IsCarried`: the functional is carried by the sheet at a point.

## Main results

* `FurtherProofs.FloerNaturality.IsSheetReading.isCarried_iff`: in coordinates of the sheet and of
  the other points it kills an invariant block.
-/

open MeasureTheory Set Filter Topology SymmetricProductSpace HeegaardFloer Metric
open FloerAnalysis FloerAnalysis.GLUB FloerAnalysis.TR
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {m : ℕ}
  {p : ℝ≥0∞}

/-- The tangent vector `v` at the tuple `y` fixes its point `e`: it comes from a motion of the other
points. -/
def FixesPoint (e : S) (y : SymmetricProductSpace S (m + 1)) (v : Fin (m + 1) → ℂ) : Prop :=
  ∃ x : SymmetricProductSpace S m, appendPoint (x, e) = y ∧
    ∃ a : Fin m → ℂ, appendDeriv (x, e) (a, 0) = v

/-- The functional `l` on the sections along `u = Φ (·, ξ)` is carried by the sheet of `u` at the
point `e` of `u q`: near `q` it kills the sections that fix the points near `e`. -/
def IsCarried (Φ : (ℝ × ℝ) × (Fin (m + 1) → ℂ) → SymmetricProductSpace S (m + 1))
    (ξ : ℝ × ℝ → Fin (m + 1) → ℂ) (u : ℝ × ℝ → SymmetricProductSpace S (m + 1))
    (l : Lp (Fin (m + 1) → ℂ) p (volume.restrict strip) → ℝ) (q : ℝ × ℝ) (e : S) : Prop :=
  ∀ M ∈ 𝓝 e, ∃ N ∈ 𝓝 q, ∀ f : ℝ × ℝ → Fin (m + 1) → ℂ, Continuous f → HasCompactSupport f →
    tsupport f ⊆ N → (∀ q' ∈ N, ∀ e' ∈ M, e' ∈ points (u q') →
      FixesPoint e' (u q') (fibreDeriv Φ (q', ξ q') (f q'))) →
    ∀ hm : MemLp f p (volume.restrict strip), l (hm.toLp f) = 0

variable {J : EndomorphismPath 𝓘(ℝ, Fin (m + 1) → ℂ) (SymmetricProductSpace S (m + 1))}
  {φ : OpenPartialHomeomorph (SymmetricProductSpace S m) (Fin m → ℂ)}
  {ψ : OpenPartialHomeomorph S ℂ}
  {K : ℝ × (Fin m → ℂ) × ℂ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}

/-- A tangent vector in the coordinates of a sheet fixes this sheet if its component vanishes. -/
theorem IsBlockChart.fixesPoint_iff (h : IsBlockChart J φ ψ K) {z : (Fin m → ℂ) × ℂ}
    (hz : z ∈ φ.target ×ˢ ψ.target) {v : Fin m → ℂ} {τ : ℂ} :
    FixesPoint (ψ.symm z.2) (tupleOf φ ψ z) (flatDeriv (tupleOf φ ψ) z (v, τ)) ↔ τ = 0 := by
  obtain ⟨hφ, hψ⟩ := h.mdifferentiable
  constructor
  · rintro ⟨x, hx, a, ha⟩
    have hxz : x = φ.symm z.1 := by
      have h1 := congrArg points hx
      rw [tupleOf, points_appendPoint, points_appendPoint] at h1
      exact SymmetricProductSpace.ext ((Multiset.cons_inj_right _).1 h1)
    subst hxz
    have h1 := (bijective_mfderiv_appendPoint_real (p := (φ.symm z.1, ψ.symm z.2))
      (h.notMem _ (φ.map_target hz.1) _ (ψ.map_target hz.2))).1
        (ha.trans (h.flatDeriv_tupleOf hz v τ))
    exact (hψ.symm.mfderiv_bijective hz.2).1 ((congrArg Prod.snd h1).symm.trans (map_zero _).symm)
  · rintro rfl
    refine ⟨φ.symm z.1, rfl, (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) φ.symm z.1 v : Fin m → ℂ),
      Eq.trans ?_ (h.flatDeriv_tupleOf hz v 0).symm⟩
    exact congrArg (appendDeriv (φ.symm z.1, ψ.symm z.2)) (Prod.ext rfl (map_zero _).symm)

/-- The coordinates of a map of the strip through those of a sheet `b` and of the other points
`v`. -/
structure IsSheetReading
    (J : EndomorphismPath 𝓘(ℝ, Fin (m + 1) → ℂ) (SymmetricProductSpace S (m + 1)))
    (u : ℝ × ℝ → SymmetricProductSpace S (m + 1))
    (φ : OpenPartialHomeomorph (SymmetricProductSpace S m) (Fin m → ℂ))
    (ψ : OpenPartialHomeomorph S ℂ) (K : ℝ × (Fin m → ℂ) × ℂ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ))
    (v : ℝ × ℝ → SymmetricProductSpace S m) (b : ℝ × ℝ → S) (O : Set (ℝ × ℝ)) : Prop where
  isBlockChart : IsBlockChart J φ ψ K
  mem : ∀ q ∈ O, v q ∈ φ.source ∧ b q ∈ ψ.source ∧ appendPoint (v q, b q) = u q
  continuousOn : ContinuousOn v O ∧ ContinuousOn b O
  isReading : IsDiscReading J u (tupleOf φ ψ) (fun q => (φ (v q), ψ (b q))) (blockPath K) O

variable {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (m + 1))}
  {v : ℝ × ℝ → SymmetricProductSpace S m} {b : ℝ × ℝ → S} {O : Set (ℝ × ℝ)} [Fact (1 ≤ p)]
  {Tα Tβ : Set (SymmetricProductSpace S (m + 1))} {x y : SymmetricProductSpace S (m + 1)}
  {Φ : (ℝ × ℝ) × (Fin (m + 1) → ℂ) → SymmetricProductSpace S (m + 1)}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S (m + 1) → Fin (m + 1) → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin (m + 1) → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S (m + 1))} {ρ R : ℝ} {ξ : StripSections (m + 1) p}
  {l : Lp (Fin (m + 1) → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A tuple is one of its points added to the others. -/
theorem exists_appendPoint_eq {y : SymmetricProductSpace S (m + 1)} {e : S} (he : e ∈ points y) :
    ∃ x : SymmetricProductSpace S m, appendPoint (x, e) = y := by
  obtain ⟨q, rfl⟩ := mk_surjective y
  obtain ⟨k, rfl⟩ := mem_points_mk.1 he
  refine ⟨mk (q ∘ k.succAbove), ?_⟩
  rw [appendPoint_mk]
  refine (mk_eq_mk_iff _ _).2 ⟨k.cycleRange, ?_⟩
  rw [Fin.cons_comp_cycleRange]
  exact (Fin.insertNth_self_removeNth k q).symm

/-- The zero vector fixes every point. -/
theorem fixesPoint_zero {y : SymmetricProductSpace S (m + 1)} {e : S} (he : e ∈ points y) :
    FixesPoint e y 0 := by
  obtain ⟨x, hx⟩ := exists_appendPoint_eq he
  exact ⟨x, hx, 0, map_zero (appendDeriv (x, e))⟩

/-- A family of linear maps that is continuous near the support of a map gives a continuous map. -/
theorem continuous_apply_of_tsupport {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    {F : ℝ × ℝ → E₁ →L[ℝ] E₂} (hF : ContinuousOn F O) {f : ℝ × ℝ → E₁} (hf : Continuous f)
    (hs : tsupport f ⊆ O) : Continuous (fun q => F q (f q)) ∧
      tsupport (fun q => F q (f q)) ⊆ tsupport f := by
  have h0 : ∀ q ∉ tsupport f, ∀ᶠ q' in 𝓝 q, F q' (f q') = 0 := fun q hq => by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hq] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, map_zero]
  refine ⟨continuous_iff_continuousAt.2 fun q => ?_, closure_minimal (fun q hq => ?_)
    (isClosed_tsupport f)⟩
  · by_cases hq : q ∈ tsupport f
    · exact (hF.continuousAt (hO.mem_nhds (hs hq))).clm_apply hf.continuousAt
    · refine (continuousAt_const (y := (0 : E₂))).congr ?_
      filter_upwards [h0 q hq] with y hy using hy.symm
  · by_contra hn
    exact hq (h0 q hn).self_of_nhds

/-- The frame of the reading by a sheet is invertible. -/
theorem IsSheetReading.isInvertible (h : IsSheetReading J (stripForm u) φ ψ K v b O)
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hsec : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ} (hq : q ∈ O) :
    (readingFrame Ψ (tupleOf φ ψ) (fun q => (φ (v q), ψ (b q))) q).IsInvertible := by
  set F := readingFrame Ψ (tupleOf φ ψ) (fun q => (φ (v q), ψ (b q))) q
  have hinj : Function.Injective F := fun a a' he => by
    refine h.isReading.injective q hq ?_
    rw [← h.isReading.fibreDeriv_readingFrame hΦ hsec hq,
      ← h.isReading.fibreDeriv_readingFrame hΦ hsec hq]
    exact congrArg _ he
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq (F : (Fin m → ℂ) × ℂ →ₗ[ℝ] (Fin (m + 1) → ℂ)) hinj
    ?_).toContinuousLinearEquiv, rfl⟩
  simp [Module.finrank_prod, Module.finrank_pi_fintype]
  ring

/-- **A functional is carried by a sheet when it kills the block of the other points.** -/
theorem IsSheetReading.isCarried_iff (h : IsSheetReading J (stripForm u) φ ψ K v b O)
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hsec : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ} (hq : q ∈ O) :
    IsCarried Φ (CR.rep ξ) (stripForm u) l q (b q) ↔
      KillsBlock l (blockFrame Ψ (tupleOf φ ψ) fun q => (φ (v q), ψ (b q))) q := by
  have hO := h.isReading.isOpen
  have htgt : ∀ q ∈ O, (φ (v q), ψ (b q)) ∈ φ.target ×ˢ ψ.target := fun q hq =>
    ⟨φ.map_source (h.mem q hq).1, ψ.map_source (h.mem q hq).2.1⟩
  have hfix : ∀ q' ∈ O, ∀ (a : Fin m → ℂ) (τ : ℂ), FixesPoint (b q') (stripForm u q')
      (fibreDeriv Φ (q', CR.rep ξ q')
        (readingFrame Ψ (tupleOf φ ψ) (fun q => (φ (v q), ψ (b q))) q' (a, τ))) ↔ τ = 0 := by
    intro q' hq' a τ
    rw [h.isReading.fibreDeriv_readingFrame hΦ hsec hq', ← h.isReading.apply_eq q' hq']
    have h1 := h.isBlockChart.fixesPoint_iff (htgt q' hq') (v := a) (τ := τ)
    rwa [ψ.left_inv (h.mem q' hq').2.1] at h1
  have hF := (h.isReading.contDiffOn_readingFrame hΦ hsec).continuousOn
  constructor
  · intro hc
    obtain ⟨N, hN, hl⟩ := hc _ (ψ.open_source.mem_nhds (h.mem q hq).2.1)
    refine ⟨N ∩ O, inter_mem hN (hO.mem_nhds hq), fun f hf hfc hfs hm => ?_⟩
    obtain ⟨h1, h2⟩ := continuous_apply_of_tsupport hO (hF.clm_comp
      (continuousOn_const (c := ContinuousLinearMap.inl ℝ (Fin m → ℂ) ℂ))) hf
      (hfs.trans inter_subset_right)
    refine hl _ h1 (hfc.of_isClosed_subset (isClosed_tsupport _) h2)
      (h2.trans (hfs.trans inter_subset_left)) (fun q' hq' e' he' hp' => ?_) hm
    by_cases hq'O : q' ∈ O
    · obtain ⟨h3, h4, h5⟩ := h.mem q' hq'O
      rw [← h5, points_appendPoint, Multiset.mem_cons] at hp'
      rw [hp'.resolve_right (h.isBlockChart.notMem _ h3 _ he')]
      exact (hfix q' hq'O _ 0).2 rfl
    · have h3 : f q' = 0 := image_eq_zero_of_notMem_tsupport fun h => hq'O (hfs h).2
      simp only [h3, map_zero]
      exact fixesPoint_zero hp'
  · rintro ⟨N, hN, hl⟩ M hM
    have hb : b ⁻¹' M ∈ 𝓝 q := (h.continuousOn.2.continuousAt (hO.mem_nhds hq)).preimage_mem_nhds hM
    refine ⟨N ∩ O ∩ b ⁻¹' M, inter_mem (inter_mem hN (hO.mem_nhds hq)) hb,
      fun f hf hfc hfs hfx hm => ?_⟩
    have hfO : tsupport f ⊆ O := fun q' hq' => (hfs hq').1.2
    have hinv : ContinuousOn (fun q => (ContinuousLinearMap.fst ℝ (Fin m → ℂ) ℂ).comp
        (readingFrame Ψ (tupleOf φ ψ) (fun q => (φ (v q), ψ (b q))) q).inverse) O := fun q' hq' =>
      (continuousAt_const.clm_comp (ContinuousAt.comp (g := ContinuousLinearMap.inverse)
        ((h.isInvertible hΦ hsec hq').contDiffAt_map_inverse (n := (0 : WithTop ℕ∞))).continuousAt
        (hF.continuousAt (hO.mem_nhds hq')))).continuousWithinAt
    obtain ⟨h1, h2⟩ := continuous_apply_of_tsupport hO hinv hf hfO
    have heq : f = fun q' => blockFrame Ψ (tupleOf φ ψ) (fun q => (φ (v q), ψ (b q))) q'
        ((ContinuousLinearMap.fst ℝ (Fin m → ℂ) ℂ).comp
          (readingFrame Ψ (tupleOf φ ψ) (fun q => (φ (v q), ψ (b q))) q').inverse (f q')) := by
      funext q'
      by_cases hq' : q' ∈ tsupport f
      · have h3 := (h.isInvertible hΦ hsec (hfO hq')).self_apply_inverse (f q')
        obtain ⟨-, -, h5⟩ := h.mem q' (hfO hq')
        have h4 := hfx q' (hfs hq') (b q') (hfs hq').2 (by
          rw [← h5, points_appendPoint]
          exact Multiset.mem_cons_self _ _)
        rw [← h3] at h4
        have h6 := (hfix q' (hfO hq') _ _).1 h4
        refine h3.symm.trans (congrArg _ (Prod.ext rfl h6))
      · rw [image_eq_zero_of_notMem_tsupport hq', map_zero, map_zero]
    have hm' := heq ▸ hm
    rw [MemLp.toLp_congr hm hm' (.of_forall fun q => congrFun heq q)]
    exact hl _ h1 (hfc.of_isClosed_subset (isClosed_tsupport _) h2)
      (h2.trans fun q' hq' => (hfs hq').1.1) hm'

end FurtherProofs.FloerNaturality

end
