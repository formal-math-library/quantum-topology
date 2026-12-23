/-
Dots that turn are regular for generic structures of the total space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.GenericDots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalDot
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalRegular

/-!
# Regular dots that turn

In the region of rest the dots of the total space are conditions on the slopes of lines.  So they
are regular for almost all slopes and generic structures.

## Main results

* `SeidelSmith.form_turningLine_eq`: where the angle is zero and does not change, the derivative is
  that of the slope.
* `SymplecticKhovanov.IsPoleTarget.exists_isGδ_dense_isRegularAt`: conditions in the manifold are
  regular away from the region of rest.
* `SymplecticKhovanov.IsPoleTarget.exists_isTotalStructure_turningLine`: some slopes and a structure
  for which the dots are regular.
-/

open EmbeddedKahler FloerAnalysis Function HeegaardFloer MeasureTheory Metric SeidelSmith Set
open FloerAnalysis.Orientation (IsTamedPath)
open Manifold.IsChartExtension (restrictPath)
open FurtherProofs.SeidelSmith
open scoped ContDiff ENNReal Manifold

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

namespace SeidelSmith

/-- A variable that is zero and does not change to first order does not enter the derivative. -/
theorem derivAt_comp_prodMk_of_eq_zero {E E' X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace X] [ChartedSpace E X]
    {F : ℝ × E' → ℂ} {f : X → ℝ} {g : X → E'} {p : X} (hF : DifferentiableAt ℝ F (0, g p))
    (h0 : f p = 0) (hf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p 0)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') g p) :
    derivAt (E := E) (fun q => F (f q, g q)) p = derivAt (E := E) (fun q => F (0, g q)) p := by
  have key {f : X → ℝ} (h0 : f p = 0) (hf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p 0) :
      HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun q => F (f q, g q)) p
        ((fderiv ℝ F (0, g p)).comp ((0 : E →L[ℝ] ℝ).prod (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') g p))) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E') (fun q => (f q, g q)) p _ :=
      ⟨hf.1.prodMk hg.hasMFDerivAt.1, hf.2.prodMk hg.hasMFDerivAt.2⟩
    exact HasMFDerivAt.comp (g := F) p (h0 ▸ hF.hasFDerivAt.hasMFDerivAt) h1
  exact (key h0 hf).mfderiv.trans (key rfl (hasMFDerivAt_const (0 : ℝ) p)).mfderiv.symm

variable {d b : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace B] [ChartedSpace (Fin b → ℂ) B] {v : M → Matrix (Fin 2) (Fin 2) ℂ}
  {hv : ∀ i j, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x i j} {c : ℂ} {k : B → ℝ}
  {hk : ContMDiff 𝓘(ℝ, Fin b → ℂ) 𝓘(ℝ, ℝ) ∞ k} {p : M × B}

/-- Where the angle is zero and does not change to first order, the derivative of the condition is
that of the slope. -/
theorem form_turningLine_eq (hS : ∀ x, v x ∈ singularMatrices)
    (hp : p ∈ (turningLine v hv c hk).fibre 0) (h0 : k p.2 = 0)
    (h0' : HasMFDerivAt 𝓘(ℝ, Fin b → ℂ) 𝓘(ℝ, ℝ) k p.2 0) : (turningLine v hv c hk).form p =
      ((lineCondition v hv).comap (d := d + b) (contMDiff_fst.comp contMDiff_ofJoined)).form p := by
  have hk₀ : ContMDiff 𝓘(ℝ, Fin b → ℂ) 𝓘(ℝ, ℝ) ∞ fun _ : B => (0 : ℝ) := contMDiff_const
  have hp₁ : p.1 ∈ (lineCondition v hv).source := (mem_source_turningLine_iff hv h0).1 hp.1
  have hp₀ : p ∈ (turningLine v hv c hk₀).fibre 0 :=
    ⟨(mem_source_turningLine_iff hv rfl).2 hp₁, (toFun_turningLine hv rfl hp₁).trans
      ((toFun_turningLine hv h0 hp₁).symm.trans hp.2)⟩
  refine Eq.trans ?_ (PointCondition.form_eq_of_sub_eq (h := turningLine v hv c hk₀) (c := 0)
    (c' := c) (fun q hq => (sub_zero _).trans (toFun_turningLine hv rfl hq)) hp₁)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hp₁
  have key {k : B → ℝ} (hk : ContMDiff 𝓘(ℝ, Fin b → ℂ) 𝓘(ℝ, ℝ) ∞ k)
      (hp : p ∈ (turningLine v hv c hk).fibre 0) (h0 : k p.2 = 0) (w : Fin (d + b) → ℂ) :
      derivAt (E := Fin (d + b) → ℂ) (fun q : M × B => (turnedMatrix c (k q.2) * v q.1) 1 j) p w =
        v p.1 0 j * (turningLine v hv c hk).form p w := by
    refine (derivAt_eq_mul_form (contMDiff_turnedMatrix_mul v hv c hk)
      (fun p => turnedMatrix_mul_mem (hS p.1) c _) hp j).trans (congrArg (· * _) ?_)
    simp [turnedMatrix_mul_zero, h0]
  have h (i) : MDifferentiableAt 𝓘(ℝ, Fin (d + b) → ℂ) 𝓘(ℝ, ℂ) (fun q : M × B => v q.1 i j) p :=
    (((hv i j).comp (contMDiff_fst.comp contMDiff_ofJoined)) p).mdifferentiableAt (by simp)
  have h1 : HasMFDerivAt 𝓘(ℝ, Fin (d + b) → ℂ) 𝓘(ℝ, ℝ) (k ∘ Prod.snd : M × B → ℝ) p 0 := by
    have h2 : MDifferentiableAt 𝓘(ℝ, Fin (d + b) → ℂ) 𝓘(ℝ, Fin b → ℂ) (Prod.snd : M × B → B) p :=
      (contMDiff_snd.comp (contMDiff_ofJoined (d := d) (n := b)) p).mdifferentiableAt
        (n := ∞) (by simp)
    simpa using h0'.comp p h2.hasMFDerivAt
  have h2 : derivAt (E := Fin (d + b) → ℂ)
      (fun q : M × B => (turnedMatrix c (k q.2) * v q.1) 1 j) p =
        derivAt (E := Fin (d + b) → ℂ) (fun q : M × B => (turnedMatrix c 0 * v q.1) 1 j) p := by
    have h3 (κ : M × B → ℝ) : (fun q : M × B => (turnedMatrix c (κ q) * v q.1) 1 j) = fun q =>
        Real.sin (κ q) * v q.1 0 j + Real.cos (κ q) * (v q.1 1 j - c * v q.1 0 j) :=
      funext fun q => turnedMatrix_mul_one ..
    refine (congrArg (derivAt · p) (h3 fun q => k q.2)).trans
      (Eq.trans ?_ (congrArg (derivAt · p) (h3 fun _ => 0)).symm)
    refine derivAt_comp_prodMk_of_eq_zero (F := fun z : ℝ × ℂ × ℂ =>
      (Real.sin z.1 : ℂ) * z.2.1 + Real.cos z.1 * (z.2.2 - c * z.2.1))
      (g := fun q : M × B => (v q.1 0 j, v q.1 1 j)) ?_ h0 h1 ((h 0).prodMk_space (h 1))
    have h4 : Differentiable ℝ fun z : ℝ × ℂ × ℂ => (Real.sin z.1 : ℂ) :=
      Complex.ofRealCLM.differentiable.comp (Real.differentiable_sin.comp differentiable_fst)
    have h5 : Differentiable ℝ fun z : ℝ × ℂ × ℂ => (Real.cos z.1 : ℂ) :=
      Complex.ofRealCLM.differentiable.comp (Real.differentiable_cos.comp differentiable_fst)
    fun_prop
  exact ContinuousLinearMap.ext fun w => mul_left_cancel₀ hj
    ((key hk hp h0 w).symm.trans ((DFunLike.congr_fun h2 w).trans (key hk₀ hp₀ rfl w)))

end SeidelSmith

namespace SymplecticKhovanov

/-- In the region of rest the slope does not turn. -/
theorem dotAngle_of_mem_restRegion {ζ : PlanePair} (h : ζ ∈ restRegion) :
    dotAngle ζ = 0 ∧ HasMFDerivAt 𝓘(ℝ, Fin (1 + 1) → ℂ) 𝓘(ℝ, ℝ) dotAngle ζ 0 := by
  let ψ (t : ℝ) : ℝ := Real.pi / 2 * Real.smoothTransition (2 * t)
  have h0 : bigonFunction (fun z => Real.smoothTransition ((4 - 64 * z.im ^ 2) / 3)) ζ = 0 := by
    refine bigonFunction_eq_zero ?_
    obtain h | h | h := h
    exacts [.inl (by linarith), .inr (.inl (le_abs.2 (.inl h))),
      .inr (.inl (le_abs.2 (.inr (by linarith [h.2]))))]
  have h1 : ψ 0 = 0 := by simp [ψ, Real.smoothTransition.zero]
  have h2 : DifferentiableAt ℝ ψ 0 :=
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul
      contDiff_id))).differentiable (n := ∞) (by simp)) 0
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ψ 0 0 := by
    have h4 : IsLocalMin ψ 0 := .of_forall fun t => h1.le.trans
      (mul_nonneg (by positivity) (Real.smoothTransition.nonneg _))
    exact h4.fderiv_eq_zero ▸ h2.hasFDerivAt.hasMFDerivAt
  have key {f : PlanePair → ℝ} (hf0 : f ζ = 0)
      (hf : MDifferentiableAt 𝓘(ℝ, Fin (1 + 1) → ℂ) 𝓘(ℝ, ℝ) f ζ) :
      HasMFDerivAt 𝓘(ℝ, Fin (1 + 1) → ℂ) 𝓘(ℝ, ℝ) (ψ ∘ f) ζ 0 :=
    (HasMFDerivAt.comp ζ (hf0.symm ▸ h3) hf.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.zero_comp _)
  exact ⟨(congrArg ψ h0).trans h1,
    key h0 ((contMDiff_bigonFunction contDiff_dotHeight ζ).mdifferentiableAt (by simp))⟩

namespace IsPoleTarget

variable {n N : ℕ} {M P X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P] [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [T2Space X] [SecondCountableTopology X] {ι : M → Slice n}
  {κ : P → Slice n} {j : M → X} {i : P → X} (h : IsPoleTarget ι κ j i)
  (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ) [Nonempty M]
  {L₀ : Set M} {V : Set (M × (Fin N → ℂ))}
  (hT : IsStraightPair (d := 2 * n + N) (L₀ ×ˢ antidiagonal N) V) (hL₀ : IsCompact L₀)
  (hV : IsClosed V) (hVc : ∃ C, IsCompact C ∧ ∀ p ∈ V, p.1 ∈ C)
  (hfin : ((L₀ ×ˢ antidiagonal N) ∩ V).Finite)
  {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
  (hJ : ∀ ζ, IsTamedPath (L₀ ×ˢ antidiagonal N) V (J ζ))
  {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
  {A₀ : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
  {R ρ c δ ε : ℝ} (hO : startRegion N ι j R ρ c δ ε ⊆ O) (hR : ∀ m ∈ L₀, ‖ι m‖ < R)
  (hρ : ∀ x y u, IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
    (movingSet (fun _ => id) (Prod.map j id '' V)) A₀ x y u →
      ∀ t k, ‖(stripForm u (1, t)).1.2 k‖ < ρ)
  (hc : δ ^ 2 < 2 * c ^ 2) (hε : 0 < ε)

include h hι hκ hT hL₀ hV hVc hfin hJ hO hR hρ hc hε

/-- **Conditions in the manifold** are cut out transversally for generic structures of the total
space at the discs that leave the region of rest. -/
theorem exists_isGδ_dense_isRegularAt
    {H : PointCondition (2 * n + N + (1 + 1)) ((M × (Fin N → ℂ)) × PlanePair)}
    (hH : ∀ q ∈ H.fibre 0, ∀ z : ℂ, ∃ v ∈ verticalVectors (2 * n + N) (1 + 1), H.form q v = z) :
    ∃ G : Set (shearedOff (fun ζ => (isChartExtension_prodMap (B := Fin N → ℂ)
        h.isChartExtension).extendPath (J ζ)) O (startRegion N ι j R ρ c δ ε) A₀),
      IsGδ G ∧ Dense G ∧ ∀ A ∈ G, ∀ x y u, IsDiscBetween (restingSet (L₀ ×ˢ antidiagonal N))
        (movingSet (fun _ => id) V) (restrictPath (Prod.map (Prod.map j id) id) A.1) x y u →
          (∃ z, (u z).2 ∉ restRegion) → stripForm u PointCondition.centre ∈ H.fibre 0 →
            H.IsRegularAt 4 (restingSet (L₀ ×ˢ antidiagonal N)) (movingSet (fun _ => id) V)
              (restrictPath (Prod.map (Prod.map j id) id) A.1) x y u := by
  have hj := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hj
  have : T2Space M := h.isChartExtension.isOpenEmbedding.isEmbedding.t2Space
  obtain ⟨H', hfib, hform⟩ : ∃ H' : PointCondition (2 * n + N + (1 + 1))
      ((X × (Fin N → ℂ)) × PlanePair), H'.fibre 0 = Prod.map (Prod.map j id) id '' H.fibre 0 ∧
        ∀ q ∈ H.source, H'.form (Prod.map (Prod.map j id) id q) = H.form q :=
    ⟨H.extend hj', H.fibre_extend hj' 0, fun q hq => H.form_extend hj' hq⟩
  obtain ⟨G, hG, hGd, hGr⟩ := h.exists_isGδ_dense_areRegularAt hι hκ hT hL₀ hV hVc hfin hJ hO hR hρ
    hc hε (I := Unit) (H := fun _ => H') fun q hq z => by
      obtain ⟨q, hq', rfl⟩ := hfib.le (hq ())
      obtain ⟨v, hv, hvz⟩ := hH q hq' (z ())
      exact ⟨v, hv, fun _ => (hform q hq'.1).symm ▸ hvz⟩
  refine ⟨G, hG, hGd, fun A hA x y u hu ⟨ζ, hζ⟩ huz => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : C((M × (Fin N → ℂ)) × PlanePair, (X × (Fin N → ℂ)) × PlanePair),
    ⇑k = Prod.map (Prod.map j id) id := ⟨⟨_, hj'.isOpenEmbedding.continuous⟩, rfl⟩
  have hAt := A.2.1.isTamedPath_extendPath hj hJ
  have hAt' := A.2.1.restrict.isTamedPath_planes hJ
  replace hform := hform _ huz.1
  replace hfib := hfib.ge (mem_image_of_mem _ huz)
  replace hGr := hGr A hA
  rw [← image_restingSet, ← image_movingSet, ← hk] at hAt hGr
  rw [← hk] at hj' hAt' hu hform hfib ⊢
  have hi := hj'.isOpenEmbedding.injective
  have hu' := isDiscBetween_of_isWhitneyDisk (x := k x) (y := k y) (u := k.comp u)
    (Tα := k '' restingSet (L₀ ×ˢ antidiagonal N)) (Tβ := k '' movingSet (fun _ => id) V)
    ((isWhitneyDisk_comp_iff hi).2 (by
      rw [preimage_image_eq _ hi, preimage_image_eq _ hi]
      exact hu.isWhitneyDisk)) ((isHolomorphicDisk_comp_iff hj'.isSmoothEmbedding
        hj'.intertwinesPaths_restrictPath).2 hu.isHolomorphicDisk)
  refine (PointCondition.isRegularAt_comp_iff hj' (isStraightPair_planes hT) hAt hAt' (by norm_num)
    (by norm_num) hu hform).1 ((hGr _ _ _ hu' ⟨ζ, ?_⟩ fun _ => ?_).isRegularAt ())
  · rwa [ContinuousMap.comp_apply, hk]
  · rwa [show stripForm (k.comp u) _ = k (stripForm u _) from
      MaslovTransport.diskExtension_comp _ u _]

omit hT hL₀ hV hVc hfin hJ hO hR hρ hc hε in
/-- **Dots that turn are regular** for some slopes and a structure of the total space for which the
pair is compared with itself. -/
theorem exists_isTotalStructure_turningLine [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω M] {s : ℝ}
    {hs : 0 < s} {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    (hA : IsTotalStructure h.isChartExtension ι s R ρ J O A)
    {η : Slice n → Slice n [⋀^Fin (2 * n)]→ₗ[ℂ] ℂ} {deg : M × (Fin N → ℂ) → ℤ}
    (hP : IsShiftedPair hs hι η L₀ V deg) (hρ : 5 ≤ ρ) (hL₀ : ∀ m ∈ L₀, ‖ι m‖ < R)
    (hV : ∀ p ∈ V, ‖ι p.1‖ ≤ R) (h₀ : IsRegularFor (J 0) (L₀ ×ˢ antidiagonal N) V)
    (h₁ : IsRegularFor (J 1) (L₀ ×ˢ antidiagonal N) V) {Q : Type*} [Finite Q]
    {v : Q → M → Matrix (Fin 2) (Fin 2) ℂ}
    (hv : ∀ q a b, ContMDiff 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v q x a b)
    (hS : ∀ q x, v q x ∈ singularMatrices)
    (hconj : ∀ q (x : M) (T : Matrix (Fin 2) (Fin 2) ℂ), ∃ w : Fin (2 * n) → ℂ, ∀ a b,
      derivAt (E := Fin (2 * n) → ℂ) (fun x => v q x a b) x w = (T * v q x - v q x * T) a b) :
    ∃ (c : Q → ℂ) (B : _), IsTotalStructure h.isChartExtension ι s R (ρ + 1) J
        (O ∪ startRegion N ι j R (ρ + 1) (1 / 4) (1 / 8) (1 / 4)) B ∧
      IsComparison J (fun _ => id) (L₀ ×ˢ antidiagonal N) V (fun _ => deg)
        (restrictPath (Prod.map (Prod.map j id) id) B) ∧
      ∀ q, (turningLine (fun p : M × (Fin N → ℂ) => v q p.1) (contMDiff_comp_fst (hv q)) (c q)
        contMDiff_dotAngle).IsRegularValue 4 (restingSet (L₀ ×ˢ antidiagonal N))
          (movingSet (fun _ => id) V) (restrictPath (Prod.map (Prod.map j id) id) B) 0 := by
  set U := startRegion N ι j R (ρ + 1) (1 / 4) (1 / 8) (1 / 4)
  have hJ (ζ : PlanePair) := hA.isTamedPath_family hP (bend ζ)
  have hρ' : ∀ x y u, IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A x y u →
        ∀ t k, ‖(stripForm u (1, t)).1.2 k‖ < ρ + 1 := fun x y u hu t k => by
    rw [← StripPath.stripArc_eq_stripForm u t ⟨1, right_mem_Icc.2 zero_le_one⟩]
    exact (hA.norm_plane_le hP hρ hu _ k).trans_lt (lt_add_one ρ)
  obtain ⟨G, hG, hGd, hGr⟩ := h.exists_isGδ_dense_isTotalStructure hκ hA hP hρ le_rfl hL₀
    (O' := O ∪ U) subset_union_right
  have hj := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hX := h.isAlmostComplexPath_complexStructurePath hι hκ
  have : BaireSpace (shearedOff (fun ζ => hj.extendPath (J (bend ζ))) (O ∪ U) U A) :=
    baireSpace_shearedOff
  have : Nonempty (shearedOff (fun ζ => hj.extendPath (J (bend ζ))) (O ∪ U) U A) :=
    ⟨A, hA.isSuspension.mono subset_union_left, fun _ _ _ _ => rfl⟩
  have hC (B) (hB : B ∈ G) := (hGr B hB).1.isComparison hP hX (hρ.trans (lt_add_one ρ).le)
    (fun m hm => (hL₀ m hm).le) hV h₀ h₁ (hGr B hB).2
  obtain ⟨A₁, hA₁⟩ := hGd.nonempty
  have key (q : Q) : ∃ (c : ℂ) (G' : Set (shearedOff (fun ζ => hj.extendPath (J (bend ζ)))
      (O ∪ U) U A)), IsGδ G' ∧ Dense G' ∧ ∀ B ∈ G',
        (turningLine (fun p : M × (Fin N → ℂ) => v q p.1) (contMDiff_comp_fst (hv q)) c
          contMDiff_dotAngle).IsRegularValue 4 (restingSet (L₀ ×ˢ antidiagonal N))
            (movingSet (fun _ => id) V) (restrictPath (Prod.map (Prod.map j id) id) B.1) 0 := by
    obtain ⟨c, G₁, hG₁, hGd₁, hGr₁⟩ := (h.ae_exists_isGδ_dense_isRegularValue hι hκ
      hP.isStraightPair hP.isCompact hP.isClosed hP.exists_isCompact hP.finite_inter hJ
      subset_union_right hL₀ hρ' (by norm_num) (by norm_num) (by norm_num)
      (H := (lineCondition (v q) (hv q)).comap (contMDiff_fst.comp contMDiff_ofJoined))
      (fun p hp => surjective_form_lineCondition (hv q) (hS q) (hconj q) hp) A₁.2
      (hC A₁ hA₁)).exists
    have hS' (p : M × (Fin N → ℂ)) := hS q p.1
    obtain ⟨G₂, hG₂, hGd₂, hGr₂⟩ := h.exists_isGδ_dense_isRegularAt hι hκ hP.isStraightPair
      hP.isCompact hP.isClosed hP.exists_isCompact hP.finite_inter hJ subset_union_right hL₀ hρ'
      (c := 1 / 4) (δ := 1 / 8) (ε := 1 / 4) (by norm_num) (by norm_num)
      (H := turningLine (fun p : M × (Fin N → ℂ) => v q p.1) (contMDiff_comp_fst (hv q)) c
        contMDiff_dotAngle) fun p hp z => by
      obtain ⟨w, hw⟩ := exists_form_turningLine_eq (contMDiff_comp_fst (hv q)) hS' hp (fun T => by
        obtain ⟨w, hw⟩ := hconj q p.1.1 T
        exact ⟨joinEquiv _ N (w, 0), fun a b =>
          (derivAt_comp_fst w 0 ((hv q a b _).mdifferentiableAt (by simp))).trans (hw a b)⟩) z
      refine ⟨joinEquiv _ _ (w, 0), ?_, hw⟩
      change ((joinEquiv _ _).symm _).2 = 0
      rw [ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨c, G₁ ∩ G₂, hG₁.inter hG₂, hGd₁.inter_of_Gδ hG₁ hG₂ hGd₂, fun B hB x y u hu huc => ?_⟩
    by_cases hne : ∃ z, (u z).2 ∉ restRegion
    · exact hGr₂ B hB.2 x y u hu hne huc
    push Not at hne
    obtain ⟨h1, h2⟩ := dotAngle_of_mem_restRegion (StripPath.stripArc_eq_stripForm u
      PointCondition.centre.2 ⟨_, PointCondition.centre_mem_strip.1⟩ ▸ hne _)
    have h3 := (mem_source_turningLine_iff (contMDiff_comp_fst (hv q)) h1).1 huc.1
    have h4 := hGr₁ B hB.1 x y u hu ⟨h3, sub_eq_zero.1
      ((toFun_turningLine (contMDiff_comp_fst (hv q)) h1 h3).symm.trans huc.2)⟩
    intro Φ Ψ V W ρ R hΦ ξ hξ
    have h5 := h4 Φ Ψ V W ρ R hΦ ξ hξ
    rw [form_turningLine_eq hS' huc h1 h2]
    exact h5
  choose c G' hG' hGd' hGr' using key
  obtain ⟨B, hB, hB'⟩ := (hGd.inter_of_Gδ hG (.iInter hG') (dense_iInter_of_Gδ hG' hGd')).nonempty
  exact ⟨c, B, (hGr B hB).1, hC B hB, fun q => hGr' q B (mem_iInter.1 hB' q)⟩

end IsPoleTarget

end SymplecticKhovanov
