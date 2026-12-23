/-
The product of two discs that are cut out transversally.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedTangent

/-!
# Products of discs that are cut out

Take discs in two manifolds with paths of almost complex structures.  Frames along them give a
frame along the disc in the product, in which the linearised operator is the direct sum of the two
operators.  So if both discs are cut out transversally, the disc in the product is, and its index
is the sum of the two indices.

## Main definitions

* `SeidelSmith.prodRep r r'`: two maps of the strip with frames, side by side.

## Main results

* `SeidelSmith.isOver_prodRep`, `SeidelSmith.isLinearization_prodRep`: it is a frame along the disc
  in the product, and its operator is the linearised equation.
* `SeidelSmith.isFraming_prodRep`: the equations that frame its operator.
* `SeidelSmith.isCutOutWithIndex_prodMk`: products of discs that are cut out.
-/

open Set Metric HeegaardFloer EmbeddedKahler FarFloer.Signs FloerAnalysis.Orientation
open SingularInstanton (Border)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [TopologicalSpace B]

/-- A pair of discs, extended to the plane. -/
theorem diskExtension_prodMk (u : C(closedBall (0 : ℂ) 1, M)) (u' : C(closedBall (0 : ℂ) 1, B))
    (z : ℂ) : diskExtension (u.prodMk u') z = (diskExtension u z, diskExtension u' z) := by
  unfold diskExtension
  split_ifs <;> rfl

/-- A border without unknowns is a framing when its equations have exactly one solution. -/
theorem isFraming_zero_iff {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {D : U → T} {U₀ : Set U} {T₀ : Set T} {Q₀ : Set (U → ℝ)} {k : ℕ} {ψ : Fin 0 → T}
    {Q : U → Fin k → ℝ} {A : Matrix (Fin k) (Fin 0) ℝ} :
    Border.IsFraming ⟨0, k, ψ, Q, A⟩ D U₀ T₀ Q₀ ↔ (∀ i, (fun u => Q u i) ∈ Q₀) ∧
      (∀ u ∈ U₀, ∀ v ∈ U₀, Q (u + v) = Q u + Q v) ∧ (∀ (c : ℝ), ∀ u ∈ U₀, Q (c • u) = c • Q u) ∧
      ∀ f ∈ T₀, ∀ y, ∃! u, u ∈ U₀ ∧ D u = f ∧ Q u = y := by
  have h (x : U × (Fin 0 → ℝ)) : Border.extend D ψ Q A x = (D x.1, Q x.1) := by
    simp [Border.extend, Matrix.mulVec_eq_sum]
  have h' (f : T) (y : Fin k → ℝ) : (∃! x : U × (Fin 0 → ℝ), x.1 ∈ U₀ ∧
      Border.extend D ψ Q A x = (f, y)) ↔ ∃! u, u ∈ U₀ ∧ D u = f ∧ Q u = y := by
    simp only [h, Prod.mk.injEq]
    exact (Equiv.prodUnique U (Fin 0 → ℝ)).existsUnique_congr fun x => Iff.rfl
  exact ⟨fun hb => ⟨hb.2.1, hb.2.2.1, hb.2.2.2.1, fun f hf y => (h' f y).1 (hb.2.2.2.2 f hf y)⟩,
    fun hb => ⟨fun i => i.elim0, hb.1, hb.2.1, hb.2.2.1,
      fun f hf y => (h' f y).2 (hb.2.2.2 f hf y)⟩⟩

/-- Two sections side by side are a section. -/
theorem join_mem_stripSections {ξ : ℝ × ℝ → Fin d → ℂ} {ξ' : ℝ × ℝ → Fin n → ℂ}
    (hξ : ξ ∈ stripSections d) (hξ' : ξ' ∈ stripSections n) :
    (fun p => joinEquiv d n (ξ p, ξ' p)) ∈ stripSections (d + n) := by
  have h := (sectionSubmodule (d + n)).add_mem
    (comp_mem_stripSections _ (fun _ => (joinSplitting d n).inl_mem_realVectors) hξ)
    (comp_mem_stripSections _ (fun _ => (joinSplitting d n).inr_mem_realVectors) hξ')
  refine (congrArg (· ∈ stripSections (d + n)) (funext fun p => ?_)).mpr h
  exact (congrArg (joinEquiv d n) (Prod.ext (add_zero _).symm (zero_add _).symm)).trans
    (map_add (joinEquiv d n) (ξ p, 0) (0, ξ' p))

variable [ChartedSpace (Fin d → ℂ) M] [ChartedSpace (Fin n → ℂ) B]

/-- Two maps of the strip with frames, side by side. -/
def prodRep (r : StripRep d M) (r' : StripRep n B) : StripRep (d + n) (M × B) :=
  (fun p => (r.map p, r'.map p), fun p => blockMap (joinSplitting d n) (r.frame p) (r'.frame p),
    fun p => blockMap (joinSplitting d n) (r.coframe p) (r'.coframe p),
    fun p => blockMap (joinSplitting d n) (r.potential p) (r'.potential p))

variable {r : StripRep d M} {r' : StripRep n B}

/-- The structure along a product, read in the frames. -/
theorem lead_prodRep (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)
    (J' : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) B) (p : ℝ × ℝ) :
    lead (prodRep r r') (prodPath J J') p =
      blockMap (joinSplitting d n) (lead r J p) (lead r' J' p) := by
  have h := prodPath_apply J J' p.1 (r.map p, r'.map p)
  refine (congrArg (fun A : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ =>
    ((prodRep r r').coframe p).comp (A.comp ((prodRep r r').frame p))) h).trans ?_
  exact (congrArg _ (blockMap_mul _ _ _ _ _)).trans (blockMap_mul _ _ _ _ _)

/-- The parts of the operator of a product. -/
theorem operator_prodRep (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)
    (J' : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) B) {ξ : ℝ × ℝ → Fin (d + n) → ℂ}
    (hξ : ContDiffOn ℝ ∞ ξ strip) :
    (r.operator J (fun p => (joinSplitting d n).fst (ξ p)) =
      fun p => (joinSplitting d n).fst ((prodRep r r').operator (prodPath J J') ξ p)) ∧
    r'.operator J' (fun p => (joinSplitting d n).snd (ξ p)) =
      fun p => (joinSplitting d n).snd ((prodRep r r').operator (prodPath J J') ξ p) := by
  simp only [operator_eq_fieldOperator]
  exact ⟨fieldOperator_comp (joinSplitting d n).fst
      (fun p _ v => by rw [lead_prodRep, fst_blockMap]) (fun p _ v => fst_blockMap _ _ _ v) hξ,
    fieldOperator_comp (joinSplitting d n).snd
      (fun p _ v => by rw [lead_prodRep, snd_blockMap]) (fun p _ v => snd_blockMap _ _ _ v) hξ⟩

/-- **The operator of a product is framed by the equations of the factors.** -/
theorem isFraming_prodRep {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {J' : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) B} {k k' : ℕ} {ψ : Fin 0 → ℝ × ℝ → Fin d → ℂ}
    {ψ' : Fin 0 → ℝ × ℝ → Fin n → ℂ} {Q : (ℝ × ℝ → Fin d → ℂ) → Fin k → ℝ}
    {Q' : (ℝ × ℝ → Fin n → ℂ) → Fin k' → ℝ} {A : Matrix (Fin k) (Fin 0) ℝ}
    {A' : Matrix (Fin k') (Fin 0) ℝ}
    (h : Border.IsFraming ⟨0, k, ψ, Q, A⟩ (r.operator J) (stripSections d) (stripTargets d)
      (stripForms d))
    (h' : Border.IsFraming ⟨0, k', ψ', Q', A'⟩ (r'.operator J') (stripSections n) (stripTargets n)
      (stripForms n)) :
    Border.IsFraming ⟨0, k + k', Fin.elim0, fun ξ =>
        Fin.append (Q fun p => (joinSplitting d n).fst (ξ p))
          (Q' fun p => (joinSplitting d n).snd (ξ p)), 0⟩
      ((prodRep r r').operator (prodPath J J')) (stripSections (d + n)) (stripTargets (d + n))
      (stripForms (d + n)) := by
  have hfst {ξ : ℝ × ℝ → Fin (d + n) → ℂ} (hξ : ξ ∈ stripSections (d + n)) :
      (fun p => (joinSplitting d n).fst (ξ p)) ∈ stripSections d :=
    comp_mem_stripSections _ (fun _ hv => ((joinSplitting d n).fst_snd_mem_realVectors hv).1) hξ
  have hsnd {ξ : ℝ × ℝ → Fin (d + n) → ℂ} (hξ : ξ ∈ stripSections (d + n)) :
      (fun p => (joinSplitting d n).snd (ξ p)) ∈ stripSections n :=
    comp_mem_stripSections _ (fun _ hv => ((joinSplitting d n).fst_snd_mem_realVectors hv).2) hξ
  obtain ⟨hQ, hadd, hsmul, hsol⟩ := isFraming_zero_iff.1 h
  obtain ⟨hQ', hadd', hsmul', hsol'⟩ := isFraming_zero_iff.1 h'
  refine isFraming_zero_iff.2 ⟨fun i => ?_, fun ξ hξ ζ hζ => ?_, fun c ξ hξ => ?_, fun f hf y => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨p, ℓ, hp, hi⟩ := hQ i
      refine ⟨p, ℓ.comp (joinSplitting d n).fst, hp, funext fun ξ => ?_⟩
      exact (Fin.append_left _ _ i).trans (congrFun hi _)
    · obtain ⟨p, ℓ, hp, hi⟩ := hQ' i
      refine ⟨p, ℓ.comp (joinSplitting d n).snd, hp, funext fun ξ => ?_⟩
      exact (Fin.append_right _ _ i).trans (congrFun hi _)
  · have e : (fun p => (joinSplitting d n).fst ((ξ + ζ) p)) =
        (fun p => (joinSplitting d n).fst (ξ p)) + fun p => (joinSplitting d n).fst (ζ p) :=
      funext fun p => map_add _ _ _
    have e' : (fun p => (joinSplitting d n).snd ((ξ + ζ) p)) =
        (fun p => (joinSplitting d n).snd (ξ p)) + fun p => (joinSplitting d n).snd (ζ p) :=
      funext fun p => map_add _ _ _
    rw [e, e', hadd _ (hfst hξ) _ (hfst hζ), hadd' _ (hsnd hξ) _ (hsnd hζ)]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  · have e : (fun p => (joinSplitting d n).fst ((c • ξ) p)) =
        c • fun p => (joinSplitting d n).fst (ξ p) := funext fun p => map_smul _ c (ξ p)
    have e' : (fun p => (joinSplitting d n).snd ((c • ξ) p)) =
        c • fun p => (joinSplitting d n).snd (ξ p) := funext fun p => map_smul _ c (ξ p)
    rw [e, e', hsmul _ _ (hfst hξ), hsmul' _ _ (hsnd hξ)]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  · obtain ⟨ξ, ⟨hξ, hDξ, hQξ⟩, hu⟩ := hsol _
      (comp_mem_stripTargets (joinSplitting d n).fst hf) fun i => y (Fin.castAdd k' i)
    obtain ⟨ξ', ⟨hξ', hDξ', hQξ'⟩, hu'⟩ := hsol' _
      (comp_mem_stripTargets (joinSplitting d n).snd hf) fun i => y (Fin.natAdd k i)
    have e : (fun p => (joinSplitting d n).fst (joinEquiv d n (ξ p, ξ' p))) = ξ :=
      funext fun p => congrArg Prod.fst ((joinEquiv d n).symm_apply_apply (ξ p, ξ' p))
    have e' : (fun p => (joinSplitting d n).snd (joinEquiv d n (ξ p, ξ' p))) = ξ' :=
      funext fun p => congrArg Prod.snd ((joinEquiv d n).symm_apply_apply (ξ p, ξ' p))
    have hmem := join_mem_stripSections hξ hξ'
    obtain ⟨ho, ho'⟩ := operator_prodRep (r := r) (r' := r') J J' hmem.1.2.1
    rw [e, hDξ] at ho
    rw [e', hDξ'] at ho'
    refine ⟨_, ⟨hmem, funext fun p => ?_, ?_⟩, fun ζ ⟨hζ, hDζ, hQζ⟩ => funext fun p => ?_⟩
    · exact (joinEquiv d n).symm.injective
        (Prod.ext (congrFun ho p).symm (congrFun ho' p).symm)
    · rw [e, e', hQξ, hQξ']
      exact Fin.append_castAdd_natAdd
    · obtain ⟨hz, hz'⟩ := operator_prodRep (r := r) (r' := r') J J' hζ.1.2.1
      rw [hDζ] at hz hz'
      have h₁ := hu _ ⟨hfst hζ, hz, funext fun i => by
        rw [← hQζ]; exact (Fin.append_left _ _ i).symm⟩
      have h₂ := hu' _ ⟨hsnd hζ, hz', funext fun i => by
        rw [← hQζ]; exact (Fin.append_right _ _ i).symm⟩
      exact ((joinEquiv d n).apply_symm_apply (ζ p)).symm.trans
        (congrArg (joinEquiv d n) (Prod.ext (congrFun h₁ p) (congrFun h₂ p)))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B]

/-- The frame of a product in a chart. -/
theorem frameInChart_prodRep (r : StripRep d M) (r' : StripRep n B) {x : M × B} {p : ℝ × ℝ}
    (h : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x.1).source)
    (h' : r'.map p ∈ (extChartAt 𝓘(ℝ, Fin n → ℂ) x.2).source) :
    (prodRep r r').frameInChart x p =
      blockMap (joinSplitting d n) (r.frameInChart x.1 p) (r'.frameInChart x.2 p) := by
  have h₁ := (hasMFDerivAt_extChartAt_join (x := x) (q := (r.map p, r'.map p))
    (mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at h)).hasMFDerivAt
    (mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at h')).hasMFDerivAt).mfderiv
  exact (congrArg (fun A : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ =>
    A.comp ((prodRep r r').frame p)) h₁).trans (blockMap_mul _ _ _ _ _)

/-- The frame of a product is smooth. -/
theorem contMDiffOn_prodRep {r : StripRep d M} {r' : StripRep n B}
    (h : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨r.map a.1, r.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) M))
      (strip ×ˢ univ))
    (h' : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ).tangent ∞
      (fun a => (⟨r'.map a.1, r'.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin n → ℂ) B))
      (strip ×ˢ univ)) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin (d + n) → ℂ)) 𝓘(ℝ, Fin (d + n) → ℂ).tangent ∞
      (fun a => (⟨(prodRep r r').map a.1, (prodRep r r').frame a.1 a.2⟩ :
        TangentBundle 𝓘(ℝ, Fin (d + n) → ℂ) (M × B))) (strip ×ˢ univ) := by
  have hf : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (Fin (d + n) → ℂ)) 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) ∞
      fun a : (ℝ × ℝ) × (Fin (d + n) → ℂ) => (a.1, (joinSplitting d n).fst a.2) :=
    (contDiff_fst.prodMk ((joinSplitting d n).fst.contDiff.comp contDiff_snd)).contMDiff
  have hs : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (Fin (d + n) → ℂ)) 𝓘(ℝ, (ℝ × ℝ) × (Fin n → ℂ)) ∞
      fun a : (ℝ × ℝ) × (Fin (d + n) → ℂ) => (a.1, (joinSplitting d n).snd a.2) :=
    (contDiff_fst.prodMk ((joinSplitting d n).snd.contDiff.comp contDiff_snd)).contMDiff
  refine (contMDiff_joinTangent.comp_contMDiffOn
    ((h.comp hf.contMDiffOn fun a ha => ⟨ha.1, mem_univ _⟩).prodMk
      (h'.comp hs.contMDiffOn fun a ha => ⟨ha.1, mem_univ _⟩))).congr fun a _ => ?_
  exact congrArg (fun w : Fin (d + n) → ℂ => (⟨(r.map a.1, r'.map a.1), w⟩ :
    TangentBundle 𝓘(ℝ, Fin (d + n) → ℂ) (M × B))) (blockMap_eq_join _ _ _)

variable {Tα Tβ : Set M} {x y : M} {Tα' Tβ' : Set B} {x' y' : B} {φ : WhitneyClass Tα Tβ x y}
  {φ' : WhitneyClass Tα' Tβ' x' y'}

/-- The ends of a product. -/
theorem hasEnd_prodRep (hr : r.IsOver φ) (hr' : r'.IsOver φ') {z : M} {z' : B} {σ : ℤˣ}
    (he : r.HasEnd z σ) (he' : r'.HasEnd z' σ) : (prodRep r r').HasEnd (z, z') σ := by
  obtain ⟨R, l, hR, hl, hm, hf, hp⟩ := exists_rep_end hr he
  obtain ⟨R', l', hR', hl', hm', hf', hp'⟩ := exists_rep_end hr' he'
  refine hasEnd_of_endLimits (R := max R R') (l := fun s => joinBlock d n (l s, l' s))
    (fun p hp hpR => mem_extChartAt_source_join.2 ⟨hR p hp ((le_max_left _ _).trans hpR),
      hR' p hp ((le_max_right _ _).trans hpR)⟩)
    (fun s hs => (inverse_blockMap (hl s hs) (hl' s hs)).1)
    ((hm.prodMk hm').comp_contDiff (joinEquiv d n).contDiff)
    (((hf.prodMk hf').comp_contDiff (joinBlock d n).contDiff).congr (T₀ := max R R')
      fun p hp hpR => frameInChart_prodRep r r' (hR p hp ((le_max_left _ _).trans hpR))
        (hR' p hp ((le_max_right _ _).trans hpR)))
    (((hp.prodMk hp').comp_contDiff (joinBlock d n).contDiff).congr_limit fun s hs => ?_)
  have h := ((joinBlock d n).hasFDerivAt.comp_hasDerivWithinAt s
    (((hf.contDiffOn_limit s hs).differentiableWithinAt (by simp)).hasDerivWithinAt.prodMk
      ((hf'.contDiffOn_limit s hs).differentiableWithinAt (by simp)).hasDerivWithinAt)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs)
  beta_reduce
  rw [show (fun s => joinBlock d n (l s, l' s)) = joinBlock d n ∘ fun s => (l s, l' s) from rfl, h]
  exact (congrArg (· * _) (inverse_blockMap (hl s hs) (hl' s hs)).2).trans (blockMap_mul _ _ _ _ _)

/-- The product of frames along two discs is a frame along the pair of discs. -/
theorem isOver_prodRep (hr : r.IsOver φ) (hr' : r'.IsOver φ') {u : C(closedBall (0 : ℂ) 1, M)}
    {u' : C(closedBall (0 : ℂ) 1, B)} (hu : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q))
    (hu' : ∀ q ∈ strip, r'.map q = diskExtension u' (stripPoint q))
    (hw : IsWhitneyDisk (Tα ×ˢ Tα') (Tβ ×ˢ Tβ') (x, x') (y, y') (u.prodMk u')) :
    (prodRep r r').IsOver (Quot.mk _ ⟨u.prodMk u', hw⟩ :
      WhitneyClass (Tα ×ˢ Tα') (Tβ ×ˢ Tβ') (x, x') (y, y')) := by
  obtain ⟨-, hinv, hsm, hpot, hedge, hx, hy⟩ := id hr
  obtain ⟨-, hinv', hsm', hpot', hedge', hx', hy'⟩ := id hr'
  refine ⟨?_, ?_, contMDiffOn_prodRep hsm hsm', ?_, ?_,
    hasEnd_prodRep hr hr' hx hx', hasEnd_prodRep hr hr' hy hy'⟩
  · refine ⟨u.prodMk u', hw, rfl, fun q hq => ?_⟩
    rw [diskExtension_prodMk, ← hu q hq, ← hu' q hq]
    rfl
  · exact fun q hq => ⟨(blockMap_mul _ _ _ _ _).trans
        ((congrArg₂ _ (hinv q hq).1 (hinv' q hq).1).trans (blockMap_one _)),
      (blockMap_mul _ _ _ _ _).trans
        ((congrArg₂ _ (hinv q hq).2 (hinv' q hq).2).trans (blockMap_one _))⟩
  · have h : ContDiffOn ℝ ∞ (fun p => joinBlock d n (r.potential p, r'.potential p)) strip :=
      (joinBlock d n).contDiff.comp_contDiffOn (hpot.prodMk hpot')
    exact h
  · refine fun t => ⟨(image_blockMap_realVectors _ _).trans ?_,
      (image_blockMap_realVectors _ _).trans ?_⟩
    · rw [(hedge t).1, (hedge' t).1]
      exact (tangentVectors_prod Tα Tα' (r.map (1, t), r'.map (1, t))).symm
    · rw [(hedge t).2, (hedge' t).2]
      exact (tangentVectors_prod Tβ Tβ' (r.map (0, t), r'.map (0, t))).symm

/-- A differentiable section, read in the chart at a point, is differentiable there. -/
theorem differentiableAt_frameInChart (hr : r.IsOver φ) {p : ℝ × ℝ} (hp : strip ∈ 𝓝 p)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : DifferentiableAt ℝ ξ p) :
    DifferentiableAt ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p ∧
      ∀ᶠ p' in 𝓝 p, r.map p' ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p)).source := by
  obtain ⟨hc, hs⟩ := contDiffWithinAt_frameInChart hr (mem_of_mem_nhds hp)
    (mem_extChartAt_source (r.map p))
  rw [nhdsWithin_eq_nhds.2 hp] at hs
  exact ⟨((hc.contDiffAt hp).differentiableAt (by simp)).clm_apply hξ, hs⟩

/-- The derivatives of a section of a product and of its map, in the chart at a point. -/
theorem hasFDerivAt_prodRep (hr : r.IsOver φ) (hr' : r'.IsOver φ') {p : ℝ × ℝ}
    (hp : strip ∈ 𝓝 p) {ξ : ℝ × ℝ → Fin (d + n) → ℂ} (hξ : DifferentiableAt ℝ ξ p) :
    HasFDerivAt (fun p' => (prodRep r r').frameInChart (r.map p, r'.map p) p' (ξ p'))
      ((joinEquiv d n : (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] Fin (d + n) → ℂ).comp
        ((fderiv ℝ (fun p' => r.frameInChart (r.map p) p' ((joinSplitting d n).fst (ξ p'))) p).prod
          (fderiv ℝ (fun p' => r'.frameInChart (r'.map p) p' ((joinSplitting d n).snd (ξ p'))) p)))
      p ∧
    HasFDerivAt
      (fun p' => extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) (r.map p, r'.map p) ((prodRep r r').map p'))
      ((joinEquiv d n : (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] Fin (d + n) → ℂ).comp
        ((fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) p).prod
          (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin n → ℂ) (r'.map p) (r'.map p')) p))) p := by
  have hps : p ∈ strip := mem_of_mem_nhds hp
  constructor
  · obtain ⟨h₁, hs⟩ := differentiableAt_frameInChart hr hp
      (ξ := fun p' => (joinSplitting d n).fst (ξ p'))
      ((joinSplitting d n).fst.differentiableAt.comp p hξ)
    obtain ⟨h₂, hs'⟩ := differentiableAt_frameInChart hr' hp
      (ξ := fun p' => (joinSplitting d n).snd (ξ p'))
      ((joinSplitting d n).snd.differentiableAt.comp p hξ)
    refine ((joinEquiv d n).hasFDerivAt.comp p
      (h₁.hasFDerivAt.prodMk h₂.hasFDerivAt)).congr_of_eventuallyEq ?_
    filter_upwards [hs, hs'] with p' hp' hp''
    exact (DFunLike.congr_fun (frameInChart_prodRep r r' (x := (r.map p, r'.map p)) hp' hp'')
      (ξ p')).trans (blockMap_eq_join _ _ _)
  · exact (joinEquiv d n).hasFDerivAt.comp p
      ((((contDiffWithinAt_chart_map hr hps (mem_extChartAt_source (r.map p))).contDiffAt
        hp).differentiableAt (by simp)).hasFDerivAt.prodMk
      (((contDiffWithinAt_chart_map hr' hps (mem_extChartAt_source (r'.map p))).contDiffAt
        hp).differentiableAt (by simp)).hasFDerivAt)

/-- The operator of a product is the linearised equation. -/
theorem isLinearization_prodRep (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {J' : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) B}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) J')
    (hl : r.IsLinearization J) (hl' : r'.IsLinearization J') :
    (prodRep r r').IsLinearization (prodPath J J') := by
  intro ξ hξ p hp
  have hn : strip ∈ 𝓝 p := prod_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2) Filter.univ_mem
  have h := hl _ (comp_mem_stripSections _
    (fun _ hv => ((joinSplitting d n).fst_snd_mem_realVectors hv).1) hξ) p hp
  have h' := hl' _ (comp_mem_stripSections _
    (fun _ hv => ((joinSplitting d n).fst_snd_mem_realVectors hv).2) hξ) p hp
  obtain ⟨ho, ho'⟩ := operator_prodRep (r := r) (r' := r') J J' hξ.1.2.1
  rw [ho] at h
  rw [ho'] at h'
  obtain ⟨hf, hm⟩ := hasFDerivAt_prodRep hr hr' hn
    ((hξ.1.2.1.contDiffAt hn).differentiableAt (by simp))
  have t₂ := (congrArg (prodPath J J' p.1 (r.map p, r'.map p))
    (DFunLike.congr_fun hf.fderiv (0, 1))).trans
      ((DFunLike.congr_fun (prodPath_apply J J' p.1 (r.map p, r'.map p)) _).trans
        (blockMap_join _ _ _))
  have t₃ := (congrArg₂
    (fun (D : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ) w =>
      D ((prodRep r r').frame p (ξ p)) w)
    (hasFDerivAt_pathInChart_prodPath hJ hJ' (r.map p, r'.map p) hp.1).fderiv
    (DFunLike.congr_fun hm.fderiv (0, 1))).trans (joinBlock_comp_apply _ _ _ _ _ _)
  have add {a b c : Fin (d + n) → ℂ} {a' b' c' : (Fin d → ℂ) × (Fin n → ℂ)}
      (ha : a = joinEquiv d n a') (hb : b = joinEquiv d n b') (hc : c = joinEquiv d n c') :
      joinEquiv d n (a' + b' + c') = a + b + c := by rw [ha, hb, hc, map_add, map_add]
  exact (blockMap_eq_join _ _ _).trans ((congrArg (joinEquiv d n) (congrArg₂ Prod.mk h h')).trans
    (add (DFunLike.congr_fun hf.fderiv (1, 0)) t₂ t₃))

/-- **The product of two discs that are cut out is cut out**, and the indices add. -/
theorem isCutOutWithIndex_prodMk {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {J' : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) B} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) J') {u : C(closedBall (0 : ℂ) 1, M)}
    {u' : C(closedBall (0 : ℂ) 1, B)} {k k' : ℕ} (h : IsCutOutWithIndex J φ u k)
    (h' : IsCutOutWithIndex J' φ' u' k')
    (hw : IsWhitneyDisk (Tα ×ˢ Tα') (Tβ ×ˢ Tβ') (x, x') (y, y') (u.prodMk u')) :
    IsCutOutWithIndex (prodPath J J') (Quot.mk _ ⟨u.prodMk u', hw⟩ :
      WhitneyClass (Tα ×ˢ Tα') (Tβ ×ˢ Tβ') (x, x') (y, y')) (u.prodMk u') (k + k') := by
  obtain ⟨r, ⟨m, l, ψ, Q, A⟩, hr, hu, hl, hm, hk, hb⟩ := h
  obtain ⟨r', ⟨m', l', ψ', Q', A'⟩, hr', hu', hl', hm', hk', hb'⟩ := h'
  obtain rfl : m = 0 := hm
  obtain rfl : m' = 0 := hm'
  obtain rfl : l = k := hk
  obtain rfl : l' = k' := hk'
  refine ⟨prodRep r r', _, isOver_prodRep hr hr' hu hu' hw, fun q hq => ?_,
    isLinearization_prodRep hr hr' hJ hJ' hl hl', rfl, rfl, isFraming_prodRep hb hb'⟩
  rw [diskExtension_prodMk, ← hu q hq, ← hu' q hq]
  rfl

end SeidelSmith
