/-
Framed curves in a thickened surface of infinite height, and stated tangles.
-/
import Canon.Bridge.Proofs.Skein.Marked.Lift

/-!
# Framed curves of arbitrary height

The framed curves of a tangle over a surface `F` lie in `F × (0, 1)`.  The change of height
`h ↦ sigmoid h` carries the framed curves in `F × ℝ` which satisfy the other conditions of a tangle
onto the tangles.

## Main definitions and results

* `Published2.Links.StatedTangle.IsTallTangle`: framed curves in `F × ℝ` with these conditions.
* `Published2.Links.StatedTangle.isTallTangle_iff`: they are the tangles of `F × (0, 1)`.
* `Published2.Links.StatedTangle.contMDiffOn_of_squash_eq`: families of curves are smooth together.
* `Published2.Links.StatedTangle.isIsotopic_of_family`,
  `Published2.Links.StatedTangle.isIsotopic_of_turn`: families of tangles, and renumbered tangles.
* `Published2.Links.StatedTangle.lower`: the stated tangle of framed curves of arbitrary height,
  with `Published2.Links.StatedTangle.isIsotopic_lower_of_family`.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein.MarkedBridge
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ}

/-- The conditions on framed curves in `F × ℝ` which are those of a tangle, but for the bounds on
the heights. -/
structure IsTallTangle (loop : Fin n → ℝ → FramedPoint F) (arc : Fin m → ℝ → FramedPoint F) :
    Prop where
  isMarkedCurves : IsMarkedCurves univ loop arc
  heights_ne : ∀ p q : Fin m × Bool, p ≠ q →
    SameBoundaryEdge (arc p.1 (endTime p.2)).proj.1 (arc q.1 (endTime q.2)).proj.1 →
    (arc p.1 (endTime p.2)).proj.2 ≠ (arc q.1 (endTime q.2)).proj.2

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity of a closed curve after the change of height. -/
theorem curveVelocity_squashMap {γ : ℝ → F × ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) thickeningModel γ t) :
    (curveVelocity thickeningModel (fun u => squashMap (γ u)) t : Vec3) =
      squashLinear (γ t).2 (curveVelocity thickeningModel γ t) :=
  DFunLike.congr_fun ((hasMFDerivAt_squashMap (γ t)).comp t hγ.hasMFDerivAt).mfderiv (1 : ℝ)

section Smooth

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Framed points are smooth functions of parameters when they are so after the change of
height. -/
theorem contMDiffOn_of_squash_eq {D : Set P} {G G' : P → FramedPoint F}
    (hG : ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞ G' D)
    (h : ∀ t ∈ D, squashPoint (G t) = G' t) :
    ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞ G D := by
  have hp := (Bundle.contMDiff_proj (IB := thickeningModel)
    (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn hG
  have hh : ∀ t ∈ D, (G' t).proj.2 = Real.sigmoid (G t).proj.2 := fun t ht => by
    rw [← h t ht]
    rfl
  have hproj : ContMDiffOn 𝓘(ℝ, P) thickeningModel ∞ (fun t => (G t).proj) D := by
    have hlog : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ) ∞ (fun t =>
        Real.log ((G' t).proj.2 / (1 - (G' t).proj.2))) D :=
      contMDiffOn_logHeight.contMDiffOn.comp (contMDiff_snd.comp_contMDiffOn hp) fun t ht => by
        show (G' t).proj.2 ∈ Ioo (0 : ℝ) 1
        rw [hh t ht]
        exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
    refine ((contMDiff_fst.comp_contMDiffOn hp).prodMk hlog).congr fun t ht => ?_
    refine Prod.ext ?_ ?_
    · show (G t).proj.1 = (G' t).proj.1
      rw [← h t ht]
      rfl
    · apply Real.sigmoid_injective
      show Real.sigmoid (G t).proj.2 =
        Real.sigmoid (Real.log ((G' t).proj.2 / (1 - (G' t).proj.2)))
      rw [sigmoid_log_div (hh t ht ▸ ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩), hh t ht]
  exact contMDiffOn_tangent_of_tangentMap contMDiff_squashMap bijective_mfderiv_squashMap hproj
    (hG.congr fun t ht => (tangentMap_squashMap _).trans (h t ht))

end Smooth

variable {loop loop' : Fin n → ℝ → FramedPoint F} {arc arc' : Fin m → ℝ → FramedPoint F}

/-- **Framed curves of arbitrary height are the tangles**, by the change of height. -/
theorem isTallTangle_iff (hl : ∀ i t, squashPoint (loop i t) = loop' i t)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, squashPoint (arc i t) = arc' i t) :
    IsTallTangle loop arc ↔ IsTangleBand loop' arc' := by
  have hpl : ∀ i t, squashMap (loop i t).proj = (loop' i t).proj := fun i t =>
    congrArg Bundle.TotalSpace.proj (hl i t)
  have hpa : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, squashMap (arc i t).proj = (arc' i t).proj := fun i t ht =>
    congrArg Bundle.TotalSpace.proj (ha i t ht)
  have h1l : ∀ i t, (loop' i t).proj.1 = (loop i t).proj.1 := fun i t =>
    (congrArg Prod.fst (hpl i t)).symm
  have h1a : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arc' i t).proj.1 = (arc i t).proj.1 := fun i t ht =>
    (congrArg Prod.fst (hpa i t ht)).symm
  have h2l : ∀ i t, (loop' i t).proj.2 = Real.sigmoid (loop i t).proj.2 := fun i t =>
    (congrArg Prod.snd (hpl i t)).symm
  have h2a : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arc' i t).proj.2 = Real.sigmoid (arc i t).proj.2 :=
    fun i t ht => (congrArg Prod.snd (hpa i t ht)).symm
  have hvl : ∀ i t, (loop' i t).vector =
      squashLinear (loop i t).proj.2 (loop i t).vector := fun i t =>
    (congrArg FramedPoint.vector (hl i t)).symm
  have hva : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arc' i t).vector =
      squashLinear (arc i t).proj.2 (arc i t).vector := fun i t ht =>
    (congrArg FramedPoint.vector (ha i t ht)).symm
  -- equal points
  have heq : ∀ {p q p' q' : F × ℝ}, squashMap p = p' → squashMap q = q' → (p = q ↔ p' = q') := by
    rintro p q _ _ rfl rfl
    exact injective_squashMap.eq_iff.symm
  -- smoothness
  have hsl : ∀ i, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (loop i) ↔
      ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (loop' i) := fun i => by
    refine ⟨fun h => (contMDiff_squashPoint.comp h).congr fun t => (hl i t).symm, fun h => ?_⟩
    rw [← contMDiffOn_univ] at h ⊢
    exact contMDiffOn_of_squash_eq h fun t _ => hl i t
  have hsa : ∀ i, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc i) (Icc 0 1) ↔
      ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc' i) (Icc 0 1) := fun i =>
    ⟨fun h => (contMDiff_squashPoint.comp_contMDiffOn h).congr fun t ht => (ha i t ht).symm,
      fun h => contMDiffOn_of_squash_eq h (ha i)⟩
  -- independence
  have hil : ∀ i t, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (loop i) →
      (LinearIndependent ℝ
          ![curveVelocity thickeningModel (fun u => (loop i u).proj) t, (loop i t).2] ↔
        LinearIndependent ℝ
          ![curveVelocity thickeningModel (fun u => (loop' i u).proj) t, (loop' i t).2]) := by
    intro i t hs
    have d : MDifferentiableAt 𝓘(ℝ) thickeningModel (fun u => (loop i u).proj) t :=
      (((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : F × ℝ → Type _)).comp hs) t).mdifferentiableAt (by simp)
    show LinearIndependent ℝ ![(curveVelocity thickeningModel (fun u => (loop i u).proj) t : Vec3),
        (loop i t).vector] ↔ LinearIndependent ℝ
      ![(curveVelocity thickeningModel (fun u => (loop' i u).proj) t : Vec3), (loop' i t).vector]
    have e : (curveVelocity thickeningModel (fun u => (loop' i u).proj) t : Vec3) =
        squashLinear (loop i t).proj.2
          (curveVelocity thickeningModel (fun u => (loop i u).proj) t) := by
      rw [← curveVelocity_squashMap d]
      exact congrArg (fun γ : ℝ → F × ℝ => (curveVelocity thickeningModel γ t : Vec3))
        (funext fun u => (hpl i u).symm)
    rw [e, hvl i t]
    exact (linearIndependent_squashLinear_iff _ _ _).symm
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc i) (Icc 0 1) →
      arcVelocity (fun u => (arc' i u).proj) t =
        squashLinear (arc i t).proj.2 (arcVelocity (fun u => (arc i u).proj) t) := by
    intro i t ht hs
    refine Eq.trans ?_ (arcVelocity_squashMap (γ := fun u => (arc i u).proj) ht
      (((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn hs) t ht
          |>.mdifferentiableWithinAt (by simp)))
    unfold arcVelocity
    rw [mfderivWithin_congr (fun u hu => (hpa i u hu).symm) (hpa i t ht).symm]
    rfl
  have hIoo : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 := fun h => Ioo_subset_Icc_self h
  have hne : (∀ p q : Fin m × Bool, p ≠ q →
        SameBoundaryEdge (arc p.1 (endTime p.2)).proj.1 (arc q.1 (endTime q.2)).proj.1 →
        (arc p.1 (endTime p.2)).proj.2 ≠ (arc q.1 (endTime q.2)).proj.2) ↔
      ∀ p q : Fin m × Bool, p ≠ q →
        SameBoundaryEdge (arc' p.1 (endTime p.2)).proj.1 (arc' q.1 (endTime q.2)).proj.1 →
        (arc' p.1 (endTime p.2)).height ≠ (arc' q.1 (endTime q.2)).height := by
    refine forall_congr' fun p => forall_congr' fun q => forall_congr' fun _ => ?_
    rw [FramedPoint.height, FramedPoint.height, h1a _ _ (endTime_mem_Icc p.2),
      h1a _ _ (endTime_mem_Icc q.2), h2a _ _ (endTime_mem_Icc p.2),
      h2a _ _ (endTime_mem_Icc q.2), Ne, Ne, Real.sigmoid_injective.eq_iff]
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨⟨fun i => (hsl i).1 (h.loops.smooth i), fun i t => ?_, fun i j s t e =>
        h.loops.injective i j s t ((heq (hpl i s) (hpl j t)).2 e),
        fun i t => (hil i t (h.loops.smooth i)).1 (h.loops.independent i t)⟩,
      fun i => (hsa i).1 (h.smooth i),
      fun i j s hs t ht e => h.injective i j s hs t ht ((heq (hpa i s hs) (hpa j t ht)).2 e),
      fun i j s t ht e => h.disjoint i j s t ht ((heq (hpl i s) (hpa j t ht)).2 e),
      fun i t => ?_, fun i t ht => ?_, fun i t => h1l i t ▸ h.loop_interior i t,
      fun i t ht => h1a i t (hIoo ht) ▸ h.arc_interior i t ht,
      fun i b => h1a i _ (endTime_mem_Icc b) ▸ h.end_boundary i b,
      fun i b => ?_, fun i t ht => ?_, fun i b => ?_, hne.1 hd⟩
    · exact (hl i _).symm.trans ((congrArg squashPoint (h.loops.periodic i t)).trans (hl i t))
    · rw [FramedPoint.height, h2l]
      exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
    · rw [FramedPoint.height, h2a i t ht]
      exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
    · rw [hvel i _ (endTime_mem_Icc b) (h.smooth i)]
      exact h.transverse i b
    · rw [hvel i t ht (h.smooth i), hva i t ht, linearIndependent_squashLinear_iff]
      exact h.independent i t ht
    · obtain ⟨c, hc, e⟩ := h.vertical i b
      exact ⟨_, mul_pos (squashSpeed_pos _) hc, by rw [hva i _ (endTime_mem_Icc b), e]; rfl⟩
  · intro h
    refine ⟨⟨⟨fun i => (hsl i).2 (h.loops.smooth i), fun i t => ?_, fun i j s t e =>
        h.loops.injective i j s t ((heq (hpl i s) (hpl j t)).1 e),
        fun i t => (hil i t ((hsl i).2 (h.loops.smooth i))).2 (h.loops.independent i t)⟩,
      fun i => (hsa i).2 (h.smooth i),
      fun i j s hs t ht e => h.injective i j s hs t ht ((heq (hpa i s hs) (hpa j t ht)).1 e),
      fun i j s t ht e => h.disjoint i j s t ht ((heq (hpl i s) (hpa j t ht)).1 e),
      fun i t => h1l i t ▸ h.loop_interior i t,
      fun i t ht => h1a i t (hIoo ht) ▸ h.arc_interior i t ht,
      fun i b => h1a i _ (endTime_mem_Icc b) ▸ h.end_boundary i b,
      fun i b => mem_univ _, fun i b => ?_, fun i t ht => ?_, fun i b => ?_⟩, hne.2 h.heights_ne⟩
    · exact injective_squashPoint ((hl i _).trans
        ((h.loops.periodic i t).trans (hl i t).symm))
    · have := h.transverse i b
      rw [hvel i _ (endTime_mem_Icc b) ((hsa i).2 (h.smooth i))] at this
      exact this
    · have := h.independent i t ht
      rwa [hvel i t ht ((hsa i).2 (h.smooth i)), hva i t ht,
        linearIndependent_squashLinear_iff] at this
    · obtain ⟨c, hc, e⟩ := h.vertical i b
      refine ⟨c / squashSpeed (arc i (endTime b)).proj.2, div_pos hc (squashSpeed_pos _), ?_⟩
      rw [hva i _ (endTime_mem_Icc b)] at e
      have e' : (((arc i (endTime b)).vector.1,
          squashSpeed (arc i (endTime b)).proj.2 * (arc i (endTime b)).vector.2) : Vec3) =
          (0, c) := e
      simp only [Prod.mk.injEq] at e'
      exact Prod.ext e'.1 (by rw [← e'.2, mul_div_cancel_left₀ _ (squashSpeed_pos _).ne'])

/-! ### The stated tangles -/

/-- **Families of tangles are isotopies of stated tangles**: a smooth family of framed curves with
the properties of a tangle, from `α` to `β` with its components renumbered and some of them run
backwards, when the ends have the same states. -/
theorem isIsotopic_of_family (α β : Canon.Skein.StatedTangle F)
    {Φ : Fin α.numLoops → ℝ × ℝ → FramedPoint F} {Ψ : Fin α.numArcs → ℝ × ℝ → FramedPoint F}
    (hΦ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i) (Icc 0 1 ×ˢ univ))
    (hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ j) (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleBand (fun i t => Φ i (u, t)) fun j t => Ψ j (u, t))
    (hα : ∀ i t, Φ i (0, t) = α.loop i t)
    (hα' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Ψ j (0, t) = α.arc j t)
    (π : Fin α.numLoops ≃ Fin β.numLoops) (ε : Fin α.numLoops → Bool)
    (τ : Fin α.numArcs ≃ Fin β.numArcs) (η : Fin α.numArcs → Bool)
    (hβ : ∀ i t, Φ i (1, t) = β.loop (π i) (if ε i then -t else t))
    (hβ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Ψ j (1, t) = β.arc (τ j) (if η j then 1 - t else t))
    (hσ : ∀ j b, β.state (τ j, η j ^^ b) = α.state (j, b)) : α.IsIsotopic β := by
  let k : ℝ → ℝ := Real.smoothTransition
  have hk : ∀ s, k s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (k p.1, p.2) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  have hk0 : k 0 = 0 := Real.smoothTransition.zero
  have hk1 : k 1 = 1 := Real.smoothTransition.one
  refine Relation.EqvGen.rel _ _ ⟨τ, η, ⟨π, ε, fun i p => Φ i (k p.1, p.2),
    fun j p => Ψ j (k p.1, p.2), fun i => ?_, fun j => ?_, fun s => h _ (hk s), fun i t => ?_,
    fun j t ht => ?_, fun i t => ?_, fun j t ht => ?_⟩, hσ⟩
  · rw [← contMDiffOn_univ]
    exact (hΦ i).comp hc.contMDiffOn fun p _ => ⟨hk p.1, mem_univ _⟩
  · exact (hΨ j).comp hc.contMDiffOn fun p hp => ⟨hk p.1, hp.2⟩
  · simp only [hk0, hα]
  · simp only [hk0, hα' j t ht]
  · simp only [hk1, hβ]
  · simp only [hk1, hβ' j t ht]

/-- Renumbered and turned stated tangles are isotopic. -/
theorem isIsotopic_of_turn (α β : Canon.Skein.StatedTangle F)
    (π : Fin α.numLoops ≃ Fin β.numLoops) (ε : Fin α.numLoops → Bool)
    (τ : Fin α.numArcs ≃ Fin β.numArcs) (η : Fin α.numArcs → Bool)
    (hβ : ∀ i t, α.loop i t = β.loop (π i) (if ε i then -t else t))
    (hβ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, α.arc j t = β.arc (τ j) (if η j then 1 - t else t))
    (hσ : ∀ j b, β.state (τ j, η j ^^ b) = α.state (j, b)) : α.IsIsotopic β :=
  isIsotopic_of_family α β (Φ := fun i p => α.loop i p.2) (Ψ := fun j p => α.arc j p.2)
    (fun i => ((α.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff).contMDiffOn)
    (fun j => (α.isTangleBand.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2)
    (fun _ _ => α.isTangleBand) (fun _ _ => rfl) (fun _ _ _ => rfl) π ε τ η hβ hβ' hσ

/-- The stated tangle of framed curves of arbitrary height. -/
def lower (h : IsTallTangle loop arc) (σ : Fin m → Bool → ℤˣ) : Canon.Skein.StatedTangle F where
  numLoops := n
  numArcs := m
  loop i t := squashPoint (loop i t)
  arc j t := squashPoint (arc j t)
  isTangleBand := (isTallTangle_iff (fun _ _ => rfl) fun _ _ _ => rfl).1 h
  state p := σ p.1 p.2

/-- **Families of framed curves are isotopies of the stated tangles.** -/
theorem isIsotopic_lower_of_family {Φ : Fin n → ℝ × ℝ → FramedPoint F}
    {Ψ : Fin m → ℝ × ℝ → FramedPoint F}
    (hΦ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i) (Icc 0 1 ×ˢ univ))
    (hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ j) (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsTallTangle (fun i t => Φ i (u, t)) fun j t => Ψ j (u, t))
    (σ : Fin m → Bool → ℤˣ) :
    (lower (h 0 (left_mem_Icc.2 zero_le_one)) σ).IsIsotopic
      (lower (h 1 (right_mem_Icc.2 zero_le_one)) σ) :=
  isIsotopic_of_family _ _ (Φ := fun i p => squashPoint (Φ i p))
    (Ψ := fun j p => squashPoint (Ψ j p)) (fun i => contMDiff_squashPoint.comp_contMDiffOn (hΦ i))
    (fun j => contMDiff_squashPoint.comp_contMDiffOn (hΨ j))
    (fun u hu => (isTallTangle_iff (fun _ _ => rfl) fun _ _ _ => rfl).1 (h u hu))
    (fun _ _ => rfl) (fun _ _ _ => rfl) (Equiv.refl _) (fun _ => false) (Equiv.refl _)
    (fun _ => false) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ b => by cases b <;> rfl

end Published2.Links.StatedTangle
