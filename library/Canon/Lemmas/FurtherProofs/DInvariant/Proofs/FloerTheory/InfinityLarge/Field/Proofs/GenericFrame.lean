import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.GenericSurface
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Proofs.Frame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Proofs.Total

/-!
# Winding frames on complex structures generic for chosen turns

A diagram with analytic data has no holomorphic sphere through its generators, and the crossings
of a winding diagram depend on its turns.  So the complex structure is chosen after the turns: the
frame is carried by a diffeomorphism to a surface generic for them.  The bound on the turns of
the classes near the middle is read on the smooth frame, so it does not depend on that choice.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.exists_middle_class_transport`: one bound for
  all carried frames.
* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.exists_generic_frames`: the frames.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real

open Set Function Metric HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis

open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
  FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame FloerAnalysis.Diag

open FloerAnalysis.Isotopy (IsBand)

namespace FurtherProofs.DInvariant.FloerTheory.InfinityLarge

open _root_.FloerTheory

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
  (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')

/-- A twist of a band carried along. -/
theorem bandShift_diffeomorph_comp {G : ℝ × ℝ → S} (hG : IsBand G) (h : ℝ → ℝ) (x : S) :
    bandShift (e ∘ G) h (e x) = e (bandShift G h x) := by
  by_cases hx : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ x
  · rw [bandShift_of_notMem h hx]
    exact bandShift_of_notMem h fun p hp he => hx p hp (e.injective he)
  push Not at hx
  obtain ⟨p, hp, rfl⟩ := hx
  rw [hG.bandShift_apply h hp]
  exact (isBand_diffeomorph_comp e hG).bandShift_apply h hp

variable [RiemannSurface S] [RiemannSurface S'] {d : ℕ} (F : WindingFrame S d)
  (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det)

/-- The translates of a frame carried along. -/
theorem longFamily_transport :
    (F.transport e hpos).longFamily = fun j => e ∘ F.longFamily j := by
  funext j
  show update (fun j => graphCircle (⇑e ∘ F.band j) translateHeight) F.μ (⇑e ∘ F.long) j =
    ⇑e ∘ update (fun j => graphCircle (F.band j) translateHeight) F.μ F.long j
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [update_self, update_self]
  · rw [update_of_ne hj, update_of_ne hj, diffeomorph_comp_graphCircle]

/-- The winding families of a frame carried along. -/
theorem winding_transport (a b : ℕ) :
    (F.transport e hpos).winding a b = fun j => e ∘ F.winding a b j := by
  funext j
  show windingFamily (⇑e ∘ F.band F.μ) (F.transport e hpos).longFamily F.μ _ _ a b j = _
  rw [longFamily_transport, windingFamily]
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [update_self, winding, windingFamily, update_self]
    exact funext fun u => bandShift_diffeomorph_comp e (F.isBand _) _ _
  · rw [update_of_ne hj, winding, windingFamily, update_of_ne hj]

omit [RiemannSurface S] [RiemannSurface S'] in
/-- Lifts along circles carried along are lifts along the circles. -/
theorem isCircleLift_comp_symm {f : C(S, Circle)} {c : Circle → S} {L : ℝ → ℝ} :
    IsCircleLift (f.comp ⟨e.symm, e.symm.continuous⟩) (⇑e ∘ c) L ↔ IsCircleLift f c L := by
  simp [IsCircleLift]

/-- The crossing tuples of circles carried along are those of the circles. -/
theorem isCrossingTuple_transport {c : Fin d → Circle → S} {σ : Fin d → Circle} :
    IsCrossingTuple (range ∘ (F.transport e hpos).lower) (fun j => ⇑e ∘ c j) σ ↔
      IsCrossingTuple (range ∘ F.lower) c σ :=
  exists_congr fun p => forall_congr' fun j => by
    show e (c j (σ j)) ∈ range (⇑e ∘ F.lower (p j)) ↔ _
    rw [range_comp]
    exact e.injective.mem_set_image

/-- The data of a winding diagram carried along, with the same lifts. -/
theorem isWindingData_transport {Hb H : Fin d → ℝ → ℝ}
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H) :
    IsWindingData ((F.transport e hpos).band (F.transport e hpos).μ) (F.transport e hpos).lower
      (F.transport e hpos).core (F.transport e hpos).longFamily
      ((F.transport e hpos).level (F.transport e hpos).μ) (F.transport e hpos).μ
      (F.transport e hpos).s₀ (fun _ => id) (F.transport e hpos).map Hb H := by
  set F' := F.transport e hpos with hF'
  have hmem : ∀ (i : Fin d) (x : S), e x ∈ range (F'.lower i) ↔ x ∈ range (F.lower i) :=
    fun i x => by
      show e x ∈ range (⇑e ∘ F.lower i) ↔ _
      rw [range_comp]
      exact e.injective.mem_set_image
  have hl : ∀ j, F'.longFamily j = ⇑e ∘ F.longFamily j :=
    congrFun (longFamily_transport e F hpos)
  have hc : ∀ j u, F'.core j u = e (F.core j u) := fun j u => rfl
  refine ⟨F'.isBand _, F'.isRadial _, F'.lower_disjoint, ?_, fun i h => hW.notMem_level i h,
    F'.core_exp _, F'.map_lower, isCircleLift_comp_symm e |>.2 hW.isLift_meridian,
    hW.degree_meridian, fun j => hl j ▸ (isCircleLift_comp_symm e).2 (hW.isLift j),
    hW.degree_zero, fun j hj i => ?_, fun j hj i u hu => hW.turns_eq j hj i u ?_⟩
  · rw [show F'.longFamily F'.μ = F'.long from update_self ..]
    exact F'.isRadius
  · have h := hW.bijOn j hj i
    simp only [hl, hc, comp_apply, hmem]
    exact h
  · rwa [hc, hmem] at hu

/-- **The classes near the middle with one bound for all carried frames.** -/
theorem exists_middle_class_transport {Hb H : Fin d → ℝ → ℝ}
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H) :
    ∃ B : ℤ, ∀ a b : ℕ, B < a → B ≤ b → ∀ (S' : Type) [TopologicalSpace S'] [ChartedSpace ℂ S']
      [RiemannSurface S'] [Nonempty S'] (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
      (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det),
      let F' := F.transport e hpos
      ∀ Hw : Fin d → ℝ → ℝ, (∀ j, IsCircleLift F'.map (F'.winding a b j) (Hw j)) →
      let lab := fun x : ↥(torus (range ∘ F'.lower) ∩ torus (range ∘ F'.winding a b)) =>
        surgeryLabel (a + b + 1) (F'.winding a b) Hw x.1
      ∃ l₀ : ZMod (a + b + 1), ∀ t : ℤ, B - t < a → B + t ≤ b →
        ∃ E : ↥(torus (range ∘ F'.lower) ∩ torus (range ∘ F'.core)) ≃
          {x // lab x ∈ ({l₀ - t} : Set (ZMod (a + b + 1)))},
        ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F'.lower) F'.core σ ∧
          v.1 = SymmetricProductSpace.mk (fun j => F'.core j (σ j)) ∧ k ≤ a + b ∧
          t = (k : ℤ) - a - baseTurns F'.s₀ F'.μ Hb σ ∧
          (E v).1.1 = SymmetricProductSpace.mk fun j => F'.winding a b j
            (windingTuple (fun _ => id) F'.μ (1 / 2) (1 / 4) a b F'.s₀ σ k j) := by
  obtain ⟨C, hC⟩ := hW.exists_label isMiddle (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨B₁, hB₁⟩ := exists_bound_crossingTuples F.finite_core_lower (baseTurns F.s₀ F.μ Hb)
  obtain ⟨B₂, hB₂⟩ := exists_bound_crossingTuples F.finite_longFamily_lower (longTurns H)
  refine ⟨|C| + max B₁ B₂, fun a b ha hb S' _ _ _ _ e hpos => ?_⟩
  intro F' Hw hHw lab
  have hW' := isWindingData_transport e F hpos hW
  obtain ⟨Hμ, hHμ, h0⟩ := exists_windingLift_init hW'.isRadius hW'.isBand a b isMiddle
    (by norm_num) (hW'.isLift F'.μ)
  have hwind := winding_transport e F hpos a b
  have hHμ' : IsCircleLift F.map
      (windingCurve (F.band F.μ) (F.longFamily F.μ) (1 / 2) (1 / 4) a b) Hμ := by
    have h : F'.winding a b F.μ =
        windingCurve (F'.band F'.μ) (F'.longFamily F'.μ) (1 / 2) (1 / 4) a b := update_self ..
    have h' : F.winding a b F.μ =
        windingCurve (F.band F.μ) (F.longFamily F.μ) (1 / 2) (1 / 4) a b := update_self ..
    have hw : F'.winding a b F.μ = ⇑e ∘ F.winding a b F.μ := congrFun hwind F.μ
    refine (isCircleLift_comp_symm e).1 ?_
    rw [← h', ← hw, h]
    exact hHμ
  obtain ⟨hband, hout⟩ := hC a b hHμ' h0
  have hcore : ∀ {σ}, IsCrossingTuple (range ∘ F'.lower) F'.core σ →
      IsCrossingTuple (range ∘ F.lower) F.core σ := fun {σ} h =>
    (isCrossingTuple_transport e F hpos).1 h
  have hlong : ∀ {τ}, IsCrossingTuple (range ∘ F'.lower) F'.longFamily τ →
      IsCrossingTuple (range ∘ F.lower) F.longFamily τ := fun {τ} h =>
    (isCrossingTuple_transport e F hpos).1 (longFamily_transport e F hpos ▸ h)
  obtain ⟨K, hK⟩ := exists_surgeryLabel_eq_add (N := a + b + 1) (fun j => by
      rcases eq_or_ne j F'.μ with rfl | hj
      · simpa [winding, windingFamily] using hHμ
      · simpa [winding, windingFamily, hj] using hW'.isLift j :
      ∀ j, IsCircleLift F'.map (F'.winding a b j) (update H F'.μ Hμ j)) hHw
  refine ⟨((C - a : ℤ) : ZMod (a + b + 1)) + K, fun t hta htb => ?_⟩
  obtain ⟨E, hE⟩ := hW'.exists_classEquiv isMiddle (by norm_num) F'.isCurveFamily_core
    (F'.isCurveFamily_winding a b) (fun σ k hσ hk => hband σ k (hcore hσ) hk)
    (fun τ hτ => hout τ (hlong hτ))
    (fun σ hσ => (hB₁ σ (hcore hσ)).trans (le_max_left _ B₂))
    (fun τ hτ => (hB₂ τ (hlong hτ)).trans (le_max_right B₁ _)) (t := t) hta htb
  refine ⟨E.trans (Equiv.subtypeEquivRight fun x => ?_), fun v => ?_⟩
  · rw [mem_singleton_iff]
    show _ ↔ surgeryLabel (a + b + 1) (F'.winding a b) Hw x.1 = _
    rw [hK x.1, Int.cast_sub (C - a) t, sub_eq_add_neg _ ((t : ℤ) : ZMod (a + b + 1)),
      sub_eq_add_neg _ ((t : ℤ) : ZMod (a + b + 1)), add_right_comm _ K]
    exact ⟨fun h => congrArg (· + K) h, fun h => add_right_cancel h⟩
  have hσ : IsCrossingTuple (range ∘ F'.lower) F'.core (torusParam F'.core v.1) :=
    (generatorEquiv F'.isCurveFamily_core _ v).2
  have hle := abs_le.1 ((hB₁ _ (hcore hσ)).trans (le_max_left _ B₂))
  have hC0 := abs_nonneg C
  refine ⟨_, ((a : ℤ) + baseTurns F'.s₀ F'.μ Hb (torusParam F'.core v.1) + t).toNat, hσ,
    (mk_torusParam v.2.2).symm, ?_, ?_, ?_⟩
  · change ((a : ℤ) + baseTurns F.s₀ F.μ Hb _ + t).toNat ≤ a + b
    omega
  · change t = (((a : ℤ) + baseTurns F.s₀ F.μ Hb _ + t).toNat : ℤ) - a - baseTurns F.s₀ F.μ Hb _
    omega
  · rw [← hE v]
    exact (mk_torusParam (E v).1.2.2).symm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}

/-- **Frames generic for given turns.**  With one bound on the turns, for each `a` and `b` beyond
it there is a frame of the knot whose diagrams of the manifold and of the surgery with `a + b`
turns have no sphere through their generators, with its far data and middle classes. -/
theorem exists_generic_frames (ho : T.PreservesOrientation oY) {u : C(↥K.complement, Circle)}
    (hu : IsSeifertMap T u) :
    ∃ B : ℕ, ∀ a b : ℕ, B < a → B ≤ b →
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
        (_ : Nonempty S) (d : ℕ) (F : WindingFrame S d) (Hb H : Fin d → ℝ → ℝ),
        IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
          (fun _ => id) F.map Hb H ∧
        ((F.tripleW a b).pair 0 2 (by decide)).IsDiagramOf oY ∧
        (∀ (N : Type) [TopologicalSpace N] [T2Space N]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
          (o : Manifold.Orientation (𝓡 3) N),
          IsOrientedDehnSurgery oY T (fun _ => ((a + b + 1 : ℕ) : ℤ)) (fun _ => 1) o →
          ((F.tripleW a b).pair 0 1 (by decide)).IsDiagramOf o ∧
            ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o) ∧
        (∀ c : Fin d → Circle → S, c = F.core ∨ c = F.winding a b →
          ∀ u v : ℂ → SymmetricProductSpace S d, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u →
            MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
            u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ c) → ∀ z, u z = u 0) ∧
        (∃ (Q K' : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
          (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
          HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
          F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
          ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K') ∧
        ∀ Hw : Fin d → ℝ → ℝ, (∀ j, IsCircleLift F.map (F.winding a b j) (Hw j)) →
          let lab := fun x : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)) =>
            surgeryLabel (a + b + 1) (F.winding a b) Hw x.1
          ∃ l₀ : ZMod (a + b + 1), ∀ t : ℤ, (B : ℤ) - t < a → (B : ℤ) + t ≤ b →
            ∃ E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
              {x // lab x ∈ ({l₀ - t} : Set (ZMod (a + b + 1)))},
            ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
              v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
              t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
              (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
                (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j) := by
  obtain ⟨t, φ, a₀, δ, θ₀, hδ, -, hφ, hH, hfeet, hlong⟩ := exists_tunnelFrame oY T
  obtain ⟨X, _, _, _, _, _, _, oX, C, h⟩ := exists_surfaceCollar oY hφ hH
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, hS, hΦ, -⟩ :=
    Diag.exists_generic_complexStructure (h.isOfType ho hφ hH) oX (finite_empty (α := X))
  obtain ⟨F, δ₀, σ, W, Q, K', circ, lo, hi, ch, q, hfar, hQ₁, hQ₂, hK'⟩ :=
    exists_tubeFrame h ho hu hφ hH hoS Φ hΦ hS
      (lt_min hδ one_pos) (min_le_right δ 1)
      (fun a θ ha => hfeet a θ (ha.trans (by linarith [min_le_left δ 1]))) hlong
  obtain ⟨Hb, H, hW⟩ := F.isWindingData
  obtain ⟨B, hB⟩ := exists_middle_class_transport F hW
  refine ⟨B.toNat, fun a b ha hb => ?_⟩
  -- a structure generic for the crossings of the two diagrams
  have hP : ((circleSet F.lower ∩ circleSet F.core) ∪
      (circleSet F.lower ∩ circleSet (F.winding a b))).Finite :=
    (finite_curves_inter F.isCurveFamily_lower F.isCurveFamily_core F.crosses_lower_core).union
      (finite_curves_inter F.isCurveFamily_lower (F.isCurveFamily_winding a b)
        (F.crosses_lower_winding a b))
  obtain ⟨S₁, _, _, _, _, e, hpos, hgen⟩ :=
    GradingDefect.exists_diffeomorph_generic_of_isOfType hS hP
  obtain ⟨o₁, ho₁⟩ := Diag.exists_complexPositive_orientation S₁
  have he : oS.Preserves o₁ e := fun x =>
    Manifold.Orientation.preservesAt_of_det_mfderiv_pos (hoS x) (ho₁ (e x)) rfl (hpos x)
  let Φ₁ : S₁ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X := e.symm.trans Φ
  have hΦ₁ : o₁.Preserves oX Φ₁ := he.diffeomorph_symm.diffeomorph_trans hΦ
  have hΦe : ∀ x, Φ₁ (e x) = Φ x := fun x => congrArg Φ (e.symm_apply_apply x)
  have W' := W.transport (ι' := level C ∘ Φ₁) e hpos
    (funext fun x => congrArg (level C) (hΦe x))
  refine ⟨S₁, ‹_›, ‹_›, ‹_›, ‹_›, t + 1, F.transport e hpos, Hb, H,
    isWindingData_transport e F hpos hW, W'.isDiagramOf_tripleW_core h ho hφ hH ho₁ hΦ₁ a b,
    fun N _ _ _ _ o hN => ?_, fun c hc => ?_,
    ⟨e '' Q, e '' K', circ ∘ e.symm, lo ∘ e.symm, hi ∘ e.symm,
      fun x => HS.mapChart e (ch (e.symm x)), fun x k => e (q (e.symm x) k),
      hfar.map_diffeomorph e F.lower_isSmoothEmbedding F.isCurveFamily_lower
        (fun j => (F.isSmoothEmbedding_core j).isEmbedding.continuous) hpos,
      mem_image_of_mem e hQ₁, mem_image_of_mem e hQ₂,
      fun j p hp hm => ?_⟩,
    fun Hw hHw => ?_⟩
  · have hZ := W'.isDiagramOf_tripleZ h hφ hH ho₁ hΦ₁ a b hN
    exact ⟨(F.transport e hpos).isDiagramOf_tripleW a b hZ, hZ⟩
  · have hsub : ∀ (c₀ : Fin (t + 1) → Circle → S), (∀ i j, range (F.lower i) ∩ range (c₀ j) ⊆
        (circleSet F.lower ∩ circleSet F.core) ∪
          (circleSet F.lower ∩ circleSet (F.winding a b))) →
        c = (fun j => ⇑e ∘ c₀ j) → _ := fun c₀ hc₀ he => he ▸ hgen F.lower c₀ F.lower_disjoint hc₀
    rcases hc with rfl | rfl
    · exact hsub F.core (fun i j x hx => Or.inl ⟨mem_iUnion.2 ⟨i, hx.1⟩, mem_iUnion.2 ⟨j, hx.2⟩⟩)
        (F.core_transport e hpos)
    · exact hsub (F.winding a b)
        (fun i j x hx => Or.inr ⟨mem_iUnion.2 ⟨i, hx.1⟩, mem_iUnion.2 ⟨j, hx.2⟩⟩)
        (winding_transport e F hpos a b)
  · obtain ⟨x, hx, hxe⟩ := hm
    exact hK' j p hp (e.injective hxe ▸ hx)
  · obtain ⟨l₀, hl₀⟩ := hB a b (by omega) (by omega) S₁ e hpos Hw hHw
    exact ⟨l₀, fun s hs₁ hs₂ => hl₀ s (by omega) (by omega)⟩

end FurtherProofs.DInvariant.FloerTheory.InfinityLarge

end
