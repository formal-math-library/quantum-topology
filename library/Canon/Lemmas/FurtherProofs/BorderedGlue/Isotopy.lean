/-
Isotopies of the right β-circles off a witness, from small translates and small fingers.
-/
import Canon.Lemmas.FloerAnalysis.ISO.TransverseLift
import Canon.Lemmas.FurtherProofs.BorderedGlue.Steps
import Canon.Lemmas.FloerApplications.Signs.Finger.StepMoves
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings

/-!
# Isotopies off a witness

Nodes follow isotopies of the glued surface that avoid the fixed side and the witness: the
isotopy is carried out by homeomorphisms, which read on the piece keep the circles
non-separating.  Subdivided into elementary steps the isotopy is a chain of small translates and
small fingers, so an invariant property holds at both ends or at neither.

## Main results

* `FurtherProofs.BorderedGlue.IsRightNode.move`: nodes follow isotopies.
* `FurtherProofs.BorderedGlue.iff_of_isotopy`: an invariant property along an isotopy.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsCircleWitness IsBandFamily IsCircleSystem IsTransverse bandCurve
  waveGraph exists_periodic_isotopy isCircleSystem_comp_exp isTransverse_comp_exp
  exists_homeomorphs_of_isotopy disjoint_of_isotopy isSmoothCircleIsotopy_mono)
open FarFloer.Signs (isCircleSystem_core)

noncomputable section

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {W : PointedMatchedCircle k}
  {L : AnalyticBorderedDiagram W.reverse} [NeZero L.genus]
  {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
  {c c' : Fin H.genus → Circle → GluedSurface L H}

omit [NeZero L.genus] in
/-- The glued basepoint is on the fixed side. -/
theorem gluedBasepoint_mem_fixedSide : gluedBasepoint L H ∈ fixedSide L H := by
  set z : ℂ := (((1 / 4 : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) with hz
  have hn : ‖z‖ = 1 / 4 := norm_neckAt (by norm_num)
  rintro ⟨y, hy, he⟩
  have h : right L H (H.endChart.symm (1 / (16 * z))) = right L H y := by
    rw [he, gluedBasepoint, neckAt, ← hz,
      left_symm_eq_right L H (by rw [hn]; norm_num) (by rw [hn]; norm_num)]
  have h4 : ‖1 / (16 * z)‖ = 1 / 4 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, hn]
    norm_num
  have hb : 1 / (16 * z) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, h4]; norm_num
  have hsrc : H.endChart.symm (1 / (16 * z)) ∈ (right L H).source := by
    rw [right_source, symm_notMem_disc_iff H hb, h4]
    norm_num
  refine hy (subset_closure ?_)
  rw [← (right L H).injOn hsrc (mem_source_of_notMem_closure L H hy) h]
  exact H.endChart.map_target (mem_endChart_target H (mem_ball_zero_iff.1 hb))

/-- The basepoints of the glued diagram are on the fixed side. -/
theorem range_w_subset_fixedSide : range (gluedBased L H).w ⊆ fixedSide L H := by
  rintro _ ⟨k, rfl⟩
  exact gluedBasepoint_mem_fixedSide

variable (L H) in
/-- The ranges of the upper circles are the left ones and the right ones. -/
theorem range_upperWith (c : Fin H.genus → Circle → GluedSurface L H) :
    range (range ∘ upperWith L H c) =
      range (fun j => range (left L H ∘ L.beta j)) ∪ range (range ∘ c) := by
  unfold upperWith
  refine ((upperIndex L H).surjective.range_comp
    (range ∘ Sum.elim (fun j => left L H ∘ L.beta j) c)).trans ?_
  rw [← Sum.elim_comp_inl_inr (range ∘ Sum.elim (fun j => left L H ∘ L.beta j) c)]
  exact Set.Sum.elim_range _ _

/-- An isotopy of the right circles off the fixed side is one of all upper circles. -/
theorem isSmoothCircleIsotopy_upperWith {A : Set (GluedSurface L H)}
    (hA : ∀ j, Disjoint (range (left L H ∘ L.beta j)) A)
    (hiso : IsSmoothCircleIsotopy (fixedSide L H ∪ A) c c') :
    IsSmoothCircleIsotopy A (upperWith L H c) (upperWith L H c') := by
  obtain ⟨F, hF, h0, h1, hall⟩ := hiso
  have hl : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (left L H ∘ L.beta j) := fun j =>
    (upperCircle_spec L H).1 (.inl j)
  have hends : ∀ (t : ℝ) (G : Fin H.genus → Circle → GluedSurface L H),
      (range fun j => range fun u => F j (t, u)) = range (range ∘ G) →
      (range fun i => range fun u => Sum.elim (fun j (p : ℝ × Circle) => left L H (L.beta j p.2))
        F (upperIndex L H i) (t, u)) = range (range ∘ upperWith L H G) := fun t G hG => by
    refine Eq.trans (Eq.trans (congrArg range (funext fun i => ?_))
      (range_upperWith L H fun j u => F j (t, u)))
      ((congrArg (_ ∪ ·) hG).trans (range_upperWith L H G).symm)
    show range (fun u => Sum.elim _ F (upperIndex L H i) (t, u)) =
      range (Sum.elim _ (fun j u => F j (t, u)) (upperIndex L H i))
    generalize upperIndex L H i = x
    rcases x with j | j <;> rfl
  refine ⟨fun i => Sum.elim (fun j (p : ℝ × Circle) => left L H (L.beta j p.2))
    F (upperIndex L H i), fun i => ?_, ?_, ?_, fun t ht => ⟨fun i => ?_, fun i j hij => ?_⟩⟩
  · show ContMDiff _ _ _ (Sum.elim _ F (upperIndex L H i))
    generalize upperIndex L H i = x
    rcases x with j | j
    exacts [(hl j).contMDiff.comp contMDiff_snd, hF j]
  · exact hends 0 c h0
  · exact hends 1 c' h1
  · show Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
        (fun u => Sum.elim _ F (upperIndex L H i) (t, u))
      ∧ Disjoint (range fun u => Sum.elim _ F (upperIndex L H i) (t, u)) A
    generalize upperIndex L H i = x
    rcases x with j | j
    exacts [⟨hl j, hA j⟩, ⟨((hall t ht).1 j).1, ((hall t ht).1 j).2.mono_right subset_union_right⟩]
  · have hne := (upperIndex L H).injective.ne hij
    show Disjoint (range fun u => Sum.elim _ F (upperIndex L H i) (t, u))
      (range fun u => Sum.elim _ F (upperIndex L H j) (t, u))
    revert hne
    generalize upperIndex L H i = x
    generalize upperIndex L H j = y
    have key : ∀ a b, Disjoint (range fun u => left L H (L.beta a u))
        (range fun u => F b (t, u)) := fun a b => disjoint_left.2 fun p ⟨u, hu⟩ hp =>
      disjoint_left.1 ((hall t ht).1 b).2 hp (Or.inl (hu ▸ left_mem_fixedSide L H
        (beta_notMem L a u)))
    rcases x with a | a <;> rcases y with b | b <;> intro hne
    exacts [(upperCircle_spec L H).2 hne, key a b, (key b a).symm,
      (hall t ht).2 fun h => hne (congrArg _ h)]

/-- Systems follow isotopies that avoid the fixed side. -/
theorem IsRightSystem.move (h : IsRightSystem L H c)
    (hiso : IsSmoothCircleIsotopy (fixedSide L H) c c')
    (hemb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' j))
    (hdis : Pairwise fun i j => Disjoint (range (c' i)) (range (c' j))) :
    IsRightSystem L H c' := by
  classical
  have : CompactSpace (GluedSurface L H) := (gluedBased L H).isOfType.compactSpace
  refine ⟨hemb, hdis, disjoint_of_isotopy hiso, ?_⟩
  obtain ⟨e, -, -, hfix, hrange⟩ := exists_homeomorphs_of_isotopy (isClosed_fixedSide L H) hiso
  set g := (e 1).symm with hg
  have hgfix : ∀ x ∈ fixedSide L H, g x = x := fun x hx =>
    (e 1).symm_apply_eq.2 (hfix x hx 1).symm
  have hgout : ∀ x ∉ fixedSide L H, g x ∉ fixedSide L H := fun x hx hgx => by
    have := g.injective (hgfix _ hgx)
    exact hx (this ▸ hgx)
  -- the homeomorphism read on the piece
  set k : H.Surface → H.Surface := fun y =>
    if y ∈ (right L H).source then (right L H).symm (g (right L H y)) else y with hk
  have hout : ∀ {y}, y ∉ closure H.endChart.source → right L H y ∉ fixedSide L H :=
    fun {y} hy => not_not.2 ⟨y, hy, rfl⟩
  have hkid : ∀ y ∈ H.endChart.source, k y = y := fun y hy => by
    by_cases hs : y ∈ (right L H).source
    · have hfy : right L H y ∈ fixedSide L H := by
        rintro ⟨y', hy', he⟩
        rw [(right L H).injOn (mem_source_of_notMem_closure L H hy') hs he] at hy'
        exact hy' (subset_closure hy)
      simp only [hk, if_pos hs, hgfix _ hfy, (right L H).left_inv hs]
    · simp only [hk, if_neg hs]
  have hmaps : MapsTo (fun y => g (right L H y)) (right L H).source (right L H).target := by
    intro y hy
    by_cases hfy : right L H y ∈ fixedSide L H
    · show g (right L H y) ∈ _
      rw [hgfix _ hfy]
      exact (right L H).map_source hy
    · exact (symm_notMem_closure L H (hgout _ hfy)).1
  have hkc : Continuous k := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ H.endChart.source
    · exact continuousAt_id.congr (eventually_of_mem (H.endChart.open_source.mem_nhds hy)
        fun z hz => (hkid z hz).symm)
    · have hs : y ∈ (right L H).source :=
        mem_piece' L H (notMem_disc H hy (Metric.ball_subset_ball (by norm_num)))
      refine (ContinuousOn.continuousAt ?_ ((right L H).open_source.mem_nhds hs)).congr
        (eventually_of_mem ((right L H).open_source.mem_nhds hs) fun z hz => (if_pos hz).symm)
      exact (right L H).continuousOn_symm.comp (g.continuous.comp_continuousOn
        (right L H).continuousOn) hmaps
  have hset : ∀ {y}, y ∉ closure H.endChart.source → g (right L H y) ∈ circleSet c' →
      right L H y ∈ circleSet c := by
    intro y _ hm
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    obtain ⟨i, hi⟩ := hrange.symm.le (mem_range_self j)
    have : g (right L H y) ∈ e 1 ⁻¹' range (c i) := hi.ge hj
    rw [mem_preimage, hg, Homeomorph.apply_symm_apply] at this
    exact mem_iUnion.2 ⟨i, this⟩
  set S : Set H.Surface := {H.puncture} ∪ ⋃ j, range ((right L H).symm ∘ c j) with hS
  set S' : Set H.Surface := {H.puncture} ∪ ⋃ j, range ((right L H).symm ∘ c' j) with hS'
  have hmem : ∀ {d : Fin H.genus → Circle → GluedSurface L H},
      Disjoint (fixedSide L H) (circleSet d) → ∀ y, y ∈ ⋃ j, range ((right L H).symm ∘ d j) ↔
        y ∉ closure H.endChart.source ∧ right L H y ∈ circleSet d := by
    intro d hd y
    constructor
    · intro hy
      obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hy
      have hm := symm_notMem_closure L H
        fun hf => disjoint_left.1 hd hf (mem_iUnion.2 ⟨j, u, rfl⟩)
      exact ⟨hm.2, by
        show right L H ((right L H).symm (d j u)) ∈ _
        rw [(right L H).right_inv hm.1]
        exact mem_iUnion.2 ⟨j, u, rfl⟩⟩
    · rintro ⟨hy, hm⟩
      obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨j, u, by
        show (right L H).symm (d j u) = y
        rw [hu, (right L H).left_inv (mem_source_of_notMem_closure L H hy)]⟩
  have hd' := disjoint_of_isotopy hiso
  have himage : k '' Sᶜ = S'ᶜ := by
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨y, hy, rfl⟩ hy'
      by_cases hys : y ∈ closure H.endChart.source
      · have hky : k y = y := by
          by_cases hs : y ∈ (right L H).source
          · have hfy : right L H y ∈ fixedSide L H := by
              rintro ⟨y', hy', he⟩
              rw [(right L H).injOn (mem_source_of_notMem_closure L H hy') hs he] at hy'
              exact hy' hys
            simp only [hk, if_pos hs, hgfix _ hfy, (right L H).left_inv hs]
          · simp only [hk, if_neg hs]
        rw [hky] at hy'
        exact hy (hy'.imp_right fun h' => absurd hys ((hmem hd' y).1 h').1)
      · have hs := mem_source_of_notMem_closure L H hys
        have hm := symm_notMem_closure L H (hgout _ (hout hys))
        have hky : k y = (right L H).symm (g (right L H y)) := if_pos hs
        rw [hky] at hy'
        rcases hy' with hp | hm'
        · exact hm.2 (mem_singleton_iff.1 hp ▸ subset_closure H.endChart_spec.1)
        · refine hy (Or.inr ((hmem h.notMem y).2 ⟨hys, hset hys ?_⟩))
          have := ((hmem hd' _).1 hm').2
          rwa [(right L H).right_inv hm.1] at this
    · by_cases hys : y ∈ closure H.endChart.source
      · refine ⟨y, fun hyS => ?_, ?_⟩
        · exact hy (hyS.imp_right fun h' => absurd hys ((hmem h.notMem y).1 h').1)
        · by_cases hs : y ∈ (right L H).source
          · have hfy : right L H y ∈ fixedSide L H := by
              rintro ⟨y', hy', he⟩
              rw [(right L H).injOn (mem_source_of_notMem_closure L H hy') hs he] at hy'
              exact hy' hys
            simp only [hk, if_pos hs, hgfix _ hfy, (right L H).left_inv hs]
          · simp only [hk, if_neg hs]
      · have hs := mem_source_of_notMem_closure L H hys
        have he1 : e 1 (right L H y) ∉ fixedSide L H := fun hf => by
          have := (e 1).injective (hfix _ hf 1)
          exact hout hys (this ▸ hf)
        have hm := symm_notMem_closure L H he1
        refine ⟨(right L H).symm (e 1 (right L H y)), fun hyS => ?_, ?_⟩
        · rcases hyS with hp | hm'
          · exact hm.2 (mem_singleton_iff.1 hp ▸ subset_closure H.endChart_spec.1)
          · refine hy (Or.inr ((hmem hd' y).2 ⟨hys, ?_⟩))
            have h2 := ((hmem h.notMem _).1 hm').2
            rw [(right L H).right_inv hm.1] at h2
            obtain ⟨i, hi⟩ := mem_iUnion.1 h2
            obtain ⟨j, hj⟩ := hrange.le (mem_range_self i)
            exact mem_iUnion.2 ⟨j, hj.ge hi⟩
        · simp only [hk]
          rw [if_pos ((right L H).map_target hm.1), (right L H).right_inv hm.1, hg,
            Homeomorph.symm_apply_apply, (right L H).left_inv hs]
  exact himage ▸ h.connected.image k hkc.continuousOn

/-- A witness of the glued lower circles and the upper ones stays one along an isotopy of the
right ones that avoids the fixed side and the witness. -/
theorem isCircleWitness_move
    (h : IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower (upperWith L H c))
    (hQ : Q.Finite) (hiso : IsSmoothCircleIsotopy (fixedSide L H ∪ Q) c c') :
    IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower (upperWith L H c') := by
  refine h.move ((finite_range _).union hQ).isClosed subset_rfl
    (isSmoothCircleIsotopy_upperWith (fun j => ?_)
      (isSmoothCircleIsotopy_mono hiso (union_subset subset_union_left
        (union_subset (range_w_subset_fixedSide.trans subset_union_left) subset_union_right))))
  refine ((disjoint_union_right.1 h.1).2.mono_right fun x hx => ?_).symm
  exact mem_iUnion.2 ⟨(upperIndex L H).symm (.inl j), by
    show x ∈ range (Sum.elim _ _ (upperIndex L H ((upperIndex L H).symm (.inl j))))
    rwa [Equiv.apply_symm_apply]⟩

/-- Nodes follow isotopies that avoid the fixed side and the witness. -/
theorem IsRightNode.move (h : IsRightNode L H Q c) (hQ : Q.Finite)
    (hiso : IsSmoothCircleIsotopy (fixedSide L H ∪ Q) c c')
    (hemb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' j))
    (hdis : Pairwise fun i j => Disjoint (range (c' i)) (range (c' j)))
    (hx : CrossesLower L H c') : IsRightNode L H Q c' :=
  ⟨h.system.move (isSmoothCircleIsotopy_mono hiso subset_union_left) hemb hdis, hx,
    isCircleWitness_move h.witness hQ hiso⟩

variable {P : AnalyticBorderedDiagram W → Prop}

/-- **An invariant property along an isotopy.**  It holds at both ends or at neither. -/
theorem iff_of_isotopy (hm : IsRangeInvariant L P) (htr : IsTranslateInvariant L P)
    (hfi : IsFingerInvariant L P) (hQ : Q.Finite) (u : IsRightNode L H Q c)
    (v : IsRightNode L H Q c') (hiso : IsSmoothCircleIsotopy (fixedSide L H ∪ Q) c c') :
    P u.diagram ↔ P v.diagram := by
  have : CompactSpace (GluedSurface L H) := (gluedBased L H).isOfType.compactSpace
  set K : Set (GluedSurface L H) := fixedSide L H ∪ Q
  have hK : IsClosed K := (isClosed_fixedSide L H).union hQ.isClosed
  set α : Fin (gluedBased L H).d → ℝ → GluedSurface L H :=
    fun i => (gluedBased L H).lower i ∘ Circle.exp
  have hα : IsCircleSystem ∅ α := isCircleSystem_comp_exp (gluedBased L H).lower_isSmoothEmbedding
    (gluedBased L H).lower_disjoint fun i => disjoint_empty _
  set N : (Fin H.genus → ℝ → GluedSurface L H) → Fin H.genus → Circle → GluedSurface L H :=
    fun X i => Manifold.circleDescent (X i)
  have hNr : ∀ X, IsCircleSystem K X → ∀ i, range (N X i) = range (X i) := fun X hX i =>
    Manifold.range_circleDescent (hX.periodic i)
  have hNd : ∀ X, IsCircleSystem K X →
      Pairwise fun i j => Disjoint (range (N X i)) (range (N X j)) := fun X hX i j hij => by
    simpa only [hNr X hX] using hX.disjoint hij
  have hNx : ∀ X, IsCircleSystem K X → IsTransverse α X → CrossesLower L H (N X) := by
    intro X hX ht q j s w hsw
    have he : Manifold.circleDescent (α ((lowerIndex L H).symm q)) = lowerCircle L H q :=
      (Manifold.circleDescent_comp_exp _).trans
        (congrArg (lowerCircle L H) ((lowerIndex L H).apply_symm_apply q))
    have := ht.velocity_circleDescent hα hX ((lowerIndex L H).symm q) j s w
    rw [he] at this
    exact this hsw
  -- the diagrams of nodes with the same circles
  have hsame : ∀ {a b : Fin H.genus → Circle → GluedSurface L H} (p : IsRightNode L H Q a)
      (q : IsRightNode L H Q b), range (range ∘ b) = range (range ∘ a) →
      (P p.diagram ↔ P q.diagram) := fun p q hab => hm H Q _ _ p q hab.symm
  set T : (Fin H.genus → ℝ → GluedSurface L H) → (Fin H.genus → ℝ → GluedSurface L H) → Prop :=
    fun X Y => (IsRightNode L H Q (N X) ↔ IsRightNode L H Q (N Y)) ∧
      ∀ (p : IsRightNode L H Q (N X)) (q : IsRightNode L H Q (N Y)), (P p.diagram ↔ P q.diagram)
  have hiff : ∀ X Y, IsCircleSystem K X → IsCircleSystem K Y → IsTransverse α X →
      IsTransverse α Y → IsSmoothCircleIsotopy K (N X) (N Y) →
      (IsRightNode L H Q (N X) ↔ IsRightNode L H Q (N Y)) := fun X Y hX hY hXt hYt hi =>
    ⟨fun h => h.move hQ hi (hY.isSmoothEmbedding_circleDescent ·) (hNd Y hY) (hNx Y hY hYt),
      fun h => h.move hQ (MOV.isSmoothCircleIsotopy_symm hi)
        (hX.isSmoothEmbedding_circleDescent ·) (hNd X hX) (hNx X hX hXt)⟩
  have hT : FarFloer.Signs.HasSmallMoves K α T := by
    refine ⟨fun X Y hX hY hXt hYt hr => ?_, fun F hF hz₀ hFt => ?_,
      fun F a i₀ u₀ q ρ hF htan => ?_⟩
    · have hN : range (range ∘ N X) = range (range ∘ N Y) := congrArg range (funext fun i => by
        simp only [comp_apply, hNr X hX i, hNr Y hY i, hr i])
      refine ⟨hiff X Y hX hY hXt hYt ?_, fun p q => hsame p q hN.symm⟩
      refine ⟨fun i p => N X i p.2,
        fun i => (hX.isSmoothEmbedding_circleDescent i).contMDiff.comp contMDiff_snd, rfl, hN,
        fun t _ => ⟨fun i => ⟨hX.isSmoothEmbedding_circleDescent i, ?_⟩, hNd X hX⟩⟩
      show Disjoint (range (N X i)) K
      rw [hNr X hX]
      exact disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hX.notMem i θ
    · have hsys₀ : IsCircleSystem K fun i u => F i (u, 0) := isCircleSystem_core hF
      have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < 1 := nhdsWithin_le_nhds
        ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simp))
      have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ (p : IsRightNode L H Q (bandCurve F 0))
          (q : IsRightNode L H Q (bandCurve F (t, 0))), (P p.diagram ↔ P q.diagram) := by
        by_cases hnode : IsRightNode L H Q (bandCurve F 0)
        · exact (htr H Q F hQ hF hnode fun i u hu hmem => by
              obtain ⟨j, s, hs⟩ := mem_iUnion.1 hmem
              exact hz₀ i j (invFun Circle.exp s) u hu (by
                show (gluedBased L H).lower j (Circle.exp _) = _
                rw [invFun_eq (Circle.exp_surjective s)]
                exact hs)).mono fun t ht _ q => ht q
        · exact Eventually.of_forall fun t p => absurd p hnode
      filter_upwards [hev, hsmall] with t ht ht1 hsys htr'
      have hg : FarFloer.Signs.bandGraph F (fun _ => Real.sin) t = waveGraph F (t, 0) :=
        funext₂ fun i u => by simp [FarFloer.Signs.bandGraph, waveGraph, FloerAnalysis.Isotopy.wave]
      rw [hg] at hsys htr' ⊢
      rw [← FarFloer.Signs.waveGraph_zero] at hsys₀ hFt ⊢
      exact ⟨hiff _ _ hsys₀ hsys hFt htr'
        (hF.isSmoothCircleIsotopy_bandCurve (by simp) (by simpa using ht1)), ht⟩
    · have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), |t * a| < 1 := by
        have h : Tendsto (fun t : ℝ => |t * a|) (𝓝 0) (𝓝 0) := by
          simpa using ((continuous_id.mul continuous_const).abs).tendsto (0 : ℝ)
        exact nhdsWithin_le_nhds (h.eventually_lt_const one_pos)
      by_cases hcore : IsRightSystem L H (bandCurve F 0) ∧
          IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower
            (upperWith L H (bandCurve F 0))
      · filter_upwards [hfi H Q F a i₀ u₀ q ρ hQ hF hcore.1 hcore.2 htan, hsmall]
          with t ht hta hsys hsys' htt htt'
        simp only [FarFloer.Signs.bandGraph_sin, neg_mul] at hsys hsys' htt htt' ⊢
        exact ⟨hiff _ _ hsys' hsys htt' htt (hF.isSmoothCircleIsotopy_bandCurve
          (by simpa using hta) (by simpa using hta)), ht⟩
      · filter_upwards [hsmall] with t hta hsys hsys' htt htt'
        simp only [FarFloer.Signs.bandGraph_sin, neg_mul] at hsys hsys' htt htt' ⊢
        refine ⟨hiff _ _ hsys' hsys htt' htt (hF.isSmoothCircleIsotopy_bandCurve
          (by simpa using hta) (by simpa using hta)), fun p => absurd ?_ hcore⟩
        have hi := hF.isSmoothCircleIsotopy_bandCurve (v := (-(t * a), 0)) (v' := 0)
          (by simpa using hta) (by simp)
        have hsys₀ : IsCircleSystem K (waveGraph F 0) := hF.isCircleSystem_waveGraph (by simp)
        exact ⟨p.system.move (isSmoothCircleIsotopy_mono hi subset_union_left)
          (hsys₀.isSmoothEmbedding_circleDescent ·) (hNd _ hsys₀),
          isCircleWitness_move p.witness hQ hi⟩
  have key : ∀ {X Y}, Relation.EqvGen T X Y → T X Y := by
    intro X Y h
    induction h with
    | rel X Y h => exact h
    | refl X => exact ⟨Iff.rfl, fun _ _ => Iff.rfl⟩
    | symm X Y _ ih => exact ⟨ih.1.symm, fun p q => (ih.2 q p).symm⟩
    | trans X Y Z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun p r => (ih.2 p (ih.1.1 p)).trans (ih'.2 (ih.1.1 p) r)⟩
  -- the isotopy as a family of periodic curves, transverse at both ends
  obtain ⟨γ, hγ, hγp, hsys, h0, h1⟩ := exists_periodic_isotopy hiso
  have hs0 := hsys 0 (by simp)
  have hs1 := hsys 1 (by simp)
  have hexp : ∀ (b : Circle → GluedSurface L H), range (b ∘ Circle.exp) = range b := fun b =>
    Surjective.range_comp (f := Circle.exp) Circle.exp_surjective b
  have hend : ∀ (b : Fin H.genus → Circle → GluedSurface L H) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      IsRightNode L H Q b → (range fun i => range fun θ => γ i (t, θ)) = range (range ∘ b) →
      IsTransverse α fun i θ => γ i (t, θ) := by
    intro b t ht hb heq
    refine (isTransverse_comp_exp (gluedBased L H).lower_isSmoothEmbedding
      hb.system.isSmoothEmbedding fun q j s w hsw => ?_).of_range_eq
        (isCircleSystem_comp_exp (K := ∅) hb.system.isSmoothEmbedding hb.system.disjoint
          fun i => disjoint_empty _) (hsys t ht) fun i => ?_
    · exact hb.crosses (lowerIndex L H q) j s w hsw
    · obtain ⟨j, hj⟩ := heq.le (mem_range_self i)
      exact ⟨j, hj.symm.trans (hexp (b j)).symm⟩
  obtain ⟨hiff', hrel⟩ := key (FarFloer.Signs.eqvGen_of_isotopy hT hK
    (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num) hα hγ hsys hγp
    (hend c 0 (by simp) u h0) (hend c' 1 (by simp) v h1))
  have hN0 : range (range ∘ N fun i θ => γ i (0, θ)) = range (range ∘ c) := by
    rw [← h0]
    exact congrArg range (funext fun i => hNr _ hs0 i)
  have hN1 : range (range ∘ N fun i θ => γ i (1, θ)) = range (range ∘ c') := by
    rw [← h1]
    exact congrArg range (funext fun i => hNr _ hs1 i)
  have hu0 : IsRightNode L H Q (N fun i θ => γ i (0, θ)) := by
    refine u.move hQ ⟨fun i p => c i p.2, fun i => (u.system.isSmoothEmbedding i).contMDiff.comp
      contMDiff_snd, rfl, hN0.symm, fun t _ => ⟨fun i => ⟨u.system.isSmoothEmbedding i, ?_⟩,
        u.system.disjoint⟩⟩ (fun i => hs0.isSmoothEmbedding_circleDescent i) (hNd _ hs0)
      (hNx _ hs0 (hend c 0 (by simp) u h0))
    refine disjoint_union_right.2 ⟨(u.system.notMem.mono_right fun x hx => ?_).symm,
      ((disjoint_union_left.1 u.witness.1).2.mono_right fun x hx => ?_).symm⟩
    · exact mem_iUnion.2 ⟨i, hx⟩
    · exact Or.inr (mem_iUnion.2 ⟨(upperIndex L H).symm (.inr i), by
        show x ∈ range (Sum.elim _ _ (upperIndex L H ((upperIndex L H).symm (.inr i))))
        rwa [Equiv.apply_symm_apply]⟩)
  have hv1 := hiff'.1 hu0
  exact ((hsame u hu0 hN0).trans (hrel hu0 hv1)).trans (hsame hv1 v hN1.symm)

end FurtherProofs.BorderedGlue

end
