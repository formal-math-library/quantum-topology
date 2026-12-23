/-
The circles of a turned two-handle triple can be numbered.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.KnotFloer.GenusDetection.DualMaps
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.CircleExtension
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.SurgeredDiagram

/-!
# The numbering of the circles of a triple

Of the upper circles of the diagram of the knot one crosses a framing circle, once, and one bounds
a disc that meets the knot, once.  They are the same circle: the map to the circle that counts
crossings with the framing circle extends over the upper body of the surgered manifold, hence over
that of the knot without the knot, and so has degree zero on the boundary of every disc off the
knot.

## Main result

* `DualCore.exists_isCoreSystem`: the circles can be numbered.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

/-- A self-map of the closed disc that turns the rim and moves the centre. -/
theorem exists_disc_embedding (s : Circle) {z₀ : ℂ} (h₀ : ‖z₀‖ < 1) :
    ∃ k : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1, IsEmbedding k ∧
      (∀ z, (k z : ℂ) = z₀ ↔ (z : ℂ) = 0) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (k z : ℂ) = (s * u : Circle) := by
  have hle : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  let k : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨s * z + (1 - ‖(z : ℂ)‖ : ℝ) * z₀, mem_closedBall_zero_iff.2 <| by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg
        (sub_nonneg.2 (hle z))]
      exact le_sub_iff_add_le'.1 (mul_le_of_le_one_right (sub_nonneg.2 (hle z)) h₀.le)⟩
  have hk : Continuous k := by fun_prop
  have hinj : Injective k := fun z w hzw => by
    have h1 : (s : ℂ) * (z - w) = (‖(z : ℂ)‖ - ‖(w : ℂ)‖ : ℝ) * z₀ := by
      have := congrArg Subtype.val hzw
      simp only [k] at this
      push_cast at this ⊢
      linear_combination this
    have h2 := congrArg norm h1
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs] at h2
    have h3 := abs_norm_sub_norm_le (z : ℂ) w
    have h4 : ‖(z : ℂ) - w‖ = 0 := by
      nlinarith [norm_nonneg ((z : ℂ) - w), abs_nonneg (‖(z : ℂ)‖ - ‖(w : ℂ)‖), norm_nonneg z₀]
    exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 h4))
  refine ⟨k, (hk.isClosedEmbedding hinj).isEmbedding, fun z => ⟨fun hz => ?_, fun hz => ?_⟩,
    fun z u hz => ?_⟩
  · have h0 : (k ⟨0, by simp⟩ : ℂ) = z₀ := by simp [k]
    exact congrArg Subtype.val (hinj (Subtype.ext (hz.trans h0.symm)))
  · simp [k, hz]
  · simp [k, hz, Circle.norm_coe]

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- A circle that crosses the upper circles of the surgered manifold in one point bounds no disc
off the knot. -/
theorem not_disjoint_of_crossing (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    {i j : Fin (D₀.genus + 1 - 1)} {s₀ t₀ : Circle} (hst : D₀.upper j t₀ = σ.third i s₀)
    (hone : ∀ s, σ.third i s ∈ range (D₀.upper j) → s = s₀)
    {F : closedBall (0 : ℂ) 1 → X.carrier} (hF : Continuous F) (hFU : range F ⊆ D.upperBody)
    (hFb : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
      F z = surfaceMap σ (σ.third i u)) : ¬Disjoint (range F) (range (K 0)) := by
  intro hFK
  obtain ⟨-, -, -, ⟨⟨hS, -, -, ⟨hg, hgd, -⟩, -⟩, -⟩, -⟩ := σ.surfaceEquiv.2
  have : CompactSpace D₀.Surface := hS.compactSpace
  obtain ⟨u, -, hu0, -, hu⟩ := GenusDetection.exists_dualMaps hg hgd
  let δ : C(Circle, D₀.Surface) :=
    ⟨σ.third i, (σ.third_isSmoothEmbedding i).isEmbedding.continuous⟩
  -- the degree along the circle is a sign
  have h1 : Circle.degree ((u j).comp δ) ≠ 0 := by
    rw [hu j δ (((σ.third_isSmoothEmbedding i).contMDiff.comp contMDiff_circleExp).of_le (by simp))
      {s₀} (fun _ => t₀) (fun v => ?_) (fun v hv => ?_), Finset.sum_singleton]
    · exact Units.ne_zero _
    · rw [Finset.mem_singleton]
      exact ⟨hone v, fun hv => ⟨t₀, hv ▸ hst⟩⟩
    · obtain rfl := Finset.mem_singleton.1 hv
      exact ⟨hst, σ.transverse_upper _ _ _ _ hst⟩
  -- and zero, as the map extends over the disc
  obtain ⟨V, hV⟩ := exists_extension D₀ (u j) (fun _ => rfl) (hu0 j)
  obtain ⟨E, hE, -, hEU⟩ := exists_dualTube σ
  refine h1 ?_
  have hFE : Continuous fun z => E.toBase.symm (F z) := continuous_iff_continuousAt.2 fun z => by
    have hz : E.toBase.symm (F z) ∉ range (E.knot 0) := by
      rw [← E.toBase_mem_core_iff, Equiv.apply_symm_apply]
      exact disjoint_left.1 hFK (mem_range_self z)
    exact (DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt
      (E.isLocalDiffeomorphAt_toBase hz)).continuousAt.comp hF.continuousAt
  let G : C(closedBall (0 : ℂ) 1, Circle) :=
    ⟨fun z => V ⟨E.toBase.symm (F z), (hEU _).2 (by
      rw [Equiv.apply_symm_apply]; exact hFU (mem_range_self z))⟩,
      V.continuous.comp (hFE.subtype_mk _)⟩
  let r : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun v => ⟨v, mem_closedBall_zero_iff.2 (Circle.norm_coe v).le⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hG : (u j).comp δ = G.comp r := ContinuousMap.ext fun v => by
    refine (hV _ _ ?_).symm
    show E.toBase.symm (F (r v)) = _
    rw [Equiv.symm_apply_eq, hE, hFb (r v) v rfl]
    rfl
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  rw [hG, ← Bruschlinsky.isNull_iff_degree_eq_zero]
  exact (Bruschlinsky.isNull_of_contractibleSpace G).comp r

/-- One of the discs of a dual core meets the knot, in one point: the annulus of the knot meets the
disc in a radius. -/
theorem exists_discs_of_isDualCore {M : Type*} [TopologicalSpace M] {d : ℕ} {H : Set M}
    {β : Fin d → Circle → M} {C : Set M} (hC : TurnedTwoHandleTriple.IsDualCore H β C) :
    ∃ F : Fin d → closedBall (0 : ℂ) 1 → M,
      (∀ i, IsEmbedding (F i) ∧ range (F i) ⊆ H ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F i z = β i u) ∧
      ∃ i₀, (∀ i, i ≠ i₀ → Disjoint (range (F i)) C) ∧ (range (F i₀) ∩ C).ncard = 1 := by
  obtain ⟨F, A, hF, hA, -, rfl, -, i₀, v, hoff, hmeet, -⟩ := hC
  refine ⟨F, hF, i₀, fun i hi => (hoff i hi).mono_right (range_comp_subset_range (Prod.mk 0) A),
    ncard_eq_one.2 ⟨A (0, v), subset_antisymm ?_ (singleton_subset_iff.2
      ⟨(hmeet.ge (mem_range_self 0)).1, mem_range_self v⟩)⟩⟩
  rintro _ ⟨hu, u, rfl⟩
  obtain ⟨r, hr⟩ := hmeet.le ⟨hu, mem_range_self (0, u)⟩
  exact congrArg (fun w => A (0, w)) (congrArg Prod.snd (hA.injective hr)).symm

/-- The circles of a triple can be numbered. -/
theorem exists_isCoreSystem (σ : TurnedTwoHandleTriple h D₀ J₀ D J) :
    ∃ (n : ℕ) (b g : Fin (n + 1) → C(Circle, D₀.Surface)), IsCoreSystem σ b g := by
  obtain ⟨⟨-, hthird, -⟩, htube, hdual,
    ⟨⟨-, -, ⟨hb, hbd, hbc, -⟩, ⟨hg, hgd, hgc, -⟩, -, -, hcross, -⟩,
      τ, L, hL, hdis, hsingle, -⟩, -⟩ := σ.surfaceEquiv.2
  obtain ⟨F, hF, i₀, hoff, hone⟩ := exists_discs_of_isDualCore hdual
  have hFb (i) (z : closedBall (0 : ℂ) 1) (u : Circle) (hz : (z : ℂ) = u) :
      F i z = surfaceMap σ (σ.third i u) := (hF i).2.2 z u hz
  obtain ⟨l, rfl⟩ := Finset.card_eq_one.1 hL
  obtain ⟨p, hp⟩ := ncard_eq_one.1 (hsingle l (Finset.mem_singleton_self l))
  obtain ⟨⟨s₀, hs₀⟩, t₀, ht₀⟩ : p ∈ range (σ.third l) ∩ range (D₀.upper (τ l)) := hp ▸ rfl
  have hmeet : ∀ s t, σ.third l s = D₀.upper (τ l) t ↔ s = s₀ ∧ t = t₀ := fun s t => by
    refine ⟨fun hst => ?_, fun hst => by rw [hst.1, hst.2, hs₀, ht₀]⟩
    have hsp : σ.third l s = p := by
      have : σ.third l s ∈ ({p} : Set D₀.Surface) := hp ▸ ⟨mem_range_self s, t, hst.symm⟩
      exact this
    exact ⟨(hb l).isEmbedding.injective (hsp.trans hs₀.symm),
      (hg (τ l)).isEmbedding.injective (hst.symm.trans (hsp.trans ht₀.symm))⟩
  -- the disc of this circle meets the knot
  obtain rfl : i₀ = l := by
    by_contra hne
    exact not_disjoint_of_crossing σ (ht₀.trans hs₀.symm)
      (fun s ⟨t, ht⟩ => ((hmeet s t).1 ht.symm).1) (hF l).1.continuous (hF l).2.1 (hFb l)
      (hoff l (Ne.symm hne))
  -- the knot is off the common surface
  have hsurface (u : Circle) : surfaceMap σ (σ.third i₀ u) ∉ range (K 0) := fun ⟨s, hs⟩ =>
    (htube ((Knot.Tube.mem_closedTube_iff_one T).2 ⟨(s, 0), by simp, (T.core 0 s).trans hs⟩)).2
      (D.isDiagram.complexStructure.range_eq.le (mem_range_self _)).1
  obtain ⟨p₀, hp₀⟩ := ncard_eq_one.1 hone
  obtain ⟨⟨w, hw⟩, hpK⟩ : p₀ ∈ range (F i₀) ∩ range (K 0) := hp₀ ▸ rfl
  have hw1 : ‖(w : ℂ)‖ < 1 := (mem_closedBall_zero_iff.1 w.2).lt_of_ne fun h1 => by
    obtain ⟨u, hu⟩ : ∃ u : Circle, (w : ℂ) = u := ⟨⟨w, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
    exact hsurface u ((hw.symm.trans (hFb i₀ w u hu)) ▸ hpK)
  -- the numbers and the parameters
  obtain ⟨n, hn⟩ : ∃ n, D₀.genus + 1 - 1 = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos i₀.pos).symm⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin (n + 1) ≃ Fin (D₀.genus + 1 - 1), q 0 = i₀ :=
    ⟨(finCongr hn.symm).trans (Equiv.swap (finCongr hn.symm 0) i₀), by simp⟩
  let turn (s : Circle) : Diffeomorph (𝓡 1) (𝓡 1) Circle Circle ∞ :=
    ⟨Equiv.mulLeft s, contMDiff_mul_left, contMDiff_mul_left⟩
  have hturn (γ : Circle → D₀.Surface) (s : Circle) : range (γ ∘ turn s) = range γ :=
    (turn s).surjective.range_comp γ
  have hvel (γ : Circle → D₀.Surface) (s : Circle) : velocity (γ ∘ turn s) 1 = velocity γ s := by
    show deriv (fun θ : ℝ => chartAt ℂ (γ (s * 1)) (γ (s * (1 * Circle.exp θ)))) 0 = _
    simp only [mul_one, one_mul, velocity]
  have hb' (i) := (hb (q i)).comp_diffeomorph (turn s₀)
  have hg' (i) := (hg (τ (q i))).comp_diffeomorph (turn t₀)
  -- the circles of the diagram of the knot
  have hdisj {S M : Type} {f : S → M} (hf : Injective f) (a b : Circle → S) :
      Disjoint (range (f ∘ a)) (range (f ∘ b)) ↔ Disjoint (range a) (range b) := by
    rw [range_comp, range_comp, disjoint_image_iff hf]
  obtain ⟨r, hr⟩ := Transport.exists_equiv_of_range_eq (f := range ∘ D.upper)
    (Transport.injective_range_of_disjoint fun i j hij =>
      (hdisj D.isDiagram.complexStructure.isEmbedding.injective _ _).1
        (D.isDiagram.isPointed.upper_disjoint hij))
    (Transport.injective_range_of_disjoint fun i j hij =>
      (hdisj σ.surfaceEquiv.1.injective _ _).2 (hbd hij)) hthird.symm
  refine ⟨n, fun i => ⟨σ.third (q i) ∘ turn s₀, (hb' i).isEmbedding.continuous⟩,
    fun i => ⟨D₀.upper (τ (q i)) ∘ turn t₀, (hg' i).isEmbedding.continuous⟩, ?_⟩
  exact {
    range_fst := ⟨q.trans r, fun i => by
      have h1 : range (σ.surfaceEquiv.1 ∘ σ.third (q i)) = range (D.upper (r (q i))) := hr (q i)
      simp only [ContinuousMap.coe_mk, range_comp (surfaceMap σ), hturn]
      rw [surfaceMap, ← range_comp, comp_assoc, range_comp, h1, ← range_comp]
      rfl⟩
    range_snd := ⟨q.trans τ, fun i => hturn _ _⟩
    smooth := fun i => ⟨hb' i, hg' i⟩
    disjoint := fun i k hik => by
      simp only [ContinuousMap.coe_mk, hturn]
      exact ⟨hbd (q.injective.ne hik), hgd ((q.trans τ).injective.ne hik),
        hdis _ _ ((q.trans τ).injective.ne hik.symm)⟩
    connected := by
      simp only [ContinuousMap.coe_mk, hturn]
      rw [q.surjective.iUnion_comp fun i => range (σ.third i),
        q.surjective.iUnion_comp fun i => range (D₀.upper (τ i)),
        τ.surjective.iUnion_comp fun i => range (D₀.upper i)]
      exact ⟨hbc, hgc⟩
    apply_eq_iff := fun s t => (hmeet (s₀ * s) (t₀ * t)).trans (by simp)
    crossing := by
      have := hcross _ _ _ _ ((hmeet s₀ t₀).2 ⟨rfl, rfl⟩)
      simpa only [crossingSign, ContinuousMap.coe_mk, hvel] using this
    exists_disc := by
      obtain ⟨k, hk, hk0, hku⟩ := exists_disc_embedding s₀ hw1
      refine ⟨F (q 0) ∘ k, (hF _).1.comp hk, (range_comp_subset_range _ _).trans (hF _).2.1,
        fun z => ?_, fun z u hz => hFb _ _ _ (hku z u hz)⟩
      rw [← hk0]
      refine ⟨fun hz => ?_, fun hz => ?_⟩
      · have : F (q 0) (k z) ∈ ({p₀} : Set X.carrier) := hp₀ ▸ ⟨mem_range_self _, hz⟩
        exact congrArg Subtype.val ((hF _).1.injective (this.trans hw.symm))
      · rwa [comp_apply, show k z = w from Subtype.ext hz, hw]
    exists_disc_off := fun i => by
      obtain ⟨k, hk, -, hku⟩ := exists_disc_embedding s₀ (z₀ := 0) (by simp)
      refine ⟨F (q i.succ) ∘ k, (hF _).1.continuous.comp hk.continuous, ?_,
        fun z u hz => hFb _ _ _ (hku z u hz)⟩
      exact (range_comp_subset_range _ _).trans (subset_sdiff.2
        ⟨(hF _).2.1, hoff _ (q.injective.ne (Fin.succ_ne_zero i))⟩) }

end FurtherProofs.ContactClass.DualCore

end
