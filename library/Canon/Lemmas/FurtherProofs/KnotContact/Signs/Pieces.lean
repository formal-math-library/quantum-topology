/-
Framed problems over a cap, and Banach spaces for them.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Bridge
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CapImages
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CapWeights
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.ValueMap

/-!
# Problems over a cap

The problems over one cap are solved by the same weights.  So a single pair of Banach spaces serves
for all of them, and equations frame a problem if and only if the operator with them is invertible
there, for any weight below a bound that depends on the cap alone.

## Main results

* `KnotContact.EndOperator.IsCap.exists_isFramed_iff`: framed problems are pieces, and conversely.
* `KnotContact.EndOperator.IsCap.exists_realisation`: Banach spaces for all problems over a cap.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace ScaledHalfPlane.BorderedOperator

variable {d : ℕ} {U Q : Type*} {P : BorderedOperator d U Q}

/-- Invertible operators stay so when the added unknowns and equations are multiplied by numbers. -/
theorem IsInvertible.exists_smul [Fintype U] [Fintype Q] {M : ℝ} (h : P.IsInvertible M) {a : U → ℝ}
    {b : Q → ℝ} (ha : ∀ j, a j ≠ 0) (hb : ∀ i, b i ≠ 0) : ∃ M',
      { P with vector := fun j => a j • P.vector j, form := fun i => b i • P.form i }.IsInvertible
        M' := by
  obtain ⟨e, -, h1, h2⟩ := h
  let A : (U → ℝ) ≃L[ℝ] U → ℝ := .piCongrRight fun j => .unitsEquivAut ℝ (.mk0 (a j) (ha j))
  let B : (Q → ℝ) ≃L[ℝ] Q → ℝ := .piCongrRight fun i => .unitsEquivAut ℝ (.mk0 (b i) (hb i))
  let E := (((ContinuousLinearEquiv.refl ℝ _).prodCongr A).trans e).trans
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr B)
  refine ⟨_, E, le_rfl, fun x => ?_, fun v hv ξ hξ y i => ?_⟩
  · refine (h1 (x.1, A x.2)).trans (.of_forall fun z => ?_)
    simp [A, mul_smul]
  · refine (congrArg (· * b i) (h2 v hv ξ hξ (A y) i)).trans ?_
    dsimp only
    rw [Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _

end ScaledHalfPlane.BorderedOperator

namespace KnotContact

open Gluing (endWeight isWeight_endWeight)
open ScaledHalfPlane (area jet openTests scale)

/-- Two weights that solve a problem see the same equations. -/
theorem DiscProblem.IsSolvedBy.exists_isInvertible_iff {P : DiscProblem} {X : Finset ℂ}
    {w w' : ℂ → ℝ} {m m' : ℤ} (S : P.IsSolvedBy X w m) (S' : P.IsSolvedBy X w' m')
    (hX : P.IsMarkedBy X) (himg : ∀ j, P.image j ∈ discTargets P.puncture) {n : ℕ}
    {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ i, ∀ z ∈ (f i).support, z ∈ puncturedHalf P.puncture) :
    (∃ M, (P.bordered X w f).IsInvertible M) ↔ ∃ M, (P.bordered X w' f).IsInvertible M := by
  obtain ⟨T, h, -, -, hi, hs⟩ := S.exists_map hX himg hf
  obtain ⟨T', h', -, -, hi', hs'⟩ := S'.exists_map hX himg hf
  rw [h, h', Function.Bijective, Function.Bijective, hi, hs, hi', hs']

/-- Points below the real line mark a problem without punctures. -/
theorem EndProblem.isMarkedBy (E : EndProblem) (r : Vec) {X : Finset ℂ} (hX : X.Nonempty)
    (h : ∀ x ∈ X, x.im < 0) : (E.problem r).IsMarkedBy X :=
  ⟨⟨hX, fun x hx => (h x hx).le⟩, fun a =>
    iff_of_false (fun ha => (h a ha).ne (Complex.ofReal_im a)) fun ⟨i, _⟩ => i.elim0⟩

/-- **Framed problems are pieces**, for all weights below a bound that depends on the end alone. -/
theorem EndOperator.IsCap.exists_isFramed_iff {top : EndOperator} {r : Vec} (h : top.IsCap r) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ E : EndProblem, E.IsOver top →
      (∀ j, E.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
      (∃ R : ℝ, ∀ j, ∀ z ∈ upperHalf, R ≤ ‖z‖ → E.image j z = 0) →
      (∀ i, E.form i ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) →
        (E.IsFramed r ↔ ∃ n C M, E.IsPiece n C M δ) := by
  obtain ⟨δ₀, hδ₀, hS⟩ := h.exists_isSolvedBy
  refine ⟨δ₀, hδ₀, fun δ hδ E hE hi hfar hf => ?_⟩
  obtain ⟨f, hf', -⟩ := (EndFamily.const E hE hi hfar hf).exists_form
  obtain ⟨A, hA⟩ := (EndFamily.const E hE hi hfar hf).exists_isAdmissible h.exists_isStatic hf'
    (isCompact_singleton (x := 0)) r δ
  obtain ⟨htame, hfar', hsupp, hadm⟩ := hA 0 rfl
  obtain ⟨k, hk, -⟩ := h.exists_hasIndex hE hi
  have hP : ∀ i, ∀ z ∈ (f 0 i).support, z ∈ puncturedHalf (Fin.elim0 : Fin 0 → ℝ) :=
    fun i z hz => ⟨(hsupp i z hz).1, fun i => i.elim0⟩
  -- framings are seen by every weight
  have key {X : Finset ℂ} (hX : (E.problem r).IsMarkedBy X) : E.IsFramed r ↔
      ∃ M, ((E.problem r).bordered X (endWeight X δ 0) (f 0)).IsInvertible M := by
    obtain ⟨δ₁, hδ₁, hb⟩ := hk.isFramedBy_iff hX
    obtain ⟨δ', hδ'⟩ := nonempty_Ioo.2 (lt_min hδ₀ hδ₁)
    obtain ⟨m, S⟩ := hS δ hδ E hE hi X hX
    obtain ⟨m', S'⟩ := hS δ' ⟨hδ'.1, hδ'.2.trans_le (min_le_left _ _)⟩ E hE hi X hX
    have h1 : (fun i ξ => (f 0 i).sum fun z ℓ => ℓ (ξ z)) = E.form :=
      funext fun i => funext fun ξ => (hf' 0 i ξ).symm
    refine Iff.trans ?_ (S'.exists_isInvertible_iff S hX hi hP)
    have h2 := hb δ' ⟨hδ'.1, hδ'.2.trans_le (min_le_right _ _)⟩ _ (f 0) hP
    rwa [h1] at h2
  constructor
  · intro hE
    obtain ⟨M, hM⟩ := (key (X := {-Complex.I}) (E.isMarkedBy r (by simp) (by simp))).1 hE
    refine ⟨1 + E.unknowns + E.equations, max 1 A, M, by lia, by lia, {-Complex.I}, f 0, fun _ => 1,
      fun _ => 1, by simp, htame.mono (le_max_right _ _), fun _ => one_pos, fun _ => one_pos,
      fun j z hz hzA => hfar' j z hz ((le_max_right _ _).trans hzA),
      fun i z hz => ⟨(hsupp i z hz).1, (hsupp i z hz).2.trans (le_max_right _ _)⟩, hf' 0, ?_⟩
    simp only [one_smul]
    exact ⟨hadm.mono (by lia) (le_max_right _ _), hM⟩
  · rintro ⟨n, C, M, -, -, X, g, a, b, hX, -, ha, hb, -, -, hg, hX', hinv⟩
    obtain rfl : g = f 0 := funext fun i => finsupp_eq_of_sum_eq fun ξ =>
      (hg i ξ).symm.trans (hf' 0 i ξ)
    obtain ⟨M', h5⟩ := hinv.exists_smul (a := fun j => (a j)⁻¹) (b := fun i => (b i)⁻¹)
      (fun j => (inv_pos.2 (ha j)).ne') fun i => (inv_pos.2 (hb i)).ne'
    simp only [inv_smul_smul₀ (ha _).ne', inv_smul_smul₀ (hb _).ne'] at h5
    exact (key (E.isMarkedBy r hX'.isMarking.1 fun x hx => (hX x hx).1)).2 ⟨M', h5⟩

/-- **Banach spaces** for the problems over a cap. -/
theorem EndOperator.IsCap.exists_realisation {top : EndOperator} {r : Vec} (h : top.IsCap r) :
    ∃ (W E : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : NormedAddCommGroup E)
      (_ : NormedSpace ℝ E), CompleteSpace W ∧ CompleteSpace E ∧
        Nonempty (EndRealisation top r W E) := by
  obtain ⟨δ₀, hδ₀, hS⟩ := h.exists_isSolvedBy
  obtain ⟨δ, hδ⟩ := nonempty_Ioo.2 hδ₀
  let X : Finset ℂ := {-Complex.I}
  have hX (E : EndProblem) : (E.problem r).IsMarkedBy X :=
    E.isMarkedBy r (by simp [X]) (by simp [X])
  obtain ⟨C, hw⟩ := isWeight_endWeight (hX top.toProblem).1 δ 0
  set w := endWeight X δ 0
  let F (s : ℝ) : Submodule ℝ Vec := (top.frame s).range
  obtain ⟨V, hV, hVv⟩ := ScaledHalfPlane.exists_continuousOn_evaluation (hX top.toProblem).1 hw F
  have h0 : ∀ z ∈ upperHalf, z ∉ X := fun z hz => notMem_neg_I hz
  have hXU : upperHalf \ (X : Set ℂ) = upperHalf := sdiff_eq_left.2
    (Set.disjoint_left.2 fun z hz h => h0 z hz h)
  -- the problems with a given term of order zero
  have htop : top.potential ∈ top.potentials := ⟨h.isFramed.2.2.1, 0, fun _ _ _ => rfl⟩
  have hover {B : ℂ → Vec →L[ℝ] Vec} (hB : B ∈ top.potentials) {n : ℕ} (ψ : Fin n → ℂ → Vec)
      (hψ : ∀ j, ψ j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) :
      ∃ m, (EndProblem.problem ⟨top.frame, B, n, ψ, 0, Fin.elim0⟩ r).IsSolvedBy X w m :=
    hS δ hδ ⟨top.frame, B, n, ψ, 0, Fin.elim0⟩ ⟨h.isFramed.1, h.isFramed.2.1, hB.1,
      hB.2.imp fun R hR => ⟨fun _ _ => rfl, hR⟩⟩ hψ X (hX _)
  have hT (f : discTargetSpace (Fin.elim0 : Fin 0 → ℝ)) :
      MemLp (fun z => scale X z • f.1 z) 4 (area X w) := by
    obtain ⟨m, S⟩ := hover htop (n := 1) (fun _ => f.1) fun _ => f.2
    exact S.memLp_image (0 : Fin 1)
  have hE (u : discSectionSpace (Fin.elim0 : Fin 0 → ℝ) top.frame r) :
      ∃ ξ : ScaledHalfPlane.sections X w F, ξ.1 =ᵐ[area X w] jet X u.1 := by
    obtain ⟨m, S⟩ := hover htop Fin.elim0 fun j => j.elim0
    exact S.exists_section u.1 u.2 (hT ⟨_, h.dbarOperator_mem htop u.2⟩)
  choose e he using hE
  have hsm (u : discSectionSpace (Fin.elim0 : Fin 0 → ℝ) top.frame r) :
      ContDiffOn ℝ ∞ u.1 upperHalf := puncturedHalf_elim0 ▸ u.2.2.1
  let emb : discSectionSpace (Fin.elim0 : Fin 0 → ℝ) top.frame r →ₗ[ℝ]
      ScaledHalfPlane.sections X w F :=
    { toFun := e
      map_add' u v := Subtype.ext (Lp.ext (by
        filter_upwards [he (u + v), he u, he v, Lp.coeFn_add (e u).1 (e v).1,
          ScaledHalfPlane.ae_mem_area X w] with z h₁ h₂ h₃ h₄ hz
        rw [h₁, Submodule.coe_add, Submodule.coe_add,
          ScaledHalfPlane.jet_add (hsm u) (hsm v) hz.1, h₄, Pi.add_apply, h₂, h₃]))
      map_smul' c u := Subtype.ext (Lp.ext (by
        filter_upwards [he (c • u), he u, Lp.coeFn_smul c (e u).1,
          ScaledHalfPlane.ae_mem_area X w] with z h₁ h₂ h₃ hz
        rw [h₁, Submodule.coe_smul, RingHom.id_apply, Submodule.coe_smul,
          ScaledHalfPlane.jet_smul (hsm u) c hz.1, h₃, Pi.smul_apply, h₂])) }
  let tgt : discTargetSpace (Fin.elim0 : Fin 0 → ℝ) →ₗ[ℝ] Lp Vec 4 (area X w) :=
    { toFun f := (hT f).toLp
      map_add' f g := ((hT (f + g)).toLp_congr ((hT f).add (hT g))
        (.of_forall fun z => smul_add _ _ _)).trans ((hT f).toLp_add (hT g))
      map_smul' c f := ((hT (c • f)).toLp_congr ((hT f).const_smul c)
        (.of_forall fun z => smul_comm (scale X z) c (f.1 z))).trans ((hT f).toLp_const_smul c) }
  have hVe (z : ℂ) (hz : z ∈ upperHalf) (u) : V z (emb u) = u.1 z :=
    hVv z ⟨hz, h0 z hz⟩ (e u) u.1 ((hsm u).continuousOn.mono sdiff_subset)
      ((he u).mono fun z hz => congrArg Prod.fst hz)
  have hd (y : Lp Vec 4 (area X w)) (η : ℝ) (hη : 0 < η) :
      ∃ f : discTargetSpace (Fin.elim0 : Fin 0 → ℝ),
        (∃ R : ℝ, ∀ z ∈ upperHalf, R ≤ ‖z‖ → f.1 z = 0) ∧ ‖tgt f - y‖ < η := by
    obtain ⟨y', ⟨g, hg, hy'⟩, hyy'⟩ :=
      (ScaledHalfPlane.dense_openTests (hX top.toProblem).1 hw).exists_dist_lt y hη
    obtain ⟨K, -, hK, hgK⟩ := hg.2
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨⟨g, openTests_le_discTargetSpace _ hg⟩, ⟨R + 1, fun z _ hz => hgK z fun h => ?_⟩, ?_⟩
    · have := mem_closedBall_zero_iff.1 (hR h)
      linarith
    · have h1 : tgt ⟨g, openTests_le_discTargetSpace _ hg⟩ = y' :=
        Lp.ext ((hT ⟨g, openTests_le_discTargetSpace _ hg⟩).coeFn_toLp.trans hy'.symm)
      rwa [h1, ← dist_eq_norm, dist_comm]
  let spaces : FloerAnalysis.Orientation.Realisation
      (discSectionSpace (Fin.elim0 : Fin 0 → ℝ) top.frame r)
      (discTargetSpace (Fin.elim0 : Fin 0 → ℝ)) (discForms (Fin.elim0 : Fin 0 → ℝ))
      (ScaledHalfPlane.sections X w F) (Lp Vec 4 (area X w)) :=
    { emb := emb
      tgt := tgt
      emb_injective := (injective_iff_map_eq_zero emb).2 fun u hu => Subtype.ext (funext fun z => by
        by_cases hz : z ∈ upperHalf
        · exact (hVe z hz u).symm.trans (by rw [hu, map_zero]; rfl)
        · exact u.2.1 z (by rwa [puncturedHalf_elim0]))
      tgt_injective := (injective_iff_map_eq_zero tgt).2 fun f hf => Subtype.ext (funext fun z => by
        by_cases hz : z ∈ upperHalf
        · refine ScaledHalfPlane.eqOn_of_ae_eq (hX top.toProblem).1 hw (v' := 0)
            (f.2.2.1.continuousOn.mono (by rw [puncturedHalf_elim0, hXU])) continuousOn_const ?_
            ⟨hz, h0 z hz⟩
          have h1 := (hT f).coeFn_toLp
          rw [show (hT f).toLp = 0 from hf] at h1
          filter_upwards [h1, Lp.coeFn_zero Vec 4 (area X w), ScaledHalfPlane.ae_mem_area X w]
            with z h₁ h₂ hz
          exact (smul_eq_zero.1 (h₁.symm.trans h₂)).resolve_left
            (ScaledHalfPlane.scale_pos (hX top.toProblem).1.1 hz.2).ne'
        · exact f.2.1 z (by rwa [puncturedHalf_elim0]))
      denseRange_tgt := fun y => Metric.mem_closure_iff.2 fun η hη => by
        obtain ⟨f, -, hf⟩ := hd y η hη
        exact ⟨tgt f, ⟨f, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩
      exists_form := fun q hq => by
        obtain ⟨N, z, l, hz, h⟩ := mem_discForms_iff.1 hq
        exact ⟨∑ k, (l k).comp (V (z k)), fun u => by simp [h, hVe _ (hz _)]⟩
      forms_separate := fun u hu => Subtype.ext (funext fun z => by
        by_cases hz : z ∈ puncturedHalf (Fin.elim0 : Fin 0 → ℝ)
        · exact SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ =>
            hu _ (Submodule.subset_span ⟨z, hz, ℓ, rfl⟩)
        · exact u.2.1 z hz) }
  have hscale {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) : scale X z ≤ max R 0 + 1 := by
    rw [scale_singleton]
    calc ‖z - -Complex.I‖ ≤ ‖z‖ + ‖-Complex.I‖ := norm_sub_le _ _
      _ ≤ max R 0 + 1 := by
        rw [norm_neg, Complex.norm_I]
        gcongr
        exact hz.le.trans (le_max_left R 0)
  refine ⟨ScaledHalfPlane.sections X w F, Lp Vec 4 (area X w), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ⟨{
      source := discSectionSpace Fin.elim0 top.frame r
      target := discTargetSpace Fin.elim0
      coe_source := rfl
      coe_target := rfl
      spaces := spaces
      operator := ScaledHalfPlane.operator X w F
      value := V
      realises := fun B hB => ?_
      isFredholm := fun B hB => (hover hB Fin.elim0 fun j => j.elim0).elim fun _ S => S.isFredholm
      norm_operator_sub_le := ?_
      norm_tgt_le := ?_
      dense_tgt := hd
      continuousOn_value := hXU ▸ hV
      value_emb := hVe }⟩⟩
  · obtain ⟨m, S⟩ := hover hB Fin.elim0 fun j => j.elim0
    exact {
      isLinearMap := ⟨fun u v => dbarOperator_add u.2.2.1 v.2.2.1,
        fun c u => dbarOperator_smul u.2.2.1 c⟩
      mapsTo := fun u => h.dbarOperator_mem hB u.2
      comm := fun u => Lp.ext ((S.operator_ae_eq (hX _) (he u)).trans
        (hT ⟨_, h.dbarOperator_mem hB u.2⟩).coeFn_toLp.symm)
      regular := fun ξ f hξ => by
        obtain ⟨v, hv, -, hξv⟩ := S.exists_solution f.1 f.2 ξ (hξ ▸ (hT f).coeFn_toLp)
        exact ⟨⟨v, hv⟩, Subtype.ext (Lp.ext ((he ⟨v, hv⟩).trans hξv.symm))⟩ }
  · refine fun R => ⟨max R 0 + 1, fun B hB B' hB' hR η hη => ?_⟩
    have hterm {B : ℂ → Vec →L[ℝ] Vec} (hB : B ∈ top.potentials) : ScaledHalfPlane.IsTerm X B := by
      obtain ⟨m, S⟩ := hover hB Fin.elim0 fun j => j.elim0
      exact ⟨ScaledHalfPlane.aestronglyMeasurable_of_continuousOn S.continuousOn_potential,
        S.exists_norm_potential_le⟩
    have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 (le_refl (0 : ℝ)))
    refine ScaledHalfPlane.norm_operator_sub_le (hX top.toProblem).1 hw (hterm hB) (hterm hB')
      (by positivity) fun z hz => ?_
    rcases le_or_gt R ‖z‖ with h1 | h1
    · rw [hR z hz.1 h1, sub_self, norm_zero, mul_zero]
      positivity
    · exact mul_le_mul (hscale h1) (hη z hz.1) (norm_nonneg _) (by positivity)
  · have h1 : MemLp (fun _ : ℂ => (1 : ℝ)) 4 (area X w) :=
      Gluing.memLp_endWeight (hX top.toProblem).1 continuousOn_const
        (fun a ha => (h0 a (Complex.ofReal_im a).ge ha).elim)
        ⟨0, by linarith [hδ.1], by
          simpa only [neg_zero, Real.rpow_zero] using
            Asymptotics.isBigO_refl (fun _ : ℂ => (1 : ℝ)) _⟩
    refine fun R => ⟨(max R 0 + 1) * ‖h1.toLp (fun _ => (1 : ℝ))‖, fun f hf η hη => ?_⟩
    have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 (le_refl (0 : ℝ)))
    rw [mul_right_comm]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(hT f).coeFn_toLp, h1.coeFn_toLp, ScaledHalfPlane.ae_mem_area X w]
      with z h₁ h₂ hz
    rw [show spaces.tgt f = (hT f).toLp from rfl, h₁, h₂, norm_one, mul_one, norm_smul,
      Real.norm_of_nonneg (ScaledHalfPlane.scale_nonneg X z)]
    rcases le_or_gt R ‖z‖ with h1 | h1
    · rw [hf z hz.1 h1, norm_zero, mul_zero]
      positivity
    · exact mul_le_mul (hscale h1) (hη z hz.1) (norm_nonneg _) (by positivity)

end KnotContact

end
