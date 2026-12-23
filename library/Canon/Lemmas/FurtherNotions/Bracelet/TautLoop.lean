/-
A taut loop on a surface has no contractible segment.
-/
import Canon.Lemmas.FurtherNotions.Bracelet.ShortcutClass
import Canon.Skein.Diagram.Taut

/-!
# Taut loops have no null segment

If a segment of a loop from a crossing back to itself contracts, then the shortcut that leaves the
segment out is a homotopic loop with fewer crossings.  So a taut loop has no such segment.

* `FurtherNotions.Bracelet.IsLoopCurve.shortcut`: the shortcut has fewer crossings.
* `FurtherNotions.Bracelet.track_ne_refl_of_isTaut`: a taut loop has no segment that contracts.
-/

open Set Filter Topology Metric Function Path.Homotopic.Quotient
open Manifold (velocity)
open scoped Manifold ContDiff

namespace FurtherNotions.Bracelet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D : CurveDiagram I S P} {c : ℝ → S} {s t ε r r' : ℝ}
  {O : Set S} {Q : ℝ × ℝ → S} {j : Fin D.nL}

omit [Fact (Module.finrank ℝ E = 2)] in
/-- A periodic curve has a periodic velocity. -/
theorem velocity_fract (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hper : Periodic c 1) (r : ℝ) :
    velocity I c (Int.fract r) = velocity I c r := by
  have h1 : (fun y => c (1 * y + (-⌊r⌋ : ℤ))) = c := funext fun y => by
    rw [← hper.int_mul ⌊r⌋ (1 * y + _)]
    congr 1
    push_cast
    ring
  have h2 := velocity_comp_mul_add (I := I) (a := 1) (b := (-⌊r⌋ : ℤ)) (x := r)
    (hc.mdifferentiable (by simp) _)
  rw [h1, one_smul] at h2
  rw [h2, ← Int.self_sub_floor]
  congr 1
  push_cast
  ring

/-- Times of one turn that agree up to whole turns are equal. -/
theorem eq_of_fract_eq (h : Int.fract r = Int.fract r') (h1 : |r - r'| < 1) : r = r' := by
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 h
  rw [hn] at h1
  have h2 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [h2, Int.cast_zero] at hn
  linarith

variable (I) in
/-- The closed curve `c` of period `1` is the curve of a diagram with one loop, on the surface with
the marks `P`: it is smooth with nonzero velocity, runs in the interior off the marks, passes
through no point three times, and through a double point with independent velocities. -/
structure IsLoopCurve (P : Finset S) (c : ℝ → S) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) I ∞ c
  velocity_ne_zero : ∀ r, velocity I c r ≠ 0
  periodic : Periodic c 1
  mem : ∀ r, c r ∈ I.interior S \ (P : Set S)
  simple : ∀ a b d, c a = c b → c a = c d →
    Int.fract a = Int.fract b ∨ Int.fract a = Int.fract d ∨ Int.fract b = Int.fract d
  transverse : ∀ a b, Int.fract a ≠ Int.fract b → c a = c b →
    LinearIndependent ℝ ![velocity I c a, velocity I c b]

/-- The double points of the closed curve `c` of period `1`. -/
def doublePoints (c : ℝ → S) : Set S := {x | ∃ a b, Int.fract a ≠ Int.fract b ∧ c a = x ∧ c b = x}

/-- The loop of a diagram. -/
theorem isLoopCurve_path (hD : D.IsLoop) (j : Fin D.nL) :
    IsLoopCurve I P (D.path (.inr j)) ∧ D.cross = doublePoints (D.path (.inr j)) := by
  set c := D.path (.inr j) with hc
  have hper : Periodic c 1 := D.periodic j
  have hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ c := contMDiffOn_univ.1 (D.contMDiffOn (.inr j))
  have hf : ∀ r, c (Int.fract r) = c r := fun r => by
    rw [← Int.self_sub_floor, ← mul_one ((⌊r⌋ : ℤ) : ℝ)]
    exact hper.sub_int_mul_eq _
  have hI : ∀ r : ℝ, Int.fract r ∈ CurveDiagram.openDom (.inr j : Fin D.nA ⊕ Fin D.nL) := fun r =>
    ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩
  refine ⟨⟨hsm, fun r h0 => ?_, hper, fun r => ?_, fun a b d hab had => ?_,
    fun a b hne hab => ?_⟩, ?_⟩
  · have h1 := D.mfderivWithin_ne_zero (.inr j) r trivial
    rw [show CurveDiagram.dom (.inr j : Fin D.nA ⊕ Fin D.nL) = univ from rfl,
      mfderivWithin_univ] at h1
    exact h1 (ContinuousLinearMap.ext_ring h0)
  · have h1 := D.notMem (.inr j) _ (hI r)
    rw [← hc, hf, mem_union, not_or] at h1
    exact ⟨by rw [← I.compl_boundary]; exact h1.1, h1.2⟩
  · rw [← hf a, ← hf b] at hab
    rw [← hf a, ← hf d] at had
    have h1 := D.simple (.inr j, Int.fract a) (.inr j, Int.fract b) (.inr j, Int.fract d) (hI a)
      (hI b) (hI d) hab had
    simpa using h1
  · rw [← hf a, ← hf b] at hab
    have h1 := D.transverse (.inr j, Int.fract a) (.inr j, Int.fract b) (hI a) (hI b)
      (fun h => hne (Prod.mk.inj h).2) hab
    rw [← velocity_fract hsm hper, ← velocity_fract hsm hper b]
    exact h1
  · have hj : ∀ i : Fin D.nA ⊕ Fin D.nL, i = .inr j := by
      rintro (i | i)
      · exact absurd i.2 (by simp [hD.1])
      · exact congrArg _ (Fin.ext (by have := hD.2; omega))
    ext x
    constructor
    · rintro ⟨⟨a1, a⟩, ⟨b1, b⟩, hne, ha, hb, hxa, hxb⟩
      obtain rfl := hj a1
      obtain rfl := hj b1
      refine ⟨a, b, ?_, hxa, hxb⟩
      rw [Int.fract_eq_self.2 ha, Int.fract_eq_self.2 hb]
      exact fun h => hne (Prod.ext rfl h)
    · rintro ⟨a, b, hne, hxa, hxb⟩
      exact ⟨(.inr j, Int.fract a), (.inr j, Int.fract b), fun h => hne (Prod.mk.inj h).2, hI a,
        hI b, (hf a).trans hxa, (hf b).trans hxb⟩

/-- The curve that a loop of a diagram draws is its support. -/
theorem support_eq_range (hD : D.IsLoop) (j : Fin D.nL) : D.support = range (D.path (.inr j)) := by
  have h1 : ∀ c : Fin D.nA ⊕ Fin D.nL, c = .inr j := by
    rintro (i | i)
    · exact absurd i.2 (by simp [hD.1])
    · exact congrArg _ (Fin.ext (by have := hD.2; omega))
  refine (iUnion_subset fun c => ?_).antisymm (subset_iUnion_of_subset (.inr j) ?_)
  · rw [h1 c]
    exact image_subset_range _ _
  · exact image_univ.ge

/-- A loop curve with finitely many double points is the loop of a diagram. -/
theorem IsLoopCurve.exists_diagram (hc : IsLoopCurve I P c) (hfin : (doublePoints c).Finite) :
    ∃ D : CurveDiagram I S P, D.IsLoop ∧ ∀ j, D.path (.inr j) = c := by
  have hf : ∀ r ∈ Ico (0 : ℝ) 1, Int.fract r = r := fun r hr => Int.fract_eq_self.2 hr
  refine ⟨{
    nA := 0
    nL := 1
    path := fun _ => c
    contMDiffOn := fun _ => hc.contMDiff.contMDiffOn
    mfderivWithin_ne_zero := ?_
    periodic := fun _ => hc.periodic
    end_mem := fun i => i.elim0
    notMem := fun _ r _ => ?_
    simple := ?_
    transverse := ?_
    doublePoints_finite := hfin.subset ?_ }, ⟨rfl, rfl⟩, fun _ => rfl⟩
  · rintro (i | i) r - h0
    · exact i.elim0
    · rw [show CurveDiagram.dom (.inr i : Fin 0 ⊕ Fin 1) = univ from rfl, mfderivWithin_univ] at h0
      exact hc.velocity_ne_zero r (by rw [velocity, h0]; rfl)
  · have h1 := hc.mem r
    rw [← I.compl_boundary] at h1
    exact fun h2 => h2.elim h1.1 h1.2
  · rintro ⟨i | i, a⟩ ⟨i' | i', b⟩ ⟨i'' | i'', d⟩ ha hb hd hab had
    all_goals try exact Fin.elim0 (by assumption)
    have h1 := hc.simple a b d hab had
    rw [hf a ha, hf b hb, hf d hd] at h1
    simpa [Subsingleton.elim i i', Subsingleton.elim i i'', Subsingleton.elim i' i''] using h1
  · rintro ⟨i | i, a⟩ ⟨i' | i', b⟩ ha hb hne hab
    all_goals try exact Fin.elim0 (by assumption)
    exact hc.transverse a b (by
      rw [hf a ha, hf b hb]
      exact fun h => hne (by rw [h, Subsingleton.elim i i'])) hab
  · rintro x ⟨⟨i | i, a⟩, ⟨i' | i', b⟩, hne, ha, hb, hxa, hxb⟩
    all_goals try exact Fin.elim0 (by assumption)
    refine ⟨a, b, ?_, hxa, hxb⟩
    rw [hf a ha, hf b hb]
    exact fun h => hne (by rw [h, Subsingleton.elim i i'])

omit [Fact (Module.finrank ℝ E = 2)] in
/-- The shortcut of a loop curve is a loop curve.  It has fewer double points. -/
theorem IsLoopCurve.shortcut (hc : IsLoopCurve I P c) (hst : s < t)
    (honly : ∀ r ∈ Ioo t (s + 1), c r ≠ c s) (h : IsCrossBox I c s t ε O Q)
    (hO : O ⊆ I.interior S \ (P : Set S)) :
    IsLoopCurve I P (shortcut c s t ε Q) ∧
      doublePoints (Bracelet.shortcut c s t ε Q) ⊆ doublePoints c \ {c s} := by
  have hε := h.pos
  have hT := h.le
  have hT0 : 0 < s + 1 - t := by linarith
  -- the time on the given curve of a double point of the shortcut
  let τ : ℝ → ℝ := fun θ => t + ((s + 1 - t) * Int.fract θ - ε)
  have key : ∀ θ θ', Int.fract θ ≠ Int.fract θ' →
      Bracelet.shortcut c s t ε Q θ = Bracelet.shortcut c s t ε Q θ' →
      τ θ ∈ Ioo t (s + 1) ∧ Int.fract (τ θ) ≠ Int.fract (τ θ') ∧
        Bracelet.shortcut c s t ε Q θ = c (τ θ) ∧
          velocity I (Bracelet.shortcut c s t ε Q) θ = (s + 1 - t) • velocity I c (τ θ) :=
    fun θ θ' hne he => by
      have hsf : ∀ θ, Bracelet.shortcut c s t ε Q (Int.fract θ) = Bracelet.shortcut c s t ε Q θ :=
        fun θ => by simp only [Bracelet.shortcut, Int.fract_fract]
      have h1 := h.eq_or_mem_of_shortcut_eq hc.periodic ⟨Int.fract_nonneg θ, Int.fract_lt_one θ⟩
        ⟨Int.fract_nonneg θ', Int.fract_lt_one θ'⟩ ((hsf θ).trans (he.trans (hsf θ').symm))
      obtain ⟨h2, h3⟩ := h1.resolve_left hne
      refine ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, fun h4 => hne ?_, ?_,
        h.velocity_shortcut hc.periodic hc.contMDiff h2⟩
      · have h5 := eq_of_fract_eq h4 (by
          rw [abs_lt]
          constructor <;> linarith [h2.1, h2.2, h3.1, h3.2])
        exact mul_left_cancel₀ hT0.ne' (by linarith : (s + 1 - t) * Int.fract θ = _)
      · rw [← hsf, h.shortcut_eq_curve 0 (by simpa using h2)]
        simp [τ]
  refine ⟨⟨fun θ => (h.contMDiffAt_shortcut hc.periodic hc.contMDiff hc.velocity_ne_zero θ).1,
    fun θ => (h.contMDiffAt_shortcut hc.periodic hc.contMDiff hc.velocity_ne_zero θ).2,
    periodic_shortcut, fun θ => ?_, fun a b d hab had => ?_, fun a b hne hab => ?_⟩, ?_⟩
  · rcases h.shortcut_mem hc.periodic θ with h1 | ⟨r, h1⟩
    · exact hO h1
    · exact h1 ▸ hc.mem r
  · by_contra! hne
    have h1 := key a b hne.1 hab
    have h2 := key b a hne.1.symm hab.symm
    have h3 := key d a hne.2.1.symm had.symm
    rcases hc.simple (τ a) (τ b) (τ d) (by rw [← h1.2.2.1, ← h2.2.2.1, hab])
      (by rw [← h1.2.2.1, ← h3.2.2.1, had]) with h4 | h4 | h4
    · exact h1.2.1 h4
    · exact (key a d hne.2.1 had).2.1 h4
    · exact (key b d hne.2.2 (hab.symm.trans had)).2.1 h4
  · have h1 := key a b hne hab
    have h2 := key b a hne.symm hab.symm
    have h3 := hc.transverse _ _ h1.2.1 (by rw [← h1.2.2.1, ← h2.2.2.1, hab])
    rw [h1.2.2.2, h2.2.2.2]
    rw [LinearIndependent.pair_iff] at h3 ⊢
    intro x y hxy
    have h4 := h3 (x * (s + 1 - t)) (y * (s + 1 - t)) (by rw [mul_smul, mul_smul, hxy])
    simpa [hT0.ne'] using h4
  · rintro x ⟨a, b, hne, hxa, hxb⟩
    have h1 := key a b hne (hxa.trans hxb.symm)
    have h2 := key b a hne.symm (hxb.trans hxa.symm)
    exact ⟨⟨τ a, τ b, h1.2.1, h1.2.2.1.symm.trans hxa, h2.2.2.1.symm.trans hxb⟩,
      fun h3 => honly _ h1.1 (h1.2.2.1.symm.trans (hxa.trans h3))⟩

/-- A free homotopy off the marks is a deformation of a diagram with one loop. -/
theorem homotopic_of_isLoop {D' : CurveDiagram I S P} (hD : D.IsLoop) (hD' : D'.IsLoop)
    {F : ℝ × ℝ → S} (hF : Continuous F) (h0 : ∀ j θ, F (0, θ) = D.path (.inr j) θ) (a : ℝ)
    (h1 : ∀ j θ, F (1, θ) = D'.path (.inr j) (θ + a)) (hper : ∀ r, Periodic (fun θ => F (r, θ)) 1)
    (hP : ∀ p, F p ∉ P) : D.Homotopic D' := by
  have hA : IsEmpty (Fin D.nA) := by rw [hD.1]; infer_instance
  refine ⟨{
    F := fun _ => F
    continuousOn := fun _ => hF.continuousOn
    zero := ?_
    one := ⟨finCongr (hD.1.trans hD'.1.symm), finCongr (hD.2.trans hD'.2.symm), ?_⟩
    periodic := fun _ => hper
    end_mem := fun i => isEmptyElim i
    notMem := fun _ _ _ _ _ => hP _ }⟩
  · rintro (i | i) θ -
    · exact isEmptyElim i
    · exact h0 i θ
  · rintro (i | i)
    · exact isEmptyElim i
    · refine ⟨Homeomorph.addRight a, ?_, fun _ => Or.inl fun θ => ?_, fun θ _ => h1 _ θ⟩
      · exact (image_univ_of_surjective (Homeomorph.addRight a).surjective)
      · simp only [Homeomorph.coe_addRight]
        ring

/-- A loop that contracts off the marks is a trivial component. -/
theorem isTrivialComponent_of_track {U : Set S} (hU : ∀ p ∈ P, p ∉ U) {f : C(ℝ, U)}
    (hf : ∀ r, (f r : S) = D.path (.inr j) r) {x : U} (h1 : f s = x) (h2 : f (s + 1) = x)
    (h : track f s (s + 1) h1 h2 = Path.Homotopic.Quotient.refl x) :
    D.IsTrivialComponent (.inr j) := by
  have hper : Periodic f 1 := fun r => Subtype.ext (by rw [hf, hf, D.periodic j])
  have h3 : track (.const ℝ x) 0 (0 + 1) rfl rfl = Path.Homotopic.Quotient.refl x :=
    track_eq_mk (.const ℝ x) rfl rfl (Path.segment 0 (0 + 1)) (Path.refl x) fun _ => rfl
  obtain ⟨F, hF, h0, h1', hp⟩ := exists_periodic_homotopy hper (fun _ => rfl) h1 h2 rfl rfl
    (h.trans h3.symm)
  exact ⟨fun p => F p, x, (continuous_subtype_val.comp hF).continuousOn,
    fun θ _ => ⟨(congrArg Subtype.val (h0 θ)).trans (hf θ), congrArg Subtype.val (h1' θ)⟩,
    ⟨fun r _ θ _ hm => hU _ hm (F (r, θ)).2, fun _ hm => hU _ hm x.2⟩,
    fun r θ => congrArg Subtype.val (hp r θ)⟩

/-- **Taut loops have no null segment.** No part of a taut loop on a surface that returns to its
starting point within one turn contracts in the interior off the marks. -/
theorem track_ne_refl_of_isTaut [T2Space S] [IsManifold I ∞ S] (hT : D.IsTaut) (hD : D.IsLoop)
    {U : Set S} (hU : U = I.interior S \ (P : Set S)) {f : C(ℝ, U)}
    (hf : ∀ r, (f r : S) = D.path (.inr j) r) (hst : s < t) (hts : t ≤ s + 1) {x : U} (hs : f s = x)
    (ht : f t = x) : track f s t hs ht ≠ Path.Homotopic.Quotient.refl x := by
  intro hnull
  obtain ⟨hc, hcross⟩ := isLoopCurve_path hD j
  have hUP : ∀ p ∈ P, p ∉ U := fun p hp h => (hU ▸ h).2 hp
  rcases hts.eq_or_lt with rfl | hts
  · exact hT.2 _ (isTrivialComponent_of_track hUP hf hs ht hnull)
  set c := D.path (.inr j)
  have h0 : c t = c s := by rw [← hf, ← hf, hs, ht]
  have hper : Periodic f 1 := fun r => Subtype.ext (by rw [hf, hf, hc.periodic])
  have hne : ∀ {a b : ℝ}, a < b → b < a + 1 → Int.fract a ≠ Int.fract b := fun h1 h2 h3 =>
    h1.ne (eq_of_fract_eq h3 (by rw [abs_lt]; constructor <;> linarith))
  have honly : ∀ r ∈ Ioo t (s + 1), c r ≠ c s := fun r hr h1 => by
    rcases hc.simple s t r h0.symm h1.symm with h2 | h2 | h2
    · exact hne hst hts h2
    · exact hne (hst.trans hr.1) hr.2 h2
    · exact hne hr.1 (by linarith [hr.2]) h2
  have hO : I.interior S \ (P : Set S) ∈ 𝓝 (c s) :=
    ((I.isOpen_interior (n := ∞) (by simp)).sdiff P.finite_toSet.isClosed).mem_nhds (hc.mem s)
  obtain ⟨ε, Q, h⟩ := exists_isCrossBox Fact.out hc.contMDiff hc.periodic hts h0 (hc.mem s).1
    (hc.transverse s t (hne hst hts) h0.symm) honly hO
  obtain ⟨h1, h2⟩ := hc.shortcut hst honly h subset_rfl
  have hfin : D.cross.Finite := D.doublePoints_finite
  have h3 : doublePoints (shortcut c s t ε Q) ⊆ D.cross \ {c s} := by rwa [hcross]
  obtain ⟨D', hD', hp⟩ := h1.exists_diagram (hfin.subset (h3.trans sdiff_subset))
  have j' : Fin D'.nL := ⟨0, by rw [hD'.2]; exact one_pos⟩
  -- the shortcut is homotopic to the loop
  have hom : D.Homotopic D' := by
    let g : C(ℝ, U) := ⟨fun r => ⟨shortcut c s t ε Q r, hU ▸ h1.mem r⟩,
      h1.contMDiff.continuous.subtype_mk _⟩
    have h4 : f (s - ε + 1) = f (s - ε) := hper _
    have h5 : g 0 = f (s - ε) := Subtype.ext (by
      have h6 : |-ε| = ε := by rw [abs_neg, abs_of_pos h.pos]
      have h7 := (h.shortcut_div hc.periodic (w := -ε)).1 h6.le
      rw [neg_add_cancel, zero_div, (h.turnIn_eq (by linarith [h.pos])).1 le_rfl] at h7
      exact h7.trans (hf _).symm)
    have hgp : Periodic g 1 := fun r => Subtype.ext (periodic_shortcut r)
    have h6 := h.track_shortcut (f := f) (g := g) hf (fun _ => rfl) hc.periodic hU.ge hs ht hnull
      rfl h4 h5 ((hgp 0).trans h5)
    obtain ⟨F, hF, hF0, hF1, hFp⟩ := exists_periodic_homotopy hper hgp _ _ _ _ h6
    refine homotopic_of_isLoop hD hD' (continuous_subtype_val.comp hF) ?_ (0 - (s - ε)) ?_ ?_ ?_
    · intro i θ
      obtain rfl : i = j := Fin.ext (by have := hD.2; omega)
      exact (congrArg Subtype.val (hF0 θ)).trans (hf θ)
    · intro i θ
      rw [hp i]
      exact congrArg Subtype.val (hF1 θ)
    · exact fun r θ => congrArg Subtype.val (hFp r θ)
    · exact fun p hp => hUP _ hp (F p).2
  have h4 := hT.1 D' hom
  rw [(isLoopCurve_path hD' j').2, hp] at h4
  refine absurd h4 (not_le.2 (ncard_lt_ncard (h3.trans_ssubset ?_) hfin))
  exact sdiff_singleton_ssubset.2 (hcross ▸ ⟨s, t, hne hst hts, rfl, h0⟩)

end FurtherNotions.Bracelet
