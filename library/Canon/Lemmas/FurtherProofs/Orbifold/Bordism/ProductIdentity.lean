/-
The numbers of solutions over the line times a slice induce the identity, with its sign.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.FormComparison
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HomologyMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Identity
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.IsometricFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ConstantFormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ReindexedForms

/-!
# The map of a product is the identity

If the signs of the solutions on the product of the line with a slice belong to a two-form which is
the same at all times, then their numbers induce the identity of the homology.  Its negative does
not occur, since these signs also belong to the constant solutions, whose signs are positive.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.homologyMap_eq_id`: the numbers of solutions
  over a product induce the identity.
-/

open Function Manifold MeasureTheory Set
open scoped ContDiff Quaternion
open FurtherProofs.InstantonKnot (formMap_one_apply headForm timeSlice)
open FurtherProofs.Orbifold.LongNeck (bothSigns)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism
open QuaternionBundle.Ends (isReindexed_ofCobordism late ofCobordism)

variable {K : FloerSlice} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {W : F.Cobordism (fun _ : Fin 1 => K.datum) fun _ : Fin 1 => K.datum}
  {i : OpenPartialHomeomorph (ℝ × K.datum.Slice) M}

omit [I.Boundaryless] in
/-- The product as the line times the slice, where the ends begin at the times `-1` and `1`. -/
private theorem exists_homeomorph (his : i.source = univ) (hit : i.target = univ)
    (hi : K.datum.bundle.cylinder.toMetricBundle.IsIdentification F.toMetricBundle i)
    (hin : ∀ p, p.1 < 0 → (W.endAt (.inl 0)).map p = i p)
    (hout : ∀ p, 0 < p.1 → (W.endAt (.inr 0)).map p = i (1 + p.1, p.2)) :
    ∃ j : M ≃ₜ ℝ × K.datum.Slice, (∀ p, j.symm p = i (p.1 + 1 / 2, p.2)) ∧
      F.toMetricBundle.IsIdentification K.datum.bundle.cylinder.toMetricBundle
        j.toOpenPartialHomeomorph ∧
      ∀ k t y, 0 < (Sum.elim (fun _ => -1) fun _ => 1 : Fin 1 ⊕ Fin 1 → ℝ) k * t →
        j (((late W one_half_pos.le).endAt k).map (t, y)) =
          (K.datum.cylinder.endAt k).map (t, y) := by
  let e := (InstantonKnot.translate K.datum.Slice (1 / 2)).trans i
  have he : K.datum.bundle.cylinder.toMetricBundle.IsIdentification F.toMetricBundle e :=
    (K.datum.bundle.toMetricBundle.isIdentification_translate (1 / 2)).trans hi
  have hs : e.source = univ := eq_univ_of_forall fun p => ⟨trivial, his ▸ trivial⟩
  have ht : e.target = univ := eq_univ_of_forall fun p => ⟨hit ▸ trivial, trivial⟩
  let j := (e.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht).symm
  refine ⟨j, fun p => rfl, he.symm.of_eqOnSource ⟨ht.symm, fun _ _ => rfl⟩, ?_⟩
  rintro (k | k) t y h
  · obtain rfl := Subsingleton.elim 0 k
    have h1 : t < 0 := neg_pos.1 (h.trans_eq (neg_one_mul t))
    refine j.toEquiv.eq_symm_apply.1 ((hin (t + -1 * (1 / 2), y) (by linarith)).trans
      (congrArg (fun t => i (t, y)) (?_ : t + -1 * (1 / 2) = t + -1 + 1 / 2)))
    ring
  · obtain rfl := Subsingleton.elim 0 k
    have h1 : 0 < t := h.trans_eq (one_mul t)
    refine j.toEquiv.eq_symm_apply.1 ((hout (t + 1 * (1 / 2), y) (by linarith)).trans
      (congrArg (fun t => i (t, y)) (?_ : 1 + (t + 1 * (1 / 2)) = t + 1 + 1 / 2)))
    ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {P : Family F Unit}

/-- The data over the product, on the line times the slice. -/
private theorem exists_cylinderFamily {j : M ≃ₜ ℝ × K.datum.Slice}
    (hj : F.toMetricBundle.IsIdentification K.datum.bundle.cylinder.toMetricBundle
        j.toOpenPartialHomeomorph)
    (hjW : ∀ k t y, 0 < (Sum.elim (fun _ => -1) fun _ => 1 : Fin 1 ⊕ Fin 1 → ℝ) k * t →
        j (((late W one_half_pos.le).endAt k).map (t, y)) = (K.datum.cylinder.endAt k).map (t, y))
    (hP : P.IsCylindrical W) (hPm : P.metric () = 1)
    (hPt : F.DependsOn (fun x => {y | (j y).1 = (j x).1}) (P.term ()))
    (h0 : ∀ x, (P.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ QuaternionBundle.Ends.withLimits W x} 0)
    {o : ∀ x, P.Signs (QuaternionBundle.Ends.withLimits W x)}
    (ho : QuaternionBundle.Ends.IsCoherent W (fun _ => 0)
      (fun | .inl _ => K.degree | .inr _ => K.degree)
      (fun | .inl _ => K.signs | .inr _ => K.signs) P o) {D : K.datum.NormalSigns}
    (hD : D.Gives K.degree K.signs) {w : F.TwoForm}
    (hw : ∀ᵐ x ∂T.volume, w.toFun x = D.unitForm.toFun (j x).2)
    (how : QuaternionBundle.Ends.IsOrientedBy W (bothSigns (fun _ => D) fun _ => D) (fun _ => 0) w
      o) :
    ∃ (P' : Family K.datum.bundle.cylinder Unit)
      (o' : ∀ x, P'.Signs (QuaternionBundle.Ends.withLimits K.datum.cylinder x)),
      P'.IsCylindrical K.datum.cylinder ∧ P'.metric () = 1 ∧
      K.datum.bundle.cylinder.DependsOn (fun x => {y | y.1 = x.1}) (P'.term ()) ∧
      (∀ x, (P'.problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ QuaternionBundle.Ends.withLimits K.datum.cylinder x} 0) ∧
      QuaternionBundle.Ends.IsCoherent K.datum.cylinder (fun _ => 0)
        (fun | .inl _ => K.degree | .inr _ => K.degree)
        (fun | .inl _ => K.signs | .inr _ => K.signs) P' o' ∧
      QuaternionBundle.Ends.IsOrientedBy K.datum.cylinder (bothSigns (fun _ => D) fun _ => D)
        (fun _ => 0) D.unitForm.twoForm o' ∧
      ∀ x, (P'.problem fun _ _ => ()).number
        {z | z.2 ∈ QuaternionBundle.Ends.withLimits K.datum.cylinder x} (o' x).sgn =
          (P.problem fun _ _ => ()).number
            {z | z.2 ∈ QuaternionBundle.Ends.withLimits W x} (o x).sgn := by
  let S : Fin 1 ⊕ Fin 1 → SliceDatum (𝓡 3) := Sum.elim (fun _ => K.datum) fun _ => K.datum
  have hV (k) : (S k).bundle.IsTurn (S k).bundle 1 0 := QuaternionBundle.IsTurn.self
  have hQ (k A) (_ : (S k).bundle.IsConnection A) :
      (S k).term.function ((hV k).carry A) = (S k).term.function A :=
    congrArg _ ((hV k).carry_one A)
  have hs := QuaternionBundle.Ends.isShift_late W one_half_pos.le
  obtain ⟨c, hPc, hc⟩ := ((hP.late one_half_pos.le).eventually.and
    (Filter.eventually_ge_atTop 0)).exists
  have hl (τ : (M → FormSpace) → M → FormSpace) : F.LivesOn univ τ :=
    ⟨fun _ hx => (hx trivial).elim, fun _ _ h => congrArg τ (funext fun x => h trivial)⟩
  obtain ⟨V', B, d, P', e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_isomorphicFamily (S := S) (B := fun k => (S k).bundle) (Q := fun k => (S k).term)
      (late W one_half_pos.le) K.datum.cylinder hV hQ (j := j) (K := ∅) (U := fun _ => .refl ℝ _)
      isCompact_empty hj.toIsIdentification.isIsometry
      (by rw [compl_empty, OpenPartialHomeomorph.restr_univ]; exact hj.toIsIdentification)
      (fun _ _ _ => rfl) hj.isCovered hjW le_rfl (fun _ _ _ _ _ => rfl) hc hPc isClosed_univ
      (fun _ h => h.elim) (hl _) (fun _ => hl _) (fun _ h => h.elim)
  have h10 (k s) : ((hV k).classes (hQ k)).symm s = s :=
    (Equiv.symm_apply_eq _).2 ((hV k).classes_one (hQ k) s).symm
  obtain ⟨o', ho', h11, h12⟩ := h9 (r := fun _ => 0) (δ := fun
      | .inl _ => K.degree
      | .inr _ => K.degree) (o := fun
      | .inl _ => K.signs
      | .inr _ => K.signs) (fun k => (hV k).carriesSigns_self (hQ k) _) (σ := hs.signs o) (by
        simp only [h10]
        exact ho.late _)
  have h13 (x : ∀ k, (S k).CriticalClass) : (fun k => (hV k).classes (hQ k) (x k)) = x :=
    funext fun k => (hV k).classes_one (hQ k) (x k)
  have h14 (A) (x : ∀ k, (S k).CriticalClass) : e.field A ∈ QuaternionBundle.Ends.withLimits W x ↔
      A ∈ QuaternionBundle.Ends.withLimits K.datum.cylinder x := by
    rw [← h8, h13, hs.withLimits_eq]
  refine ⟨P', o', h4, ?_, fun A A' x hA hA' hAA' => ?_, fun x => ?_, ho', ?_, fun x => ?_⟩
  · exact MetricFrame.Stretch.ext (funext fun p => by
      rw [← j.apply_symm_apply p, h5, hPm]
      rfl)
  · obtain ⟨x, rfl⟩ := j.surjective x
    have hF {A} (hA : K.datum.bundle.cylinder.IsConnection A) : F.IsConnection (e.field A) := by
      rw [funext (h6 A)]
      exact h1.isConnection rfl hA
    have h15 := hPt (x := x) (hF hA) (hF hA') fun y hy => by
      rw [h6, h6, hAA' _ hy]
    rw [h7 () A hA, h7 () A' hA'] at h15
    refine PiLp.ext fun k => (V' x).symm.injective ?_
    have h16 := congrArg (· k) h15
    simp only [formMap_one_apply] at h16
    exact h16
  · have h15 := (e.isRegularTo_iff (K := {z | z.2 ∈ QuaternionBundle.Ends.withLimits W x})).1 (h0 x)
    exact h15.mono fun z hz => (h14 z.2 x).2 hz
  · refine h12 (s := bothSigns (fun _ => D) fun _ => D) (s' := bothSigns (fun _ => D) fun _ => D)
      (w := w) (l₀ := ()) (Sum.rec (fun _ => hD) fun _ => hD)
      (Sum.rec (fun k => (hV (.inl k)).carriesNormalSigns_self _ D)
        fun k => (hV (.inr k)).carriesNormalSigns_self _ D)
      ⟨0, Sum.rec (fun _ _ _ => rfl) fun _ _ _ => rfl⟩ (fun x => by rw [hPm]; rfl) ?_
      (Sum.rec (fun _ => K.isRegular) fun _ => K.isRegular) ?_ (hs.isOrientedBy how)
    · filter_upwards [hw] with x hx
      rw [h2 x (notMem_empty x), mul_one, one_mul, hx]
      rfl
    · rintro (k | k) (l | l) h h'
      · exact congrArg Sum.inl (Subsingleton.elim k l)
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · exact congrArg Sum.inr (Subsingleton.elim k l)
  · have h15 : e.IsTurned (o' x) (o x) 1 := by
      have h16 := h13 x ▸ h11 x
      exact fun z z' hz hzz' => h16 z ⟨z'.1, (hs.withLimits_eq x).superset z'.2⟩ hz hzz'
    refine ((one_mul _).symm.trans (h15.number_eq ?_ ?_ ?_ ?_).symm)
    · exact fun z hz => hz.2
    · exact fun z hz => hz.2
    · exact fun z _ => h14 z.2 x
    · exact fun z hz z' hz' h1 h2 hr => (ho.isInvariant x).sgn_eq
        (F.theory.isCondition_of_subsingleton _) hz.1.isField hz'.1.isField hz.2 hz'.2 h1 h2 hr

/-- The numbers of solutions of the equation which is the same at all times, with the signs of the
two-form which is the same at all times. -/
private theorem exists_static {D : K.datum.NormalSigns} (hD : D.Gives K.degree K.signs) :
    ∃ o : K.datum.Signs, QuaternionBundle.Ends.IsCoherent K.datum.cylinder (fun _ => 0)
        (fun | .inl _ => K.degree | .inr _ => K.degree)
        (fun | .inl _ => K.signs | .inr _ => K.signs) (K.datum.family Unit) o ∧
      QuaternionBundle.Ends.IsOrientedBy K.datum.cylinder (bothSigns (fun _ => D) fun _ => D)
        (fun _ => 0) D.unitForm.twoForm o ∧
      ∀ s t, ((K.datum.family Unit).problem fun _ _ => ()).number
        {z | z.2 ∈ K.datum.cylinder.withLimits (SliceDatum.limits s t)}
          (o (SliceDatum.limits s t)).sgn = (1 : Matrix K.Generator K.Generator ℤ) s t := by
  have hw : K.datum.cylinder.IsAtEnds
      (fun k => (bothSigns (fun _ : Fin 1 => D) (fun _ : Fin 1 => D) k).unitForm)
        D.unitForm.twoForm :=
    ⟨0, Sum.rec (fun _ _ _ => rfl) fun _ _ _ => rfl⟩
  have h0 : Injective (Sum.elim (fun _ => -1) fun _ => 1 : Fin 1 ⊕ Fin 1 → ℝ) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Subsingleton.elim i j)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  obtain ⟨o, ho, ho'⟩ := hw.exists_isOrientedBy (r := fun _ => 0)
    (Sum.rec (fun _ => K.isRegular) fun _ => K.isRegular) (fun _ _ h _ => h0 h)
    (K.datum.isCylindrical_family Unit) (d := fun | .inl _ => K.degree | .inr _ => K.degree)
    (Sum.rec (fun _ => hD.degree_inl) fun _ => hD.degree_inl)
    (o₀ := fun | .inl _ => K.signs | .inr _ => K.signs)
    (Sum.rec (fun _ => hD.isNormal.isGivenBy K.isRegular) fun _ =>
      hD.isNormal.isGivenBy K.isRegular)
  refine ⟨o, ho, ho', fun s t => ?_⟩
  by_cases hst : s = t
  · subst hst
    induction s using Quotient.inductionOn with | h b
    rw [Matrix.one_apply_eq]
    refine (SliceDatum.count_eq b (fun v => K.isRegular b.1 b.2 v) () ?_).trans
      (SliceDatum.NormalSigns.sgn_constant b K.isRegular K.isCoherent
        (hD.isNormal.isGivenBy K.isRegular) ho')
    exact fun {A B} hA hB hA' hB' hAB hr => ((ho.isInvariant _).sgn_eq (z := ((), A)) (w := ((), B))
      (K.datum.bundle.cylinder.theory.isCondition_of_subsingleton _) hA hB hA' hB' rfl hAB hr).2
  · rw [Matrix.one_apply_ne hst]
    exact SliceDatum.count_eq_zero hst _

/-- The ends of the cylinder move in time. -/
private theorem endAt_eq (k : Unit ⊕ Unit) :
    (∀ p, (((ofCobordism (K := K) (K' := K) K.datum.cylinder).endAt k).map p).1 =
        p.1 + endSign Unit Unit k) ∧
      ∀ x, 0 < endSign Unit Unit k * (x.1 - endSign Unit Unit k) →
        x ∈ ((ofCobordism (K := K) (K' := K) K.datum.cylinder).endAt k).map.target := by
  rcases k with k | k
  · exact ⟨fun _ => rfl, fun _ hx => ⟨mem_univ _, hx⟩⟩
  · exact ⟨fun _ => rfl, fun _ hx => ⟨mem_univ _, hx⟩⟩

/-- The same signs of all limits at both ends. -/
private def endSigns (D : K.datum.NormalSigns) :
    ∀ e : Unit ⊕ Unit, (slice (fun _ : Unit => K) (fun _ : Unit => K) e).NormalSigns :=
  Sum.rec (fun _ => D) fun _ => D

section Reindexed

variable {P : Family K.datum.bundle.cylinder Unit}
  {o : ∀ x, P.Signs (QuaternionBundle.Ends.withLimits K.datum.cylinder x)}

variable (K) in
private theorem isReindexed : (ofCobordism (K := K) (K' := K) K.datum.cylinder).IsReindexed
    K.datum.cylinder ((Equiv.ofUnique Unit (Fin 1)).sumCongr (Equiv.ofUnique Unit (Fin 1))) :=
  isReindexed_ofCobordism (K := K) (K' := K) K.datum.cylinder

private theorem isCoherent_signs (h : QuaternionBundle.Ends.IsCoherent K.datum.cylinder (fun _ => 0)
      (fun | .inl _ => K.degree | .inr _ => K.degree)
      (fun | .inl _ => K.signs | .inr _ => K.signs) P o) :
    IsCoherent (N := fun _ : Unit => K) (N' := fun _ : Unit => K) (fun _ => 0) (fun _ => 0) P
      ((isReindexed K).signs o) :=
  (isReindexed K).isCoherent (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl) h

private theorem entries_signs (x y : Unit → K.Generator) :
    entries (N := fun _ : Unit => K) (N' := fun _ : Unit => K) ((isReindexed K).signs o)
      (P.problem fun _ _ => ()) univ x y = (P.problem fun _ _ => ()).number
        {z | z.2 ∈ K.datum.cylinder.withLimits (SliceDatum.limits (x ()) (y ()))}
          (o (SliceDatum.limits (x ()) (y ()))).sgn :=
  ((isReindexed K).number_signs (o := o) (c := fun _ _ => ()) (U := univ)
    (x := SliceDatum.limits (x ()) (y ())) (x' := limits x y)
      (Sum.rec (fun _ => .rfl) fun _ => .rfl)).trans
    (congrArg ((P.problem fun _ _ => ()).number · _) (ext fun _ => and_iff_left trivial))

private theorem isOrientedBy_signs {D : K.datum.NormalSigns}
    (h : QuaternionBundle.Ends.IsOrientedBy K.datum.cylinder (bothSigns (fun _ => D) fun _ => D)
      (fun _ => 0) D.unitForm.twoForm o) :
    (ofCobordism (K := K) (K' := K) K.datum.cylinder).IsOrientedBy (endSigns D)
      (Sum.elim (fun _ => 0) fun _ => 0) D.unitForm.twoForm ((isReindexed K).signs o) :=
  (isReindexed K).isOrientedBy (Sum.rec (fun _ => .rfl) fun _ => .rfl)
    (Sum.rec (fun _ => rfl) fun _ => rfl) h

private theorem isRegularTo (h : ∀ x, (P.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ QuaternionBundle.Ends.withLimits K.datum.cylinder x} 0) (x) :
    (P.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (ofCobordism (K := K) (K' := K) K.datum.cylinder).withLimits x} 0 :=
  ((isReindexed K).withLimits_eq ((isReindexed K).heq_limits x)).symm ▸ h ((isReindexed K).limits x)

end Reindexed

/-- At each time the equation which is the same at all times only depends on the connection at this
time. -/
private theorem dependsOn_family : K.datum.bundle.cylinder.DependsOn (fun x => {y | y.1 = x.1})
    ((K.datum.family Unit).term ()) := fun A B x _ _ hAB => by
  have h1 (A : ℝ × K.datum.Slice → FormSpace) : (K.datum.family Unit).term () A x =
      headForm 3 ℍ[ℝ] (K.datum.term.toFun (timeSlice A x.1) x.2) :=
    (congrFun (congrFun (K.datum.perturbation.family_term ()) A) x).trans (one_smul ℝ _)
  have h2 : timeSlice A x.1 = timeSlice B x.1 := funext fun y => by
    rw [timeSlice, timeSlice, hAB (x.1, y) rfl]
  rw [h1, h1, h2]

/-- Data on the line times the slice. -/
private theorem exists_sub_one_eq {P : Family K.datum.bundle.cylinder Unit}
    {o : ∀ x, P.Signs (QuaternionBundle.Ends.withLimits K.datum.cylinder x)}
    (hP : P.IsCylindrical K.datum.cylinder) (hPm : P.metric () = 1)
    (hPt : K.datum.bundle.cylinder.DependsOn (fun x => {y | y.1 = x.1}) (P.term ()))
    (h0 : ∀ x, (P.problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ QuaternionBundle.Ends.withLimits K.datum.cylinder x} 0)
    (ho : QuaternionBundle.Ends.IsCoherent K.datum.cylinder (fun _ => 0)
        (fun | .inl _ => K.degree | .inr _ => K.degree)
        (fun | .inl _ => K.signs | .inr _ => K.signs) P o) {D : K.datum.NormalSigns}
    (hD : D.Gives K.degree K.signs)
    (how : QuaternionBundle.Ends.IsOrientedBy K.datum.cylinder (bothSigns (fun _ => D) fun _ => D)
        (fun _ => 0) D.unitForm.twoForm o) :
    ∃ a : Entries (fun _ : Unit => K) fun _ : Unit => K, ∀ x y,
      (P.problem fun _ _ => ()).number
        {z | z.2 ∈ K.datum.cylinder.withLimits (SliceDatum.limits (x ()) (y ()))}
          (o (SliceDatum.limits (x ()) (y ()))).sgn -
            (1 : Matrix K.Generator K.Generator ℤ) (x ()) (y ()) =
        Entries.boundary (fun _ => 0) (fun _ => 0) a x y := by
  obtain ⟨q, hq, hq', hqn⟩ := exists_static hD
  obtain ⟨a, ha⟩ := exists_entries_sub_eq (N := fun _ : Unit => K) (N' := fun _ : Unit => K)
    (r := fun _ => 0) (r' := fun _ => 0) (D := endSigns D)
    (W := ofCobordism K.datum.cylinder) (w := D.unitForm.twoForm) (P := K.datum.family Unit)
    (P' := P) (o := (isReindexed K).signs q) (o' := (isReindexed K).signs o)
    (injective_of_subsingleton _) (injective_of_subsingleton _)
    K.isLocallyDouble.hasIndexStep.prod (by norm_num)
    K.datum.exists_time_pos (Sum.rec (fun _ => hD) fun _ => hD)
    ⟨0, Sum.rec (fun _ _ _ => rfl) fun _ _ _ => rfl⟩
    ((isReindexed K).isCylindrical (K.datum.isCylindrical_family Unit))
    ((isReindexed K).isCylindrical hP)
    ⟨1, QuaternionBundle.Ends.mem_continuationData_of_dependsOn (.inr ()) endAt_eq le_rfl one_pos
      (fun _ _ => rfl) dependsOn_family⟩
    ⟨1, QuaternionBundle.Ends.mem_continuationData_of_dependsOn (.inr ()) endAt_eq le_rfl one_pos
      (fun _ _ => by rw [hPm]; rfl) hPt⟩
    (isRegularTo fun x z hz L hL hF hk => K.isRegularUpTo.isRegularTo _ z hz L hL hF
      (hk.trans (by norm_num)))
    (isRegularTo h0) (isCoherent_signs hq) (isCoherent_signs ho) (isOrientedBy_signs hq')
    (isOrientedBy_signs how)
  refine ⟨a, fun x y => ?_⟩
  rw [← ha, Pi.sub_apply, Pi.sub_apply, entries_signs, entries_signs, hqn]

/-- **The numbers of solutions over the product** of the line with a slice, whose signs belong to a
two-form which is the same at all times, induce the identity. -/
theorem QuaternionBundle.Cobordism.homologyMap_eq_id (his : i.source = univ) (hit : i.target = univ)
    (hi : K.datum.bundle.cylinder.toMetricBundle.IsIdentification F.toMetricBundle i)
    (hin : ∀ p, p.1 < 0 → (W.endAt (.inl 0)).map p = i p)
    (hout : ∀ p, 0 < p.1 → (W.endAt (.inr 0)).map p = i (1 + p.1, p.2))
    (hP : P.IsCylindrical W) (hPm : P.metric () = 1)
    (hPt : F.DependsOn (fun x => {y | (i.symm y).1 = (i.symm x).1}) (P.term ()))
    (h0 : ∀ x, (P.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ QuaternionBundle.Ends.withLimits W x} 0)
    {o : ∀ x, P.Signs (QuaternionBundle.Ends.withLimits W x)}
    (ho : QuaternionBundle.Ends.IsCoherent W (fun _ => 0)
      (fun | .inl _ => K.degree | .inr _ => K.degree)
      (fun | .inl _ => K.signs | .inr _ => K.signs) P o) {D : K.datum.NormalSigns}
    (hD : D.Gives K.degree K.signs) {w : F.TwoForm}
    (hw : ∀ᵐ x ∂T.volume, w.toFun x = D.unitForm.toFun (i.symm x).2)
    (how : QuaternionBundle.Ends.IsOrientedBy W (bothSigns (fun _ => D) fun _ => D) (fun _ => 0) w
      o) :
    let n : Matrix K.Generator K.Generator ℤ := fun s t => (P.problem fun _ _ => ()).number
      {z | z.2 ∈ W.between (fun _ => s) fun _ => t} (o (fun | .inl _ => s | .inr _ => t)).sgn
    K.differential * n = n * K.differential ∧ FloerSlice.homologyMap n = .id _ := by
  obtain ⟨j, hji, hj, hjW⟩ := exists_homeomorph his hit hi hin hout
  have h1 (x : M) : i.symm x = ((j x).1 + 1 / 2, (j x).2) := by
    have h2 := hji (j x)
    rw [j.symm_apply_apply] at h2
    exact (congrArg i.symm h2).trans (i.left_inv (his ▸ trivial))
  obtain ⟨P', o', h2, h3, h4, h5, h6, h7, h8⟩ := exists_cylinderFamily hj hjW hP hPm
    (fun A B x hA hB hAB => hPt hA hB fun y hy => hAB y (by simpa [h1] using hy)) h0 ho hD
      (hw.mono fun x hx => hx.trans (by rw [h1])) how
  obtain ⟨a, ha⟩ := exists_sub_one_eq h2 h3 h4 h5 h6 hD h7
  intro n
  have h9 : n = (1 : ℤˣ) • (1 : Matrix K.Generator K.Generator ℤ) +
      (K.differential * a.matrix + a.matrix * K.differential) := by
    rw [one_smul, ← sub_eq_iff_eq_add']
    refine Eq.trans (Matrix.ext fun s t => ?_) (congrArg₂ (· + ·)
      (a.matrix_differentialRight fun _ => 0) (a.matrix_differentialLeft fun _ => 0))
    refine Eq.trans (congrArg (· - (1 : Matrix K.Generator K.Generator ℤ) s t) ?_)
      (ha (fun _ => s) fun _ => t)
    have h10 : (fun | .inl _ => s | .inr _ => t) = SliceDatum.limits s t :=
      funext (Sum.rec (fun _ => rfl) fun _ => rfl)
    have h11 : W.between (fun _ => s) (fun _ => t) = QuaternionBundle.Ends.withLimits W
        (fun | .inl _ => s | .inr _ => t) :=
      congrArg (QuaternionBundle.Ends.withLimits W) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
    rw [h8, ← h10]
    exact congrArg (fun S => (P.problem fun _ _ => ()).number {z | z.2 ∈ S} _) h11
  have h10 : K.differential * n = n * K.differential := by
    rw [h9, one_smul, mul_add, add_mul, mul_one, one_mul, mul_add, add_mul, ← mul_assoc,
      mul_assoc a.matrix, K.differential_mul_self, zero_mul, mul_zero, mul_assoc, zero_add,
      add_zero]
  refine ⟨h10, (FloerSlice.homologyMap_eq_smul (A := 1) (by rw [mul_one, one_mul]) h10 h9).trans ?_⟩
  rw [Units.val_one, one_smul, FloerSlice.homologyMap_one]

end FurtherProofs.Orbifold
