/-
The transverse multicurves of the proofs, and the official ones.
-/
import Canon.Bridge.Proofs.Export.Skein.SimpleCurves
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PushFamily
import Canon.Other.Proofs.Lemmas.Skein.MarkedDiagram
import Canon.Skein.MulticurveLink

/-!
# Transverse multicurves

The transverse multicurves of the proofs (`Canon.MarkedSurface.IsTransverseMulticurve`) are finite
families of parametrised curves, the official ones (`Skein.IsTransverseMulticurve`) are multisets
of such curves.  For curves whose inner points are in the interior of the surface and which leave
the boundary transversely, the two notions agree.  The proofs ask these two properties of every
curve; officially a curve may touch the boundary or run along it.

## Main definitions and results

* `Published2.Links.MarkedSurface.IsInnerCurve`: the two properties of a curve.
* `Published2.Links.MarkedSurface.isTransverseMulticurve_iff`: the two notions agree.
-/

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

/-! ### Members of a finite family -/

section Family

open Classical

variable {α : Type*} {n : ℕ} (c : Fin n → α)

/-- The members of a finite family, counted with repetitions, are numbered by its indices. -/
noncomputable def memberEquiv : Fin n ≃ Multiset.ToType (Finset.univ.val.map c) :=
  (Equiv.ofBijective (fun i => Multiset.mkToType (Finset.univ : Finset (Fin n)).val i
    ⟨0, Multiset.count_pos.2 (Finset.mem_univ_val i)⟩)
      ⟨fun _ _ h => congrArg Sigma.fst h, fun ⟨i, k⟩ => ⟨i, Sigma.ext rfl (heq_of_eq (Fin.ext
        (Nat.lt_one_iff.1 (k.2.trans_le
          (Multiset.nodup_iff_count_le_one.1 Finset.univ.nodup i))).symm))⟩⟩).trans
    (Multiset.mapEquiv _ c)

/-- The member with a given index is the one of the family. -/
@[simp]
theorem memberEquiv_fst (i : Fin n) : (memberEquiv c i).1 = c i :=
  Multiset.mapEquiv_apply _ c _

end Family

open Canon.MarkedSurface (paramDomain innerDomain endParam endVelocity curveVelocityWithin)
open MulticurveLink (normParam)

variable {S : Canon.MarkedSurface} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- The inner points of the curve lie in the interior of the surface, and at its ends on the
boundary it is not tangent to the boundary. -/
structure IsInnerCurve (c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)) : Prop where
  isInteriorPoint : ∀ t, (c.loop = true ∨ t ∈ Ioo (0 : ℝ) 1) → (𝓡∂ 2).IsInteriorPoint (c.toFun t)
  outward_ne_zero : c.loop = false → ∀ b, (𝓡∂ 2).IsBoundaryPoint (c.toFun (endParam b)) →
    (c.outward (endParam b) : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0

/-! ### Velocities and parameters -/

section Curve

variable (c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))

/-- The velocity of a curve is the official one. -/
theorem curveVelocityWithin_toFun (t : ℝ) :
    curveVelocityWithin S (!c.loop) c.toFun t =
      mfderivWithin 𝓘(ℝ) (𝓡∂ 2) c.toFun (MarkedCurve.domain c.loop) t (1 : ℝ) := by
  rw [curveVelocityWithin, Export.paramDomain_eq_domain]

/-- The velocity of a curve does not vanish. -/
theorem curveVelocityWithin_ne_zero {t : ℝ} (ht : t ∈ paramDomain (!c.loop)) :
    curveVelocityWithin S (!c.loop) c.toFun t ≠ 0 := fun h => by
  rw [curveVelocityWithin_toFun] at h
  exact c.2.2.2.2.1 t (Export.paramDomain_eq_domain c.loop ▸ ht) (ContinuousLinearMap.ext_ring h)

/-- At an inner point a curve leaves along its velocity. -/
theorem outward_of_ne {t : ℝ} (ht : t ≠ 1) :
    c.outward t = curveVelocityWithin S (!c.loop) c.toFun t := by
  rw [curveVelocityWithin_toFun]
  exact if_neg ht

/-- An arc leaves its ends along the velocities that point into the arc. -/
theorem outward_endParam (hc : c.loop = false) (b : Bool) :
    c.outward (endParam b) = endVelocity S c.toFun b := by
  have h := curveVelocityWithin_toFun c (endParam b)
  rw [hc, Bool.not_false] at h
  rw [endVelocity, h]
  cases b
  · exact (if_neg zero_ne_one).trans
      (by rw [hc]; exact (one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).symm)
  · exact (if_pos rfl).trans
      (by rw [hc]; exact (neg_one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).symm)

/-- The parameter in the first period gives the same point. -/
theorem toFun_normParam (t : ℝ) : c.toFun (normParam c.loop t) = c.toFun t := by
  cases hc : c.loop
  · rfl
  · have h := (c.2.1 hc).sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at h

/-- An inner parameter, brought to the first period, is a counted inner parameter. -/
theorem normParam_mem {t : ℝ} (ht : t ∈ innerDomain (!c.loop)) :
    normParam c.loop t ∈ MarkedCurve.params c.loop ∧ normParam c.loop t ≠ 1 ∧
      normParam c.loop t ∈ innerDomain (!c.loop) := by
  rw [Export.mem_innerDomain_iff] at ht ⊢
  cases hc : c.loop
  · obtain ⟨h0, h1⟩ := ht.resolve_left (by simp [hc])
    exact ⟨by simpa [MarkedCurve.params, normParam] using ⟨h0.le, h1.le⟩, h1.ne, .inr ⟨h0, h1⟩⟩
  · exact ⟨by simp [MarkedCurve.params, normParam, Int.fract_nonneg, Int.fract_lt_one],
      (Int.fract_lt_one t).ne, .inl rfl⟩

/-- The velocity of a loop depends on the point of the circle only. -/
theorem curveVelocityWithin_normParam (t : ℝ) :
    curveVelocityWithin S (!c.loop) c.toFun (normParam c.loop t) =
      curveVelocityWithin S (!c.loop) c.toFun t := by
  have hsm := c.2.2.2.1
  have hper := c.2.1
  rw [← Export.paramDomain_eq_domain] at hsm
  change ContMDiffOn _ _ _ c.toFun (paramDomain (!c.loop)) at hsm
  change c.loop = true → Function.Periodic c.toFun 1 at hper
  cases hc : c.loop
  · rfl
  · rw [hc] at hsm
    have h := Canon.MarkedSurface.curveVelocityWithin_add_intCast hsm (hper hc) t (-⌊t⌋)
    rw [Int.cast_neg, ← sub_eq_add_neg] at h
    exact h

/-- A counted parameter of a marked point is an end of an arc. -/
theorem exists_eq_endParam {t : ℝ} (ht : t ∈ MarkedCurve.params c.loop)
    (hM : c.toFun t ∈ S.marked) : c.loop = false ∧ ∃ b, t = endParam b := by
  have h := fun hh => c.2.2.2.2.2.2 t hh hM
  change ¬(c.loop = true ∨ t ∈ Ioo (0 : ℝ) 1) at h
  push Not at h
  have hc : c.loop = false := by simpa using h.1
  refine ⟨hc, ?_⟩
  simp only [MarkedCurve.params, hc, Bool.false_eq_true, if_false] at ht
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h'
  exacts [⟨false, rfl⟩, ⟨true, rfl⟩, absurd h' h.2]

/-- A counted parameter of an unmarked point is an inner parameter. -/
theorem mem_innerDomain_of_notMem {t : ℝ} (ht : t ∈ MarkedCurve.params c.loop)
    (hM : c.toFun t ∉ S.marked) : t ∈ innerDomain (!c.loop) ∧ t ≠ 1 := by
  rw [Export.mem_innerDomain_iff]
  have h := c.2.2.2.2.2.1
  change c.loop = false → c.toFun 0 ∈ S.marked ∧ c.toFun 1 ∈ S.marked at h
  cases hc : c.loop
  · simp only [MarkedCurve.params, hc, Bool.false_eq_true, if_false] at ht
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h'
    exacts [absurd (h hc).1 hM, absurd (h hc).2 hM, ⟨.inr h', h'.2.ne⟩]
  · simp only [MarkedCurve.params, hc, if_true] at ht
    exact ⟨.inl rfl, ht.2.ne⟩

end Curve

/-! ### The two notions -/

section Family

open Classical

variable {n : ℕ} (c : Fin n → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))

/-- The strands of a finite family of curves, by indices. -/
theorem mem_multicurveStrands_iff {i : Fin n} {t : ℝ} {p : S.carrier} :
    (memberEquiv c i, t) ∈ multicurveStrands (Finset.univ.val.map c) p ↔
      t ∈ MarkedCurve.params (c i).loop ∧ (c i).toFun t = p := by
  simp only [multicurveStrands, mem_ofPred_eq, memberEquiv_fst]

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- Two vectors are independent when they span different lines. -/
theorem linearIndependent_iff_span_ne {V : Type*} [AddCommGroup V] [Module ℝ V] {v w : V}
    (hv : v ≠ 0) (hw : w ≠ 0) :
    LinearIndependent ℝ ![v, w] ↔ Submodule.span ℝ {v} ≠ Submodule.span ℝ {w} := by
  rw [LinearIndependent.pair_iff' hv, ← not_exists, not_iff_not]
  constructor
  · rintro ⟨a, rfl⟩
    exact (Submodule.span_singleton_smul_eq
      (IsUnit.mk0 a fun h => hw (by rw [h, zero_smul])) v).symm
  · intro h
    exact Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_span_singleton_self w)

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- Parameters of one point of the source of a curve differ by an integer. -/
theorem exists_eq_add_of_normParam_eq {l : Bool} {s t : ℝ} (h : normParam l s = normParam l t) :
    ∃ k : ℤ, t = s + k := by
  cases l
  · exact ⟨0, by simpa [normParam] using h.symm⟩
  · obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (show Int.fract t = Int.fract s from h.symm)
    exact ⟨z, by linarith⟩

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- Counted parameters that differ by an integer are equal, apart from the ends of arcs. -/
theorem eq_of_eq_add_intCast {l l' : Bool} {s t : ℝ} {k : ℤ} (hs : s ∈ MarkedCurve.params l)
    (hs1 : s ≠ 1) (ht : t ∈ MarkedCurve.params l') (ht1 : t ≠ 1) (h : t = s + k) : t = s := by
  have hI : ∀ {l : Bool} {s : ℝ}, s ∈ MarkedCurve.params l → s ≠ 1 → 0 ≤ s ∧ s < 1 := by
    intro l s hs hs1
    cases l
    · exact ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
    · exact hs
  obtain ⟨h1, h2⟩ := hI hs hs1
  obtain ⟨h3, h4⟩ := hI ht ht1
  have h5 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  have h6 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
  rw [Int.cast_lt] at h5 h6
  rw [h, show k = 0 by omega, Int.cast_zero, add_zero]

/-- **Transverse multicurves.**  A finite family of curves is a transverse multicurve in the sense
of the proofs exactly if it is one officially and its curves are inner curves. -/
theorem isTransverseMulticurve_iff :
    Canon.MarkedSurface.IsTransverseMulticurve S (fun i => !(c i).loop) (fun i => (c i).toFun) ↔
      Skein.IsTransverseMulticurve (Finset.univ.val.map c) ∧ ∀ i, IsInnerCurve (c i) := by
  constructor
  · intro h
    have hv : ∀ i b, (c i).loop = false → endVelocity S (c i).toFun b ≠ 0 := fun i b hi => by
      have h1 := curveVelocityWithin_ne_zero (c i) (t := endParam b)
        (by rw [hi]; exact Canon.MarkedSurface.endParam_mem_paramDomain b)
      rw [hi, Bool.not_false] at h1
      exact smul_ne_zero (by cases b <;> norm_num) h1
    refine ⟨fun p => ⟨?_, fun hp => ?_⟩, fun i => ⟨fun t ht => ?_, fun hi b hb => ?_⟩⟩
    · rintro ⟨x, s⟩ hs ⟨y, t⟩ ht hne
      obtain ⟨i, rfl⟩ := (memberEquiv c).surjective x
      obtain ⟨j, rfl⟩ := (memberEquiv c).surjective y
      rw [mem_multicurveStrands_iff] at hs ht
      obtain ⟨hs, rfl⟩ := hs
      simp only [memberEquiv_fst]
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · obtain ⟨hi, a, rfl⟩ := exists_eq_endParam (c i) hs hp
        obtain ⟨hj, b, rfl⟩ := exists_eq_endParam (c j) ht.1 (ht.2.symm ▸ hp)
        rw [outward_endParam _ hi, outward_endParam _ hj]
        intro hr
        obtain ⟨r, hr0, hr⟩ := hr.exists_pos_right (hv i a hi) (hv j b hj)
        exact h.2.2.2.2.2.2.2 i j (by simp [hi]) (by simp [hj]) a b ht.2.symm
          (fun e => hne (by rw [e.1, e.2])) r hr0 hr
      · obtain ⟨hsi, hs1⟩ := mem_innerDomain_of_notMem (c i) hs hp
        obtain ⟨htj, ht1⟩ := mem_innerDomain_of_notMem (c j) ht.1 fun e => hp (ht.2 ▸ e)
        rw [outward_of_ne _ hs1, outward_of_ne _ ht1]
        refine (linearIndependent_iff_span_ne
          (curveVelocityWithin_ne_zero _ (Canon.MarkedSurface.innerDomain_subset _ hsi))
          (curveVelocityWithin_ne_zero _ (Canon.MarkedSurface.innerDomain_subset _ htj))).1
          (h.2.2.2.2.2.1 i j s hsi t htj ht.2.symm ?_)
        rintro ⟨rfl, k, hk⟩
        exact hne (by rw [eq_of_eq_add_intCast hs hs1 ht.1 ht1 hk])
    · by_contra hlt
      obtain ⟨T, hT, hT3⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 hlt))
      obtain ⟨⟨x, r⟩, ⟨y, s⟩, ⟨z, t⟩, hxy, hxz, hyz, rfl⟩ :=
        encard_eq_three.1 (hT3.trans two_add_one_eq_three)
      obtain ⟨i, rfl⟩ := (memberEquiv c).surjective x
      obtain ⟨j, rfl⟩ := (memberEquiv c).surjective y
      obtain ⟨k, rfl⟩ := (memberEquiv c).surjective z
      obtain ⟨hr, hrp⟩ := (mem_multicurveStrands_iff c).1 (hT (.inl rfl))
      obtain ⟨hs, hsp⟩ := (mem_multicurveStrands_iff c).1 (hT (.inr (.inl rfl)))
      obtain ⟨ht, htp⟩ := (mem_multicurveStrands_iff c).1 (hT (.inr (.inr rfl)))
      obtain ⟨hri, hr1⟩ := mem_innerDomain_of_notMem (c i) hr (hrp ▸ hp)
      obtain ⟨hsi, hs1⟩ := mem_innerDomain_of_notMem (c j) hs (hsp ▸ hp)
      obtain ⟨hti, ht1⟩ := mem_innerDomain_of_notMem (c k) ht (htp ▸ hp)
      rcases h.2.2.2.2.2.2.1 i j k r hri s hsi t hti (hrp.trans hsp.symm) (hsp.trans htp.symm)
        with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
      · exact hxy (by rw [eq_of_eq_add_intCast hr hr1 hs hs1 hm])
      · exact hyz (by rw [eq_of_eq_add_intCast hs hs1 ht ht1 hm])
      · exact hxz (by rw [eq_of_eq_add_intCast hr hr1 ht ht1 hm])
    · exact (h.2.2.2.2.1 i t (Export.mem_innerDomain_iff.2 ht)).1
    · rw [outward_endParam _ hi]
      exact (h.2.2.2.1 i (by simp [hi]) b).2 hb
  · rintro ⟨h, hc⟩
    -- the strand of an inner parameter
    have hstr : ∀ {i t p}, t ∈ innerDomain (!(c i).loop) → (c i).toFun t = p →
        (memberEquiv c i, normParam (c i).loop t) ∈
          multicurveStrands (Finset.univ.val.map c) p := fun {i t p} ht hp =>
      (mem_multicurveStrands_iff c).2
        ⟨(normParam_mem (c i) ht).1, (toFun_normParam (c i) t).trans hp⟩
    have hM : ∀ {i t}, t ∈ innerDomain (!(c i).loop) → (c i).toFun t ∉ S.marked := fun {i t} ht =>
      (c i).2.2.2.2.2.2 t (Export.mem_innerDomain_iff.1 ht)
    have hne : ∀ {i j s t}, (memberEquiv c i, normParam (c i).loop s) =
        (memberEquiv c j, normParam (c j).loop t) → i = j ∧ ∃ k : ℤ, t = s + k := by
      intro i j s t e
      obtain rfl := (memberEquiv c).injective (congrArg Prod.fst e)
      exact ⟨rfl, exists_eq_add_of_normParam_eq (congrArg Prod.snd e)⟩
    have hloop : ∀ {i}, (!(c i).loop) = true → (c i).loop = false := fun hi => by simpa using hi
    refine ⟨fun i hi => (c i).2.1 (show (c i).loop = true by simpa using hi), fun i => ?_,
      fun i t ht => curveVelocityWithin_ne_zero (c i) ht, fun i hi b => ?_, fun i t ht => ?_,
      fun i j s hs t ht e hst => ?_, fun i j k r hr s hs t ht e e' => ?_,
      fun i j hi hj a b e hab r hr he => ?_⟩
    · rw [Export.paramDomain_eq_domain]
      exact (c i).2.2.2.1
    · have hi' := hloop hi
      refine ⟨?_, fun hb => ?_⟩
      · cases b
        exacts [((c i).2.2.2.2.2.1 hi').1, ((c i).2.2.2.2.2.1 hi').2]
      · rw [← outward_endParam _ hi']
        exact (hc i).outward_ne_zero hi' b hb
    · exact ⟨(hc i).isInteriorPoint t (Export.mem_innerDomain_iff.1 ht), hM ht⟩
    · have h1 := ((h _).1 _ (hstr hs rfl) _ (hstr ht e.symm) fun e => hst (hne e)).2 (hM hs)
      simp only [memberEquiv_fst] at h1
      rw [outward_of_ne _ (normParam_mem _ hs).2.1, outward_of_ne _ (normParam_mem _ ht).2.1,
        curveVelocityWithin_normParam, curveVelocityWithin_normParam] at h1
      exact (linearIndependent_iff_span_ne
        (curveVelocityWithin_ne_zero _ (Canon.MarkedSurface.innerDomain_subset _ hs))
        (curveVelocityWithin_ne_zero _ (Canon.MarkedSurface.innerDomain_subset _ ht))).2 h1
    · by_contra hno
      push Not at hno
      refine ((h _).2 (hM hr)).not_gt (lt_of_lt_of_le ?_ (encard_le_encard
        (insert_subset (hstr hr rfl) (insert_subset (hstr hs e.symm)
          (singleton_subset_iff.2 (hstr ht (e.trans e').symm))))))
      rw [encard_eq_three.2 ⟨_, _, _, fun e => ?_, fun e => ?_, fun e => ?_, rfl⟩]
      · norm_num
      · obtain ⟨h1, m, hm⟩ := hne e
        exact hno.1 h1 m hm
      · obtain ⟨h1, m, hm⟩ := hne e
        exact hno.2.2 h1 m hm
      · obtain ⟨h1, m, hm⟩ := hne e
        exact hno.2.1 h1 m hm
    · have hi' := hloop hi
      have hj' := hloop hj
      have hpar : ∀ {i b p}, (c i).loop = false → (c i).toFun (endParam b) = p →
          (memberEquiv c i, endParam b) ∈ multicurveStrands (Finset.univ.val.map c) p :=
        fun {i b p} hi hp => (mem_multicurveStrands_iff c).2 ⟨by
          rw [hi]; cases b <;> simp [MarkedCurve.params, endParam], hp⟩
      have h1 := ((h _).1 _ (hpar hi' rfl) _ (hpar hj' e.symm) fun e =>
        hab ⟨(memberEquiv c).injective (congrArg Prod.fst e), ?_⟩).1 ?_
      · simp only [memberEquiv_fst] at h1
        rw [outward_endParam _ hi', outward_endParam _ hj', he] at h1
        exact h1 (SameRay.sameRay_pos_smul_left _ hr)
      · have h2 : endParam a = endParam b := congrArg Prod.snd e
        cases a <;> cases b <;> simp [endParam] at h2 ⊢
      · cases a
        exacts [((c i).2.2.2.2.2.1 hi').1, ((c i).2.2.2.2.2.1 hi').2]

end Family

end Published2.Links.MarkedSurface
