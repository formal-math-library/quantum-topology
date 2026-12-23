import Canon.Jacobi.OneTermPart
import Canon.Lemmas.Jacobi.RemoveChordWords
import Canon.Lemmas.Jacobi.Universality.Triangular
import Canon.Lemmas.Jacobi.ChordDegreeSpan

/-!
# A section of the projection onto diagrams modulo the one-term relation

Deframing splits the projection of closed Jacobi diagrams of degree `n` onto their quotient by
the one-term relation. The image of this section contains every combination of diagrams of
degree `n` that is killed by the removal of a chord: the removal is a derivation with value `1`
on the chord `θ`, so `θ` divides no element that it kills except zero.

## Main definitions and results

* `Jacobi.oneTermLift`: the section, with `Jacobi.mk_oneTermLift`.
* `Jacobi.eq_zero_of_removeChord_theta_mul`: the removal is injective on the multiples of `θ`.
* `Jacobi.oneTermLift_mk_of_removeChord_eq_zero`: the section fixes the elements the removal
  kills.
  diagrams.
-/

noncomputable section

namespace Jacobi

open ChordDiagram TangleSpace TangleDiagram SmallDiagram

section Ring

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

omit [Invertible (2 : k)] in
/-- Every element of degree `n` comes from chord diagrams with `n` chords. -/
theorem exists_mem_degree_ofChordSpace_eq {n : ℕ} {a : ClosedSpace k}
    (ha : a ∈ degreePart k (fun _ : Unit => SiteKind.circle) n) :
    ∃ x ∈ ChordDiagram.Space.degree k 1 n, ofChordSpace k x = a := by
  obtain ⟨c, hc⟩ := exists_finsupp_ofChordDiagram_eq k ha
  refine ⟨c.sum fun D r => r • ChordDiagram.Space.of k D.1,
    Submodule.sum_mem _ fun D _ => Submodule.smul_mem _ _ ?_, ?_⟩
  · have h := ChordDiagram.Space.of_mem_degree k D.1
    rwa [D.2] at h
  · rw [← hc, map_finsuppSum]
    simp only [map_smul, ofChordSpace_of]

/-! ### Multiples of the chord -/

/-- The chord times a diagram of degree `m` is a combination of diagrams of degree `m + 1` with an
isolated chord. -/
theorem theta_mul_mem_isolatedChordSpan {m : ℕ} {z : ClosedSpace k}
    (hz : z ∈ degreePart k (fun _ : Unit => SiteKind.circle) m) :
    TangleSpace.of k (fun _ : Unit => SiteKind.circle) (strandChord () ()) * z ∈
      (ClosedSpace.isolatedChordSpan k (m + 1)).map
        (degreePart k (fun _ : Unit => SiteKind.circle) (m + 1)).subtype := by
  unfold degreePart at hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨D, hD, rfl⟩
    have hmul : TangleSpace.of k (fun _ : Unit => SiteKind.circle) (strandChord () ()) *
        TangleSpace.of k _ D =
          TangleSpace.of k _ (TangleDiagram.stack (strandChord () ()) D) := by
      rw [← lineClosure_of, ← lineClosure_of k D, ← lineClosure_mul, of_mul_of_eq_of_stack,
        lineClosure_of]
    have hdeg : (TangleDiagram.stack (strandChord () ()) D).degree = m + 1 := by
      rw [← hD]
      change (Fintype.card ((strandChord () ()).V ⊕ D.V) +
        Fintype.card ((strandChord () ()).L ⊕ D.L)) / 2 =
          (Fintype.card D.V + Fintype.card D.L) / 2 + 1
      rw [Fintype.card_sum, Fintype.card_sum]
      have hV : Fintype.card (strandChord () ()).V = 0 :=
        @Fintype.card_eq_zero _ _ (inferInstanceAs (IsEmpty Empty))
      have hL : Fintype.card (strandChord () ()).L = 2 := Fintype.card_fin 2
      omega
    have hiso : (TangleDiagram.stack (strandChord () ()) D).HasIsolatedChord :=
      ⟨Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), (D.legs ()).map Sum.inr,
        stack_pair_inl (strandChord () ()) D (Sum.inr (0 : Fin 2)),
        List.IsRotated.refl _⟩
    refine ⟨⟨_, hdeg ▸ Submodule.subset_span ⟨_, rfl, rfl⟩⟩,
      Submodule.subset_span ⟨_, hdeg, hiso, rfl⟩, hmul.symm⟩
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [mul_add]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    have e := Algebra.mul_smul_comm (A := ClosedSpace k) r
      (TangleSpace.of k (fun _ : Unit => SiteKind.circle) (strandChord () ())) a
    exact (congrArg (· ∈ _) e).mpr (Submodule.smul_mem _ r ha)

end Ring

variable (k : Type*) [Field k] [CharZero k]

/-- The removal of a chord sends the chord to the unit. -/
theorem removeChord_theta :
    TangleSpace.removeChord circle_ne_circledAsterisk () ()
      (TangleSpace.of k (fun _ : Unit => SiteKind.circle) (strandChord () ())) = 1 := by
  rw [of_strandChord_circle, ofChordSpace_of_mk, removeChord_of_chordTangle]
  have ht : ((![[0, 0]] : Fin 1 → List ℕ) 0).toFinset = {0} := rfl
  rw [ht, Finset.sum_singleton]
  exact (congrArg _ (chordTangle_eq_of_eq (rfl : _ = ([] : List ℕ)) _
    (fun a ha => absurd ha List.not_mem_nil))).trans
      (Jacobi.of_chordTangle_nil (k := k) fun a ha => absurd ha List.not_mem_nil)

/-- Enough removals kill the diagram of a word. -/
theorem removeChord_iterate_chordTangle (M : ℕ) (v : List ℕ) (h : ∀ a ∈ v, v.count a = 2)
    (hv : v.length < M) :
    (TangleSpace.removeChord (k := k) circle_ne_circledAsterisk () () ^ M)
      (TangleSpace.of k _ (chordTangle v h)) = 0 := by
  induction M generalizing v with
  | zero => exact absurd hv (Nat.not_lt_zero _)
  | succ M ih =>
    rw [pow_succ, Module.End.mul_apply, removeChord_of_chordTangle, map_sum]
    refine Finset.sum_eq_zero fun a ha => ih _ _ ?_
    have hlt : (v.filter fun x => x ≠ a).length < v.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨a, List.mem_toFinset.mp ha, by simp⟩
    omega

/-- Every element is killed by some power of the removal. -/
theorem exists_removeChord_iterate_eq_zero (z : ClosedSpace k) :
    ∃ M : ℕ, (TangleSpace.removeChord (k := k) circle_ne_circledAsterisk () () ^ M) z = 0 := by
  obtain ⟨x, rfl⟩ := (ofChordSpace_bijective k).2 z
  have hle : ∀ {M N : ℕ} {y : ClosedSpace k}, M ≤ N →
      (TangleSpace.removeChord (k := k) circle_ne_circledAsterisk () () ^ M) y = 0 →
        (TangleSpace.removeChord (k := k) circle_ne_circledAsterisk () () ^ N) y = 0 := by
    intro M N y h hy
    rw [← Nat.sub_add_cancel h, pow_add, Module.End.mul_apply, hy, map_zero]
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  set L := (ofChordSpace k).comp (fourTerm k 1).mkQ
  change ∃ M : ℕ,
    (TangleSpace.removeChord (k := k) circle_ne_circledAsterisk () () ^ M) (L f) = 0
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [map_zero L, map_zero]⟩
  | add f g hf hg =>
    obtain ⟨M, hM⟩ := hf
    obtain ⟨N, hN⟩ := hg
    exact ⟨max M N, by
      rw [map_add L, map_add, hle (le_max_left M N) hM, hle (le_max_right M N) hN, add_zero]⟩
  | single D r =>
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    refine ⟨(w 0).length + 1, ?_⟩
    rw [← Finsupp.smul_single_one _ r, map_smul L, map_smul]
    change r • (TangleSpace.removeChord (k := k) circle_ne_circledAsterisk () () ^ _)
      (ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk w hw))) = 0
    rw [ofChordSpace_of_mk, removeChord_iterate_chordTangle k _ _ _ (Nat.lt_succ_self _),
      smul_zero]

/-- **The chord times a non-zero element is not killed by the removal of a chord.** -/
theorem eq_zero_of_removeChord_theta_mul {z : ClosedSpace k}
    (hz : TangleSpace.removeChord circle_ne_circledAsterisk () ()
      (TangleSpace.of k (fun _ : Unit => SiteKind.circle) (strandChord () ()) * z) = 0) :
    z = 0 := by
  set θ := TangleSpace.of k (fun _ : Unit => SiteKind.circle) (strandChord () ())
  set d := TangleSpace.removeChord (k := k) circle_ne_circledAsterisk () () with hd
  have hθ : ∀ y, d (θ * y) = y + θ * d y := fun y => by
    rw [hd, removeChord_closed_mul, removeChord_theta, one_mul]
  suffices key : ∀ (M : ℕ) (y : ClosedSpace k), (d ^ M) y = 0 →
      ∀ c : ℕ, ((c + 1 : ℕ) : k) • y + θ * d y = 0 → y = 0 by
    obtain ⟨M, hM⟩ := exists_removeChord_iterate_eq_zero k z
    refine key M z hM 0 ?_
    rwa [Nat.cast_one, one_smul, ← hθ]
  intro M
  induction M with
  | zero =>
    intro y hy _ _
    rwa [pow_zero, Module.End.one_apply] at hy
  | succ M ih =>
    intro y hy c hc
    have hy' : (d ^ M) (d y) = 0 := by rwa [pow_succ, Module.End.mul_apply] at hy
    have hdy : d y = 0 := ih (d y) hy' (c + 1) <| by
      have h := congrArg d hc
      rw [map_add, map_smul, hθ, map_zero, ← add_assoc] at h
      rwa [Nat.cast_succ, add_smul, one_smul]
    rw [hdy, mul_zero, add_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_left (Nat.cast_ne_zero.mpr c.succ_ne_zero)

/-! ### Deframing differs from the identity by multiples of the chord -/

/-- A chord diagram of degree `n` differs from its deframing by the chord times diagrams of degree
`n - 1`, and in degree zero the two are equal. -/
theorem sub_deframe_mem (k : Type*) [CommRing k] {n : ℕ} {x : ChordDiagram.Space k 1}
    (hx : x ∈ ChordDiagram.Space.degree k 1 n) :
    x - deframe k 1 x ∈ if n = 0 then ⊥ else (ChordDiagram.Space.degree k 1 (n - 1)).map
      (LinearMap.mulLeft k (ChordDiagram.Space.of k (OnCircles.mk ![[0, 0]] (by decide)))) := by
  unfold ChordDiagram.Space.degree at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hlen : (w 0).length / 2 = n := by
      rw [← show (OnCircles.mk w hw).order = n from hD, OnCircles.order_mk, Fin.sum_univ_one]
    have hcount : ∀ J ⊆ (w 0).toFinset, ((w 0).filter (· ∈ J)).length = 2 * J.card := by
      intro J hJ
      have h := List.sum_toFinset_count_eq_length ((w 0).filter (· ∈ J))
      have hset : ((w 0).filter (· ∈ J)).toFinset = J := by
        ext a
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨And.right, fun ha => ⟨List.mem_toFinset.mp (hJ ha), ha⟩⟩
      rw [hset] at h
      rw [← h, Finset.sum_congr rfl fun a ha => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [List.count_filter (p := fun x => decide (x ∈ J)) (by simpa using ha)]
      exact count_eq_two_of_isCode hw a (List.mem_toFinset.mp (hJ ha))
    have hcard : (w 0).toFinset.card = n := by
      have h := hcount _ subset_rfl
      rw [List.filter_eq_self.mpr fun a ha => by simpa using ha] at h
      omega
    rw [deframe_of_mk_eq_sum_pow_mul k hw,
      ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (subset_rfl (a := (w 0).toFinset))),
      Nat.sub_self, pow_zero, one_mul,
      List.filter_eq_self.mpr fun a ha => by simpa using ha,
      show (fun _ : Fin 1 => w 0) = w from funext fun c => by rw [Subsingleton.elim c 0],
      ChordDiagram.Space.ofWords_of_isCode k hw, sub_add_cancel_left]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun J hJ => ?_)
    obtain ⟨hne, hJ⟩ := Finset.mem_erase.mp hJ
    have hJ' := Finset.mem_powerset.mp hJ
    have hlt : J.card < n :=
      hcard ▸ Finset.card_lt_card (lt_of_le_of_ne hJ' hne)
    rw [if_neg (by omega), hcard]
    obtain ⟨e, he⟩ : ∃ e, n - J.card = e + 1 := ⟨n - J.card - 1, by omega⟩
    refine ⟨(-1 : k) ^ (e + 1) •
      (ChordDiagram.Space.of k (OnCircles.mk ![[0, 0]] (by decide)) ^ e *
        ChordDiagram.Space.ofWords k (fun _ : Fin 1 => (w 0).filter (· ∈ J))), ?_, ?_⟩
    · refine Submodule.smul_mem _ _ ?_
      rw [show n - 1 = e + J.card by omega]
      refine SetLike.mul_mem_graded (ChordDiagram.Space.theta_pow_mem_degree k e) ?_
      have hc : IsCode (fun _ : Fin 1 => (w 0).filter (· ∈ J)) :=
        isCode_one_iff.mpr fun a ha => by
          obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
          exact (List.count_filter (p := fun x => decide (x ∈ J)) ha2).trans
            (count_eq_two_of_isCode hw a ha1)
      rw [ChordDiagram.Space.ofWords_of_isCode k hc]
      have h := ChordDiagram.Space.of_mem_degree k (OnCircles.mk _ hc)
      rwa [OnCircles.order_mk, Fin.sum_univ_one, hcount J hJ',
        Nat.mul_div_cancel_left _ two_pos] at h
    · rw [he, LinearMap.mulLeft_apply, mul_smul_comm, ← mul_assoc, ← pow_succ', ← smul_mul_assoc,
        ← smul_pow, neg_one_smul]
  · rw [map_zero, sub_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add, add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ r ha

/-- Deframing fixes the homogeneous chord diagrams whose diagrams are killed by the removal of a
chord. -/
theorem deframe_eq_self_of_removeChord_eq_zero {n : ℕ} {x : ChordDiagram.Space k 1}
    (hx : x ∈ ChordDiagram.Space.degree k 1 n)
    (h : TangleSpace.removeChord circle_ne_circledAsterisk () () (ofChordSpace k x) = 0) :
    deframe k 1 x = x := by
  have hm := sub_deframe_mem k hx
  split_ifs at hm with hn
  · exact (sub_eq_zero.mp ((Submodule.mem_bot k).mp hm)).symm
  obtain ⟨y, -, hy⟩ := hm
  rw [LinearMap.mulLeft_apply] at hy
  have hz : ofChordSpace k y = 0 := by
    refine eq_zero_of_removeChord_theta_mul k ?_
    rw [of_strandChord_circle, ← ofChordSpace_mul, hy, map_sub, map_sub, h,
      ← unframedSection_toReduced, removeChord_ofChordSpace_unframedSection, sub_zero]
  rw [(ofChordSpace_injective k) (hz.trans (map_zero (ofChordSpace k)).symm), mul_zero] at hy
  exact (sub_eq_zero.mp hy.symm).symm

/-! ### The section -/

/-- The section of the projection of the diagrams of degree `n` onto their classes modulo the
one-term relation: the chord diagrams of a class are deframed. -/
def oneTermLift (n : ℕ) :
    ClosedSpace.FIQuotient k n →ₗ[k] degreePart k (fun _ : Unit => SiteKind.circle) n :=
  Submodule.liftQ (ClosedSpace.isolatedChordSpan k n)
    (LinearMap.codRestrict _
      ((ofChordSpace k ∘ₗ deframe k 1 ∘ₗ
        (LinearEquiv.ofBijective (ofChordSpace k) (ofChordSpace_bijective k)).symm.toLinearMap) ∘ₗ
        (degreePart k (fun _ : Unit => SiteKind.circle) n).subtype)
      fun a => by
        obtain ⟨x, hx, hxa⟩ := exists_mem_degree_ofChordSpace_eq k a.2
        have he : (LinearEquiv.ofBijective (ofChordSpace k) (ofChordSpace_bijective k)).symm
            (a : ClosedSpace k) = x := by
          rw [← hxa]
          exact LinearEquiv.symm_apply_apply
            (LinearEquiv.ofBijective (ofChordSpace k) (ofChordSpace_bijective k)) x
        change ofChordSpace k (deframe k 1
          ((LinearEquiv.ofBijective (ofChordSpace k) (ofChordSpace_bijective k)).symm a)) ∈ _
        rw [he]
        exact ofChordSpace_mem_degreePart k n _ (deframe_mem_degree k hx))
    (Submodule.span_le.2 (by
      rintro a ⟨D, -, hD, ha⟩
      refine Subtype.ext ?_
      change ofChordSpace k (deframe k 1
        ((LinearEquiv.ofBijective (ofChordSpace k) (ofChordSpace_bijective k)).symm a)) = 0
      rw [← unframedSection_toReduced, toReduced_eq_zero_of_hasIsolatedChord k hD
        (((LinearEquiv.ofBijective (ofChordSpace k)
          (ofChordSpace_bijective k)).apply_symm_apply _).trans ha), map_zero, map_zero]))

/-- On the class of chord diagrams the section is their deframing. -/
theorem oneTermLift_mk {n : ℕ} (a : degreePart k (fun _ : Unit => SiteKind.circle) n)
    {x : ChordDiagram.Space k 1} (hx : ofChordSpace k x = a) :
    (oneTermLift k n (ClosedSpace.FIQuotient.mk k n a) : ClosedSpace k) =
      ofChordSpace k (deframe k 1 x) := by
  change ofChordSpace k (deframe k 1
    ((LinearEquiv.ofBijective (ofChordSpace k) (ofChordSpace_bijective k)).symm a)) = _
  rw [← hx]
  exact congrArg (fun y => ofChordSpace k (deframe k 1 y)) (LinearEquiv.symm_apply_apply
    (LinearEquiv.ofBijective (ofChordSpace k) (ofChordSpace_bijective k)) x)

/-- **The section splits the projection.** -/
theorem mk_oneTermLift {n : ℕ} (q : ClosedSpace.FIQuotient k n) :
    ClosedSpace.FIQuotient.mk k n (oneTermLift k n q) = q := by
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
  change ClosedSpace.FIQuotient.mk k n (oneTermLift k n (ClosedSpace.FIQuotient.mk k n a)) =
    ClosedSpace.FIQuotient.mk k n a
  obtain ⟨x, hx, hxa⟩ := exists_mem_degree_ofChordSpace_eq k a.2
  have hmem : a - oneTermLift k n (ClosedSpace.FIQuotient.mk k n a) ∈
      ClosedSpace.isolatedChordSpan k n := by
    have hm := sub_deframe_mem k hx
    rcases n with _ | m
    · rw [if_pos rfl, Submodule.mem_bot] at hm
      convert Submodule.zero_mem _
      refine Subtype.ext ?_
      rw [Submodule.coe_sub, oneTermLift_mk k a hxa, ← hxa, ← map_sub, hm, map_zero]
      rfl
    · rw [if_neg m.succ_ne_zero, Nat.succ_sub_one] at hm
      obtain ⟨y, hy, hyx⟩ := hm
      rw [LinearMap.mulLeft_apply] at hyx
      obtain ⟨b, hb, hbe⟩ :=
        theta_mul_mem_isolatedChordSpan k (ofChordSpace_mem_degreePart k m y hy)
      suffices h : a - oneTermLift k (m + 1) (ClosedSpace.FIQuotient.mk k (m + 1) a) = b from
        h ▸ hb
      refine Subtype.ext ?_
      rw [Submodule.coe_sub, oneTermLift_mk k a hxa, ← hxa, ← map_sub, ← hyx, ofChordSpace_mul,
        ← of_strandChord_circle]
      exact hbe.symm
  exact ((Submodule.Quotient.eq _).mpr hmem).symm

/-- **The section fixes what the removal of a chord kills.** -/
theorem oneTermLift_mk_of_removeChord_eq_zero {n : ℕ}
    (a : degreePart k (fun _ : Unit => SiteKind.circle) n)
    (h : TangleSpace.removeChord circle_ne_circledAsterisk () () (a : ClosedSpace k) = 0) :
    oneTermLift k n (ClosedSpace.FIQuotient.mk k n a) = a := by
  obtain ⟨x, hx, hxa⟩ := exists_mem_degree_ofChordSpace_eq k a.2
  refine Subtype.ext ?_
  rw [oneTermLift_mk k a hxa,
    deframe_eq_self_of_removeChord_eq_zero k hx (by rw [hxa]; exact h), hxa]

end Jacobi

end
