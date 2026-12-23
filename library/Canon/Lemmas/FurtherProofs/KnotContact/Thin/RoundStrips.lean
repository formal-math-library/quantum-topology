/-
The strips over the round thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Invariant
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.CarriedDifferentials
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.CarriedStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CommonParts
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.HalfTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ModelCaps
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RingPaths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Round
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.UnknotWord
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.SmallCoefficients

/-!
# Strips over the round thin knot

The thin knot along a round strand is a plane curve with many reflections, and these carry each
strip to each other one.  So all strips have the same number up to sign.  If a prime divided it,
then modulo this prime and at `λ = -1`, where the half turns cancel, no differential would contain
a chord at a narrow slice.  But the knot is an unknot, and its algebra is stable tame isomorphic to
one with few generators, so this cannot be for many slices.  Hence each strip is counted once.

## Main results

* `KnotContact.Thin.isRing_one`: the round strand.
* `KnotContact.Thin.eventually_isUnit_strip`: the strips.
-/

open ComplementaryLemmas (lineWord_eq_prod)
open Filter Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

variable {m : ℕ} {a ε : ℝ} {K : SpaceKnot} {N : SlicedChord 1 m → ReebChord K}

/-- The round strand. -/
theorem isRing_one {C : ℝ} (hC : 1 ≤ C) : IsRing C (fun _ => 1) fun _ => 0 :=
  ⟨contDiff_const, contDiff_const, fun _ => by rwa [mul_one], fun _ => by simp; linarith,
    fun _ => rfl, fun _ => rfl⟩

/-- On one strand all chords go across the axis. -/
private theorem eq_c_or_eq_e (x : SlicedChord 1 m) : ∃ s, x = .c s 0 0 ∨ x = .e s 0 0 := by
  rcases x with ⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
  · exact absurd (Subsingleton.elim _ _) p.2
  · exact absurd (Subsingleton.elim _ _) p.2
  · exact ⟨s, .inl (by rw [Subsingleton.elim i 0, Subsingleton.elim j 0])⟩
  · exact ⟨s, .inr (by rw [Subsingleton.elim i 0, Subsingleton.elim j 0])⟩

/-- The round thin knot is a plane curve. -/
private theorem IsRingKnot.knot_eq (h : IsRingKnot m a ε (fun _ => 1) (fun _ => 0) N) (t : ℝ) :
    K 0 t = (1 + ε * ((a + a ^ 2) / m * Real.cos (2 * m * t) + 1)) •
      !₂[Real.cos t, Real.sin t, 0] := by
  obtain ⟨i, hi⟩ := h.isKnot
  rw [hi]
  ext j
  fin_cases j <;> simp [point, Braid.ClosedBraid.cyl, ripple] <;> ring_nf <;> simp

/-- The reflections of the round thin knot. -/
private theorem IsRingKnot.exists_reflection (h : IsRingKnot m a ε (fun _ => 1) (fun _ => 0) N)
    (hm : 0 < m) (k : ℤ) :
    ∃ τ : KnotSymmetry K, ∀ t, τ.map (K 0 t) = K 0 (k * (Real.pi / m) - t) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  obtain ⟨b, hb⟩ : ∃ b, b = k * (Real.pi / m) / 2 := ⟨_, rfl⟩
  have hcos (s : ℝ) : Real.cos (2 * m * (2 * b - s)) = Real.cos (2 * m * s) := by
    have h1 : 2 * m * (2 * b - s) = k * (2 * Real.pi) - 2 * m * s := by
      rw [hb]
      field_simp
    rw [h1, Real.cos_int_mul_two_pi_sub]
  have h1 := Real.sin_sq_add_cos_sq b
  have key (s : ℝ) : K 0 s - (2 * ⟪!₂[-Real.sin b, Real.cos b, 0], K 0 s⟫) •
      !₂[-Real.sin b, Real.cos b, 0] = K 0 ((-1 : ℝˣ) * s + 2 * b) := by
    rw [Units.val_neg, Units.val_one, neg_one_mul, neg_add_eq_sub, h.knot_eq, h.knot_eq, hcos,
      Real.cos_sub, Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul]
    ext j
    fin_cases j
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
      linear_combination (-2 * (1 + ε * ((a + a ^ 2) / m * Real.cos (2 * m * s) + 1)) *
        Real.cos s) * h1
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
      ring
    · simp
  obtain ⟨τ, h2, h3, -, -⟩ := KnotContact.exists_reflection (norm_vec_eq_one (by
    linear_combination h1)) (by simp) key
  refine ⟨τ, fun t => (τ.map_knot t).trans (congrArg _ ?_)⟩
  rw [h2, h3, hb]
  push_cast
  ring

/-- The values of a periodic function at the angles of a slice. -/
private theorem periodic_eq {X : Type*} {F : ℝ → X} (hF : F.Periodic (2 * Real.pi)) (hm : 0 < m)
    (u : ℤ) (x : ℝ) : F ((2 * (u : ZMod (2 * m)).val + x) * (Real.pi / (2 * m))) =
      F ((2 * u + x) * (Real.pi / (2 * m))) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h1 : ((u : ZMod (2 * m)).val : ℝ) = u - (2 * m : ℕ) * (u / (2 * m : ℕ) : ℤ) := by
    have h2 := ZMod.val_intCast (n := 2 * m) u
    rw [Int.emod_def] at h2
    exact_mod_cast h2
  refine (congrArg F ?_).trans (hF.sub_int_mul_eq (u / (2 * m : ℕ)))
  rw [h1]
  push_cast
  field_simp
  ring

/-- **The reflections permute the chords**: each pair of neighbours is carried to each other one. -/
private theorem IsRingKnot.exists_chord_eq (h : IsRingKnot m a ε (fun _ => 1) (fun _ => 0) N)
    (hm : 0 < m) (s t : ZMod (2 * m)) : ∃ τ : KnotSymmetry K,
      τ.chord (N (.e s 0 0)) = N (.e t 0 0) ∧ τ.chord (N (.c s 0 0)) = N (.c (t + 1) 0 0) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective s
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective t
  obtain ⟨τ, hτ⟩ := h.exists_reflection hm (i + j + 2)
  have hopp (u : ℤ) : opposite (u : ZMod (2 * m)) = ((u + m : ℤ) : ZMod (2 * m)) := by
    simp [opposite]
  have hsucc : (j : ZMod (2 * m)) + 1 = ((j + 1 : ℤ) : ZMod (2 * m)) := by simp
  have hK (x : ℝ) : point (ripple m a (a ^ 2) fun _ : Fin 1 => fun _ => 1)
      (ripple m a 0 fun _ => fun _ => 0) ε 0 x = K 0 x := by
    obtain ⟨i, hi⟩ := h.isKnot
    simp [hi, Subsingleton.elim i 0]
  have h2 (x : SlicedChord 1 m) : (N x).start.1 = K 0 (x.startAt fun _ => 1).2 ∧
      (N x).finish.1 = K 0 (x.finishAt fun _ => 1).2 := by
    rw [← hK, ← hK, h.isNaming.start, h.isNaming.finish,
      Subsingleton.elim (SlicedChord.startAt _ x).1 0,
      Subsingleton.elim (SlicedChord.finishAt _ x).1 0]
    exact ⟨rfl, rfl⟩
  have key (u v l : ℤ) (x : ℝ) (hl : u + v + x = i + j + 2 + 2 * m * l) :
      τ.map (K 0 ((2 * (u : ZMod (2 * m)).val + x) * (Real.pi / (2 * m)))) =
        K 0 ((2 * (v : ZMod (2 * m)).val + x) * (Real.pi / (2 * m))) := by
    rw [periodic_eq (K.periodic 0) hm, periodic_eq (K.periodic 0) hm, hτ,
      ← (K.periodic 0).int_mul l]
    congr 1
    push_cast
    field_simp
    linear_combination -2 * hl
  have h3 {x y : SlicedChord 1 m}
      (h4 : τ.map (K 0 (x.startAt fun _ => 1).2) = K 0 (y.startAt fun _ => 1).2)
      (h5 : τ.map (K 0 (x.finishAt fun _ => 1).2) = K 0 (y.finishAt fun _ => 1).2) :
      τ.chord (N x) = N y := by
    refine chord_ext ?_ ?_
    · rw [(h2 y).1, ← h4, ← (h2 x).1]
      rfl
    · rw [(h2 y).2, ← h5, ← (h2 x).2]
      simp [ReebChord.finish, KnotIsometry.chord, reebFlow, KnotIsometry.lift_apply]
  refine ⟨τ, h3 ?_ ?_, h3 ?_ ?_⟩
  · exact key i j 0 2 (by push_cast; ring)
  · simp only [SlicedChord.finishAt, hopp]
    exact key (i + m) (j + m) 1 2 (by push_cast; ring)
  · simp only [SlicedChord.startAt, hsucc]
    exact key i (j + 1) 0 1 (by push_cast; ring)
  · simp only [SlicedChord.finishAt, hsucc, hopp]
    exact key (i + m) (j + 1 + m) 1 1 (by push_cast; ring)

/-- The strips between two chords have the same exponent of `λ`, so at `λ = -1` they count as many
up to sign. -/
private theorem exists_signMap_eq {ρ : Equiv.Perm (Fin 1)} {r z : Fin 1 → ℝ → ℝ}
    (h : Braid.IsConfLoop ρ r z) (hε : 0 < ε) (hK : IsKnot r z ε K) {J : Phase → Phase →L[ℝ] Phase}
    {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)} (hd : IsFramedDifferential K J d)
    (hJ : ∀ D : ConeDisc K J, D.arity ≠ 0 → D.RotatesBy 0) (x y : ReebChord K) :
    ∃ u : ℤˣ, signMap (-1) 1 (wordCoeff [y] (d x)) = u * wordTotal [y] (d x) := by
  obtain ⟨-, ν, hν, cap, path, hd⟩ := hd
  obtain ⟨a, b, hab⟩ := exists_turns_of_hasFramedWeight h hε hK hν path x [y]
  obtain ⟨k, D, s, e, hD, -, -, hx⟩ := hd x
  refine ⟨(-1) ^ ⌊-a / (2 * Real.pi)⌋, ?_⟩
  have key (i) (hi : List.ofFn (D i).negative = [y]) : e i 0 = ⌊-a / (2 * Real.pi)⌋ := by
    have h1 := (hJ (D i) fun h0 => by simpa [h0] using congrArg List.length hi).eq
      (hab (D i) (e i) (hD i).1.1 hi (hD i).2.2).1
    refine ((congrArg Int.floor ?_).trans (Int.floor_intCast (R := ℝ) _)).symm
    rw [div_eq_iff (by positivity)]
    linarith
  classical
  simp only [hx, map_sum, lineWord_eq_prod, map_smul, wordCoeff_prod,
    wordTotal_single_smul, eq_comm (a := [y]), Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h1
  · simp [signMap_single, key i h1, mul_comm]
  · simp

/-- **All strips of the round thin knot have the same number**, up to sign. -/
private theorem eventually_natAbs_eq (ha : 3 ≤ a) : ∀ᶠ m : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {K : SpaceKnot} {N : SlicedChord 1 m → ReebChord K},
      IsRingKnot m a ε (fun _ => 1) (fun _ => 0) N →
      ∀ {J : ℕ → Phase → Phase →L[ℝ] Phase}, StructureTendsto 3 J modelStructure →
      ∀ {d : ℕ → ReebChord K → FreeAlgebra Coefficient (ReebChord K)},
      (∀ l, IsFramedDifferential K (J l) (d l)) → ∀ᶠ l in atTop, ∀ s t : ZMod (2 * m),
        (wordTotal [N (.c s 0 0)] (d l (N (.e s 0 0)))).natAbs =
          (wordTotal [N (.c (t + 1) 0 0)] (d l (N (.e t 0 0)))).natAbs := by
  filter_upwards [IsRing.eventually_associated (C := 1) (by linarith), eventually_gt_atTop 0] with
    m hassoc hm
  filter_upwards [hassoc (isRing_one le_rfl) (isRing_one le_rfl)] with ε hassoc K N hN J hJ d hd
  have : NeZero (2 * m) := ⟨by omega⟩
  refine eventually_all.2 fun s => eventually_all.2 fun t => ?_
  obtain ⟨τ, h1, h2⟩ := hN.exists_chord_eq hm s t
  choose d' hd' h3 using fun l => (hd l).exists_carry τ
  have hJ' := hJ.carry τ
  rw [show τ.carry modelStructure = modelStructure from
    τ.carry_quadricStructure fun r => Real.smoothTransition (5 - r ^ 2)] at hJ'
  filter_upwards [hassoc hN hN hJ hJ' hd hd'] with l hl
  have h4 := (hl (.e t 0 0) [.c (t + 1) 0 0] le_rfl (by simp)).map total
  have h5 := h3 l (N (.e s 0 0)) [N (.c s 0 0)]
  rw [List.map_singleton, h1, h2] at h5
  rw [← h5]
  exact (Int.natAbs_eq_iff_associated.2 h4).symm

/-- There is an unknot with a differential. -/
private theorem exists_unknot : ∃ (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
    (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)),
      K.IsotopicB Knot.unknot ∧ IsFramedDifferential K J d := by
  obtain ⟨m, hm, h⟩ := ((eventually_gt_atTop 0).and (eventually_isSliced_of_isRing
    (C := 1) (a := 3) (by norm_num))).exists
  obtain ⟨ε, ⟨K, N, p, hK, hp, hl, hR, hR'⟩, hε⟩ :=
    ((eventually_exists_isRingKnot hm (h (isRing_one le_rfl))).and self_mem_nhdsWithin).exists
  obtain ⟨J, -, hJ⟩ := exists_isRegularStructure (ι := Unit) (fun _ => hp) (fun _ => hl)
    fun _ => ⟨fun s => (hR s).trans (by norm_num), hR'.trans (by norm_num)⟩
  obtain ⟨d, hd⟩ := (hJ 0 ()).1.exists_isFramedDifferential
  exact ⟨K, _, d, hK.isKnot.isotopicB_unknot (h (isRing_one le_rfl)).toIsConfLoop hε, hd⟩

/-- **Each strip of the round thin knot is counted once**, up to sign, if the half turns cancel at
`λ = -1`. -/
theorem eventually_isUnit_strip (ha : 3 ≤ a) : ∀ᶠ m : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {K : SpaceKnot} {N : SlicedChord 1 m → ReebChord K},
      IsRingKnot m a ε (fun _ => 1) (fun _ => 0) N →
      ∀ {J : ℕ → Phase → Phase →L[ℝ] Phase}, StructureTendsto 3 J modelStructure →
      ∀ {d : ℕ → ReebChord K → FreeAlgebra Coefficient (ReebChord K)},
      (∀ l, IsFramedDifferential K (J l) (d l)) →
      (∀ᶠ l in atTop, ∀ s, signMap (-1) 1 (wordCoeff [] (d l (N (.c s 0 0)))) = 0) →
      ∀ᶠ l in atTop, ∀ (s : ZMod (2 * m)) (v : Bool),
        IsUnit (wordTotal [N (.c (if v then s + 1 else s) 0 0)] (d l (N (.e s 0 0)))) := by
  obtain ⟨K₀, J₀, d₀, hK₀, hd₀⟩ := exists_unknot
  filter_upwards [eventually_natAbs_eq ha, eventually_isSliced_of_isRing (C := 1) (by linarith),
    eventually_gt_atTop (Nat.card {y : ReebChord K₀ // y.degree = 1})] with m hnat hsl hm
  have hm0 : 0 < m := by omega
  obtain ⟨C, -, hC⟩ := (hsl (isRing_one le_rfl)).exists_isTame hm0
  filter_upwards [self_mem_nhdsWithin, hnat, IsTame.eventually_words hm0 C,
    IsTame.eventually_turns hm0 C] with ε (hε : 0 < ε) hnat hwords hturns K N hN J hJ d hd hZ
  filter_upwards [hnat hN hJ hd,
    hJ.eventually_hasBuilding_of_wordCoeff isAdmissible_modelStructure hd,
    hturns hC K hN.isKnot J hJ fun n => (hd n).1, hZ] with l h1 h2 h3 h4 s v
  have : NeZero (2 * m) := ⟨by omega⟩
  by_contra hunit
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd fun h => hunit (Int.isUnit_iff_natAbs_eq.2 h)
  have : Fact p.Prime := ⟨hp⟩
  have hall (t : ZMod (2 * m)) (u : Bool) : ((wordTotal
      [N (.c (if u then t + 1 else t) 0 0)] (d l (N (.e t 0 0))) : ℤ) : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    convert hdvd using 1
    cases u <;> cases v
    exacts [(h1 t 0).trans (h1 s 0).symm, h1 t s, (h1 s t).symm, (h1 0 t).symm.trans (h1 0 s)]
  let := ((Int.castRingHom (ZMod p)).comp (signMap (-1) 1).toRingHom).toAlgebra
  have := hd₀.1.transverse.1.hasMorseChords.finite_reebChord
  have := (hd l).1.transverse.1.hasMorseChords.finite_reebChord
  have key := Windows.card_le_of_wordCoeff (S := ZMod p) (C := range fun s => N (.c s 0 0))
    (isStableTameIsomorphic_of_relations ((hN.isKnot.isotopicB_unknot
      (hsl (isRing_one le_rfl)).toIsConfLoop hε).trans hK₀.symm) (hd l) hd₀) ?_ ?_ ?_
  · have hinj : Function.Injective fun s => N (.c s 0 0) := fun s t h =>
      (SlicedChord.c.inj (hN.isNaming.bijective.1 h)).1
    have hempty : IsEmpty {x : ReebChord K // x.degree = 0} := by
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      obtain ⟨x, rfl⟩ := hN.isNaming.bijective.2 x
      rw [hN.isNaming.degree] at hx
      obtain ⟨s, rfl | rfl⟩ := eq_c_or_eq_e x <;> cases hx
    rw [Nat.card_range_of_injective hinj, Nat.card_zmod,
      Nat.card_of_isEmpty (α := {x : ReebChord K // x.degree = 0})] at key
    omega
  · rintro _ ⟨t, rfl⟩
    exact hN.isNaming.degree _
  · intro x
    by_cases h0 : wordCoeff [] (d l x) = 0
    · rw [h0, map_zero]
    obtain ⟨x, rfl⟩ := hN.isNaming.bijective.2 x
    have h5 := (h2 _ _ h0).2
    rw [hN.isNaming.degree] at h5
    obtain ⟨t, rfl | rfl⟩ := eq_c_or_eq_e x
    · exact (congrArg (Int.cast : ℤ → ZMod p) (h4 t)).trans Int.cast_zero
    · cases h5
  · rintro x _ ⟨t, rfl⟩
    by_cases h0 : wordCoeff [N (.c t 0 0)] (d l x) = 0
    · rw [h0, map_zero]
    obtain ⟨x, rfl⟩ := hN.isNaming.bijective.2 x
    obtain ⟨u, hu⟩ := exists_signMap_eq (hsl (isRing_one le_rfl)).toIsConfLoop hε hN.isKnot (hd l)
      (fun D => (h3 D).2) (N x) (N (.c t 0 0))
    refine (congrArg (Int.cast : ℤ → ZMod p) hu).trans ?_
    rw [Int.cast_mul]
    refine mul_eq_zero_of_right _ ?_
    obtain ⟨h5, h6⟩ := h2 _ _ h0
    obtain h7 | h7 | ⟨s', rfl, h7 | h7⟩ := hwords hC K hN.isKnot _ N hN.isNaming x [.c t 0 0] h5
    · cases h7
      simp at h6
    · cases h7
    · cases h7
      exact hall _ false
    · cases h7
      exact hall _ true

end KnotContact.Thin

end
