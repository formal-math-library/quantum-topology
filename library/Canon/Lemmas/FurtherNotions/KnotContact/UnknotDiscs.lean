/-
The signs of the discs over an unknot.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.Rescale
import Canon.Lemmas.NgDGA.UnknotHomology
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.UnknotRing
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RoundStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RoundTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RingStrips

/-!
# The discs over an unknot

A thin unknot has chords of the degrees one and two.  At each chord of degree one there are four
different discs without negative punctures, and for suitable capping operators they have the sign
`1`.  From each chord of degree two there are then strips of both signs.

## Main results

* `KnotContact.UnknotDiscs.exists_wordTotal_ne_zero`: some chord of an unknot has discs without
  negative punctures whose signs do not add up to zero.
* `KnotContact.UnknotDiscs.exists_signs`: the signs of the discs over a thin unknot.
-/

open ComplementaryLemmas (lineWord lineWord_eq_prod)
open Filter Set Topology

noncomputable section

namespace KnotContact.UnknotDiscs

open ContactCurves.ConormalDGA Thin NgDGA Windows

section Sums

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- If the total of a word is not zero, then some disc with this word has the sign of the total. -/
theorem exists_disc {ν : ℝ → Space} {hν : IsSeifertNormal K ν} {path : ∀ c, FramedPath K ν c}
    {cap : ∀ c : ReebChord K, FramedCapping J c} {counted : ConeDisc K J → Prop}
    {x : FreeAlgebra Coefficient (ReebChord K)}
    (hx : IsSumOverClasses counted ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hν path m) lineWord x)
    {w : List (ReebChord K)} {σ : ℤˣ} (h : 0 < (σ : ℤ) * wordTotal w x) :
    ∃ D : ConeDisc K J, counted D ∧ List.ofFn D.negative = w ∧ D.HasFramedSign cap σ ∧
      ∃ m, D.HasFramedWeight hν path m := by
  classical
  obtain ⟨n, D, s, m, hD, -, -, rfl⟩ := hx
  by_contra! hno
  refine h.not_ge ?_
  simp only [map_sum, lineWord_eq_prod, wordTotal_single_smul, Finset.mul_sum]
  refine Finset.sum_nonpos fun i _ => ?_
  split_ifs with hw
  · have hs : s i ≠ σ := fun h1 => hno (D i) (hD i).1 hw.symm (h1 ▸ (hD i).2.1) (m i) (hD i).2.2
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or (s i) with h1 | h1 <;> simp_all
  · simp

/-- The map that sends all chords to zero reads the total of the empty word. -/
private theorem total_lift_zero {X : Type*} (p : FreeAlgebra Coefficient X) :
    total (FreeAlgebra.lift Coefficient (fun _ : X => (0 : Coefficient)) p) = wordTotal [] p := by
  classical
  have h : (FreeAlgebra.lift Coefficient fun _ : X => (0 : Coefficient)).toLinearMap =
      wordCoeff [] := (FreeAlgebra.basisFreeMonoid Coefficient X).ext fun w => by
    have h1 := wordCoeff_prod [] w.toList
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, h1, AlgHom.toLinearMap_apply,
      map_list_prod]
    cases w using FreeMonoid.casesOn <;> simp
  rw [wordTotal_eq_total, ← h]
  rfl

/-- The totals of the differentials of an unknot are not all zero. -/
theorem exists_wordTotal_ne_zero {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}
    (hK : K.IsotopicB Knot.unknot) (hd : IsFramedDifferential K J d) :
    ∃ c, wordTotal [] (d c) ≠ 0 := by
  by_contra! h
  let := total.toRingHom.toAlgebra
  let g : FreeAlgebra Coefficient (ReebChord K) →ₐ[Coefficient] ℤ :=
    (Algebra.ofId Coefficient ℤ).comp (FreeAlgebra.lift Coefficient fun _ => 0)
  have h1 : IsAugmentation ReebChord.degree d g :=
    ⟨fun x _ => by simp [g], fun x => (total_lift_zero _).trans (h x)⟩
  obtain ⟨g', hg'⟩ := h1.exists hd.isSemifree (isSemifree_unknot _ _ _ _)
    (isStableTameIsomorphic_unknot hK hd)
  have h2 := hg'.map_d (.c 0 0)
  rw [differentialGen_unknot_c, AlgHom.commutes] at h2
  have h3 (i : Fin 3) : algebraMap Coefficient ℤ (coefficientUnit i) = 1 := by
    simp [coefficientUnit, RingHom.algebraMap_toAlgebra, total]
  simp [h3] at h2

end Sums

/-- A thin unknot with the names `N` of its chords, a differential `d`, and the parts of `d` from
the half turns in each direction: the totals of the discs without negative punctures and of the
strips, the relation between them, and the exponents of the half turns. -/
theorem exists_round : ∃ (m : ℕ) (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
    (N : SlicedChord 1 m → ReebChord K) (ν : ℝ → Space) (hν : IsSeifertNormal K ν)
    (cap : ∀ c : ReebChord K, FramedCapping J c) (path : ∀ c, FramedPath K ν c)
    (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K))
    (part : ReebChord K → ℤˣ → ℤˣ → FreeAlgebra Coefficient (ReebChord K)),
    0 < m ∧ K.IsotopicB Knot.unknot ∧ IsStandardRegular K J ∧ N.Bijective ∧
    (∀ x, (N x).degree = x.degree) ∧
    (∀ c, IsSumOverClasses (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid)
      ConeDisc.IsSame (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hν path m)
      lineWord (d c)) ∧
    (∀ c σ δ, IsSumOverClasses
      (fun D : ConeDisc K J => (D.positive = c ∧ D.IsRigid) ∧ D.IsHalfTurn σ δ)
      ConeDisc.IsSame (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hν path m)
      lineWord (part c σ δ)) ∧
    (∀ s, ∃ k : ℤ, wordTotal [] (d (N (.c s 0 0))) = 4 * k ∧
      ∀ σ δ, wordTotal [] (part (N (.c s 0 0)) σ δ) = k) ∧
    (∀ s (v : Bool), IsUnit (wordTotal [N (.c (if v then s + 1 else s) 0 0)] (d (N (.e s 0 0))))) ∧
    (∀ s, wordTotal [N (.c s 0 0)] (d (N (.e s 0 0))) * wordTotal [] (d (N (.c s 0 0))) +
      wordTotal [N (.c (s + 1) 0 0)] (d (N (.e s 0 0))) *
        wordTotal [] (d (N (.c (s + 1) 0 0))) = 0) ∧
    ∀ c, ∃ a b : ℤ, ∀ (D : ConeDisc K J) (m : Fin 3 → ℤ) (σ δ : ℤˣ), D.positive = c →
      D.arity = 0 → D.HasFramedWeight hν path m → D.IsHalfTurn σ δ →
        m 0 = a - (if σ = 1 then 0 else 1) ∧ m 1 = b + if δ = 1 then 0 else 1 := by
  obtain ⟨m, hm, hsl, hzero, hunit, hstrips, hhalf⟩ := ((eventually_gt_atTop 0).and <|
    (eventually_isSliced_of_isRing (C := 1) (a := 3) (by norm_num)).and <|
    (eventually_signMap_eq_zero (a := 3) (by norm_num)).and <|
    (eventually_isUnit_strip (a := 3) le_rfl).and <|
    (IsRing.eventually_strips (C := 1) (a := 3) (by norm_num)).and <|
    IsRing.eventually_halfTurn (C := 1) (a := 3) (by norm_num)).exists
  have hring : IsRing 1 (fun _ => 1) fun _ => 0 := isRing_one le_rfl
  obtain ⟨ε, ⟨K, N, p, hN, hp, hl, hR, hR'⟩, hε, hzero, hunit, hstrips, hhalf⟩ :=
    ((eventually_exists_isRingKnot hm (hsl hring)).and <| eventually_mem_nhdsWithin.and <|
      hzero.and <| hunit.and <| (hstrips hring).and (hhalf hring)).exists
  obtain ⟨J, hJ, hreg⟩ := exists_isRegularStructure (ι := Unit) (fun _ => hp) (fun _ => hl)
    fun _ => ⟨fun s => (hR s).trans (by norm_num), hR'.trans (by norm_num)⟩
  choose d hd using fun l => (hreg l ()).1.exists_isFramedDifferential
  replace hzero := hzero hN hJ hd
  obtain ⟨l, hzero, hunit, hstrips, hhalf⟩ := (hzero.and <|
    (hunit hN hJ hd (hzero.mono fun l hl s => hl s _ _ (.inl rfl))).and <|
    (hstrips hN hJ hd).and (hhalf hN hJ fun l => (hreg l ()).1)).exists
  obtain ⟨-, ν, hν, cap, path, h⟩ := hd l
  have hpart (c) (σ δ : ℤˣ) := (h c).exists_add (fun E => E.IsHalfTurn σ δ) fun E E' h =>
    ⟨.of_isSame h, .of_isSame (isSame_symm h)⟩
  choose part _ _ hpart _ using hpart
  refine ⟨m, K, J l, N, ν, hν, cap, path, d l, part, hm,
    hN.isKnot.isotopicB_unknot (hsl hring).toIsConfLoop hε, (hreg l ()).1, hN.isNaming.bijective,
    hN.isNaming.degree, h, hpart,
    fun s => hhalf hν path cap s _ _ (h _) (hpart _) (hzero s), hunit, hstrips, fun c => ?_⟩
  obtain ⟨a, b, hab⟩ := exists_exponents (hsl hring).toIsConfLoop hε hN.isKnot hν path c
  exact ⟨a, b, fun D => hab D⟩

/-- **The signs of the discs over a thin unknot.** -/
theorem exists_signs : ∃ (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
    (cap : ∀ c : ReebChord K, FramedCapping J c),
    K.IsotopicB Knot.unknot ∧ IsStandardRegular K J ∧
    (∃ c e : ReebChord K, c.degree = 1 ∧ e.degree = 2) ∧
    (∀ c : ReebChord K, c.degree = 1 → ∃ D : Fin 4 → ConeDisc K J,
      (Pairwise fun i j => ¬ (D i).IsSame (D j)) ∧
      ∀ i, (D i).positive = c ∧ (D i).arity = 0 ∧ (D i).HasFramedSign cap 1) ∧
    ∀ e : ReebChord K, e.degree = 2 → ∀ δ : ℤˣ, ∃ E : ConeDisc K J,
      E.positive = e ∧ E.arity = 1 ∧ E.HasFramedSign cap δ := by
  obtain ⟨m, K, J, N, ν, hν, cap, path, d, part, hm, hK, hJ, hN, hdeg, hd, hpart, hk, hunit,
    hstrip, hexp⟩ := exists_round
  have : NeZero (2 * m) := ⟨by omega⟩
  have hname (c : ReebChord K) : ∃ s, c = N (.c s 0 0) ∨ c = N (.e s 0 0) := by
    obtain ⟨⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩, rfl⟩ := hN.2 c
    · exact absurd (Subsingleton.elim _ _) p.2
    · exact absurd (Subsingleton.elim _ _) p.2
    · exact ⟨s, .inl (by congr!)⟩
    · exact ⟨s, .inr (by congr!)⟩
  choose k hk hk' using hk
  choose y hy using hunit
  have hsign (k : ℤ) (hk : k ≠ 0) : ∃ σ : ℤˣ, 0 < (σ : ℤ) * k := by
    rcases hk.lt_or_gt with h | h
    · exact ⟨-1, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  -- the two strips of a chord of degree two cancel
  have hrel (s) : (y s false : ℤ) * k s + y s true * k (s + 1) = 0 := by
    have h1 := hstrip s
    have h2 := hy s false
    have h3 := hy s true
    simp only [Bool.false_eq_true, if_true, if_false] at h2 h3
    rw [← h2, ← h3, hk, hk] at h1
    linarith
  have hstep (s) (h : k s ≠ 0) : k (s + 1) ≠ 0 := fun h1 => by
    have h2 := hrel s
    rw [h1, mul_zero, add_zero] at h2
    exact h ((mul_eq_zero.1 h2).resolve_left (Units.ne_zero _))
  have hk0 (s) : k s ≠ 0 := by
    obtain ⟨c, hc⟩ := exists_wordTotal_ne_zero hK ⟨hJ, ν, hν, cap, path, hd⟩
    obtain ⟨σ, hσ⟩ := hsign _ hc
    obtain ⟨D, ⟨rfl, h1⟩, h2, -⟩ := exists_disc (hd c) hσ
    have : IsEmpty (Fin D.arity) := by
      rw [List.ofFn_eq_nil_iff.1 h2]
      infer_instance
    rw [ConeDisc.IsRigid, Fintype.sum_empty, zero_add] at h1
    obtain ⟨s₀, h3 | h3⟩ := hname D.positive
    · rw [h3, hk] at hc
      obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (s - s₀)
      rw [← add_sub_cancel s₀ s, ← hn]
      clear hn
      induction n with
      | zero => simpa using right_ne_zero_of_mul hc
      | succ n ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact hstep _ ih
    · rw [h3, hdeg] at h1
      cases h1
  -- capping operators for which the half turns have the sign `1`
  choose u hu using fun s => hsign (k s) (hk0 s)
  have hinj : Function.Injective fun s => N (.c s 0 0) := fun s t h =>
    (SlicedChord.c.inj (hN.1 h)).1
  obtain ⟨t, ht⟩ : ∃ t : ReebChord K → ℤˣ, ∀ s, t (N (.c s 0 0)) = u s :=
    ⟨Function.extend (fun s => N (.c s 0 0)) u 1, fun s => hinj.extend_apply _ _ _⟩
  obtain ⟨cap', hcap⟩ := exists_hasFramedSign_mul cap t
  refine ⟨K, J, cap', hK, hJ, ⟨N (.c 0 0 0), N (.e 0 0 0), hdeg _, hdeg _⟩, fun c hc => ?_,
    fun e he δ => ?_⟩
  · obtain ⟨s, rfl | rfl⟩ := hname c
    swap
    · rw [hdeg] at hc
      cases hc
    have key (p : ℤˣ × ℤˣ) : ∃ D : ConeDisc K J, D.positive = N (.c s 0 0) ∧ D.arity = 0 ∧
        D.HasFramedSign cap' 1 ∧ D.IsHalfTurn p.1 p.2 ∧ ∃ m, D.HasFramedWeight hν path m := by
      obtain ⟨D, ⟨⟨h1, -⟩, h2⟩, h3, h4, h5⟩ := exists_disc (hpart (N (.c s 0 0)) p.1 p.2)
        (σ := u s) (by rw [hk']; exact hu s)
      have h6 := hcap D _ h4
      rw [List.ofFn_eq_nil_iff] at h3
      have : IsEmpty (Fin D.arity) := by
        rw [h3]
        infer_instance
      rw [h1, ht, Fintype.prod_empty, mul_one, Int.units_mul_self] at h6
      exact ⟨D, h1, h3, h6, h2, h5⟩
    choose D h1 h2 h3 h4 m h5 using key
    obtain ⟨a, b, hab⟩ := hexp (N (.c s 0 0))
    obtain ⟨f⟩ := Fintype.card_eq.1 (show Fintype.card (Fin 4) = Fintype.card (ℤˣ × ℤˣ) by simp)
    refine ⟨D ∘ f, fun i j hij h => hij (f.injective ?_), fun i => ⟨h1 _, h2 _, h3 _⟩⟩
    have h6 := hab _ _ _ _ (h1 _) (h2 _) (h5 _) (h4 (f j))
    have h7 := hab _ _ _ _ (h1 _) (h2 _) (h5 _) ((h4 (f i)).of_isSame h)
    have hσ : ∀ σ δ : ℤˣ, ((if σ = 1 then 0 else 1 : ℤ) = if δ = 1 then 0 else 1) → σ = δ := by
      decide
    exact Prod.ext (hσ _ _ (by linarith)) (hσ _ _ (by linarith))
  · obtain ⟨s, rfl | rfl⟩ := hname e
    · rw [hdeg] at he
      cases he
    have key (v : Bool) : ∃ E : ConeDisc K J, E.positive = N (.e s 0 0) ∧ E.arity = 1 ∧
        E.HasFramedSign cap' (t (N (.e s 0 0)) * (y s v * u (if v then s + 1 else s))) := by
      obtain ⟨E, ⟨h1, -⟩, h2, h3, -⟩ := exists_disc (hd (N (.e s 0 0)))
        (w := [N (.c (if v then s + 1 else s) 0 0)]) (σ := y s v)
        (by rw [← hy]; exact mul_self_pos.2 (Units.ne_zero _))
      refine ⟨E, h1, by simpa using congrArg List.length h2, ?_⟩
      have h4 := congrArg (fun l => (l.map t).prod) h2
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ht] at h4
      have h5 := hcap E _ h3
      rwa [h1, h4, mul_comm (y s v), mul_assoc] at h5
    have hopp : y s true * u (s + 1) = -(y s false * u s) := by
      have h1 := hrel s
      have h2 := hu s
      have h3 := hu (s + 1)
      rcases Int.units_eq_one_or (y s true) with h4 | h4 <;>
        rcases Int.units_eq_one_or (y s false) with h5 | h5 <;>
        rcases Int.units_eq_one_or (u s) with h6 | h6 <;>
        rcases Int.units_eq_one_or (u (s + 1)) with h7 | h7 <;>
        rw [h4, h5] at h1 <;> rw [h6] at h2 <;> rw [h7] at h3 <;> rw [h4, h5, h6, h7] <;>
        first | rfl | (exfalso; push_cast at h1 h2 h3; omega)
    have h1 := key true
    have h2 := key false
    simp only [if_true, Bool.false_eq_true, if_false, hopp, mul_neg] at h1 h2
    rcases eq_or_ne (t (N (.e s 0 0)) * (y s false * u s)) δ with h3 | h3
    · rwa [h3] at h2
    · rwa [Int.units_ne_iff_eq_neg.1 h3, neg_neg] at h1

end KnotContact.UnknotDiscs

end
