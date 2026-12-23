import Canon.Lemmas.KhovanovRozansky.KinkMove

/-!
# The first Reidemeister move has one isomorphism up to a factor

A degree-preserving endomorphism of the arc inside is a number, and the inclusion of that arc in
the crossing of a kink is invertible up to homotopy.  So every homotopy equivalence inside the disc
of the move that makes the kink is, up to homotopy, a nonzero multiple of that inclusion.

## Main results

* `KhovanovRozansky.KinkMove.exists_smul_moveMap`: such an equivalence has parity `1` and differs
  from a nonzero rational multiple of the map of the move by a null homotopic map.
-/

noncomputable section

namespace KhovanovRozansky.KinkMove

open MatrixFactorization

variable {n : ℕ}

/-- A polynomial of degree at most `0` is a constant. -/
theorem eq_C_of_hasDegree {ι : Type} {q : MvPolynomial ι ℚ} {k : ℤ} (h : HasDegree q k)
    (hk : k ≤ 0) : q = MvPolynomial.C (MvPolynomial.constantCoeff q) := by
  classical
  ext d
  rw [MvPolynomial.coeff_C, MvPolynomial.constantCoeff_eq]
  split_ifs with hd
  · rw [hd]
  · by_contra hne
    have hw := h hne
    rw [Finsupp.weight_apply] at hw
    refine hd (Finsupp.ext fun i => ?_).symm
    by_contra hi
    have hmem : i ∈ d.support := Finsupp.mem_support_iff.2 hi
    have h2 : d i • (2 : ℤ) ≤ d.sum fun _ c => c • (2 : ℤ) :=
      Finset.single_le_sum (f := fun j => d j • (2 : ℤ)) (fun j _ => nsmul_nonneg (by norm_num) _)
        hmem
    rw [hw, nsmul_eq_mul] at h2
    have h3 : d i ≠ 0 := hi
    omega

/-- What linearity over the outside says of a map from the circle to the kink. -/
theorem outside_circle_kink {p : ZMod 2} {h : ℤ}
    {g : circleMarks.Chain n →ₗ[ℚ] kinkMarks.Chain n} (hg : matching.IsOutsideLinear n p h g) :
    (∀ r v, g ((MvPolynomial.X (circleMark r) : MvPolynomial circleMarks.MarkVar ℚ) • v) =
      (MvPolynomial.X (outerMark r) : MvPolynomial kinkMarks.MarkVar ℚ) • g v) ∧
    ∀ (a b : Fin 2) v, g (circleMarks.replaceGen n (.inr (.inl (circleArc 0))) a b v) =
      paritySign (p * (((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2))) •
        kinkMarks.replaceGen n (.inr (.inl kinkArc)) a b (g v) := by
  obtain ⟨h₁, h₂⟩ := hg
  refine ⟨fun r v => h₁ (circleMark r) (outerMark r)
    (congrArg (fun i => some (outerMark i)) (circleMarkNumber_eq r)) v, fun a b v => ?_⟩
  have hpos : (Sum.inr (Sum.inl kinkArc) : kinkMarks.Position) ∈
      positions (.inr (.inl (circleArc 0))) := PEquiv.single_apply _ _
  refine (h₂ _ _ hpos rfl a b v).trans (congrArg (fun z : ℤ => z • _) ?_)
  change _ * ((h * (0 - 0)).negOnePow : ℤ) = _
  rw [sub_zero, mul_zero, Int.negOnePow_zero, Units.val_one, mul_one]
  rfl

/-- What linearity over the outside says of a map from the kink to the circle. -/
theorem outside_kink_circle {p : ZMod 2} {h : ℤ}
    {g : kinkMarks.Chain n →ₗ[ℚ] circleMarks.Chain n}
    (hg : matching.symm.IsOutsideLinear n p h g) :
    (∀ r v, g ((MvPolynomial.X (outerMark r) : MvPolynomial kinkMarks.MarkVar ℚ) • v) =
      (MvPolynomial.X (circleMark r) : MvPolynomial circleMarks.MarkVar ℚ) • g v) ∧
    ∀ (a b : Fin 2) v, g (kinkMarks.replaceGen n (.inr (.inl kinkArc)) a b v) =
      paritySign (p * (((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2))) •
        circleMarks.replaceGen n (.inr (.inl (circleArc 0))) a b (g v) := by
  obtain ⟨h₁, h₂⟩ := hg
  refine ⟨fun r v => h₁ (outerMark r) (circleMark r) (marks.mem_iff_mem.2
    (congrArg (fun i => some (outerMark i)) (circleMarkNumber_eq r))) v, fun a b v => ?_⟩
  have hpos : (Sum.inr (Sum.inl (circleArc 0)) : circleMarks.Position) ∈
      positions.symm (.inr (.inl kinkArc)) :=
    positions.mem_iff_mem.2 (PEquiv.single_apply _ _)
  refine (h₂ _ _ hpos rfl a b v).trans (congrArg (fun z : ℤ => z • _) ?_)
  change _ * ((h * (0 - 0)).negOnePow : ℤ) = _
  rw [sub_zero, mul_zero, Int.negOnePow_zero, Units.val_one, mul_one]
  rfl

/-- A map of the chains of the circle that commutes with both variables is linear over their
polynomial ring. -/
theorem map_circle_smul {M : circleMarks.Chain n →ₗ[ℚ] circleMarks.Chain n}
    (hM : ∀ r v, M ((MvPolynomial.X (circleMark r) : MvPolynomial circleMarks.MarkVar ℚ) • v) =
      (MvPolynomial.X (circleMark r) : MvPolynomial circleMarks.MarkVar ℚ) • M v)
    (q : MvPolynomial circleMarks.MarkVar ℚ) (v : circleMarks.Chain n) : M (q • v) = q • M v := by
  induction q using MvPolynomial.induction_on generalizing v with
  | C r => rw [← MvPolynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul, map_smul]
  | add q q' hq hq' => rw [add_smul, add_smul, map_add, hq, hq']
  | mul_X q x hq =>
    obtain ⟨r, rfl⟩ := circle_mark x
    rw [mul_smul, mul_smul, hq, hM]

/-- The coordinates of a basis element. -/
theorem circleCoord_single (a x e y : Fin 2) :
    circleCoord n e (Finsupp.single (circleIndex n a x) 1) y =
      if e = a ∧ y = x then 1 else 0 := by
  classical
  rw [circleCoord_apply, Finsupp.single_apply]
  have h : circleIndex n a x = circleIndex n e y ↔ e = a ∧ y = x := by
    rw [← (circleIndexEquiv n).injective.eq_iff]
    exact Prod.ext_iff.trans ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  by_cases he : e = a ∧ y = x
  · rw [if_pos he, if_pos (h.2 he), map_one]
  · rw [if_neg he, if_neg (mt h.1 he), map_zero]

/-- A basis element is made from the one with `1` in the arc outside by an exchange there. -/
theorem replaceGen_single_zero (a b x : Fin 2) :
    circleMarks.replaceGen n (.inr (.inl (circleArc 0))) a b
        (Finsupp.single (circleIndex n 0 x) 1) =
      if a = 0 then Finsupp.single (circleIndex n b x) 1 else 0 := by
  refine circle_ext n fun e => funext fun y => ?_
  rw [circleCoord_replaceGen]
  split_ifs <;> simp_all [circleCoord_single]

/-- An endomorphism of the circle over the outside that vanishes at the two basis elements with
`1` in the arc outside is zero. -/
theorem eq_zero_of_single {s : ℤ → ℤ} {T : circleMarks.Chain n →ₗ[ℚ] circleMarks.Chain n}
    (hX : ∀ r v, T ((MvPolynomial.X (circleMark r) : MvPolynomial circleMarks.MarkVar ℚ) • v) =
      (MvPolynomial.X (circleMark r) : MvPolynomial circleMarks.MarkVar ℚ) • T v)
    (hR : ∀ (b : Fin 2) v, T (circleMarks.replaceGen n (.inr (.inl (circleArc 0))) 0 b v) =
      s (b : ℕ) • circleMarks.replaceGen n (.inr (.inl (circleArc 0))) 0 b (T v))
    (h₀ : ∀ x, T (Finsupp.single (circleIndex n 0 x) 1) = 0) (v : circleMarks.Chain n) :
    T v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, hv, hw, add_zero]
  | single γ q =>
    obtain ⟨⟨e, x⟩, rfl⟩ := (circleIndexEquiv n).symm.surjective γ
    have := hR e (Finsupp.single (circleIndex n 0 x) 1)
    rw [replaceGen_single_zero, if_pos rfl, h₀, map_zero, smul_zero] at this
    show T (Finsupp.single (circleIndex n e x) q) = 0
    rw [← mul_one q, ← smul_eq_mul, ← Finsupp.smul_single, map_circle_smul hX, this, smul_zero]

/-- The part without the odd generator outside of the image under an endomorphism of the circle
over the outside, by the images of the two basis elements without it. -/
theorem circleCoord_map {s : Fin 2 → ℤ} {T : circleMarks.Chain n →ₗ[ℚ] circleMarks.Chain n}
    (hX : ∀ r v, T ((MvPolynomial.X (circleMark r) : MvPolynomial circleMarks.MarkVar ℚ) • v) =
      (MvPolynomial.X (circleMark r) : MvPolynomial circleMarks.MarkVar ℚ) • T v)
    (hR : ∀ (b : Fin 2) v, T (circleMarks.replaceGen n (.inr (.inl (circleArc 0))) 0 b v) =
      s b • circleMarks.replaceGen n (.inr (.inl (circleArc 0))) 0 b (T v))
    (v : circleMarks.Chain n) :
    circleCoord n 0 (T v) = ∑ y, circleCoord n 0 v y •
      circleCoord n 0 (T (Finsupp.single (circleIndex n 0 y) 1)) := by
  have hsmul : ∀ q e (u : circleMarks.Chain n),
      circleCoord n e (q • u) = circleRing q • circleCoord n e u := fun q e u => funext fun y => by
    simp [circleCoord_apply]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    simp only [map_add, hv, hw, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | single γ q =>
    obtain ⟨⟨e, x⟩, rfl⟩ := (circleIndexEquiv n).symm.surjective γ
    show circleCoord n 0 (T (Finsupp.single (circleIndex n e x) q)) =
      ∑ y, circleCoord n 0 (Finsupp.single (circleIndex n e x) q) y • _
    rw [← mul_one q, ← smul_eq_mul, ← Finsupp.smul_single, map_circle_smul hX, hsmul, hsmul]
    have h := congrArg (circleCoord n 0) (hR e (Finsupp.single (circleIndex n 0 x) 1))
    rw [replaceGen_single_zero, if_pos rfl, map_zsmul, circleCoord_replaceGen] at h
    by_cases he : e = 0
    · subst he
      rw [Finset.sum_eq_single x]
      · simp [circleCoord_single]
      · intro y _ hy; simp [circleCoord_single, hy]
      · simp
    · rw [h, if_neg (Ne.symm he), smul_zero, smul_zero, Finset.sum_eq_zero]
      intro y _
      simp [circleCoord_single, Ne.symm he]

/-- The difference of the two boundary variables is not zero. -/
theorem X_sub_X_ne_zero : (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
  sub_ne_zero.2 fun h => absurd (MvPolynomial.X_injective h) (by decide)

/-- A degree-preserving endomorphism of the circle over the outside is a number; an odd one is
zero. -/
theorem exists_eq_smul (hn : 0 < n) {p : ZMod 2}
    {T : circleMarks.Chain n →ₗ[ℚ] circleMarks.Chain n}
    (hX : ∀ r v, T ((MvPolynomial.X (circleMark r) : MvPolynomial circleMarks.MarkVar ℚ) • v) =
      (MvPolynomial.X (circleMark r) : MvPolynomial circleMarks.MarkVar ℚ) • T v)
    (hR : ∀ (a b : Fin 2) v, T (circleMarks.replaceGen n (.inr (.inl (circleArc 0))) a b v) =
      paritySign (p * (((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2))) •
        circleMarks.replaceGen n (.inr (.inl (circleArc 0))) a b (T v))
    (hdeg : ∀ ε i j v, circleMarks.HasTridegree n ε i j v →
      circleMarks.HasTridegree n (ε + p) i j (T v))
    (hd : ∀ v, circleMarks.factorDifferential n (T v) =
      paritySign p • T (circleMarks.factorDifferential n v)) :
    ∃ c : ℚ, (∀ v, T v = c • v) ∧ (p ≠ 0 → c = 0) := by
  classical
  set w : Fin 2 → circleMarks.Chain n := fun x => Finsupp.single (circleIndex n 0 x) 1 with hwdef
  set E : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℚ :=
    fun x => circleCoord n 0 (T (w x)) with hEdef
  have h1 : ∀ x, circleCoord n 1 (T (w x)) = 0 := fun x => by
    have h := congrArg (circleCoord n 1) (hR 0 0 (w x))
    rw [replaceGen_single_zero, if_pos rfl, map_zsmul, circleCoord_replaceGen,
      if_neg (by decide), smul_zero] at h
    exact h
  have hbase : ∀ x : Fin 2, circleMarks.HasTridegree n ((x : ℕ) : ZMod 2) 0
      (((x : ℕ) : ℤ) * (1 - n)) (w x) := fun x => by
    refine (circle_hasTridegree_iff n _ _ _ _).2 fun e y => ?_
    rw [circleCoord_single]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ => ⟨zero_add _, rfl⟩, HasDegree.one.congr (by simp)⟩
    · exact ⟨fun h => absurd rfl h, HasDegree.zero _⟩
  have hE : ∀ x y, (E x y ≠ 0 → ((y : ℕ) : ZMod 2) = ((x : ℕ) : ZMod 2) + p) ∧
      HasDegree (E x y) ((((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)) * (1 - n)) := fun x y => by
    obtain ⟨h, h'⟩ := (circle_hasTridegree_iff n _ _ _ _).1 (hdeg _ _ _ _ (hbase x)) 0 y
    exact ⟨fun he => (zero_add _).symm.trans (h he).1, h'.congr (by simp; ring)⟩
  have hrel : ∀ x, innerDifferential n (E x) = paritySign p •
      ∑ y, innerDifferential n (circleCoord n 0 (w x)) y • E y := fun x => by
    have hlin : circleCoord n 0 (T (circleMarks.factorDifferential n (w x))) =
        ∑ y, circleCoord n 0 (circleMarks.factorDifferential n (w x)) y • E y :=
      circleCoord_map hX (fun b v => hR 0 b v) _
    have h := congrArg (circleCoord n 0) (hd (w x))
    rw [map_zsmul, hlin, circleCoord_factorDifferential, circleCoord_factorDifferential] at h
    have hz : circleCoord n 1 (w x) = 0 := funext fun y => by
      simp [hwdef, circleCoord_single]
    simpa [Fin.sum_univ_two, h1 x, hz, outerEntry, paritySign, ← hEdef] using h
  have hi : ∀ z, innerDifferential n z = ![(MvPolynomial.X 1 - MvPolynomial.X 0) * z 1,
      arcPoly n (MvPolynomial.X 1) (MvPolynomial.X 0) * z 0] := fun z => funext fun y => by
    fin_cases y <;> simp [innerDifferential, Curl.LoopData.dArc, Curl.loopData]
  have hw0 : ∀ x y, circleCoord n 0 (w x) y = if y = x then 1 else 0 := fun x y => by
    simp [hwdef, circleCoord_single]
  obtain rfl | rfl := (by decide : ∀ q : ZMod 2, q = 0 ∨ q = 1) p
  · have hoff : E 0 1 = 0 ∧ E 1 0 = 0 :=
      ⟨not_not.1 fun h => absurd ((hE 0 1).1 h) (by decide),
        not_not.1 fun h => absurd ((hE 1 0).1 h) (by decide)⟩
    have hon := congrFun (hrel 1) 0
    have hc₀ := eq_C_of_hasDegree (hE 0 0).2 (by simp)
    simp [hi, hw0, hoff, paritySign, Fin.sum_univ_two] at hon
    have hdiag : E 1 1 = E 0 0 := by
      rcases hon with hon | hon
      · exact hon
      · exact absurd hon X_sub_X_ne_zero
    set c := MvPolynomial.constantCoeff (E 0 0)
    have hzero := eq_zero_of_single (n := n) (T := T - c • LinearMap.id) (s := fun _ => 1)
    refine ⟨c, fun v => ?_, fun h => absurd rfl h⟩
    have hv := hzero (fun r u => ?_) (fun b u => ?_) (fun x => ?_) v
    · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv
      exact sub_eq_zero.1 hv
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hX, smul_sub]
      rw [smul_comm]
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hR, map_sub,
        LinearMap.map_smul_of_tower, zero_mul, show paritySign 0 = 1 from rfl, one_smul]
    · refine circle_ext n fun e => funext fun y => ?_
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
        Pi.sub_apply, Pi.smul_apply, map_zero, Pi.zero_apply, sub_eq_zero,
        circleCoord_single, MvPolynomial.smul_eq_C_mul]
      fin_cases e
      · change E x y = _
        fin_cases x <;> fin_cases y <;>
          simp [hoff.1, hoff.2, hdiag, ← hc₀]
      · change circleCoord n 1 (T (w x)) y = _
        simp [h1]
  · have hon : E 0 0 = 0 ∧ E 1 1 = 0 :=
      ⟨not_not.1 fun h => absurd ((hE 0 0).1 h) (by decide),
        not_not.1 fun h => absurd ((hE 1 1).1 h) (by decide)⟩
    have hb := congrFun (hrel 0) 0
    simp [hi, hw0, hon, paritySign, Fin.sum_univ_two] at hb
    have ha := eq_C_of_hasDegree (hE 1 0).2 (by simp; omega)
    have hev := congrArg (MvPolynomial.eval fun _ => (1 : ℚ)) hb
    rw [ha] at hev
    simp [arcPoly] at hev
    have ha0 : E 1 0 = 0 := by
      rw [ha]
      rcases hev with hev | hev
      · exact absurd hev (by positivity)
      · rw [hev, map_zero]
    rw [ha0] at hb
    have hb0 : E 0 1 = 0 := by simpa [X_sub_X_ne_zero] using hb
    refine ⟨0, fun v => (eq_zero_of_single (s := fun b => paritySign (1 * (0 + (b : ZMod 2))))
      hX (fun b u => ?_) (fun x => ?_) v).trans (zero_smul ℚ v).symm, fun _ => rfl⟩
    · simpa using hR 0 b u
    · refine circle_ext n fun e => funext fun y => ?_
      rw [map_zero]
      fin_cases e
      · change E x y = 0
        fin_cases x <;> fin_cases y <;> simp [hon.1, hon.2, ha0, hb0]
      · change circleCoord n 1 (T (w x)) y = 0
        simp [h1]

/-- The constant term at the basis element with `1` on both arcs of the circle. -/
def baseTerm : circleMarks.Chain n →ₗ[ℚ] ℚ where
  toFun v := MvPolynomial.constantCoeff (circleCoord n 0 v 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- The polynomial of an arc has no constant term. -/
theorem constantCoeff_arcPoly (hn : 0 < n) (a b : Fin 2) :
    MvPolynomial.constantCoeff
      (arcPoly n (MvPolynomial.X a : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X b)) = 0 := by
  rw [arcPoly, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [zero_pow hn.ne']
  · simp [zero_pow hi.ne']

/-- The constant term at a boundary of the factorization of the circle vanishes. -/
theorem baseTerm_factorDifferential (v : circleMarks.Chain n) :
    baseTerm (circleMarks.factorDifferential n v) = 0 := by
  show MvPolynomial.constantCoeff _ = 0
  rw [circleCoord_factorDifferential]
  simp [outerEntry, innerDifferential, Curl.LoopData.dArc, Curl.loopData,
    Fin.sum_univ_two, paritySign]

/-- A map over the variables takes the boundary of the basis element with `1` on both arcs to
chains with no constant term. -/
theorem baseTerm_map_factorDifferential (hn : 0 < n)
    {M : circleMarks.Chain n →ₗ[ℚ] circleMarks.Chain n}
    (hM : ∀ r v, M ((MvPolynomial.X (circleMark r) : MvPolynomial circleMarks.MarkVar ℚ) • v) =
      (MvPolynomial.X (circleMark r) : MvPolynomial circleMarks.MarkVar ℚ) • M v) :
    baseTerm (M (circleMarks.factorDifferential n (Finsupp.single (circleIndex n 0 0) 1))) = 0 := by
  classical
  set u := circleMarks.factorDifferential n (Finsupp.single (circleIndex n 0 0) 1) with hu
  have hcc : ∀ e y, MvPolynomial.constantCoeff (circleCoord n e u y) = 0 := fun e y => by
    rw [hu, circleCoord_factorDifferential]
    fin_cases e <;> fin_cases y <;>
      simp [outerEntry, innerDifferential, Curl.LoopData.dArc, Curl.loopData,
        Fin.sum_univ_two, paritySign, circleCoord_single, constantCoeff_arcPoly hn]
  rw [← Finsupp.sum_single u, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_eq_zero fun γ _ => ?_
  obtain ⟨⟨e, y⟩, rfl⟩ := (circleIndexEquiv n).symm.surjective γ
  show baseTerm (M (Finsupp.single (circleIndex n e y) (u (circleIndex n e y)))) = 0
  rw [← mul_one (u _), ← smul_eq_mul, ← Finsupp.smul_single, map_circle_smul hM]
  show MvPolynomial.constantCoeff (circleRing (((u (circleIndex n e y)) • _ : circleMarks.Chain n)
    (circleIndex n 0 0))) = 0
  rw [Finsupp.smul_apply, smul_eq_mul, map_mul, map_mul, ← circleCoord_apply, hcc, zero_mul]

section

variable {X Y : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X} {m' : LinkMarking Y}
  {P : m.Position ≃. m'.Position} {M : m.MarkVar ≃. m'.MarkVar} {p : ZMod 2} {q : ℤ}

/-- The parts of being a morphism of complexes inside the disc. -/
theorem exists_of_isInsideMap {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (h : DiscMatching.IsInsideMap (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 q f) :
    DiscMatching.IsOutsideLinear (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 f ∧
      (∀ ε i j v, m.HasTridegree n ε i j v → m'.HasTridegree n (ε + p) i (j + q) (f v)) ∧
      (∀ v, m'.factorDifferential n (f v) = paritySign p • f (m.factorDifferential n v)) ∧
      ∃ K : m.Chain n →ₗ[ℚ] m'.Chain n,
        DiscMatching.IsOutsideLinear (X := X) (Y := Y) ⟨m, m', P, M⟩ n (p + 1) 1 K ∧
        (∀ ε i j v, m.HasTridegree n ε i j v →
          m'.HasTridegree n (ε + (p + 1)) (i + 1) (j + (q - (n + 1))) (K v)) ∧
        ∀ v, m'.edgeDifferential n (f v) - f (m.edgeDifferential n v) =
          m'.factorDifferential n (K v) + paritySign p • K (m.factorDifferential n v) := by
  obtain ⟨h₁, h₂, h₃, K, h₄, h₅, h₆⟩ := DiscMatching.isInsideMap_zero_iff.1 h
  refine ⟨h₁, fun ε i j v hv => ?_, h₃, K, h₄, h₅, h₆⟩
  have := h₂ ε i j v hv
  rwa [add_zero] at this

/-- The parts of being a homotopy equivalence inside the disc. -/
theorem exists_of_isLocalEquivalence {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (h : DiscMatching.IsLocalEquivalence (X := X) (Y := Y) ⟨m, m', P, M⟩ n p f) :
    DiscMatching.IsInsideMap (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 0 f ∧
      ∃ g : m'.Chain n →ₗ[ℚ] m.Chain n,
        DiscMatching.IsInsideMap (X := Y) (Y := X) ⟨m', m, P.symm, M.symm⟩ n p 0 0 g ∧
        ∃ η K : m.Chain n →ₗ[ℚ] m.Chain n,
          DiscMatching.IsOutsideLinear (X := X) (Y := X)
            ⟨m, m, P.trans P.symm, M.trans M.symm⟩ n (0 + 1) 0 K ∧
          ∀ v, g (f v) - v = m.edgeDifferential n (η v) + η (m.edgeDifferential n v) +
            (m.factorDifferential n (K v) + paritySign 0 • K (m.factorDifferential n v)) := by
  obtain ⟨h₁, g, h₂, ⟨η, K, -, -, -, hK, -, h₃⟩, -⟩ := h
  exact ⟨h₁, g, h₂, η, K, hK, h₃⟩

/-- The parts of being null homotopic inside the disc suffice. -/
theorem isNullHomotopic_mk {f η K : m.Chain n →ₗ[ℚ] m'.Chain n}
    (h₁ : DiscMatching.IsOutsideLinear (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 1 η)
    (h₂ : ∀ ε i j v, m.HasTridegree n ε i j v →
      m'.HasTridegree n (ε + p) (i + -1) (j + 0) (η v))
    (h₃ : ∀ v, m'.factorDifferential n (η v) = paritySign p • η (m.factorDifferential n v))
    (h₄ : DiscMatching.IsOutsideLinear (X := X) (Y := Y) ⟨m, m', P, M⟩ n (p + 1) 0 K)
    (h₅ : ∀ ε i j v, m.HasTridegree n ε i j v →
      m'.HasTridegree n (ε + (p + 1)) (i + 0) (j + -(n + 1 : ℤ)) (K v))
    (h₆ : ∀ v, f v = m'.edgeDifferential n (η v) + η (m.edgeDifferential n v) +
      (m'.factorDifferential n (K v) + paritySign p • K (m.factorDifferential n v))) :
    DiscMatching.IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p f :=
  ⟨η, K, h₁, h₂, h₃, h₄, h₅, h₆⟩

end

/-- Every homotopy equivalence inside the disc of the move has parity `1` and is, up to a null
homotopic map, a nonzero rational multiple of the map of the move. -/
theorem exists_smul_moveMap (hn : 0 < n) {p : ZMod 2}
    {g : circleMarks.Chain n →ₗ[ℚ] kinkMarks.Chain n}
    (hg : matching.IsLocalEquivalence n p g) :
    p = 1 ∧ ∃ c : ℚ, c ≠ 0 ∧ matching.IsNullHomotopic n p (g - c • moveMap n) := by
  obtain ⟨hg, g', hg', η₀, K₀, hK₀lin, hK₀⟩ := exists_of_isLocalEquivalence
    (m := circleMarks) (m' := kinkMarks) (P := positions) (M := marks) hg
  obtain ⟨hlin, hhom, hdg, K, hKlin, hKhom, hK⟩ := exists_of_isInsideMap hg
  obtain ⟨hlin', -, hdg', K₁, hK₁lin, -, hK₁⟩ := exists_of_isInsideMap hg'
  obtain ⟨gX, gR⟩ := outside_circle_kink hlin
  obtain ⟨g'X, -⟩ := outside_kink_circle hlin'
  obtain ⟨KX, KR⟩ := outside_circle_kink hKlin
  obtain ⟨K₁X, -⟩ := outside_kink_circle hK₁lin
  obtain ⟨iX, iR⟩ := outside_kink_circle (isOutsideLinear_moveInverse n)
  obtain ⟨ηX, ηR⟩ : (∀ r v, moveHomotopy n
      ((MvPolynomial.X (outerMark r) : MvPolynomial kinkMarks.MarkVar ℚ) • v) =
        (MvPolynomial.X (outerMark r) : MvPolynomial kinkMarks.MarkVar ℚ) • moveHomotopy n v) ∧
      ∀ (a b : Fin 2) v, moveHomotopy n (kinkMarks.replaceGen n (.inr (.inl kinkArc)) a b v) =
        kinkMarks.replaceGen n (.inr (.inl kinkArc)) a b (moveHomotopy n v) := by
    obtain ⟨h₁, h₂⟩ := isOutsideLinear_moveHomotopy n
    have hm : ∀ r, circleMark r ∈ marks.symm (outerMark r) ∧ outerMark r ∈ marks (circleMark r) :=
      fun r => ⟨marks.mem_iff_mem.2
        (congrArg (fun i => some (outerMark i)) (circleMarkNumber_eq r)),
        congrArg (fun i => some (outerMark i)) (circleMarkNumber_eq r)⟩
    refine ⟨fun r v => h₁ (outerMark r) (outerMark r)
      ((PEquiv.mem_trans _ _ _ _).2 ⟨circleMark r, (hm r).1, (hm r).2⟩) v, fun a b v => ?_⟩
    have hp' : (Sum.inr (Sum.inl kinkArc) : kinkMarks.Position) ∈
        positions (.inr (.inl (circleArc 0))) := PEquiv.single_apply _ _
    refine (h₂ _ _ ((PEquiv.mem_trans _ _ _ _).2
      ⟨_, positions.mem_iff_mem.2 hp', hp'⟩) rfl a b v).trans ?_
    change (paritySign (0 * _) * (((1 : ℤ) * (0 - 0)).negOnePow : ℤ)) • _ = _
    rw [zero_mul, sub_zero, mul_zero, Int.negOnePow_zero, Units.val_one, mul_one,
      show paritySign 0 = 1 from rfl, one_smul]
    rfl
  have hgdeg : ∀ ε i j v, circleMarks.HasTridegree n ε i j v →
      kinkMarks.HasTridegree n (ε + p) i j (g v) := fun ε i j v hv => by
    have := hhom ε i j v hv
    rwa [add_zero] at this
  have hTdeg : ∀ ε i j v, circleMarks.HasTridegree n ε i j v →
      circleMarks.HasTridegree n (ε + (p + 1)) i j ((moveInverse n ∘ₗ g) v) := fun ε i j v hv => by
    rw [← add_assoc]
    exact hasTridegree_moveInverse n (hgdeg ε i j v hv)
  have hsign : ∀ p q : ZMod 2, paritySign (p + q) = paritySign p * paritySign q := by decide
  obtain ⟨c, hc, hc0⟩ := exists_eq_smul hn (T := moveInverse n ∘ₗ g) (p := p + 1)
    (fun r v => by simp only [LinearMap.comp_apply, gX, iX])
    (fun a b v => by
      simp only [LinearMap.comp_apply, gR, map_zsmul, iR, smul_smul]
      rw [← hsign, add_mul])
    hTdeg
    (fun v => by
      simp only [LinearMap.comp_apply, factorDifferential_moveInverse]
      rw [hdg v, map_zsmul, smul_smul,
        ← hsign, add_comm 1 p])
  have key : ∀ v, g v - c • moveMap n v =
      kinkMarks.edgeDifferential n (-moveHomotopy n (g v)) +
        (-moveHomotopy n (g (circleMarks.edgeDifferential n v)) +
        (kinkMarks.factorDifferential n (-moveHomotopy n (K v)) +
          paritySign p • -moveHomotopy n (K (circleMarks.factorDifferential n v)))) := fun v => by
    have h := moveMap_comp_moveInverse n (g v)
    rw [show moveInverse n (g v) = c • v from hc v, map_smul] at h
    have hk := hK v
    rw [circle_edgeDifferential, map_zero, sub_zero] at hk
    rw [hk, map_add, map_zsmul, ← factorDifferential_moveHomotopy] at h
    rw [circle_edgeDifferential, map_zero, map_zero, map_neg, map_neg, smul_neg, neg_zero,
      zero_add, ← neg_sub, h]
    abel
  have hne : c ≠ 0 := by
    rintro rfl
    have hd₀ : ∀ v, kinkMarks.factorDifferential n (moveHomotopy n (g v)) =
        paritySign p • moveHomotopy n (g (circleMarks.factorDifferential n v)) := fun v => by
      rw [factorDifferential_moveHomotopy, hdg v, map_zsmul]
    have hgv : ∀ v, g' (g v) - v = circleMarks.factorDifferential n (K₀ v) +
        K₀ (circleMarks.factorDifferential n v) := fun v => by
      have h := hK₀ v
      rwa [circle_edgeDifferential, circle_edgeDifferential, map_zero, add_zero, zero_add,
        show paritySign 0 = 1 from rfl, one_smul] at h
    have hK₁' : ∀ u, g' (kinkMarks.edgeDifferential n u) =
        -(circleMarks.factorDifferential n (K₁ u) +
          paritySign p • K₁ (kinkMarks.factorDifferential n u)) := fun u => by
      have h := hK₁ u
      rw [circle_edgeDifferential, zero_sub] at h
      rw [← h, neg_neg]
    have hdg'' : ∀ u, g' (kinkMarks.factorDifferential n u) =
        paritySign p • circleMarks.factorDifferential n (g' u) := fun u => by
      rw [hdg' u, smul_smul, ← hsign,
        CharTwo.add_self_eq_zero]
      exact (one_smul ℤ _).symm
    obtain ⟨K₀X, -⟩ := hK₀lin
    have hmark : ∀ r, circleMark r ∈ (marks.trans marks.symm) (circleMark r) := fun r =>
      (PEquiv.mem_trans _ _ _ _).2 ⟨outerMark r,
        congrArg (fun i => some (outerMark i)) (circleMarkNumber_eq r),
        marks.mem_iff_mem.2 (congrArg (fun i => some (outerMark i)) (circleMarkNumber_eq r))⟩
    set w : circleMarks.Chain n := Finsupp.single (circleIndex n 0 0) 1
    have h1 : baseTerm w = 1 := by simp [baseTerm, w, circleCoord_single]
    have hA := baseTerm_factorDifferential (n := n)
    have hB₁ := baseTerm_map_factorDifferential hn (M := K₁ ∘ₗ moveHomotopy n ∘ₗ g)
      (fun r v => by simp only [LinearMap.comp_apply, gX, ηX, K₁X])
    have hB₂ := baseTerm_map_factorDifferential hn (M := g' ∘ₗ moveHomotopy n ∘ₗ K)
      (fun r v => by simp only [LinearMap.comp_apply, KX, ηX, g'X])
    have hB₃ := baseTerm_map_factorDifferential hn (M := K₀) (fun r v => K₀X _ _ (hmark r) v)
    have hw := key w
    rw [zero_smul, sub_zero, circle_edgeDifferential, map_zero, map_zero, neg_zero, zero_add] at hw
    have hgg := hgv w
    rw [hw] at hgg
    simp only [map_neg, map_add, map_zsmul, hK₁', hd₀, hdg'', smul_neg, neg_neg] at hgg
    have := congrArg baseTerm hgg
    simp only [LinearMap.comp_apply] at hB₁ hB₂
    simp only [w] at this h1
    simp only [map_sub, map_add, map_neg, map_zsmul, hA, hB₁, hB₂, hB₃, smul_zero, neg_zero,
      add_zero, zero_sub, h1] at this
    norm_num at this
  have hp : p = 1 := by
    by_contra h
    exact hne (hc0 fun e => h ((by decide : ∀ q : ZMod 2, q + 1 = 0 → q = 1) p e))
  refine ⟨hp, c, hne, isNullHomotopic_mk (η := -(moveHomotopy n ∘ₗ g))
    (K := -(moveHomotopy n ∘ₗ K)) ?_ ?_ ?_ ?_ ?_ fun v => ?_⟩
  · refine isOutsideLinear_of n (fun r v => ?_) (fun a b v => ?_)
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, gX, ηX, smul_neg]
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, gR, map_zsmul, ηR, map_neg, smul_neg]
  · intro ε i j v hv γ a ha
    have h := hasTridegree_moveHomotopy n (hgdeg ε i j v hv)
    rw [add_zero]
    refine h γ a ?_
    change a ∈ (-(moveHomotopy n (g v)) γ).support at ha
    rwa [MvPolynomial.support_neg] at ha
  · intro v
    show kinkMarks.factorDifferential n (-moveHomotopy n (g v)) =
      paritySign p • -moveHomotopy n (g (circleMarks.factorDifferential n v))
    rw [map_neg, factorDifferential_moveHomotopy, hdg v, map_zsmul, smul_neg]
  · refine isOutsideLinear_of n (fun r v => ?_) (fun a b v => ?_)
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, KX, ηX, smul_neg]
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, KR, map_zsmul, ηR, map_neg, smul_neg]
  · intro ε i j v hv γ a ha
    have h := hasTridegree_moveHomotopy n (hKhom ε i j v hv)
    have e₁ : i + 0 = i + 1 + -1 := by ring
    have e₂ : j + -(n + 1 : ℤ) = j + (0 - (n + 1)) := by ring
    rw [e₁, e₂]
    refine h γ a ?_
    change a ∈ (-(moveHomotopy n (K v)) γ).support at ha
    rwa [MvPolynomial.support_neg] at ha
  · show g v - c • moveMap n v = kinkMarks.edgeDifferential n (-moveHomotopy n (g v)) +
      -moveHomotopy n (g (circleMarks.edgeDifferential n v)) + _
    rw [key v, add_assoc]
    rfl

end KhovanovRozansky.KinkMove
