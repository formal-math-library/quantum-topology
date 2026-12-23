import Canon.Lemmas.Braid.Cable.Relations
import Canon.Lemmas.Braid.Mirror
import Canon.Lemmas.Soergel.HochschildHomology
import Canon.Lemmas.Homfly.ColumnColoured.Assembly

/-!
# Cables of mirrored words and the coloured invariant of columns

The mirror automorphism of braids takes the cable of a word to the cable of the word with its
letters inverted in place, and the positive braid of a permutation to the inverse of the positive
braid of its inverse.  It inverts both parameters of the framed HOMFLY trace.  The sum of the
positive braids weighted by `-s⁻¹` and the sum of their mirror images weighted by `-s` are
multiples of the same idempotent, so the symmetrised cable of the mirrored word gives the
invariant of the link itself coloured by columns.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.ColumnColoured.skeinTrace_mirror`: the trace of a mirrored braid.
* `Homfly.ColumnColoured.sum_skeinTrace_cable_mirror`: the antisymmetrised mirrored sum.
* `Homfly.ColumnColoured.sum_braidEuler_mirrored_cable`: the form with Euler characteristics.
-/

noncomputable section

namespace Homfly.ColumnColoured

open HeckeAlgebraB HeckeAlgebraB.ContentRep Garside.Perm Braid LMOV.Congruence YoungDiagram Soergel
open scoped Manifold

/-- The mirror image of the positive braid of a permutation is the inverse of that of the inverse
permutation. -/
theorem mirror_positivePermBraid : ∀ {n : ℕ} (π : Equiv.Perm (Fin n)),
    BraidGroup.mirror n (Hecke.positivePermBraid π) = (Hecke.positivePermBraid π⁻¹)⁻¹
  | 0, π => by simp [Hecke.positivePermBraid]
  | m + 1, π => by
    obtain ⟨l, rfl, hl⟩ := exists_isReduced π
    have hl' : Garside.Perm.IsReduced l.reverse := by
      rw [Garside.Perm.IsReduced, wordPerm_reverse, invCount_inv, hl, List.length_reverse]
    simp only [Hecke.positivePermBraid]
    rw [← wordPerm_reverse, permBraid_wordPerm (braidRel_σ m) hl,
      permBraid_wordPerm (braidRel_σ m) hl', map_list_prod, List.map_map, List.prod_inv_reverse,
      List.map_map, ← List.map_reverse, List.reverse_reverse]
    exact congrArg List.prod (List.map_congr_left fun i _ => BraidGroup.mirror_σ (n := m + 1) i)

/-- **The cable of the mirrored word is the mirror image of the cable.** -/
theorem cableBraid_map_not {m : ℕ} (sz : Fin m → ℕ) {M : ℕ} (hM : ∑ a, sz a = M)
    (w : List (Fin (m - 1) × Bool)) (e : Fin m ≃ Fin m) :
    cableBraid sz hM (w.map fun x => (x.1, !x.2)) e =
      BraidGroup.mirror M (cableBraid sz hM w e) := by
  induction w generalizing e with
  | nil => simp [cableBraid]
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    rw [List.map_cons, cableBraid, cableBraid, map_mul, ih]
    refine congrArg₂ (· * ·) ?_ rfl
    cases b
    · rw [Bool.not_false, cableStep_eq_true, cableStep_eq_false, map_inv,
        mirror_positivePermBraid, inv_inv, cableExchange_inv]
    · rw [Bool.not_true, cableStep_eq_true, cableStep_eq_false, mirror_positivePermBraid,
        cableExchange_inv]

/-- The mirror automorphism commutes with moving a braid to the right. -/
theorem mirror_shiftHom {o n N : ℕ} (h : o + n ≤ N) (β : BraidGroup n) :
    BraidGroup.mirror N (BraidGroup.shiftHom o h β) =
      BraidGroup.shiftHom o h (BraidGroup.mirror n β) :=
  DFunLike.congr_fun (BraidGroup.hom_ext
    (φ := (BraidGroup.mirror N).comp (BraidGroup.shiftHom o h))
    (ψ := (BraidGroup.shiftHom o h).comp (BraidGroup.mirror n))
    fun i => by simp [BraidGroup.mirror_σ]) β

section Hecke

variable {K : Type*} [Field K] {s : Kˣ} {n : ℕ}

/-- The combination `∑ π, c ^ ℓ(π)` of the mirror images of the positive permutation braids. -/
def mirrorComb {R : Type*} [CommRing R] (c : R) (n : ℕ) : MonoidAlgebra R (BraidGroup n) :=
  ∑ π : Equiv.Perm (Fin n),
    MonoidAlgebra.single (BraidGroup.mirror n (Hecke.positivePermBraid π)) (c ^ invCount π)

/-- The inverse of a crossing differs from it by `s - s⁻¹`. -/
theorem crossing_inv (i : Fin (n - 1)) :
    (crossHom s n (BraidGroup.σ i)⁻¹ : Hk s n) =
      (crossHom s n (BraidGroup.σ i) : Hk s n) - ((s : K) - ((s⁻¹ : Kˣ) : K)) • 1 := by
  rw [map_inv]
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [mul_sub, crossing_mul_self, mul_smul_comm, mul_one]
  abel

/-- The inverse crossings satisfy the braid relations. -/
theorem braidRel_crossing_inv (m : ℕ) :
    BraidRel fun i : Fin m =>
      (crossHom s (m + 1) (BraidGroup.σ (n := m + 1) i)⁻¹ : Hk s (m + 1)) := by
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · simp only [← Units.val_mul, ← map_mul, ← mul_inv_rev, (braidRel_σ m).comm i j h]
  · simp only [← Units.val_mul, ← map_mul, ← mul_inv_rev, ← mul_assoc,
      (braidRel_σ m).braid i j h]

/-- The image of the mirrored combination is the weighted sum over the inverse crossings. -/
theorem crossClass_mirrorComb_eq_permSum (c : K) (m : ℕ) :
    crossClass s (m + 1) (mirrorComb c (m + 1)) =
      permSum (fun i : Fin m =>
        (crossHom s (m + 1) (BraidGroup.σ (n := m + 1) i)⁻¹ : Hk s (m + 1))) c := by
  rw [mirrorComb, map_sum, permSum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [crossClass_single, Hecke.positivePermBraid]
  refine congrArg (_ • ·) ?_
  have h := map_permBraid (Braid.braidRel_σ m) (((Units.coeHom _).comp (crossHom s (m + 1))).comp
    (BraidGroup.mirror (m + 1))) π
  simpa [BraidGroup.mirror_σ] using h

/-- Every generator multiplies the mirrored sum weighted by `-s` by `-1`. -/
theorem T_mul_crossClass_mirrorComb : ∀ {n : ℕ} (i : Fin (n - 1)),
    (T _ _ i : Hk s n) * crossClass s n (mirrorComb (-(s : K)) n) =
      -crossClass s n (mirrorComb (-(s : K)) n)
  | 0, i => i.elim0
  | m + 1, i => by
    have hT : (T _ _ i : Hk s (m + 1)) = (s : K) • (crossHom s (m + 1) (BraidGroup.σ i) :
        Hk s (m + 1)) := by
      rw [crossHom_σ, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
    have hq : ∀ j : Fin m,
        (crossHom s (m + 1) (BraidGroup.σ (n := m + 1) j)⁻¹ : Hk s (m + 1)) *
            crossHom s (m + 1) (BraidGroup.σ (n := m + 1) j)⁻¹ =
          (-((s : K) - ((s⁻¹ : Kˣ) : K))) •
            (crossHom s (m + 1) (BraidGroup.σ (n := m + 1) j)⁻¹ : Hk s (m + 1)) + 1 := fun j => by
      rw [crossing_inv (n := m + 1) j]
      simp only [sub_mul, mul_sub, crossing_mul_self (n := m + 1) j, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one]
      module
    have hc : -(s : K) * -(s : K) = -((s : K) - ((s⁻¹ : Kˣ) : K)) * -(s : K) + 1 := by
      rw [Units.val_inv_eq_inv_val]
      field_simp [s.ne_zero]
      ring
    rw [crossClass_mirrorComb_eq_permSum]
    have hgen := gen_mul_permSum (braidRel_crossing_inv (s := s) m) hq hc i
    have key := congrArg (fun u : Hk s (m + 1) =>
      (crossHom s (m + 1) (BraidGroup.σ i) : Hk s (m + 1)) * u) hgen
    simp only [← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
      one_mul, mul_smul_comm] at key
    rw [hT, smul_mul_assoc]
    conv_rhs => rw [key, neg_smul, neg_neg]

/-- The mirrored braid of a permutation goes into the sign idempotent by its sign weight. -/
theorem signIdem_mul_mirror_permBraid (ht : Admissible (s ^ 2)) {m : ℕ}
    (π : Equiv.Perm (Fin (m + 1))) :
    signIdem ht (m + 1) * permBraid (fun i : Fin m =>
        (crossHom s (m + 1) (BraidGroup.σ (n := m + 1) i)⁻¹ : Hk s (m + 1))) π =
      (-(s : K)) ^ invCount π • signIdem ht (m + 1) := by
  obtain ⟨l, rfl, hl⟩ := exists_isReduced π
  rw [permBraid_wordPerm (braidRel_crossing_inv m) hl, hl]
  clear hl
  induction l with
  | nil => simp
  | cons i l ih =>
    have h1 : signIdem ht (m + 1) *
        (crossHom s (m + 1) (BraidGroup.σ (n := m + 1) i)⁻¹ : Hk s (m + 1)) =
        (-(s : K)) • signIdem ht (m + 1) := by
      rw [crossing_inv (n := m + 1) i, mul_sub, crossHom_σ, mul_smul_comm, signIdem_mul_T,
        mul_smul_comm, mul_one]
      module
    rw [List.map_cons, List.prod_cons, ← mul_assoc, h1, smul_mul_assoc, ih, smul_smul,
      List.length_cons, pow_succ' _ l.length]

/-- **The mirrored antisymmetriser is a multiple of the sign idempotent.** -/
theorem crossClass_mirrorComb (ht : Admissible (s ^ 2)) (n : ℕ) :
    crossClass s n (mirrorComb (-(s : K)) n) =
      (∑ π : Equiv.Perm (Fin n), ((s : K) ^ 2) ^ invCount π) • signIdem ht n := by
  set Y := crossClass s n (mirrorComb (-(s : K)) n) with hY
  set ψ := ∑ π : Equiv.Perm (Fin n), ((s : K) ^ 2) ^ invCount π with hψ
  have h1 : signIdem ht n * Y = ψ • signIdem ht n := by
    rw [hY, hψ]
    cases n with
    | zero =>
      rw [mirrorComb, map_sum, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [crossClass_single, Hecke.positivePermBraid, map_one, map_one, Units.val_one,
        mul_smul_comm, mul_one,
        show invCount π = 0 from Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)]
      simp
    | succ m =>
      rw [crossClass_mirrorComb_eq_permSum, permSum, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [mul_smul_comm, signIdem_mul_mirror_permBraid ht π, smul_smul, ← mul_pow, neg_mul_neg,
        ← sq]
  have hψ0 : ψ ≠ 0 := by
    rw [hψ, sum_pow_invCount]
    refine Finset.prod_ne_zero_iff.2 fun j _ hj => (ht j).ne_zero ?_
    rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by norm_cast, qnum_natCast]
    simpa only [Units.val_pow_eq_pow_val] using hj
  obtain ⟨c, hc⟩ := exists_mul_eq_smul (T_mul_crossClass_mirrorComb (s := s)) (signIdem ht n)
  have hne : signIdem ht n ≠ 0 := fun h => by
    have h2 := congrArg (seminormalRep ht n) h
    rw [seminormalRep_signIdem, map_zero] at h2
    have h3 := congrFun (congrFun h2 (Std.column n)) (Std.column n)
    rw [Matrix.single_apply_same, Matrix.zero_apply] at h3
    exact one_ne_zero h3
  rw [← hY, h1] at hc
  have hc0 : c ≠ 0 := fun h => by
    rw [h, zero_smul] at hc
    exact smul_ne_zero hψ0 hne hc
  have hYe : Y = (c⁻¹ * ψ) • signIdem ht n := by
    rw [← smul_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hc1 : c⁻¹ * ψ = ψ := by
    refine smul_left_injective K hne ?_
    show (c⁻¹ * ψ) • signIdem ht n = ψ • signIdem ht n
    conv_rhs => rw [← h1, hYe, mul_smul_comm, (isIdempotentElem_signIdem ht n).eq]
  rw [hYe, hc1]

variable {m : ℕ} {sz : Fin m → ℕ} {M : ℕ}

/-- The mirrored sum over the permutations inside the cables is the product over the cables. -/
theorem prod_crossClass_mirrorComb (hM : ∑ a, sz a = M) (c : K) :
    (List.ofFn fun a => slot _ _ M (cableOffset sz (Equiv.refl _) a)
        (crossClass s (sz a) (mirrorComb c (sz a)))).prod =
      ∑ x ∈ Finset.univ.filter (fun x : Equiv.Perm (Fin M) => ∀ y,
          ((cableSlot sz hM (Equiv.refl _)).symm (x y)).1 =
            ((cableSlot sz hM (Equiv.refl _)).symm y).1),
        c ^ invCount x •
          (crossHom s M (BraidGroup.mirror M (Hecke.positivePermBraid x)) : Hk s M) := by
  have h := congrArg (crossClass s M) (prod_ofFn_sum_single
    (ι := fun a => Equiv.Perm (Fin (sz a)))
    (fun a π => BraidGroup.shiftHom (cableOffset sz (Equiv.refl _) a)
      (cableOffset_add_le hM _ _) (BraidGroup.mirror _ (Hecke.positivePermBraid π)))
    (fun _ π => c ^ invCount π))
  rw [map_list_prod, List.map_ofFn, map_sum] at h
  rw [sum_blockPerm hM]
  refine Eq.trans (congrArg List.prod (congrArg List.ofFn (funext fun a => ?_))) (h.trans ?_)
  · rw [← crossClass_shift (cableOffset_add_le hM _ _), Function.comp_apply, mirrorComb, map_sum]
    simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  · refine Finset.sum_congr rfl fun π _ => ?_
    rw [crossClass_single, invCount_blockPerm, Finset.prod_pow_eq_pow_sum,
      positivePermBraid_blockPerm hM]
    simp only [map_list_prod, List.map_ofFn, Function.comp_def, mirror_shiftHom]

/-- **The two antisymmetrisers of the cables are proportional.** -/
theorem prod_columnFactor_smul_mirror (ht : Admissible (s ^ 2)) (hM : ∑ a, sz a = M) :
    (∏ a, columnFactor s (sz a)) •
        (∑ x ∈ Finset.univ.filter (fun x : Equiv.Perm (Fin M) => ∀ y,
            ((cableSlot sz hM (Equiv.refl _)).symm (x y)).1 =
              ((cableSlot sz hM (Equiv.refl _)).symm y).1),
          (-(s : K)) ^ invCount x •
            (crossHom s M (BraidGroup.mirror M (Hecke.positivePermBraid x)) : Hk s M)) =
      (∏ a, ∑ π : Equiv.Perm (Fin (sz a)), ((s : K) ^ 2) ^ invCount π) •
        ∑ x ∈ Finset.univ.filter (fun x : Equiv.Perm (Fin M) => ∀ y,
            ((cableSlot sz hM (Equiv.refl _)).symm (x y)).1 =
              ((cableSlot sz hM (Equiv.refl _)).symm y).1),
          (-((s⁻¹ : Kˣ) : K)) ^ invCount x •
            (crossHom s M (Hecke.positivePermBraid x) : Hk s M) := by
  rw [← prod_crossClass_permComb hM, ← prod_crossClass_mirrorComb hM, ← prod_ofFn_smul,
    ← prod_ofFn_smul]
  refine congrArg List.prod (congrArg List.ofFn (funext fun a => ?_))
  simp only [crossClass_permComb ht, crossClass_mirrorComb ht,
    slot_of_le _ _ (cableOffset_add_le hM _ a), map_smul, smul_smul, mul_comm]

/-- **The trace of a mirrored braid** is the trace at the inverted parameters. -/
theorem skeinTrace_mirror {v s v' s' : Kˣ} (hv1 : 1 - (v : K) ^ 2 ≠ 0) (hv : (v' : K) = (v : K)⁻¹)
    (hz : (s' : K) - (s' : K)⁻¹ = -((s : K) - (s : K)⁻¹)) (n : ℕ) (β : BraidGroup n) :
    skeinTrace 1 v s n (SkeinAlgebra.ofBraid _ _ (BraidGroup.mirror n β)) =
      skeinTrace 1 v' s' n (SkeinAlgebra.ofBraid _ _ β) := by
  let _ : Invertible (1 : K) := invertibleOne
  set z : K := (s : K) - (s : K)⁻¹ with hzdef
  set z' : K := (s' : K) - (s' : K)⁻¹ with hz'def
  set τ : K := z / (1 - (v : K) ^ 2) with hτ
  have htr : IsOcneanuTrace z 1 τ (Induced.family τ) :=
    IsOcneanuTrace.mk (Induced.family_one _) (Induced.family_incl _) (Induced.family_comm _)
      (Induced.family_mid _)
  have hinv : ∀ (N : ℕ) (i : Fin (N - 1)),
      braidHom z 1 N (BraidGroup.σ i)⁻¹ = T z 1 i - z • (1 : HeckeAlgebraB K z 1 N) :=
    fun N i => by rw [braidHom_σ_inv, invOf_one, one_smul]
  let φ : ∀ N, HeckeAlgebraB K z' 1 N →ₐ[K] HeckeAlgebraB K z 1 N := fun N =>
    HeckeAlgebraB.lift _ _ (fun i => braidHom z 1 N (BraidGroup.σ i)⁻¹)
      (fun i => by
        simp only [hinv, hz, sub_mul, mul_sub, T_mul_self, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        module)
      (fun i j h => by
        simp only [← map_mul, ← mul_inv_rev, ← mul_assoc, BraidGroup.σ_braid h.symm])
      (fun i j h => by
        simp only [← map_mul, ← mul_inv_rev, BraidGroup.σ_comm h])
  have hφT : ∀ N i, φ N (T z' 1 i) = T z 1 i - z • (1 : HeckeAlgebraB K z 1 N) := fun N i => by
    rw [← hinv]
    exact lift_T _ _ _ _ _ _ _
  have hincl : ∀ N (u : HeckeAlgebraB K z' 1 N),
      φ (N + 1) (incl z' 1 (Nat.le_succ N) u) = incl z 1 (Nat.le_succ N) (φ N u) := fun N u => by
    have e : (φ (N + 1)).comp (incl z' 1 (Nat.le_succ N)) =
        (incl z 1 (Nat.le_succ N)).comp (φ N) :=
      algHom_ext _ _ fun i => by
        simp only [AlgHom.comp_apply, incl_T, hφT, map_sub, map_smul, map_one]
    exact DFunLike.congr_fun e u
  have htr' : IsOcneanuTrace z' 1 (z' / (1 - (v' : K) ^ 2))
      (fun N => (Induced.family τ N).comp (φ N).toLinearMap) := by
    refine IsOcneanuTrace.of_markov (fun N => ?_) (fun N u => ?_) fun N u w => ?_
    · show Induced.family τ N (φ N 1) = 1
      rw [map_one, Induced.family_one]
    · show Induced.family τ _ (φ _ _) = Induced.family τ N (φ N u)
      rw [hincl, Induced.family_incl]
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hincl, hφT, mul_sub,
        sub_mul, map_sub, mul_smul_comm, smul_mul_assoc, mul_one, map_smul, Induced.family_mid,
        smul_eq_mul]
      rw [← map_mul (incl z 1 _), Induced.family_incl, ← map_mul, ← sub_mul]
      congr 1
      rw [hτ, hv, hz, inv_pow]
      have hv0 := v.ne_zero
      have : (v : K) ^ 2 - 1 ≠ 0 := fun h => hv1 (by linear_combination -h)
      field_simp
      ring
  have hcomp : φ n (braidHom z' 1 n β) = braidHom z 1 n (BraidGroup.mirror n β) :=
    DFunLike.congr_fun (BraidGroup.monoidHom_ext
      (φ := (φ n : _ →* _).comp (braidHom z' 1 n))
      (ψ := (braidHom z 1 n).comp (BraidGroup.mirror n)) fun i => by
        simp only [MonoidHom.comp_apply, BraidGroup.mirror_σ, braidHom_σ, hinv]
        exact hφT n i) β
  rw [skeinTrace_ofBraid 1 v s htr, skeinTrace_ofBraid 1 v' s' htr']
  simp only [Units.val_one, one_zpow, mul_one, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  congr 2
  · rw [circleValue, circleValue, ← hzdef, ← hz'def, hz, hv, inv_inv, div_neg, ← neg_div, neg_sub]
  · exact hcomp.symm

end Hecke

variable {k m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
  {w : List (Fin (m - 1) × Bool)} {e : Fin k → ReshetikhinTuraev.Component w}
  {lab : Fin m → Fin k} {φ : Fin k → ℤ}

/-- **The antisymmetrised mirrored sum** gives the invariant coloured by columns. -/
theorem sum_skeinTrace_cable_mirror (hfc : IsFramedClosure w ⟨L.toSphere, φ⟩ e)
    (he : ∀ x, e (lab x) = ReshetikhinTuraev.Component.mk w x)
    {W : (Fin k → YoungDiagram) → AQField} (hW : IsColouredHomfly L W) (μ : Fin k → ℕ)
    {sz : Fin m → ℕ} (hsz : ∀ a, sz a = μ (lab a)) {M : ℕ} (hM : ∑ a, sz a = M) :
    ∑ x ∈ Finset.univ.filter (fun x : Equiv.Perm (Fin M) => ∀ y,
        ((cableSlot sz hM (Equiv.refl _)).symm (x y)).1 =
          ((cableSlot sz hM (Equiv.refl _)).symm y).1),
        (-(AQField.q : AQField)) ^ invCount x *
          skeinTrace 1 AQField.a⁻¹ AQField.q M (SkeinAlgebra.ofBraid _ _
            (cableBraid sz hM w (Equiv.refl _) *
              BraidGroup.mirror M (Hecke.positivePermBraid x))) =
      (∏ a, ∑ π : Equiv.Perm (Fin (sz a)), ((AQField.q : AQField) ^ 2) ^ invCount π) *
        (((AQField.a ^ (∑ c, φ c * μ c) *
            AQField.q ^ (-∑ c, φ c * ((μ c : ℤ) * ((μ c : ℤ) - 1))) : AQFieldˣ) : AQField) *
          W fun c => (Std.column (μ c)).shape) := by
  have h0 := sum_skeinTrace_cable_antisymmetrised hfc he hW μ hsz hM
  set T₀ : Hk AQField.q M :=
    (crossHom AQField.q M (cableBraid sz hM w (Equiv.refl _)) : (Hk AQField.q M)ˣ).val
  have htrace : ∀ g : BraidGroup M, skeinTrace 1 AQField.a⁻¹ AQField.q M
      (SkeinAlgebra.ofBraid _ _ (cableBraid sz hM w (Equiv.refl _) * g)) =
      circleValue AQField.a⁻¹ AQField.q ^ M *
        Induced.family (heckeParam AQField.a⁻¹ AQField.q) M
          (T₀ * (crossHom AQField.q M g : Hk AQField.q M)) := fun g => by
    rw [skeinTrace_apply, skeinToHecke_ofBraid, LMOV.Cable.skeinBraidHom_one_eq_crossHom,
      map_mul, Units.val_mul]
  have key := congrArg (fun u => circleValue AQField.a⁻¹ AQField.q ^ M *
    Induced.family (heckeParam AQField.a⁻¹ AQField.q) M (T₀ * u))
    (prod_columnFactor_smul_mirror (s := AQField.q) (sz := sz) LMOV.Cable.admissible_q_sq hM)
  simp only [mul_smul_comm, Finset.mul_sum, map_smul, map_sum, Finset.smul_sum, smul_eq_mul] at key
  have hP : ∏ a, columnFactor AQField.q (sz a) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ => columnFactor_ne_zero LMOV.Cable.admissible_q_sq _
  refine mul_left_cancel₀ hP ?_
  rw [mul_left_comm, ← h0, Finset.mul_sum, Finset.mul_sum]
  convert key using 1 <;>
    exact Finset.sum_congr rfl fun x _ => by rw [htrace]; ring

/-- The Euler characteristic of the braid on no strands is one. -/
theorem braidEuler_zero (β : BraidGroup 0) : braidEuler ⟨0, β⟩ = 1 := by
  have hw : ∀ u : List (Fin (0 - 1) × Bool), u = [] := fun u => by
    cases u with
    | nil => rfl
    | cons a _ => exact a.1.elim0
  obtain ⟨u, rfl⟩ := exists_mk_eq β
  rw [hw u, braidEuler_mk, ← FreeGroup.one_eq_mk, map_one, map_one, toAdd_one]
  have hc : ∀ m : ℤ, eulerCoeff (rouquierEH ℚ 0 []) 0 m = if m = 0 then 1 else 0 := fun m => by
    unfold eulerCoeff
    rw [show rouquierEH ℚ 0 [] = regular ℚ 0 from rfl, finsum_eq_single _ ((0, 0) : ℤ × ℤ)]
    · rw [finrank_tripleHomology_regular]
      split_ifs with h h' h'
      · subst h'; simp
      · obtain ⟨-, -, hp, c, hc⟩ := h
        have : 0 < ((m - ((0 : ℕ) : ℤ)) / 2).toNat := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero this.ne'
        simp only [Nat.cast_zero, sub_zero] at hd ⊢
        simp [hd, Nat.multichoose_zero_succ]
      · subst h'; simp at h
      · simp
    · intro x hx
      rw [finrank_tripleHomology_regular]
      split_ifs with h
      · have : 0 < x.1.toNat := by
          by_contra h0
          exact hx (Prod.ext (by omega) h.1)
        rw [Nat.choose_eq_zero_of_lt this]
        simp
      · simp
  have hb : BddBelow (Function.support (eulerCoeff (rouquierEH ℚ 0 []) 0)) :=
    ⟨0, fun m hm => by
      rw [Function.mem_support, hc] at hm
      split_ifs at hm with h
      · exact h.ge
      · exact absurd rfl hm⟩
  rw [eulerCharacteristic, dif_pos hb]
  refine HahnSeries.ext (funext fun m => ?_)
  rw [HahnSeries.coeff_ofSuppBddBelow, hc, HahnSeries.coeff_one]
  split_ifs <;> rfl

/-- The trace of a braid on any number of strands is its Euler characteristic. -/
theorem skeinTrace_ofBraid_eq_braidEuler_of_any {F : Type*} [Field F]
    {ι : LaurentSeries (LaurentPolynomial ℤ) →+* F} (hι : Function.Injective ι) {A Q : Fˣ}
    (hA : (A : F) = ι (HahnSeries.C (LaurentPolynomial.T 1)))
    (hQ : (Q : F) = ι (HahnSeries.single 1 1)) {n : ℕ} (β : BraidGroup n) :
    skeinTrace 1 A⁻¹ Q n (SkeinAlgebra.ofBraid _ _ β) =
      (A : F) ^ SymColour.braidExp β * ι (braidEuler ⟨n, β⟩) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let _ : Invertible (1 : F) := invertibleOne
    obtain ⟨u, rfl⟩ := exists_mk_eq β
    have hu : u = [] := by
      cases u with
      | nil => rfl
      | cons a _ => exact a.1.elim0
    subst hu
    rw [braidEuler_zero, skeinTrace_ofBraid 1 A⁻¹ Q (IsOcneanuTrace.mk (Induced.family_one _)
      (Induced.family_incl _) (Induced.family_comm _) (Induced.family_mid _)),
      ← FreeGroup.one_eq_mk, map_one (BraidGroup.mk 0), map_one (braidHom _ _ 0), SymColour.braidExp]
    simp [Induced.family_one]
  · exact skeinTrace_ofBraid_eq_braidEuler hι hA hQ hn β

/-- **Euler characteristics of the symmetrised cable of the mirrored word.**  Let `ι` carry
Laurent series injectively into a field, `A` and `Q` being the images of `a` and `q`, and let `Ψ`
map `ℚ(a, q)` there by `a ↦ A⁻¹`, `q ↦ -Q`. -/
theorem sum_braidEuler_mirrored_cable {F : Type*} [Field F]
    {ι : LaurentSeries (LaurentPolynomial ℤ) →+* F} (hι : Function.Injective ι) {A Q : Fˣ}
    (hA : (A : F) = ι (HahnSeries.C (LaurentPolynomial.T 1)))
    (hQ : (Q : F) = ι (HahnSeries.single 1 1)) {Ψ : AQField →+* F}
    (hΨa : Ψ AQField.a = (A⁻¹ : Fˣ)) (hΨq : Ψ AQField.q = -(Q : F))
    (hfc : IsFramedClosure w ⟨L.toSphere, φ⟩ e)
    (he : ∀ x, e (lab x) = ReshetikhinTuraev.Component.mk w x)
    {W : (Fin k → YoungDiagram) → AQField} (hW : IsColouredHomfly L W) (μ : Fin k → ℕ)
    {sz : Fin m → ℕ} (hsz : ∀ a, sz a = μ (lab a)) {M : ℕ} (hM : ∑ a, sz a = M) :
    ∑ x ∈ Finset.univ.filter (fun x : Equiv.Perm (Fin M) => ∀ y,
        ((cableSlot sz hM (Equiv.refl _)).symm (x y)).1 =
          ((cableSlot sz hM (Equiv.refl _)).symm y).1),
        (Q : F) ^ invCount x * ((A : F) ^ SymColour.braidExp
            (cableBraid sz hM (w.map fun x => (x.1, !x.2)) (Equiv.refl _) *
              Hecke.positivePermBraid x) *
          ι (braidEuler ⟨M, cableBraid sz hM (w.map fun x => (x.1, !x.2)) (Equiv.refl _) *
              Hecke.positivePermBraid x⟩)) =
      (∏ a, ∑ π : Equiv.Perm (Fin (sz a)), ((Q : F) ^ 2) ^ invCount π) *
        (((A⁻¹ : Fˣ) : F) ^ (∑ c, φ c * μ c) *
            (-(Q : F)) ^ (-∑ c, φ c * ((μ c : ℤ) * ((μ c : ℤ) - 1))) *
          Ψ (W fun c => (Std.column (μ c)).shape)) := by
  have hz : Ψ ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) =
      ((-Q : Fˣ) : F) - ((-Q : Fˣ) : F)⁻¹ := by
    rw [map_sub, map_inv₀, hΨq, Units.val_neg]
  have hv : Ψ ((AQField.a⁻¹ : AQFieldˣ) : AQField) = (A : F) := by
    rw [map_units_inv Ψ, hΨa, Units.val_inv_eq_inv_val, inv_inv]
  have hA1 : 1 - (A : F) ^ 2 ≠ 0 := fun h => by
    refine sub_inv_a_ne_zero_of_injective hι hA ?_
    have : (A : F) * A = 1 := by linear_combination -h
    rw [← eq_inv_of_mul_eq_one_left this, sub_self]
  have h := congrArg Ψ (sum_skeinTrace_cable_mirror hfc he hW μ hsz hM)
  simp only [map_sum, map_mul Ψ, map_pow, map_neg, hΨq, neg_neg, neg_sq, map_prod, Units.val_mul,
    Units.val_zpow_eq_zpow_val, map_zpow₀, hΨa, map_skeinTrace_ofBraid Ψ hv hz] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← skeinTrace_ofBraid_eq_braidEuler_of_any hι hA hQ,
    ← skeinTrace_mirror (v := A) (s := -Q) (v' := A⁻¹) (s' := Q) hA1
      (Units.val_inv_eq_inv_val A) (by rw [Units.val_neg, inv_neg]; ring),
    map_mul (BraidGroup.mirror M), ← cableBraid_map_not]
  simp [List.map_map, Function.comp_def]

end Homfly.ColumnColoured
