/-
Pairs of roots conjugate to pairs of simple roots.
-/
import Canon.Lemmas.RootSystem.RootSum
import Canon.Lemmas.RootSystem.RootNorm

/-!
# Pairs of roots conjugate to pairs of simple roots

In a Cartan datum of finite type two roots `β`, `δ`, of which `β` is long, at the angle of the
simple roots of type `A₂` or `B₂`, are carried to two simple roots by one product of simple
reflections, unless some root has a third or a quarter of the length of `β`: a functional that
is positive on `β`, `δ` and large outside their span makes both of them indecomposable, and
reflecting in simple roots moves its positive system to the standard one.

## Main statements

* `GarsideBaxter.exists_foldr_rootReflection_pair`.
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- A positive root that is not simple is the sum of two positive roots. -/
theorem exists_add_of_positiveRoot (hC : C.IsFiniteType) {β : I → ℤ} (hβ : β ∈ C.positiveRoots)
    (hne : ∀ i, β ≠ Pi.single i 1) :
    ∃ x ∈ C.positiveRoots, ∃ y ∈ C.positiveRoots, β = x + y := by
  obtain ⟨k, hk⟩ : ∃ k, 0 < C.form β (C.toWeight (Pi.single k 1)) := by
    by_contra h
    push Not at h
    refine (C.rootNorm_pos_of_mem_roots hβ.1).not_ge (Finset.sum_nonpos fun k _ => ?_)
    have h2 := h k
    rw [form_toWeight_comm, form_single_left] at h2
    exact mul_nonpos_of_nonneg_of_nonpos (hβ.2 k) h2
  have hr := hC.sub_mem_roots hβ.1 (C.single_mem_roots k) hk (hne k)
  refine ⟨β - Pi.single k 1, ⟨hr, ?_⟩, Pi.single k 1,
    ⟨C.single_mem_roots k, Pi.single_nonneg.2 zero_le_one⟩, (sub_add_cancel _ _).symm⟩
  rcases hC.nonneg_or_nonpos_of_mem_roots hr with h | h
  · exact h
  · refine absurd (funext fun j => ?_) (hne k)
    have h1 := h j
    have h2 : (0 : ℤ) ≤ β j := hβ.2 j
    have h3 : (0 : I → ℤ) ≠ β := (ne_zero_of_mem_roots hβ.1).symm
    rcases eq_or_ne j k with rfl | hj
    · simp only [Pi.sub_apply, Pi.single_eq_same, Pi.zero_apply] at h1 ⊢
      by_contra hj
      refine h3 (funext fun l => ?_)
      have h4 := h l
      have h5 : (0 : ℤ) ≤ β l := hβ.2 l
      rcases eq_or_ne l j with rfl | hl
      · simp only [Pi.zero_apply]; omega
      · simp [Pi.single_eq_of_ne hl] at h4; simp only [Pi.zero_apply]; omega
    · simp [Pi.single_eq_of_ne hj] at h1 ⊢
      omega

/-- The positive roots on which a functional is negative. -/
private noncomputable def negativeSet (hC : C.IsFiniteType) (f : (I → ℤ) →+ ℤ) :
    Finset (I → ℤ) :=
  hC.finite_positiveRoots.toFinset.filter fun x => f x < 0

/-- A functional that is negative on a positive root is negative on a simple root. -/
private theorem exists_single_neg (f : (I → ℤ) →+ ℤ) {x : I → ℤ} (hx : 0 ≤ x) (hf : f x < 0) :
    ∃ k, f (Pi.single k 1) < 0 := by
  by_contra h
  push Not at h
  refine hf.not_ge ?_
  rw [← Finset.univ_sum_single x, map_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [show (Pi.single k (x k) : I → ℤ) = x k • Pi.single k 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul]
  exact mul_nonneg (hx k) (h k)

/-- Two roots indecomposable for a regular functional are carried to simple roots by one product
of simple reflections. -/
theorem exists_foldr_rootReflection_single (hC : C.IsFiniteType) :
    ∀ (f : (I → ℤ) →+ ℤ), (∀ x ∈ C.roots, f x ≠ 0) → ∀ {β δ : I → ℤ},
    β ∈ C.roots → δ ∈ C.roots → 0 < f β → 0 < f δ →
    (∀ x ∈ C.roots, ∀ y ∈ C.roots, 0 < f x → 0 < f y → β ≠ x + y ∧ δ ≠ x + y) →
    ∃ (w : List I) (a b : I), w.foldr C.rootReflection β = Pi.single a 1 ∧
      w.foldr C.rootReflection δ = Pi.single b 1 := by
  intro f
  induction hn : (negativeSet hC f).card using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  intro hf β δ hβ hδ hfβ hfδ hind
  rcases (negativeSet hC f).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · have hpos : ∀ x ∈ C.roots, (0 < f x ↔ 0 ≤ x) := by
      intro x hx
      have hmem : ∀ y ∈ C.positiveRoots, 0 < f y := fun y hy => by
        rcases (hf y hy.1).lt_or_gt with h | h
        · exact absurd (Finset.mem_filter.2 ⟨hC.finite_positiveRoots.mem_toFinset.2 hy, h⟩)
            (he ▸ Finset.notMem_empty y)
        · exact h
      refine ⟨fun h => (hC.nonneg_or_nonpos_of_mem_roots hx).resolve_right fun hn => ?_,
        fun h => hmem x ⟨hx, h⟩⟩
      have := hmem (-x) ⟨neg_mem_roots hx, neg_nonneg.2 hn⟩
      rw [map_neg] at this
      omega
    have hsimple : ∀ γ ∈ C.roots, 0 < f γ →
        (∀ x ∈ C.roots, ∀ y ∈ C.roots, 0 < f x → 0 < f y → γ ≠ x + y) →
        ∃ a, γ = Pi.single a 1 := by
      intro γ hγ hfγ h
      by_contra hne
      push Not at hne
      obtain ⟨x, hx, y, hy, rfl⟩ :=
        exists_add_of_positiveRoot hC ⟨hγ, (hpos γ hγ).1 hfγ⟩ hne
      exact h x hx.1 y hy.1 ((hpos x hx.1).2 hx.2) ((hpos y hy.1).2 hy.2) rfl
    obtain ⟨a, ha⟩ := hsimple β hβ hfβ fun x hx y hy h h' => (hind x hx y hy h h').1
    obtain ⟨b, hb⟩ := hsimple δ hδ hfδ fun x hx y hy h h' => (hind x hx y hy h h').2
    exact ⟨[], a, b, ha, hb⟩
  · obtain ⟨hx, hfx⟩ := Finset.mem_filter.1 hx
    obtain ⟨k, hk⟩ := exists_single_neg f (hC.finite_positiveRoots.mem_toFinset.1 hx).2 hfx
    set f' := f.comp (AddMonoidHom.mk' (C.rootReflection k) (C.rootReflection_add k)) with hf'
    have hval : ∀ y, f' (C.rootReflection k y) = f y := fun y => by
      simp [hf', rootReflection_rootReflection]
    have hlt : (negativeSet hC f').card < n := by
      refine hn ▸ lt_of_le_of_lt (b := ((negativeSet hC f).erase (Pi.single k 1)).card) ?_
        (Finset.card_erase_lt_of_mem (Finset.mem_filter.2
          ⟨hC.finite_positiveRoots.mem_toFinset.2
            ⟨C.single_mem_roots k, Pi.single_nonneg.2 zero_le_one⟩, hk⟩))
      refine Finset.card_le_card_of_injOn (C.rootReflection k) (fun y hy => ?_)
        (Function.LeftInverse.injective (C.rootReflection_rootReflection k)).injOn
      obtain ⟨hy, hfy⟩ := Finset.mem_filter.1 hy
      have hy' := hC.finite_positiveRoots.mem_toFinset.1 hy
      have hyk : y ≠ Pi.single k 1 := by
        rintro rfl
        simp [hf', rootReflection_single] at hfy
        omega
      refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_filter.2
        ⟨hC.finite_positiveRoots.mem_toFinset.2 (hC.rootReflection_mem_positiveRoots hy' hyk),
          by simpa [hf'] using hfy⟩⟩
      have := congrArg (C.rootReflection k) h
      rw [rootReflection_rootReflection, rootReflection_single] at this
      have := congrFun this k ▸ hy'.2 k
      simp at this
    obtain ⟨w, a, b, ha, hb⟩ := ih _ hlt f' rfl
      (fun y hy => hf _ (C.rootReflection_mem_roots k hy))
      (C.rootReflection_mem_roots k hβ) (C.rootReflection_mem_roots k hδ)
      (by rwa [hval]) (by rwa [hval]) (fun y hy z hz hfy hfz => by
        have h := hind _ (C.rootReflection_mem_roots k hy) _ (C.rootReflection_mem_roots k hz)
          hfy hfz
        refine ⟨fun h' => h.1 ?_, fun h' => h.2 ?_⟩ <;>
          rw [← rootReflection_add, ← h', rootReflection_rootReflection])
    exact ⟨w ++ [k], a, b, by simpa using ha, by simpa using hb⟩

/-- A functional with integer values that is nonzero on finitely many given nonzero vectors. -/
theorem exists_addMonoidHom_ne_zero {ι : Type*} [Fintype ι] (S : Finset (ι → ℤ))
    (hS : ∀ v ∈ S, v ≠ 0) : ∃ φ : (ι → ℤ) →+ ℤ, ∀ v ∈ S, φ v ≠ 0 := by
  classical
  obtain ⟨e⟩ : Nonempty (ι ≃ Fin (Fintype.card ι)) := ⟨Fintype.equivFin ι⟩
  let P : (ι → ℤ) →+ Polynomial ℤ :=
    { toFun := fun v => ∑ k, Polynomial.monomial (e k : ℕ) (v k)
      map_zero' := by simp
      map_add' := fun v w => by simp [Finset.sum_add_distrib] }
  have hP : ∀ v, v ≠ 0 → P v ≠ 0 := by
    intro v hv h
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
    refine hk ?_
    have h1 := congrArg (fun p => Polynomial.coeff p (e k : ℕ)) h
    simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using h1
  have hQ : ∏ v ∈ S, P v ≠ 0 := Finset.prod_ne_zero_iff.2 fun v hv => hP v (hS v hv)
  obtain ⟨t, ht⟩ : ∃ t, (∏ v ∈ S, P v).eval t ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (Polynomial.funext fun t => by rw [h, Polynomial.eval_zero])
  refine ⟨(Polynomial.evalRingHom t).toAddMonoidHom.comp P, fun v hv => ?_⟩
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff] at ht
  exact ht v hv

omit [DecidableEq I] in
/-- A root in the span of two roots at the angle of the simple roots of `A₂` or `B₂` is an
integral combination of them with coefficients of one sign. -/
theorem sameSign_of_mem_span {β δ : I → ℤ} (hβ : β ∈ C.roots) (hδ : δ ∈ C.roots)
    (hang : 2 * C.form β (C.toWeight δ) = -C.rootNorm β)
    (hlen : C.rootNorm δ = C.rootNorm β ∨ 2 * C.rootNorm δ = C.rootNorm β)
    (hmax : ∀ x ∈ C.roots, C.rootNorm x ≤ C.rootNorm β)
    (h3 : ∀ x ∈ C.roots, 3 * C.rootNorm x ≠ C.rootNorm β)
    (h4 : ∀ x ∈ C.roots, 4 * C.rootNorm x ≠ C.rootNorm β)
    {x : I → ℤ} (hx : x ∈ C.roots) {A B : ℤ}
    (hA : A = 4 * C.rootNorm δ * C.form x (C.toWeight β)
      + 2 * C.rootNorm β * C.form x (C.toWeight δ))
    (hB : B = 4 * C.rootNorm β * C.form x (C.toWeight δ)
      + 2 * C.rootNorm β * C.form x (C.toWeight β))
    (hspan : (C.rootNorm β * (4 * C.rootNorm δ - C.rootNorm β)) • x = A • β + B • δ) :
    ∃ a b : ℤ, ((0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) ∧ a + b ≠ 0 ∧
      A + B = C.rootNorm β * (4 * C.rootNorm δ - C.rootNorm β) * (a + b) := by
  set L := C.rootNorm β with hL
  set M := C.rootNorm δ with hM
  have hL0 : 0 < L := C.rootNorm_pos_of_mem_roots hβ
  have hM0 : 0 < M := C.rootNorm_pos_of_mem_roots hδ
  have hx0 : 0 < C.rootNorm x := C.rootNorm_pos_of_mem_roots hx
  obtain ⟨P, hP⟩ : ∃ P, 2 * C.form x (C.toWeight β) = P * L :=
    ⟨C.corootPairing β (C.toWeight x), by
      rw [form_toWeight_comm, C.corootPairing_mul_rootNorm hβ]⟩
  obtain ⟨R, hR⟩ : ∃ R, 2 * C.form x (C.toWeight δ) = R * M :=
    ⟨C.corootPairing δ (C.toWeight x), by
      rw [form_toWeight_comm, C.corootPairing_mul_rootNorm hδ]⟩
  have hn := congrArg C.rootNorm hspan
  simp only [rootNorm_smul, rootNorm_add, toWeight_smul, form_smul_left, form_smul_right,
    ← hL, ← hM] at hn
  have hAe : A = L * M * (2 * P + R) := by
    rw [hA]; linear_combination 2 * M * hP + L * hR
  have hBe : B = L * (2 * M * R + L * P) := by
    rw [hB]; linear_combination 2 * L * hR + L * hP
  rcases hlen with he | he
  · have hNle : C.rootNorm x ≤ L := hmax x hx
    have key : L * (P ^ 2 + P * R + R ^ 2) = 3 * C.rootNorm x := by
      refine mul_left_cancel₀ (show (3 * L ^ 4 : ℤ) ≠ 0 by positivity) ?_
      rw [hAe, hBe, he] at hn
      linear_combination (norm := ring_nf) -hn - (L * L * (2 * P + R) * (L * (2 * L * R + L * P))) *
        hang
    have hsq : 0 < P ^ 2 + P * R + R ^ 2 ∧ P ^ 2 + P * R + R ^ 2 ≤ 3 := by
      constructor <;> nlinarith
    have hb : -2 ≤ P ∧ P ≤ 2 ∧ -2 ≤ R ∧ R ≤ 2 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (P + 2 * R), sq_nonneg (2 * P + R)]
    have hs3 : P ^ 2 + P * R + R ^ 2 ≠ 1 := fun h => h3 x hx (by rw [h, mul_one] at key; omega)
    obtain ⟨hP1, hP2, hR1, hR2⟩ := hb
    obtain ⟨a, b, ha, hb', hsign, hab⟩ : ∃ a b : ℤ, 2 * P + R = 3 * a ∧ P + 2 * R = 3 * b ∧
        ((0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) ∧ a + b ≠ 0 := by
      refine ⟨(2 * P + R) / 3, (P + 2 * R) / 3, ?_⟩
      clear hn hspan hA hB hAe hBe key hR hP
      interval_cases P <;> interval_cases R <;> omega
    refine ⟨a, b, hsign, hab, ?_⟩
    rw [hAe, hBe, he]
    linear_combination (L ^ 2) * (ha + hb')
  · have hNle : C.rootNorm x ≤ L := hmax x hx
    have key : M * (P ^ 2 + (P + R) ^ 2) = 2 * C.rootNorm x := by
      refine mul_left_cancel₀ (show (8 * M ^ 4 : ℤ) ≠ 0 by positivity) ?_
      rw [hAe, hBe, ← he] at hn
      rw [← he] at hang
      linear_combination (norm := ring_nf) -hn -
        (2 * M * M * (2 * P + R) * (2 * M * (2 * M * R + 2 * M * P))) * hang
    have hsq : 0 < P ^ 2 + (P + R) ^ 2 ∧ P ^ 2 + (P + R) ^ 2 ≤ 4 := by
      refine ⟨(mul_pos_iff_of_pos_left hM0).1 ?_, le_of_mul_le_mul_left ?_ hM0⟩
      · rw [key]; omega
      · rw [key]; omega
    obtain ⟨S, rfl⟩ : ∃ S, R = S - P := ⟨P + R, by ring⟩
    rw [add_sub_cancel] at key hsq
    have hb : -2 ≤ P ∧ P ≤ 2 ∧ -2 ≤ S ∧ S ≤ 2 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg P, sq_nonneg S]
    have hs4 : P ^ 2 + S ^ 2 ≠ 1 := fun h => h4 x hx (by rw [h, mul_one] at key; omega)
    obtain ⟨hP1, hP2, hS1, hS2⟩ := hb
    obtain ⟨a, ha, hsign, hab⟩ : ∃ a : ℤ, P + S = 2 * a ∧
        ((0 ≤ a ∧ 0 ≤ S) ∨ (a ≤ 0 ∧ S ≤ 0)) ∧ a + S ≠ 0 := by
      refine ⟨(P + S) / 2, ?_⟩
      clear hn hspan hA hB hAe hBe key hR hP
      interval_cases P <;> interval_cases S <;> omega
    refine ⟨a, S, hsign, hab, ?_⟩
    rw [hAe, hBe, ← he]
    linear_combination (2 * M ^ 2) * ha

/-- **Conjugacy to a simple pair**: a long root `β` and a root `δ` at the angle of the simple
roots of `A₂` or `B₂` are carried to two simple roots by one product of simple reflections. -/
theorem exists_foldr_rootReflection_pair (hC : C.IsFiniteType) {β δ : I → ℤ}
    (hβ : β ∈ C.roots) (hδ : δ ∈ C.roots)
    (hang : 2 * C.form β (C.toWeight δ) = -C.rootNorm β)
    (hlen : C.rootNorm δ = C.rootNorm β ∨ 2 * C.rootNorm δ = C.rootNorm β)
    (hmax : ∀ x ∈ C.roots, C.rootNorm x ≤ C.rootNorm β)
    (h3 : ∀ x ∈ C.roots, 3 * C.rootNorm x ≠ C.rootNorm β)
    (h4 : ∀ x ∈ C.roots, 4 * C.rootNorm x ≠ C.rootNorm β) :
    ∃ (w : List I) (a b : I), w.foldr C.rootReflection β = Pi.single a 1 ∧
      w.foldr C.rootReflection δ = Pi.single b 1 := by
  have hL0 : 0 < C.rootNorm β := C.rootNorm_pos_of_mem_roots hβ
  set D := C.rootNorm β * (4 * C.rootNorm δ - C.rootNorm β) with hD
  have hD0 : 0 < D := mul_pos hL0 (by omega)
  let pair (γ : I → ℤ) : (I → ℤ) →+ ℤ :=
    AddMonoidHom.mk' (fun x => C.form x (C.toWeight γ)) fun x y => C.form_add_left x y _
  set A := (4 * C.rootNorm δ) • pair β + (2 * C.rootNorm β) • pair δ with hAdef
  set B := (4 * C.rootNorm β) • pair δ + (2 * C.rootNorm β) • pair β with hBdef
  have hAv : ∀ x, A x = 4 * C.rootNorm δ * C.form x (C.toWeight β) +
      2 * C.rootNorm β * C.form x (C.toWeight δ) := fun x => by simp [hAdef, pair]
  have hBv : ∀ x, B x = 4 * C.rootNorm β * C.form x (C.toWeight δ) +
      2 * C.rootNorm β * C.form x (C.toWeight β) := fun x => by simp [hBdef, pair]
  let p : (I → ℤ) →+ (I → ℤ) :=
    AddMonoidHom.mk' (fun x => D • x - A x • β - B x • δ) fun x y => by
      simp only [map_add, smul_add, add_smul]; abel
  have hself : ∀ γ, C.form γ (C.toWeight γ) = C.rootNorm γ := fun _ => rfl
  have hsymm := C.form_toWeight_comm δ β
  have hval : A β + B β = D ∧ A δ + B δ = D ∧ p β = 0 ∧ p δ = 0 := by
    have e1 : A β = D := by
      rw [hAv, hD, hself]; linear_combination C.rootNorm β * hang
    have e2 : B β = 0 := by
      rw [hBv, hself]; linear_combination (2 * C.rootNorm β) * hang
    have e3 : A δ = 0 := by
      rw [hAv, hself, hsymm]; linear_combination (2 * C.rootNorm δ) * hang
    have e4 : B δ = D := by
      rw [hBv, hD, hself, hsymm]; linear_combination C.rootNorm β * hang
    simp [p, e1, e2, e3, e4]
  obtain ⟨hgβ, hgδ, hpβ, hpδ⟩ := hval
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_ne_zero
    ((hC.finite_roots.toFinset.image p).filter (· ≠ 0)) fun v hv => (Finset.mem_filter.1 hv).2
  set N := ∑ x ∈ hC.finite_roots.toFinset, |(A + B) x| + 1 with hN
  set f := N • φ.comp p + (A + B) with hf
  have hbound : ∀ x ∈ C.roots, |(A + B) x| < N := fun x hx => by
    have := Finset.single_le_sum (f := fun x => |(A + B) x|) (fun _ _ => abs_nonneg _)
      (hC.finite_roots.mem_toFinset.2 hx)
    omega
  have hcase : ∀ x ∈ C.roots, f x ≠ 0 ∧ (p x ≠ 0 → 0 < f x → 0 < φ (p x)) ∧
      (p x = 0 → 0 < f x → D ≤ f x) := by
    intro x hx
    have hb := abs_lt.1 (hbound x hx)
    have hfx : f x = N * φ (p x) + (A + B) x := by simp [hf]
    by_cases hp : p x = 0
    · obtain ⟨a, b, -, hab0, hab⟩ := sameSign_of_mem_span hβ hδ hang hlen hmax h3 h4 hx (hAv x)
        (hBv x) (by
          have : D • x - A x • β - B x • δ = 0 := hp
          rwa [sub_sub, sub_eq_zero] at this)
      rw [hp, map_zero, mul_zero, zero_add, show (A + B) x = D * (a + b) from hab] at hfx
      refine ⟨by rw [hfx]; exact mul_ne_zero hD0.ne' hab0, fun h => absurd hp h, fun _ h => ?_⟩
      rw [hfx] at h ⊢
      exact le_mul_of_one_le_right hD0.le ((mul_pos_iff_of_pos_left hD0).1 h)
    · have hne := hφ (p x) (Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem p (hC.finite_roots.mem_toFinset.2 hx), hp⟩)
      refine ⟨fun h => ?_, fun _ h => ?_, fun h => absurd h hp⟩
      · rcases hne.lt_or_gt with h' | h' <;> nlinarith
      · by_contra h'
        have : φ (p x) ≤ -1 := by omega
        nlinarith
  have hfβ : f β = D := by simp [hf, hpβ, hgβ]
  have hfδ : f δ = D := by simp [hf, hpδ, hgδ]
  have key : ∀ γ, f γ = D → p γ = 0 → ∀ x ∈ C.roots, ∀ y ∈ C.roots, 0 < f x → 0 < f y →
      γ ≠ x + y := by
    rintro _ hfγ hpγ x hx y hy hfx hfy rfl
    rw [map_add] at hfγ hpγ
    by_cases hp : p x = 0
    · have := (hcase x hx).2.2 hp hfx
      omega
    · have hq : p y ≠ 0 := fun h => hp (by rwa [h, add_zero] at hpγ)
      have h1 := (hcase x hx).2.1 hp hfx
      have h2 := (hcase y hy).2.1 hq hfy
      have := congrArg φ hpγ
      rw [map_add, map_zero] at this
      omega
  exact exists_foldr_rootReflection_single hC f (fun x hx => (hcase x hx).1) hβ hδ
    (hfβ ▸ hD0) (hfδ ▸ hD0) fun x hx y hy h h' =>
    ⟨key β hfβ hpβ x hx y hy h h', key δ hfδ hpδ x hx y hy h h'⟩

end GarsideBaxter
