/-
Graded maps between complexes with one tower that keep one class from being torsion.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.LocalMap
import Canon.Lemmas.HeegaardFloer.Involutive.Localized
import Canon.Lemmas.HeegaardFloer.Involutive.Sandwich

/-!
# Maps between towers

In a graded complex whose homology localises at `U` to one tower two homogeneous cycles that no
power of `U` bounds agree, after multiplication by powers of `U`, up to a boundary.  So a
homogeneous chain map between two such complexes that keeps one cycle from being torsion is
bijective on homology up to torsion, and with a homotopy with the maps `ι` it is a local map.

## Main results

* `FloerTheory.InvolutiveCobordism.exists_pow_sub_mem_range`: the uniqueness of the tower.
* `FloerTheory.InvolutiveCobordism.isLocalMap_of_nontorsion`: the local map.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.Involutive HeegaardFloer.PolynomialHomology
  HeegaardFloer.InvolutiveCone
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FloerTheory.InvolutiveCobordism

private abbrev Λ := Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))

/-- The homology of the complex localises at `U` to one tower. -/
abbrev HasOneTower {B : Type*} (U δ : Module.End (ZMod 2) (B →₀ ZMod 2)) : Prop :=
  Nonempty (LocalizedModule (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))
    (polynomialHomology U δ) ≃ₗ[(ZMod 2)[X]]
      Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))

variable {B B' : Type*} {U δ : Module.End (ZMod 2) (B →₀ ZMod 2)}
  {U' δ' : Module.End (ZMod 2) (B' →₀ ZMod 2)} {gr : B → ℤ} {gr' : B' → ℤ}

/-- A polynomial times the class of a cycle is the class of the polynomial in `U` applied to it. -/
theorem smul_cycleClass (h : Commute U δ) (P : (ZMod 2)[X]) (v : B →₀ ZMod 2) (hv : δ v = 0) :
    ∃ hP : δ (aeval U P v) = 0,
      P • cycleClass h v hv = cycleClass h (aeval U P v) hP := by
  refine ⟨by rw [← Module.End.mul_apply, ← (aeval_commute h P).eq, Module.End.mul_apply, hv,
    map_zero], congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
  exact (Module.AEval.of_aeval_smul (R := ZMod 2) (M := B →₀ ZMod 2) (a := U) P v).symm

/-- Two classes of the tower have non-zero multiples that agree. -/
theorem exists_smul_eq (he : HasOneTower U δ) (h : Commute U δ) {a b : B →₀ ZMod 2}
    (ha : δ a = 0) (hb : δ b = 0) (hnb : ∀ n : ℕ, (U ^ n) b ∉ LinearMap.range δ) :
    ∃ P Q : (ZMod 2)[X], P ≠ 0 ∧ P • cycleClass h a ha = Q • cycleClass h b hb := by
  obtain ⟨e⟩ := he
  have hne : ∀ (v : B →₀ ZMod 2) (hv : δ v = 0), (∀ n : ℕ, (U ^ n) v ∉ LinearMap.range δ) →
      e (LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) _
        (cycleClass h v hv)) ≠ 0 := fun v hv hn h0 => by
    obtain ⟨n, h'⟩ := (mk_eq_zero_iff _).1 ((LinearEquiv.map_eq_zero_iff e).1 h0)
    rw [pow_smul_cycleClass, cycleClass_eq_zero] at h'
    exact hn n h'
  obtain ⟨⟨p, m⟩, hp⟩ := IsLocalization.surj
    (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))
    (e (LocalizedModule.mkLinearMap _ _ (cycleClass h a ha)))
  obtain ⟨⟨q, n⟩, hq⟩ := IsLocalization.surj
    (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))
    (e (LocalizedModule.mkLinearMap _ _ (cycleClass h b hb)))
  have hX : ∀ u : Submonoid.powers (Polynomial.X : (ZMod 2)[X]), (u : (ZMod 2)[X]) ≠ 0 := by
    rintro ⟨_, i, rfl⟩
    exact pow_ne_zero i Polynomial.X_ne_zero
  have hq0 : q ≠ 0 := fun h0 => hne b hb hnb <| by
    rw [h0, map_zero] at hq
    exact (IsUnit.mul_left_eq_zero (IsLocalization.map_units Λ n)).1 hq
  have key : LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) _
      ((q * m) • cycleClass h a ha - (p * n) • cycleClass h b hb) = 0 := by
    refine (LinearEquiv.map_eq_zero_iff e).1 ?_
    rw [map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, Algebra.smul_def,
      Algebra.smul_def, map_mul, map_mul, mul_assoc, mul_assoc,
      mul_comm (algebraMap _ Λ (m : (ZMod 2)[X])), hp, mul_comm (algebraMap _ Λ (n : (ZMod 2)[X])),
      hq, mul_comm, sub_self]
  obtain ⟨r, hr⟩ := (mk_eq_zero_iff _).1 key
  rw [smul_sub, smul_smul, smul_smul, sub_eq_zero] at hr
  exact ⟨_, _, mul_ne_zero (pow_ne_zero r Polynomial.X_ne_zero) (mul_ne_zero hq0 (hX m)), hr⟩

/-- The part of one degree of a polynomial in `U` applied to a homogeneous vector is one term. -/
theorem filter_aeval (hU : IsHomogeneous gr gr (-2) U) {k : ℤ} {v : B →₀ ZMod 2}
    (hv : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k}) (P : (ZMod 2)[X]) (D : ℤ) :
    ((aeval U P v).filter fun b => gr b = D) = 0 ∨
      ∃ i : ℕ, D = k - 2 * i ∧ ((aeval U P v).filter fun b => gr b = D) = P.coeff i • (U ^ i) v := by
  classical
  have hterm : ∀ j : ℕ, ((P.coeff j • (U ^ j) v).filter fun b => gr b = D) =
      if D = k - 2 * j then P.coeff j • (U ^ j) v else 0 := fun j => by
    have hs := Submodule.smul_mem _ (P.coeff j) (pow_mem_supported hU hv j)
    split_ifs with hj
    · exact (Finsupp.filter_eq_self_iff _ _).2 fun b hb =>
        ((Finsupp.mem_supported _ _).1 hs (Finsupp.mem_support_iff.2 hb)).trans hj.symm
    · refine (Finsupp.filter_eq_zero_iff _ _).2 fun b hb => ?_
      by_contra hb0
      exact hj (hb.symm.trans ((Finsupp.mem_supported _ _).1 hs (Finsupp.mem_support_iff.2 hb0)))
  have hsum : ((aeval U P v).filter fun b => gr b = D) =
      ∑ j ∈ Finset.range (P.natDegree + 1), if D = k - 2 * j then P.coeff j • (U ^ j) v else 0 := by
    rw [aeval_eq_sum_range, LinearMap.sum_apply, Finsupp.filter_sum]
    exact Finset.sum_congr rfl fun j _ => hterm j
  by_cases h : ∃ i ∈ Finset.range (P.natDegree + 1), D = k - 2 * (i : ℤ)
  · obtain ⟨i, hi, hD⟩ := h
    refine Or.inr ⟨i, hD, ?_⟩
    rw [hsum, Finset.sum_eq_single_of_mem i hi fun j _ hji => if_neg fun e => hji (by omega),
      if_pos hD]
  · exact Or.inl (hsum.trans (Finset.sum_eq_zero fun j hj => if_neg fun e => h ⟨j, hj, e⟩))

/-- **One tower**: homogeneous cycles that are not torsion agree after powers of `U`. -/
theorem exists_pow_sub_mem_range (he : HasOneTower U δ) (h : Commute U δ)
    (hU : IsHomogeneous gr gr (-2) U) (hd : IsHomogeneous gr gr (-1) δ) {k l : ℤ}
    {a b : B →₀ ZMod 2} (ha : δ a = 0) (hb : δ b = 0)
    (has : a ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | gr x = k})
    (hbs : b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | gr x = l})
    (hna : ∀ n : ℕ, (U ^ n) a ∉ LinearMap.range δ) (hnb : ∀ n : ℕ, (U ^ n) b ∉ LinearMap.range δ) :
    ∃ i j : ℕ, (U ^ i) a - (U ^ j) b ∈ LinearMap.range δ := by
  classical
  obtain ⟨P, Q, hP, hPQ⟩ := exists_smul_eq he h ha hb hnb
  obtain ⟨hPa, ea⟩ := smul_cycleClass h P a ha
  obtain ⟨hQb, eb⟩ := smul_cycleClass h Q b hb
  rw [ea, eb] at hPQ
  have hmem : aeval U P a - aeval U Q b ∈ LinearMap.range δ :=
    (mem_span_range h).1 (by
      have := (Submodule.Quotient.eq _).1 hPQ
      simpa [Submodule.submoduleOf, map_sub] using this)
  obtain ⟨w, hw⟩ := hmem
  obtain ⟨i, hi⟩ : ∃ i, P.coeff i ≠ 0 :=
    ⟨P.natDegree, by rw [Polynomial.coeff_natDegree]; exact leadingCoeff_ne_zero.2 hP⟩
  have hi1 : P.coeff i = 1 := by
    generalize P.coeff i = r at hi
    revert r
    decide
  have hw' : ((aeval U P a).filter fun x => gr x = k - 2 * i) -
      ((aeval U Q b).filter fun x => gr x = k - 2 * i) ∈ LinearMap.range δ := by
    rw [← Finsupp.filter_sub, ← hw]
    exact ⟨w.filter fun x => gr x = k - 2 * i + 1, by rw [filter_map hd, add_neg_cancel_right]⟩
  have hPi : ((aeval U P a).filter fun x => gr x = k - 2 * i) = (U ^ i) a := by
    rcases filter_aeval hU has P (k - 2 * i) with h0 | ⟨i', hi', he'⟩
    · exfalso
      rw [aeval_eq_sum_range, LinearMap.sum_apply, Finsupp.filter_sum,
        Finset.sum_eq_single i] at h0
      · have hf : ((U ^ i) a).filter (fun x => gr x = k - 2 * i) = (U ^ i) a :=
          (Finsupp.filter_eq_self_iff _ _).2 fun x hx =>
            (Finsupp.mem_supported _ _).1 (pow_mem_supported hU has i)
              (Finsupp.mem_support_iff.2 hx)
        rw [LinearMap.smul_apply, hi1, one_smul, hf] at h0
        exact hna i (h0 ▸ zero_mem _)
      · intro j _ hji
        refine (Finsupp.filter_eq_zero_iff _ _).2 fun x hx => ?_
        by_contra hx0
        have := (Finsupp.mem_supported _ _).1
          (Submodule.smul_mem _ (P.coeff j) (pow_mem_supported hU has j))
          (Finsupp.mem_support_iff.2 hx0)
        simp only [Set.mem_ofPred_eq] at this
        omega
      · intro hni
        rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hni
        exact absurd (coeff_eq_zero_of_natDegree_lt hni) hi
    · obtain rfl : i' = i := by omega
      rw [he', hi1, one_smul]
  rw [hPi] at hw'
  rcases filter_aeval hU hbs Q (k - 2 * i) with h0 | ⟨j, -, he'⟩
  · rw [h0, sub_zero] at hw'
    exact absurd hw' (hna i)
  · rw [he'] at hw'
    rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) (Q.coeff j) with hj | hj
    · rw [hj, zero_smul, sub_zero] at hw'
      exact absurd hw' (hna i)
    · rw [hj, one_smul] at hw'
      exact ⟨i, j, hw'⟩

/-- A property of cycles that adds and holds for homogeneous ones holds for all. -/
theorem induction_homogeneous (hd : IsHomogeneous gr gr (-1) δ) (p : (B →₀ ZMod 2) → Prop)
    (h0 : p 0) (hadd : ∀ u v, δ u = 0 → δ v = 0 → p u → p v → p (u + v))
    (hhom : ∀ (k : ℤ) (v : B →₀ ZMod 2), δ v = 0 →
      v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | gr x = k} → p v)
    {v : B →₀ ZMod 2} (hv : δ v = 0) : p v := by
  classical
  suffices key : ∀ (s : Finset ℤ) (w : B →₀ ZMod 2), δ w = 0 → (∀ b ∈ w.support, gr b ∈ s) → p w
    from key (v.support.image gr) v hv fun b hb => Finset.mem_image_of_mem gr hb
  intro s
  induction s using Finset.induction with
  | empty =>
    intro w _ hs
    obtain rfl : w = 0 := Finsupp.support_eq_empty.1
      (Finset.eq_empty_of_forall_notMem fun b hb => by simpa using hs b hb)
    exact h0
  | insert k s _ ih =>
    intro w hw hs
    have h₁ : δ (w.filter fun b => gr b = k) = 0 := by
      rw [filter_map hd, hw, Finsupp.filter_zero]
    have h₂ : δ (w.filter fun b => gr b ≠ k) = 0 := by
      have := congrArg δ (Finsupp.filter_add_filter_not w fun b => gr b = k)
      rwa [map_add, h₁, zero_add, hw] at this
    rw [← Finsupp.filter_add_filter_not w fun b => gr b = k]
    refine hadd _ _ h₁ h₂ (hhom k _ h₁ ((Finsupp.mem_supported' _ _).2 fun b hb =>
      Finsupp.filter_apply_neg _ _ hb)) (ih _ h₂ fun b hb => ?_)
    rw [Finsupp.support_filter, Finset.mem_filter] at hb
    exact (Finset.mem_insert.1 (hs b hb.1)).resolve_left hb.2

/-- The cycles that a power of `U` makes boundaries are closed under sums. -/
theorem exists_pow_add_mem_range (hU : Commute U δ) {u v : B →₀ ZMod 2}
    (hu : ∃ n : ℕ, (U ^ n) u ∈ LinearMap.range δ) (hv : ∃ n : ℕ, (U ^ n) v ∈ LinearMap.range δ) :
    ∃ n : ℕ, (U ^ n) (u + v) ∈ LinearMap.range δ := by
  obtain ⟨n, hn⟩ := hu
  obtain ⟨m, hm⟩ := hv
  refine ⟨n + m, ?_⟩
  rw [map_add]
  refine add_mem ?_ ?_
  · rw [add_comm, pow_add, Module.End.mul_apply]
    exact LocalMap.pow_apply_mem_range hU m hn
  · rw [pow_add, Module.End.mul_apply]
    exact LocalMap.pow_apply_mem_range hU n hm

/-- A homogeneous map carries the part of one degree to that of the degree moved by its own. -/
theorem filter_map_of_isHomogeneous {f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)} {t : ℤ}
    (hf : IsHomogeneous gr gr' t f) (k : ℤ) (v : B →₀ ZMod 2) :
    f (v.filter fun b => gr b = k) = (f v).filter fun b => gr' b = k + t := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add a b ha hb => simp only [Finsupp.filter_add, map_add, ha, hb]
  | single b r =>
    have hs := Cone.map_mem_supported hf
      (Finsupp.single_mem_supported (ZMod 2) r (show b ∈ {x | gr x = gr b} from rfl))
    by_cases hb : gr b = k
    · rw [Finsupp.filter_single_of_pos (fun x => gr x = k) hb, (Finsupp.filter_eq_self_iff _ _).2]
      exact fun q hq => by
        rw [← hb]; exact (Finsupp.mem_supported _ _).1 hs (Finsupp.mem_support_iff.2 hq)
    · rw [Finsupp.filter_single_of_neg (fun x => gr x = k) hb, map_zero, eq_comm,
        Finsupp.filter_eq_zero_iff]
      intro q hq
      by_contra hne
      have := (Finsupp.mem_supported _ _).1 hs (Finsupp.mem_support_iff.2 hne)
      simp only [Set.mem_ofPred_eq] at this
      omega

/-- A vector is the sum of its homogeneous parts. -/
theorem sum_filter_degree (gr : B → ℤ) (v : B →₀ ZMod 2) :
    ∑ k ∈ v.support.image gr, v.filter (fun b => gr b = k) = v := by
  classical
  ext b
  rw [Finsupp.finsetSum_apply]
  by_cases hb : v b = 0
  · rw [hb]
    exact Finset.sum_eq_zero fun k _ => by rw [Finsupp.filter_apply, hb, ite_self]
  · exact (Finset.sum_eq_single_of_mem (gr b)
      (Finset.mem_image_of_mem gr (Finsupp.mem_support_iff.2 hb))
      fun k _ hk => Finsupp.filter_apply_neg (fun b => gr b = k) v (Ne.symm hk)).trans
      (Finsupp.filter_apply_pos (fun x => gr x = gr b) v rfl)

variable {ι : Module.End (ZMod 2) (B →₀ ZMod 2)} {ι' : Module.End (ZMod 2) (B' →₀ ZMod 2)}
  {t : ℤ} {f K : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}

/-- **A local map from one class**: between complexes with one tower a homogeneous chain map that
commutes with the maps `ι` up to a homogeneous homotopy and carries some cycle to one that is not
torsion is a local map. -/
theorem isLocalMap_of_nontorsion (he : HasOneTower U δ) (he' : HasOneTower U' δ')
    (hU : Commute U δ) (hU' : Commute U' δ') (hUgr : IsHomogeneous gr gr (-2) U)
    (hU'gr : IsHomogeneous gr' gr' (-2) U') (hδgr : IsHomogeneous gr gr (-1) δ)
    (hδ'gr : IsHomogeneous gr' gr' (-1) δ') (hfU : ∀ v, f (U v) = U' (f v))
    (hfδ : ∀ v, f (δ v) = δ' (f v)) (hKU : ∀ v, K (U v) = U' (K v))
    (hK : ∀ v, f (ι v) + ι' (f v) = δ' (K v) + K (δ v)) (hf : IsHomogeneous gr gr' t f)
    (hKh : IsHomogeneous gr gr' (t + 1) K) {x : B →₀ ZMod 2} (hx : δ x = 0)
    (hnt : ∀ n : ℕ, (U' ^ n) (f x) ∉ LinearMap.range δ') :
    LocalMap.IsLocalMap U δ ι gr U' δ' ι' gr' t f K := by
  classical
  have hfc : ∀ v, δ v = 0 → δ' (f v) = 0 := fun v hv => by rw [← hfδ, hv, map_zero]
  obtain ⟨k₀, a, ha, has, hfa⟩ : ∃ (k : ℤ) (a : B →₀ ZMod 2), δ a = 0 ∧
      a ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k} ∧
      ∀ n : ℕ, (U' ^ n) (f a) ∉ LinearMap.range δ' := by
    by_contra hno
    push Not at hno
    obtain ⟨n, hn⟩ := induction_homogeneous hδgr (fun v => ∃ n, (U' ^ n) (f v) ∈ LinearMap.range δ')
      ⟨0, by simp⟩ (fun u v _ _ ⟨n, hn⟩ ⟨m, hm⟩ => ⟨n + m, by
        rw [map_add, map_add]
        refine add_mem ?_ ?_
        · rw [add_comm, pow_add, Module.End.mul_apply]
          exact LocalMap.pow_apply_mem_range hU' m hn
        · rw [pow_add, Module.End.mul_apply]
          exact LocalMap.pow_apply_mem_range hU' n hm⟩)
      (fun k v hv hvs => hno k v hv hvs) hx
    exact hnt n hn
  have hna : ∀ n : ℕ, (U ^ n) a ∉ LinearMap.range δ := fun n hn =>
    hfa n (by rw [← LocalMap.map_pow hfU]; exact LocalMap.map_mem_range hfδ hn)
  have hinj : ∀ (k : ℤ) (v : B →₀ ZMod 2), δ v = 0 →
      v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k} →
      ∀ n : ℕ, (U' ^ n) (f v) ∈ LinearMap.range δ' → ∃ m : ℕ, (U ^ m) v ∈ LinearMap.range δ := by
    intro k v hv hvs n hn
    by_contra hno
    push Not at hno
    obtain ⟨i, j, hij⟩ := exists_pow_sub_mem_range he hU hUgr hδgr hv ha hvs has hno hna
    have h := LocalMap.pow_apply_mem_range hU' n (LocalMap.map_mem_range hfδ hij)
    rw [map_sub, LocalMap.map_pow hfU, LocalMap.map_pow hfU, map_sub, ← Module.End.mul_apply,
      ← Module.End.mul_apply, ← pow_add, ← pow_add] at h
    have h₁ : (U' ^ (n + i)) (f v) ∈ LinearMap.range δ' := by
      rw [add_comm, pow_add, Module.End.mul_apply]
      exact LocalMap.pow_apply_mem_range hU' i hn
    exact hfa (n + j) ((Submodule.sub_mem_iff_right _ h₁).1 h)
  refine
    { map_U := hfU, homotopy_U := hKU, map_δ := hfδ, homotopy := hK, homogeneous := hf,
      homogeneous_homotopy := hKh, injective := fun v hv n hn => ?_, surjective := fun y hy => ?_ }
  · obtain ⟨w, hw⟩ := LocalMap.pow_apply_mem_range hU' 0 hn
    rw [← sum_filter_degree gr v]
    refine Finset.sum_induction _ (fun z => ∃ m : ℕ, (U ^ m) z ∈ LinearMap.range δ)
      (fun _ _ => exists_pow_add_mem_range hU) ⟨0, by simp⟩ fun k _ =>
        hinj k _ (by rw [filter_map hδgr, hv, Finsupp.filter_zero])
          ((Finsupp.mem_supported' _ _).2 fun b hb => Finsupp.filter_apply_neg _ _ hb) n ?_
    refine ⟨w.filter fun b => gr' b = k + t - 2 * n + 1, ?_⟩
    rw [filter_map hδ'gr, add_neg_cancel_right, hw, pow_zero, Module.End.one_apply,
      ← LocalMap.map_pow hfU, ← LocalMap.map_pow hfU]
    have hpow : ∀ (m : ℕ) (z : B →₀ ZMod 2), (U ^ m) (z.filter fun b => gr b = k) =
        ((U ^ m) z).filter fun b => gr b = k - 2 * m := by
      intro m
      induction m with
      | zero => intro z; simp
      | succ m ih =>
        intro z
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, filter_map hUgr]
        simp only [Nat.cast_add, Nat.cast_one, show k - 2 * (m : ℤ) + -2 = k - 2 * (m + 1) by ring]
    rw [hpow, filter_map_of_isHomogeneous hf]
    simp only [show k + t - 2 * (n : ℤ) = k - 2 * n + t by ring]
  · refine induction_homogeneous hδ'gr (fun y => ∃ (m : ℕ) (x : B →₀ ZMod 2), δ x = 0 ∧
      (U' ^ m) y - f x ∈ LinearMap.range δ') ⟨0, 0, map_zero δ, by simp⟩ ?_ ?_ hy
    · rintro u v - - ⟨m, x₁, hx₁, h₁⟩ ⟨m', x₂, hx₂, h₂⟩
      refine ⟨m + m', (U ^ m') x₁ + (U ^ m) x₂, by rw [map_add, pow_apply_cycle hU hx₁,
        pow_apply_cycle hU hx₂, add_zero], ?_⟩
      have e₁ : (U' ^ (m + m')) u - f ((U ^ m') x₁) = (U' ^ m') ((U' ^ m) u - f x₁) := by
        rw [map_sub, LocalMap.map_pow hfU, add_comm m, pow_add, Module.End.mul_apply]
      have e₂ : (U' ^ (m + m')) v - f ((U ^ m) x₂) = (U' ^ m) ((U' ^ m') v - f x₂) := by
        rw [map_sub, LocalMap.map_pow hfU, pow_add, Module.End.mul_apply]
      rw [map_add, map_add, add_sub_add_comm, e₁, e₂]
      exact add_mem (LocalMap.pow_apply_mem_range hU' _ h₁) (LocalMap.pow_apply_mem_range hU' _ h₂)
    · intro l y hy hys
      by_cases hyt : ∃ m : ℕ, (U' ^ m) y ∈ LinearMap.range δ'
      · obtain ⟨m, hm⟩ := hyt
        exact ⟨m, 0, map_zero δ, by rwa [map_zero, sub_zero]⟩
      · push Not at hyt
        obtain ⟨i, j, hij⟩ := exists_pow_sub_mem_range he' hU' hU'gr hδ'gr hy (hfc a ha) hys
          (Cone.map_mem_supported hf has) hyt hfa
        exact ⟨i, (U ^ j) a, pow_apply_cycle hU ha j, by rwa [LocalMap.map_pow hfU]⟩

end FloerTheory.InvolutiveCobordism
