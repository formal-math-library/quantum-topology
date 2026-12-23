/-
The strata of the algebra of a cap along the last red strand at the two ends.
-/
import Canon.FoamCategories.Webster.Proofs.StratumSplit
import Canon.Lemmas.FloerLinks.Webster.Moves.ArcLabels
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxModule

/-!
# The extreme strata of the algebra of a cap

With all black strands between the two red strands of a cap the box idempotent generates and its
corner is the field, so this stratum is semisimple. As the stratum is the block of the lowest
weight of the left red strand alone, that block is semisimple, and so is the stratum in which all
black strands are on the right of both red strands, the block of the lowest weight of the right
one.

## Main results

* `FloerLinks.Webster.isSemisimpleRing_lowestBlock`: the lowest block of one red strand.
* `FloerLinks.Webster.isSemisimpleRing_quotient_rankIdeal`: the last stratum of a cap.
-/

noncomputable section

universe u v

open QuantumGroup KLR KLR.CupCap
open scoped TensorProduct Pointwise

namespace FloerLinks.Webster

section Criterion

variable {R : Type*} [Ring R] {f : R}

/-- A ring is semisimple if it is generated as an ideal by an element `f` such that `f` is a
left multiple of each element `f p f` other than zero. -/
theorem isSemisimpleRing_of_generating
    (hdiv : ∀ p, f * p * f = 0 ∨ ∃ q, q * (f * p * f) = f)
    (hgen : (1 : R) ∈ TwoSidedIdeal.span {f}) : IsSemisimpleRing R := by
  -- `Rf` is zero or simple
  set S := Submodule.span R {f}
  have hS : ∀ N : Submodule R R, N ≤ S → N = ⊥ ∨ N = S := fun N hN => by
    refine or_iff_not_imp_left.2 fun hne => le_antisymm hN ?_
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff N).1 hne
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 (hN hx)
    rw [smul_eq_mul] at hy
    obtain ⟨p, hp⟩ : ∃ p, f * p * x ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      refine hx0 ?_
      have hzero : ∀ z ∈ AddSubgroup.closure ((Set.univ : Set R) * ({f} : Set R) * Set.univ),
          z * x = 0 := fun z hz => by
        induction hz using AddSubgroup.closure_induction with
        | mem z hz =>
          obtain ⟨_, ⟨a, -, c, hc, rfl⟩, b, -, rfl⟩ := hz
          rw [Set.mem_singleton_iff] at hc
          subst c
          simp only [mul_assoc] at h ⊢
          rw [h, mul_zero]
        | zero => rw [zero_mul]
        | add a b _ _ ha hb => rw [add_mul, ha, hb, add_zero]
        | neg a _ ha => rw [neg_mul, ha, neg_zero]
      rw [← one_mul x, hzero 1 (TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1 hgen)]
    rcases hdiv (p * y) with h | ⟨q, hq⟩
    · refine absurd ?_ hp
      rw [← hy, ← mul_assoc, mul_assoc f p y]
      exact h
    · refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_)
      rw [← hq, show q * (f * (p * y) * f) = (q * f * p) • x by
        rw [smul_eq_mul, ← hy]; simp only [mul_assoc]]
      exact N.smul_mem _ hx
  have hss : IsSemisimpleModule R S := by
    by_cases h0 : S = ⊥
    · have : Subsingleton S := by rw [h0]; infer_instance
      exact IsSemisimpleModule.of_sSup_simples_eq_top (Subsingleton.elim _ _)
    · have := isSimpleModule_iff_isAtom.2 (⟨h0, fun N hN =>
        (hS N hN.le).resolve_right hN.ne⟩ : IsAtom S)
      infer_instance
  -- and its translates span
  let p : R → Submodule R R := fun b =>
    LinearMap.range ((LinearMap.toSpanSingleton R R b).comp S.subtype)
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' (p := p)
    (fun b => IsSemisimpleModule.range _) (Submodule.eq_top_iff'.2 fun x => ?_)
  have h1 : (1 : R) ∈ ⨆ b, p b := by
    suffices key : ∀ z ∈ AddSubgroup.closure ((Set.univ : Set R) * ({f} : Set R) * Set.univ),
        z ∈ ⨆ b, p b from key 1 (TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1 hgen)
    intro z h
    induction h using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨_, ⟨a, -, c, hc, rfl⟩, b, -, rfl⟩ := hz
      rw [Set.mem_singleton_iff] at hc
      subst c
      exact Submodule.mem_iSup_of_mem b
        ⟨⟨a * f, Submodule.mem_span_singleton.2 ⟨a, rfl⟩⟩, rfl⟩
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | neg a _ ha => exact neg_mem ha
  simpa using Submodule.smul_mem _ x h1

/-- The criterion at the corner of an idempotent. -/
theorem isSemisimpleRing_corner {E : R} (hE : IsIdempotentElem E) (hEf : E * f = f)
    (hfE : f * E = f)
    (hdiv : ∀ p, f * p * f = 0 ∨ ∃ q, q * (f * p * f) = f)
    (hgen : E ∈ TwoSidedIdeal.span {f}) : IsSemisimpleRing hE.Corner := by
  have hmem : ∀ z, E * z * E ∈ Subsemigroup.corner E := fun z =>
    (Subsemigroup.mem_corner_iff hE).2 ⟨by simp only [← mul_assoc, hE.eq],
      by simp only [mul_assoc, hE.eq]⟩
  have hmemf : f ∈ Subsemigroup.corner E := (Subsemigroup.mem_corner_iff hE).2 ⟨hEf, hfE⟩
  let f' : hE.Corner := ⟨f, hmemf⟩
  refine isSemisimpleRing_of_generating (f := f') (fun p => ?_) ?_
  · rcases hdiv p.1 with h | ⟨q, hq⟩
    · exact Or.inl (Subtype.ext h)
    · refine Or.inr ⟨⟨_, hmem q⟩, Subtype.ext ?_⟩
      show E * q * E * (f * p.1 * f) = f
      calc E * q * E * (f * p.1 * f) = E * q * ((E * f) * p.1 * f) := by simp only [mul_assoc]
        _ = f := by rw [hEf, mul_assoc E, hq, hEf]
  · have key : ∃ z ∈ TwoSidedIdeal.span {f'}, z.1 = E * E * E := by
      have h := TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1 hgen
      refine AddSubgroup.closure_induction
        (p := fun u _ => ∃ z ∈ TwoSidedIdeal.span {f'}, z.1 = E * u * E) (fun u hu => ?_)
        ⟨0, zero_mem _, by rw [mul_zero, zero_mul]; rfl⟩ (fun u v _ _ hu hv => ?_) (fun u _ hu => ?_) h
      · obtain ⟨_, ⟨a, -, c, hc, rfl⟩, b, -, rfl⟩ := hu
        rw [Set.mem_singleton_iff] at hc
        subst c
        refine ⟨⟨_, hmem a⟩ * f' * ⟨_, hmem b⟩, TwoSidedIdeal.mul_mem_right _ _ _
          (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl)), ?_⟩
        show E * a * E * f * (E * b * E) = _
        calc E * a * E * f * (E * b * E) = E * a * (E * f * E) * b * E := by simp only [mul_assoc]
          _ = E * (a * f * b) * E := by rw [hEf, hfE]; simp only [mul_assoc]
      · obtain ⟨y, hy, hy'⟩ := hu
        obtain ⟨z, hz, hz'⟩ := hv
        exact ⟨y + z, add_mem hy hz, by
          show y.1 + z.1 = _
          rw [hy', hz', mul_add, add_mul]⟩
      · obtain ⟨y, hy, hy'⟩ := hu
        exact ⟨-y, neg_mem hy, by
          show -y.1 = _
          rw [hy', mul_neg, neg_mul]⟩
    obtain ⟨z, hz, hz'⟩ := key
    rwa [show (1 : hE.Corner) = z from Subtype.ext (by
      show E = z.1
      rw [hz', hE.eq, hE.eq])]

end Criterion

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- **The lowest block of one red strand is semisimple.** -/
theorem isSemisimpleRing_lowestBlock (hQ : IsParameterPolynomials C Q) (hC : C.IsFiniteType)
    {w : List I} (hw : C.IsLongestWord w) (lam : I → ℕ) :
    IsSemisimpleRing (TensorProductAlgebra Q (fun _ : Fin 1 => lam) (content C w lam)) := by
  have : Fact (IsParameterPolynomials C Q) := ⟨hQ⟩
  classical
  set n : Fin (0 + 2) → I → ℕ := ![lam, dualWeight C w lam]
  set g := content C w lam
  have hB := hasLastRedBases n hQ g
  set S := lastRedStratification Q n hB
  obtain ⟨t, t0, t1, tl, hsplit⟩ := exists_boxTriple C Q w lam
  obtain ⟨-, -, hne⟩ := boxCorner_deg C Q w lam hC hw t0 t1 tl hsplit
  have hcorner := exists_boxIdem_mul_eq_smul C Q w lam hC hw t0 t1 tl hsplit
  obtain ⟨ι, _, _, a, b, δ, hab, hba, hsum, hP⟩ := hsplit
  obtain ⟨j, -⟩ := ((hasEnds_dividedFactor C (boxList C w lam)).mem hP).2.1
  set bE := boxElt C Q w lam with hbE
  set et := TensorProductAlgebra.idem Q n t
  have hbj : b j * a j = bE := (hba j j).trans (if_pos rfl)
  have hta : et * a j = a j := by
    rw [← hsum]
    erw [Finset.sum_mul]
    simp only [mul_assoc, hba, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (hab j).2.2.1
  have hbt : b j * et = b j := by
    rw [← hsum]
    erw [Finset.mul_sum]
    simp only [← mul_assoc, hba, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (hab j).2.2.2
  -- the stratum of the triples with every black strand between the red strands
  let q : Fin S.length := ⟨0, Nat.succ_pos _⟩
  let π := Ideal.Quotient.mk (S.ideal q)
  have hlast : ∀ u : StendhalTriple n g, lastBlockCount n u = 0 ↔
      (u.kappa 1 : ℕ) = Multiset.card g := fun u => by
    have := (u.kappa 1).isLt
    show Multiset.card g - (u.kappa 1 : ℕ) = 0 ↔ _
    omega
  set E := Ranked.rankIdem (TensorProductAlgebra.idem Q n) (lastBlockCount n (ν := g)) 0 with hE0
  have horth := orthogonalIdempotents_idem Q n (ν := g)
  have hEt : E * et = et := by
    rw [hE0, Ranked.rankIdem]
    erw [Finset.sum_mul]
    exact (Finset.sum_eq_single_of_mem t (Finset.mem_filter.2 ⟨Finset.mem_univ t, (hlast t).2 t1⟩)
      fun u _ hu => horth.ortho hu).trans (horth.idem t)
  have htE : et * E = et := Ranked.mul_rankIdem horth ((hlast t).2 t1)
  set f := a j * b j with hf'
  have hf : f * f = f := by
    calc f * f = a j * (b j * a j) * b j := by rw [hf']; simp only [mul_assoc]
      _ = f := by rw [hbj, (hab j).2.2.1]
  have hEf : E * f = f := by rw [hf', ← hta, ← mul_assoc, ← mul_assoc, hEt]
  have hfE : f * E = f := by rw [hf', ← hbt, mul_assoc, mul_assoc, htE]
  have hdiv : ∀ p, ∃ r : k, f * p * f = r • f := fun p => by
    obtain ⟨r, hr⟩ := hcorner (b j * p * a j)
    refine ⟨r, ?_⟩
    calc f * p * f = (a j * bE) * (b j * p * a j) * (bE * b j) := by
          rw [(hab j).2.2.1, (hab j).2.2.2, hf']; simp only [mul_assoc]
      _ = a j * (bE * (b j * p * a j) * bE) * b j := by simp only [mul_assoc]
      _ = r • (a j * bE * b j) := by rw [hr, mul_smul_comm, smul_mul_assoc]
      _ = r • f := by rw [(hab j).2.2.1]
  have hbEmem : bE ∈ TwoSidedIdeal.span {f} := by
    have h : bE = b j * f * a j := by
      calc bE = bE * bE := (boxElt_mul_self C Q w lam).symm
        _ = b j * f * a j := by rw [← hbj, hf']; simp only [mul_assoc]
    rw [h]
    exact TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))
  have hgen : E ∈ TwoSidedIdeal.span {f} := by
    rw [hE0, Ranked.rankIdem]
    exact Finset.sum_induction _ (· ∈ TwoSidedIdeal.span {f}) (fun _ _ => add_mem) (zero_mem _)
      fun u hu => idem_mem_of_boxTriple C Q w lam hC hw t0 t1 tl
        ⟨ι, _, _, a, b, δ, hab, hba, hsum, hP⟩ _ hbEmem u ((hlast u).1 (Finset.mem_filter.1 hu).2)
  have hgen' : π E ∈ TwoSidedIdeal.span {π f} := by
    have : TwoSidedIdeal.span {f} ≤ (TwoSidedIdeal.span {π f}).comap π :=
      TwoSidedIdeal.span_le.2 (Set.singleton_subset_iff.2 ((TwoSidedIdeal.mem_comap π).2
        (TwoSidedIdeal.subset_span rfl)))
    exact (TwoSidedIdeal.mem_comap π).1 (this hgen)
  have hmap : ∀ {x y z}, x * y = z → π x * π y = π z := fun h => by rw [← map_mul, h]
  have hss : IsSemisimpleRing (S.StratumRing q) :=
    isSemisimpleRing_corner (S.isIdempotentElem_stratumIdem q) (hmap hEf) (hmap hfE)
      (fun p => by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
        obtain ⟨r, hr⟩ := hdiv p
        rcases eq_or_ne r 0 with rfl | hr0
        · exact Or.inl (by rw [← map_mul, ← map_mul, hr, zero_smul, map_zero])
        · refine Or.inr ⟨π (r⁻¹ • f), ?_⟩
          rw [← map_mul, ← map_mul, ← map_mul, hr, smul_mul_smul_comm, hf, inv_mul_cancel₀ hr0,
            one_smul]) hgen'
  -- it is not zero
  have hbot : S.ideal q = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    have h := (TwoSidedIdeal.span_le (I := ⊥)).2 ?_ (TwoSidedIdeal.mem_asIdeal.1 hx)
    · exact (Submodule.mem_bot _).2 ((TwoSidedIdeal.mem_bot _).1 h)
    · rintro _ ⟨i, hi, -⟩
      exact absurd hi (Nat.not_lt_zero _)
  have hnt : Nontrivial (S.StratumRing q) := by
    refine ⟨⟨π f, (Subsemigroup.mem_corner_iff (S.isIdempotentElem_stratumIdem q)).2
      ⟨hmap hEf, hmap hfE⟩⟩, 0, fun h => hne ?_⟩
    have h0 : π f = 0 := congrArg Subtype.val h
    rw [Ideal.Quotient.eq_zero_iff_mem, hbot, Submodule.mem_bot] at h0
    calc bE = bE * bE := (boxElt_mul_self C Q w lam).symm
      _ = b j * f * a j := by rw [← hbj, hf']; simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  -- it is the lowest block of the left strand
  obtain ⟨κ, _, ν₁, ν₂, hν, ⟨e⟩⟩ :=
    exists_stratumRing_equiv hQ n (Multiset.toFinsupp_toMultiset g) hB q
  obtain ⟨x⟩ : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact not_subsingleton (S.StratumRing q) e.injective.subsingleton
  obtain ⟨h1, h2⟩ := hν x
  rw [Multiset.card_eq_zero.1 h2, add_zero] at h1
  have h3 := ((Pi.evalRingHom _ x).comp e.toRingHom).isSemisimpleRing_of_surjective
    ((Function.surjective_eval x).comp e.surjective)
  rw [h1, Multiset.card_eq_zero.1 h2] at h3
  have hinit : Fin.init n = fun _ : Fin 1 => lam := funext fun i => by
    fin_cases i; rfl
  rw [hinit] at h3
  let K : TensorProductAlgebra Q (fun _ : Fin 1 => n (Fin.last (0 + 1))) (0 : Multiset I) ≃ₐ[k] k :=
    (AlgEquiv.ofBijective (Algebra.ofId k _)
      (TensorProductAlgebra.algebraMap_zero_bijective Q _)).symm
  exact (((Algebra.TensorProduct.congr
    (AlgEquiv.refl (R := k) (A₁ := TensorProductAlgebra Q (fun _ : Fin 1 => lam) g)) K).trans
      (Algebra.TensorProduct.rid k k _)).toRingEquiv).isSemisimpleRing

/-- **The last stratum of the algebra of a cap is semisimple**: the quotient by the triples with
fewer than all black strands on the right of both red strands. -/
theorem isSemisimpleRing_quotient_rankIdeal (hQ : IsParameterPolynomials C Q)
    (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) (lam : I → ℕ) :
    IsSemisimpleRing (TensorProductAlgebra Q ![lam, dualWeight C w lam] (content C w lam) ⧸
      Ranked.rankIdeal (TensorProductAlgebra.idem Q ![lam, dualWeight C w lam])
        (lastBlockCount ![lam, dualWeight C w lam] (ν := content C w lam))
        (Multiset.card (content C w lam) + 1) (Multiset.card (content C w lam))) := by
  set n : Fin (0 + 2) → I → ℕ := ![lam, dualWeight C w lam]
  set g := content C w lam
  have hB := hasLastRedBases n hQ g
  set S := lastRedStratification Q n hB
  let q : Fin S.length := ⟨Multiset.card g, Nat.lt_succ_self _⟩
  show IsSemisimpleRing (_ ⧸ S.ideal q)
  have hone : S.stratumIdem q = 1 := by
    show Ideal.Quotient.mk (S.ideal q)
      (Ranked.rankIdem (TensorProductAlgebra.idem Q n) (lastBlockCount n) q) = _
    rw [← map_one (Ideal.Quotient.mk (S.ideal q)), Ideal.Quotient.mk_eq_mk_iff_sub_mem,
      ← neg_mem_iff, neg_sub]
    nth_rw 1 [← TensorProductAlgebra.sum_idem Q n]
    rw [Ranked.rankIdem, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u => lastBlockCount n u = (q : ℕ)), add_sub_cancel_left]
    refine sum_mem fun u hu => ?_
    have hlt : lastBlockCount n u < q := lt_of_le_of_ne
      (Nat.lt_succ_iff.1 (lastBlockCount_lt n u)) (Finset.mem_filter.1 hu).2
    exact StandardStratification.chainIdeal_mono _ hlt
      (Ranked.idem_mem_rankIdeal (orthogonalIdempotents_idem Q n) rfl (lastBlockCount_lt n u))
  obtain ⟨κ, _, ν₁, ν₂, hν, ⟨e⟩⟩ :=
    exists_stratumRing_equiv hQ n (Multiset.toFinsupp_toMultiset g) hB q
  have hfac : ∀ x, IsSemisimpleRing (TensorProductAlgebra Q (Fin.init n) (ν₁ x) ⊗[k]
      TensorProductAlgebra Q (fun _ : Fin 1 => n (Fin.last 1)) (ν₂ x)) := fun x => by
    obtain ⟨h1, h2⟩ := hν x
    have h0 : ν₁ x = 0 := Multiset.card_eq_zero.1 (by
      have := congrArg Multiset.card h1
      rw [Multiset.card_add, h2] at this
      simpa [q] using this)
    rw [h0, zero_add] at h1
    rw [h0, h1]
    have hlow := isSemisimpleRing_lowestBlock hQ hC hw (dualWeight C w lam)
    rw [content_dualWeight hw lam] at hlow
    exact ((Algebra.TensorProduct.congr (AlgEquiv.ofBijective (Algebra.ofId k _)
      (TensorProductAlgebra.algebraMap_zero_bijective Q _)).symm AlgEquiv.refl).trans
        (Algebra.TensorProduct.lid k _)).toRingEquiv.symm.isSemisimpleRing (R := TensorProductAlgebra Q (fun _ : Fin 1 => dualWeight C w lam) g)
  have : IsSemisimpleRing (S.StratumRing q) := e.symm.isSemisimpleRing
  let ψ : S.StratumRing q →+* (_ ⧸ S.ideal q) :=
    { toFun := Subtype.val
      map_one' := hone
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact ψ.isSemisimpleRing_of_surjective fun z =>
    ⟨⟨z, (Subsemigroup.mem_corner_iff (S.isIdempotentElem_stratumIdem q)).2
      ⟨by rw [hone, one_mul], by rw [hone, mul_one]⟩⟩, rfl⟩

end FloerLinks.Webster

end
