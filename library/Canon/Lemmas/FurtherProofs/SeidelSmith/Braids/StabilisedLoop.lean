import Canon.Braid.Stabilisation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.Passes

/-!
# The loop of a stabilised braid

Two paths of configurations lead from increasing real points to the same end.  On the first one a
point passes its two neighbours on the right; on the second one these two turn about each other, the
points on the left perform a braid, and then the order is kept.  The first path, followed by the
reverse of the second one, is a loop of the stabilised braid.

## Main results

* `SeidelSmith.HasBraid`: the braid of a loop of configurations.
* `SeidelSmith.hasBraid_stabilise`.
-/

open Set Function SymplecticKhovanov Braid UnorderedConfigurationSpace
open scoped ContDiff unitInterval

namespace SeidelSmith

variable {m : ℕ} {t : Fin m → ℝ} {β β' : BraidGroup m} {γ γ' : ℝ → Fin m → ℂ}
  {a e : UnorderedConfigurationSpace (Fin m) ℂ}

/-- The loop of configurations `p` at the points `t` is in the class of the braid `β`. -/
def HasBraid (t : Fin m → ℝ) (β : BraidGroup m) (p : Path a a) : Prop :=
  ∃ (γ : ℝ → Fin m → ℂ) (q : Path a a), IsBraidLoop t β γ ∧ HasTrace γ q ∧ p.Homotopic q

/-- A loop in the class of a braid is homotopic to the trace of each of its motions. -/
theorem HasBraid.homotopic (ht : StrictMono t) {p q : Path a a} (h : HasBraid t β p)
    (hγ : IsBraidLoop t β γ) (hq : HasTrace γ q) : p.Homotopic q := by
  obtain ⟨γ', q', h', hq', H⟩ := h
  exact H.trans (homotopic_of_isBraidLoop ht h' hγ hq' hq)

theorem HasBraid.congr {p q : Path a a} (h : HasBraid t β p) (H : q.Homotopic p) :
    HasBraid t β q := by
  obtain ⟨γ', q', h', hq', H'⟩ := h
  exact ⟨γ', q', h', hq', H.trans H'⟩

/-- A smooth loop of a braid has this braid. -/
theorem hasBraid_of_isBraidLoop (h : IsBraidLoop t β γ) {p : Path a a} (hp : HasTrace γ p) :
    HasBraid t β p :=
  ⟨γ, p, h, hp, .refl p⟩

/-- The right factor of a product runs first. -/
theorem HasBraid.mul (ht : StrictMono t) {p p' : Path a a} (h : HasBraid t β p)
    (h' : HasBraid t β' p') : HasBraid t (β * β') (p'.trans p) := by
  obtain ⟨γ, q, hγ, hq, H⟩ := h
  obtain ⟨γ', q', hγ', hq', H'⟩ := h'
  have ha : IsConfigurationOf (fun k => (t k : ℂ)) a := by
    have := hq 0
    rwa [q.source, Icc.coe_zero, hγ.1.2.1] at this
  have h0 : ∑ k, (t k : ℂ) = 0 := by
    have := (hγ.1.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2
    rwa [hγ.1.2.1] at this
  obtain ⟨γ'', hγ''⟩ := exists_isBraidLoop ht (by exact_mod_cast h0) (β * β')
  obtain ⟨q'', hq''⟩ := exists_hasTrace_loop hγ''.1 ha
  exact ⟨γ'', q'', hγ'', hq'', (H'.hcomp H).trans
    (homotopic_trans_of_isBraidLoop ht hγ hγ' hγ'' hq hq' hq'').symm⟩

open CategoryTheory in
theorem HasBraid.inv (ht : StrictMono t) {p : Path a a} (h : HasBraid t β p) :
    HasBraid t β⁻¹ p.symm := by
  obtain ⟨γ, q, hγ, hq, H⟩ := id h
  have ha : IsConfigurationOf (fun k => (t k : ℂ)) a := by
    have := hq 0
    rwa [q.source, Icc.coe_zero, hγ.1.2.1] at this
  have h0 : ∑ k, (t k : ℂ) = 0 := by
    have := (hγ.1.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2
    rwa [hγ.1.2.1] at this
  have h0' : ∑ k, t k = 0 := by exact_mod_cast h0
  obtain ⟨γ', hγ'⟩ := exists_isBraidLoop ht h0' β⁻¹
  obtain ⟨q', hq'⟩ := exists_hasTrace_loop hγ'.1 ha
  have h1 := h.mul ht (hasBraid_of_isBraidLoop hγ' hq')
  rw [mul_inv_cancel] at h1
  have h2 : (q'.trans p).Homotopic (Path.refl a) :=
    h1.homotopic ht (isBraidLoop_one ht h0') fun _ => ha
  let P : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk a := Path.Homotopic.Quotient.mk p
  let Q : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk a := Path.Homotopic.Quotient.mk q'
  have h3 : Q ≫ P = 𝟙 _ := Path.Homotopic.Quotient.eq.2 h2
  have h4 : Groupoid.inv P = Q := by
    rw [← Category.id_comp (Groupoid.inv P), ← h3, Category.assoc, Groupoid.comp_inv,
      Category.comp_id]
  exact ⟨γ', q', hγ', hq', Path.Homotopic.Quotient.eq.1 h4⟩

/-- Tuples of one configuration have the same values. -/
theorem range_eq_of_isConfigurationOf {μ μ' : Fin m → ℂ} (h : IsConfigurationOf μ a)
    (h' : IsConfigurationOf μ' a) : range μ = range μ' := by
  obtain ⟨_, h1⟩ := h
  obtain ⟨_, h2⟩ := h'
  exact congrArg points (h1.symm.trans h2)

/-- A path on which one point passes its two neighbours on the right, followed by the reverse of a
path that keeps the order. -/
theorem hasBraid_of_pass (ht : StrictMono t) (h0 : ∑ k, t k = 0) {p r : Path a e}
    (hp : HasTrace γ p) (hr : HasTrace γ' r) (hc : ContinuousOn γ (Icc 0 1))
    (hc' : ContinuousOn γ' (Icc 0 1)) (e0 : γ 0 = fun k => (t k : ℂ))
    (e0' : γ' 0 = fun k => (t k : ℂ)) {i j k : Fin m} (hij : i.val + 1 = j.val)
    (hjk : j.val + 1 = k.val) {b : Bool} (h : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ passTuples i k b)
    (h1 : (γ 1 k).re < (γ 1 i).re) (h' : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono fun l => (γ' s l).re) :
    HasBraid t (BraidGroup.mk m (FreeGroup.mk [(⟨j.val, by omega⟩, b), (⟨i.val, by omega⟩, b)]))
      (p.trans r.symm) := by
  have l0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have l1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ha : IsConfigurationOf (fun k => (t k : ℂ)) a := by
    have := hp 0
    rwa [p.source, Icc.coe_zero, e0] at this
  obtain ⟨κ, hκ, hκS, hκ1⟩ := exists_isBraidLoop_pass ht h0 hij hjk b
  obtain ⟨q, hq⟩ := exists_hasTrace_loop hκ.1 ha
  let ρ := passPerm i j k
  have e1 : γ 1 ∘ ρ = γ' 1 := by
    refine eq_of_strictMono_re (strictMono_re_of_pass hij hjk (h 1 l1) h1) (h' 1 l1) ?_
    rw [EquivLike.range_comp]
    exact range_eq_of_isConfigurationOf (p.target ▸ hp 1) (r.target ▸ hr 1)
  let δ : ℝ → Fin m → ℂ := fun s => γ' (1 - s) ∘ ρ.symm
  have hδ : HasTrace δ r.symm := hasTrace_comp_perm (γ := fun s => γ' (1 - s))
    (fun s => by simpa using hr (unitInterval.symm s)) ρ.symm
  have := contractibleSpace_passTuples i k b
  refine ⟨κ, q, hκ, hq, homotopic_of_contractibleSpace (S := passTuples i k b)
    (fun w => injective_of_mem_passTuples) (hasTrace_joinMotion hp hδ) hq ?_
    hκ.1.1.continuous.continuousOn (joinMotion_mem h ?_) hκS ?_ ?_⟩
  · refine continuousOn_joinMotion hc (continuousOn_pi.2 fun l => ?_) ?_
    · exact (continuousOn_pi.1 hc' (ρ.symm l)).comp (by fun_prop) fun s hs =>
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · simp [δ, ← e1, comp_assoc]
  · exact fun s hs => comp_mem_passTuples hij hjk (h' _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  · simp [joinMotion, hκ.1.2.1, e0]
  · rw [hκ1, joinMotion, if_neg (by norm_num)]
    simp [δ, show (1 - (2 - 1) : ℝ) = 0 by norm_num, e0', ρ]

/-- The braid on the first strands commutes with the half turn of the strands after the next. -/
theorem commute_σ_addTrivialStrands {n : ℕ} (β : BraidGroup n) :
    Commute (BraidGroup.σ (n := 2 * (n + 1)) ⟨n, by omega⟩)
      (addTrivialStrands (n + 1) (BraidGroup.inclSucc n β)) := by
  have : (MulAut.conj (BraidGroup.σ (n := 2 * (n + 1)) ⟨n, by omega⟩)).toMonoidHom.comp
      ((addTrivialStrands (n + 1)).comp (BraidGroup.inclSucc n)) =
        (addTrivialStrands (n + 1)).comp (BraidGroup.inclSucc n) := by
    refine BraidGroup.hom_ext fun i => ?_
    have h : addTrivialStrands (n + 1) (BraidGroup.inclSucc n (BraidGroup.σ i)) =
        BraidGroup.σ (n := 2 * (n + 1)) ⟨i.val, by omega⟩ := by
      simp [addTrivialStrands, BraidGroup.inclSucc]
    simp only [MonoidHom.comp_apply, h]
    exact mul_inv_eq_of_eq_mul (BraidGroup.σ_comm' (by simp only; omega))
  exact mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun this β)

/-- **The loop of a stabilised braid.**  On the path `p` the last of the first `n` points passes its
two neighbours on the right.  On the other path these two turn about each other, then the first `n`
points perform the inverse of `β`, and the path `r` keeps the order of the points. -/
theorem hasBraid_stabilise {n : ℕ} {t : Fin (2 * (n + 1)) → ℝ} (ht : StrictMono t)
    (h0 : ∑ k, t k = 0) {γ γ' : ℝ → Fin (2 * (n + 1)) → ℂ}
    {a e : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p r : Path a e} {q q' : Path a a}
    (hp : HasTrace γ p) (hr : HasTrace γ' r) (hc : ContinuousOn γ (Icc 0 1))
    (hc' : ContinuousOn γ' (Icc 0 1)) (e0 : γ 0 = fun k => (t k : ℂ))
    (e0' : γ' 0 = fun k => (t k : ℂ)) (i : Fin n) (hi : i.val + 1 = n) {b : Bool}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ passTuples ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ b)
    (h1 : (γ 1 ⟨n + 1, by omega⟩).re < (γ 1 ⟨i.val, by omega⟩).re)
    (h' : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono fun l => (γ' s l).re)
    (hq : HasBraid t (BraidGroup.mk _ (FreeGroup.mk [(⟨n, by omega⟩, b)])) q) {β : BraidGroup n}
    (hq' : HasBraid t (addTrivialStrands (n + 1) (BraidGroup.inclSucc n β))⁻¹ q') :
    HasBraid t (addTrivialStrands (n + 1) (BraidGroup.inclSucc n β *
      BraidGroup.mk (n + 1) (FreeGroup.mk [(i, b)]))) (p.trans (q.trans (q'.trans r)).symm) := by
  let S := BraidGroup.mk (2 * (n + 1)) (FreeGroup.mk [(⟨n, by omega⟩, b)])
  let B := addTrivialStrands (n + 1) (BraidGroup.inclSucc n β)
  let X := addTrivialStrands (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk [(i, b)]))
  have hSB : Commute S B := by
    cases b
    · exact (commute_σ_addTrivialStrands β).inv_left
    · exact commute_σ_addTrivialStrands β
  have H1 : HasBraid t (S * X) (p.trans r.symm) := by
    have hX : X = BraidGroup.mk _ (FreeGroup.mk [(⟨i.val, by omega⟩, b)]) := by
      cases b <;> rfl
    rw [hX, ← map_mul, FreeGroup.mul_mk]
    exact hasBraid_of_pass ht h0 hp hr hc hc' e0 e0' (j := ⟨n, by omega⟩) hi rfl h h1 h'
  have H := (hq.inv ht).mul ht ((hq'.inv ht).mul ht H1)
  rw [inv_inv, ← mul_assoc B, ← hSB.eq, mul_assoc, inv_mul_cancel_left, ← map_mul] at H
  refine H.congr ?_
  simp only [Path.trans_symm]
  exact (Path.Homotopic.trans_assoc _ _ _).symm.trans
    ((Path.Homotopic.trans_assoc _ _ _).symm.hcomp (.refl _))

end SeidelSmith
