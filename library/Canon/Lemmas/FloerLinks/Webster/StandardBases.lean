/-
A standard stratification from bases of the layers.
-/
import Canon.RepresentationTheory.Stratified.Basic
import Canon.Lemmas.Stratified.RegularFiltration
import Mathlib.LinearAlgebra.StdBasis

/-!
# Standard stratifications from bases of the layers

Let a complete family of orthogonal idempotents of a ring `A` be ranked by natural numbers, and let
`J q` be the two-sided ideal of the idempotents of rank `< q`. If for each rank `q` and each
idempotent `e z` the layer `(J (q+1) / J q) e z` is freely spanned by elements of `e t A e z`, the
`e t` of rank `q`, then every layer is projective, and the sums of the idempotents of equal rank
form a standard stratification of `A`.

## Main results

* `FloerLinks.Webster.Ranked.HasLayerBases`
* `FloerLinks.Webster.Ranked.stratification`
-/

universe u w

open MulOpposite

noncomputable section

namespace FloerLinks.Webster.Ranked

variable {A : Type u} [Ring A] {ι : Type w} [Fintype ι] (e : ι → A) (r : ι → ℕ) (n : ℕ)

/-- The sum of the idempotents of rank `q`. -/
def rankIdem (q : ℕ) : A := ∑ z with r z = q, e z

/-- The ideal of the idempotents of rank `< q`. -/
abbrev rankIdeal (q : ℕ) : Ideal A :=
  StandardStratification.chainIdeal (fun j : Fin n => rankIdem e r j) q

/-- For each rank `q` and each idempotent `e z`, elements `θ s` of `e (t s) A e z`, the `t s` of
rank `q`, span `A e w A e z` for `w` of rank `q` modulo the ideal of lower rank, freely. -/
def HasLayerBases : Prop :=
  ∀ q z, ∃ (m : ℕ) (t : Fin m → ι) (θ : Fin m → A),
    (∀ s, r (t s) = q ∧ e (t s) * θ s = θ s ∧ θ s * e z = θ s) ∧
    (∀ w a b, r w = q → ∃ c : Fin m → A,
      a * e w * b * e z - ∑ s, c s * θ s ∈ rankIdeal e r n q) ∧
    ∀ c : Fin m → A, ∑ s, c s * θ s ∈ rankIdeal e r n q →
      ∀ s, c s * e (t s) ∈ rankIdeal e r n q

variable {e r n} (horth : OrthogonalIdempotents e)

include horth

/-- The sum of the idempotents of a rank is an idempotent. -/
theorem isIdempotentElem_rankIdem (q : ℕ) : IsIdempotentElem (rankIdem e r q) :=
  horth.isIdempotentElem_sum (s := Finset.univ.filter fun z => r z = q)

/-- An idempotent of rank `q` absorbs the sum of the idempotents of rank `q`. -/
theorem mul_rankIdem {z : ι} {q : ℕ} (hz : r z = q) : e z * rankIdem e r q = e z :=
  horth.mul_sum_of_mem (by simp [hz])

/-- An idempotent of rank `q < n` lies in the ideal of rank `< q + 1`. -/
theorem idem_mem_rankIdeal {z : ι} {q : ℕ} (hz : r z = q) (hq : q < n) :
    e z ∈ rankIdeal e r n (q + 1) := by
  rw [← mul_rankIdem horth hz]
  exact Ideal.mul_mem_left _ _
    (TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨⟨q, hq⟩, Nat.lt_succ_self q, rfl⟩))

/-- With all ranks `< n`, the chain of ideals reaches the ring. -/
theorem rankIdeal_eq_top (hsum : ∑ z, e z = 1) (hr : ∀ z, r z < n) :
    rankIdeal e r n n = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← hsum]
  exact sum_mem fun z _ =>
    StandardStratification.chainIdeal_mono _ (hr z) (idem_mem_rankIdeal horth rfl (hr z))

omit horth in
/-- An element of `J (q + 1) / J q` times `e z` is a combination of the products
`a e w b e z`, `w` of rank `q`. -/
theorem mem_span_of_mem_rankIdeal {q : ℕ} {y : A} (hy : y ∈ rankIdeal e r n (q + 1)) (z : ι) :
    ∀ (P : A → Prop), P 0 → (∀ x x', P x → P x' → P (x + x')) → (∀ x, P x → P (-x)) →
      (∀ x, x ∈ rankIdeal e r n q → P x) →
      (∀ w a b, r w = q → P (a * e w * b * e z)) → P (y * e z) := by
  intro P h0 hadd hneg hlow hgen
  have hy' := TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1 (TwoSidedIdeal.mem_asIdeal.1 hy)
  clear hy
  induction hy' using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_, ⟨a, -, _, ⟨j, hj, rfl⟩, rfl⟩, b, -, rfl⟩ := hx
    by_cases hjq : (j : ℕ) < q
    · exact hlow _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
        (TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨j, hjq, rfl⟩)))))
    · have hj' : (j : ℕ) = q := by omega
      show P (a * rankIdem e r (j : ℕ) * b * e z)
      rw [hj', rankIdem, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_induction _ P hadd h0 fun w hw => hgen w a b (Finset.mem_filter.1 hw).2
  | zero => rwa [zero_mul]
  | add x x' _ _ hx hx' => rw [add_mul]; exact hadd _ _ hx hx'
  | neg x _ hx => rw [neg_mul]; exact hneg _ hx

/-- With bases of the layers, each layer is projective. -/
theorem projective_layer (hsum : ∑ z, e z = 1) (hB : HasLayerBases e r n) (q : ℕ) (hq : q < n) :
    Module.Projective (A ⧸ rankIdeal e r n q)
      ((rankIdeal e r n (q + 1)).map (Ideal.Quotient.mk (rankIdeal e r n q))) := by
  classical
  choose m t θ hθ hspan hfree using fun z => hB q z
  set J := rankIdeal e r n q with hJdef
  let π := Ideal.Quotient.mk J
  let L := (rankIdeal e r n (q + 1)).map π
  let σ := Σ z : ι, Fin (m z)
  -- the sum of the left ideals of the idempotents of the basis
  let P : Submodule (A ⧸ J) (σ → A ⧸ J) :=
    { carrier := {c | ∀ i, c i * π (e (t i.1 i.2)) = c i}
      add_mem' := fun hc hd i => by simp [add_mul, hc i, hd i]
      zero_mem' := fun i => by simp
      smul_mem' := fun a c hc i => by simp [mul_assoc, hc i] }
  let p : (σ → A ⧸ J) →ₗ[A ⧸ J] P :=
    { toFun := fun c => ⟨fun i => c i * π (e (t i.1 i.2)), fun i => by
        show c i * π (e (t i.1 i.2)) * π (e (t i.1 i.2)) = c i * π (e (t i.1 i.2))
        rw [mul_assoc, ← map_mul, (horth.idem _).eq]⟩
      map_add' := fun c d => Subtype.ext (funext fun i => add_mul _ _ _)
      map_smul' := fun a c => Subtype.ext (funext fun i => mul_assoc _ _ _) }
  have : Module.Free (A ⧸ J) (σ → A ⧸ J) := Module.Free.of_basis (Pi.basisFun (A ⧸ J) σ)
  have : Module.Projective (A ⧸ J) P :=
    Module.Projective.of_split P.subtype p (LinearMap.ext fun c => Subtype.ext (funext c.2))
  have hθJ : ∀ i : σ, θ i.1 i.2 ∈ rankIdeal e r n (q + 1) := fun i => by
    rw [← (hθ i.1 i.2).2.1]
    exact Ideal.mul_mem_right _ _ (idem_mem_rankIdeal horth (hθ i.1 i.2).1 hq)
  let g : P →ₗ[A ⧸ J] L :=
    { toFun := fun c => ⟨∑ i, c.1 i * π (θ i.1 i.2),
        sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hθJ i))⟩
      map_add' := fun c d => Subtype.ext (by simp [add_mul, Finset.sum_add_distrib])
      map_smul' := fun a c => Subtype.ext (by
        show ∑ i : σ, a * c.1 i * π (θ i.1 i.2) = a * ∑ i : σ, c.1 i * π (θ i.1 i.2)
        exact (Finset.sum_congr rfl fun i _ => mul_assoc _ _ _).trans
          (Finset.mul_sum (f := fun i : σ => c.1 i * π (θ i.1 i.2)) ..).symm) }
  refine Module.Projective.of_equiv' (LinearEquiv.ofBijective g ⟨?_, ?_⟩)
  · rw [← LinearMap.ker_eq_bot]
    refine Submodule.eq_bot_iff _ |>.2 fun c hc => Subtype.ext (funext fun ⟨z, s⟩ => ?_)
    choose a ha using fun i => Ideal.Quotient.mk_surjective (I := J) (c.1 i)
    have h0 : ∑ i, π (a i * θ i.1 i.2) = 0 := by
      refine Eq.trans ?_ (congrArg Subtype.val (LinearMap.mem_ker.1 hc))
      show _ = ∑ i : σ, c.1 i * π (θ i.1 i.2)
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; exact congrArg (· * _) (ha i)
    have hz : ∑ s, a ⟨z, s⟩ * θ z s ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h1 : ∑ i : σ, π (a i * θ i.1 i.2) * π (e z) = 0 := by
        rw [← Finset.sum_mul, h0, zero_mul]
      rw [Fintype.sum_sigma, Finset.sum_eq_single z] at h1
      · rw [map_sum]
        refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h1
        rw [← map_mul, mul_assoc, (hθ z s).2.2]
      · intro w _ hw
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [← map_mul, ← (hθ w s).2.2, mul_assoc, mul_assoc, horth.ortho hw, mul_zero, mul_zero,
          map_zero]
      · simp
    have := Ideal.Quotient.eq_zero_iff_mem.2 (hfree z _ hz s)
    rw [map_mul, ha, c.2 ⟨z, s⟩] at this
    exact this
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective
        (I := rankIdeal e r n (q + 1))).1 hx
    have hz : ∀ z, ∃ c : Fin (m z) → A, y * e z - ∑ s, c s * θ z s ∈ J := fun z => by
      refine mem_span_of_mem_rankIdeal hy z
        (fun x => ∃ c : Fin (m z) → A, x - ∑ s, c s * θ z s ∈ J) ⟨0, by simp⟩ ?_ ?_
        (fun x hx => ⟨0, by simpa using hx⟩) (hspan z)
      · rintro x x' ⟨c, hc⟩ ⟨c', hc'⟩
        refine ⟨c + c', ?_⟩
        simpa [add_mul, Finset.sum_add_distrib, add_sub_add_comm] using add_mem hc hc'
      · rintro x ⟨c, hc⟩
        refine ⟨-c, ?_⟩
        simpa [sub_eq_add_neg, add_comm] using J.neg_mem hc
    choose c hc using hz
    refine ⟨p fun i => π (c i.1 i.2), Subtype.ext ?_⟩
    show ∑ i : σ, π (c i.1 i.2) * π (e (t i.1 i.2)) * π (θ i.1 i.2) = π y
    rw [Fintype.sum_sigma, show π y = π (∑ z, y * e z) by rw [← Finset.mul_sum, hsum, mul_one],
      map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    refine Eq.trans ?_ (Ideal.Quotient.eq.2 (hc z)).symm
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [mul_assoc, ← map_mul, (hθ z s).2.1, ← map_mul]

/-- The standard stratification by rank. -/
def stratification (hsum : ∑ z, e z = 1) (hr : ∀ z, r z < n) (hB : HasLayerBases e r n) :
    StandardStratification A where
  length := n
  idem q := rankIdem e r q
  isIdempotentElem q := isIdempotentElem_rankIdem horth q
  chainIdeal_length := rankIdeal_eq_top horth hsum hr
  projective q := projective_layer horth hsum hB q q.2

omit horth in
/-- Bases of the layers transfer along an isomorphism of rings that matches the idempotents and
their ranks. -/
theorem HasLayerBases.of_equiv {B : Type u} [Ring B] {κ : Type*} [Fintype κ] {f : κ → B}
    {r' : κ → ℕ} (φ : A ≃+* B) (ε : ι ≃ κ) (hφ : ∀ z, φ (e z) = f (ε z))
    (hr : ∀ z, r' (ε z) = r z) (h : HasLayerBases f r' n) : HasLayerBases e r n := by
  have hidem : ∀ q, φ (rankIdem e r q) = rankIdem f r' q := fun q => by
    rw [rankIdem, rankIdem, map_sum]
    exact Finset.sum_equiv ε (fun z => by simp [hr]) fun z _ => hφ z
  have hideal : ∀ q x, φ x ∈ rankIdeal f r' n q ↔ x ∈ rankIdeal e r n q := by
    intro q x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [← φ.symm_apply_apply x]
      refine mem_of_map (φ.symm : B →+* A) (fun j => ?_) hx
      exact (congrArg φ.symm (hidem j).symm).trans (φ.symm_apply_apply _)
    · exact mem_of_map (φ : A →+* B) (fun j => hidem j) hx
  intro q z
  obtain ⟨m, t, θ, hθ, hspan, hfree⟩ := h q (ε z)
  have hφ' : ∀ w, φ (e (ε.symm w)) = f w := fun w => by rw [hφ, ε.apply_symm_apply]
  refine ⟨m, fun s => ε.symm (t s), fun s => φ.symm (θ s), fun s => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [← hr, ε.apply_symm_apply, (hθ s).1]
  · refine φ.injective ?_
    rw [map_mul, hφ', φ.apply_symm_apply, (hθ s).2.1]
  · refine φ.injective ?_
    rw [map_mul, hφ, φ.apply_symm_apply, (hθ s).2.2]
  · intro w a b hw
    obtain ⟨c, hc⟩ := hspan (ε w) (φ a) (φ b) (by rw [hr, hw])
    refine ⟨fun s => φ.symm (c s), (hideal _ _).1 ?_⟩
    simpa [map_sub, map_mul, map_sum, hφ] using hc
  · intro c hc s
    refine (hideal _ _).1 ?_
    rw [map_mul, hφ']
    refine hfree (fun s => φ (c s)) ?_ s
    simpa [map_mul, map_sum] using (hideal _ _).2 hc
where
  /-- An element of the ideal of low rank goes into the ideal of low rank. -/
  mem_of_map {A B : Type u} [Ring A] [Ring B] {n : ℕ} {g : Fin n → A} {g' : Fin n → B} {q : ℕ}
      (φ : A →+* B) (hg : ∀ j, φ (g j) = g' j) {x : A}
      (hx : x ∈ StandardStratification.chainIdeal g q) :
      φ x ∈ StandardStratification.chainIdeal g' q := by
    have hx' := TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1 (TwoSidedIdeal.mem_asIdeal.1 hx)
    clear hx
    induction hx' using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨_, ⟨a, -, _, ⟨j, hj, rfl⟩, rfl⟩, b, -, rfl⟩ := hy
      rw [map_mul, map_mul, hg]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
        (TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨j, hj, rfl⟩)))
    | zero => simp
    | add y y' _ _ hy hy' => rw [map_add]; exact add_mem hy hy'
    | neg y _ hy => rw [map_neg]; exact neg_mem hy

end FloerLinks.Webster.Ranked

end
