import Canon.FoamCategories.Webster.Coevaluation
import Canon.Lemmas.KLR.TensorProductFlip

/-!
# Diagrams above a cap move below it

In Webster's `K̃` a diagram above a cap can be moved below its maximum: a dot or a crossing on one
side of the maximum passes it, and a crossing over the maximum does so after the maximum has moved
out of the way. So the caps with straight strands above them generate `K̃` over the diagrams at the
bottom.

## Main results

* `FurtherTheory.Webster.exists_sub_finsum_capTensor_mem`: the generation of `K̃`.
-/

universe u v

open scoped TensorProduct

namespace FurtherTheory.Webster

open FoamCat.Webster KLR QuantumGroup

variable {I : Type u} [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ}
  {j : Fin (l + 1)} {ν : Multiset I}

omit [DecidableEq I] in
/-- Diagrams above and below a cap act on both sides of it. -/
theorem tmul_mul_stendhalCapTensor (x : CapPlace lamPlus j ν)
    (a a' : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (c z : StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    a' ⊗ₜ[k] StendhalAlgebra.flip Q lamPlus c * Stendhal.capTensor C Q w a x z =
      Stendhal.capTensor C Q w (a' * a) x (z * c) := by
  have e : ∀ {A B : Type max u v} [Ring A] [Ring B] [Algebra k A] [Algebra k B] (a a' : A)
      (b b' : B), (a ⊗ₜ[k] b) * (a' ⊗ₜ[k] b') = (a * a') ⊗ₜ[k] (b * b') :=
    fun a a' b b' => Algebra.TensorProduct.tmul_mul_tmul a a' b b'
  exact (e _ _ _ _).trans (congrArg₂ (· ⊗ₜ[k] ·) (mul_assoc _ _ _).symm
    ((StendhalAlgebra.flip_mul Q _ _ _).symm.trans
      (congrArg (StendhalAlgebra.flip Q lamPlus) (mul_assoc _ _ _))))

omit [DecidableEq I] in
/-- The diagram below a cap enters linearly. -/
theorem stendhalCapTensor_smul (x : CapPlace lamPlus j ν)
    (a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν) (c : k)
    (z : StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    Stendhal.capTensor C Q w a x (c • z) = c • Stendhal.capTensor C Q w a x z := by
  rw [Stendhal.capTensor, mul_smul_comm, map_smul]
  exact TensorProduct.tmul_smul c _ _

variable [Fact (IsParameterPolynomials C Q)]

variable (C Q D w lamPlus j ν) in
/-- The left ideal of the relations of `K̃`. -/
noncomputable abbrev stendhalCapIdeal : Ideal (StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
    StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :=
  Ideal.span {t | IsStendhalCapRelation C Q D w t}

variable (C D w) in
/-- A diagram above a cap that the relations move below it. -/
def MovesBelow (a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν) (x : CapPlace lamPlus j ν) : Prop :=
  ∃ y z, Stendhal.capTensor C Q w a x 1 - Stendhal.capTensor C Q w 1 y z ∈
    stendhalCapIdeal C Q D w lamPlus j ν

variable {x y : CapPlace lamPlus j ν}

/-- What is congruent above a cap stays so with more diagrams above and below. -/
theorem capTensor_sub_mem_mul {a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν}
    {z z' : StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (h : Stendhal.capTensor C Q w a x z - Stendhal.capTensor C Q w 1 y z' ∈
      stendhalCapIdeal C Q D w lamPlus j ν) (a' : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (c : StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    Stendhal.capTensor C Q w (a' * a) x (z * c) - Stendhal.capTensor C Q w a' y (z' * c) ∈
      stendhalCapIdeal C Q D w lamPlus j ν := by
  have := Ideal.mul_mem_left _ (a' ⊗ₜ[k] StendhalAlgebra.flip Q lamPlus c) h
  rwa [mul_sub, tmul_mul_stendhalCapTensor, tmul_mul_stendhalCapTensor, mul_one] at this

/-- The scalar of a strand under the cap is a unit. -/
theorem capScalar_ne_zero (i : I) : capScalar C Q w lamPlus j i ≠ 0 := fun h => by
  obtain ⟨m, -, hm⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
  split_ifs at hm with he
  · exact neg_ne_zero.2 one_ne_zero hm
  · exact ((Fact.out : IsParameterPolynomials C Q).isUnit_coeff i m (Ne.symm he)).ne_zero hm

/-- The maxima on both sides of a strand give each other, with diagrams below them. -/
theorem exists_capTensor_sub_mem (b : Fin (Multiset.card ν)) (hy : y.triple = x.triple)
    (hp : x.Passes y b) :
    (∃ z, Stendhal.capTensor C Q w 1 y 1 - Stendhal.capTensor C Q w 1 x z ∈
        stendhalCapIdeal C Q D w lamPlus j ν) ∧
      ∃ z, Stendhal.capTensor C Q w 1 x 1 - Stendhal.capTensor C Q w 1 y z ∈
        stendhalCapIdeal C Q D w lamPlus j ν := by
  have h1 := neg_mem (Submodule.subset_span (IsStendhalCapRelation.fromRight (C := C) (Q := Q)
    (D := D) (w := w) x y b hy hp 1) : _ ∈ stendhalCapIdeal C Q D w lamPlus j ν)
  have h2 := neg_mem (Submodule.smul_of_tower_mem (stendhalCapIdeal C Q D w lamPlus j ν)
    (capScalar C Q w lamPlus j (y.triple.seq b))⁻¹ (Submodule.subset_span
      (IsStendhalCapRelation.fromLeft (C := C) (Q := Q) (D := D) (w := w) y x b hy.symm hp 1)))
  rw [map_one, map_one, neg_sub] at h1
  rw [map_one, map_one, smul_sub, smul_smul, inv_mul_cancel₀ (capScalar_ne_zero _), one_smul,
    neg_sub, ← stendhalCapTensor_smul] at h2
  exact ⟨⟨_, h1⟩, _, h2⟩

/-- If a diagram moves below one maximum, it moves below every maximum that gives this one. -/
theorem MovesBelow.of_sub_mem {a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν}
    (h : MovesBelow C D w a y)
    {z : StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hz : Stendhal.capTensor C Q w 1 x 1 - Stendhal.capTensor C Q w 1 y z ∈
      stendhalCapIdeal C Q D w lamPlus j ν) : MovesBelow C D w a x := by
  obtain ⟨y', z', h⟩ := h
  have h1 := capTensor_sub_mem_mul hz a 1
  have h2 := capTensor_sub_mem_mul h 1 z
  rw [mul_one, mul_one, mul_one] at h1
  rw [one_mul, one_mul] at h2
  exact ⟨y', z' * z, by simpa using add_mem h1 h2⟩

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A maximum with `p` black strands on its left stands at every `p` between the red strands. -/
theorem exists_capPlace (s : StendhalTriple (lamPlus ∘ gapSkip j) ν) {p : ℕ}
    (hp : p ≤ Multiset.card ν) (h₁ : ∀ m : Fin l, (m : ℕ) < j → (s.kappa m : ℕ) ≤ p)
    (h₂ : ∀ m : Fin l, (j : ℕ) ≤ m → p ≤ s.kappa m) :
    ∃ x : CapPlace lamPlus j ν, x.triple = s ∧ x.pos = p :=
  ⟨⟨(s, ⟨p, Nat.lt_succ_of_le hp⟩), fun m => ⟨h₁ m, h₂ m⟩⟩, rfl, rfl⟩

variable {s t : StendhalTriple (lamPlus ∘ gapSkip j) ν}

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The red strands on the left of the maximum and those on its right. -/
theorem kappa_le_pos_and (hs : x.triple = s) (m : Fin l) :
    ((m : ℕ) < j → (s.kappa m : ℕ) ≤ x.pos) ∧ ((j : ℕ) ≤ m → x.pos ≤ s.kappa m) :=
  hs ▸ x.2 m

/-- A crossing of black strands moves below the maximum, which gives way if it stands between
them. -/
theorem movesBelow_cross (hs : x.triple = s) {b : Fin (Multiset.card ν - 1)} (h : s.Adjacent b) :
    MovesBelow C D w (StendhalAlgebra.cross Q _ b s h) x := by
  have key : ∀ {x : CapPlace lamPlus j ν}, x.triple = s → x.SameSide b →
      MovesBelow C D w (StendhalAlgebra.cross Q _ b s h) x := by
    rintro x rfl hb
    obtain ⟨y, hy, hp⟩ := exists_capPlace (j := j) (x.triple.swap b) (Nat.lt_succ_iff.1 x.1.2.isLt)
      (fun m => (kappa_le_pos_and rfl m).1) fun m => (kappa_le_pos_and rfl m).2
    exact ⟨y, _, Submodule.subset_span (.cross x y b h hy hp hb)⟩
  by_cases hb : x.SameSide b
  · exact key hs hb
  · have hb' : (b : ℕ) + 1 = x.pos := not_not.1 hb
    obtain ⟨y, hy, hp⟩ := exists_capPlace (j := j) s (p := b) (by omega)
      (fun m hm => by
        have h1 := (kappa_le_pos_and hs m).1 hm
        have h2 : (s.kappa m : ℕ) ≠ b + 1 := h m
        omega)
      fun m hm => by
        have h1 := (kappa_le_pos_and hs m).2 hm
        omega
    obtain ⟨⟨z, hz⟩, -⟩ := exists_capTensor_sub_mem (C := C) (Q := Q) (D := D) (w := w) (x := y)
      (y := x) ⟨b, by omega⟩ (hs.trans hy.symm) ⟨hp, hb'.symm⟩
    exact (key hy (by show (b : ℕ) + 1 ≠ y.pos; omega)).of_sub_mem hz

/-- A black strand that crosses a red one to the left moves below the maximum. -/
theorem movesBelow_up (hs : x.triple = s) {m : Fin l} (h : s.Step m t) :
    MovesBelow C D w (StendhalAlgebra.up Q _ h) x := by
  have h1 := h.kappa_eq
  have h2 := (t.kappa m).isLt
  have key : ∀ {x : CapPlace lamPlus j ν}, x.triple = s → ((m : ℕ) < j → (t.kappa m : ℕ) ≤ x.pos) →
      MovesBelow C D w (StendhalAlgebra.up Q _ h) x := by
    intro x hs hx
    obtain ⟨y, rfl, hp⟩ := exists_capPlace (j := j) t (Nat.lt_succ_iff.1 x.1.2.isLt)
      (fun r hr => by
        rcases eq_or_ne r m with rfl | hm
        · exact hx hr
        · rw [h.kappa_eq_of_ne hm]
          exact (kappa_le_pos_and hs r).1 hr)
      fun r hr => by
        rcases eq_or_ne r m with rfl | hm
        · exact ((kappa_le_pos_and hs r).2 hr).trans (by omega)
        · rw [h.kappa_eq_of_ne hm]
          exact (kappa_le_pos_and hs r).2 hr
    subst hs
    exact ⟨y, _, Submodule.subset_span (.up x y m h hp)⟩
  by_cases hx : (m : ℕ) < j → (t.kappa m : ℕ) ≤ x.pos
  · exact key hs hx
  · push Not at hx
    have h3 := (kappa_le_pos_and hs m).1 hx.1
    obtain ⟨y, hy, hp⟩ := exists_capPlace (j := j) s (p := x.pos + 1) (by omega)
      (fun r hr => ((kappa_le_pos_and hs r).1 hr).trans (Nat.le_succ _))
      fun r hr => by
        rw [← h.kappa_eq_of_ne fun e => by subst e; omega]
        exact Nat.succ_le_of_lt (hx.2.trans_le (t.kappa.monotone (Fin.le_def.2 (by omega))))
    obtain ⟨-, z, hz⟩ := exists_capTensor_sub_mem (C := C) (Q := Q) (D := D) (w := w) (x := x)
      (y := y) ⟨x.pos, by omega⟩ (hy.trans hs.symm) ⟨rfl, hp⟩
    exact (key hy fun _ => by omega).of_sub_mem hz

/-- A black strand that crosses a red one to the right moves below the maximum. -/
theorem movesBelow_down (ht : x.triple = t) {m : Fin l} (h : s.Step m t) :
    MovesBelow C D w (StendhalAlgebra.down Q _ h) x := by
  have h1 := h.kappa_eq
  have h2 := (t.kappa m).isLt
  have key : ∀ {x : CapPlace lamPlus j ν}, x.triple = t → ((j : ℕ) ≤ m → x.pos ≤ s.kappa m) →
      MovesBelow C D w (StendhalAlgebra.down Q _ h) x := by
    intro x ht hx
    obtain ⟨y, rfl, hp⟩ := exists_capPlace (j := j) s (Nat.lt_succ_iff.1 x.1.2.isLt)
      (fun r hr => by
        rcases eq_or_ne r m with rfl | hm
        · exact le_trans (by omega) ((kappa_le_pos_and ht r).1 hr)
        · rw [← h.kappa_eq_of_ne hm]
          exact (kappa_le_pos_and ht r).1 hr)
      fun r hr => by
        rcases eq_or_ne r m with rfl | hm
        · exact hx hr
        · rw [← h.kappa_eq_of_ne hm]
          exact (kappa_le_pos_and ht r).2 hr
    subst ht
    exact ⟨y, _, Submodule.subset_span (.down y x m h hp.symm)⟩
  by_cases hx : (j : ℕ) ≤ m → x.pos ≤ s.kappa m
  · exact key ht hx
  · push Not at hx
    have h3 := (kappa_le_pos_and ht m).2 hx.1
    obtain ⟨y, hy, hp⟩ := exists_capPlace (j := j) t (p := s.kappa m) (by omega)
      (fun r hr => by
        rw [h.kappa_eq_of_ne fun e => by subst e; omega]
        exact s.kappa.monotone (Fin.le_def.2 (by omega)))
      fun r hr => hx.2.le.trans ((kappa_le_pos_and ht r).2 hr)
    have h4 : x.pos = (s.kappa m : ℕ) + 1 := by omega
    obtain ⟨⟨z, hz⟩, -⟩ := exists_capTensor_sub_mem (C := C) (Q := Q) (D := D) (w := w) (x := y)
      (y := x) ⟨s.kappa m, by omega⟩ (ht.trans hy.symm) ⟨hp, h4⟩
    exact (key hy fun _ => hp.le).of_sub_mem hz

section Generation

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A diagram above a cap acts on its strands. -/
theorem stendhalCapTensor_eq_zero {a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν}
    (ha : a * StendhalAlgebra.idem Q _ s = a) (hs : x.triple ≠ s)
    (z : StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    Stendhal.capTensor C Q w a x z = 0 := by
  rw [Stendhal.capTensor, ← ha, mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q _ hs.symm,
    mul_zero]
  exact TensorProduct.zero_tmul _ _

variable (C w) (x) in
/-- The diagrams below a cap with straight strands above it. -/
noncomputable def capBelow : StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j) →ₗ[k]
    StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j) where
  toFun := Stendhal.capTensor C Q w 1 x
  map_add' z z' := by
    rw [Stendhal.capTensor, mul_add, map_add]
    exact TensorProduct.tmul_add _ _ _
  map_smul' c z := stendhalCapTensor_smul x 1 c z

/-- **The caps with straight strands above them generate `K̃` over the diagrams at the bottom.** -/
theorem exists_sub_finsum_capTensor_mem (t : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
    StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    ∃ z : CapPlace lamPlus j ν → StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j),
      t - ∑ᶠ x, Stendhal.capTensor C Q w 1 x (z x) ∈ stendhalCapIdeal C Q D w lamPlus j ν := by
  classical
  have : Finite (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
  let _ : Fintype (CapPlace lamPlus j ν) := Fintype.ofFinite _
  let R := stendhalCapIdeal C Q D w lamPlus j ν
  let N : Submodule k (StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :=
    R.restrictScalars k ⊔ LinearMap.range (LinearMap.lsum k _ k (capBelow (Q := Q) C w ·))
  have hR : ∀ {t}, t ∈ R → t ∈ N := fun h => Submodule.mem_sup_left h
  have hN : ∀ x z, Stendhal.capTensor C Q w 1 x z ∈ N := fun x z =>
    Submodule.mem_sup_right ⟨Pi.single x z, LinearMap.lsum_piSingle ..⟩
  have hbelow : ∀ {a x}, MovesBelow C D w a x → ∀ z,
      Stendhal.capTensor C Q w a x z ∈ N := fun {a x} ⟨y, c, h⟩ z => by
    have h1 := capTensor_sub_mem_mul h 1 z
    rw [one_mul, one_mul] at h1
    rw [← sub_add_cancel (Stendhal.capTensor C Q w a x z) (Stendhal.capTensor C Q w 1 y (c * z))]
    exact add_mem (hR h1) (hN _ _)
  have hgen : ∀ {a s}, a * StendhalAlgebra.idem Q _ s = a →
      (∀ x : CapPlace lamPlus j ν, x.triple = s → MovesBelow C D w a x) →
        ∀ x z, Stendhal.capTensor C Q w a x z ∈ N :=
    fun {a s} ha h x z => by
      by_cases hs : x.triple = s
      · exact hbelow (h x hs) z
      · rw [stendhalCapTensor_eq_zero ha hs]
        exact N.zero_mem
  have hmul : ∀ {a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν},
      (∀ x z, Stendhal.capTensor C Q w a x z ∈ N) → ∀ c, ∀ t ∈ N,
        a ⊗ₜ[k] StendhalAlgebra.flip Q lamPlus c * t ∈ N := by
    intro a ha c t ht
    obtain ⟨r, hr, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 ht
    rw [mul_add, LinearMap.lsum_apply, LinearMap.sum_apply, Finset.mul_sum]
    refine add_mem (hR (Ideal.mul_mem_left _ _ hr)) (sum_mem fun x _ => ?_)
    refine (congrArg (· ∈ N) ((tmul_mul_stendhalCapTensor x 1 a c (z x)).trans ?_)).mpr
      (ha x (z x * c))
    rw [mul_one]
  let S : Subalgebra k (StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν) :=
    { carrier := {a | ∀ x z, Stendhal.capTensor C Q w a x z ∈ N}
      mul_mem' := fun {a b} ha hb x z => by
        have h := hmul ha 1 _ (hb x z)
        rwa [tmul_mul_stendhalCapTensor, mul_one] at h
      add_mem' := fun {a b} ha hb x z => by
        rw [Stendhal.capTensor, add_mul]
        exact (congrArg (· ∈ N) (TensorProduct.add_tmul _ _ _)).mpr (add_mem (ha x z) (hb x z))
      algebraMap_mem' := fun c x z => by
        rw [Stendhal.capTensor, Algebra.algebraMap_eq_smul_one, smul_mul_assoc]
        exact (congrArg (· ∈ N) (TensorProduct.smul_tmul' c _ _)).mp (N.smul_mem c (hN x z)) }
  have hS : ∀ a, a ∈ S := StendhalAlgebra.mem_of_generators Q _ S
    (fun s => hgen (StendhalAlgebra.idem_mul_idem Q _ s) fun x hs => ⟨x, 1, by
      rw [← hs, Stendhal.capTensor, StendhalAlgebra.idem_mul_idem, Stendhal.capTensor, one_mul,
        sub_self]
      exact Submodule.zero_mem _⟩)
    (fun a s => hgen (StendhalAlgebra.dot_mul_idem Q _ a s) fun x hs => by
      subst hs
      exact ⟨x, _, Submodule.subset_span (.dot x a)⟩)
    (fun a s h => hgen (StendhalAlgebra.cross_mul_idem Q _ a s h) fun x hs => movesBelow_cross hs h)
    (fun m s t h => hgen (StendhalAlgebra.up_mul_idem Q _ h) fun x hs => movesBelow_up hs h)
    (fun m s t h => hgen (StendhalAlgebra.down_mul_idem Q _ h) fun x hs => movesBelow_down hs h)
  have hone : (1 : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) ∈ N := by
    have h := hR (Submodule.subset_span (.unit : IsStendhalCapRelation C Q D w _))
    rw [finsum_eq_sum_of_fintype] at h
    exact (N.sub_mem_iff_left (sum_mem fun x _ => hN x 1)).1 h
  have hall : t ∈ N := by
    rw [← mul_one t]
    induction t with
    | zero => rw [zero_mul]; exact N.zero_mem
    | tmul a b =>
      rw [← StendhalAlgebra.flip_flip Q lamPlus b]
      exact hmul (hS a) _ _ hone
    | add t t' h h' => rw [add_mul]; exact N.add_mem h h'
  obtain ⟨r, hr, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hall
  refine ⟨z, ?_⟩
  rw [finsum_eq_sum_of_fintype, LinearMap.lsum_apply, LinearMap.sum_apply]
  refine (congrArg (· ∈ R) ?_).mpr hr
  exact add_sub_cancel_right _ _

end Generation

end FurtherTheory.Webster
