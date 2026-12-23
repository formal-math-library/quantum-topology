/-
Elements that are approximable on rich sets of characters.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.Transfer

/-!
# Representable elements

For a chain of subgroups with Kielak's condition an element of the division closure of the first
term is representable over a set `O` of characters when it is approximable at all characters of a
family of open sets, stable under restriction, that is rich at its first level.

## Main results

* `VirtualFibring.IsChain.Representable.mul`, `VirtualFibring.IsChain.Representable.add`
* `VirtualFibring.IsChain.exists_representable_inv_of_chambers`: inverting an element with good
  approximate inverses on chambers of characters.
* `VirtualFibring.IsChain.Representable.of_tail`, `VirtualFibring.IsChain.RepresentableAt.tail`:
  passing to and from the chain without its first term.
-/

open Set

namespace VirtualFibring

variable {Γ D : Type*} [Group Γ] [DivisionRing D] {ι : Γ →* D}

/-- A descending chain of normal subgroups of finite index with trivial intersection, the elements
of one term killed by all its characters lying in the next. -/
structure IsChain (G : ℕ → Subgroup Γ) : Prop where
  antitone : Antitone G
  finiteIndex : ∀ n, ((G n).subgroupOf (G 0)).FiniteIndex
  normalised : ∀ n, NormalisedBy (G n) (G 0)
  separated : ∀ x, (∀ n, x ∈ G n) → x = 1
  radical_le : ∀ n, charRadical (G n) ≤ G (n + 1)

namespace IsChain

variable {G : ℕ → Subgroup Γ} (h : IsChain G)
include h

theorem tail : IsChain fun k => G (k + 1) where
  antitone := antitone_tail h.antitone
  finiteIndex n := ⟨fun h0 => (h.finiteIndex (n + 1)).index_ne_zero <| by
    show (G (n + 1)).relIndex (G 0) = 0
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ (h.antitone (show 1 ≤ n + 1 by omega))
      (h.antitone (Nat.zero_le 1))]
    exact mul_eq_zero_of_left h0 _⟩
  normalised n g hg := h.normalised (n + 1) g (h.antitone (Nat.zero_le 1) hg)
  separated x hx := h.separated x fun n => h.antitone n.le_succ (hx n)
  radical_le n := h.radical_le (n + 1)

/-- The chosen transversal of the `n`-th term. -/
noncomputable def transversal (n : ℕ) : Transversal (G n) (G 0) :=
  have := h.finiteIndex n
  (nonempty_transversal (h.antitone (Nat.zero_le n)) (h.normalised n)).some

/-- A family of open sets of characters closed under restriction from level `n` on. -/
def IsStable (n : ℕ) (A : ∀ m, Set (RealChars (G m))) : Prop :=
  (∀ m, IsOpen (A m)) ∧
    ∀ m, n ≤ m → MapsTo (RealChars.restrict (h.antitone m.le_succ)) (A m) (A (m + 1))

variable (ι) in
/-- Approximable on a stable family of sets that is rich at level `n`. -/
def RepresentableAt (n : ℕ) (O : Set (RealChars (G 0))) (x : D) : Prop :=
  x ∈ divClosure ι (G 0) ∧ ∃ A, h.IsStable n A ∧ Rich h.antitone O n (A n) ∧
    ∀ m, n ≤ m → ∀ ψ ∈ A m, (h.transversal m).IsApproximable ι ψ x

variable (ι) in
/-- Representable at some level. -/
def Representable (O : Set (RealChars (G 0))) (x : D) : Prop :=
  ∃ n, h.RepresentableAt ι n O x

variable {O : Set (RealChars (G 0))}

theorem IsStable.inter {n : ℕ} {A B : ∀ m, Set (RealChars (G m))} (hA : h.IsStable n A)
    (hB : h.IsStable n B) : h.IsStable n fun m => A m ∩ B m :=
  ⟨fun m => (hA.1 m).inter (hB.1 m), fun m hm _ hψ => ⟨hA.2 m hm hψ.1, hB.2 m hm hψ.2⟩⟩

theorem IsStable.mono {n n' : ℕ} (hn : n ≤ n') {A : ∀ m, Set (RealChars (G m))}
    (hA : h.IsStable n A) : h.IsStable n' A :=
  ⟨hA.1, fun m hm => hA.2 m (hn.trans hm)⟩

theorem rich_of_isStable {n n' : ℕ} (hn : n ≤ n') {A : ∀ m, Set (RealChars (G m))}
    (hA : h.IsStable n A) (hr : Rich h.antitone O n (A n)) :
    Rich h.antitone O n' (A n') := by
  induction n', hn using Nat.le_induction with
  | base => exact hr
  | succ k hk ih => exact ih.succ (hA.1 _) (hA.2 k hk)

theorem RepresentableAt.mono {n n' : ℕ} (hn : n ≤ n') {x : D}
    (hx : h.RepresentableAt ι n O x) : h.RepresentableAt ι n' O x := by
  obtain ⟨hxm, A, hA, hr, happ⟩ := hx
  exact ⟨hxm, A, hA.mono h hn, h.rich_of_isStable hn hA hr, fun m hm => happ m (hn.trans hm)⟩

theorem Representable.mem {x : D} (hx : h.Representable ι O x) : x ∈ divClosure ι (G 0) :=
  hx.choose_spec.1

theorem Representable.mono_base {O' : Set (RealChars (G 0))} (hO : O' ⊆ O) {x : D}
    (hx : h.Representable ι O x) : h.Representable ι O' x := by
  obtain ⟨n, hxm, A, hA, hr, happ⟩ := hx
  exact ⟨n, hxm, A, hA, hr.mono_base hO, happ⟩

theorem representable_of_mem_cosetSpan (hι : CosetIndependent ι) {x : D}
    (hx : x ∈ cosetSpan ι (⊥ : Subgroup Γ) (G 0)) : h.Representable ι O x :=
  ⟨0, cosetSpan_le_divClosure bot_le hx, fun _ => univ,
    ⟨fun _ => isOpen_univ, fun _ _ _ _ => mem_univ _⟩, ⟨isOpen_univ, by simp⟩,
    fun m _ _ _ => (h.transversal m).isApproximable_of_mem_cosetSpan hι hx⟩

/-- Finitely many representable elements are approximable on one stable family. -/
theorem exists_common (hO : IsOpen O) {α : Type*} (s : Finset α) (f : α → D)
    (hf : ∀ i ∈ s, h.Representable ι O (f i)) :
    ∃ n A, h.IsStable n A ∧ Rich h.antitone O n (A n) ∧
      ∀ i ∈ s, ∀ m, n ≤ m → ∀ ψ ∈ A m, (h.transversal m).IsApproximable ι ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ => univ, ⟨fun _ => isOpen_univ, fun _ _ _ _ => mem_univ _⟩,
      ⟨isOpen_univ, by simp⟩, by simp⟩
  | insert i s _ ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    obtain ⟨n, A, hA, hr, happ⟩ := ih hf.2
    obtain ⟨n', -, B, hB, hr', happ'⟩ := hf.1
    refine ⟨max n n', fun m => A m ∩ B m,
      (hA.mono h (le_max_left n n')).inter h (hB.mono h (le_max_right n n')),
      (h.rich_of_isStable (le_max_left _ _) hA hr).inter hO
        (h.rich_of_isStable (le_max_right _ _) hB hr'), ?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨fun m hm ψ hψ => happ' m ((le_max_right _ _).trans hm) ψ hψ.2,
      fun j hj m hm ψ hψ => happ j hj m ((le_max_left _ _).trans hm) ψ hψ.1⟩

theorem Representable.add (hι : CosetIndependent ι) (hO : IsOpen O) {x y : D}
    (hx : h.Representable ι O x) (hy : h.Representable ι O y) :
    h.Representable ι O (x + y) := by
  obtain ⟨n, A, hA, hr, happ⟩ := h.exists_common hO Finset.univ ![x, y]
    (fun i _ => by fin_cases i <;> assumption)
  exact ⟨n, add_mem hx.mem hy.mem, A, hA, hr, fun m hm ψ hψ =>
    (happ 0 (Finset.mem_univ _) m hm ψ hψ).add _ hι (happ 1 (Finset.mem_univ _) m hm ψ hψ)⟩

theorem Representable.mul (hι : CosetIndependent ι) (hO : IsOpen O) {x y : D}
    (hx : h.Representable ι O x) (hy : h.Representable ι O y) :
    h.Representable ι O (x * y) := by
  obtain ⟨n, A, hA, hr, happ⟩ := h.exists_common hO Finset.univ ![x, y]
    (fun i _ => by fin_cases i <;> assumption)
  exact ⟨n, mul_mem hx.mem hy.mem, A, hA, hr, fun m hm ψ hψ =>
    (happ 0 (Finset.mem_univ _) m hm ψ hψ).mul _ hι (happ 1 (Finset.mem_univ _) m hm ψ hψ)⟩

theorem Representable.neg (hι : CosetIndependent ι) {x : D} (hx : h.Representable ι O x) :
    h.Representable ι O (-x) := by
  obtain ⟨n, hxm, A, hA, hr, happ⟩ := hx
  exact ⟨n, neg_mem hxm, A, hA, hr, fun m hm ψ hψ => (happ m hm ψ hψ).neg _ hι⟩

/-- The set of characters at which a power of `u` has positive seminorm. -/
def positiveSet (u : D) (m : ℕ) (ι : Γ →* D) : Set (RealChars (G m)) :=
  {ψ | ∃ k : ℕ, (0 : WithTop ℝ) < (h.transversal m).cosetVal ι ψ (u ^ (k + 1))}

theorem isOpen_positiveSet (hι : CosetIndependent ι) (u : D) (m : ℕ) :
    IsOpen (h.positiveSet u m ι) := by
  simp only [positiveSet, ofPred_exists]
  exact isOpen_iUnion fun k => (h.transversal m).isOpen_lt_cosetVal hι _ 0

theorem restrict_mem_positiveSet (hι : CosetIndependent ι) {u : D} (hu : u ∈ divClosure ι (G 0))
    {m m' : ℕ} (hm : m ≤ m') {ψ : RealChars (G m)} (hψ : ψ ∈ h.positiveSet u m ι) :
    RealChars.restrict (h.antitone hm) ψ ∈ h.positiveSet u m' ι := by
  obtain ⟨k, hk⟩ := hψ
  set w := u ^ (k + 1)
  have hw : w ∈ divClosure ι (G 0) := pow_mem hu _
  obtain ⟨δ, hδ, hδw⟩ : ∃ δ : ℝ, 0 < δ ∧
      (δ : WithTop ℝ) ≤ (h.transversal m).cosetVal ι ψ w := by
    by_cases ht : (h.transversal m).cosetVal ι ψ w = ⊤
    · exact ⟨1, one_pos, ht ▸ le_top⟩
    · refine ⟨_, ?_, (WithTop.coe_untop _ ht).le⟩
      rw [← WithTop.coe_lt_coe, WithTop.coe_untop]
      exact hk
  obtain ⟨C, hC⟩ := (h.transversal m).exists_le_cosetVal_of_restrict (h.transversal m') hι
    (h.antitone hm) (ψ := ψ) (ψ' := RealChars.restrict (h.antitone hm) ψ) (fun _ => rfl)
  obtain ⟨j, hj⟩ := exists_nat_gt (C / δ)
  refine ⟨(k + 1) * (j + 1) - 1, ?_⟩
  have e : (k + 1) * (j + 1) - 1 + 1 = (k + 1) * (j + 1) :=
    Nat.succ_pred_eq_of_pos (Nat.mul_pos k.succ_pos j.succ_pos)
  rw [e, pow_mul]
  refine lt_of_lt_of_le ?_ (hC _ (pow_mem hw _))
  refine lt_of_lt_of_le ?_
    (add_le_add ((h.transversal m).le_cosetVal_pow hι hw hδw j) le_rfl)
  rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]
  rw [div_lt_iff₀ hδ] at hj
  linarith

/-- **Inverting by chambers**: if on each of finitely many sets of characters of the first term,
covering the base up to closure, an element `a` with representable inverse has `a⁻¹ * x - 1` of
positive valuation, the inverse of `x` is representable. -/
theorem exists_representable_inv_of_chambers (hι : CosetIndependent ι) (hO : IsOpen O) {x : D}
    (hx : h.Representable ι O x) {α : Type*} (s : Finset α) (C : α → Set (RealChars (G 0)))
    (a : α → D) (hcov : O ⊆ closure (⋃ i ∈ s, C i))
    (ha : ∀ i ∈ s, h.Representable ι O (a i)⁻¹)
    (hpos : ∀ i ∈ s, ∀ ψ ∈ C i, (0 : WithTop ℝ) < val ι ψ ((a i)⁻¹ * x - 1)) :
    h.Representable ι O x⁻¹ := by
  classical
  obtain ⟨n, A, hA, hr, happ⟩ := h.exists_common hO (insert none (s.image some))
    (fun o => o.elim x fun i => (a i)⁻¹) (by
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image, Option.elim_none,
        Option.elim_some]
      exact ⟨hx, ha⟩)
  have hax : ∀ i ∈ s, (a i)⁻¹ * x - 1 ∈ divClosure ι (G 0) := fun i hi =>
    sub_mem (mul_mem (ha i hi).mem hx.mem) (one_mem _)
  let u : α → D := fun i => -((a i)⁻¹ * x - 1)
  have hu : ∀ i ∈ s, u i ∈ divClosure ι (G 0) := fun i hi => neg_mem (hax i hi)
  let W : ∀ m, Set (RealChars (G m)) := fun m => ⋃ i ∈ s, h.positiveSet (u i) m ι
  have hW : h.IsStable 0 W := by
    refine ⟨fun m => isOpen_biUnion fun i _ => h.isOpen_positiveSet hι _ m, fun m _ ψ hψ => ?_⟩
    simp only [W, mem_iUnion] at hψ ⊢
    obtain ⟨i, hi, hψ⟩ := hψ
    exact ⟨i, hi, h.restrict_mem_positiveSet hι (hu i hi) m.le_succ hψ⟩
  refine ⟨n, inv_mem hx.mem, fun m => A m ∩ W m,
    hA.inter h (hW.mono h (Nat.zero_le n)),
    hr.inter_of_forall_mem hO hcov (hW.1 n) (fun ψ hψ => ?_), fun m hm ψ hψ => ?_⟩
  · simp only [mem_iUnion] at hψ
    obtain ⟨i, hi, hψ⟩ := hψ
    refine mem_biUnion hi (h.restrict_mem_positiveSet hι (hu i hi) (Nat.zero_le n) ⟨0, ?_⟩)
    rw [zero_add, pow_one, (h.transversal 0).cosetVal_self hι (hu i hi), val_neg hι]
    exact hpos i hi ψ hψ
  · obtain ⟨hψA, hψW⟩ := hψ
    simp only [W, mem_iUnion] at hψW
    obtain ⟨i, hi, k, hk⟩ := hψW
    have hax' : (h.transversal m).IsApproximable ι ψ x :=
      happ none (Finset.mem_insert_self _ _) m hm ψ hψA
    have hai : (h.transversal m).IsApproximable ι ψ (a i)⁻¹ :=
      happ (some i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)) m hm ψ hψA
    have h1 : (h.transversal m).IsApproximable ι ψ (1 : D) :=
      (h.transversal m).isApproximable_of_mem_cosetSpan hι one_mem_cosetSpan
    have hua : (h.transversal m).IsApproximable ι ψ (u i) := by
      simp only [u, sub_eq_add_neg]
      exact ((hai.mul _ hι hax').add _ hι (h1.neg _ hι)).neg _ hι
    have hw := hua.pow _ hι (k + 1)
    have hne := (h.transversal m).one_sub_ne_zero hι hk
    -- the inverse of `1 - u` through the geometric series
    have hinv : (1 - u i)⁻¹ =
        (1 - u i ^ (k + 1))⁻¹ * ∑ j ∈ Finset.range (k + 1), u i ^ j := by
      refine inv_eq_of_mul_eq_one_left ?_
      rw [mul_assoc, geom_sum_mul_neg, inv_mul_cancel₀ hne]
    have hsub : 1 - u i = (a i)⁻¹ * x := by simp [u]
    have hne' : 1 - u i ≠ 0 := fun h0 => by
      rw [sub_eq_zero] at h0
      exact hne (by rw [← h0, one_pow, sub_self])
    have hai0 : (a i)⁻¹ ≠ 0 := left_ne_zero_of_mul (hsub ▸ hne')
    have hxinv : x⁻¹ = (1 - u i)⁻¹ * (a i)⁻¹ := by
      rw [hsub, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hai0, mul_one]
    rw [hxinv, hinv]
    exact ((hw.inv_one_sub _ hι hk).mul _ hι
      (Transversal.IsApproximable.sum _ hι _ _ fun j _ => hua.pow _ hι j)).mul _ hι hai

omit h in
/-- The restriction of a composite. -/
theorem restrict_restrict {K N H : Subgroup Γ} (h₁ : K ≤ N) (h₂ : N ≤ H) (ψ : RealChars H) :
    RealChars.restrict h₁ (RealChars.restrict h₂ ψ) = RealChars.restrict (h₁.trans h₂) ψ := rfl

/-- An element representable for the chain without its first term is representable for the
chain, when a rich set at the first two levels is given. -/
theorem Representable.of_tail (hι : CosetIndependent ι) (hO : IsOpen O)
    {V₀ : Set (RealChars (G 0))} (hV₀ : IsOpen V₀) (hOV : O ⊆ closure V₀)
    {V₁ : Set (RealChars (G 1))}
    (hVV : RealChars.restrict (h.antitone (Nat.zero_le 1)) '' V₀ ⊆ interior (closure V₁)) {y : D}
    (hy : h.tail.Representable ι V₁ y) : h.Representable ι O y := by
  classical
  obtain ⟨n, hym, A, hA, hr, happ⟩ := hy
  -- all conjugates of a family of sets
  let B : ∀ m, Set (RealChars (G m))
    | 0 => univ
    | m + 1 => ⋂ t : ↥(h.transversal (m + 1)).reps,
        RealChars.conj t.1 (h.normalised (m + 1) t.1 ((h.transversal (m + 1)).subset t.1 t.2)) ⁻¹'
          A m
  have hB : ∀ {m : ℕ} {ψ : RealChars (G (m + 1))}, ψ ∈ B (m + 1) → ∀ g (hg : g ∈ G 0),
      RealChars.conj g (h.normalised (m + 1) g hg) ψ ∈ A m := by
    intro m ψ hψ g hg
    obtain ⟨t, ht, hgt⟩ := (h.transversal (m + 1)).exists_rep g hg
    have htG := (h.transversal (m + 1)).subset t ht
    have hn : ∀ k ∈ G (m + 1), g * t⁻¹ * k * (g * t⁻¹)⁻¹ ∈ G (m + 1) :=
      fun k hk => (G (m + 1)).mul_mem ((G (m + 1)).mul_mem hgt hk) ((G (m + 1)).inv_mem hgt)
    have e : RealChars.conj g (h.normalised (m + 1) g hg) ψ =
        RealChars.conj t (h.normalised (m + 1) t htG) ψ := by
      rw [← RealChars.conj_eq_self hgt hn ψ,
        RealChars.conj_conj hn (h.normalised (m + 1) t htG)
          (fun k hk => by simpa using h.normalised (m + 1) g hg k hk),
        RealChars.conj_eq_self hgt hn ψ]
      exact Subtype.ext (funext fun k => congrArg ψ.1 (Subtype.ext (by simp)))
    rw [e]
    exact mem_iInter.1 hψ ⟨t, ht⟩
  have hstable : h.IsStable (n + 1) B := by
    refine ⟨fun m => ?_, fun m hm ψ hψ => ?_⟩
    · cases m with
      | zero => exact isOpen_univ
      | succ m =>
        exact isOpen_iInter_of_finite fun t => (hA.1 m).preimage (RealChars.continuous_conj _ _)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      refine mem_iInter.2 fun t => ?_
      have hg := (h.transversal (m + 1 + 1)).subset t.1 t.2
      exact hA.2 m (by omega) (hB hψ t.1 hg)
  have hrich : Rich h.antitone O (n + 1) (B (n + 1)) := by
    have h0 := hr.glue hV₀ hOV hVV
    have key : ∀ (S : Finset ↥(h.transversal (n + 1)).reps), Rich h.antitone O (n + 1)
        (A n ∩ ⋂ t ∈ S, RealChars.conj t.1
          (h.normalised (n + 1) t.1 ((h.transversal (n + 1)).subset t.1 t.2)) ⁻¹' A n) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using h0
      | insert t S _ ih =>
        rw [Finset.set_biInter_insert, inter_left_comm]
        exact (h0.comap_conj h.normalised ((h.transversal (n + 1)).subset t.1 t.2)).inter hO ih
    refine (congrArg (Rich h.antitone O (n + 1)) ?_).mp (key Finset.univ)
    refine Subset.antisymm (fun ψ hψ => mem_iInter.2 fun t =>
      mem_iInter₂.1 hψ.2 t (Finset.mem_univ t)) fun ψ hψ => ⟨?_, ?_⟩
    · have h1 := hB hψ 1 (G 0).one_mem
      rwa [RealChars.conj_eq_self (G (n + 1)).one_mem] at h1
    · exact mem_iInter₂.2 fun t _ => mem_iInter.1 hψ t
  refine ⟨n + 1, divClosure_mono (h.antitone (Nat.zero_le 1)) hym, B, hstable, hrich,
    fun m hm ψ hψ => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact (h.transversal (m + 1)).isApproximable_of_le hι (h.tail.transversal m)
    (h.antitone (Nat.zero_le 1)) hym fun t ht _ => happ m (by omega) _ (hB hψ t ht)

end IsChain

end VirtualFibring
