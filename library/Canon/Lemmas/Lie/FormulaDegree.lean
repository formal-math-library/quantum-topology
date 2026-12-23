import Canon.Lemmas.DrinfeldCategory.AssociatorDescent
import Canon.Lemmas.Lie.UniversalFormula

/-!
# Degrees in the symbols of a free Lie algebra

Let `δ` be the endomorphism of a free Lie algebra that doubles its generators.  An element of a
tensor power of its enveloping algebra has degree at most `d` in the generators exactly when it is a
sum of eigenvectors of `δ` for the eigenvalues `2 ^ j` with `j ≤ d`.  Operations that commute with
the homomorphisms of Lie algebras keep such sums, so the coefficients of the rational associator and
of the twist between two associators have bounded degrees.

## Main results

* `LieAlgebra.FormulaDegree.isBounded_ratAssociator`
* `LieAlgebra.FormulaDegree.IsBounded.twistBetween`
* `LieAlgebra.FormulaDegree.mem_below_iff`
-/

open scoped TensorProduct

attribute [local instance 2000] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

universe u v w

namespace LinearMap

variable {k : Type*} [CommRing k] [Algebra ℚ k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Dividing the components by `2 ^ j - 2` is additive on elements that have a decomposition. -/
theorem dyadicInverse_add {A : V →ₗ[k] V} {x y : V} (hx : ∃ c, IsDyadicDecomp A x c)
    (hy : ∃ c, IsDyadicDecomp A y c) :
    dyadicInverse A (x + y) = dyadicInverse A x + dyadicInverse A y := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨c', hc'⟩ := hy
  have h : IsDyadicDecomp A (x + y) (c + c') :=
    ⟨fun j => by rw [Finsupp.add_apply, map_add, hc.1, hc'.1, smul_add],
      by rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, hc.2, hc'.2]⟩
  unfold dyadicInverse
  rw [h.dyadicDecomp_eq, hc.dyadicDecomp_eq, hc'.dyadicDecomp_eq,
    Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _]

end LinearMap

namespace LieAlgebra.FormulaDegree

open UniversalEnvelopingAlgebra

section Sums

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The sums of eigenvectors of `δ` for the eigenvalues `2 ^ j` with `j ≤ d`. -/
def below (δ : M →+ M) (d : ℕ) : AddSubgroup M :=
  AddSubgroup.closure {x | ∃ j ≤ d, δ x = (2 ^ j : ℕ) • x}

theorem below_mono (δ : M →+ M) {d e : ℕ} (h : d ≤ e) : below δ d ≤ below δ e :=
  AddSubgroup.closure_mono fun _ ⟨j, hj, hx⟩ => ⟨j, hj.trans h, hx⟩

theorem map_mem_below {δ : M →+ M} {δ' : N →+ N} (f : M →+ N) (hf : ∀ x, f (δ x) = δ' (f x))
    {d : ℕ} {x : M} (hx : x ∈ below δ d) : f x ∈ below δ' d := by
  have h : below δ d ≤ (below δ' d).comap f := (AddSubgroup.closure_le _).2 fun y ⟨j, hj, hy⟩ =>
    AddSubgroup.subset_closure ⟨j, hj, by rw [← hf, hy, map_nsmul]⟩
  exact h hx

theorem apply_mem_below {δ : M →+ M} {δ' : N →+ N} (P : M → N) (hadd : ∀ x y, P (x + y) = P x + P y)
    (hP : ∀ x, P (δ x) = δ' (P x)) {d : ℕ} {x : M} (hx : x ∈ below δ d) : P x ∈ below δ' d :=
  map_mem_below (AddMonoidHom.mk' P hadd) hP hx

theorem mul_mem_below {R : Type*} [Ring R] {δ : R →+* R} {d e : ℕ} {x y : R}
    (hx : x ∈ below δ.toAddMonoidHom d) (hy : y ∈ below δ.toAddMonoidHom e) :
    x * y ∈ below δ.toAddMonoidHom (d + e) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, hx⟩ := hx
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j, hj, hy⟩ := hy
      refine AddSubgroup.subset_closure ⟨i + j, add_le_add hi hj, ?_⟩
      have hx' : δ x = (2 ^ i : ℕ) • x := hx
      have hy' : δ y = (2 ^ j : ℕ) • y := hy
      change δ (x * y) = _
      rw [map_mul, hx', hy', smul_mul_smul_comm, pow_add]
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | neg y _ hy => rw [mul_neg]; exact neg_mem hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

theorem one_mem_below {R : Type*} [Ring R] (δ : R →+* R) (d : ℕ) :
    1 ∈ below δ.toAddMonoidHom d :=
  AddSubgroup.subset_closure ⟨0, Nat.zero_le d, by
    change δ 1 = _
    rw [map_one, pow_zero, one_smul]⟩

theorem exists_sum_mem_below {ι α : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    {δ : ∀ i, M i →+ M i} (s : Finset α) (x : α → ∀ i, M i)
    (h : ∀ a ∈ s, ∃ d, ∀ i, x a i ∈ below (δ i) d) : ∃ d, ∀ i, ∑ a ∈ s, x a i ∈ below (δ i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun i => by rw [Finset.sum_empty]; exact zero_mem _⟩
  | insert a s ha ih =>
    obtain ⟨d, hd⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨e, he⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨max d e, fun i => ?_⟩
    rw [Finset.sum_insert ha]
    exact add_mem (below_mono _ (le_max_left d e) (hd i)) (below_mono _ (le_max_right d e) (he i))

end Sums

section Families

variable {k : Type u} [CommRing k] {ι : Type*} {g : ι → Type v} [∀ i, LieRing (g i)]
  [∀ i, LieAlgebra k (g i)]

/-- The coefficients of a family of series have bounded degrees, for endomorphisms `φ i` that stand
for the doubling of the generators: the coefficient of `ℏ ^ m` is a sum of eigenvectors for
eigenvalues `2 ^ j` with `j ≤ d`, where `d` depends on `m` alone. -/
def IsBounded (φ : ∀ i, g i →ₗ⁅k⁆ g i) {n : ℕ}
    (F : ∀ i, PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k (g i))) : Prop :=
  ∀ m, ∃ d, ∀ i,
    PowerSeries.coeff m (F i) ∈ below (mapOn k (Fin n) (φ i)).toRingHom.toAddMonoidHom d

variable {φ : ∀ i, g i →ₗ⁅k⁆ g i} {n : ℕ}
  {F G : ∀ i, PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k (g i))}

theorem IsBounded.add (hF : IsBounded φ F) (hG : IsBounded φ G) :
    IsBounded φ fun i => F i + G i := fun m => by
  obtain ⟨d, hd⟩ := hF m
  obtain ⟨e, he⟩ := hG m
  refine ⟨max d e, fun i => ?_⟩
  rw [map_add]
  exact add_mem (below_mono _ (le_max_left d e) (hd i)) (below_mono _ (le_max_right d e) (he i))

theorem IsBounded.sub (hF : IsBounded φ F) (hG : IsBounded φ G) :
    IsBounded φ fun i => F i - G i := fun m => by
  obtain ⟨d, hd⟩ := hF m
  obtain ⟨e, he⟩ := hG m
  refine ⟨max d e, fun i => ?_⟩
  rw [map_sub]
  exact sub_mem (below_mono _ (le_max_left d e) (hd i)) (below_mono _ (le_max_right d e) (he i))

theorem IsBounded.mul (hF : IsBounded φ F) (hG : IsBounded φ G) :
    IsBounded φ fun i => F i * G i := fun m => by
  simp only [PowerSeries.coeff_mul]
  refine exists_sum_mem_below _
    (fun (p : ℕ × ℕ) i => PowerSeries.coeff p.1 (F i) * PowerSeries.coeff p.2 (G i)) fun p _ => ?_
  obtain ⟨d, hd⟩ := hF p.1
  obtain ⟨e, he⟩ := hG p.2
  exact ⟨d + e, fun i => mul_mem_below (hd i) (he i)⟩

theorem isBounded_one : IsBounded φ fun i =>
    (1 : PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k (g i))) := fun m =>
  ⟨0, fun i => by
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact one_mem_below _ _
    · exact zero_mem _⟩

theorem isBounded_monomial (m : ℕ) {x : ∀ i, ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k (g i)}
    (hx : ∃ d, ∀ i, x i ∈ below (mapOn k (Fin n) (φ i)).toRingHom.toAddMonoidHom d) :
    IsBounded φ fun i => PowerSeries.monomial m (x i) := fun l => by
  obtain ⟨d, hd⟩ := hx
  refine ⟨d, fun i => ?_⟩
  rw [PowerSeries.coeff_monomial]
  split_ifs
  · exact hd i
  · exact zero_mem _

theorem IsBounded.inv
    {F : ∀ i, (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k (g i)))ˣ}
    (h0 : ∀ i, PowerSeries.coeff 0 (F i).val = 1) (hF : IsBounded φ fun i => (F i).val) :
    IsBounded φ fun i => (F i)⁻¹.val := fun m => by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have key : ∀ i, PowerSeries.coeff m (F i)⁻¹.val = PowerSeries.coeff m
        (1 : PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k (g i))) -
          ∑ p ∈ (Finset.antidiagonal m).erase (0, m),
            PowerSeries.coeff p.1 (F i).val * PowerSeries.coeff p.2 (F i)⁻¹.val := fun i => by
      rw [← (F i).mul_inv, PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _
        (Finset.mem_antidiagonal.2 (Nat.zero_add m) : ((0, m) : ℕ × ℕ) ∈ Finset.antidiagonal m),
        h0, one_mul, add_sub_cancel_right]
    obtain ⟨d, hd⟩ := exists_sum_mem_below
      (δ := fun i => (mapOn k (Fin n) (φ i)).toRingHom.toAddMonoidHom)
      ((Finset.antidiagonal m).erase (0, m)) (fun (p : ℕ × ℕ) i =>
        PowerSeries.coeff p.1 (F i).val * PowerSeries.coeff p.2 (F i)⁻¹.val) fun p hp => by
      have h1 := Finset.mem_antidiagonal.1 (Finset.mem_of_mem_erase hp)
      have h2 : p.2 < m := by
        rcases Nat.lt_or_ge p.2 m with h | h
        · exact h
        · exact absurd (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
            (Finset.ne_of_mem_erase hp)
      obtain ⟨d, hd⟩ := hF p.1
      obtain ⟨e, he⟩ := ih p.2 h2
      exact ⟨d + e, fun i => mul_mem_below (hd i) (he i)⟩
    obtain ⟨e, he⟩ := isBounded_one (φ := φ) (n := n) m
    refine ⟨max e d, fun i => ?_⟩
    rw [key]
    exact sub_mem (below_mono _ (le_max_left e d) (he i)) (below_mono _ (le_max_right e d) (hd i))

theorem IsBounded.pull (hF : IsBounded φ F) {l : ℕ} (f : Fin l → Option (Fin n)) :
    IsBounded φ fun i => PowerSeries.map (pull k (g i) f).toRingHom (F i) := fun m => by
  obtain ⟨d, hd⟩ := hF m
  refine ⟨d, fun i => ?_⟩
  rw [PowerSeries.coeff_map]
  exact map_mem_below (UniversalEnvelopingAlgebra.pull k (g i) f).toRingHom.toAddMonoidHom
    (fun x => (mapOn_pull k (φ i) f x).symm) (hd i)

/-- Twisting keeps bounded degrees. -/
theorem IsBounded.twistedAssociator
    {F : ∀ i, (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k (g i)))ˣ}
    {Φ : ∀ i, PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k (g i))}
    (h0 : ∀ i, PowerSeries.coeff 0 (F i).val = 1) (hF : IsBounded φ fun i => (F i).val)
    (hΦ : IsBounded φ Φ) :
    IsBounded φ fun i => UniversalEnvelopingAlgebra.twistedAssociator k (g i) (F i)⁻¹ (Φ i) := by
  simp only [twistedAssociator_inv, legs_succEmb_two, comulAt_one_two, comulAt_zero_two,
    legs_castSuccEmb_two]
  exact ((((hF.pull _).mul (hF.pull _)).mul hΦ).mul ((hF.inv h0).pull _)).mul ((hF.inv h0).pull _)

end Families

section Twist

variable {k : Type u} [CommRing k] [Algebra ℚ k]

theorem symPrimitive_add (g : Type v) [LieRing g] [LieAlgebra k g]
    (x y : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    symPrimitive k g (x + y) = symPrimitive k g x + symPrimitive k g y := by
  unfold symPrimitive symmNormalise
  rw [LinearMap.dyadicInverse_add (exists_isDyadicDecomp k g x) (exists_isDyadicDecomp k g y)]
  unfold pairHomotopy
  simp only [map_add, map_sub, map_neg, smul_add, smul_sub, smul_neg]
  abel

theorem symPrimitive_mem_below {g : Type v} [LieRing g] [LieAlgebra k g] (φ : g →ₗ⁅k⁆ g) {d : ℕ}
    {x : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g}
    (hx : x ∈ below (mapOn k (Fin 3) φ).toRingHom.toAddMonoidHom d) :
    symPrimitive k g x ∈ below (mapOn k (Fin 2) φ).toRingHom.toAddMonoidHom d := by
  have h : ∀ x, mapOn k (Fin 2) φ (symPrimitive k g x) = symPrimitive k g (mapOn k (Fin 3) φ x) :=
    mapOn_symPrimitive k φ
  have hadd := symPrimitive_add (k := k) g
  generalize symPrimitive k g = P at h hadd ⊢
  exact apply_mem_below P hadd (fun x => (h x).symm) hx

variable {ι : Type*} {g : ι → Type v} [∀ i, LieRing (g i)] [∀ i, LieAlgebra k (g i)]
  {φ : ∀ i, g i →ₗ⁅k⁆ g i}
  {Φ Φ' : ∀ i, PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k (g i))}

theorem coeff_zero_twistSeq {g : Type v} [LieRing g] [LieAlgebra k g]
    (P : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)
    (Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) (n : ℕ) :
    PowerSeries.coeff 0 (twistSeq k g P Φ Φ' n).val = 1 :=
  (twistSeq_eqBelow P Φ Φ' (Nat.zero_le n) 0 Nat.one_pos).trans PowerSeries.coeff_zero_one

theorem IsBounded.twistSeq (hΦ : IsBounded φ Φ) (hΦ' : IsBounded φ Φ') (n : ℕ) :
    IsBounded φ fun i =>
      (LieAlgebra.twistSeq k (g i) (symPrimitive k (g i)) (Φ i) (Φ' i) n).val := by
  induction n with
  | zero => exact isBounded_one
  | succ n ih =>
    have h : ∀ i, (LieAlgebra.twistSeq k (g i) (symPrimitive k (g i)) (Φ i) (Φ' i) (n + 1)).val =
        (1 + PowerSeries.monomial (n + 1) (symPrimitive k (g i) (PowerSeries.coeff (n + 1)
          (Φ' i - UniversalEnvelopingAlgebra.twistedAssociator k (g i)
            (LieAlgebra.twistSeq k (g i) (symPrimitive k (g i)) (Φ i) (Φ' i) n)⁻¹ (Φ i))))) *
          (LieAlgebra.twistSeq k (g i) (symPrimitive k (g i)) (Φ i) (Φ' i) n).val := fun i => by
      rw [← PowerSeries.val_oneAddMonomial, ← Units.val_mul]
      rfl
    simp only [h]
    refine (isBounded_one.add (isBounded_monomial _ ?_)).mul ih
    obtain ⟨d, hd⟩ := (hΦ'.sub (ih.twistedAssociator
      (fun i => coeff_zero_twistSeq _ _ _ n) hΦ)) (n + 1)
    exact ⟨d, fun i => symPrimitive_mem_below (φ i) (hd i)⟩

/-- The twist between two families of bounded degrees has bounded degrees. -/
theorem IsBounded.twistBetween (hΦ : IsBounded φ Φ) (hΦ' : IsBounded φ Φ') :
    IsBounded φ fun i =>
      (LieAlgebra.twistBetween k (g i) (symPrimitive k (g i)) (Φ i) (Φ' i)).val := fun m => by
  obtain ⟨d, hd⟩ := hΦ.twistSeq hΦ' m m
  refine ⟨d, fun i => ?_⟩
  rw [twistBetween_eqBelow _ _ _ m m (Nat.lt_succ_self m)]
  exact hd i

end Twist

section Descent

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K] {ι : Type*}
  {g : ι → Type u} [∀ i, LieRing (g i)] [∀ i, LieAlgebra k (g i)] {φ : ∀ i, g i →ₗ⁅k⁆ g i} {n : ℕ}

theorem IsBounded.baseChange
    {F : ∀ i, PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k (g i))}
    (hF : IsBounded φ F) : IsBounded (fun i => extendScalarsHom k K (φ i)) fun i =>
      PowerSeries.map (UniversalEnvelopingAlgebra.baseChange k K (g i) (Fin n)) (F i) := fun m => by
  obtain ⟨d, hd⟩ := hF m
  refine ⟨d, fun i => ?_⟩
  rw [PowerSeries.coeff_map]
  exact map_mem_below (UniversalEnvelopingAlgebra.baseChange k K (g i) (Fin n)).toAddMonoidHom
    (fun x => ((baseChangeCompatible_mapOn k K (Fin n) (φ i)).map_baseChange x).symm) (hd i)

theorem IsBounded.retractSeries (r : K →ₗ[k] k)
    {F : ∀ i, PowerSeries (⨂[K] (_ : Fin n), UniversalEnvelopingAlgebra K (K ⊗[k] g i))}
    (hF : IsBounded (fun i => extendScalarsHom k K (φ i)) F) : IsBounded φ fun i =>
      UniversalEnvelopingAlgebra.retractSeries k K (g i) (Fin n) r (F i) := fun m => by
  obtain ⟨d, hd⟩ := hF m
  refine ⟨d, fun i => ?_⟩
  rw [coeff_retractSeries]
  exact map_mem_below (AddMonoidHom.mk' (retract k K (g i) (Fin n) r) (map_add _))
    (fun x => (baseChangeCompatible_mapOn k K (Fin n) (φ i)).retract_map r x) (hd i)

variable [Algebra ℚ K]

theorem IsBounded.descent (r : K →ₗ[k] k)
    {Ψ : ∀ i, PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g i))}
    (hΨ : IsBounded (fun i => extendScalarsHom k K (φ i)) Ψ) (m : ℕ) : IsBounded φ fun i =>
      LieAlgebra.descent k K (g i) r (symPrimitive K (K ⊗[k] g i)) (Ψ i) m := by
  have h : ∀ j, IsBounded φ fun i =>
      descentSeq k K (g i) r (symPrimitive K (K ⊗[k] g i)) (Ψ i) m j := fun j => by
    induction j with
    | zero => exact hΨ.retractSeries r
    | succ j ih =>
      exact ((hΨ.twistSeq ih.baseChange (m + j)).twistedAssociator
        (fun i => coeff_zero_twistSeq _ _ _ _) hΨ).retractSeries r
  intro l
  obtain ⟨d, hd⟩ := h (l - m) l
  refine ⟨d, fun i => ?_⟩
  change PowerSeries.coeff l (PowerSeries.mk _) ∈ _
  rw [PowerSeries.coeff_mk]
  exact hd i

end Descent

section KZ

variable {K : Type u} [CommRing K] [Algebra ℂ K] {ι : Type*} {g : ι → Type u} [∀ i, LieRing (g i)]
  [∀ i, LieAlgebra K (g i)] {φ : ∀ i, g i →ₗ⁅K⁆ g i}

attribute [local instance] LieAlgebra.KZSeries.complexAlgebra

theorem isBounded_kzSeries {t : ∀ i, g i ⊗[K] g i}
    (ht : ∀ i, TensorProduct.map (φ i : g i →ₗ[K] g i) (φ i : g i →ₗ[K] g i) (t i) =
      (4 : K) • t i) :
    IsBounded φ fun i => kzSeries K (g i) (t i) := fun m =>
  ⟨2 * m, fun i => AddSubgroup.subset_closure ⟨2 * m, le_rfl, by
    have h1 := congrArg (PowerSeries.coeff m) (map_kzSeries K (φ i) (t i))
    rw [PowerSeries.coeff_map, ht] at h1
    refine h1.trans ?_
    change _ = (2 ^ (2 * m) : ℕ) • PowerSeries.coeff m (kzSeries K (g i) (t i))
    have h2 : ∀ a b : Fin 3, algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ •
        legPair K (g i) 3 a b ((4 : K) • t i) = algebraMap ℂ K 4 •
          (algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • legPair K (g i) 3 a b (t i)) :=
      fun a b => by rw [map_smul, smul_comm, map_ofNat]
    have h3 : ∀ x y : ⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (g i),
        PowerSeries.coeff m (Associator.eval KZ.phi (algebraMap ℂ K 4 • x) (algebraMap ℂ K 4 • y)) =
          algebraMap ℂ K (4 ^ m) • PowerSeries.coeff m (Associator.eval KZ.phi x y) :=
      fun x y => KZAssociator.coeff_eval_phi_smul (4 : ℂ) x y m
    rw [KZSeries.kzSeries_eq, KZSeries.kzSeries_eq, h2, h2, h3, map_pow, map_ofNat,
      ← Nat.cast_smul_eq_nsmul K, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
    norm_num⟩⟩

end KZ

section Rational

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The coefficients of the rational associator have bounded degrees. -/
theorem isBounded_ratAssociator {k : Type u} [CommRing k] [Algebra ℚ k] {ι : Type*} {g : ι → Type u}
    [∀ i, LieRing (g i)] [∀ i, LieAlgebra k (g i)] {φ : ∀ i, g i →ₗ⁅k⁆ g i} {t : ∀ i, g i ⊗[k] g i}
    (ht : ∀ i, TensorProduct.map (φ i : g i →ₗ[k] g i) (φ i : g i →ₗ[k] g i) (t i) =
      (4 : k) • t i) :
    IsBounded φ fun i => ratAssociator k (g i) (t i) := by
  refine (isBounded_kzSeries fun i => ?_).descent (tensorComplexForm k) 3
  rw [map_extendScalarsTensor, ht, map_smul, ← algebraMap_smul (k ⊗[ℚ] ℂ) (4 : k), map_ofNat]

end Rational

section Symbols

variable (k : Type u) [CommRing k] (X : Type w) (n : ℕ)

/-- The endomorphism of a free Lie algebra that doubles the generators. -/
noncomputable def doubling : FreeLieAlgebra k X →ₗ⁅k⁆ FreeLieAlgebra k X :=
  FreeLieAlgebra.lift k fun z => (2 : k) • FreeLieAlgebra.of k z

variable {k X n}

local notation "S" => symbolSpan k X n
local notation "δ" => mapOn k (Fin n) (doubling k X)

theorem mapOn_doubling_sub {x} (hx : x ∈ S) :
    δ x - (2 : k) • x ∈ (1 : Submodule k (⨂[k] (_ : Fin n),
      UniversalEnvelopingAlgebra k (FreeLieAlgebra k X))) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨z, rfl⟩
    · rw [map_one]
      exact sub_mem (Submodule.one_le.1 le_rfl) (Submodule.smul_mem _ _ (Submodule.one_le.1 le_rfl))
    · have h : δ (legι k (FreeLieAlgebra k X) n z.1 (FreeLieAlgebra.of k z.2)) =
          (2 : k) • legι k (FreeLieAlgebra k X) n z.1 (FreeLieAlgebra.of k z.2) := by
        rw [← legAt_fin, mapOn_legAt, doubling, FreeLieAlgebra.lift_of_apply, map_smul]
      dsimp only
      rw [h, sub_self]
      exact zero_mem _
  | zero => rw [map_zero, smul_zero, sub_zero]; exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, smul_add, add_sub_add_comm]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul, smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ c hx

theorem one_le_symbolSpan : 1 ≤ S := Submodule.one_le.2 one_mem_symbolSpan

theorem mapOn_doubling_mem {x} (hx : x ∈ S) : δ x ∈ S := by
  rw [← sub_add_cancel (δ x) ((2 : k) • x)]
  exact add_mem (one_le_symbolSpan (mapOn_doubling_sub hx)) (Submodule.smul_mem _ _ hx)

/-- On elements of degree at most `d`, the doubling minus `2 ^ d` lowers the degree. -/
theorem mapOn_doubling_sub_pow {d : ℕ} {x} (hx : x ∈ S ^ d) :
    δ x - (2 : k) ^ d • x ∈ (match d with | 0 => ⊥ | d + 1 => S ^ d : Submodule k _) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, pow_zero, one_smul, sub_self]
    exact zero_mem _
  | add x y i _ _ hx hy =>
    rw [map_add, smul_add, add_sub_add_comm]
    exact add_mem hx hy
  | mem_mul a ha i x hx' hx =>
    have e : δ (a * x) - (2 : k) ^ (i + 1) • (a * x) =
        δ a * (δ x - (2 : k) ^ i • x) + (2 : k) ^ i • ((δ a - (2 : k) • a) * x) := by
      rw [map_mul, mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, pow_succ]
      abel
    change δ (a * x) - (2 : k) ^ (i + 1) • (a * x) ∈ S ^ i
    rw [e]
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · match i with
      | 0 =>
        have h : δ x - (2 : k) ^ 0 • x = 0 := hx
        rw [h, mul_zero]
        exact zero_mem _
      | i + 1 =>
        rw [pow_succ']
        exact Submodule.mul_mem_mul (mapOn_doubling_mem ha) hx
    · rw [← one_mul (S ^ i)]
      exact Submodule.mul_mem_mul (mapOn_doubling_sub ha) hx'

theorem exists_mem_symbolSpan_pow (x : ⨂[k] (_ : Fin n),
    UniversalEnvelopingAlgebra k (FreeLieAlgebra k X)) : ∃ d, x ∈ S ^ d := by
  let T : Subalgebra k (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k (FreeLieAlgebra k X)) :=
    { carrier := {x | ∃ d, x ∈ S ^ d}
      mul_mem' := fun {_ _} ⟨d, hd⟩ ⟨e, he⟩ =>
        ⟨d + e, by rw [pow_add]; exact Submodule.mul_mem_mul hd he⟩
      add_mem' := fun {_ _} ⟨d, hd⟩ ⟨e, he⟩ =>
        ⟨max d e, add_mem (symbolSpan_pow_mono (le_max_left d e) hd)
          (symbolSpan_pow_mono (le_max_right d e) he)⟩
      algebraMap_mem' := fun c => ⟨0, by rw [pow_zero]; exact Submodule.algebraMap_mem c⟩ }
  let H : LieSubalgebra k (FreeLieAlgebra k X) :=
    { carrier := {y | ∀ i, legι k (FreeLieAlgebra k X) n i y ∈ T}
      add_mem' := fun {_ _} h h' i => by rw [map_add]; exact add_mem (h i) (h' i)
      zero_mem' := fun i => by rw [map_zero]; exact zero_mem T
      smul_mem' := fun c _ h i => by rw [map_smul]; exact T.smul_mem (h i) c
      lie_mem' := fun {_ _} h h' i => by
        rw [legι_lie]
        exact sub_mem (mul_mem (h i) (h' i)) (mul_mem (h' i) (h i)) }
  have hof : ∀ z, FreeLieAlgebra.of k z ∈ H := fun z i =>
    ⟨1, by rw [pow_one]; exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(i, z), rfl⟩)⟩
  have hH : ∀ y, y ∈ H := fun y => by
    have h : H.incl.comp (FreeLieAlgebra.lift k fun z => (⟨FreeLieAlgebra.of k z, hof z⟩ : H)) =
        LieHom.id := FreeLieAlgebra.hom_ext fun z => by
      rw [LieHom.comp_apply, FreeLieAlgebra.lift_of_apply]
      rfl
    have h' := LieHom.congr_fun h y
    rw [LieHom.comp_apply] at h'
    rw [← LieHom.id_apply (R := k) y, ← h']
    exact Subtype.property _
  exact mem_of_forall_legAt k (FreeLieAlgebra k X) T (fun i y => hH y i) x

variable [Algebra ℚ k]

theorem mem_symbolSpan_pow_of_eigen {j : ℕ} {x} (h : δ x = (2 : k) ^ j • x) (N : ℕ)
    (hx : x ∈ S ^ N) : x ∈ S ^ j := by
  induction N with
  | zero => exact symbolSpan_pow_mono (Nat.zero_le j) hx
  | succ N ih =>
    rcases Nat.lt_or_ge N j with hN | hN
    · exact symbolSpan_pow_mono hN hx
    · refine ih ?_
      have h1 : δ x - (2 : k) ^ (N + 1) • x ∈ S ^ N := mapOn_doubling_sub_pow hx
      rw [h, ← sub_smul, LinearMap.two_pow_sub_two_pow_eq_algebraMap] at h1
      have h2 := Submodule.smul_mem _ (algebraMap ℚ k ((2 : ℚ) ^ j - 2 ^ (N + 1))⁻¹) h1
      rwa [smul_smul, ← map_mul, inv_mul_cancel₀
        (LinearMap.two_pow_sub_two_pow_ne_zero (by omega)), map_one, one_smul] at h2

/-- **The sums of eigenvectors are the elements of bounded degree** in the generators. -/
theorem mem_below_iff {d : ℕ} {x} : x ∈ below (δ).toRingHom.toAddMonoidHom d ↔ x ∈ S ^ d := by
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, hx⟩ := hx
      obtain ⟨N, hN⟩ := exists_mem_symbolSpan_pow x
      refine symbolSpan_pow_mono hj (mem_symbolSpan_pow_of_eigen (hx.trans ?_) N hN)
      rw [← Nat.cast_smul_eq_nsmul k, Nat.cast_pow, Nat.cast_ofNat]
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | neg x _ hx => exact neg_mem hx
  · intro hx
    have hsmul : ∀ (c : k) {e : ℕ} {y}, y ∈ below (δ).toRingHom.toAddMonoidHom e →
        c • y ∈ below (δ).toRingHom.toAddMonoidHom e := fun c _ _ hy =>
      map_mem_below (DistribMulAction.toAddMonoidHom _ c) (fun z => (map_smul δ c z).symm) hy
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact hsmul r (one_mem_below _ 0)
    | add x y i _ _ hx hy => exact add_mem hx hy
    | mem_mul a ha i x _ hx =>
      rw [Nat.succ_eq_add_one, add_comm]
      refine mul_mem_below ?_ hx
      induction ha using Submodule.span_induction with
      | mem a ha =>
        rcases ha with rfl | ⟨z, rfl⟩
        · exact one_mem_below _ 1
        · refine AddSubgroup.subset_closure ⟨1, le_rfl, ?_⟩
          change δ _ = _
          dsimp only
          rw [← legAt_fin, mapOn_legAt, doubling, FreeLieAlgebra.lift_of_apply, map_smul, pow_one,
            ← Nat.cast_smul_eq_nsmul k, Nat.cast_ofNat]
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | smul c a _ ha => exact hsmul c ha

end Symbols

end LieAlgebra.FormulaDegree
