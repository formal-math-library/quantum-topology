/-
The action of an R-matrix and translations.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.ActionLaw
import Canon.Lemmas.FurtherTheory.GiventalAction.TailGraphs
import Canon.Lemmas.FurtherTheory.GiventalAction.TranslationAdd
import Canon.Lemmas.FurtherNotions.GiventalAction.GraphSum
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.GluingLaws

/-!
# Sums over stable graphs intertwine the translations

On the Deligne–Mumford spaces take sums over stable graphs with a series `L` at the legs and a
symmetric series at the edges.  The translate of the sum for `Θ` by a series `T(z)` is the sum for
the translate of `Θ` by `L(z)T(z)`.  For an `R`-matrix `L` is `R⁻¹`.

Route: a translation is the exponential of the insertion of one more point, which is forgotten.
The legs of the graphs give the new point `L(ψ)T(ψ)`, and the new points of a graph are shared
between its vertices.

## Main results

* `FurtherTheory.Intertwining.isTranslation_iff_isGraphSum`: the law.
* `FurtherTheory.Intertwining.isTranslation_iff_isRMatrixAction`: for an `R`-matrix.
* `FurtherTheory.Intertwining.isRMatrixAction_isTranslation_mul_iff`: how both compose.
-/

open AlgebraicTopology Finset ModuliIntersectionData StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon FurtherTheory.Tail FurtherTheory.Translation
open FurtherNotions.GiventalAction TensorProduct

noncomputable section

namespace FurtherTheory.Intertwining

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ}
  (b : Module.Basis (Fin r) ℂ V)

/-- A family of classes at the basis vectors, with powers of `ψ`. -/
def indexed : M.ClassFamily V →ₗ[ℂ] IndexedFamily M r where
  toFun Θ g n p := Θ g n (fun a => b (p a).2) * psiProduct M fun a => (p a).1
  map_add' Θ Θ' := by
    funext g n p
    simp [add_mul]
  map_smul' t Θ := by
    funext g n p
    simp

/-- The series at a new point, without its first `ψ`, in coordinates. -/
def tailNumbers (a : ℕ → V) (x : ℕ × Fin r) : ℂ := b.repr (a (x.1 + 1)) x.2

variable (hM : M.IsDeligneMumford) {Θ : M.ClassFamily V} (hΘ : Θ ∈ naturalFamilies M V)

/-- A product of powers of `ψ`, one factor more. -/
theorem psiProduct_snoc {g n : ℕ} (k : Fin n → ℕ) (l : ℕ) :
    psiProduct M (g := g) (Fin.snoc k l : Fin (n + 1) → ℕ) =
      (List.ofFn fun j => M.psiClass (g := g) j.castSucc ^ k j).prod *
        M.psiClass (Fin.last n) ^ l := by
  rw [psiProduct, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  simp

include hM hΘ

/-- **One more point**, in coordinates. -/
theorem indexed_derivative {a : ℕ → V} (ha : a 0 = 0) {g n : ℕ} (h : 2 < 2 * g + n) :
    indexed b (derivative M a Θ) g n = tail M (tailNumbers b a) (indexed b Θ) g n := by
  funext p
  have h1 := IsPushforward.projection (isPushforward_derivative hM a Θ h
    (K := 3 * g + n + 1) (by omega) fun i => b (p i).2) (psiProduct M fun i => (p i).1)
  refine IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM h) h1 ?_
  refine Eq.mp ?_ (isPushforward_tail_self hM (tailNumbers b a) (indexed b Θ) h p)
  congr 1
  obtain ⟨⟨W, hW⟩, -⟩ := hΘ g (n + 1) (by omega)
  rw [Fin.sum_univ_succ, Fin.val_zero, ha, eq_zero_of_mem hΘ (by omega) _ ⟨Fin.last n, by simp⟩,
    zero_mul, zero_add, Finset.sum_mul, Finset.sum_product, Finset.sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : W (Fin.snoc (fun i => b (p i).2) (a (k + 1))) =
      ∑ i, b.repr (a (k + 1)) i • W (Fin.snoc (fun i => b (p i).2) (b i)) := by
    have := map_sum (W.curryRight fun i => b (p i).2) (fun i => b.repr (a (k + 1)) i • b i) univ
    simpa only [b.sum_repr, MultilinearMap.curryRight_apply, map_smul] using this
  have e2 : ∀ i, indexed b Θ g (n + 1) (Fin.snoc p ((k : ℕ), i)) =
      W (Fin.snoc (fun i => b (p i).2) (b i)) *
        ((List.ofFn fun j => M.psiClass (g := g) j.castSucc ^ (p j).1).prod *
          M.psiClass (Fin.last n) ^ (k : ℕ)) := fun i => by
    rw [← psiProduct_snoc, ← hW]
    refine congrArg₂ (fun v m => Θ g (n + 1) v * psiProduct M m) ?_ ?_ <;>
      exact funext fun j => by cases j using Fin.lastCases <;> simp
  have hc := fun x => commute_psiClass M (g := g) (Fin.last n) x
  have e3 := psiClass_castSucc_pow_mul hM h (fun j => j) (fun j => (p j).1) (Nat.succ_ne_zero k)
  rw [hW, Fin.val_succ, e1, mul_assoc, ((hc _).pow_left _).eq, psiProduct, ← e3, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e2, mul_smul_comm, smul_mul_assoc, tailNumbers, ← mul_assoc, (hc _).eq, mul_assoc,
    (hc _).eq, mul_assoc, ← pow_succ]

/-- Several more points, in coordinates. -/
theorem indexed_derivative_pow {a : ℕ → V} (ha : a 0 = 0) (m : ℕ) {g n : ℕ}
    (h : 2 < 2 * g + n) :
    indexed b ((derivative M a ^ m) Θ) g n =
      (tail M (tailNumbers b a) ^ m) (indexed b Θ) g n := by
  induction m generalizing Θ with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih (derivative_mem hM a hΘ), pow_succ, Module.End.mul_apply]
    exact tail_pow_congr _ m (indexed_derivative b hM hΘ ha (by omega))

omit hM hΘ

section Legs

variable (L : ℕ → Module.End ℂ V) {X : IndexedFamily M r}

/-- Vectors at the legs, moved by `L(ψ)`. -/
def legs : IndexedFamily M r →ₗ[ℂ] M.ClassFamily V where
  toFun X g n v := ∑ p ∈ Fintype.piFinset fun _ => range (3 * g + n) ×ˢ univ,
    legNumbers L b v p • X g n p
  map_add' X Y := by
    funext g n v
    simp [Finset.sum_add_distrib]
  map_smul' t X := by
    funext g n v
    simp [Finset.smul_sum, smul_comm t]

variable (hX : IsVertexClass X)

include hM hX

/-- The definition, with any larger bound on the powers of `ψ`. -/
theorem legs_apply {g n K : ℕ} (h : 2 < 2 * g + n) (hK : 3 * g + n - 2 ≤ K) (v : Fin n → V) :
    legs b L X g n v =
      ∑ p ∈ Fintype.piFinset fun _ => range K ×ˢ univ, legNumbers L b v p • X g n p := by
  classical
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have key : ∀ B, 3 * g + n - 2 ≤ B →
      ∑ p ∈ Fintype.piFinset fun _ => range B ×ˢ univ, legNumbers L b v p • X g n p =
        ∑ p ∈ Fintype.piFinset fun _ => nodeIndex g n r, legNumbers L b v p • X g n p :=
      fun B hL => by
    refine (Finset.sum_subset (Fintype.piFinset_subset _ _ fun _ =>
      Finset.product_subset_product_left (Finset.range_subset_range.2 hL)) fun p _ hp => ?_).symm
    obtain ⟨j, hj⟩ : ∃ j, 3 * g + n - 2 ≤ (p j).1 := by simpa [nodeIndex] using hp
    rw [eq_zero_of_le C H hX h j p hj, smul_zero]
  exact (key _ (by omega)).trans (key K hK).symm

omit b in
/-- `ψ` raises the power at a point. -/
theorem mul_psiClass_pow {g n : ℕ} (h : 2 < 2 * g + n) (p : Fin n → ℕ × Fin r) (j : Fin n) (k : ℕ) :
    X g n p * M.psiClass j ^ k = X g n (Function.update p j ((p j).1 + k, (p j).2)) := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have e := C.psiClass_pow_mul_graphCoeff H (E := fun _ _ => 0) hX (fun _ _ => rfl) 0 h j p k
  rwa [graphCoeff_zero, graphCoeff_zero, ((commute_psiClass M j _).pow_left k).eq] at e

/-- **One more leg**: the new point carries `L(ψ)T(ψ)`. -/
theorem derivative_legs {a T : ℕ → V} (hT : T 0 = 0)
    (ha : ∀ k, a k = ∑ q ∈ antidiagonal k, L q.1 (T q.2)) {g n : ℕ} (h : 2 < 2 * g + n) :
    derivative M T (legs b L X) g n = legs b L (tail M (tailNumbers b a) X) g n := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  funext v
  set B := 3 * g + n with hB
  have h' : 2 < 2 * g + (n + 1) := by omega
  have h1 := isPushforward_derivative hM T (legs b L X) h (K := B) (by omega) v
  have h2 := IsPushforward.sum (s := Fintype.piFinset fun _ : Fin n => range (3 * g + n) ×ˢ univ)
    fun p _ => IsPushforward.smul (legNumbers L b v p)
      (isPushforward_tail_self hM (tailNumbers b a) X h p)
  refine IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM h) h1 (Eq.mp ?_ h2)
  congr 1
  simp only [legs_apply b hM L hX h' (show 3 * g + (n + 1) - 2 ≤ B by omega), sum_piFinset_snoc,
    legNumbers_snoc, mul_smul, ← Finset.smul_sum, Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  let φ : ℕ → Fin r → ComplexCohomology (M.space g (n + 1)) := fun m i =>
    X g (n + 1) (Fin.snoc p (m, i))
  have hφ : ∀ m i, B ≤ m → φ m i = 0 := fun m i hm =>
    eq_zero_of_le C H hX h' (Fin.last n) _ (by simp; omega)
  have hψ : ∀ m i k, φ m i * M.psiClass (Fin.last n) ^ k = φ (m + k) i := fun m i k => by
    simp only [φ, mul_psiClass_pow hM hX h', Fin.snoc_last, Fin.update_snoc_last]
  have hleft : M.psiClass (Fin.last n) * ∑ x ∈ range B ×ˢ univ, tailNumbers b a x •
      X g (n + 1) (Fin.snoc p x) = ∑ i, ∑ m ∈ range B, b.repr (a m) i • φ m i := by
    have ha0 : a 0 = 0 := by simp [ha, hT]
    rw [Finset.sum_product_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∑ m ∈ range (B + 1), b.repr (a m) i • φ m i =
        ∑ m ∈ range B, b.repr (a m) i • φ m i := by
      rw [Finset.sum_range_succ, hφ B i le_rfl, smul_zero, add_zero]
    rw [← e, Finset.sum_range_succ', ha0, map_zero, Finsupp.zero_apply, zero_smul, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_smul_comm, (commute_psiClass M _ _).eq, ← hψ m i 1, pow_one]
    rfl
  refine hleft.trans ?_
  rw [← Finset.sum_range fun k => ∑ x ∈ range B ×ˢ univ,
    b.repr (L x.1 (T k)) x.2 • (X g (n + 1) (Fin.snoc p x) * M.psiClass (Fin.last n) ^ k)]
  simp only [Finset.sum_product_right]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) Finset.sum_comm
  have e := sum_range_diag_flip B fun j k => b.repr (L j (T k)) i • φ (j + k) i
  refine Eq.trans ?_ (e.trans (Eq.trans ?_ Finset.sum_comm))
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [ha, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum, Finsupp.finsetSum_apply,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    refine (Finset.sum_subset (range_subset_range.2 (Nat.sub_le _ _)) fun k _ hk => ?_).trans
      (Finset.sum_congr rfl fun k _ => by rw [← hψ])
    rw [hφ _ i (by simp at hk; omega), smul_zero]

/-- Several more legs. -/
theorem derivative_pow_legs {a T : ℕ → V} (hT : T 0 = 0)
    (ha : ∀ k, a k = ∑ q ∈ antidiagonal k, L q.1 (T q.2)) (m : ℕ) :
    (derivative M T ^ m) (legs b L X) = legs b L ((tail M (tailNumbers b a) ^ m) X) := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih =>
    have e : derivative M T (legs b L X) = legs b L (tail M (tailNumbers b a) X) := by
      funext g n
      by_cases h : 2 < 2 * g + n
      · exact derivative_legs b hM L hX hT ha h
      · funext v
        simp [derivative, legs, tail, h]
    rw [pow_succ, Module.End.mul_apply, e, ih (isVertexClass_tail hM hX _), pow_succ,
      Module.End.mul_apply]

omit hM in
/-- The family of the legs is multilinear and natural. -/
theorem legs_mem : legs b L X ∈ naturalFamilies M V := by
  classical
  intro g n h
  refine ⟨⟨∑ p ∈ Fintype.piFinset fun _ : Fin n => range (3 * g + n) ×ˢ univ,
    ((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap fun j =>
      (b.coord (p j).2).comp (L (p j).1)).smulRight (X g n p), fun v => ?_⟩,
    fun σ v => ?_⟩
  · simp [legs, legNumbers]
  · refine (map_sum _ _ _).trans (Finset.sum_bij' (fun p _ => p ∘ σ) (fun p _ => p ∘ σ.symm)
      ?_ ?_ ?_ ?_ ?_)
    · exact fun p hp => Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.1 hp _
    · exact fun p hp => Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.1 hp _
    · exact fun p _ => funext fun a => by simp
    · exact fun p _ => funext fun a => by simp
    · intro p _
      rw [map_smul, hX.relabel g n h]
      exact congrArg (· • _)
        (Equiv.prod_comp σ fun a => b.repr (L (p a).1 (v a)) (p a).2).symm

end Legs

omit [AddCommGroup V] [Module ℂ V] in
/-- A derivative of even classes is even. -/
theorem isEvenClass_derivative_pow (hM : M.IsDeligneMumford) (a : ℕ → V) (m : ℕ)
    {Θ : M.ClassFamily V} (heven : ∀ g n, 2 < 2 * g + n → ∀ v, IsEvenClass (Θ g n v)) :
    ∀ g n, 2 < 2 * g + n → ∀ v, IsEvenClass ((derivative M a ^ m) Θ g n v) := by
  have H := intersectionFacts_of_isDeligneMumford hM
  induction m generalizing Θ with
  | zero => exact heven
  | succ m ih =>
    refine ih (Θ := derivative M a Θ) fun g n h v => ?_
    refine isEvenClass_of_isPushforward H h (fun q hq x hx => H.toIntegralFacts.eq_zero
      (by omega) hx (by rintro rfl; exact (Nat.not_odd_iff_even.2 (even_two_mul _)) hq)) ?_
      (isPushforward_derivative hM a Θ h le_rfl v)
    exact IsEvenClass.sum fun k _ => (heven g (n + 1) (by omega) _).mul
      ((isEvenClass_of_isPureDegree even_two ⟨M.psi _, rfl⟩).pow _)

/-- A translate of a family of even classes is one. -/
theorem isEvenClass_of_isTranslation {a : ℕ → V} (ha : ∀ k < 2, a k = 0) {Θ Θ' : M.ClassFamily V}
    (h' : M.IsTranslation a Θ Θ') (heven : ∀ g n, 2 < 2 * g + n → ∀ v, IsEvenClass (Θ g n v)) :
    ∀ g n, 2 < 2 * g + n → ∀ v, IsEvenClass (Θ' g n v) := fun g n h v => by
  rw [(isTranslation_iff h'.1 ha ⟨Θ, h'.2.2.1⟩ Θ').1 h' g n _ h le_rfl v]
  refine IsEvenClass.sum fun m _ => ?_
  rw [coe_derivativeOn_pow]
  exact (isEvenClass_derivative_pow h'.1 a m heven g n h v).smul _

/-- Such a family, as multilinear maps in all types. -/
theorem exists_multilinearMap {Φ : M.ClassFamily V} (hΦ : Φ ∈ naturalFamilies M V) :
    ∃ W : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)),
      ∀ g n, 2 < 2 * g + n → ∀ v, Φ g n v = W g n v := by
  choose W hW using fun g n h => (hΦ g n h).1
  exact ⟨fun g n => if h : 2 < 2 * g + n then W g n h else 0, fun g n h v => by
    simp only [h, ↓reduceDIte, hW g n h v]⟩

/-- The series `L(z)T(z)` starts in degree two with `T`. -/
theorem sum_apply_eq_zero (L : ℕ → Module.End ℂ V) {T : ℕ → V} (hT : ∀ k < 2, T k = 0) :
    ∀ k < 2, ∑ q ∈ antidiagonal k, L q.1 (T q.2) = 0 := fun k hk =>
  Finset.sum_eq_zero fun q hq => by
    rw [hT q.2 (by have := mem_antidiagonal.1 hq; omega), map_zero]

variable [FiniteDimensional ℂ V]

/-- **Graph sums intertwine the translations**, on the Deligne–Mumford spaces: with `L` at the legs
and a symmetric series at the edges, the translate by `T(z)` of the sum for `Θ` is the sum for the
translate of `Θ` by `L(z)T(z)`. -/
theorem isTranslation_iff_isGraphSum (L : ℕ → Module.End ℂ V) {S : ℕ → ℕ → V ⊗[ℂ] V}
    (hS : ∀ a c, TensorProduct.comm ℂ V V (S a c) = S c a) {T a : ℕ → V} (hT : ∀ k < 2, T k = 0)
    (ha : ∀ k, a k = ∑ q ∈ antidiagonal k, L q.1 (T q.2)) {Θ Θ' Ω : M.ClassFamily V}
    (heven : ∀ g n, 2 < 2 * g + n → ∀ v, IsEvenClass (Θ g n v)) (h₁ : M.IsTranslation a Θ Θ')
    (h₂ : IsGraphSum L S Θ Ω) (Ω' : M.ClassFamily V) :
    M.IsTranslation T Ω Ω' ↔ IsGraphSum L S Θ' Ω' := by
  classical
  obtain ⟨hM, -, hΘ, -⟩ := id h₁
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have ha' : ∀ k < 2, a k = 0 := fun k hk => (ha k).trans (sum_apply_eq_zero L hT k hk)
  let b := Module.finBasis ℂ V
  let u := tailNumbers b a
  let E := edgeNumbers S b
  have hE : ∀ x y, E x y = E y x := edgeNumbers_comm hS b
  have hΘ' := mem_of_isTranslation h₁
  have heven' := isEvenClass_of_isTranslation ha' h₁ heven
  rw [isTranslation_iff hM ha' ⟨Θ, hΘ⟩] at h₁
  simp only [coe_derivativeOn_pow] at h₁
  obtain ⟨W, hW⟩ := exists_multilinearMap hΘ
  obtain ⟨W', hW'⟩ := exists_multilinearMap hΘ'
  have hWeven : ∀ g n, 2 < 2 * g + n → ∀ v, IsEvenClass (W g n v) := fun g n h v =>
    hW g n h v ▸ heven g n h v
  have hWrel : ∀ g n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) v,
      ComplexCohomology.pullback (M.relabel (g := g) σ).hom (W g n v) = W g n (v ∘ σ) :=
    fun g n h σ v => by rw [← hW g n h, ← hW g n h, (hΘ g n h).2]
  have hWeven' : ∀ g n, 2 < 2 * g + n → ∀ v, IsEvenClass (W' g n v) := fun g n h v =>
    hW' g n h v ▸ heven' g n h v
  have hWrel' : ∀ g n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) v,
      ComplexCohomology.pullback (M.relabel (g := g) σ).hom (W' g n v) = W' g n (v ∘ σ) :=
    fun g n h σ v => by rw [← hW' g n h, ← hW' g n h, (hΘ' g n h).2]
  have hc := isVertexClass_vertexCoeff C.toPsiGluingFacts W hWeven hWrel b
  have hc' := isVertexClass_vertexCoeff C.toPsiGluingFacts W' hWeven' hWrel' b
  rw [isGraphSum_iff L S W hW hM hWeven hWrel b] at h₂
  rw [isGraphSum_iff L S W' hW' hM hWeven' hWrel' b]
  have hcΘ : ∀ g n, 2 < 2 * g + n → vertexCoeff M W b g n = indexed b Θ g n := fun g n h =>
    funext fun p => congrArg (· * psiProduct M fun a => (p a).1) (hW g n h _).symm
  have htail : ∀ m g n, 2 < 2 * g + n → (tail M u ^ m) (vertexCoeff M W b) g n =
      indexed b ((derivative M a ^ m) Θ) g n := fun m g n h => by
    rw [tail_pow_congr u m (hcΘ g (n + m) (by omega)),
      indexed_derivative_pow b hM hΘ (ha' 0 two_pos) m h]
  have h₀ : ∀ m, VanishesBelow m ((tail M u ^ m) (vertexCoeff M W b)) := fun m g n h hm => by
    rw [htail m g n h]
    funext p
    have e := derivativeOn_pow_eq_zero hM ha' ⟨Θ, hΘ⟩ h hm fun i => b (p i).2
    rw [coe_derivativeOn_pow] at e
    exact (congrArg (· * psiProduct M fun i => (p i).1) e).trans (zero_mul _)
  have h' : ∀ g n K, 2 < 2 * g + n → 3 * g + n - 2 ≤ K → vertexCoeff M W' b g n =
      (∑ m ∈ range K, (m.factorial : ℂ)⁻¹ • (tail M u ^ m) (vertexCoeff M W b) :
        IndexedFamily M _) g n := fun g n K h hK => by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, htail _ g n h]
    rw [vertexCoeff, ← hW' g n h, h₁ g n K h hK, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => smul_mul_assoc _ _ _
  have hG := isVertexClass_graphCoeff hM hE hc
  have hG' := isVertexClass_graphCoeff hM hE hc'
  -- the action in any stable type, with any larger bound on the number of edges
  have hsum : ∀ (W : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)))
      (hX : ∀ N, IsVertexClass (graphCoeff M E (vertexCoeff M W b) N)) {g n B : ℕ},
      2 < 2 * g + n → 3 * g + n - 2 ≤ B → ∀ v, edgeSum L S W b g n v =
        ∑ N ∈ range B, legs b L (graphCoeff M E (vertexCoeff M W b) N) g n v :=
    fun W hX g n B h hB v => by
      rw [Finset.eventually_constant_sum (fun N hN => by
        rw [legs_apply b hM L (hX N) h le_rfl, Finset.sum_eq_zero fun p _ => by
          rw [graphCoeff_eq_zero_of_edges _ _ N g n h hN, smul_zero]]) hB]
      exact Finset.sum_congr rfl fun N _ => (legs_apply b hM L (hX N) h le_rfl v).symm
  have hΩ : Ω ∈ naturalFamilies M V := fun g n h => by
    have e : Ω g n = ((∑ N ∈ range (3 * g + n - 2), ⟨_, legs_mem b L (hG N)⟩ :
        naturalFamilies M V) : M.ClassFamily V) g n := by
      funext v
      rw [h₂ g n h v, hsum W hG h le_rfl]
      simp
    rw [e]
    exact (∑ N ∈ range (3 * g + n - 2), ⟨_, legs_mem b L (hG N)⟩ : naturalFamilies M V).2 g n h
  have key : ∀ g n K, 2 < 2 * g + n → 3 * g + n - 2 ≤ K → ∀ v : Fin n → V,
      ∑ m ∈ range K, (m.factorial : ℂ)⁻¹ • (derivative M T ^ m) Ω g n v =
        edgeSum L S W' b g n v := fun g n K h hK v => by
    have e : ∀ m ∈ range K, (derivative M T ^ m) Ω g n v = ∑ N ∈ range (3 * g + n + K),
        legs b L ((tail M u ^ m) (graphCoeff M E (vertexCoeff M W b) N)) g n v := fun m hm => by
      have e' : Ω g (n + m) = (∑ N ∈ range (3 * g + n + K),
          legs b L (graphCoeff M E (vertexCoeff M W b) N) : M.ClassFamily V) g (n + m) := by
        funext v
        have := mem_range.1 hm
        rw [h₂ g (n + m) (by omega) v, hsum W hG (by omega) (by omega : _ ≤ 3 * g + n + K)]
        simp
      rw [derivative_pow_congr T m e', map_sum, Finset.sum_apply, Finset.sum_apply,
        Finset.sum_apply]
      exact Finset.sum_congr rfl fun N _ => by
        rw [derivative_pow_legs b hM L (hG N) (hT 0 two_pos) ha m]
    rw [hsum W' hG' h (by omega : _ ≤ 3 * g + n + K), Finset.sum_congr rfl fun m hm =>
      congrArg ((m.factorial : ℂ)⁻¹ • ·) (e m hm)]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun N _ => ?_
    have e1 := graphCoeff_exp_tail u hM hE hc hc' h₀ h' N g n K h hK
    have e2 : ∀ X Y : IndexedFamily M _, X g n = Y g n → legs b L X g n v = legs b L Y g n v :=
      fun X Y hXY => by simp only [legs, LinearMap.coe_mk, AddHom.coe_mk, hXY]
    rw [e2 _ _ e1]
    simp
  refine (isTranslation_iff hM hT ⟨Ω, hΩ⟩ Ω').trans ?_
  simp only [coe_derivativeOn_pow]
  refine ⟨fun hΩ' g n h v => ?_, fun hΩ' g n K h hK v => ?_⟩
  · rw [hΩ' g n _ h le_rfl v, key g n _ h le_rfl v]
  · rw [hΩ' g n h v, key g n K h hK v]

variable {η : LinearMap.BilinForm ℂ V}

/-- **`T(RΘ) = R(T'Θ)` for `T'(z) = R⁻¹(z)T(z)`**, on the Deligne–Mumford spaces. -/
theorem isTranslation_iff_isRMatrixAction (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η)
    {T a : ℕ → V} (hT : ∀ k < 2, T k = 0)
    (ha : ∀ k, a k = ∑ q ∈ antidiagonal k, R.invCoeff q.1 (T q.2)) {Θ Θ' Ω : M.ClassFamily V}
    (heven : ∀ g n, 2 < 2 * g + n → ∀ v, IsEvenClass (Θ g n v))
    (h₁ : M.IsTranslation a Θ Θ') (h₂ : M.IsRMatrixAction hη R Θ Ω) (Ω' : M.ClassFamily V) :
    M.IsTranslation T Ω Ω' ↔ M.IsRMatrixAction hη R Θ' Ω' :=
  isTranslation_iff_isGraphSum R.invCoeff (R.comm_edgeCoeff hη hs) hT ha heven h₁ h₂ Ω'

/-- **Translations and `R`-matrices compose**: `R(T(R'(SΘ))) = (RR')((S + R'⁻¹T)Θ)`. -/
theorem isRMatrixAction_isTranslation_mul_iff (hη : η.Nondegenerate) (hs : η.IsSymm)
    {R R' R'' : RMatrix η} (h : R''.series = R.series * R'.series) {S T : ℕ → V}
    (hS : ∀ k < 2, S k = 0) (hT : ∀ k < 2, T k = 0) {Θ Θ₁ Ω₁ Θ₂ Θ₃ : M.ClassFamily V}
    (heven : ∀ g n, 2 < 2 * g + n → ∀ v, IsEvenClass (Θ g n v))
    (h₁ : M.IsTranslation S Θ Θ₁) (h₁' : M.IsRMatrixAction hη R' Θ₁ Ω₁)
    (h₂ : M.IsTranslation T Ω₁ Θ₂)
    (h₃ : M.IsTranslation (S + fun k => ∑ q ∈ antidiagonal k, R'.invCoeff q.1 (T q.2)) Θ Θ₃)
    (Ω : M.ClassFamily V) :
    M.IsRMatrixAction hη R Θ₂ Ω ↔ M.IsRMatrixAction hη R'' Θ₃ Ω := by
  have ha := sum_apply_eq_zero R'.invCoeff hT
  have heven₁ := isEvenClass_of_isTranslation hS h₁ heven
  have h₃' := (isTranslation_add_iff ha h₁ Θ₃).2 h₃
  have hΘ₃ := mem_of_isTranslation h₃
  have heven₃ := isEvenClass_of_isTranslation ha h₃' heven₁
  obtain ⟨W, hW⟩ := exists_multilinearMap hΘ₃
  exact h₁.1.isRMatrixAction_mul_iff hη hs h W hW (fun g n h v => hW g n h v ▸ heven₃ g n h v)
    (fun g n h σ v => by rw [← hW g n h, ← hW g n h, (hΘ₃ g n h).2])
    ((isTranslation_iff_isRMatrixAction hη hs R' hT (fun _ => rfl) heven₁ h₃' h₁' Θ₂).1 h₂) Ω

end FurtherTheory.Intertwining
