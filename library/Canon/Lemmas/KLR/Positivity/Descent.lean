import Canon.Lemmas.KLR.Positivity.BaseChange
import Canon.Lemmas.KLR.Positivity.Frame
import Canon.Lemmas.GradedModule.PrimitiveResidue
import Canon.Lemmas.KLR.Split
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Ring.GeomSum

/-!
# Positive frames and extensions of the field

Let `φ : A → B` exhibit a graded algebra `B` over `K` as the extension of scalars of a graded
algebra `A` over `F ⊆ K`.  A positive frame of `A` gives one of `B`, and, when `A` is split with
finite-dimensional pieces, a positive frame of `B` gives one of `A`: a primitive idempotent `f`
of `A₀` has `f A₀ f` equal to its multiples up to a nilpotent space, so its image is equivalent
to a member of the frame of `B`.  For the Khovanov–Lauda–Rouquier algebra of a quiver this moves
positive frames between any two fields of characteristic zero.

## Main results

* `Submodule.HasPositiveFrame.of_span_image`, `Submodule.HasPositiveFrame.descend`.
* `KLRAlgebra.hasPositiveFrame_of_hasPositiveFrame`: the case of `R(ν)` of a quiver.
-/

universe u v v' w

namespace Submodule

variable {F K A B : Type*} [Field F] [Field K] [Algebra F K] [Ring A] [Algebra F A] [Ring B]
  [Algebra K B] {𝒜 : ℤ → Submodule F A} {ℬ : ℤ → Submodule K B} {φ : A →+* B}

omit [Algebra F K] in
/-- A property `x * b * y ∈ S` of the pieces of `B` can be checked on the images of `A`. -/
theorem mul_mul_mem_of_span_image (hspan : ∀ n, ℬ n = span K (φ '' (𝒜 n : Set A))) {n : ℤ}
    {x y : B} {S : Submodule K B} (h : ∀ a ∈ 𝒜 n, x * φ a * y ∈ S) {b : B} (hb : b ∈ ℬ n) :
    x * b * y ∈ S := by
  have hle : span K (φ '' (𝒜 n : Set A)) ≤
      S.comap (LinearMap.mulRight K y ∘ₗ LinearMap.mulLeft K x) :=
    span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)
  rw [hspan] at hb
  exact hle hb

/-- A positive frame extends to a larger field. -/
theorem HasPositiveFrame.of_span_image [SetLike.GradedMonoid ℬ]
    (hsmul : ∀ (r : F) (x : A), φ (r • x) = algebraMap F K r • φ x)
    (hspan : ∀ n, ℬ n = span K (φ '' (𝒜 n : Set A))) (h : HasPositiveFrame 𝒜) :
    HasPositiveFrame ℬ := by
  obtain ⟨r, e, t, he, hmem, hscal, hpos⟩ := h
  have hin : ∀ {n : ℤ} {a : A}, a ∈ 𝒜 n → φ a ∈ ℬ n := fun {n a} ha =>
    (hspan n).symm ▸ subset_span ⟨a, ha, rfl⟩
  have hscal' : ∀ i, ∀ b ∈ ℬ 0, ∃ z : K, φ (e i) * b * φ (e i) = z • φ (e i) := fun i b hb => by
    have h := mul_mul_mem_of_span_image hspan (x := φ (e i)) (y := φ (e i))
      (S := K ∙ φ (e i)) (fun a ha => ?_) hb
    · obtain ⟨z, hz⟩ := mem_span_singleton.1 h
      exact ⟨z, hz.symm⟩
    · obtain ⟨z, hz⟩ := hscal i a ha
      exact mem_span_singleton.2 ⟨algebraMap F K z, by rw [← map_mul, ← map_mul, hz, hsmul]⟩
  refine ⟨r, fun i => φ (e i), t, he.map φ, fun i => hin (hmem i), hscal', ?_⟩
  intro i j n b hb hne
  obtain ⟨a, ha, hane⟩ : ∃ a ∈ 𝒜 n, e i * a * e j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne ((mem_bot K).1 (mul_mul_mem_of_span_image hspan
      (fun a ha => by rw [← map_mul, ← map_mul, hcon a ha, map_zero]; exact zero_mem _) hb))
  obtain ⟨hle, heq⟩ := hpos i j n a ha hane
  refine ⟨hle, fun hn => ?_⟩
  obtain ⟨c, hc, h1, h2⟩ := heq hn
  set m := φ (e i) * b * φ (e j) with hm
  set P := e j * c * e i with hP
  set X := e i * a * e j with hX
  have h0 : b * φ (e j) * φ c ∈ ℬ 0 := by
    have h := SetLike.mul_mem_graded (A := ℬ) (SetLike.mul_mem_graded (A := ℬ) hb (hin (hmem j)))
      (hin hc)
    rwa [add_zero, add_neg_cancel] at h
  obtain ⟨z, hz⟩ := hscal' i _ h0
  have hmP : m * φ P = z • φ (e i) := by
    rw [← hz, hm, hP, map_mul, map_mul]
    simp only [mul_assoc, ← map_mul]
    simp only [← mul_assoc, (he.idem j).eq]
  have hmX : m = z • φ X := by
    have e1 : φ (e i) * φ X = φ X := by rw [← map_mul, hX, ← mul_assoc, ← mul_assoc, (he.idem i).eq]
    have e2 : m * φ (e j) = m := by rw [hm, mul_assoc _ (φ (e j)), ← map_mul, (he.idem j).eq]
    calc m = m * φ (e j) := e2.symm
      _ = m * φ P * φ X := by rw [mul_assoc m, ← map_mul, h2]
      _ = z • φ X := by rw [hmP, smul_mul_assoc, e1]
  have hz0 : z ≠ 0 := fun h0 => hne (by rw [hmX, h0, zero_smul])
  refine ⟨z⁻¹ • φ c, smul_mem _ _ (hin hc), ?_, ?_⟩
  · rw [mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, ← hP, mul_smul_comm, hmP, smul_smul,
      inv_mul_cancel₀ hz0, one_smul]
  · rw [mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, ← hP, hmX, smul_mul_assoc,
      mul_smul_comm, ← map_mul, h2, smul_smul, inv_mul_cancel₀ hz0, one_smul]

/-- A primitive idempotent of degree `0` of `A` is, in `B`, equivalent to a member of any
complete family of orthogonal idempotents with scalar corners. -/
theorem exists_equiv_of_nilpotent_residue [GradedAlgebra ℬ]
    (hsmul : ∀ (r : F) (x : A), φ (r • x) = algebraMap F K r • φ x)
    (hspan : ∀ n, ℬ n = span K (φ '' (𝒜 n : Set A))) {ι : Type*} [Fintype ι] {e : ι → B}
    (he : CompleteOrthogonalIdempotents e) (hmem : ∀ i, e i ∈ ℬ 0)
    (hscal : ∀ i, ∀ b ∈ ℬ 0, ∃ z : K, e i * b * e i = z • e i) {f : A} (hf : f ∈ 𝒜 0)
    (hff : f * f = f) (hf0 : φ f ≠ 0) {N : Submodule F A} {m : ℕ} (hN : N ^ m = ⊥)
    (hres : ∀ a ∈ 𝒜 0, ∃ c : F, f * a * f - c • f ∈ N) :
    ∃ i, ∃ x ∈ ℬ 0, ∃ y ∈ ℬ 0,
      x * y = φ f ∧ y * x = e i ∧ φ f * x = x ∧ y * φ f = y ∧ x * e i = x ∧ e i * y = y := by
  set N' := span K (φ '' (N : Set A)) with hN'
  set f' := φ f with hf'
  have hff' : f' * f' = f' := by rw [hf', ← map_mul, hff]
  have hf'mem : f' ∈ ℬ 0 := (hspan 0).symm ▸ subset_span ⟨f, hf, rfl⟩
  have hnil : ∀ x ∈ N', x ^ (m + 1) = 0 := by
    have hle : ∀ (q : ℕ) (x : B), x ∈ N' →
        x ^ (q + 1) ∈ span K (φ '' ((N ^ (q + 1) : Submodule F A) : Set A)) := by
      intro q
      induction q with
      | zero => intro x hx; simpa using hx
      | succ q ih =>
        intro x hx
        rw [_root_.pow_succ x (q + 1)]
        have h := mul_mem_mul (ih x hx) hx
        rw [hN', span_mul_span] at h
        refine span_mono ?_ h
        rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨u * v, by rw [Submodule.pow_succ]; exact mul_mem_mul hu hv, map_mul φ u v⟩
    intro x hx
    have h := hle m x hx
    rw [Submodule.pow_succ, hN, bot_mul] at h
    simpa using h
  have hres' : ∀ b ∈ ℬ 0, ∃ z : K, f' * b * f' - z • f' ∈ N' := fun b hb => by
    have h := mul_mul_mem_of_span_image hspan (x := f') (y := f') (S := N' ⊔ K ∙ f')
      (fun a ha => ?_) hb
    · obtain ⟨u, hu, v, hv, huv⟩ := mem_sup.1 h
      obtain ⟨z, rfl⟩ := mem_span_singleton.1 hv
      exact ⟨z, by rwa [← huv, add_sub_cancel_right]⟩
    · obtain ⟨c, hc⟩ := hres a ha
      have h1 : φ (f * a * f) = φ (f * a * f - c • f) + algebraMap F K c • f' := by
        rw [hf', ← hsmul, ← map_add, sub_add_cancel]
      rw [hf', ← map_mul, ← map_mul, h1]
      exact add_mem (mem_sup_left (subset_span ⟨_, hc, rfl⟩))
        (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
  choose z hz using fun i => hres' (e i) (hmem i)
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hfN : f' ∈ N' := by
      have h : ∑ i, (f' * e i * f' - z i • f') = f' := by
        simp only [hcon, zero_smul, sub_zero]
        rw [← Finset.sum_mul, ← Finset.mul_sum, he.complete, mul_one, hff']
      exact h ▸ sum_mem fun i _ => hz i
    exact hf0 ((IsIdempotentElem.pow_succ_eq m hff').symm.trans (hnil _ hfN))
  set ν := (z i)⁻¹ • (f' * e i * f' - z i • f') with hν
  have hfe : f' * e i * f' = z i • (f' + ν) := by
    rw [hν, smul_add, smul_smul, mul_inv_cancel₀ hi, one_smul, add_sub_cancel]
  have hfν : f' * ν = ν := by
    rw [hν, mul_smul_comm, mul_sub, mul_smul_comm, hff', ← mul_assoc, ← mul_assoc, hff']
  have hνmem : ν ∈ ℬ 0 := by
    refine smul_mem _ _ (sub_mem ?_ (smul_mem _ _ hf'mem))
    simpa using SetLike.mul_mem_graded (A := ℬ) (SetLike.mul_mem_graded (A := ℬ) hf'mem (hmem i))
      hf'mem
  set v := ∑ l ∈ Finset.range (m + 1), (-ν) ^ l with hv
  have hv1 : (1 + ν) * v = 1 := by
    rw [hv, ← sub_neg_eq_add, mul_neg_geom_sum, neg_pow, hnil ν (smul_mem _ _ (hz i)), mul_zero,
      sub_zero]
  have hvmem : v ∈ ℬ 0 := sum_mem fun l _ => by
    simpa using SetLike.pow_mem_graded (A := ℬ) l (neg_mem hνmem)
  set w := (z i)⁻¹ • v with hw
  have huw : f' * e i * f' * w * f' = f' := by
    have hfv : (f' + ν) * v = f' := by
      rw [show f' + ν = f' * (1 + ν) by rw [mul_add, mul_one, hfν], mul_assoc, hv1, mul_one]
    rw [hfe, hw, smul_mul_smul_comm, mul_inv_cancel₀ hi, one_smul, hfv, hff']
  set x := f' * e i with hx
  set y := e i * f' * w * f' with hy
  have hxy : x * y = f' := by
    rw [hx, hy]
    simp only [← mul_assoc]
    rw [mul_assoc f' (e i) (e i), (he.idem i).eq, huw]
  have hfx : f' * x = x := by rw [hx, ← mul_assoc, hff']
  have hyf : y * f' = y := by rw [hy, mul_assoc _ f' f', hff']
  have hxe : x * e i = x := by rw [hx, mul_assoc, (he.idem i).eq]
  have hey : e i * y = y := by rw [hy]; simp only [← mul_assoc]; rw [(he.idem i).eq]
  have hxmem : x ∈ ℬ 0 := by simpa using SetLike.mul_mem_graded (A := ℬ) hf'mem (hmem i)
  have hymem : y ∈ ℬ 0 := by
    rw [hy, hw]
    simpa using SetLike.mul_mem_graded (A := ℬ) (SetLike.mul_mem_graded (A := ℬ)
      (SetLike.mul_mem_graded (A := ℬ) (hmem i) hf'mem) (smul_mem _ (z i)⁻¹ hvmem)) hf'mem
  refine ⟨i, x, hxmem, y, hymem, hxy, ?_, hfx, hyf, hxe, hey⟩
  obtain ⟨c, hc⟩ := hscal i (y * x) (by simpa using SetLike.mul_mem_graded (A := ℬ) hymem hxmem)
  have hyx : e i * (y * x) * e i = y * x := by rw [← mul_assoc, hey, mul_assoc, hxe]
  rw [hyx] at hc
  have hxyx : x * (y * x) = x := by rw [← mul_assoc, hxy, hfx]
  rw [hc, mul_smul_comm, hxe] at hxyx
  have hx0 : x ≠ 0 := fun h => hf0 (by rw [← hxy, h, zero_mul])
  have hc1 : c = 1 := smul_left_injective K hx0 (hxyx.trans (one_smul K x).symm)
  rw [hc, hc1, one_smul]

/-- A positive frame over a larger field gives one over a smaller field over which the algebra is
split and has finite-dimensional pieces. -/
theorem HasPositiveFrame.descend [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (hsmul : ∀ (r : F) (x : A), φ (r • x) = algebraMap F K r • φ x)
    (hspan : ∀ n, ℬ n = span K (φ '' (𝒜 n : Set A)))
    (hrefl : ∀ {a b : A} {r : K}, φ a = r • φ b → a ∈ F ∙ b)
    (hsplit : GradedModuleCatB.IsSplit F 𝒜) (hfin : ∀ n, Module.Finite F (𝒜 n))
    (h : HasPositiveFrame ℬ) : HasPositiveFrame 𝒜 := by
  obtain ⟨r, e, t, he, hmem, hscal, hpos⟩ := h
  have := hfin 0
  obtain ⟨n₀, E, hE, hEprim⟩ :=
    FiniteDimensional.exists_completeOrthogonalIdempotents_primitive F (E := (𝒜 0 : Submodule F A))
  set f : Fin n₀ → A := fun p => (E p : A) with hf
  have hfc : CompleteOrthogonalIdempotents f :=
    ⟨⟨fun p => congrArg Subtype.val (hE.idem p).eq, fun p q hpq =>
      congrArg Subtype.val (hE.ortho hpq)⟩, by
        rw [hf, ← AddSubmonoidClass.coe_finsetSum, hE.complete]; rfl⟩
  have hin : ∀ {n : ℤ} {a : A}, a ∈ 𝒜 n → φ a ∈ ℬ n := fun {n a} ha =>
    (hspan n).symm ▸ subset_span ⟨a, ha, rfl⟩
  have hφ0 : ∀ {a : A}, a ≠ 0 → φ a ≠ 0 := fun {a} ha h => ha (by
    have h' := hrefl (a := a) (b := 0) (r := 0) (by rw [h, zero_smul])
    rwa [span_zero_singleton, mem_bot] at h')
  have hequiv : ∀ p, ∃ i, ∃ x ∈ ℬ 0, ∃ y ∈ ℬ 0, x * y = φ (f p) ∧ y * x = e i ∧
      φ (f p) * x = x ∧ y * φ (f p) = y ∧ x * e i = x ∧ e i * y = y := fun p => by
    have hf0 : f p ≠ 0 := fun h => (hEprim p).1 (Subtype.ext h)
    obtain ⟨N, m, hN, hres⟩ := GradedModuleCatB.exists_nilpotent_residue hsplit hfin
      (E p).2 (hfc.idem p).eq hf0 fun g hg hgg h1 h2 => by
        rcases (hEprim p).2 ⟨g, hg⟩ (Subtype.ext hgg) (Subtype.ext h1) (Subtype.ext h2) with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (congrArg Subtype.val h)
    exact exists_equiv_of_nilpotent_residue hsmul hspan he hmem hscal (E p).2 (hfc.idem p).eq
      (hφ0 hf0) hN hres
  choose π x hx y hy hxy hyx hfx hyf hxe hey using hequiv
  -- corners of degree zero are scalar
  have hscalA : ∀ p, ∀ a ∈ 𝒜 0, ∃ c : F, f p * a * f p = c • f p := fun p a ha => by
    obtain ⟨z, hz⟩ := hscal (π p) (y p * φ a * x p) (by
      simpa using SetLike.mul_mem_graded (A := ℬ) (SetLike.mul_mem_graded (A := ℬ) (hy p) (hin ha))
        (hx p))
    have key : φ (f p * a * f p) = x p * (e (π p) * (y p * φ a * x p) * e (π p)) * y p := by
      simp only [← mul_assoc, hxe]
      simp only [mul_assoc, hey]
      rw [map_mul, map_mul, ← hxy]
      simp only [mul_assoc]
    rw [hz, mul_smul_comm, smul_mul_assoc, hxe, hxy] at key
    obtain ⟨c, hc⟩ := mem_span_singleton.1 (hrefl key)
    exact ⟨c, hc.symm⟩
  refine ⟨n₀, f, fun p => t (π p), hfc, fun p => (E p).2, hscalA, ?_⟩
  intro p q n a ha hne
  set X := f p * a * f q with hX
  set T := e (π p) * (y p * φ a * x q) * e (π q) with hT
  have hXT : φ X = x p * T * y q := by
    rw [hT]
    simp only [← mul_assoc, hxe]
    simp only [mul_assoc, hey]
    rw [hX, map_mul, map_mul, ← hxy, ← hxy]
    simp only [mul_assoc]
  have hT0 : T ≠ 0 := fun h => hφ0 hne (by rw [hXT, h, mul_zero, zero_mul])
  obtain ⟨hle, heq⟩ := hpos (π p) (π q) n (y p * φ a * x q) (by
    simpa using SetLike.mul_mem_graded (A := ℬ) (SetLike.mul_mem_graded (A := ℬ) (hy p) (hin ha))
      (hx q)) hT0
  refine ⟨hle, fun hn => ?_⟩
  obtain ⟨b, hb, h1, -⟩ := heq hn
  set U := e (π q) * b * e (π p) with hU
  have hXZ : φ X * (x q * U * y p) * φ (f p) = φ (f p) := by
    have hTe : T * e (π q) = T := by rw [hT, mul_assoc, (he.idem (π q)).eq]
    calc φ X * (x q * U * y p) * φ (f p) = x p * (T * (y q * x q) * U) * (y p * φ (f p)) := by
          rw [hXT]; simp only [mul_assoc]
      _ = x p * (T * U) * y p := by rw [hyx, hTe, hyf]
      _ = φ (f p) := by rw [h1, hxe, hxy]
  obtain ⟨b', hb', hne'⟩ : ∃ b' ∈ 𝒜 (-n), X * b' * f p ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hZ : x q * U * y p ∈ ℬ (-n) := by
      simpa using SetLike.mul_mem_graded (A := ℬ) (SetLike.mul_mem_graded (A := ℬ) (hx q)
        (SetLike.mul_mem_graded (A := ℬ) (SetLike.mul_mem_graded (A := ℬ) (hmem (π q)) hb)
          (hmem (π p)))) (hy p)
    refine hφ0 (fun h : f p = 0 => (hEprim p).1 (Subtype.ext h)) (hXZ.symm.trans ?_)
    exact (mem_bot K).1 (mul_mul_mem_of_span_image hspan (fun a ha => by
      rw [← map_mul, ← map_mul, hcon a ha, map_zero]
      exact zero_mem _) hZ)
  obtain ⟨c, hc⟩ := hscalA p (a * f q * b') (by
    simpa [add_assoc] using SetLike.mul_mem_graded (A := 𝒜)
      (SetLike.mul_mem_graded (A := 𝒜) ha (E q).2) hb')
  have hXb : X * b' * f p = c • f p := by rw [← hc, hX]; simp only [mul_assoc]
  have hc0 : c ≠ 0 := fun h => hne' (by rw [hXb, h, zero_smul])
  have hXq : X * f q = X := by rw [hX, mul_assoc, (hfc.idem q).eq]
  have hpX : f p * X = X := by rw [hX, ← mul_assoc, ← mul_assoc, (hfc.idem p).eq]
  have hleft : X * (f q * (c⁻¹ • b') * f p) = f p := by
    rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← mul_assoc, hXq, hXb,
      smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨c⁻¹ • b', smul_mem _ _ hb', hleft, ?_⟩
  obtain ⟨d, hd⟩ := hscalA q ((c⁻¹ • b') * f p * a) (by
    simpa [add_assoc] using SetLike.mul_mem_graded (A := 𝒜)
      (SetLike.mul_mem_graded (A := 𝒜) (smul_mem _ c⁻¹ hb') (E p).2) ha)
  have hright : f q * (c⁻¹ • b') * f p * X = d • f q := by
    rw [← hd, hX]
    simp only [mul_assoc]
    rw [← mul_assoc (f p) (f p), (hfc.idem p).eq]
  have hd1 : d = 1 := smul_left_injective F hne (by
    change d • X = (1 : F) • X
    rw [one_smul]
    calc d • X = X * (d • f q) := by rw [mul_smul_comm, hXq]
      _ = X := by rw [← hright, ← mul_assoc, hleft, hpX])
  rw [hright, hd1, one_smul]

end Submodule

namespace KLRAlgebra

variable {I : Type u} (c : I → I → ℤ) (Γ : Quiver.{w} I) {ν : Multiset I}

/-- Positive frames of `R(ν)` of a quiver pass between fields of characteristic zero. -/
theorem hasPositiveFrame_of_hasPositiveFrame (hc : ∀ i j, c i j = c j i) (hpos : ∀ i, 0 < c i i)
    (hQ : IsHomogeneous c (orientedDatum (k := ℚ) Γ)) (L : Type v) [Field L] [CharZero L]
    (h : Submodule.HasPositiveFrame (grading c (orientedDatum (k := L) Γ) ν)) (k : Type v')
    [Field k] [CharZero k] :
    Submodule.HasPositiveFrame (grading c (orientedDatum (k := k) Γ) ν) := by
  have : Fact (IsHomogeneous c (orientedDatum (k := ℚ) Γ)) := ⟨hQ⟩
  have : Fact (IsHomogeneous c (mapMatrix L (orientedDatum (k := ℚ) Γ))) := ⟨hQ.mapMatrix L _⟩
  have : Fact (IsHomogeneous c (mapMatrix k (orientedDatum (k := ℚ) Γ))) := ⟨hQ.mapMatrix k _⟩
  rw [← mapMatrix_orientedDatum (F := ℚ) L Γ] at h
  rw [← mapMatrix_orientedDatum (F := ℚ) k Γ]
  obtain ⟨-, -, hfin⟩ := exists_grading_eq_bot_and_finite
    (c := c) (Q := orientedDatum (k := ℚ) Γ) (ν := ν) fun i _ => hpos i
  exact .of_span_image (mapCoeff_smul k _) (grading_mapMatrix_eq_span k _ c)
    (.descend (mapCoeff_smul L _) (grading_mapMatrix_eq_span L _ c)
      (fun h => mem_span_singleton_of_mapCoeff L _ h) (isSplit c _ hc hpos ν) hfin h)

end KLRAlgebra
