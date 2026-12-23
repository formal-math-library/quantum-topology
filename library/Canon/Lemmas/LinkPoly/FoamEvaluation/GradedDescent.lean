/-
Homogeneous bases of graded modules descend along faithfully flat extensions of the scalars.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.OrzechProperty

/-!
# Descent of homogeneous bases

A finite graded module over a graded ring whose scalars have degrees at least zero has a homogeneous
basis as soon as it has one after a faithfully flat extension of the scalars.

* `GlFoam.span_eq_top_of_graded`: Nakayama's lemma for graded modules.
* `GlFoam.exists_homogeneousBasis_of_tensor`: homogeneous bases descend.
-/

open TensorProduct DirectSum

namespace GlFoam

section Nakayama

variable {k A M ι : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] {𝒜 : ℕ → Submodule k A} {P : ℤ → Submodule k M}
  [Decomposition P] (hP : ∀ d, ∀ f ∈ 𝒜 d, ∀ j, ∀ x ∈ P j, f • x ∈ P (j + 2 * d))

include hP in
/-- The homogeneous parts of a product with a homogeneous scalar. -/
theorem coe_decompose_smul {d : ℕ} {f : A} (hf : f ∈ 𝒜 d) (x : M) (j : ℤ) :
    (decompose P (f • x) j : M) = f • (decompose P x (j - 2 * d) : M) := by
  induction x using Decomposition.inductionOn P with
  | zero => simp
  | add x y hx hy => simp [smul_add, hx, hy]
  | @homogeneous i x =>
    have h := hP d f hf i x x.2
    rcases eq_or_ne (i + 2 * d : ℤ) j with rfl | hj
    · rw [decompose_of_mem_same P h, add_sub_cancel_right, decompose_of_mem_same P x.2]
    · rw [decompose_of_mem_ne P h hj, decompose_of_mem_ne P x.2 (by omega), smul_zero]

variable (h𝒜 : ⨆ d, 𝒜 d = ⊤)

include hP h𝒜 in
/-- The elements with homogeneous parts in given submodules form a submodule, if homogeneous scalars
carry these submodules to each other. -/
theorem exists_submodule_of_parts (Q : ℤ → Submodule k M)
    (hQ : ∀ d, ∀ f ∈ 𝒜 d, ∀ j, ∀ x ∈ Q j, f • x ∈ Q (j + 2 * d)) :
    ∃ N : Submodule A M, ∀ x, x ∈ N ↔ ∀ j, (decompose P x j : M) ∈ Q j := by
  refine ⟨{ carrier := {x | ∀ j, (decompose P x j : M) ∈ Q j}
            zero_mem' := fun j => by simp
            add_mem' := fun hx hy j => by simpa using add_mem (hx j) (hy j)
            smul_mem' := fun f x hx => ?_ }, fun x => Iff.rfl⟩
  have hf : f ∈ ⨆ d, 𝒜 d := h𝒜 ▸ Submodule.mem_top
  induction hf using Submodule.iSup_induction' with
  | mem d f hf =>
    intro j
    rw [coe_decompose_smul hP hf]
    simpa using hQ d f hf _ _ (hx (j - 2 * d))
  | zero => intro j; simp
  | add f g _ _ hf hg => intro j; simpa [add_smul] using add_mem (hf j) (hg j)

include hP h𝒜 in
/-- A finite graded module is bounded below. -/
theorem exists_parts_eq_bot [Module.Finite A M] : ∃ c, ∀ j < c, P j = ⊥ := by
  classical
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := A) (M := M)
  obtain ⟨c, hc⟩ := (T.biUnion fun t => (decompose P t).support).bddBelow
  obtain ⟨N, hN⟩ := exists_submodule_of_parts hP h𝒜 (fun j => if j < c then ⊥ else ⊤)
    fun d f _ j x hx => by
      split_ifs at hx ⊢
      · simp [(Submodule.mem_bot k).1 hx]
      · omega
      · trivial
      · trivial
  have hN' : N = ⊤ := by
    rw [eq_top_iff, ← hT, Submodule.span_le]
    refine fun t ht => (hN t).2 fun j => ?_
    split_ifs with hj
    · refine (Submodule.mem_bot k).2 (by_contra fun h => hj.not_ge (hc ?_))
      exact Finset.mem_biUnion.2 ⟨t, ht, DFinsupp.mem_support_iff.2 fun h' => h (by rw [h']; rfl)⟩
    · trivial
  refine ⟨c, fun j hj => (Submodule.eq_bot_iff _).2 fun x hx => ?_⟩
  simpa [hj, decompose_of_mem_same P hx] using (hN x).1 (hN' ▸ Submodule.mem_top) j

variable [IsScalarTower k A M]

include hP h𝒜 in
/-- **Graded Nakayama.**  Homogeneous elements that generate a finite graded module up to multiples
of scalars of positive degree generate it. -/
theorem span_eq_top_of_graded [Module.Finite A M] {b : ι → M} {deg : ι → ℤ}
    (hb : ∀ a, b a ∈ P (deg a)) (h : ⊤ ≤ Submodule.span A (Set.range b) ⊔
      Submodule.span A {z | ∃ d, 0 < d ∧ ∃ f ∈ 𝒜 d, ∃ w : M, f • w = z}) :
    Submodule.span A (Set.range b) = ⊤ := by
  classical
  set N := Submodule.span A (Set.range b)
  have hN : ∀ x ∈ N, ∀ j, (decompose P x j : M) ∈ N := by
    obtain ⟨N', hN'⟩ := exists_submodule_of_parts hP h𝒜 (fun _ => N.restrictScalars k)
      fun _ f _ _ _ hx => N.smul_mem f hx
    refine fun x hx => (hN' x).1 (Submodule.span_le.2 ?_ hx)
    rintro _ ⟨a, rfl⟩
    refine (hN' _).2 fun j => ?_
    rcases eq_or_ne (deg a) j with rfl | hj
    · rw [decompose_of_mem_same P (hb a)]
      exact Submodule.subset_span ⟨a, rfl⟩
    · rw [decompose_of_mem_ne P (hb a) hj]
      exact N.zero_mem
  obtain ⟨c, hc⟩ := exists_parts_eq_bot hP h𝒜
  have key : ∀ (n : ℕ) (j : ℤ), j < c + n → ∀ x ∈ P j, x ∈ N := by
    intro n
    induction n with
    | zero =>
      intro j hj x hx
      rw [hc j (by simpa using hj), Submodule.mem_bot] at hx
      exact hx ▸ N.zero_mem
    | succ n ih =>
      intro j hj x hx
      obtain ⟨N', hN'⟩ := exists_submodule_of_parts hP h𝒜
        (fun t => if t ≤ j then N.restrictScalars k else ⊤) fun d f _ t x hx => by
          split_ifs at hx ⊢
          · exact N.smul_mem f hx
          · omega
          · trivial
          · trivial
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (h (Submodule.mem_top (x := x)))
      have hz' : z ∈ N' := by
        refine Submodule.span_le.2 ?_ hz
        rintro _ ⟨d, hd, f, hf, w, rfl⟩
        refine (hN' _).2 fun t => ?_
        split_ifs with ht
        · rw [coe_decompose_smul hP hf]
          exact N.smul_mem f (ih _ (by push_cast at hj; omega) _ (Subtype.prop _))
        · trivial
      rw [← decompose_of_mem_same P hx, decompose_add]
      exact add_mem (hN y hy j) (by simpa using (hN' z).1 hz' j)
  refine eq_top_iff.2 fun x _ => ?_
  rw [← sum_support_decompose P x]
  exact sum_mem fun j _ => key (j - c + 1).toNat j (by omega) _ (Subtype.prop _)

end Nakayama

section Descent

variable {k A B M ι : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M] {𝒜 : ℕ → Submodule k A} {P : ℤ → Submodule k M} [Decomposition P]
  (hP : ∀ d, ∀ f ∈ 𝒜 d, ∀ j, ∀ x ∈ P j, f • x ∈ P (j + 2 * d)) (h𝒜 : ⨆ d, 𝒜 d = ⊤)
  (ε : B →ₐ[k] k) (hε₀ : ∀ f ∈ 𝒜 0, algebraMap k A (ε (algebraMap A B f)) = f)
  (hε : ∀ d, 0 < d → ∀ f ∈ 𝒜 d, ε (algebraMap A B f) = 0)

include hP h𝒜 hε₀ hε in
/-- **Homogeneous bases descend.**  If a graded module has a homogeneous basis after an extension of
the scalars, then it has one with the same degrees. -/
theorem exists_homogeneousBasis_of_tensor [Finite ι] [Module.FaithfullyFlat A B]
    (b' : Module.Basis ι B (B ⊗[A] M)) (deg : ι → ℤ)
    (hb' : ∀ a, b' a ∈ Submodule.span k {z | ∃ (q : B) (j : ℤ), (ε q ≠ 0 → j = deg a) ∧
      ∃ m ∈ P j, q ⊗ₜ m = z}) : ∃ b : Module.Basis ι A M, ∀ a, b a ∈ P (deg a) := by
  classical
  have := Fintype.ofFinite ι
  let J : Submodule A M := Submodule.span A {z | ∃ d, 0 < d ∧ ∃ f ∈ 𝒜 d, ∃ w : M, f • w = z}
  have hJ (f : A) (w : M) : J.mkQ (f • w) = J.mkQ (ε (algebraMap A B f) • w) := by
    have hf : f ∈ ⨆ d, 𝒜 d := h𝒜 ▸ Submodule.mem_top
    induction hf using Submodule.iSup_induction' with
    | mem d f hf =>
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [← algebraMap_smul A (ε (algebraMap A B f)), hε₀ f hf]
      · rw [hε d hd f hf, zero_smul, map_zero]
        exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨d, hd, f, hf, w, rfl⟩)
    | zero => simp
    | add f g _ _ hf hg => rw [add_smul, map_add, hf, hg, map_add, map_add, add_smul, map_add]
  let ψ : B ⊗[A] M →ₗ[A] M ⧸ J := TensorProduct.lift (LinearMap.mk₂ A
    (fun q m => J.mkQ (ε q • m))
    (fun q q' m => by rw [map_add, add_smul, map_add])
    (fun f q m => by
      rw [Algebra.smul_def, map_mul, mul_smul, ← hJ, map_smul])
    (fun q m m' => by rw [smul_add, map_add])
    (fun f q m => by rw [smul_comm, map_smul]))
  have hψ (q : B) (t : B ⊗[A] M) : ψ (q • t) = ε q • ψ t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p m =>
      show J.mkQ (ε (q * p) • m) = ε q • J.mkQ (ε p • m)
      rw [map_mul, mul_smul]
      rfl
    | add s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]
  have hm (a : ι) : ∃ m ∈ P (deg a), ψ (b' a) = J.mkQ m := by
    have h := hb' a
    generalize b' a = z at h ⊢
    induction h using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨q, j, hj, m, hm, rfl⟩ := hz
      rcases eq_or_ne (ε q) 0 with hq | hq
      · exact ⟨0, zero_mem _, by show J.mkQ (ε q • m) = _; rw [hq, zero_smul]⟩
      · exact ⟨ε q • m, Submodule.smul_mem _ _ (hj hq ▸ hm), rfl⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm, hx⟩ := hx
      obtain ⟨m', hm', hy⟩ := hy
      exact ⟨m + m', add_mem hm hm', by rw [map_add, hx, hy, map_add]⟩
    | smul c x _ hx =>
      obtain ⟨m, hm, hx⟩ := hx
      refine ⟨c • m, Submodule.smul_mem _ c hm, ?_⟩
      rw [← algebraMap_smul B c x, hψ, hx, AlgHom.commutes]
      rfl
  choose m hm hm' using hm
  have := Module.Finite.of_basis b'
  have : Module.Finite A M := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat B
  have htop : Submodule.span A (Set.range m) = ⊤ := by
    refine span_eq_top_of_graded hP h𝒜 hm fun x _ => ?_
    let c (a : ι) := ε (b'.repr (1 ⊗ₜ x) a)
    have hx : J.mkQ x = J.mkQ (∑ a, c a • m a) := by
      have h : ψ (1 ⊗ₜ x) = J.mkQ x := by
        show J.mkQ (ε 1 • x) = _
        rw [map_one, one_smul]
      rw [← h, ← b'.sum_repr (1 ⊗ₜ x), map_sum, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hψ, hm' a]; rfl
    have hx' := (Submodule.Quotient.eq J).1 hx
    rw [← add_sub_cancel (∑ a, c a • m a) x]
    refine Submodule.add_mem_sup (sum_mem fun a _ => ?_) hx'
    rw [← algebraMap_smul A (c a)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  let g : (ι → A) →ₗ[A] M := Fintype.linearCombination A m
  have hg : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, htop]
  have hg' : Function.Injective g := by
    let e := b'.equiv ((Pi.basisFun A ι).baseChange B) (Equiv.refl ι)
    have h : Function.Surjective (g.baseChange B) := LinearMap.lTensor_surjective B hg
    have h' : Function.Injective (e ∘ g.lTensor B) :=
      OrzechProperty.injective_of_surjective_endomorphism (e.toLinearMap ∘ₗ g.baseChange B)
        (e.surjective.comp h)
    exact (Module.FaithfullyFlat.lTensor_injective_iff_injective A B g).1 h'.of_comp
  refine ⟨.ofEquivFun (LinearEquiv.ofBijective g ⟨hg', hg⟩).symm, fun a => ?_⟩
  have h : g (Pi.single a 1) = m a := by simp [g]
  rw [Module.Basis.coe_ofEquivFun]
  show g (Pi.single a 1) ∈ _
  exact h ▸ hm a

end Descent

end GlFoam
