import Canon.Lemmas.KTheory.Fredholm.KernelBundles

/-!
# The index of a family of Fredholm operators

A family of Fredholm operators of `ℓ²` over a compact space becomes surjective after enough shifts
to the left.  Its index is the class of the kernels of the shifted operators less the number of
shifts.  It depends only on the homotopy class of the family, and it is natural in the base.

## Main definitions

* `KTheory.fredholmIndex`: the index of a family.

## Main results

* `KTheory.fredholmIndex_eq`: any number of shifts that is large enough computes it.
* `KTheory.fredholmIndex_eq_of_homotopicWith`: homotopy invariance.
* `KTheory.pullback_fredholmIndex`: naturality.
-/

open Topology Set Filter ContinuousLinearMap Matrix FreeFermion
open FurtherTheory.KPair
open FurtherNotions (seqTail consZero)
open scoped unitInterval

noncomputable section

namespace KTheory

variable {X W : RealSpace} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The class in `KR` of a class of isomorphic bundles. -/
def ofVect (X : RealSpace) : RealVect X →+ KR X :=
  AddMonoidHom.mk' (Quotient.lift KR.of fun _ _ h => KR.of_congr h) fun a b =>
    Quotient.inductionOn₂ a b fun _ _ => KR.of_add ((realSetoid X).iseqv.refl _)

/-- A trivial bundle is the sum of trivial bundles of rank one. -/
theorem mk_oneReal_eq (X : RealSpace) (N : Type) [Fintype N] [DecidableEq N] :
    RealVect.mk (oneReal X N) = Fintype.card N • RealVect.mk (oneReal X Unit) := by
  have hc {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (e : n ≃ m) :
      RealVect.mk (oneReal X n) = RealVect.mk (oneReal X m) := by
    refine Quotient.sound (RealPhases.fieldBundle_iso (projField_one X n) (projField_one X m)
      (a := fun _ => (1 : Matrix m m ℂ).submatrix id e)
      (b := fun _ => (1 : Matrix m m ℂ).submatrix e id) ⟨continuous_const, continuous_const,
        fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩, fun x => ?_, fun x => ?_, fun i x => ?_,
          fun i x => ?_⟩)
    · exact Matrix.one_mul _
    · exact Matrix.mul_one _
    · exact Matrix.one_mul _
    · exact Matrix.mul_one _
    · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul, submatrix_one_equiv]
    · rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_one _ Function.injective_id]
    · ext j k
      simp [stdRep, cj, Matrix.one_apply, apply_ite (starRingEnd ℂ)]
    · ext j k
      simp [stdRep, cj, Matrix.one_apply, apply_ite (starRingEnd ℂ)]
  induction h : Fintype.card N generalizing N with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 h
    rw [hc (Equiv.equivOfIsEmpty N Empty), zero_smul]
    rfl
  | succ k ih =>
    rw [hc ((Fintype.equivFinOfCardEq h).trans (finSumFinEquiv (m := k) (n := 1)).symm),
      mk_oneReal_sum, ih _ (Fintype.card_fin k), succ_nsmul, hc finOneEquiv]

/-- After `i` more shifts the kernels have `i` more trivial summands. -/
theorem mk_bundle_shift (hX : ∀ x, X.conj x = x) (T : C(X.carrier, RealHilbert →L[ℝ] RealHilbert))
    {k : ℕ} (h : ∀ x, Function.Surjective (seqTail ^ k * T x : RealHilbert →L[ℝ] RealHilbert))
    (F : KernelFrame (fun x => seqTail ^ k * T x) n) (i : ℕ)
    (F' : KernelFrame (fun x => seqTail ^ (k + i) * T x) m) :
    RealVect.mk (F'.bundle hX) =
      RealVect.mk (F.bundle hX) + i • RealVect.mk (oneReal X Unit) := by
  have h : ∃ (l : Type) (_ : Fintype l) (_ : DecidableEq l)
      (G : KernelFrame (fun x => seqTail ^ (k + i) * T x) l), RealVect.mk (G.bundle hX) =
        RealVect.mk (F.bundle hX) + i • RealVect.mk (oneReal X Unit) := by
    clear F'
    induction i with
    | zero => exact ⟨n, _, _, F, by rw [zero_smul]; exact (add_zero _).symm⟩
    | succ i ih =>
      obtain ⟨l, _, _, G, hG⟩ := ih
      obtain ⟨R, hR, hBR, -⟩ := exists_continuous_rightInverse (by fun_prop) fun x =>
        surjective_shift_of_le (Nat.le_add_right k i) (h x)
      obtain ⟨G', hG'⟩ := G.exists_shift_isomorphic hX (by fun_prop) hR hBR
      rw [show (fun x => seqTail ^ (k + (i + 1)) * T x) =
        fun x => seqTail * (seqTail ^ (k + i) * T x) from
          funext fun x => by rw [← add_assoc, pow_succ', mul_assoc]]
      refine ⟨l ⊕ Unit, inferInstance, inferInstance, G', ?_⟩
      rw [succ_nsmul, ← add_assoc, ← hG]
      exact Quotient.sound hG'
  obtain ⟨l, _, _, G, hG⟩ := h
  rw [← hG]
  exact Quotient.sound (F'.isomorphic_of_mul_eq hX G (g := fun _ => 1) continuous_const
    (fun _ => isUnit_one) fun _ => mul_one _)

/-- The class `a` is that of the kernels of the operators shifted `k` times to the left, less `k`,
for some `k` so large that the shifted operators are surjective. -/
def IsFamilyIndex (hX : ∀ x, X.conj x = x) (T : C(X.carrier, RealHilbert →L[ℝ] RealHilbert))
    (a : KR X) : Prop :=
  ∃ (k : ℕ) (n : Type) (_ : Fintype n) (_ : DecidableEq n)
    (F : KernelFrame (fun x => seqTail ^ k * T x) n),
      (∀ x, Function.Surjective (seqTail ^ k * T x : RealHilbert →L[ℝ] RealHilbert)) ∧
        a = KR.of (F.bundle hX) - k • KR.of (oneReal X Unit)

/-- The index of a family of Fredholm operators over a space with trivial involution. -/
def fredholmIndex (hX : ∀ x, X.conj x = x) (T : C(X.carrier, RealHilbert →L[ℝ] RealHilbert)) :
    KR X :=
  Classical.epsilon (IsFamilyIndex hX T)

/-- Every number of shifts that makes the operators surjective gives the index. -/
theorem fredholmIndex_eq (hX : ∀ x, X.conj x = x) (T : C(X.carrier, RealHilbert →L[ℝ] RealHilbert))
    {k : ℕ} (h : ∀ x, Function.Surjective (seqTail ^ k * T x : RealHilbert →L[ℝ] RealHilbert))
    (F : KernelFrame (fun x => seqTail ^ k * T x) n) :
    fredholmIndex hX T = KR.of (F.bundle hX) - k • KR.of (oneReal X Unit) := by
  have key {k l : ℕ} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
      (hkl : k ≤ l)
      (h : ∀ x, Function.Surjective (seqTail ^ k * T x : RealHilbert →L[ℝ] RealHilbert))
      (F : KernelFrame (fun x => seqTail ^ k * T x) n)
      (G : KernelFrame (fun x => seqTail ^ l * T x) m) :
      KR.of (G.bundle hX) - l • KR.of (oneReal X Unit) =
        KR.of (F.bundle hX) - k • KR.of (oneReal X Unit) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkl
    have h1 := congrArg (ofVect X) (mk_bundle_shift hX T h F i G)
    rw [map_add, map_nsmul] at h1
    rw [show KR.of (G.bundle hX) = KR.of (F.bundle hX) + i • KR.of (oneReal X Unit) from h1,
      add_nsmul]
    abel
  obtain ⟨l, m, _, _, G, hl, hG⟩ := Classical.epsilon_spec (p := IsFamilyIndex hX T)
    ⟨_, k, n, _, inferInstance, F, h, rfl⟩
  refine Eq.trans hG ?_
  rcases le_total k l with hkl | hkl
  · exact key hkl h F G
  · exact (key hkl hl G F).symm

/-- **Homotopic families of Fredholm operators have the same index.** -/
theorem fredholmIndex_eq_of_homotopicWith [CompactSpace X.carrier] (hX : ∀ x, X.conj x = x)
    {T T' : C(X.carrier, RealHilbert →L[ℝ] RealHilbert)}
    (h : T.HomotopicWith T' fun f => ∀ x, IsFredholm (f x)) :
    fredholmIndex hX T = fredholmIndex hX T' := by
  obtain ⟨H⟩ := h
  have hH : Continuous fun p => H p := H.continuous
  obtain ⟨N, hN⟩ := exists_forall_surjective_shift hH fun p => H.prop p.1 p.2
  have hs := hN N le_rfl
  obtain ⟨R, hR, hBR, -⟩ := exists_continuous_rightInverse (by fun_prop) hs
  have hc : IsLocallyConstant fun t => fredholmIndex hX (H.curry t) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
    have ho : ∀ᶠ t in 𝓝 s, ∀ x ∈ (univ : Set X.carrier),
        IsUnit (1 + R (s, x) * (seqTail ^ N * H (t, x) - seqTail ^ N * H (s, x))) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
      have : Continuous fun z : I × X.carrier =>
          1 + R (s, z.2) * (seqTail ^ N * H (z.1, z.2) - seqTail ^ N * H (s, z.2)) := by fun_prop
      refine this.continuousAt.eventually_mem (Units.isOpen.mem_nhds ?_)
      simp
    filter_upwards [ho] with t ht
    have hf (r : I) :
        ∃ n : ℕ, Nonempty (KernelFrame (fun x => seqTail ^ N * H.curry r x) (Fin n)) :=
      exists_kernelFrame_of_surjective (by fun_prop) (fun x => hs (r, x)) fun x =>
        isFredholm_shift_iff.2 (H.prop r x)
    obtain ⟨n, ⟨F⟩⟩ := hf t
    obtain ⟨m, ⟨G⟩⟩ := hf s
    rw [fredholmIndex_eq hX _ (fun x => hs (t, x)) F, fredholmIndex_eq hX _ (fun x => hs (s, x)) G]
    congr 1
    refine KR.of_congr (F.isomorphic_of_mul_eq hX G
      (g := fun x => 1 + R (s, x) * (seqTail ^ N * H (t, x) - seqTail ^ N * H (s, x))) (by fun_prop)
      (fun x => ht x (mem_univ x)) fun x => ?_)
    show seqTail ^ N * H (s, x) * _ = seqTail ^ N * H (t, x)
    rw [mul_add, mul_one, ← mul_assoc, hBR, one_mul, add_sub_cancel]
  have := hc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ 0) (mem_univ 1)
  simpa using this

/-- **The index is natural.** -/
theorem pullback_fredholmIndex [CompactSpace X.carrier] (hX : ∀ x, X.conj x = x)
    (hW : ∀ w, W.conj w = w) (f : C(W.carrier, X.carrier)) (hf : ∀ w, f (W.conj w) = X.conj (f w))
    {T : C(X.carrier, RealHilbert →L[ℝ] RealHilbert)} (hT : ∀ x, IsFredholm (T x)) :
    KR.pullback f hf (fredholmIndex hX T) = fredholmIndex hW (T.comp f) := by
  obtain ⟨N, hN⟩ := exists_forall_surjective_shift T.continuous hT
  obtain ⟨n, ⟨F⟩⟩ := exists_kernelFrame_of_surjective (B := fun x => seqTail ^ N * T x)
    (by fun_prop) (hN N le_rfl) fun x => isFredholm_shift_iff.2 (hT x)
  rw [fredholmIndex_eq hX T (hN N le_rfl) F,
    fredholmIndex_eq hW (T.comp f) (fun w => hN N le_rfl (f w)) (F.comp f), map_sub, map_nsmul,
    KR_pullback_of, KR_pullback_of, KR.of_congr (F.pullback_bundle hX hW f hf),
    KR.of_congr (pullback_oneReal f hf)]

end KTheory
