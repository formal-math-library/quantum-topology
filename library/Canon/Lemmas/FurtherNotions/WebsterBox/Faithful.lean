/-
The box of a cap is faithful.
-/
import Canon.Lemmas.FurtherTheory.Webster.CapGeneration
import Canon.Lemmas.FurtherNotions.WebsterBox.BoxModule
import Canon.Lemmas.FurtherNotions.WebsterBox.CapRelations

/-!
# The box of a cap is faithful

In Webster's bimodule `K̃` the strands that leave the maximum of a cap act on a simple module. For
every finite type its relations make no further diagrams of these strands zero.

## Main results

* `FurtherNotions.Webster.exists_capFamily`: the diagrams of the box in all places.
* `FurtherNotions.Webster.capTensor_insertDiagram_mem_iff`: the diagrams of the box that are zero.
-/

namespace FurtherNotions.Webster

open FoamCat.Webster KLR FurtherTheory.Webster FloerLinks.Webster.InsertDescent QuantumGroup
open KLR.CupCap
open KLRAlgebra (Seq psi)

variable {I k N : Type*} [Fintype I] [DecidableEq I] [Field k] [AddCommGroup N] [Module k N]
  {C : CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k} [hQ : Fact (IsParameterPolynomials C Q)]
  {D : ℕ} {w : List I} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}

/-- **The diagrams of the box in all places**, from those after all the other strands: a strand that
passes the box leads from one place to the next one. -/
theorem exists_capFamily (hw : C.IsLongestWord w)
    (hj : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc))
    {ρ : KLRAlgebra Q (ν + capContent C w lamPlus j) →ₐ[k] Module.End k N}
    {σ : KLRAlgebra Q ν →ₐ[k] Module.End k N} (hρσ : ∀ x y, Commute (ρ x) (σ y))
    {φ : Seq ν → KLRAlgebra Q (capContent C w lamPlus j) →ₗ[k] N}
    (hφ : IsBoxFamily ρ σ (Multiset.card ν) φ)
    (hφJ : ∀ i, ∀ d ∈ betweenIdeal (boxKernel C Q D w lamPlus j), φ i d = 0) :
    ∃ Φ : ℕ → Seq ν → KLRAlgebra Q (capContent C w lamPlus j) →ₗ[k] N, Φ (Multiset.card ν) = φ ∧
      (∀ q ≤ Multiset.card ν, IsBoxFamily ρ σ q (Φ q)) ∧
      (∀ q ≤ Multiset.card ν, ∀ i, ∀ d ∈ betweenIdeal (boxKernel C Q D w lamPlus j),
        Φ q i d = 0) ∧
      (∀ (i : Seq ν) (b : Fin (Multiset.card ν)) d,
        pass (rowOps ρ b) (Multiset.card (capContent C w lamPlus j)) (lamPlus j.succ (i b))
          (Φ (b + 1) i d) = capScalar C Q w lamPlus j (i b) • Φ b i d) ∧
      ∀ (i : Seq ν) (b : Fin (Multiset.card ν)) d,
        passLeft (rowOps ρ b) (Multiset.card (capContent C w lamPlus j)) (lamPlus j.castSucc (i b))
          (Φ b i d) = Φ (b + 1) i d := by
  have hJ := isBoxIdeal_betweenIdeal fun s hs y => idem_mul_mem_boxKernel (C := C) (Q := Q) (D := D)
    (w := w) (lamPlus := lamPlus) (j := j) s hs y
  obtain ⟨Φ, hΦ1, hΦ2⟩ := IsBoxFamily.exists_forall hρσ hJ hφ hφJ (capScalar C Q w lamPlus j)
  refine ⟨Φ, hΦ1, fun q hq => (hΦ2 q hq).1, fun q hq => (hΦ2 q hq).2.1, fun i b d => ?_,
    fun i b d => ?_⟩
  · rw [(hΦ2 b b.isLt.le).2.2 i _ (label_of_lt i b.isLt), LinearMap.smul_apply, smul_smul,
      mul_inv_cancel₀ (capScalar_ne_zero _), one_smul]
    rfl
  · obtain ⟨s, hs, hs1, hs2⟩ := exists_seq_boxKernel (C := C) (Q := Q) (D := D) (w := w)
      (lamPlus := lamPlus) (j := j)
    have h2 := (hΦ2 (b + 1) b.isLt).2.1 i
    have h3 := ((hΦ2 (b + 1) b.isLt).1.map i).passLeft_comp_pass C hw hQ.out (hj ▸ hJ) b.isLt
      (label_of_lt i b.isLt) h2 hs (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h2 _ hs1))).symm
      fun s₁ p s₂ he r hr => h2 _ (hs2 s₁ p s₂ he r hr)
    rw [(hΦ2 b b.isLt.le).2.2 i _ (label_of_lt i b.isLt), LinearMap.smul_apply, map_smul, hj]
    refine (congrArg _ (LinearMap.congr_fun h3 d)).trans ?_
    rw [LinearMap.smul_apply, smul_smul]
    exact (congrArg (· • _) (inv_mul_cancel₀ (capScalar_ne_zero _))).trans (one_smul _ _)

/-- **The box of a cap is faithful**: a diagram of the strands that leave the maximum is zero in
Webster's bimodule `K̃` if and only if it is zero in the simple module of the box. -/
theorem capTensor_insertDiagram_mem_iff (hw : C.IsLongestWord w)
    (hj : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc)) (x : CapPlace lamPlus j ν)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j))) :
    Stendhal.capTensor C Q w 1 x (Stendhal.insertDiagram x v) ∈
        Ideal.span {t | IsStendhalCapRelation C Q D w t} ↔ boxElement C Q D w v = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => Ideal.subset_span (IsStendhalCapRelation.box x v h)⟩
  have hK := fun s hs y => idem_mul_mem_boxKernel (C := C) (Q := Q) (D := D) (w := w)
    (lamPlus := lamPlus) (j := j) s hs y
  have hJ := isBoxIdeal_betweenIdeal hK
  let J := betweenIdeal (boxKernel C Q D w lamPlus j)
  have hpos : ∀ i, 0 < C.pairing i i := fun i => by
    have := C.d_pos i
    rw [CartanPairing.pairing_self C i]
    omega
  have hQ' : ∀ a b, a ≠ b → Q a b ≠ 0 ∧
      Q b a = MvPolynomial.rename (Equiv.swap 0 1) (Q a b) := fun a b hab => ⟨fun h => by
    have h1 := hQ.out.isUnit_coeff a b hab
    rw [h, MvPolynomial.coeff_zero] at h1
    exact not_isUnit_zero h1, hQ.out.symm a b⟩
  have h0 : ∀ (i : Seq ν) {d}, boxStart J i d = 0 ↔ d ∈ J := boxStart_eq_zero_iff C.pairing hpos hQ'
  obtain ⟨Φ, hΦ1, hΦ, hΦJ, hl, hr⟩ := exists_capFamily hw hj commute_boxAbove isBoxFamily_boxStart
    (fun i d hd => (h0 i).2 hd)
  have h1 : capAct C lamPlus j commute_boxAbove
      (Stendhal.capTensor C Q w 1 x (Stendhal.insertDiagram x v)) (capVectors lamPlus j Φ) = 0 := by
    refine Submodule.span_induction (p := fun t _ => capAct C lamPlus j commute_boxAbove t
      (capVectors lamPlus j Φ) = 0) (fun t ht => capAct_eq_zero commute_boxAbove hΦ hΦJ hl hr ht)
        ?_ (fun t t' _ _ h h' => ?_) (fun a t _ h => ?_) h
    · rw [map_zero, LinearMap.zero_apply]
    · rw [map_add, LinearMap.add_apply, h, h', add_zero]
    · rw [smul_eq_mul, map_mul, Module.End.mul_apply, h, map_zero]
  have h2 : capVector Φ x (psi Q _ (FreeAlgebra.lift k betweenLetter v) * 1) = 0 := by
    rw [capAct_capTensor commute_boxAbove hΦ, map_one (aboveAct C lamPlus j _),
      Module.End.one_apply] at h1
    exact (belowAct_flip_insertDiagram (C := C) ((hΦ _ (pos_le x)).map x.triple.seq) hJ
      (hΦJ _ (pos_le x) _) x.triple.kappa v 1).symm.trans h1
  have h3 : Φ x.pos x.triple.seq (psi Q _ (FreeAlgebra.lift k betweenLetter v)) = 0 := by
    have h4 := congrFun (congrFun h2 x.triple.kappa) (belowCut _ x)
    rw [mul_one] at h4
    exact ((cutVector_apply _ _ _ _ _).trans (if_pos ⟨rfl, rfl⟩)).symm.trans h4
  have h4 : ∀ r, x.pos + r ≤ Multiset.card ν →
      Φ (x.pos + r) x.triple.seq (psi Q _ (FreeAlgebra.lift k betweenLetter v)) = 0 := fun r => by
    induction r with
    | zero => exact fun _ => h3
    | succ r ih =>
      intro hr'
      refine (hr x.triple.seq ⟨x.pos + r, hr'⟩ _).symm.trans ?_
      rw [ih (by omega), map_zero]
  have h5 := h4 (Multiset.card ν - x.pos) (by have := pos_le x; omega)
  rw [Nat.add_sub_cancel' (pos_le x), hΦ1, h0] at h5
  rw [boxElement_eq_zero_iff, TensorProductAlgebra.flip_mk]
  exact (mem_iff_mem_betweenIdeal hK v).2 h5

end FurtherNotions.Webster
