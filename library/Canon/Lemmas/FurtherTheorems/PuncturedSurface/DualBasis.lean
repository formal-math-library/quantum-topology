/-
The moduli algebra is a projective module over the entries on transparent objects.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.LoopDualBasis

/-!
# A dual basis of the moduli algebra over the image of the Frobenius

The moduli algebra is the ordered tensor product of the spaces of entries of its loops, each of
which has a dual basis over the central entries on transparent objects.  The products of these are
a dual basis of the moduli algebra over the algebra of the entries on transparent objects.

* `FurtherTheorems.PuncturedSurface.exists_transparent_dualBasis`: the dual basis.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ModuliGenerators (positiveLoops)
open ShortProofs.CharacterVariety.Vacuum (loopEntries entrySpan_le_loopEntries)
open ShortProofs.CharacterVariety.Model (orderedLoop loopPosition orderedLoop_mem_positiveLoops)
open FurtherTheory.CharacterVariety

noncomputable section

namespace FurtherTheorems.PuncturedSurface

section Central

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}

/-- Central factors of an ordered product can be taken out. -/
theorem prod_ofFn_mul_of_mem_center (s c : Fin n → A) (hs : ∀ i, s i ∈ Subalgebra.center ℂ A) :
    (List.ofFn fun i => s i * c i).prod = (List.ofFn s).prod * (List.ofFn c).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (List.ofFn fun i : Fin n => s i.succ).prod ∈ Subalgebra.center ℂ A :=
      list_prod_mem fun x hx => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact hs _
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih (fun i => s i.succ) (fun i => c i.succ) fun i => hs _, mul_assoc, mul_assoc,
      ← mul_assoc (c 0), Subalgebra.mem_center_iff.1 h, mul_assoc]

/-- A central factor of an ordered product can be put to one of the factors. -/
theorem mul_prod_ofFn_of_mem_center {b : A} (hb : b ∈ Subalgebra.center ℂ A) (x : Fin n → A)
    (i : Fin n) :
    b * (List.ofFn x).prod = (List.ofFn (Function.update x i (b * x i))).prod := by
  have h := prod_ofFn_mul_of_mem_center (Pi.mulSingle i b) x fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rwa [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hj]
      exact one_mem _
  rw [prod_ofFn_mulSingle] at h
  refine h.symm.trans (congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_))
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

end Central

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The ordered products of entries of the loops span the moduli algebra. -/
theorem top_le_of_prod_mem {S : Submodule ℂ (moduliAlgebra D g)}
    (h : ∀ x : ∀ p : Fin (2 * g), loopEntries D g (orderedLoop p),
      (List.ofFn fun p => (x p : moduliAlgebra D g)).prod ∈ S) : ⊤ ≤ S := by
  rw [← LinearMap.range_eq_top.2 (bijective_orderedProduct (D := D) (g := g)).2]
  rintro _ ⟨t, rfl⟩
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul, orderedProduct_tprod]
    exact S.smul_mem r (h x)
  | add s t hs ht => rw [map_add]; exact add_mem hs ht

/-- The entries of the generating loops on transparent objects generate the entries of all. -/
theorem transparentSubalgebra_le (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1)
    {S : Subalgebra ℂ (moduliAlgebra D g)}
    (h : ∀ l ∈ positiveLoops g, ∀ T : FreeLusztigRep G ℂ q, T.obj.smallInvariants = ⊤ →
      entrySpan (loopMatrix D g l T) ≤ Subalgebra.toSubmodule S) :
    transparentSubalgebra D g ≤ S := by
  refine Algebra.adjoin_le ?_
  rintro x ⟨l, V, hV, hx⟩
  rcases mem_positiveLoops_or l with hl | hl
  · exact h l hl V hV hx
  · have hV' := smallInvariants_dualFree hV
    refine h l.inv hl _ hV' (entrySpan_loopMatrix_inv_le_of_transparent hq
      (RibbonDatum.bicharacter_nsmul_left hD) l.inv V hV' ?_)
    rwa [SurfaceLoop.inv_inv]

/-- **A dual basis of the moduli algebra** over the entries on transparent objects. -/
theorem exists_transparent_dualBasis (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1) :
    ∃ (κ : Type) (_ : Fintype κ) (ψ : κ → moduliAlgebra D g →ₗ[ℂ] moduliAlgebra D g)
      (c : κ → moduliAlgebra D g),
      (∀ i a, ψ i a ∈ transparentSubalgebra D g) ∧ (∀ a, ∑ i, ψ i a * c i = a) ∧
      ∀ i, ∀ b ∈ transparentSubalgebra D g, ∀ a, ψ i (b * a) = b * ψ i a := by
  have hZ := transparentSubalgebra_le_center (g := g) hq (RibbonDatum.bicharacter_nsmul_left hD)
  choose κ hκ ψ c hψ hsum hmul using fun p : Fin (2 * g) =>
    exists_loop_dualBasis (D := D) hq hD (orderedLoop_mem_positiveLoops p)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (∀ p, κ p) → moduliAlgebra D g →ₗ[ℂ] moduliAlgebra D g,
      ∀ J (x : ∀ p : Fin (2 * g), loopEntries D g (orderedLoop p)),
        Ψ J (List.ofFn fun p => (x p : moduliAlgebra D g)).prod =
          (List.ofFn fun p => ψ p (J p) (x p)).prod := by
    let e := LinearEquiv.ofBijective (orderedProduct D g) bijective_orderedProduct
    refine ⟨fun J => PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin ℂ (2 * g)
      (moduliAlgebra D g)).compLinearMap fun p =>
        ψ p (J p) ∘ₗ (loopEntries D g (orderedLoop p)).subtype) ∘ₗ e.symm.toLinearMap,
      fun J x => ?_⟩
    have h : e.symm (List.ofFn fun p => (x p : moduliAlgebra D g)).prod = ⨂ₜ[ℂ] p, x p :=
      e.symm_apply_eq.2 (orderedProduct_tprod x).symm
    simp [h]
  classical
  refine ⟨∀ p, κ p, inferInstance, Ψ, fun J => (List.ofFn fun p => c p (J p)).prod,
    fun J a => ?_, fun a => ?_, fun J => ?_⟩
  · refine top_le_of_prod_mem (S := (Subalgebra.toSubmodule
      (transparentSubalgebra D g)).comap (Ψ J)) (fun x => ?_) (Submodule.mem_top (x := a))
    rw [Submodule.mem_comap, hΨ]
    refine list_prod_mem (S := transparentSubalgebra D g) fun y hy => ?_
    obtain ⟨p, rfl⟩ := (List.mem_ofFn' _ _).1 hy
    exact hψ p (J p) _ (x p).2
  · have h : a ∈ LinearMap.eqLocus (∑ J : ∀ p, κ p,
        LinearMap.mulRight ℂ (List.ofFn fun p => c p (J p)).prod ∘ₗ Ψ J) LinearMap.id := by
      refine top_le_of_prod_mem (fun x => ?_) (Submodule.mem_top (x := a))
      rw [LinearMap.mem_eqLocus, LinearMap.sum_apply]
      have hx : (fun p => (x p : moduliAlgebra D g)) = fun p => ∑ k, ψ p k (x p) * c p k :=
        funext fun p => (hsum p _ (x p).2).symm
      have h := (MultilinearMap.mkPiAlgebraFin ℂ (2 * g) (moduliAlgebra D g)).map_sum
        fun p k => ψ p k (x p) * c p k
      rw [← hx] at h
      refine Eq.trans (Finset.sum_congr rfl fun J _ => ?_) h.symm
      rw [LinearMap.comp_apply, hΨ, LinearMap.mulRight_apply, MultilinearMap.mkPiAlgebraFin_apply]
      exact (prod_ofFn_mul_of_mem_center _ _ fun p => hZ (hψ p (J p) _ (x p).2)).symm
    simpa [LinearMap.sum_apply] using h
  · let S : Subalgebra ℂ (moduliAlgebra D g) :=
      { carrier := {b | ∀ a, Ψ J (b * a) = b * Ψ J a}
        mul_mem' := fun {b b'} hb hb' a => by rw [mul_assoc, hb, hb', mul_assoc]
        add_mem' := fun {b b'} hb hb' a => by rw [add_mul, map_add, hb, hb', add_mul]
        algebraMap_mem' := fun r a => by rw [← Algebra.smul_def, map_smul, Algebra.smul_def] }
    refine transparentSubalgebra_le hq hD (S := S) fun l hl T hT b hb a => ?_
    have hbZ : b ∈ Subalgebra.center ℂ (moduliAlgebra D g) :=
      hZ (entrySpan_le_transparentSubalgebra l T hT hb)
    let r := loopPosition l
    have hr : orderedLoop r = l := orderedLoop_loopPosition hl
    have h : a ∈ LinearMap.eqLocus (Ψ J ∘ₗ LinearMap.mulLeft ℂ b)
        (LinearMap.mulLeft ℂ b ∘ₗ Ψ J) := by
      refine top_le_of_prod_mem (fun x => ?_) (Submodule.mem_top (x := a))
      obtain ⟨h1, h2⟩ := hmul r (J r) T hT b (by rwa [hr]) (x r) (x r).2
      have e1 : Function.update (fun p => (x p : moduliAlgebra D g)) r (b * x r) =
          fun p => (Function.update x r ⟨_, h1⟩ p : moduliAlgebra D g) := funext fun p => by
        rcases eq_or_ne p r with rfl | hp
        · simp
        · simp [hp]
      have e2 : Function.update (fun p => ψ p (J p) (x p)) r (b * ψ r (J r) (x r)) =
          fun p => ψ p (J p) (Function.update x r ⟨_, h1⟩ p) := funext fun p => by
        rcases eq_or_ne p r with rfl | hp
        · simp [h2]
        · simp [hp]
      rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply, hΨ,
        LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, mul_prod_ofFn_of_mem_center hbZ _ r,
        mul_prod_ofFn_of_mem_center hbZ _ r, e1, e2, hΨ]
    exact h

end FurtherTheorems.PuncturedSurface

end
