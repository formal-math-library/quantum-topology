/-
Khovanov homology has a group of odd rank, so no integral map on all of it squares to minus one.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.BarNatan.CodeHomology
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Khovanov.HomologyEuler
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.TensorProduct.Submodule
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# A group of odd rank in the `gl₂` theory

The alternating sum of the ranks of Khovanov homology is a state sum.  Modulo two the signs
disappear, and at a primitive cube root of unity `ω`, where `ω + ω⁻¹ = 1`, the sum becomes a power
of `ω` times `(1 + ω) ^ n`, a unit.  So some group has odd rank.  An integral endomorphism cannot
square to minus one on a group of odd rank after a flat change of coefficients, as `-1` would be
the square of a rational determinant.  So the maps of an exchange of cables square to the identity,
not to its negative.

## Main results

* `KhovanovB.exists_odd_finrank_homology`: a group of odd rank.
* `Submodule.even_finrank_of_baseChange_sq_eq_neg`: the rank is even under such an endomorphism.
* `Lasagna.exists_odd_finrank_khRTwoPart`: the same for the parts of the `gl₂` theory.
* `Lasagna.exists_ne_neg_of_intertwines`: no square is minus one in all bidegrees.
-/

noncomputable section

open Module
open scoped TensorProduct

namespace KhovanovB

/-- Functions supported on a set of points form a free module on these points. -/
private theorem finrank_of_supported {X : Type*} [Finite X] (S : Submodule ℤ (X → ℤ))
    (q : X → Prop) (hS : ∀ f : X → ℤ, f ∈ S ↔ ∀ x, f x ≠ 0 → q x) :
    finrank ℤ S = Nat.card {x // q x} := by
  classical
  have := Fintype.ofFinite X
  let e : S ≃ₗ[ℤ] ({x // q x} → ℤ) :=
    { toFun := fun f x => (f : X → ℤ) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun x => if h : q x then g ⟨x, h⟩ else 0,
        (hS _).2 fun x hx => by_contra fun hq => hx (dif_neg hq)⟩
      left_inv := fun f => Subtype.ext <| funext fun x => by
        by_cases hq : q x
        · exact dif_pos hq
        · exact (dif_neg hq).trans (by_contra fun h => hq ((hS f).1 f.2 x (Ne.symm h)))
      right_inv := fun g => funext fun x => dif_pos x.2 }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

variable {D : Diagram.PD}

/-- Over a ring of characteristic two with `ω ^ 2 + ω + 1 = 0`, the generating function of the
enhanced states by degree is a power of `ω`. -/
private theorem sum_zpow_qDegree {R : Type*} [CommRing R] (ω : Rˣ) (h2 : (2 : R) = 0)
    (hω : (ω : R) ^ 2 + ω + 1 = 0) :
    IsUnit (∑ x : Σ s : D.State, D.Circle s → Bool,
      ((ω ^ CubeDegree.qDegree x : Rˣ) : R)) := by
  classical
  have hneg : ∀ r : R, -r = r := fun r => by linear_combination (-r) * h2
  have hinv : (ω : R) + ((ω⁻¹ : Rˣ) : R) = 1 := by
    refine (Units.mul_right_inj ω).1 ?_
    rw [mul_add, Units.mul_inv, mul_one]
    linear_combination hω - (ω : R) * h2
  let ev : LaurentPolynomial ℤ →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) ω
  have hT : ∀ j : ℤ, ev (LaurentPolynomial.T j) = ((ω ^ j : Rˣ) : R) := fun j =>
    LaurentPolynomial.eval₂_T _ _ j
  have hsign : ∀ m : ℤ, (((m.negOnePow : ℤˣ) : ℤ) : R) = 1 := fun m => by
    rcases Int.units_eq_one_or m.negOnePow with h | h <;> simp [h, hneg]
  have h := congrArg ev (PlanarCube.sum_enhancedStates D 0 0)
  simp only [sub_zero, map_sum, zsmul_eq_mul, map_mul, map_intCast, hsign, one_mul, map_pow,
    map_add, hT, zpow_one, zpow_natCast, Units.val_pow_eq_pow_val] at h
  rw [h]
  have hstate : ∀ s : D.State, ((ω : R) ^ (Finset.univ.filter fun c => s c = true).card *
      ((ω : R) + ((ω ^ (-1 : ℤ) : Rˣ) : R)) ^ D.numCircles s) =
        ∏ c, if s c then (ω : R) else 1 := fun s => by
    rw [zpow_neg_one, hinv, one_pow, mul_one, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      one_pow, mul_one]
  rw [Finset.sum_congr rfl fun s _ => hstate s]
  have := Fintype.prod_sum (fun (_ : D.Crossing) (b : Bool) => if b then (ω : R) else 1)
  rw [← this]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Finset.prod_const]
  exact (IsUnit.of_mul_eq_one (ω : R) (by linear_combination hω - h2)).pow _

/-- **A group of odd rank.**  The integral Khovanov homology of a planar diagram has a group of
odd rank. -/
theorem exists_odd_finrank_homology (hD : D.IsPlanar) (o : D.Orientation) :
    ∃ i j : ℤ, Odd (finrank ℤ (homology ℤ D o i j)) := by
  classical
  suffices h : ∃ i j : ℤ, Odd (finrank ℤ (bracketHomology ℤ D i j)) by
    obtain ⟨i, j, h⟩ := h
    refine ⟨i - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card,
      j + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card, ?_⟩
    have key : ∀ i' j', i' = i → j' = j → Odd (finrank ℤ (bracketHomology ℤ D i' j')) := by
      rintro _ _ rfl rfl
      exact h
    exact key _ _ (by ring) (by ring)
  by_contra hodd
  simp only [not_exists, Nat.not_odd_iff_even] at hodd
  -- a field with four elements
  let φ : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  have hφ : φ.degree ≠ 0 := by
    have : φ.degree = 2 := by simp only [φ]; compute_degree!
    rw [this]
    decide
  have : Nontrivial (AdjoinRoot φ) := AdjoinRoot.nontrivial φ hφ
  have hroot : AdjoinRoot.root φ ^ 2 + AdjoinRoot.root φ + 1 = 0 := by
    simpa [φ] using AdjoinRoot.eval₂_root φ
  have h2 : (2 : AdjoinRoot φ) = 0 := by
    rw [show (2 : AdjoinRoot φ) = AdjoinRoot.of φ 2 from (map_ofNat _ 2).symm,
      show (2 : ZMod 2) = 0 from rfl, map_zero]
  obtain ⟨ω, hω⟩ := IsUnit.of_mul_eq_one (a := AdjoinRoot.root φ) (AdjoinRoot.root φ + 1)
    (by linear_combination hroot - h2)
  let e := EnhancedState.equivSigma D
  have hmem : ∀ i j, ∀ f : EnhancedState D → ℤ, f ∈ bracketPiece ℤ D i j ↔
      ∀ x, f x ≠ 0 → (CubeDegree.height (e x), CubeDegree.qDegree (e x)) = (i, j) := fun i j f => by
    simp only [Prod.mk.injEq, e, height_equivSigma, qDegree_equivSigma]
    rfl
  have hcoe : ∀ x y, incidence D x y = PlanarCube.incidence D (e x) (e y) :=
    incidence_eq_planarCube hD
  have hd : ∀ f y, differential ℤ D f y = ∑ x, f x * PlanarCube.incidence D (e x) (e y) :=
    fun f y => by simp only [← hcoe]; rfl
  have hP : ∀ i j, ∀ f ∈ bracketPiece ℤ D i j,
      differential ℤ D f ∈ bracketPiece ℤ D (i + 1) j := fun i j f hf => by
    rw [hmem] at hf ⊢
    intro y hy
    rw [hd] at hy
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨h1, h2⟩ := PlanarCube.incidence_ne_zero hD (right_ne_zero_of_mul hx)
    have h3 := Prod.mk.injEq .. ▸ hf x (left_ne_zero_of_mul hx)
    rw [h1, h2, h3.1, h3.2]
  have hdd : ∀ f, differential ℤ D (differential ℤ D f) = 0 := fun f => funext fun z => by
    simp only [hd, Finset.sum_mul, mul_assoc, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Finset.mul_sum, Fintype.sum_equiv e _
      (fun y => PlanarCube.incidence D (e x) y * PlanarCube.incidence D y (e z)) (fun _ => rfl),
      PlanarCube.incidence_comp_self hD, mul_zero]
  let deg : EnhancedState D → ℤ × ℤ := fun x => (CubeDegree.height (e x), CubeDegree.qDegree (e x))
  have hrank : ∀ p : ℤ × ℤ, finrank ℤ (bracketPiece ℤ D p.1 p.2) = Nat.card {x // deg x = p} :=
    fun p => finrank_of_supported _ _ (hmem p.1 p.2)
  have hfin : (Function.support fun p : ℤ × ℤ => finrank ℤ (bracketPiece ℤ D p.1 p.2)).Finite :=
    (Set.finite_range deg).subset fun p hp => by
      by_contra hne
      have : IsEmpty {x // deg x = p} := ⟨fun x => hne ⟨x.1, x.2⟩⟩
      exact hp (by simp [hrank])
  have hsum := EulerPoincare.finsum_negOnePow_finrank_subquotient (differential ℤ D)
    (bracketPiece ℤ D) (fun _ _ f _ => hdd f) hP hfin fun j => ((ω ^ j : (AdjoinRoot φ)ˣ) :
      AdjoinRoot φ)
  rw [finsum_eq_zero_of_forall_eq_zero fun p => by
    obtain ⟨r, hr⟩ := hodd p.1 p.2
    show (_ * (finrank ℤ (bracketHomology ℤ D p.1 p.2) : ℤ)) • _ = (0 : AdjoinRoot φ)
    rw [hr, zsmul_eq_mul]
    push_cast
    linear_combination ((p.1.negOnePow : ℤ) : AdjoinRoot φ) * (r : AdjoinRoot φ) *
      ((ω ^ p.2 : (AdjoinRoot φ)ˣ) : AdjoinRoot φ) * h2] at hsum
  have hu := sum_zpow_qDegree (D := D) ω h2 (by rw [hω]; exact hroot)
  refine hu.ne_zero (Eq.trans ?_ hsum.symm)
  rw [← Fintype.sum_equiv e (fun x => ((ω ^ CubeDegree.qDegree (e x) : (AdjoinRoot φ)ˣ) :
    AdjoinRoot φ)) _ fun _ => rfl]
  trans ∑ᶠ p : ℤ × ℤ, Nat.card {x // deg x = p} • ((ω ^ p.2 : (AdjoinRoot φ)ˣ) : AdjoinRoot φ)
  · exact (EulerPoincare.finsum_card_fiber_smul deg
      fun p : ℤ × ℤ => ((ω ^ p.2 : (AdjoinRoot φ)ˣ) : AdjoinRoot φ)).symm
  refine finsum_congr fun p => ?_
  rw [hrank, zsmul_eq_mul, nsmul_eq_mul]
  rcases Int.units_eq_one_or p.1.negOnePow with h | h <;> rw [h] <;> push_cast
  · rw [one_mul]
  · linear_combination ((Nat.card {x // deg x = p} : AdjoinRoot φ) *
      ((ω ^ p.2 : (AdjoinRoot φ)ˣ) : AdjoinRoot φ)) * h2

end KhovanovB

namespace Submodule

/-- An element whose class in a flat change of coefficients lies in that of `N` has a non-zero
multiple in `N`. -/
private theorem exists_smul_mem_of_tmul_mem {k M : Type*} [CommRing k] [Nontrivial k]
    [Module.Flat ℤ k] [AddCommGroup M] {N : Submodule ℤ M} {x : M}
    (h : (1 : k) ⊗ₜ[ℤ] x ∈ N.baseChange k) : ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ N := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  let ι : ℤ →ₗ[ℤ] M ⧸ N := LinearMap.toSpanSingleton ℤ _ (N.mkQ x)
  have hι : Function.Injective ι := LinearMap.ker_eq_bot.1 <| (Submodule.eq_bot_iff _).2 fun n hn =>
    by_contra fun h0 => hne n h0 <| (Submodule.Quotient.mk_eq_zero N).1 <| by
      simpa [ι, LinearMap.toSpanSingleton_apply] using LinearMap.mem_ker.1 hn
  have hzero : ∀ z ∈ N.baseChange k, N.mkQ.baseChange k z = 0 := fun z hz => by
    rw [Submodule.baseChange_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      simp [(Submodule.Quotient.mk_eq_zero N).2 ha]
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  have h0 : LinearMap.lTensor k ι ((1 : k) ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by
    simpa [ι, LinearMap.toSpanSingleton_apply] using hzero _ h
  have h1 := Module.Flat.lTensor_preserves_injective_linearMap ι hι
    (h0.trans (map_zero _).symm)
  exact one_ne_zero (α := k) (by simpa using congrArg (TensorProduct.rid ℤ k) h1)

/-- The rational span of a subgroup has its rank as dimension. -/
private theorem finrank_baseChange_rat {M : Type*} [AddCommGroup M] (N : Submodule ℤ M) :
    finrank ℚ (N.baseChange ℚ) = finrank ℤ N := by
  have hb : Function.Bijective (N.toBaseChange ℚ) := by
    refine ⟨fun x y hxy => ?_, N.toBaseChange_surjective ℚ⟩
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) N.subtype
      N.injective_subtype ?_
    have hval : ∀ z,
        (N.toBaseChange ℚ z : ℚ ⊗[ℤ] M) = LinearMap.lTensor ℚ N.subtype z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a x => simp
      | add a b ha hb => simp [ha, hb]
    rw [← hval, ← hval, hxy]
  rw [← (LinearEquiv.ofBijective _ hb).finrank_eq]
  exact (TensorProduct.isBaseChange ℤ N ℚ).finrank_eq

/-- **An integral endomorphism with square minus one.**  If after a flat change of coefficients an
endomorphism of an abelian group maps the part of `N` to itself and squares to `-1` there, the
rank of `N` is even. -/
theorem even_finrank_of_baseChange_sq_eq_neg (k : Type*) [CommRing k] [Nontrivial k]
    [Module.Flat ℤ k] {M : Type*} [AddCommGroup M] [i : Module ℤ M] (N : Submodule ℤ M)
    (g : M →ₗ[ℤ] M) (hmap : ∀ z ∈ N.baseChange k, g.baseChange k z ∈ N.baseChange k)
    (hsq : ∀ z ∈ N.baseChange k, g.baseChange k (g.baseChange k z) = -z) :
    Even (finrank ℤ N) := by
  obtain rfl : i = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  have hto : ∀ (P : Submodule ℤ M) (y : M) (n : ℤ), n ≠ 0 → n • y ∈ P →
      (1 : ℚ) ⊗ₜ[ℤ] y ∈ P.baseChange ℚ := fun P y n hn hy => by
    have h := (P.baseChange ℚ).smul_mem (n : ℚ)⁻¹
      (Submodule.tmul_mem_baseChange_of_mem (1 : ℚ) hy)
    rwa [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
      inv_mul_cancel₀ (Int.cast_ne_zero.2 hn), one_smul] at h
  have hspan : ∀ (P : ℚ ⊗[ℤ] M → Prop), P 0 → (∀ a b, P a → P b → P (a + b)) →
      (∀ (c : ℚ) a, P a → P (c • a)) → (∀ x ∈ N, P ((1 : ℚ) ⊗ₜ x)) →
      ∀ z ∈ N.baseChange ℚ, P z := fun P h0 hadd hsmul hone z hz => by
    rw [Submodule.baseChange_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      exact hone a ha
    | zero => exact h0
    | add a b _ _ ha hb => exact hadd a b ha hb
    | smul c a _ ha => exact hsmul c a ha
  have hg : ∀ z ∈ N.baseChange ℚ, g.baseChange ℚ z ∈ N.baseChange ℚ :=
    hspan _ (by simp) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun c a ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) fun x hx => by
        obtain ⟨n, hn, hnx⟩ := exists_smul_mem_of_tmul_mem
          (hmap _ (Submodule.tmul_mem_baseChange_of_mem (1 : k) hx))
        simpa using hto N (g x) n hn hnx
  have hgg : ∀ z ∈ N.baseChange ℚ, g.baseChange ℚ (g.baseChange ℚ z) = -z :=
    hspan _ (by simp) (fun a b ha hb => by rw [map_add, map_add, ha, hb, neg_add])
      (fun c a ha => by rw [map_smul, map_smul, ha, smul_neg]) fun x hx => by
        have h := hsq _ (Submodule.tmul_mem_baseChange_of_mem (1 : k) hx)
        have h0 : (1 : k) ⊗ₜ[ℤ] (g (g x) + x) ∈ (⊥ : Submodule ℤ M).baseChange k := by
          rw [Submodule.baseChange_bot, Submodule.mem_bot, TensorProduct.tmul_add]
          simpa [eq_neg_iff_add_eq_zero] using h
        obtain ⟨n, hn, hnx⟩ := exists_smul_mem_of_tmul_mem h0
        have h1 := hto ⊥ (g (g x) + x) n hn hnx
        rw [Submodule.baseChange_bot, Submodule.mem_bot, TensorProduct.tmul_add] at h1
        simpa [eq_neg_iff_add_eq_zero] using h1
  rcases Nat.eq_zero_or_pos (finrank ℤ N) with h0 | hpos
  · rw [h0]
    exact Even.zero
  have : Module.Finite ℚ (N.baseChange ℚ) :=
    Module.finite_of_finrank_pos (by rwa [finrank_baseChange_rat])
  let G : N.baseChange ℚ →ₗ[ℚ] N.baseChange ℚ := (g.baseChange ℚ).restrict hg
  have hG : G ∘ₗ G = (-1 : ℚ) • LinearMap.id :=
    LinearMap.ext fun z => Subtype.ext (by simpa [G] using hgg z.1 z.2)
  have hdet := congrArg LinearMap.det hG
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one,
    finrank_baseChange_rat] at hdet
  rcases Nat.even_or_odd (finrank ℤ N) with h | h
  · exact h
  · rw [h.neg_one_pow] at hdet
    linarith [mul_self_nonneg (LinearMap.det G)]

end Submodule

namespace Lasagna

/-- One of the parts of the `gl₂` theory of a diagram with a frame has odd rank. -/
theorem exists_odd_finrank_khRTwoPart (so : StateOrders) (D : BarNatan.OrientedTangleDiagram [])
    (F : Knot.Frame D.toCode) :
    ∃ p : ℤ × ℤ, Odd (finrank ℤ (khRTwoPart so D p)) := by
  have hF : D.toCode.1.IsDiagramOf D.toCode.2 F.link :=
    ⟨F.diagram, ⟨F.comp, F.par, F.isMarking⟩, F.isProjectionOf.isDiagramOf⟩
  obtain ⟨i, j, h⟩ := KhovanovB.exists_odd_finrank_homology hF.isPlanar D.toCode.2
  obtain ⟨e⟩ := D.nonempty_khovanovHomologyPart_linearEquiv (so D) i j
  refine ⟨(i, -j - ((D.numNegative : ℤ) - D.numPositive)), ?_⟩
  unfold khRTwoPart
  rw [show -(-j - ((D.numNegative : ℤ) - D.numPositive)) -
    ((D.numNegative : ℤ) - D.numPositive) = j by ring]
  rwa [e.finrank_eq]

/-- An endomorphism that acts up to sign as an integral map on a group of odd rank does not
square to `-1`. -/
private theorem exists_ne_neg_of_odd_finrank {k : Type} [CommRing k] [Nontrivial k]
    [Module.Flat ℤ k] {M V : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup V] [Module k V]
    (N : Submodule ℤ M) (hodd : Odd (finrank ℤ N)) (e : V ≃ₗ[k] N.baseChange k)
    (f : V → V) (g : M →ₗ[ℤ] M) {s : k} (hs : s = 1 ∨ s = -1)
    (hfg : ∀ x, (e (f x) : k ⊗[ℤ] M) = s • g.baseChange k (e x : k ⊗[ℤ] M)) :
    ∃ x, f (f x) ≠ -x := by
  by_contra hne
  simp only [not_exists, not_not] at hne
  have hss : s * s = 1 := by rcases hs with h | h <;> simp [h]
  refine Nat.not_even_iff_odd.2 hodd
    (Submodule.even_finrank_of_baseChange_sq_eq_neg k N g (fun z hz => ?_) fun z hz => ?_)
  · have h := (N.baseChange k).smul_mem s (e (f (e.symm ⟨z, hz⟩))).2
    rwa [hfg, LinearEquiv.apply_symm_apply, smul_smul, hss, one_smul] at h
  · have h := hfg (f (e.symm ⟨z, hz⟩))
    rw [hne, hfg, map_neg, LinearEquiv.apply_symm_apply, map_smul, smul_smul, hss, one_smul] at h
    exact h.symm

/-- **No square is minus one.**  Let `k` be flat over the integers, `V p` be identified with the
parts of the `gl₂` theory of a diagram with a frame, and `f` act on them, up to sign, as the
change of coefficients of integral maps.  Then `f` does not square to `-1` in every bidegree. -/
theorem exists_ne_neg_of_intertwines {k : Type} [CommRing k] [Nontrivial k] [Module.Flat ℤ k]
    (so : StateOrders) (D : BarNatan.OrientedTangleDiagram []) (F : Knot.Frame D.toCode)
    {V : ℤ × ℤ → Type*} [∀ p, AddCommGroup (V p)] [∀ p, Module k (V p)]
    (e : ∀ p, V p ≃ₗ[k] (khRTwoPart so D p).baseChange k)
    (f : ∀ p, V p → V p) (g : ∀ h, khTotal so D h →ₗ[ℤ] khTotal so D h) {s : k}
    (hs : s = 1 ∨ s = -1)
    (hfg : ∀ p x, ((e p (f p x)) : k ⊗[ℤ] khTotal so D p.1) =
      s • (g p.1).baseChange k (e p x : k ⊗[ℤ] khTotal so D p.1)) :
    ∃ p x, f p (f p x) ≠ -x := by
  obtain ⟨p, hodd⟩ := exists_odd_finrank_khRTwoPart so D F
  exact ⟨p, exists_ne_neg_of_odd_finrank (khRTwoPart so D p) hodd (e p) (f p) (g p.1) hs (hfg p)⟩

end Lasagna
