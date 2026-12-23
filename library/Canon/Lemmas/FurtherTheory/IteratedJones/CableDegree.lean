/-
The degree of the values of a word in the letters of the modular group.
-/
import Canon.DAHA.TypeA.Macdonald
import Canon.Lemmas.DAHA.TypeA.Stable.TorusExistence
import Canon.Lemmas.DAHA.TypeA.WeightComparison

/-!
# The degree under a cabling map

The algebra has a bidegree, the degrees in `X` and in `π`, which `τ₊` and `τ₋` transform by their
matrices.  So `ĝ(f(X))` raises the degree of a polynomial by `m d`, where `d` is the degree of `f`
and `m` the first entry of the matrix of the word `g`.

## Main results

* `FurtherTheory.IteratedJones.wordAction_mem_degreePart`: the degree of `ĝ(f(X)) w`.
* `FurtherTheory.IteratedJones.mem_degreePart_of_isMacdonaldPolynomial`: the degree of `P_λ`.
-/

noncomputable section

open DAHA.TypeA

namespace FurtherTheory.IteratedJones

variable {K : Type*} [Field K] {n : ℕ} {q v : Kˣ}

/-- The invertible elements of bidegree `(a, b)` that the generators and the scalars give. -/
inductive HasBidegree (n : ℕ) (q v : Kˣ) : ℤ → ℤ → (ScaledAlgebra n q 1 v)ˣ → Prop
  | scalar (c : Kˣ) : HasBidegree n q v 0 0 (scalar _ c)
  | hecke (i : ℕ) : HasBidegree n q v 0 0 (tUnit i)
  | x : HasBidegree n q v 1 0 xUnit
  | pi : HasBidegree n q v 0 1 piUnit
  | inv {a b : ℤ} {H : (ScaledAlgebra n q 1 v)ˣ} :
      HasBidegree n q v a b H → HasBidegree n q v (-a) (-b) H⁻¹
  | mul {a b a' b' : ℤ} {H H' : (ScaledAlgebra n q 1 v)ˣ} :
      HasBidegree n q v a b H → HasBidegree n q v a' b' H' →
        HasBidegree n q v (a + a') (b + b') (H * H')

namespace HasBidegree

/-- The degrees may be rewritten. -/
theorem of_eq {a b a' b' : ℤ} {H : (ScaledAlgebra n q 1 v)ˣ} (h : HasBidegree n q v a b H)
    (ha : a = a') (hb : b = b') : HasBidegree n q v a' b' H := ha ▸ hb ▸ h

/-- The bidegree of `Y_1`. -/
theorem yZero : HasBidegree n q v 0 1 (y 0) := by
  have h : ∀ k, HasBidegree n q v 0 0 (Words.down tUnit k) := fun k => by
    induction k with
    | zero => simpa [Words.down, DAHA.TypeA.scalar] using scalar (n := n) (q := q) (v := v) 1
    | succ k ih => simpa [Words.down] using (hecke k).mul ih
  simpa [y] using pi.mul (h n)

/-- A homomorphism that sends the generators to elements of the bidegrees `(α, γ)` and `(β, δ)`
transforms the bidegrees by the matrix. -/
theorem map {α β γ δ : ℤ} {f : ScaledAlgebra n q 1 v →ₐ[K] ScaledAlgebra n q 1 v}
    (hx : HasBidegree n q v α γ
      (Units.map (f : ScaledAlgebra n q 1 v →* ScaledAlgebra n q 1 v) xUnit))
    (hp : HasBidegree n q v β δ
      (Units.map (f : ScaledAlgebra n q 1 v →* ScaledAlgebra n q 1 v) piUnit))
    (ht : ∀ i, Units.map (f : ScaledAlgebra n q 1 v →* ScaledAlgebra n q 1 v) (tUnit i) = tUnit i)
    {a b : ℤ} {H : (ScaledAlgebra n q 1 v)ˣ} (h : HasBidegree n q v a b H) :
    HasBidegree n q v (α * a + β * b) (γ * a + δ * b)
      (Units.map (f : ScaledAlgebra n q 1 v →* ScaledAlgebra n q 1 v) H) := by
  induction h with
  | scalar c =>
    rw [show Units.map (f : ScaledAlgebra n q 1 v →* ScaledAlgebra n q 1 v)
      (DAHA.TypeA.scalar _ c) = DAHA.TypeA.scalar _ c from Units.ext (f.commutes _)]
    exact (scalar c).of_eq (by ring) (by ring)
  | hecke i =>
    rw [ht]
    exact (hecke i).of_eq (by ring) (by ring)
  | x => exact hx.of_eq (by ring) (by ring)
  | pi => exact hp.of_eq (by ring) (by ring)
  | inv _ ih =>
    rw [map_inv]
    exact ih.inv.of_eq (by ring) (by ring)
  | mul _ _ ih ih' =>
    rw [map_mul]
    exact (ih.mul ih').of_eq (by ring) (by ring)

/-- A word transforms the bidegrees by its matrix. -/
theorem word (c : Kˣ) (g : FreeGroup (Fin 2)) :
    ∀ {a b : ℤ} {H : (ScaledAlgebra n q 1 v)ˣ}, HasBidegree n q v a b H →
      HasBidegree n q v ((modularImage g).1 0 0 * a + (modularImage g).1 0 1 * b)
        ((modularImage g).1 1 0 * a + (modularImage g).1 1 1 * b)
        (Units.map (scalarTauWord n q 1 v c g : ScaledAlgebra n q 1 v →* ScaledAlgebra n q 1 v)
          H) := by
  induction g using FreeGroup.induction_on with
  | C1 =>
    intro a b H h
    rw [map_one]
    exact of_eq (H := H) h (by simp) (by simp)
  | of j =>
    intro a b H h
    fin_cases j
    · obtain ⟨fx, fp, ft⟩ := piHom_apply (n := n) (q := q) (e := 1) (v := v) c⁻¹
      refine ((map (α := 1) (β := 1) (γ := 0) (δ := 1) ?_ ?_ ft h).of_eq ?_ ?_ :)
      · rw [fx]
        exact x
      · rw [fp]
        exact (((scalar c⁻¹).mul x).mul pi).of_eq (by ring) (by ring)
      all_goals simp [modularImage, upperLetter]
    · obtain ⟨fx, fp, ft⟩ := xHom_apply (n := n) (q := q) (e := 1) (v := v) c
      refine ((map (α := 1) (β := 0) (γ := 1) (δ := 1) ?_ ?_ ft h).of_eq ?_ ?_ :)
      · rw [fx]
        exact (((scalar c).mul yZero).mul x).of_eq (by ring) (by ring)
      · rw [fp]
        exact pi
      all_goals simp [modularImage, lowerLetter]
  | inv_of j _ =>
    intro a b H h
    have hu : (upperLetter⁻¹).1 = !![1, -1; 0, 1] := by decide
    have hl : (lowerLetter⁻¹).1 = !![1, 0; -1, 1] := by decide
    fin_cases j
    · obtain ⟨fx, fp, ft⟩ := piInvHom_apply (n := n) (q := q) (e := 1) (v := v) c⁻¹⁻¹
      refine ((map (α := 1) (β := -1) (γ := 0) (δ := 1) ?_ ?_ ft h).of_eq ?_ ?_ :)
      · rw [fx]
        exact x
      · rw [fp]
        exact (((scalar c⁻¹⁻¹).mul x.inv).mul pi).of_eq (by ring) (by ring)
      all_goals simp [modularImage, hu]
    · obtain ⟨fx, fp, ft⟩ := xInvHom_apply (n := n) (q := q) (e := 1) (v := v) c⁻¹
      refine ((map (α := 1) (β := 0) (γ := -1) (δ := 1) ?_ ?_ ft h).of_eq ?_ ?_ :)
      · rw [fx]
        exact (((scalar c⁻¹).mul yZero.inv).mul x).of_eq (by ring) (by ring)
      · rw [fp]
        exact pi
      all_goals simp [modularImage, hl]
  | mul g g' hg hg' =>
    intro a b H h
    have h' := hg (hg' h)
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact of_eq h' (by ring) (by ring)

/-- An element of bidegree `(a, b)` raises the degree of a polynomial by `a`, and its inverse lowers
it by `a`. -/
theorem apply {a b : ℤ} {H : (ScaledAlgebra n q 1 v)ˣ} (h : HasBidegree n q v a b H) :
    ∀ {d : ℤ} {f : Laurent K n}, f ∈ degreePart K n d →
      scaledRep n q 1 v H f ∈ degreePart K n (a + d) ∧
        scaledRep n q 1 v ↑H⁻¹ f ∈ degreePart K n (-a + d) := by
  obtain ⟨hx, hp, ht⟩ := polynomialRep_units (K := K) n q 1 v
  induction h with
  | scalar c =>
    intro d f hf
    have h : ∀ c : Kˣ, scaledRep n q 1 v (DAHA.TypeA.scalar (ScaledAlgebra n q 1 v) c).val f =
        (c : K) • f := fun c => by simp [DAHA.TypeA.scalar]
    rw [← DAHA.TypeA.scalar_inv, h, h, neg_zero, zero_add]
    exact ⟨Submodule.smul_mem _ _ hf, Submodule.smul_mem _ _ hf⟩
  | hecke i =>
    intro d f hf
    rw [(map_unit_values (ht i)).1, (map_unit_values (ht i)).2, neg_zero, zero_add]
    by_cases hi : i < n
    · exact ⟨(heckeUnit_apply v hi f).symm ▸ demazureLusztig_mem_degreePart v ⟨i, hi⟩ hf,
        (heckeUnit_inv_apply v hi f).symm ▸ sub_mem (demazureLusztig_mem_degreePart v ⟨i, hi⟩ hf)
          (Submodule.smul_mem _ _ hf)⟩
    · simp [heckeUnit, hi, hf]
  | x =>
    intro d f hf
    rw [(map_unit_values hx).1, (map_unit_values hx).2]
    refine ⟨?_, ?_⟩
    · simpa [eps, monUnit_apply] using mon_mul_mem_degreePart (eps 0) hf
    · show mon (-eps 0) * f ∈ _
      simpa [eps, Pi.single_apply, Finset.sum_neg_distrib] using mon_mul_mem_degreePart (-eps 0) hf
  | pi =>
    intro d f hf
    rw [(map_unit_values hp).1, (map_unit_values hp).2, neg_zero, zero_add]
    exact ⟨shift_mem_degreePart _ _ hf, shift_symm_mem_degreePart _ _ hf⟩
  | inv _ ih =>
    intro d f hf
    rw [inv_inv, neg_neg]
    exact (ih hf).symm
  | mul _ _ ih ih' =>
    intro d f hf
    simp only [mul_inv_rev, Units.val_mul, map_mul, Module.End.mul_apply]
    refine ⟨?_, ?_⟩
    · simpa [add_assoc] using (ih (ih' hf).1).1
    · simpa [add_assoc] using (ih' (ih hf).2).2

/-- The bidegree of a monomial in the `X_j`. -/
theorem xMonomial (a : Exponent n) :
    HasBidegree n q v (∑ j, a j) 0 (xMonomial (Multiplicative.ofAdd a)) := by
  have h0 : HasBidegree n q v 0 0 1 := by
    simpa [DAHA.TypeA.scalar] using scalar (n := n) (q := q) (v := v) 1
  let H : AddSubgroup (Exponent n) :=
    { carrier := {a | HasBidegree n q v (∑ j, a j) 0
        (DAHA.TypeA.xMonomial (Multiplicative.ofAdd a))}
      zero_mem' := by simpa using h0
      add_mem' := fun {a b} ha hb => by
        simpa [ofAdd_add, Finset.sum_add_distrib] using ha.mul hb
      neg_mem' := fun {a} ha => by simpa using ha.inv }
  suffices h : a ∈ H from h
  rw [show a = ∑ j, a j • eps j from funext fun k => by simp [eps, Pi.single_apply]]
  refine AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ ?_ _
  have key : ∀ k, HasBidegree n q v 1 0 (DAHA.TypeA.x k) := fun k => by
    induction k with
    | zero => simpa [DAHA.TypeA.x, Words.lift_zero] using x (n := n) (q := q) (v := v)
    | succ k ih =>
      simpa [DAHA.TypeA.x, Words.lift_succ] using ((hecke k).mul ih).mul (hecke k)
  have he : (DAHA.TypeA.xMonomial (Multiplicative.ofAdd (eps j)) : (ScaledAlgebra n q 1 v)ˣ) =
      DAHA.TypeA.x j := Units.ext (by
    simpa [scaledOfLaurent, mon] using ofLaurent_mon_eps (q := q) (e := 1) (v := v) j)
  show HasBidegree n q v (∑ k, eps j k) 0 _
  rw [he]
  exact (key j).of_eq (by simp [eps]) rfl

end HasBidegree

/-- The element `ĝ(f(X))`, for `f` of degree `d`, raises the degree by `m d`, where `m` is the first
entry of the matrix of the word. -/
theorem wordAction_mem_degreePart (c : Kˣ) (g : FreeGroup (Fin 2)) {f w : Laurent K n} {d e : ℤ}
    (hf : f ∈ degreePart K n d) (hw : w ∈ degreePart K n e) :
    wordAction q v c g w f ∈ degreePart K n ((modularImage g).1 0 0 * d + e) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨a, rfl, rfl⟩ := h
    have h := (((HasBidegree.xMonomial (q := q) (v := v) a).word c g).apply hw).1
    rw [mul_zero, add_zero] at h
    simpa [wordAction, scaledOfLaurent, mon] using h
  | zero => simp
  | add f f' _ _ h h' => simpa using add_mem h h'
  | smul k f _ h => simpa using Submodule.smul_mem _ k h

/-- The Macdonald polynomial of a partition is homogeneous, of the size of the partition. -/
theorem mem_degreePart_of_isMacdonaldPolynomial {μ : YoungDiagram} {P : Laurent K n}
    (hP : IsMacdonaldPolynomial q v μ P) : P ∈ degreePart K n μ.card := by
  refine mem_degreePart_of_coeff fun a ha => ?_
  rw [(hP.triangular a ha).2.2, partialSum, YoungDiagram.card_eq_sum hP.length_le, Nat.cast_sum]

end FurtherTheory.IteratedJones
