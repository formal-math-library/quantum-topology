/-
Linear functions of the framed HOMFLYPT skein given by the free homotopy classes of the components.
-/
import Canon.Lemmas.Goldman.Turaev.CoreHomotopy

/-!
# Functions of the free homotopy classes of the components of a link

At `a = 1` and `z = 0` the framed HOMFLYPT skein of an oriented manifold sees of a link only the
free homotopy classes of its components: a function `g` of loops that is invariant under homotopy
and has the value `δ` on constant loops gives a linear function of the skein, the product of the
values of `g` on the components.

## Main results

* `Homfly.FramedSkein.exists_coreLoop_functional`: this linear function.
* `Homfly.FramedSkein.exists_equiv_coreLoop_homotopic`: two links with one class in the skein at
  `(1, 0, δ)` have, up to order, freely homotopic components, if no component is null-homotopic.
-/

open Skein
open scoped Manifold ContDiff

namespace Homfly.FramedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M) {R : Type*} [CommRing R]

/-- A function `g` of loops with values in an algebra, invariant under homotopy and equal to `δ` on
constant loops, gives a linear function of the skein at `(1, 0, δ)`: a link goes to the product of
the values of `g` on its components. -/
theorem exists_coreLoop_functional {P : Type*} [CommRing P] [Algebra R P] (δ : R)
    (g : C(Circle, M) → P) (hg : ∀ κ κ' : C(Circle, M), κ.Homotopic κ' → g κ = g κ')
    (hδ : ∀ p, g (ContinuousMap.const Circle p) = algebraMap R P δ) :
    ∃ Φ : FramedSkein o 1 0 δ →ₗ[R] P, ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
      Φ (mk o 1 0 δ b hb) = ∏ i, g (hb.coreLoop i) := by
  let f : OrientedLinkClass I M → P := Quotient.lift
    (fun L : OrientedFramedLink I M => ∏ i, g (L.2.2.coreLoop i)) fun L L' h => by
    induction h with
    | rel L L' h =>
      obtain ⟨G, σ, e, hG, hGb, -, h0, h1⟩ := h
      refine Fintype.prod_equiv σ _ _ fun i => hg _ _ ?_
      have hh := IsBandFamily.coreLoop_homotopic_of_family (fun i => (hG i).continuous) hGb i
      have e0 : (hGb 0 (by simp)).coreLoop i = L.2.2.coreLoop i :=
        L.2.2.eq_coreLoop i fun s => by rw [IsBandFamily.coreLoop_exp, h0]
      have e1 : (hGb 1 (by simp)).coreLoop i = L'.2.2.coreLoop (σ i) :=
        L'.2.2.eq_coreLoop _ fun s => by rw [IsBandFamily.coreLoop_exp, h1, mul_zero]
      rwa [e0, e1] at hh
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine ⟨lift f (fun n m bp bm bz hp hm hbz h => ?_) (fun n b k c hb hc h => ?_)
    (fun n b φ hb hb' hφ _ => ?_), fun n b hb => lift_mk f _ _ _ b hb⟩
  · rw [zero_smul]
    exact sub_eq_zero.2 (Finset.prod_congr rfl fun i _ => hg _ _ (h.homotopic_coreLoop hp hm i))
  · rw [one_smul]
    exact Finset.prod_congr rfl fun i _ => hg _ _ (h.homotopic_coreLoop hb hc i)
  · show ∏ i, g (hb'.coreLoop i) = δ • ∏ i, g (hb.coreLoop i)
    rw [Fin.prod_univ_add, Fin.prod_univ_one, Algebra.smul_def, mul_comm,
      hg _ _ (homotopic_coreLoop_circleBand hφ.1.continuous hb' 0), hδ]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => congrArg g ?_)
    exact hb.eq_coreLoop i fun s => by rw [IsBandFamily.coreLoop_exp, Fin.append_left]

/-- A class of links in the skein at `(1, 0, δ)` determines the free homotopy classes of the
components, where none of them is null-homotopic. -/
theorem exists_equiv_coreLoop_homotopic [Nontrivial R] {δ : R} {n n' : ℕ}
    {b : Fin n → ℝ × ℝ → M} {hb : IsBandFamily I b} {b' : Fin n' → ℝ × ℝ → M}
    {hb' : IsBandFamily I b'} (h : mk o 1 0 δ b hb = mk o 1 0 δ b' hb')
    (hn : ∀ i p, ¬ (hb.coreLoop i).Homotopic (ContinuousMap.const Circle p))
    (hn' : ∀ i p, ¬ (hb'.coreLoop i).Homotopic (ContinuousMap.const Circle p)) :
    ∃ σ : Fin n ≃ Fin n', ∀ i, (hb.coreLoop i).Homotopic (hb'.coreLoop (σ i)) := by
  classical
  let s : Setoid C(Circle, M) := ⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩
  let g : C(Circle, M) → MvPolynomial (Quotient s) R := fun κ =>
    if ∃ p, κ.Homotopic (ContinuousMap.const Circle p) then MvPolynomial.C δ
    else MvPolynomial.X (Quotient.mk s κ)
  obtain ⟨Φ, hΦ⟩ := exists_coreLoop_functional o δ g (fun κ κ' hκ => by
      have : (∃ p, κ.Homotopic (ContinuousMap.const Circle p)) ↔
          ∃ p, κ'.Homotopic (ContinuousMap.const Circle p) :=
        ⟨fun ⟨p, hp⟩ => ⟨p, hκ.symm.trans hp⟩, fun ⟨p, hp⟩ => ⟨p, hκ.trans hp⟩⟩
      simp only [g, this, show Quotient.mk s κ = Quotient.mk s κ' from Quotient.sound hκ])
    fun p => if_pos ⟨p, .refl _⟩
  let u := fun i => Quotient.mk s (hb.coreLoop i)
  let u' := fun j => Quotient.mk s (hb'.coreLoop j)
  have e : ∑ i, Finsupp.single (u i) 1 = ∑ j, Finsupp.single (u' j) 1 := by
    refine MvPolynomial.monomial_left_injective (R := R) one_ne_zero ?_
    show MvPolynomial.monomial _ 1 = MvPolynomial.monomial _ 1
    rw [MvPolynomial.monomial_sum_one, MvPolynomial.monomial_sum_one]
    have h1 := congrArg Φ h
    rwa [hΦ, hΦ, Finset.prod_congr rfl fun i _ => if_neg (not_exists.2 (hn i)),
      Finset.prod_congr rfl fun i _ => if_neg (not_exists.2 (hn' i))] at h1
  have hcard : ∀ q, Fintype.card {i // u i = q} = Fintype.card {j // u' j = q} := fun q => by
    simpa only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, Nat.cast_id,
      ← Fintype.card_subtype] using DFunLike.congr_fun e q
  exact ⟨Equiv.ofFiberEquiv fun q => (Fintype.card_eq.1 (hcard q)).some, fun i =>
    Quotient.exact (Equiv.ofFiberEquiv_map (fun q => (Fintype.card_eq.1 (hcard q)).some) i).symm⟩

end Homfly.FramedSkein
