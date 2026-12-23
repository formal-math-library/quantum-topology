/-
The pairing of a propagator with a form at one pair of points.
-/
import Canon.Gauge.AdjointForm
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# The pairing of a propagator with a form at one pair of points

`Gauge.kernelPairing` antisymmetrises `L ∧ ψ` over the vectors `(0, w j)` and `(v i, 0)`.  When
`ψ` is a wedge of coordinates of a basis `w` times a vector of the Lie algebra only one partition
of these vectors contributes, so the pairing reads one coefficient of `L`; all three bidegrees of
`L` are reached, hence the pairings at a pair of points determine `L` there.

## Main results

* `Gauge.sum_perm_blocks`: an antisymmetrised product in which only one partition contributes.
* `Gauge.eq_of_kernelPairing_eq`: the pairings determine the kernel at a pair of points.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Gauge

/-- If `g` kills every choice of arguments that meets the first block, the antisymmetrised
product of `f` and `g` is a multiple of the product on the two blocks. -/
theorem sum_perm_blocks {n m : ℕ} {V : Type*} (f : (Fin n → V) → ℝ) (g : (Fin m → V) → ℝ)
    (hf : ∀ a (e : Equiv.Perm (Fin n)), f (a ∘ e) = ((Equiv.Perm.sign e : ℤ) : ℝ) * f a)
    (hg : ∀ a (e : Equiv.Perm (Fin m)), g (a ∘ e) = ((Equiv.Perm.sign e : ℤ) : ℝ) * g a)
    (u : Fin (n + m) → V)
    (hvan : ∀ i : Fin m → Fin (n + m), (∃ j, (i j : ℕ) < n) → g (u ∘ i) = 0) :
    ∑ σ : Equiv.Perm (Fin (n + m)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (f (u ∘ σ ∘ Fin.castAdd m) * g (u ∘ σ ∘ Fin.natAdd n)) =
      (n.factorial * m.factorial : ℝ) * (f (u ∘ Fin.castAdd m) * g (u ∘ Fin.natAdd n)) := by
  set Φ : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) → Equiv.Perm (Fin (n + m)) :=
    fun e => finSumFinEquiv.permCongr (Equiv.Perm.sumCongrHom (Fin n) (Fin m) e) with hΦ
  have hinj : Function.Injective Φ :=
    finSumFinEquiv.permCongr.injective.comp Equiv.Perm.sumCongrHom_injective
  have hcast : ∀ e, Φ e ∘ Fin.castAdd m = Fin.castAdd m ∘ e.1 := fun e => by
    funext i
    simp [hΦ, Equiv.permCongr_apply, ← finSumFinEquiv_apply_left]
  have hnat : ∀ e, Φ e ∘ Fin.natAdd n = Fin.natAdd n ∘ e.2 := fun e => by
    funext i
    simp [hΦ, Equiv.permCongr_apply, ← finSumFinEquiv_apply_right]
  have hsum := Fintype.sum_of_injective Φ hinj
    (fun _ => f (u ∘ Fin.castAdd m) * g (u ∘ Fin.natAdd n))
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (f (u ∘ σ ∘ Fin.castAdd m) * g (u ∘ σ ∘ Fin.natAdd n))) ?_ ?_
  · rw [← hsum]
    simp [Fintype.card_perm]
  · intro σ hσ
    have hmeet : ∃ j, ((σ ∘ Fin.natAdd n) j : ℕ) < n := by
      by_contra hc
      push Not at hc
      apply hσ
      have hmaps : Set.MapsTo (finSumFinEquiv.symm.permCongr σ) (Set.range Sum.inl)
          (Set.range Sum.inl) := by
        rw [Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr]
        rintro _ ⟨j, rfl⟩
        have hj : n ≤ (σ (Fin.natAdd n j) : ℕ) := hc j
        refine ⟨⟨(σ (Fin.natAdd n j) : ℕ) - n, by have := (σ (Fin.natAdd n j)).2; omega⟩, ?_⟩
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, finSumFinEquiv_apply_right,
          eq_comm (a := Sum.inr _), Equiv.symm_apply_eq]
        ext
        simp
        omega
      obtain ⟨e, he⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
      exact ⟨e, by simp only [hΦ]; rw [he]; ext i; simp [Equiv.permCongr_apply]⟩
    rw [hvan _ hmeet, mul_zero, mul_zero]
  · intro e
    have hs : Equiv.Perm.sign (Φ e) = Equiv.Perm.sign e.1 * Equiv.Perm.sign e.2 := by
      simp [hΦ]
    rw [show u ∘ Φ e ∘ Fin.castAdd m = (u ∘ Fin.castAdd m) ∘ e.1 by rw [hcast e]; rfl,
      show u ∘ Φ e ∘ Fin.natAdd n = (u ∘ Fin.natAdd n) ∘ e.2 by rw [hnat e]; rfl,
      hf, hg, hs]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e.1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign e.2) with h2 | h2 <;> simp [h1, h2]

/-- The wedge of finitely many functionals. -/
def coordWedge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    (c : Fin m → V →L[ℝ] ℝ) : V [⋀^Fin m]→L[ℝ] ℝ where
  toContinuousMultilinearMap :=
    { toMultilinearMap := ((Matrix.detRowAlternating (n := Fin m) (R := ℝ)).compLinearMap
        (LinearMap.pi fun j => (c j).toLinearMap)).toMultilinearMap
      cont := by
        refine Continuous.matrix_det (A := fun a : Fin m → V => Matrix.of fun i j => c j (a i)) ?_
        exact continuous_pi fun i => continuous_pi fun j => (c j).continuous.comp (continuous_apply i) }
  map_eq_zero_of_eq' := ((Matrix.detRowAlternating (n := Fin m) (R := ℝ)).compLinearMap
    (LinearMap.pi fun j => (c j).toLinearMap)).map_eq_zero_of_eq'

theorem coordWedge_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    (c : Fin m → V →L[ℝ] ℝ) (a : Fin m → V) :
    coordWedge c a = Matrix.det (Matrix.of fun i j => c j (a i)) :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [Group G] {M : Type*} [TopologicalSpace M]
  {P : PrincipalBundle G M}

/-- The constant coefficient `ζ` times a scalar form. -/
def scalarTimes {k : ℕ} (wf : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) (ζ : E) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight ζ).compContinuousAlternatingMap wf

theorem scalarTimes_apply {k : ℕ} (wf : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) (ζ : E)
    (a : Fin k → EuclideanSpace ℝ (Fin 3)) : scalarTimes wf ζ a = wf a • ζ :=
  rfl

variable
  {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- The pairing with a wedge of coordinates of the basis `b` times `ζ` reads one coefficient. -/
theorem kernelPairing_coordWedge (b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {k : ℕ}
    (h : 2 + (k + 1) = 3 + k) (τ : Equiv.Perm (Fin (2 + (k + 1)))) (d : Fin (k + 1) → Fin 3)
    (hd : ∀ j, Fin.cast h (τ (Fin.natAdd 2 j)) = Fin.castAdd k (d j))
    (p q : P.E) (ξ ζ : E) (v : Fin k → EuclideanSpace ℝ (Fin 3))
    (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E)
    (hψ : ψ q = scalarTimes (coordWedge fun j =>
      LinearMap.toContinuousLinearMap (b.coord (d j))) ζ) :
    kernelPairing L ψ p q ξ v b = ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      L p q (fun i => Fin.append (fun j => (0, b j)) (fun j => (v j, 0))
        (Fin.cast h (τ (Fin.castAdd (k + 1) i)))) ξ ζ := by
  set u : Fin (2 + (k + 1)) → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    fun i => Fin.append (fun j => (0, b j)) (fun j => (v j, 0)) (Fin.cast h i) with hu
  set wf := coordWedge fun j : Fin (k + 1) => LinearMap.toContinuousLinearMap (b.coord (d j))
  have hcoord : ∀ i j, b.coord (d j) (u (τ i)).2 =
      if i = Fin.natAdd 2 j then (1 : ℝ) else 0 := by
    intro i j
    by_cases hi : i = Fin.natAdd 2 j
    · subst hi
      simp [hu, hd]
    rw [if_neg hi]
    induction hc : Fin.cast h (τ i) using Fin.addCases with
    | left e =>
      have hne : d j ≠ e := fun hde => hi (τ.injective (Fin.cast_injective h
        (by rw [hd, hc, hde])))
      simp [hu, hc, hne.symm]
    | right e => simp [hu, hc]
  have hL : ∀ (a : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (e : Equiv.Perm (Fin 2)), L p q (a ∘ e) ξ ζ = ((Equiv.Perm.sign e : ℤ) : ℝ) * L p q a ξ ζ := by
    intro a e
    have he := (((ContinuousLinearMap.apply ℝ ℝ ζ).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ)
      ξ)).compContinuousAlternatingMap (L p q)).toAlternatingMap.map_perm a e
    simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at he
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h1 | h1 <;> rw [h1] at he ⊢ <;> simpa using he
  have hwf : ∀ (a : Fin (k + 1) → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (e : Equiv.Perm (Fin (k + 1))), wf (Prod.snd ∘ (a ∘ e)) =
        ((Equiv.Perm.sign e : ℤ) : ℝ) * wf (Prod.snd ∘ a) := by
    intro a e
    have he := wf.toAlternatingMap.map_perm (Prod.snd ∘ a) e
    rw [ContinuousAlternatingMap.coe_toAlternatingMap] at he
    rw [← Function.comp_assoc]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h1 | h1 <;> rw [h1] at he ⊢ <;> simp [he]
  have hvan : ∀ i : Fin (k + 1) → Fin (2 + (k + 1)), (∃ j, (i j : ℕ) < 2) →
      wf (Prod.snd ∘ ((u ∘ τ) ∘ i)) = 0 := by
    rintro i ⟨j, hj⟩
    rw [coordWedge_apply]
    refine Matrix.det_eq_zero_of_row_eq_zero j fun l => ?_
    refine (hcoord (i j) l).trans (if_neg fun hl => ?_)
    rw [hl] at hj
    simp at hj
    omega
  have hone : wf (Prod.snd ∘ ((u ∘ τ) ∘ Fin.natAdd 2)) = 1 := by
    rw [coordWedge_apply]
    convert Matrix.det_one (n := Fin (k + 1)) (R := ℝ) using 2
    ext i j
    refine (hcoord _ j).trans ?_
    simp [Matrix.one_apply]
  have hblock := sum_perm_blocks (fun a => L p q a ξ ζ) (fun a => wf (Prod.snd ∘ a)) hL hwf (u ∘ τ) hvan
  have hterm : ∀ σ : Equiv.Perm (Fin (2 + (k + 1))),
      L p q ![u (σ (Fin.castAdd (k + 1) 0)), u (σ (Fin.castAdd (k + 1) 1))] ξ
          (ψ q fun j => (u (σ (Fin.natAdd 2 j))).2) =
        L p q (u ∘ σ ∘ Fin.castAdd (k + 1)) ξ ζ * wf (Prod.snd ∘ (u ∘ σ ∘ Fin.natAdd 2)) := by
    intro σ
    rw [show ![u (σ (Fin.castAdd (k + 1) 0)), u (σ (Fin.castAdd (k + 1) 1))] =
      u ∘ σ ∘ Fin.castAdd (k + 1) by funext i; fin_cases i <;> rfl, hψ, scalarTimes_apply,
      map_smul, smul_eq_mul, mul_comm]
    rfl
  calc kernelPairing L ψ p q ξ v b
      = ((2 * (k + 1).factorial : ℕ) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 + (k + 1))),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (L p q (u ∘ σ ∘ Fin.castAdd (k + 1)) ξ ζ *
            wf (Prod.snd ∘ (u ∘ σ ∘ Fin.natAdd 2))) := by
        refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
        exact congrArg (((Equiv.Perm.sign σ : ℤ) : ℝ) * ·) (hterm σ)
    _ = ((2 * (k + 1).factorial : ℕ) : ℝ)⁻¹ * (((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ((2 * (k + 1).factorial : ℝ) * (L p q ((u ∘ τ) ∘ Fin.castAdd (k + 1)) ξ ζ * 1))) := by
        refine congrArg _ ?_
        rw [← hone, ← Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => rfl),
          show (2 * (k + 1).factorial : ℝ) = ((2 : ℕ).factorial * (k + 1).factorial : ℝ) by
            norm_num, ← hblock, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.coe_mul,
          mul_assoc]
        rfl
    _ = _ := by
        rw [Nat.cast_mul]
        field_simp
        rfl

/-- **The pairings determine the kernel at a pair of points**: two kernels whose pairings with
all forms agree at `p` and `q` on the frame of one basis are equal there. -/
theorem eq_of_kernelPairing_eq (b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {p q : P.E}
    (h : ∀ (k : ℕ) (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) (ξ : E)
      (v : Fin k → EuclideanSpace ℝ (Fin 3)),
      kernelPairing L ψ p q ξ v b = kernelPairing L' ψ p q ξ v b) :
    L p q = L' p q := by
  have key : ∀ (k : ℕ) (hk : 2 + (k + 1) = 3 + k) (τ : Equiv.Perm (Fin (2 + (k + 1))))
      (d : Fin (k + 1) → Fin 3)
      (_ : ∀ j, Fin.cast hk (τ (Fin.natAdd 2 j)) = Fin.castAdd k (d j))
      (v : Fin k → EuclideanSpace ℝ (Fin 3)),
      L p q (fun i => Fin.append (fun j => (0, b j)) (fun j => (v j, 0))
          (Fin.cast hk (τ (Fin.castAdd (k + 1) i)))) =
        L' p q (fun i => Fin.append (fun j => (0, b j)) (fun j => (v j, 0))
          (Fin.cast hk (τ (Fin.castAdd (k + 1) i)))) := by
    intro k hk τ d hd v
    refine ContinuousLinearMap.ext fun ξ => ContinuousLinearMap.ext fun ζ => ?_
    have := h k (fun _ => scalarTimes (coordWedge fun j =>
      LinearMap.toContinuousLinearMap (b.coord (d j))) ζ) ξ v
    rw [kernelPairing_coordWedge b hk τ d hd p q ξ ζ v _ rfl,
      kernelPairing_coordWedge b hk τ d hd p q ξ ζ v _ rfl] at this
    refine mul_left_cancel₀ ?_ this
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;> simp [h1]
  have second : ∀ a c : Fin 3, a ≠ c →
      L p q ![(0, b a), (0, b c)] = L' p q ![(0, b a), (0, b c)] := by
    intro a c hac
    obtain ⟨τ, ha, hc⟩ : ∃ τ : Equiv.Perm (Fin 3), τ 0 = a ∧ τ 1 = c := by
      revert a c; decide
    convert key 0 rfl τ (fun _ => τ 2) (fun j => by fin_cases j; rfl) Fin.elim0 using 2 <;>
      · funext i
        fin_cases i <;>
          simp [Fin.append, Fin.addCases, Fin.castLT, ← ha, ← hc]
  have mixed : ∀ (x : EuclideanSpace ℝ (Fin 3)) (c : Fin 3),
      L p q ![(x, 0), (0, b c)] = L' p q ![(x, 0), (0, b c)] := by
    intro x c
    obtain ⟨τ, hv, hc, d, d', h2, h3⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = 3 ∧ τ 1 = c.castSucc ∧
        ∃ d d' : Fin 3, τ 2 = d.castSucc ∧ τ 3 = d'.castSucc := by
      revert c; decide
    convert key 1 rfl τ ![d, d'] (fun j => by fin_cases j <;> [exact h2; exact h3]) ![x] using 2 <;>
      · funext i
        fin_cases i <;> simp [Fin.append, Fin.addCases, hv, hc]
  have first : ∀ x y : EuclideanSpace ℝ (Fin 3),
      L p q ![(x, 0), (y, 0)] = L' p q ![(x, 0), (y, 0)] := by
    intro x y
    convert key 2 rfl (Equiv.addRight (3 : Fin 5)) id (by decide) ![x, y] using 2 <;>
      · funext i
        fin_cases i <;> rfl
  refine ContinuousAlternatingMap.toAlternatingMap_injective ((b.prod b).ext_alternating fun a ha => ?_)
  show L p q (fun i => b.prod b (a i)) = L' p q (fun i => b.prod b (a i))
  have hswap : ∀ (D : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) (x y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
      D ![x, y] = -D ![y, x] := by
    intro D x y
    refine ContinuousLinearMap.ext fun ξ => ContinuousLinearMap.ext fun ζ => ?_
    have := (((ContinuousLinearMap.apply ℝ ℝ ζ).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ)
      ξ)).compContinuousAlternatingMap D).toAlternatingMap.map_swap ![y, x]
      (show (0 : Fin 2) ≠ 1 by decide)
    simpa [show ![y, x] ∘ Equiv.swap (0 : Fin 2) 1 = ![x, y] by funext i; fin_cases i <;> rfl]
      using this
  rw [show (fun i => b.prod b (a i)) = ![b.prod b (a 0), b.prod b (a 1)] by
    funext i; fin_cases i <;> rfl]
  have hne : a 0 ≠ a 1 := ha.ne (by decide)
  rcases h0 : a 0 with i | i <;> rcases h1 : a 1 with j | j
  · rw [show b.prod b (Sum.inl i) = (b i, 0) by ext <;> simp,
      show b.prod b (Sum.inl j) = (b j, 0) by ext <;> simp]
    exact first _ _
  · rw [show b.prod b (Sum.inl i) = (b i, 0) by ext <;> simp,
      show b.prod b (Sum.inr j) = (0, b j) by ext <;> simp]
    exact mixed _ _
  · rw [show b.prod b (Sum.inr i) = (0, b i) by ext <;> simp,
      show b.prod b (Sum.inl j) = (b j, 0) by ext <;> simp, hswap, hswap (L' p q), mixed]
  · rw [show b.prod b (Sum.inr i) = (0, b i) by ext <;> simp,
      show b.prod b (Sum.inr j) = (0, b j) by ext <;> simp]
    exact second i j fun hij => hne (by rw [h0, h1, hij])

end Gauge
