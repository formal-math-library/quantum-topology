/-
The vanishing argument for the skein lasagna module of the product of two spheres.
-/
import Canon.Lasagna.SkeinModule
import Canon.Lemmas.Lasagna.SphereSquare.NormalForm

/-!
# Vanishing from normal fillings, dotted spheres, cutting and a support bound

If every filling has the class of a normal one, a normal filling can be given two more discs
through `{north} × S²` without changing its class up to a factor, a normal filling is a label on
its end link of bidegree raised by the number of discs, and the labels on end links vanish above
a bound that depends on the number of meridians only, then the module is zero.

## Main results

* `Lasagna.SphereSquare.subsingleton_skeinModule_of_normal`: the argument.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna.SphereSquare

variable {k : Type} [Field k] {A : Theory.{0} k 2}

/-- A filling with one ball, with a label in a zero module, has class zero. -/
theorem mk_eq_zero_of_subsingleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
    {bd : OrientedFramedLink I W} {K : SphereLink} (F : Filling o bd fun _ : Fin 1 => K)
    {d : ℤ × ℤ} (v : A.space K d) (h : Subsingleton (A.space K d)) :
    SkeinModule.mk (A := A) ⟨1, fun _ => K, F, fun _ => d, fun _ => v⟩ = 0 := by
  have hv : (fun _ : Fin 1 => v) = Function.update (fun _ : Fin 1 => v) 0
      ((0 : k) • v + (0 : k) • v) := by
    funext i
    exact Subsingleton.elim _ _
  rw [hv]
  have hmem := Submodule.subset_span (R := k)
    (show (Finsupp.single (⟨1, fun _ => K, F, fun _ => d,
        Function.update (fun _ : Fin 1 => v) 0 ((0 : k) • v + (0 : k) • v)⟩ :
          LabelledFilling A o bd) (1 : k) -
        (Finsupp.single ⟨1, fun _ => K, F, fun _ => d,
            Function.update (fun _ : Fin 1 => v) 0 v⟩ (0 : k) +
          Finsupp.single ⟨1, fun _ => K, F, fun _ => d,
            Function.update (fun _ : Fin 1 => v) 0 v⟩ (0 : k))) ∈
      linearityRelators A o bd ∪ isotopyRelators A o bd ∪ evaluationRelators A o bd from
    Or.inl (Or.inl ⟨1, fun _ => K, F, fun _ => d, fun _ => v, 0, 0, 0, v, v, rfl⟩))
  simp only [Finsupp.single_zero, add_zero, sub_zero] at hmem
  exact (Submodule.Quotient.mk_eq_zero _).2 hmem

/-- **The vanishing argument.**  The four hypotheses are: general position, dotted spheres,
cutting, and the bound on the homology of end links. -/
theorem subsingleton_skeinModule_of_normal
    (position : ∀ F : LabelledFilling A productOrientation
        (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      ∃ (k₁ k₂ : ℕ) (D : EndData k₁ k₂) (F' : LabelledFilling A productOrientation _),
        D.IsNormalFilling F'.filling ∧ F'.degree = F.degree ∧
          SkeinModule.mk F' = SkeinModule.mk F)
    (dots : ∀ (k₁ k₂ : ℕ) (D : EndData k₁ k₂) (F : LabelledFilling A productOrientation
        (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))),
      D.IsNormalFilling F.filling →
      ∃ (D' : EndData (k₁ + 2) k₂) (F' : LabelledFilling A productOrientation _) (c : k),
        c ≠ 0 ∧ D'.IsNormalFilling F'.filling ∧ F'.degree = F.degree ∧
          SkeinModule.mk F' = c • SkeinModule.mk F)
    (cut : ∀ (k₁ k₂ : ℕ) (D : EndData k₁ k₂) (F : LabelledFilling A productOrientation
        (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))),
      D.IsNormalFilling F.filling →
      ∃ (D' : EndData k₁ k₂) (K : SphereLink)
        (G : Filling productOrientation (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
          fun _ : Fin 1 => K)
        (v : A.space K (F.degree + (0, ((k₁ + k₂ : ℕ) : ℤ)))),
        D'.IsEndLink K ∧
          SkeinModule.mk ⟨1, fun _ => K, G, fun _ => F.degree + (0, ((k₁ + k₂ : ℕ) : ℤ)),
            fun _ => v⟩ = SkeinModule.mk F)
    (bound : ∃ C : ℕ → ℤ, ∀ (k₁ k₂ : ℕ) (D : EndData k₁ k₂) (K : SphereLink), 1 ≤ k₁ →
      D.IsEndLink K → ∀ p : ℤ × ℤ, C k₂ < p.1 + p.2 → Subsingleton (A.space K p)) :
    Subsingleton (SkeinModule A productOrientation (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) := by
  obtain ⟨C, hC⟩ := bound
  have hmk : ∀ F : LabelledFilling A productOrientation
      (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      SkeinModule.mk F = 0 := by
    intro F
    obtain ⟨k₁, k₂, D, F₀, hn, hdeg, hmk⟩ := position F
    have more : ∀ n : ℕ, ∃ (D' : EndData (k₁ + 2 * n) k₂)
        (F' : LabelledFilling A productOrientation _) (c : k), c ≠ 0 ∧
        D'.IsNormalFilling F'.filling ∧ F'.degree = F₀.degree ∧
          SkeinModule.mk F' = c • SkeinModule.mk F₀ := by
      intro n
      induction n with
      | zero => exact ⟨D, F₀, 1, one_ne_zero, hn, rfl, (one_smul k _).symm⟩
      | succ n ih =>
        obtain ⟨D', F', c, hc, hn', hd', he'⟩ := ih
        obtain ⟨D'', F'', c', hc', hn'', hd'', he''⟩ := dots _ _ D' F' hn'
        exact ⟨D'', F'', c' * c, mul_ne_zero hc' hc, hn'', hd''.trans hd', by
          rw [he'', he', smul_smul]⟩
    set s := F₀.degree.1 + F₀.degree.2
    obtain ⟨D', F', c, hc, hn', hd', he'⟩ := more ((C k₂ - s).toNat + 1)
    obtain ⟨D'', K, G, v, hK, hG⟩ := cut _ _ D' F' hn'
    have hz : Subsingleton (A.space K (F'.degree + (0, ((k₁ + 2 * ((C k₂ - s).toNat + 1) + k₂ :
        ℕ) : ℤ)))) := by
      refine hC _ _ D'' K (by omega) hK _ ?_
      simp only [Prod.fst_add, Prod.snd_add, hd', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]
      have := Int.self_le_toNat (C k₂ - s)
      omega
    have h0 : c • SkeinModule.mk F₀ = 0 := by
      rw [← he', ← hG]
      exact mk_eq_zero_of_subsingleton G v hz
    rw [← hmk, (smul_eq_zero.1 h0).resolve_left hc]
  refine ⟨fun x y => ?_⟩
  have hz : ∀ x : SkeinModule A productOrientation (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      x = 0 := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      induction z using Finsupp.induction_linear with
      | zero => rfl
      | add a b ha hb =>
        rw [Submodule.Quotient.mk_add]
        exact (congrArg₂ (· + ·) ha hb).trans (add_zero _)
      | single F r =>
        rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
        exact (congrArg (r • ·) (hmk F)).trans (smul_zero r)
  rw [hz x, hz y]

end Lasagna.SphereSquare

end
