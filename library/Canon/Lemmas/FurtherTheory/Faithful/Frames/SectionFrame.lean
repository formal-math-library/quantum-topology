/-
Smooth frames of the holomorphic sections for a smooth family of complex structures.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Frames.DbarSystem

/-!
# Smooth frames of holomorphic sections

Let `P` be a closed circle bundle with a connection over a manifold with a symplectic form, and
`J t` a smooth family of complex structures.  Where the dimension of the space of holomorphic
sections of the `k`-th power of the line bundle does not drop, these spaces have a frame that
depends smoothly on the parameter and the point together.

## Main results

* `FurtherTheory.Faithful.IsHamiltonianFrame.exists_sectionFrame`
-/

open Manifold Module Set QuantumRep.SUn Disproofs
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {m n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold (𝓡 n) ∞ P] [T2Space P] [CompactSpace P] {ι : Type*} [Fintype ι] {r : ℝ → P → P}
  {π : P → M} {θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {H : ι → M → ℝ}
  {X Y : ι → M → EuclideanSpace ℝ (Fin m)} {W : ι → Π p : P, TangentSpace (𝓡 n) p}
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {J : T → M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}

/-- **Smooth frames of holomorphic sections.**  Where the dimension of the space `V t` of the
holomorphic sections of the `k`-th power for the complex structures `J t` does not drop, these
spaces have a smooth frame. -/
theorem IsHamiltonianFrame.exists_sectionFrame (hF : IsHamiltonianFrame π θ Ω H X Y W)
    (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hn : n = m + 1)
    (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0)
    (hΩ : ∀ i j, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => Ω x (Y i x) (Y j x))
    (hJl : ∀ t x, IsLinearMap ℝ (J t x))
    (hJ : ∀ i j, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞
      fun q : T × M => rawDeriv (𝓡 m) 𝓘(ℝ) (H j) q.2 (J q.1 q.2 (Y i q.2)))
    {k : ℕ} {V : T → Submodule ℂ (P → ℂ)} (hV : ∀ t s, s ∈ V t ↔ ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s ∧
      ∀ p, IsComplexLinearOver (rawDeriv (𝓡 n) (𝓡 m) π p) (J t (π p)) (covDeriv (𝓡 n) θ k s p))
    {t₀ : T} (hdim : ∀ᶠ t in 𝓝 t₀, finrank ℂ (V t₀) ≤ finrank ℂ (V t)) :
    ∃ O, IsOpen O ∧ t₀ ∈ O ∧ ∃ (N : ℕ) (e : Fin N → T → P → ℂ),
      (∀ i, ContMDiffOn (𝓘(ℝ, T).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ (fun q : T × P => e i q.1 q.2)
        (O ×ˢ univ)) ∧
      ∀ t ∈ O, LinearIndependent ℂ (fun i => e i t) ∧
        Submodule.span ℂ (range fun i => e i t) = V t := by
  obtain ⟨R, hRs, hR⟩ := hF.exists_verticalField hc hn
  let Λ := contMDiffSections (𝓡 n) ℂ ℂ (Bundle.Trivial P ℂ)
  let U : Option ι → Π p : P, TangentSpace (𝓡 n) p := fun a p => a.elim (R p) fun j => W j p
  have hU : ∀ a, ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun p => (⟨p, U a p⟩ : TangentBundle (𝓡 n) P)
    | none => hRs
    | some j => hF.contMDiff_lift j
  let const : ℂ → Λ := fun a => ⟨fun _ => a, mem_contMDiffSections_trivial_iff.2 contMDiff_const⟩
  have hcoeff : ∀ i j, ContMDiff (𝓘(ℝ, T).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞
      fun q : T × P => dbarCoeff Ω Y (J q.1) i j (π q.2) := fun i j =>
    (hF.contMDiff_dbarCoeff hΩ hJ i j).comp
      (contMDiff_fst.prodMk (hc.contMDiff_proj.comp contMDiff_snd))
  let coeff : ι → T → ι → Λ := fun i t j => ⟨fun p => dbarCoeff Ω Y (J t) i j (π p),
    mem_contMDiffSections_trivial_iff.2 ((hcoeff i j).comp (contMDiff_const.prodMk contMDiff_id))⟩
  let c : Option ι → Option ι → T → Λ := fun o a t =>
    o.elim (a.elim (const 1) fun _ => 0) fun i => a.elim 0 fun j => coeff i t j
  let b : Option ι → Λ := fun o => o.elim (const (k * Complex.I)) fun _ => 0
  let D : Option ι → T → Λ →ₗ[ℂ] Λ := fun o t => fieldSum hU (fun a => c o a t) (b o)
  have hconst : ∀ s : Λ, IsSmoothFamily (M := P) (W := ℂ) n univ fun _ : T => s.1 := fun s =>
    ((mem_contMDiffSections_trivial_iff.1 s.2).comp contMDiff_snd).contMDiffOn
  have hD : ∀ o, IsSmoothOperatorFamily 1 univ (D o) := fun o =>
    isSmoothOperatorFamily_fieldSum hU (c := c o) (b := fun _ => b o) (fun a => by
      rcases o with _ | i
      · exact hconst _
      · rcases a with _ | j
        · exact hconst _
        · exact (hcoeff i j).contMDiffOn) (hconst _)
  have hzero : ∀ (κ : Finset ι) (f : ι → ℂ) (p : P), ∑ j ∈ κ, ((0 : Λ).1 p : ℂ) * f j = 0 :=
    fun κ f p => Finset.sum_eq_zero fun j _ => zero_mul (f j)
  have hnone : ∀ t s p, (D none t s).1 p = covDeriv (𝓡 n) θ k s.1 p (R p) := fun t s p => by
    refine (fieldSum_apply hU _ _ s p).trans ?_
    rw [Fintype.sum_option]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (one_mul _) (hzero _ _ p)) rfl).trans ?_
    have h1 : covDeriv (𝓡 n) θ k s.1 p (R p) = fieldDeriv R (s.1 : P → ℂ) p +
      ((k * θ p (R p) : ℝ) : ℂ) * Complex.I * s.1 p := rfl
    rw [h1, show θ p (R p) = 1 from (hR p).2, mul_one, add_zero, Complex.ofReal_natCast]
    rfl
  have hsome : ∀ i t s p, (D (some i) t s).1 p =
      ∑ j, dbarCoeff Ω Y (J t) i j (π p) * fieldDeriv (W j) (s.1 : P → ℂ) p := fun i t s p => by
    refine (fieldSum_apply hU _ _ s p).trans ?_
    rw [Fintype.sum_option]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (zero_mul _) rfl) (zero_mul _)).trans ?_
    rw [zero_add, add_zero]
    rfl
  let A : Λ →ₗ[ℂ] (P → ℂ) := Λ.subtype
  have hA : Function.Injective A := Subtype.val_injective
  have hmem : ∀ t s, s ∈ (⨅ o, LinearMap.ker (D o t)) ↔ A s ∈ V t := fun t s => by
    have hiff := fun p => hF.isComplexLinearOver_iff hc hn hnd (hJl t) (hR p).1 (hR p).2 k (A s)
    rw [hV, Submodule.mem_iInf]
    refine ⟨fun h => ⟨mem_contMDiffSections_trivial_iff.1 s.2, fun p => ?_⟩, fun h o =>
      Subtype.ext (funext fun p => ?_)⟩
    · have h0 : ∀ o, (D o t s).1 p = 0 := fun o => congrFun (congrArg Subtype.val (h o)) p
      exact (hiff p).2 ⟨(hnone t s p).symm.trans (h0 none), fun i =>
        (hsome i t s p).symm.trans (h0 (some i))⟩
    · have h1 := (hiff p).1 (h.2 p)
      rcases o with _ | i
      · exact (hnone t s p).trans h1.1
      · exact (hsome i t s p).trans (h1.2 i)
  have hker : ∀ t, (⨅ o, LinearMap.ker (D o t)).map A = V t := fun t => by
    ext s
    refine ⟨?_, fun hs => ⟨⟨s, mem_contMDiffSections_trivial_iff.2 ((hV t s).1 hs).1⟩,
      (hmem t _).2 hs, rfl⟩⟩
    rintro ⟨s, hs, rfl⟩
    exact (hmem t s).1 hs
  obtain ⟨O, -, hO, ht₀, N, e, he, hfr⟩ := exists_jointKernelFrame isOpen_univ hD
    (fun o t _ => isPrincipalSymbol_fieldSum hU _ _) (fun t _ p ξ hξ => by
      by_contra! h0
      have h1 : ∀ o, ∑ a, ((c o a t).1 p : ℂ) * (ξ (U a p) : ℂ) = 0 := fun o =>
        (mul_one _).symm.trans (h0 o)
      refine hξ (hF.eq_zero_of_sum_dbarCoeff hc hn hnd (J t) (hR p).1 (hR p).2 (ξ := ξ) ?_
        fun i => ?_)
      · have h2 := h1 none
        rw [Fintype.sum_option] at h2
        have h3 : (1 : ℂ) * (ξ (R p) : ℂ) + 0 = 0 :=
          (congrArg₂ (· + ·) rfl (hzero _ _ p)).symm.trans h2
        rw [one_mul, add_zero] at h3
        exact Complex.ofReal_eq_zero.1 h3
      · have h2 := h1 (some i)
        rw [Fintype.sum_option] at h2
        exact ((zero_add _).symm.trans (congrArg₂ (· + ·) (zero_mul _).symm rfl)).trans h2)
      (mem_univ t₀) (by
        filter_upwards [hdim] with t ht
        rwa [← hker, ← hker, LinearEquiv.finrank_eq (Submodule.equivMapOfInjective A hA _).symm,
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective A hA _).symm] at ht)
  refine ⟨O, hO, ht₀, N, fun i t => A (e i t), he, fun t ht => ⟨(hfr t ht).1.map' A
    (LinearMap.ker_eq_bot.2 hA), ?_⟩⟩
  rw [← hker, ← (hfr t ht).2, Submodule.map_span, ← range_comp]
  rfl

end FurtherTheory.Faithful

end
