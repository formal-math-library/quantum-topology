/-
Traces of holonomies separate the tangent vectors of the irreducible locus.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Tangent
import Canon.Lemmas.FurtherTheory.Faithful.Locus.TraceDerivation
import Canon.Lemmas.FurtherTheory.Faithful.Locus.WordSpan
import Canon.Lemmas.Supplements.TangentMap.Trace

/-!
# Traces of holonomies as coordinates

The real and imaginary parts of the traces of finitely many holonomies are smooth functions on the
irreducible locus of the moduli space whose differentials have no common zero vector, at any point.

## Main result

* `FurtherTheory.Faithful.exists_traceFunctions`
-/

open FlatConnection Supplements.TangentMap Matrix QuantumRep.SUn
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The word of a list of generators. -/
def listWord (l : List (Fin g × Fin 2)) : FreeGroup (Fin g × Fin 2) :=
  (l.map FreeGroup.of).prod

theorem listWord_append (l l' : List (Fin g × Fin 2)) :
    listWord (l ++ l') = listWord l * listWord l' := by
  simp [listWord]

/-- The values of an irreducible representation at the short words span all matrices. -/
theorem span_holonomy_eq_top (ρ : IrreducibleRep g n d) :
    Submodule.span ℂ (holonomyHom ρ '' (listWord '' {l | l.length ≤ n * n})) = ⊤ := by
  have hirr := isIrreducible_tuple ρ
  refine Eq.trans ?_ (wordSpan_eq_top (a := fun x => (tuple ρ x).1) hirr.1 hirr.2)
  rw [wordSpan, Set.image_image]
  congr 1
  refine Set.image_congr fun l _ => ?_
  rw [listWord, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ => (values_tuple ρ x).symm

/-- **A tangent cocycle that no trace sees is a coboundary.** -/
theorem isCoboundary_of_trace {ρ : IrreducibleRep g n d} {c : ρ.tangentCocycles}
    (hc : ∀ l : List (Fin g × Fin 2), l.length ≤ 3 * (n * n) →
      (c.1 (listWord l) * ρ.holonomy (listWord l)).trace = 0) : IsCoboundary c := by
  have hu : ∀ w, star (ρ.holonomy w) * ρ.holonomy w = 1 := fun w =>
    mul_eq_one_comm.1 (ρ.holonomy_mul_star w)
  have hn : 0 < n := ρ.2.1
  have hn2 : 1 ≤ n * n := Nat.mul_pos hn hn
  obtain ⟨X, hX⟩ := exists_eq_mul_sub_mul_of_trace (R := holonomyHom ρ)
    (e := fun w => c.1 w * ρ.holonomy w) (fun u v => by
      change c.1 (u * v) * ρ.holonomy (u * v) = c.1 u * ρ.holonomy u * ρ.holonomy v +
        ρ.holonomy u * (c.1 v * ρ.holonomy v)
      rw [c.2.2.1, ρ.holonomy_mul, add_mul, ← mul_assoc, mul_assoc _ (star _), ← mul_assoc (star _),
        hu, one_mul]
      simp only [mul_assoc]) (span_holonomy_eq_top ρ) (by
      rintro _ ⟨l, hl, rfl⟩ _ ⟨l', hl', rfl⟩
      rw [← listWord_append]
      refine hc _ ?_
      rw [Set.mem_ofPred_eq] at hl hl'
      rw [List.length_append]
      omega) (by
      rintro _ ⟨l, hl, rfl⟩ _ ⟨l', hl', rfl⟩ _ ⟨l'', hl'', rfl⟩
      rw [← listWord_append, ← listWord_append]
      refine hc _ ?_
      rw [Set.mem_ofPred_eq] at hl hl' hl''
      rw [List.length_append, List.length_append]
      omega)
  -- the skew-Hermitian part of the matrix, made traceless
  have hX' : ∀ x, c.1 (FreeGroup.of x) =
      X - ρ.holonomy (FreeGroup.of x) * X * star (ρ.holonomy (FreeGroup.of x)) := fun x => by
    have h1 := congrArg (· * star (ρ.holonomy (FreeGroup.of x)))
      (hX (FreeGroup.of x) ⟨[x], hn2, by simp [listWord]⟩)
    change c.1 (FreeGroup.of x) * ρ.holonomy (FreeGroup.of x) * _ =
      (X * ρ.holonomy (FreeGroup.of x) - ρ.holonomy (FreeGroup.of x) * X) * _ at h1
    rwa [mul_assoc, ρ.holonomy_mul_star, mul_one, sub_mul, mul_assoc X, ρ.holonomy_mul_star,
      mul_one] at h1
  obtain ⟨Y, hY⟩ : ∃ Y, (2⁻¹ : ℂ) • (X - star X) = Y := ⟨_, rfl⟩
  have hYs : star Y = -Y := by
    rw [← hY, star_smul, star_sub, star_star, ← smul_neg, neg_sub]
    simp
  have hYc : ∀ x, c.1 (FreeGroup.of x) =
      Y - ρ.holonomy (FreeGroup.of x) * Y * star (ρ.holonomy (FreeGroup.of x)) := fun x => by
    have h1 := (c.2.1 (FreeGroup.of x)).1
    have h2 : c.1 (FreeGroup.of x) = (2⁻¹ : ℂ) • (c.1 (FreeGroup.of x) -
        star (c.1 (FreeGroup.of x))) := by
      rw [h1, sub_neg_eq_add, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [h2, hX', ← hY]
    simp only [star_sub, StarMul.star_mul, star_star, mul_smul_comm, smul_mul_assoc, mul_sub,
      sub_mul, smul_sub, mul_assoc]
    abel
  obtain ⟨μ, hμ⟩ : ∃ μ, Y.trace / n = μ := ⟨_, rfl⟩
  have hμs : star μ = -μ := by
    rw [← hμ, star_div₀, ← trace_conjTranspose, ← star_eq_conjTranspose, hYs, trace_neg, neg_div]
    simp
  have hZ : Y - μ • 1 ∈ skewTraceFree n := ⟨by
    rw [star_sub, hYs, star_smul, star_one, hμs, neg_smul]
    abel, by
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, ← hμ,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), sub_self]⟩
  have hcY : c = coboundary ρ ⟨_, hZ⟩ := tangentCocycles_ext fun x => by
    rw [hYc]
    change _ = Y - μ • 1 - ρ.holonomy _ * (Y - μ • 1) * star (ρ.holonomy _)
    rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, ρ.holonomy_mul_star]
    abel
  exact ⟨_, hZ.1, hZ.2, fun w => by rw [hcY]; rfl⟩

/-- **Finitely many smooth functions separate the tangent vectors** at every point of the
irreducible locus of the moduli space. -/
theorem exists_traceFunctions
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
    [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
    (hg : 0 < g) : ∃ (r : ℕ) (H : Fin r → irreducibleModuli g n d → ℝ),
      (∀ i, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ (H i)) ∧
        ∀ m v, (∀ i, (mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H i) m v : ℝ) = 0) → v = 0 := by
  have : Finite {l : List (Fin g × Fin 2) // l.length ≤ 3 * (n * n)} :=
    (List.finite_length_le (Fin g × Fin 2) (3 * (n * n))).to_subtype
  obtain ⟨r, ⟨φ⟩⟩ := Finite.exists_equiv_fin
    ({l : List (Fin g × Fin 2) // l.length ≤ 3 * (n * n)} × Fin 2)
  choose f hf using fun i : Fin r => exists_apply_trace (g := g) (n := n) (d := d)
    (![Complex.reCLM, Complex.imCLM] (φ.symm i).2) (listWord (φ.symm i).1)
  refine ⟨r, f, fun i => contMDiff_apply_trace hA (hf i), fun m v hv => ?_⟩
  obtain ⟨ρ, rfl⟩ := (isOpenQuotientMap_toModuli (g := g) (n := n) (d := d)).surjective m
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg ρ
  obtain ⟨c, rfl⟩ := hL.surjective v
  obtain ⟨γ, hγ, rfl, hc⟩ := exists_curve ρ c
  have hc' : hγ.velocityCocycle rfl = c := Subtype.ext hc
  refine (hL.eq_zero_iff c).2 (isCoboundary_of_trace fun l hl => ?_)
  have h1 : ∀ j, ![Complex.reCLM, Complex.imCLM] j
      (velocity γ (listWord l) * (γ 0).holonomy (listWord l)).trace = 0 := fun j => by
    have h2 := hv (φ (⟨l, hl⟩, j))
    rw [← hc', ← hL.mfderiv_eq γ hγ rfl] at h2
    have h3 : ∀ q, φ.symm (φ (⟨l, hl⟩, j)) = q → ![Complex.reCLM, Complex.imCLM] q.2
        (velocity γ (listWord q.1) * (γ 0).holonomy (listWord q.1)).trace = 0 := by
      rintro _ rfl
      exact (mfderiv_apply_trace hA hg (hf (φ (⟨l, hl⟩, j))) hγ).symm.trans h2
    exact h3 _ (φ.symm_apply_apply _)
  rw [← hc]
  exact Complex.ext (h1 0) (h1 1)

end FurtherTheory.Faithful
