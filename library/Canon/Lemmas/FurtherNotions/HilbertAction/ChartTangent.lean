/-
The tangent vectors of the charts of flags of ideals at the fixed points.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartCotangent
import Canon.Lemmas.FurtherNotions.HilbertAction.HomCoefficients

/-!
# The tangent vectors of the charts at the fixed points

At the ideal `I` of a diagram the tangent vectors of the Hilbert scheme are the homomorphisms from
`I` to the functions modulo `I`, and those of the nested Hilbert scheme are compatible pairs of such
homomorphisms.

## Main results

* `Supplements.HilbertKTheory.finrank_tangentPart_singleton`: for the Hilbert scheme.
* `Supplements.HilbertKTheory.finrank_tangentPart_pair`: for the nested Hilbert scheme.
-/

noncomputable section

namespace Supplements.HilbertKTheory

open FurtherNotions.HilbertAction Functions

variable {M : Finset (Finset (ℕ × ℕ))} {w : ℤ × ℤ} {d : (B : M) → ℕ × ℕ → B.1 → ℂ}

/-- The homomorphism of a tangent vector. -/
theorem exists_homCoeff_eq (hd : d ∈ tangentPart M w) {μ : YoungDiagram} (hμ : μ.cells ∈ M) :
    ∃ φ, φ ∈ homPart (fixedIdeal μ) (fixedIdeal μ) (-w) ∧
      ∀ m (b : μ.cells), homCoeff μ m b φ = d ⟨μ.cells, hμ⟩ m b := by
  classical
  obtain ⟨h1, h2, h3⟩ := hd
  let c : ℕ × ℕ → ℕ × ℕ → ℂ := fun m b => if h : b ∈ μ.cells then d ⟨μ.cells, hμ⟩ m ⟨b, h⟩ else 0
  have hc : ∀ m (b : μ.cells), c m b = d ⟨μ.cells, hμ⟩ m b := fun m b => dif_pos b.2
  obtain ⟨φ, hφ⟩ := exists_hom c fun m hm e b' hb' => by
    have h := h2 ⟨μ.cells, hμ⟩ ⟨μ.cells, hμ⟩ le_rfl m e ⟨b', hb'⟩
    rw [← hc] at h
    refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [if_neg, zero_mul, zero_add, hc]
    rintro rfl
    exact hm b.2
  have hφ' : ∀ m (b : μ.cells), homCoeff μ m b φ = d ⟨μ.cells, hμ⟩ m b := fun m b => by
    by_cases hm : m ∈ μ
    · rw [homCoeff_of_mem hm]
      exact (h1 ⟨μ.cells, hμ⟩ ⟨m, hm⟩ b).symm
    · rw [homCoeff_apply (cellMonomial_mem.2 hm), hφ, map_sum, Finset.sum_eq_single b]
      · rw [map_smul, cellCoeff_mk, if_pos rfl, hc, smul_eq_mul, mul_one]
      · intro b' _ hb
        rw [map_smul, cellCoeff_mk, if_neg fun h => hb (Subtype.ext h), smul_zero]
      · simp
  refine ⟨φ, mem_homPart_of_homCoeff fun m b hb => ?_, hφ'⟩
  rw [hφ']
  refine h3 _ _ _ fun h => hb ?_
  rw [← h]
  abel

theorem factor_apply {μ : YoungDiagram}
    (φ : fixedIdeal μ →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ)
    (f : fixedIdeal μ) : φ (Submodule.inclusion (fixedIdeal_anti le_rfl) f) =
      Submodule.factor (fixedIdeal_anti le_rfl) (φ f) := by
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (φ f)
  rw [← hg]
  exact hg.symm

/-- **Tangent vectors of the Hilbert scheme**: at the ideal `I` of a diagram they are the
homomorphisms `I → ℂ[x, y] / I`. -/
theorem finrank_tangentPart_singleton (μ : YoungDiagram) (w : ℤ × ℤ) :
    Module.finrank ℂ (tangentPart {μ.cells} w) =
      Module.finrank ℂ (homPart (fixedIdeal μ) (fixedIdeal μ) (-w)) := by
  have hM : ∀ B : ({μ.cells} : Finset (Finset (ℕ × ℕ))),
      B = ⟨μ.cells, Finset.mem_singleton_self _⟩ :=
    fun B => Subtype.ext (Finset.mem_singleton.1 B.2)
  let Ξ : homPart (fixedIdeal μ) (fixedIdeal μ) (-w) →ₗ[ℂ] tangentPart {μ.cells} w :=
    { toFun φ := ⟨fun B m b => homCoeff μ m b φ.1, by
        refine ⟨fun B b b' => ?_, fun B B' h m e b' => ?_, fun B m b h => ?_⟩
        · obtain rfl := hM B
          exact LinearMap.congr_fun (homCoeff_of_mem ((YoungDiagram.mem_cells _).1 b.2) _) φ.1
        · obtain rfl := hM B
          obtain rfl := hM B'
          exact homCoeff_add le_rfl (factor_apply φ.1) m e b'
        · obtain rfl := hM B
          refine homCoeff_eq_zero φ.2 fun hb => h ?_
          rw [hb]
          abel⟩
      map_add' φ ψ := Subtype.ext (funext fun B => funext fun m => funext fun b => map_add _ _ _)
      map_smul' c φ := Subtype.ext <| funext fun B => funext fun m => funext fun b =>
        map_smul _ _ _ }
  have hΞ : Function.Bijective Ξ := by
    refine ⟨fun φ ψ h => Subtype.ext (eq_of_homCoeff fun m b => ?_), fun d => ?_⟩
    · exact congrFun (congrFun (congrFun (congrArg Subtype.val h)
        ⟨μ.cells, Finset.mem_singleton_self _⟩) m) b
    · obtain ⟨φ, hφ, h⟩ := exists_homCoeff_eq d.2 (Finset.mem_singleton_self μ.cells)
      refine ⟨⟨φ, hφ⟩, Subtype.ext (funext fun B => funext fun m => funext fun b => ?_)⟩
      obtain rfl := hM B
      exact h m b
  exact (LinearEquiv.ofBijective Ξ hΞ).finrank_eq.symm

open scoped Classical in
/-- The coefficients of a pair of homomorphisms. -/
def pairCoeff (ν μ : YoungDiagram) (B : Finset (ℕ × ℕ)) (m b : ℕ × ℕ) :
    ((fixedIdeal ν →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal ν) ×
      (fixedIdeal μ →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ)) →ₗ[ℂ] ℂ :=
  if B = ν.cells then homCoeff ν m b ∘ₗ LinearMap.fst ℂ _ _ else
    homCoeff μ m b ∘ₗ LinearMap.snd ℂ _ _

/-- **Tangent vectors of the nested Hilbert scheme**: at a pair of ideals of diagrams they are the
compatible pairs of tangent vectors of the Hilbert schemes. -/
theorem finrank_tangentPart_pair {ν μ : YoungDiagram} (h : ν ≤ μ) (hc : ν.card < μ.card)
    (w : ℤ × ℤ) : Module.finrank ℂ (tangentPart {ν.cells, μ.cells} w) =
      Module.finrank ℂ (nestedPart (fixedIdeal ν) (fixedIdeal μ) (-w)) := by
  classical
  have hν : ν.cells ∈ ({ν.cells, μ.cells} : Finset (Finset (ℕ × ℕ))) := by simp
  have hμ : μ.cells ∈ ({ν.cells, μ.cells} : Finset (Finset (ℕ × ℕ))) := by simp
  have hM : ∀ B : ({ν.cells, μ.cells} : Finset (Finset (ℕ × ℕ))),
      B = ⟨ν.cells, hν⟩ ∨ B = ⟨μ.cells, hμ⟩ := fun B =>
    (Finset.mem_insert.1 B.2).imp Subtype.ext fun h => Subtype.ext (Finset.mem_singleton.1 h)
  have hne : μ.cells ≠ ν.cells := fun e => hc.ne' (congrArg Finset.card e)
  have hFν : ∀ φ m b, pairCoeff ν μ ν.cells m b φ = homCoeff ν m b φ.1 := fun φ m b => by
    rw [pairCoeff, if_pos rfl]
    rfl
  have hFμ : ∀ φ m b, pairCoeff ν μ μ.cells m b φ = homCoeff μ m b φ.2 := fun φ m b => by
    rw [pairCoeff, if_neg hne]
    rfl
  let Ξ : nestedPart (fixedIdeal ν) (fixedIdeal μ) (-w) →ₗ[ℂ] tangentPart {ν.cells, μ.cells} w :=
    { toFun φ := ⟨fun B m b => pairCoeff ν μ B.1 m b φ.1, by
        obtain ⟨h1, h2, h3⟩ := (mem_nestedPart (fixedIdeal_anti h)).1 φ.2
        refine ⟨fun B b b' => ?_, fun B B' hB m e b' => ?_, fun B m b hb => ?_⟩
        · obtain rfl | rfl := hM B
          · exact (hFν _ _ _).trans
              (LinearMap.congr_fun (homCoeff_of_mem ((YoungDiagram.mem_cells _).1 b.2) _) _)
          · exact (hFμ _ _ _).trans
              (LinearMap.congr_fun (homCoeff_of_mem ((YoungDiagram.mem_cells _).1 b.2) _) _)
        · obtain rfl | rfl := hM B <;> obtain rfl | rfl := hM B'
          · simp only [hFν]
            exact homCoeff_add le_rfl (factor_apply _) m e b'
          · exact absurd hB hc.not_ge
          · simp only [hFν, hFμ]
            exact homCoeff_add h h3 m e b'
          · simp only [hFμ]
            exact homCoeff_add le_rfl (factor_apply _) m e b'
        · obtain rfl | rfl := hM B
          · exact (hFν _ _ _).trans (homCoeff_eq_zero h1 fun e => hb (by rw [e]; abel))
          · exact (hFμ _ _ _).trans (homCoeff_eq_zero h2 fun e => hb (by rw [e]; abel))⟩
      map_add' φ ψ := Subtype.ext (funext fun B => funext fun m => funext fun b => map_add _ _ _)
      map_smul' c φ := Subtype.ext <| funext fun B => funext fun m => funext fun b =>
        map_smul _ _ _ }
  have hΞ : Function.Bijective Ξ := by
    refine ⟨fun φ ψ e => Subtype.ext (Prod.ext (eq_of_homCoeff fun m b => ?_)
      (eq_of_homCoeff fun m b => ?_)), fun d => ?_⟩
    · have := congrFun (congrFun (congrFun (congrArg Subtype.val e) ⟨ν.cells, hν⟩) m) b
      exact (hFν _ _ _).symm.trans (this.trans (hFν _ _ _))
    · have := congrFun (congrFun (congrFun (congrArg Subtype.val e) ⟨μ.cells, hμ⟩) m) b
      exact (hFμ _ _ _).symm.trans (this.trans (hFμ _ _ _))
    · obtain ⟨φ, hφ, hφ'⟩ := exists_homCoeff_eq d.2 hν
      obtain ⟨ψ, hψ, hψ'⟩ := exists_homCoeff_eq d.2 hμ
      have hφψ : φ ∘ₗ Submodule.inclusion (fixedIdeal_anti h) =
          Submodule.factor (fixedIdeal_anti h) ∘ₗ ψ := hom_ext_monomials fun m hm => by
        have hm' := fixedIdeal_anti h hm
        show φ ⟨_, hm'⟩ = Submodule.factor (fixedIdeal_anti h) (ψ ⟨_, hm⟩)
        rw [← sum_cellCoeff (φ _), ← sum_cellCoeff (Submodule.factor _ _)]
        refine Finset.sum_congr rfl fun b' _ => congrArg (· • _) ?_
        have h2 := d.2.2.1 ⟨μ.cells, hμ⟩ ⟨ν.cells, hν⟩ hc.le m 0 b'
        rw [add_zero] at h2
        rw [← homCoeff_apply hm', hφ', h2, ← sum_cellCoeff (ψ _), map_sum, map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [if_neg, zero_mul, zero_add, add_zero, LinearMap.map_smul_of_tower, map_smul,
          ← homCoeff_apply hm, hψ']
        · exact congrArg (d.1 ⟨μ.cells, hμ⟩ m b * ·) (cellCoeff_mk b' b).symm
        · rintro rfl
          exact cellMonomial_mem.1 hm ((YoungDiagram.mem_cells _).1 b.2)
      refine ⟨⟨(φ, ψ), (mem_nestedPart (fixedIdeal_anti h)).2
        ⟨hφ, hψ, fun f => LinearMap.congr_fun hφψ f⟩⟩,
        Subtype.ext (funext fun B => funext fun m => funext fun b => ?_)⟩
      · obtain rfl | rfl := hM B
        · exact (hFν _ _ _).trans (hφ' m b)
        · exact (hFμ _ _ _).trans (hψ' m b)
  exact (LinearEquiv.ofBijective Ξ hΞ).finrank_eq.symm

end Supplements.HilbertKTheory

end
