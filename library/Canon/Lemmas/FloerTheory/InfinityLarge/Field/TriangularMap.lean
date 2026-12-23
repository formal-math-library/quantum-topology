/-
A graded triangular chain map of counts is bijective on the folded complexes over a field.
-/
import Canon.Lemmas.FloerTheory.InfinityTriangle.Gauge
import Canon.Lemmas.FloerTheory.InfinityTriangle.Triangular
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# Triangular maps of folded complexes over a field

Let counts `f` from the generators `X` to the generators `G` commute with graded counts at every
multiplicity, have one degree and no multiplicity below `h v` at the end `v`.  If at the
multiplicity `h` they are non-zero from each generator to the one beside it and the others go
along a relation without cycles, then at `U = 1` they give a bijection of the folded complexes:
the part of least multiplicity is that of greatest degree.  This is the algebra of the large
surgery theorem at `U = 1` (Ozsváth and Szabó, *Holomorphic disks and knot invariants*,
Theorem 4.4), over any field.

## Main results

* `FloerTheory.InfinityLarge.foldedMatrix_convolve`: folding respects composition.
* `FloerTheory.InfinityLarge.exists_bijective_folded_of_triangular`: the bijection.
* `FloerTheory.InfinityLarge.finrank_folded_eq_of_bijective`: it keeps the folded homology.
-/

open Module FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels FloerTheory.InfinityTriangle Matrix

noncomputable section

namespace FloerTheory.InfinityLarge

variable {K : Type*} [Field K]

/-- Folding respects composition of counts with one non-negative multiplicity between two
generators. -/
theorem foldedMatrix_convolve {G G' G'' : Type*} [Fintype G'] {c : G → G' → ℤ → K}
    {d : G' → G'' → ℤ → K} {m : G → G' → ℤ} {m' : G' → G'' → ℤ}
    (hc : ∀ x y n, c x y n ≠ 0 → 0 ≤ n ∧ n = m x y)
    (hd : ∀ y z n, d y z n ≠ 0 → 0 ≤ n ∧ n = m' y z) :
    foldedMatrix (convolve c d) = foldedMatrix d * foldedMatrix c := by
  classical
  ext z x
  have hterm : ∀ y n, n ≠ m x y + m' y z →
      ∑ k ∈ Finset.Icc 0 n, c x y k * d y z (n - k) = 0 := fun y n hn =>
    Finset.sum_eq_zero fun k _ => by
      by_contra h
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
      have := (hc x y k h₁).2
      have := (hd y z _ h₂).2
      omega
  simp only [foldedMatrix, Matrix.mul_apply, Matrix.of_apply, convolve, finsum_eq_sum_of_fintype]
  rw [finsum_sum_comm _ _ fun y _ => (Set.finite_singleton (m x y + m' y z)).subset
    fun n hn => by_contra fun h => hn (hterm y n h)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [finsum_eq_single _ _ (hterm y),
    finsum_eq_single (fun n => d y z n) (m' y z) fun n hn =>
      by_contra fun h => hn (hd y z n h).2,
    finsum_eq_single (fun n => c x y n) (m x y) fun n hn =>
      by_contra fun h => hn (hc x y n h).2, mul_comm (d y z _)]
  by_cases hC : c x y (m x y) = 0
  · rw [hC, zero_mul]
    exact Finset.sum_eq_zero fun k _ => by
      by_contra h
      obtain ⟨h₁, -⟩ := mul_ne_zero_iff.1 h
      exact h₁ ((hc x y k h₁).2 ▸ hC)
  by_cases hD : d y z (m' y z) = 0
  · rw [hD, mul_zero]
    exact Finset.sum_eq_zero fun k _ => by
      by_contra h
      obtain ⟨-, h₂⟩ := mul_ne_zero_iff.1 h
      exact h₂ ((congrArg (d y z) (hd y z _ h₂).2).trans hD)
  rw [Finset.sum_eq_single (m x y) (fun k _ hk => ?_) fun h => ?_, add_sub_cancel_left]
  · by_contra h
    exact hk (hc x y k (left_ne_zero_of_mul h)).2
  · refine absurd (Finset.mem_Icc.2 ⟨(hc x y _ hC).1, ?_⟩) h
    have := (hd y z _ hD).1
    omega

variable {X G : Type*} [Fintype X] [Fintype G] {cX : X → X → ℤ → K} {cG : G → G → ℤ → K}
  {MX : X → ℤ} {M : G → ℤ}

/-- **A triangular chain map of one degree is bijective on the folded complexes.** -/
theorem exists_bijective_folded_of_triangular (HX : IsGradedBy cX MX) (HG : IsGradedBy cG M)
    (f : X → G → ℤ → K) (h : G → ℤ) {c₀ : ℤ} (hneg : ∀ x v n, n < 0 → f x v n = 0)
    (hlow : ∀ x v n, f x v n ≠ 0 → h v ≤ n)
    (hdeg : ∀ x v n, f x v n ≠ 0 → M v - 2 * n = MX x + c₀)
    (hcomm : ∀ x v n, convolve cX f x v n = convolve f cG x v n) (e : X ≃ G)
    (hdiag : ∀ x, f x (e x) (h (e x)) ≠ 0) (R : X → X → Prop)
    (hoff : ∀ x y, x ≠ y → f x (e y) (h (e y)) ≠ 0 → R x y)
    (hacyc : ∀ x, ¬ Relation.TransGen R x x) :
    ∃ g : (X →₀ K) →ₗ[K] (G →₀ K), Function.Bijective g ∧
      g ∘ₗ foldedDifferential cX = foldedDifferential cG ∘ₗ g := by
  classical
  refine ⟨Matrix.toLin Finsupp.basisSingleOne Finsupp.basisSingleOne (foldedMatrix f), ?_, ?_⟩
  · -- the degree of the part at `h` of the target is that of the generator beside it
    set q : X → ℤ := fun x => MX x + c₀
    have hp : ∀ x, M (e x) - 2 * h (e x) = q x := fun x => hdeg x _ _ (hdiag x)
    let S : X → X → Prop := fun y x => q x < q y ∨ (q x = q y ∧ Relation.TransGen R x y)
    have : IsStrictOrder X S :=
      { irrefl := fun x hx => hx.elim (lt_irrefl _) fun hx => hacyc x hx.2
        trans := fun x y z hxy hyz => by
          rcases hxy with hxy | ⟨hxy, hR⟩ <;> rcases hyz with hyz | ⟨hyz, hR'⟩
          · exact Or.inl (hyz.trans hxy)
          · exact Or.inl (hyz.trans_lt hxy)
          · exact Or.inl (hyz.trans_le hxy.le)
          · exact Or.inr ⟨hyz.trans hxy, hR'.trans hR⟩ }
    have hentry : ∀ x y n, f x (e y) n ≠ 0 → foldedMatrix f (e y) x = f x (e y) n :=
      fun x y n hn => finsum_eq_single _ n fun k hk => by
        by_contra hk'
        have := hdeg x _ _ hk'
        have := hdeg x _ _ hn
        omega
    have hdet : IsUnit ((foldedMatrix f).submatrix e id).det := by
      have : IsLocalHom (RingHom.id K) := ⟨fun _ h => h⟩
      refine isUnit_det_of_triangular (RingHom.id K) (r := S)
        (fun x => ?_) fun x z hzx hne => ?_
      · simpa [hentry x x _ (hdiag x)] using hdiag x
      · obtain ⟨n, hn⟩ : ∃ n, f x (e z) n ≠ 0 := by
          by_contra h'
          push Not at h'
          exact hne (by simp [foldedMatrix, h'])
        have h₁ := hlow x _ _ hn
        have h₂ := hdeg x _ _ hn
        have h₃ := hp z
        rcases h₁.lt_or_eq with hlt | heq
        · exact Or.inl (by simp only [q] at h₃ ⊢; omega)
        · refine Or.inr ⟨by simp only [q] at h₃ ⊢; omega, .single (hoff x z (Ne.symm hzx) ?_)⟩
          rwa [heq]
    have hinj : Function.Injective
        (Matrix.toLin Finsupp.basisSingleOne Finsupp.basisSingleOne (foldedMatrix f)) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have h0 : (foldedMatrix f).submatrix e id *ᵥ (⇑u) = 0 := funext fun x => by
        have := DFunLike.congr_fun hu (e x)
        simpa [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Finsupp.single_apply,
          Matrix.submatrix] using this
      have := Matrix.mulVec_injective_iff_isUnit.2
        (((foldedMatrix f).submatrix e id).isUnit_iff_isUnit_det.2 hdet)
        (h0.trans (Matrix.mulVec_zero _).symm)
      exact Finsupp.ext (congrFun this)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_finsupp_self, finrank_finsupp_self, Fintype.card_congr e])).1 hinj⟩
  · have hX : ∀ x y n, cX x y n ≠ 0 → 0 ≤ n ∧ n = (1 - MX x + MX y) / 2 := fun x y n hn =>
      ⟨not_lt.1 fun h' => hn (HX.eq_zero_of_neg x y n h'), by
        have := HX.degree_eq x y n hn
        omega⟩
    have hG : ∀ x y n, cG x y n ≠ 0 → 0 ≤ n ∧ n = (1 - M x + M y) / 2 := fun x y n hn =>
      ⟨not_lt.1 fun h' => hn (HG.eq_zero_of_neg x y n h'), by
        have := HG.degree_eq x y n hn
        omega⟩
    have hf : ∀ x v n, f x v n ≠ 0 → 0 ≤ n ∧ n = (M v - MX x - c₀) / 2 := fun x v n hn =>
      ⟨not_lt.1 fun h' => hn (hneg x v n h'), by
        have := hdeg x v n hn
        omega⟩
    rw [← toLin_foldedMatrix, ← toLin_foldedMatrix,
      ← Matrix.toLin_mul _ Finsupp.basisSingleOne, ← Matrix.toLin_mul _ Finsupp.basisSingleOne,
      ← foldedMatrix_convolve hX hf, ← foldedMatrix_convolve hf hG,
      show convolve cX f = convolve f cG from funext₃ hcomm]

/-- **A bijective chain map keeps the folded homology**: the kernel less the range. -/
theorem finrank_folded_eq_of_bijective {g : (X →₀ K) →ₗ[K] (G →₀ K)} (hg : Function.Bijective g)
    (hcomm : g ∘ₗ foldedDifferential cX = foldedDifferential cG ∘ₗ g) :
    finrank K (LinearMap.range (foldedDifferential cX)) =
        finrank K (LinearMap.range (foldedDifferential cG)) ∧
      finrank K (LinearMap.ker (foldedDifferential cX)) =
        finrank K (LinearMap.ker (foldedDifferential cG)) := by
  have hr : finrank K (LinearMap.range (foldedDifferential cX)) =
      finrank K (LinearMap.range (foldedDifferential cG)) := by
    rw [(Submodule.equivMapOfInjective g hg.1 _).finrank_eq, ← LinearMap.range_comp, hcomm,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hg.2)]
  refine ⟨hr, ?_⟩
  have h₁ := (foldedDifferential cX).finrank_range_add_finrank_ker
  have h₂ := (foldedDifferential cG).finrank_range_add_finrank_ker
  have := (LinearEquiv.ofBijective g hg).finrank_eq
  omega

end FloerTheory.InfinityLarge

end
