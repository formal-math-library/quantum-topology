/-
The endomorphisms of a strand in the 2-category nFoam•.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.NFoam.StrandBasis
import Canon.Lemmas.FoamCategories.Foam.TwoCategory
import Canon.Lemmas.FoamCategories.SymModel.NonDegenerate

/-!
# The endomorphisms of a strand in `nFoam•`

The 2-morphisms of degree `d` between identity webs of the strand `a` have as a basis the Schur
functions of the partitions of `d / 2` with at most `a` parts, each at most `n - a`.

* `FurtherTheory.foam_eq_sum_smul_iff`: combinations of foams as 2-morphisms.
* `FurtherTheory.existsUnique_foam`: a homogeneous foam is a unique combination of Schur functions.
* `FurtherTheory.nonempty_linearEquiv_boxPartitions`: their number is the dimension.
-/

universe u

open PresentedBicategory FoamCat FoamTwoCategory FoamHomogeneous CategoryTheory Bicategory

noncomputable section

namespace FurtherTheory

variable {k : Type u} [CommRing k] {n a : ℕ}

/-- The Schur function of a partition has twice the number of its boxes as degree. -/
theorem isDeg_boxSheet (α : Fin a → Fin (n - a + 1)) :
    IsDeg (boxSheet k n a α) (2 * ∑ i, ((α i : ℕ) : ℤ)) := by
  have h := isDeg_facetDecor (k := k) [] a []
    (isWeightedHomogeneous_columnSchur a (colLengths (fun i => (α i : ℕ)) (n - a)))
  rwa [sum_colLengths _ fun i => Nat.le_of_lt_succ (α i).2] at h

section Between

variable {v : Bool} {x y : FoamTwoCategory k n v} {f g : x ⟶ y}

/-- The label of a strand. -/
theorem pos_and_le_of_eraseObject (hx : eraseObject (label x) = some [a]) : 0 < a ∧ a ≤ n := by
  refine ⟨Nat.pos_of_ne_zero fun h => ?_, NFoamDiagrams.le_of_mem_eraseObject hx (by simp)⟩
  obtain ⟨l, -, hl⟩ := Option.map_eq_some_iff.1 hx
  have := (List.mem_filter.1 (hl ▸ List.mem_singleton_self a)).2
  simp [h] at this

/-- The Schur functions are foams between identity webs. -/
theorem boxSheet_mem_cellsBetween (hx : eraseObject (label x) = some [a]) (hf : word f = [])
    (hg : word g = []) (α : Fin a → Fin (n - a + 1)) : boxSheet k n a α ∈ cellsBetween f g := by
  rw [cellsBetween, hf, hg, hx]
  simpa [boxSheet, eraseZeros, (pos_and_le_of_eraseObject hx).1.ne'] using
    facetDecor_mem (k := k) (n := n) [] a []
      (columnSchur k a (colLengths (fun i => (α i : ℕ)) (n - a)))

/-- A combination of foams gives the combination of their 2-morphisms. -/
theorem foam_sum_smul {ι : Type*}
    (t : Finset ι) (c : ι → k) {ρ : ι → FoamCell k} (h : ∀ i, ρ i ∈ cellsBetween f g) :
    foam f g (∑ i ∈ t, c i • ρ i) = ∑ i ∈ t, c i • foam f g (ρ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [foam_zero]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, foam_add (Submodule.smul_mem _ _ (h i))
      (sum_mem fun j _ => Submodule.smul_mem _ _ (h j)), ih, foam_smul _ (h i)]

/-- A foam is a combination of foams exactly when the difference is a relation. -/
theorem foam_eq_sum_smul_iff {ι : Type*} (s : Finset ι) (c : ι → k) {ρ : ι → FoamCell k}
    (hρ : ∀ i, ρ i ∈ cellsBetween f g) {σ : FoamCell k} (hσ : σ ∈ cellsBetween f g) :
    foam f g σ = ∑ i ∈ s, c i • foam f g (ρ i) ↔ σ - ∑ i ∈ s, c i • ρ i ∈
      ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (variantRel k n v)
        (eraseObject (label x)) (word f) (word g) := by
  rw [← foam_sum_smul s c hρ]
  exact foam_eq_foam_iff hσ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hρ i))

end Between

variable {K : Type u} [Field K] [CharZero K]

/-- A homogeneous foam of a strand is a unique combination of the Schur functions of its degree. -/
theorem existsUnique_sum_boxSheet_of_mem_homogeneousPart (ha : 0 < a) (hn : a ≤ n)
    {ρ : FoamCell K} (hρ : ρ ∈ foamCells K n (some [a]) [] []) {d : ℤ}
    (hd : ρ ∈ PreCell.homogeneousPart K FoamGen.degree d) :
    ∃! c : {α : boxPartitions a (n - a) // 2 * ∑ i, (α.1 i : ℤ) = d} → K,
      ρ - ∑ α, c α • boxSheet K n a α.1 ∈ ideal K (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
        (bulletFoamRel K n) (some [a]) [] [] := by
  obtain ⟨c, hc, hu⟩ := existsUnique_sum_boxSheet ha hn hρ
  refine ⟨fun α => c α.1, ?_, fun c' hc' => ?_⟩
  · have h := proj_mem_ideal FoamGen.degree (fun o x y τ hτ _ =>
      (bulletFoamRel_homogeneous o x y τ hτ).imp fun _ hd => hd.mem) hc d
    rw [map_sub, proj_of_mem hd, if_pos rfl, map_sum] at h
    convert h using 2
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro α hα
      rw [map_smul, proj_of_mem (isDeg_boxSheet _).mem, if_neg, smul_zero]
      exact fun e => hα ⟨⟨α, e.symm⟩, rfl⟩
    · intro α
      rw [map_smul, proj_of_mem (isDeg_boxSheet _).mem, if_pos α.2.symm]
  · have h := hu (Function.extend Subtype.val c' 0) (by
      dsimp only
      rwa [← Fintype.sum_of_injective Subtype.val Subtype.val_injective
        (fun α => c' α • boxSheet K n a α.1)]
      · intro α hα
        rw [Function.extend_apply' _ _ _ hα, Pi.zero_apply, zero_smul]
      · intro α
        rw [Subtype.val_injective.extend_apply])
    funext α
    rw [← h, Subtype.val_injective.extend_apply]

variable {x : NFoamBulletDiagrams K n} {f g : x ⟶ x} {d : ℤ}

/-- **The foams of `nFoam•` on a strand are the cohomology of a Grassmannian**: those of degree `d`
have as a basis the Schur functions of the partitions of `d / 2` with at most `a` parts, each at
most `n - a`. -/
theorem existsUnique_foam (hx : eraseObject (label x) = some [a]) (hf : word f = [])
    (hg : word g = []) {η : f ⟶ g} (hη : η ∈ Grading.deg f g d) :
    ∃! c : {α : boxPartitions a (n - a) // 2 * ∑ i, (α.1 i : ℤ) = d} → K,
      η = ∑ α, c α • foam f g (boxSheet K n a α.1) := by
  obtain ⟨ρ, hρ, hd, he⟩ := Hom₂.mem_degree_iff.1 hη
  obtain rfl : η = foam f g ρ := he.symm.trans (foam_eq_mk hρ).symm
  obtain ⟨ha, hn⟩ := pos_and_le_of_eraseObject hx
  have hρ' : ρ ∈ cellsBetween f g := hρ
  have key (c : {α : boxPartitions a (n - a) // 2 * ∑ i, (α.1 i : ℤ) = d} → K) :=
    foam_eq_sum_smul_iff Finset.univ c (fun α => boxSheet_mem_cellsBetween hx hf hg α.1) hρ'
  rw [cellsBetween, hf, hg, hx] at hρ'
  rw [hf, hg, hx] at key
  exact (existsUnique_congr key).2
    (existsUnique_sum_boxSheet_of_mem_homogeneousPart ha hn hρ' hd)

/-- A space that is the part of degree `d` of the foams of a strand has as a basis the partitions of
`d / 2` with at most `a` parts, each at most `n - a`. -/
theorem nonempty_linearEquiv_boxPartitions (hx : eraseObject (label x) = some [a])
    (hf : word f = []) (hg : word g = []) {M : Type*} [AddCommGroup M] [Module K M]
    (E : M →ₗ[K] (f ⟶ g)) (hE : Function.Injective E)
    (hd : ∀ η, η ∈ Grading.deg f g d ↔ ∃ m, E m = η) :
    Nonempty (M ≃ₗ[K] ({α : boxPartitions a (n - a) // 2 * ∑ i, (α.1 i : ℤ) = d} → K)) := by
  choose Ψ hΨ using fun α : {α : boxPartitions a (n - a) // 2 * ∑ i, (α.1 i : ℤ) = d} =>
    (hd (foam f g (boxSheet K n a α.1))).1 (by
      rw [foam_eq_mk (boxSheet_mem_cellsBetween hx hf hg α.1)]
      exact Hom₂.mk_mem_degree _
        (mem_homogeneousPart_of_eq (isDeg_boxSheet _).mem α.2))
  refine ⟨(LinearEquiv.ofBijective (Fintype.linearCombination K Ψ)
    ((Function.bijective_iff_existsUnique _).2 fun m => ?_)).symm⟩
  refine (existsUnique_congr fun c => ?_).1 (existsUnique_foam hx hf hg ((hd _).2 ⟨m, rfl⟩))
  rw [Fintype.linearCombination_apply, ← hE.eq_iff, map_sum, eq_comm]
  simp only [map_smul, hΨ]

end FurtherTheory
