/-
Lemmas only: the signed discs of the torus diagram of a knot in every degree.
-/
import Canon.Lemmas.FloerApplications.Signs.Grid.Proofs.SignedRectangles
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Transfer

/-!
# The torus diagram in every degree

On the torus diagram of the grid of a knot the signed count of the rigid discs that avoid all
basepoints is, up to a sign for every generator, the complex of the decorations of the grid.  So
the two have isomorphic homology on every set of generators, in particular on those of one Maslov
and one Alexander grading.

## Main results

* `FurtherNotions.SignedKnotFloer.exists_torusDiagram_linearEquiv_markCells`: every set of generators.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP Finsupp FarFloer.Signs
open _root_.Grid (Diagram SignAssignment EmptyRectB avoidingBoundary juxt)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SignedKnotFloer

/-- Two differentials that agree up to a bijection of the basis elements and a sign for each of
them have isomorphic homology on corresponding sets. -/
theorem nonempty_supportedHomology_image_linearEquiv {α β : Type*} [Finite α] (e : α ≃ β)
    (f : α → ℤˣ) (d : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)) (D : (β →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ))
    (h : ∀ x y, D (single (e x) 1) (e y) = f x * f y * d (single x 1) y) (s t : Set α) :
    Nonempty (supportedHomology d s t ≃ₗ[ℤ] supportedHomology D (e '' s) (e '' t)) := by
  let Φ : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ) := linearCombination ℤ fun x => single (e x) (f x : ℤ)
  have hΦ : ∀ x, Φ (single x 1) = (f x : ℤ) • single (e x) (1 : ℤ) := fun x => by simp [Φ]
  have hcoef : ∀ v x, Φ v (e x) = v x * (f x : ℤ) := fun v x => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, Finsupp.add_apply, hp, hq, add_mul]
    | single y b =>
      rw [show single y b = b • single y (1 : ℤ) by simp, map_smul, hΦ]
      rcases eq_or_ne y x with rfl | hne
      · simp
      · simp [hne, e.injective.ne hne]
  have hinj : Function.Injective Φ := fun v w hvw => Finsupp.ext fun x =>
    mul_right_cancel₀ (Units.ne_zero (f x)) (by rw [← hcoef, ← hcoef, hvw])
  have hcomm : ∀ v, D (Φ v) = Φ (d v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single x b =>
      rw [show single x b = b • single x (1 : ℤ) by simp, map_smul, map_smul, map_smul, map_smul,
        hΦ, map_smul]
      refine congrArg (b • ·) (Finsupp.ext fun q => ?_)
      obtain ⟨y, rfl⟩ := e.surjective q
      rw [hcoef, Finsupp.smul_apply, h, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_mul, mul_comm]
  have hsupp : ∀ s : Set α, (supported ℤ ℤ s).map Φ = supported ℤ ℤ (e '' s) := fun s => by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine (mem_supported' ℤ _).2 fun q hq => ?_
      obtain ⟨x, rfl⟩ := e.surjective q
      rw [hcoef, (mem_supported' ℤ v).1 hv x fun hx => hq (mem_image_of_mem e hx), zero_mul]
    · intro hw
      refine ⟨equivFunOnFinite.symm fun x => w (e x) * (f x : ℤ),
        (mem_supported' ℤ _).2 fun x hx => ?_, Finsupp.ext fun q => ?_⟩
      · simp [(mem_supported' ℤ w).1 hw (e x) (by simpa using hx)]
      · obtain ⟨x, rfl⟩ := e.surjective q
        rw [hcoef]
        simp [mul_assoc, ← Units.val_mul, Int.units_mul_self]
  have h' := _root_.Grid.nonempty_cyclesModBoundaries_map_equiv d D Φ hinj hcomm
    (supported ℤ ℤ s) (supported ℤ ℤ t)
  rwa [hsupp, hsupp] at h'

open Classical in
/-- The entries of the complex of the decorations. -/
theorem avoidingBoundary_single_apply {n : ℕ} (S : EmptyRectB n → ℤˣ) (Q : Set (Fin n × Fin n))
    (x y : Equiv.Perm (Fin n)) : avoidingBoundary ℤ S Q (single x 1) y =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x ∧ r.tgt = y ∧ r.rect.Avoids Q),
        (S r : ℤ) := by
  rw [avoidingBoundary, linearCombination_single, one_smul, Finsupp.finsetSum_apply,
    Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hs : r.src = x <;> by_cases ht : r.tgt = y <;> by_cases ha : r.rect.Avoids Q <;>
    simp [hs, ht, ha]

/-- **The torus diagram of a knot in every degree.**  Every generic property is shared by a path on
which, for every system of orientations, the signed count of the rigid discs that avoid all
basepoints has on every set of generators the homology of the complex of the decorations. -/
theorem exists_torusDiagram_linearEquiv_markCells {n : ℕ} (G : Diagram n) (hn : n ≠ 0)
    [Subsingleton G.Component] (S : SignAssignment n) :
    ∃ A : AnalyticData (Grid.torusDiagram G hn), ∀ {P}, A.HoldsForGenericPath P → ∃ J, P J ∧
      ∀ (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ (Grid.torusDiagram G hn).lower))
          (torus (range ∘ (Grid.torusDiagram G hn).upper))) (s t : Set (Equiv.Perm (Fin n))),
        Nonempty (supportedHomology (avoidingBoundary ℤ S.sign G.markCells) s t ≃ₗ[ℤ]
          supportedHomology (blockedDifferential (D := Grid.torusDiagram G hn)
            (Grid.blackPoints G) o J) (Grid.gridGenerators n '' s) (Grid.gridGenerators n '' t)) := by
  classical
  obtain ⟨A, hA⟩ := hasRectangleCounts G hn
  refine ⟨A, fun {P} hP => ?_⟩
  obtain ⟨J, hPJ, hJ⟩ := hA hP
  refine ⟨J, hPJ, fun o s t => ?_⟩
  obtain ⟨σ, hσ, hcount⟩ := hJ o
  obtain ⟨f, hf⟩ := exists_gauge_of_anticommuting G S σ hσ
  refine nonempty_supportedHomology_image_linearEquiv (Grid.gridGenerators n) f _ _
    (fun x y => ?_) s t
  erw [blockedDifferential_single_apply]
  rw [hcount, avoidingBoundary_single_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨hsrc, htgt, hav⟩ := (Finset.mem_filter.1 hr).2
  rw [hf r (fun i => hav _ (Or.inl rfl)) (fun i => hav _ (Or.inr rfl)), hsrc, htgt]
  push_cast
  ring

end FurtherNotions.SignedKnotFloer

end
