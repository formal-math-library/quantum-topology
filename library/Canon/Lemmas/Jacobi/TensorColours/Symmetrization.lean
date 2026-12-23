/-
The weight of a symmetrised open diagram for a structure tensor.
-/
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.Jacobi.TensorColours.Polynomial

/-!
# The weight system of a structure tensor on symmetrised open diagrams

The state sums of all reorderings of the legs at some sites add up to one state sum in which the
factor of each of these sites is summed over the orderings of its colours.  Hence the weight of a
symmetrised open diagram is a linear functional of the polynomial of the open diagram: the
functional carries a monomial to the product over the colours of the averaged traces of the
products of the matrices of its coordinates.

## Main results

* `Jacobi.TangleDiagram.sum_map_tensorSum_reorderings`
* `Jacobi.tensorWeight_symmetrization`, `Jacobi.tensorWeight_symmetrizationEquiv`
-/

noncomputable section

namespace Jacobi

open Finset MvPolynomial

/-- A sum along a list of finite sums is the finite sum of the sums along the list. -/
theorem list_sum_map_fintype_sum {α β M : Type*} [Fintype β] [AddCommMonoid M] (l : List α)
    (f : α → β → M) : (l.map fun a => ∑ b, f a b).sum = ∑ b, (l.map fun a => f a b).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

namespace TangleDiagram

variable {S : Type} [Fintype S] [DecidableEq S] {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
  [DecidableEq ι] (f : ι → ι → ι → R)

/-- The state sums of the reorderings of the legs at one site add up to the state sum whose
factor at this site is summed over the orderings of the colours. -/
theorem sum_map_tensorSum_setLegs (φ : S → List ι → R) (D : TangleDiagram S) (s : S) :
    ((D.legs s).permutations.map fun p => tensorSum f φ (D.setLegs s p)).sum =
      tensorSum f (Function.update φ s fun L => (L.permutations.map (φ s)).sum) D := by
  refine ((congrArg List.sum (List.map_congr_left fun p hp =>
    (?_ : tensorSum f φ (D.setLegs s p) = ∑ c : D.L → ι, D.graph.stateSum (f) c *
      (φ s (p.map c) * ∏ t ∈ univ.erase s, φ t ((D.legs t).map c))))).trans
        (list_sum_map_fintype_sum _ _)).trans (sum_congr rfl fun c _ => ?_)
  · refine sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_prod_erase univ _ (mem_univ s)]
    refine congrArg _ (congrArg₂ _ ?_ (prod_congr rfl fun t ht => ?_))
    · exact congrArg (fun L => φ s (L.map c)) (setLegs_legs_self D (List.mem_permutations.mp hp))
    · exact congrArg (fun L => φ t (L.map c)) (setLegs_legs_of_ne D p (Finset.ne_of_mem_erase ht))
  · rw [← Finset.mul_prod_erase univ _ (mem_univ s), List.sum_map_mul_left,
      List.sum_map_mul_right]
    refine congrArg _ (congrArg₂ _ ?_ (prod_congr rfl fun t ht => ?_))
    · rw [Function.update_self, ← List.map_permutations, List.map_map]
      rfl
    · rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]

/-- The state sums of the reorderings of the legs at the sites of a list without repetition add
up to the state sum whose factors at these sites are summed over the orderings of the colours. -/
theorem sum_map_tensorSum_reorderings (l : List S) (hl : l.Nodup) (φ : S → List ι → R)
    (D : TangleDiagram S) :
    ((D.reorderings l).map (tensorSum f φ)).sum =
      tensorSum f (fun s L => if s ∈ l then (L.permutations.map (φ s)).sum else φ s L) D := by
  induction l generalizing φ with
  | nil => simp
  | cons s l ih =>
    obtain ⟨hs, hl⟩ := List.nodup_cons.mp hl
    rw [reorderings_cons, List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]
    refine ((congrArg List.sum (List.map_congr_left fun E _ => ?_)).trans
      (ih hl (Function.update φ s fun L => (L.permutations.map (φ s)).sum))).trans
        (congrArg (fun ψ => tensorSum f ψ D) (funext fun t => funext fun L => ?_))
    · simp only [Function.comp_apply, List.map_map]
      exact sum_map_tensorSum_setLegs f φ E s
    · rcases eq_or_ne t s with rfl | ht
      · simp [hs]
      · simp [ht]

end TangleDiagram

variable {K : Type*} [Field K] [CharZero K] {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f : ι → ι → ι → K} {J : Colour m → Type*} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
  {X : ∀ s, ι → Matrix (J s) (J s) K} (hf : IsStructureTensor f) (hX : IsTensorFamily f X)

/-- The weight of an open diagram symmetrised along all its colours is the value at its
polynomial of the linear functional that carries a monomial to the product over the colours of
the averaged traces of the products of the matrices of its coordinates. -/
theorem tensorWeight_symmetrization (Φ : MvPolynomial (Colour m × ι) K →ₗ[K] K)
    (hΦ : ∀ c : Colour m → List ι, Φ (∏ s, indexProd K m s (c s)) =
      ∏ s, (((c s).length.factorial : K)⁻¹ * ((c s).permutations.map (tensorTrace X s)).sum))
    (z : TangleSpace K (colourKinds m)) :
    tensorWeight hf hX (fun _ => SiteKind.interval) (fun _ => Or.inl rfl)
        (symmetrization K (List.finRange m) (colourKinds m) (fun _ => SiteKind.interval)
          (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
          (fun t ht => absurd (List.mem_finRange t) ht) z) =
      Φ (tensorPolynomial K m hf z) := by
  refine LinearMap.congr_fun (f := (tensorWeight hf hX _ fun _ => Or.inl rfl).comp
    (symmetrization K (List.finRange m) (colourKinds m) (fun _ => SiteKind.interval)
      (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
      fun t ht => absurd (List.mem_finRange t) ht)) (g := Φ.comp (tensorPolynomial K m hf))
    (TangleSpace.hom_ext fun D => ?_) z
  simp only [LinearMap.comp_apply]
  rw [symmetrization_of, map_smul, map_list_sum, List.map_map, tensorPolynomial_of, map_sum,
    smul_eq_mul, ← Fin.prod_univ_def]
  simp only [Function.comp_def, tensorWeight_of]
  rw [TangleDiagram.sum_map_tensorSum_reorderings f _ (List.nodup_finRange m),
    TangleDiagram.tensorSum,
    Finset.mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [map_smul, smul_eq_mul, ← prod_indexProd, hΦ, prod_mul_distrib, mul_left_comm]
  refine congrArg _ (congrArg₂ _ (prod_congr rfl fun s _ => ?_) (prod_congr rfl fun s _ => ?_))
  · rw [List.length_map]
    rfl
  · rw [if_pos (List.mem_finRange s)]


/-- The same value through the symmetrisation seen as a linear isomorphism. -/
theorem tensorWeight_symmetrizationEquiv (Φ : MvPolynomial (Colour m × ι) K →ₗ[K] K)
    (hΦ : ∀ c : Colour m → List ι, Φ (∏ s, indexProd K m s (c s)) =
      ∏ s, (((c s).length.factorial : K)⁻¹ * ((c s).permutations.map (tensorTrace X s)).sum))
    (z : TangleSpace K (colourKinds m)) :
    tensorWeight hf hX (fun _ => SiteKind.interval) (fun _ => Or.inl rfl)
        (symmetrizationEquiv K (List.finRange m) (colourKinds m) (fun _ => SiteKind.interval)
          (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
          (fun t ht => absurd (List.mem_finRange t) ht) (fun _ h => nomatch h) z) =
      Φ (tensorPolynomial K m hf z) :=
  tensorWeight_symmetrization hf hX Φ hΦ z

end Jacobi

end
