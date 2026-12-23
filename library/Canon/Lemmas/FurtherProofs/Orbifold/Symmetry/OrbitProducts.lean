/-
Products of matrices of maps between chains of orbits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitCounts

/-!
# Products of matrices of orbits

The differential of the chains of orbits multiplies with a matrix.  If chain maps are replaced by
homotopic ones, then so is their composite.

## Main results

* `FurtherProofs.Orbifold.OrbitEntries.differentialRight_eq_sum`,
  `FurtherProofs.Orbifold.OrbitEntries.differentialLeft_eq_sum`: the differential.
* `FurtherProofs.Orbifold.OrbitEntries.sum_mul_sub_mem_range_boundary`: composites.
-/

open Function Set

noncomputable section

namespace FurtherProofs.Orbifold

/-- The differential of the transposed matrices is adjoint. -/
private theorem sum_signedSum_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (T : ∀ i, Matrix (S i) (S i) ℤ) (r : ι → ℕ) (d : ∀ i, S i → ZMod 2)
    (f g : (∀ i, S i) → ℤ) :
    ∑ x, signedSum (fun i => (T i).transpose) f x r d * g x = ∑ x, f x * signedSum T g x r d := by
  simp only [signedSum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := ∀ i, S i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- the change of the factor `i` is an involution of the pairs
  let e : (∀ i, S i) × S i ≃ (∀ i, S i) × S i := {
    toFun := fun q => (update q.1 i q.2, q.1 i)
    invFun := fun q => (update q.1 i q.2, q.1 i)
    left_inv := fun q => by simp
    right_inv := fun q => by simp }
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine (Fintype.sum_equiv e _ _ fun q => ?_).symm
  have h1 : ∑ j with r i < r j, d j (update q.1 i q.2 j) = ∑ j with r i < r j, d j (q.1 j) :=
    Finset.sum_congr rfl fun j hj => by
      rw [update_of_ne]
      rintro rfl
      simp at hj
  show f q.1 * (_ * (T i (q.1 i) q.2 * g (update q.1 i q.2))) =
    degreeSign (∑ j with r i < r j, d j (update q.1 i q.2 j)) *
      ((T i).transpose (update q.1 i q.2 i) (q.1 i) * f (update (update q.1 i q.2) i (q.1 i))) *
        g (update q.1 i q.2)
  rw [h1, update_idem, update_eq_self, update_self, Matrix.transpose_apply]
  ring

/-- The differential of a sum of multiples. -/
private theorem signedSum_sum_mul {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    {S : ι → Type*} [∀ i, Fintype (S i)] (T : ∀ i, Matrix (S i) (S i) ℤ) (r : ι → ℕ)
    (d : ∀ i, S i → ZMod 2) (f : (∀ i, S i) → X → ℤ) (g : X → ℤ) (s : ∀ i, S i) :
    signedSum T (fun s => ∑ x, f s x * g x) s r d =
      ∑ x, signedSum T (fun s => f s x) s r d * g x := by
  simp only [signedSum, Finset.sum_mul, Finset.mul_sum]
  refine ((Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun y _ => by ring

namespace OrbitEntries

variable {ι κ μ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {N'' : μ → FloerSlice}
  {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry} {S'' : ∀ k, (N'' k).Symmetry} {r : ι → ℕ}
  {r' : κ → ℕ} {r'' : μ → ℕ}

/-- The map after the differential is a product of matrices. -/
theorem differentialRight_eq_sum [Fintype ι] [DecidableEq ι] (c : OrbitEntries S S') (s t) :
    c.differentialRight r s t = ∑ x,
      differentialRight (S := S) (S' := S) r (fun s t => if s = t then 1 else 0) s x * c x t := by
  refine Eq.trans ?_
    (signedSum_sum_mul _ r _ (fun s x => if s = x then 1 else 0) (fun x => c x t) s)
  exact congrArg (signedSum _ · s r _) (funext fun s => by simp)

variable [Fintype κ] [DecidableEq κ]

/-- The differential after the map is a product of matrices. -/
theorem differentialLeft_eq_sum (c : OrbitEntries S S') (s t) : c.differentialLeft r' s t =
    ∑ x, c s x *
      differentialRight (S := S') (S' := S') r' (fun s t => if s = t then 1 else 0) x t := by
  refine Eq.trans ?_ (sum_signedSum_mul _ r' _ (c s) fun x => if x = t then 1 else 0)
  simp [differentialLeft]

variable [Fintype ι] [Fintype μ] [DecidableEq ι] [DecidableEq μ]

/-- **Composites of chain maps** only change by boundaries if the maps do. -/
theorem sum_mul_sub_mem_range_boundary {c c' : OrbitEntries S S'} {d d' : OrbitEntries S' S''}
    (hc : c - c' ∈ (boundary r r').range) (hd : d - d' ∈ (boundary r' r'').range)
    (h : c'.differentialRight r = c'.differentialLeft r')
    (h' : d.differentialRight r' = d.differentialLeft r'') :
    (fun s t => ∑ x, c s x * d x t : OrbitEntries S S'') - (fun s t => ∑ x, c' s x * d' x t) ∈
      (boundary r r'').range := by
  obtain ⟨e, he⟩ := hc
  obtain ⟨e', he'⟩ := hd
  have h1 (f : OrbitEntries S S') (g : OrbitEntries S' S'') (s t) :
      boundary r r'' (fun s t => ∑ x, f s x * g x t) s t =
        ∑ x, f.differentialRight r s x * g x t + ∑ x, f s x * g.differentialLeft r'' x t := by
    refine congrArg₂ (· + ·) (signedSum_sum_mul _ r _ (fun s x => f s x) (fun x => g x t) s) ?_
    refine Eq.trans ?_ ((signedSum_sum_mul _ r'' _ (fun t x => g x t) (f s) t).trans
      (Finset.sum_congr rfl fun x _ => mul_comm _ _))
    exact congrArg (signedSum _ · t r'' _)
      (funext fun t => Finset.sum_congr rfl fun x _ => mul_comm _ _)
  have h2 (f : OrbitEntries S S') (g : OrbitEntries S' S'') (s t) :
      ∑ x, f.differentialLeft r' s x * g x t = ∑ x, f s x * g.differentialRight r' x t :=
    sum_signedSum_mul _ r' _ (f s) fun x => g x t
  refine ⟨(fun s t => ∑ x, e s x * d x t) + fun s t => ∑ x, c' s x * e' x t, funext₂ fun s t => ?_⟩
  rw [map_add]
  show boundary r r'' _ s t + boundary r r'' _ s t = ∑ x, c s x * d x t - ∑ x, c' s x * d' x t
  rw [h1, h1, ← h', ← h2 e, h, h2 c']
  have h3 (s x) : e.differentialRight r s x + e.differentialLeft r' s x = c s x - c' s x :=
    congrFun₂ he s x
  have h4 (x t) : e'.differentialRight r' x t + e'.differentialLeft r'' x t = d x t - d' x t :=
    congrFun₂ he' x t
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  linear_combination d x t * h3 s x + c' s x * h4 x t

end OrbitEntries

end FurtherProofs.Orbifold
