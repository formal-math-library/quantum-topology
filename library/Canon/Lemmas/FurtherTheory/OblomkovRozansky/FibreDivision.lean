import Canon.OblomkovRozansky.KnorrerSlice

/-!
# The fibre of the slice for two strands

For `GL₂` the fibre of the slice is a line.  A regular map on it, minus its value at zero, is
divisible by the coordinate in a unique way.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky

namespace FurtherTheory.KnorrerPair

/-- For `GL₂` there is one root. -/
theorem univ_root_two : (Finset.univ : Finset (Root 2 1)) = {⟨0, 0, 1, by decide⟩} :=
  Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun ⟨c, i, j, h⟩ _ => by
    have : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp at h ⊢
    exact Root.ext' (Subsingleton.elim _ _) this.1 this.2⟩

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- A regular function on the fibre minus its value at zero is divisible by the coordinate. -/
theorem exists_divide_ring {a : strictUpper 2 → ℂ} (ha : a ∈ strictRing 2) :
    ∃ b ∈ strictRing 2, ∀ A, A.1 0 1 * b A = a A - a 0 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    by_cases h : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨1, one_mem _, fun A => by simp⟩
    · have h0 : ∀ A : strictUpper 2, A.1 i j = 0 := fun A => A.2 i j (by
        fin_cases i <;> fin_cases j <;> simp at h ⊢)
      exact ⟨0, zero_mem _, fun A => by simp [h0]⟩
  | algebraMap c => exact ⟨0, zero_mem _, fun A => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, e⟩ := hx
    obtain ⟨c, hc, e'⟩ := hy
    exact ⟨b + c, add_mem hb hc, fun A => by
      simp only [Pi.add_apply, mul_add, e, e']
      ring⟩
  | mul x y hx' hy' hx hy =>
    obtain ⟨b, hb, e⟩ := hx
    obtain ⟨c, hc, e'⟩ := hy
    refine ⟨b * y + x 0 • c, add_mem (mul_mem hb hy') (Subalgebra.smul_mem _ hc _), fun A => ?_⟩
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination y A * e A + x 0 * e' A

/-- A regular map on the fibre minus its value at zero is divisible by the coordinate. -/
theorem exists_divide (f : fibreMaps 2 W) :
    ∃ g : fibreMaps 2 W, ∀ A : strictUpper 2,
      A.1 0 1 • g.1 A = f.1 A - f.1 (0 : strictUpper 2) := by
  obtain ⟨f, hf⟩ := f
  suffices h : ∃ g ∈ fibreMaps 2 W, ∀ A : strictUpper 2,
      A.1 0 1 • g A = f A - f (0 : strictUpper 2) by
    obtain ⟨g, hg, e⟩ := h
    exact ⟨⟨g, hg⟩, e⟩
  refine regularMaps_induction (P := fun f => ∃ g ∈ fibreMaps 2 W, ∀ A : strictUpper 2,
    A.1 0 1 • g A = f A - f (0 : strictUpper 2)) hf (fun a ha v => ?_) fun u v hu hv => ?_
  · obtain ⟨b, hb, e⟩ := exists_divide_ring ha
    exact ⟨fun A => b A • v, smul_vec_mem_regularMaps hb v, fun A => by
      rw [smul_smul, e, sub_smul]⟩
  · obtain ⟨g, hg, e⟩ := hu
    obtain ⟨k, hk, e'⟩ := hv
    exact ⟨g + k, add_mem hg hk, fun A => by
      show A.1 0 1 • (g A + k A) = u A + v A - (u 0 + v 0)
      rw [smul_add, e, e']
      abel⟩

/-- The matrix with the given coordinate. -/
def ofCoordinate (t : ℂ) : strictUpper 2 :=
  ⟨!![0, t; 0, 0], fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢⟩

/-- A matrix in the fibre is determined by its coordinate. -/
theorem eq_ofCoordinate (A : strictUpper 2) : A = ofCoordinate (A.1 0 1) :=
  Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j
    · exact A.2 0 0 le_rfl
    · rfl
    · exact A.2 1 0 (by decide)
    · exact A.2 1 1 le_rfl)

/-- The fibre is a line. -/
theorem finrank_strictUpper_two : Module.finrank ℂ (strictUpper 2) = 1 :=
  (finrank_eq_one_iff_of_nonzero' (ofCoordinate 1) fun h =>
    one_ne_zero (congrFun (congrFun (congrArg Subtype.val h) 0) 1 : (1 : ℂ) = 0)).2 fun A =>
      ⟨A.1 0 1, by
        refine Eq.trans ?_ (eq_ofCoordinate A).symm
        refine Subtype.ext ?_
        show A.1 0 1 • !![0, (1 : ℂ); 0, 0] = !![0, A.1 0 1; 0, 0]
        ext i j
        fin_cases i <;> fin_cases j <;> simp⟩

/-- A regular function on the fibre is a polynomial in the coordinate. -/
theorem exists_polynomial {a : strictUpper 2 → ℂ} (ha : a ∈ strictRing 2) :
    ∃ p : Polynomial ℂ, ∀ t, a (ofCoordinate t) = p.eval t := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    by_cases h : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨Polynomial.X, fun t => by simp [ofCoordinate]⟩
    · exact ⟨0, fun t => ((ofCoordinate t).2 i j (by
        fin_cases i <;> fin_cases j <;> simp at h ⊢)).trans (by simp)⟩
  | algebraMap c => exact ⟨Polynomial.C c, fun t => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, fun t => by simp [hp, hq]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p * q, fun t => by simp [hp, hq]⟩

/-- The coordinate is no zero divisor. -/
theorem eq_of_coordinate_smul {f g : fibreMaps 2 W}
    (h : ∀ A : strictUpper 2, A.1 0 1 • f.1 A = A.1 0 1 • g.1 A) : f = g := by
  rw [← sub_eq_zero]
  set k := f - g with hk
  have hk0 : ∀ A : strictUpper 2, A.1 0 1 • k.1 A = 0 := fun A => by
    rw [hk]
    show A.1 0 1 • (f.1 A - g.1 A) = 0
    rw [smul_sub, h, sub_self]
  refine Subtype.ext (funext fun A => ?_)
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  obtain ⟨p, hp⟩ := exists_polynomial (regularMaps_complex.1
    (linearMap_comp_mem_regularMaps φ k.2) : (fun A => φ (k.1 A)) ∈ strictRing 2)
  have h0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (Set.Infinite.mono (s := {0}ᶜ) (fun t ht => ?_)
      (Set.Finite.infinite_compl (Set.finite_singleton 0)))
    have e := hk0 (ofCoordinate t)
    rw [show (ofCoordinate t).1 0 1 = t from rfl, smul_eq_zero] at e
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot, ← hp, e.resolve_left ht, map_zero]
  rw [eq_ofCoordinate A]
  exact (hp _).trans (by simp [h0])

/-- The quotient of a regular map on the fibre, without its value at zero, by the coordinate. -/
def divide : fibreMaps 2 W →ₗ[ℂ] fibreMaps 2 W where
  toFun f := (exists_divide f).choose
  map_add' f g := eq_of_coordinate_smul fun A => by
    show _ = A.1 0 1 • ((exists_divide f).choose.1 A + (exists_divide g).choose.1 A)
    rw [(exists_divide _).choose_spec, smul_add, (exists_divide _).choose_spec,
      (exists_divide _).choose_spec]
    show f.1 A + g.1 A - (f.1 (0 : strictUpper 2) + g.1 (0 : strictUpper 2)) = _
    abel
  map_smul' c f := eq_of_coordinate_smul fun A => by
    show _ = A.1 0 1 • (c • (exists_divide f).choose.1 A)
    rw [(exists_divide _).choose_spec, smul_comm, (exists_divide _).choose_spec, smul_sub]
    rfl

/-- The quotient, multiplied with the coordinate. -/
theorem coordinate_smul_divide (f : fibreMaps 2 W) (A : strictUpper 2) :
    A.1 0 1 • (divide f).1 A = f.1 A - f.1 (0 : strictUpper 2) :=
  (exists_divide f).choose_spec A

/-- The quotient is determined by its product with the coordinate. -/
theorem divide_eq {f g : fibreMaps 2 W}
    (h : ∀ A : strictUpper 2, A.1 0 1 • g.1 A = f.1 A - f.1 (0 : strictUpper 2)) : divide f = g :=
  eq_of_coordinate_smul fun A => (coordinate_smul_divide f A).trans (h A).symm

end FurtherTheory.KnorrerPair
