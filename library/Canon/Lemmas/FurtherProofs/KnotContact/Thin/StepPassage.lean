/-
The passage of a step of a thin knot through a letter of a braid word.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Passage

/-!
# The passage of a step

The differentials of the short chords of a step are triangular in both directions: they express
the chords before the step in terms of those after it, and conversely.  So the integers of a step
through a letter give a twist, and up to products of two cords it changes only the signs of cords.

## Main results

* `NgDGA.Twist.isUnit_of_comp`: invertible twists.
* `KnotContact.Thin.StepCounts.IsTriangular.exists_isPassage`: the passage exists.
* `KnotContact.Thin.StepCounts.IsPassage.exists_sign`: its values on cords, up to products.
-/

noncomputable section

namespace NgDGA

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- A twist is invertible if its endomorphism and its matrices are. -/
theorem Twist.isUnit_of_comp {t : Twist R ι} {ψ : CordAlg R ι →ₐ[R] CordAlg R ι}
    (h : t.φ.comp ψ = AlgHom.id R _) (h' : ψ.comp t.φ = AlgHom.id R _) (hL : IsUnit t.L)
    (hR : IsUnit t.R') : IsUnit t := by
  obtain ⟨L, hL⟩ := hL
  obtain ⟨M, hM⟩ := hR
  have h1 (N : Matrix ι ι (CordAlg R ι)) : (N.map ψ).map t.φ = N := by
    ext i j
    exact DFunLike.congr_fun h (N i j)
  refine isUnit_iff_exists.2 ⟨⟨ψ, (↑L⁻¹ : Matrix ι ι _).map ψ, (↑M⁻¹ : Matrix ι ι _).map ψ⟩,
    Twist.ext h ?_ ?_, Twist.ext h' ?_ ?_⟩
  · rw [Twist.mul_L, h1, ← hL, Units.inv_mul]
    rfl
  · rw [Twist.mul_R', h1, ← hM, Units.mul_inv]
    rfl
  · rw [Twist.mul_L, ← hL, ← Matrix.map_mul, Units.mul_inv]
    exact Matrix.map_one ψ (map_zero ψ) (map_one ψ)
  · rw [Twist.mul_R', ← hM, ← Matrix.map_mul, Units.inv_mul]
    exact Matrix.map_one ψ (map_zero ψ) (map_one ψ)

end NgDGA

namespace KnotContact.Thin

open NgDGA

/-- An equation that gives each value of a function by those at smaller arguments has exactly one
solution. -/
private theorem existsUnique_of_rank {ι B : Type*} [Nonempty B] (rank : ι → ℕ) (Φ : (ι → B) → ι → B)
    (h : ∀ f f' p, (∀ q, rank q < rank p → f q = f' q) → Φ f p = Φ f' p) :
    ∃! f : ι → B, ∀ p, f p = Φ f p := by
  classical
  obtain ⟨b⟩ := ‹Nonempty B›
  let f : ι → B := (measure rank).wf.fix fun p F =>
    Φ (fun q => if hq : rank q < rank p then F q hq else b) p
  have hf (p) : f p = Φ f p :=
    ((measure rank).wf.fix_eq _ p).trans (h _ _ p fun q hq => dif_pos hq)
  refine ⟨f, hf, fun f' hf' => funext fun p => ?_⟩
  induction hr : rank p using Nat.strong_induction_on generalizing p with
  | _ r ih =>
    rw [hf p, hf' p]
    exact h _ _ p fun q hq => ih _ (hr ▸ hq) q rfl

section Triangular

variable {ι B : Type*} [Ring B] [Algebra ℤ B] {rank : ι → ℕ} {s : ι → FreeAlgebra ℤ (ι × Bool)}
  {u : ι → Bool → ℤˣ}

/-- The products of two or more letters of a rank less than `r`. -/
private def products (rank : ι → ℕ) (r : ℕ) : Submodule ℤ (FreeAlgebra ℤ (ι × Bool)) :=
  Submodule.span ℤ {z | ∃ w : List (ι × Bool),
    2 ≤ w.length ∧ (∀ a ∈ w, rank a.1 < r) ∧ z = (w.map (FreeAlgebra.ι ℤ)).prod}

private theorem lift_eq_of_mem_products {r : ℕ} {f f' : ι × Bool → B}
    (h : ∀ a : ι × Bool, rank a.1 < r → f a = f' a) {z : FreeAlgebra ℤ (ι × Bool)}
    (hz : z ∈ products rank r) : FreeAlgebra.lift ℤ f z = FreeAlgebra.lift ℤ f' z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, -, hw, rfl⟩ := hz
    simp only [map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
    simpa using h a (hw a ha)
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul n x _ hx => simp only [map_zsmul, hx]

variable (hs : ∀ p, s p - ∑ b, (u p b : ℤ) • FreeAlgebra.ι ℤ (p, b) ∈ products rank (rank p))
include hs

/-- The equations of a triangular system have exactly one solution for given values on one side. -/
private theorem existsUnique_lift_eq_zero (b : Bool) (c : ι → B) : ∃! f : ι → B, ∀ p,
    FreeAlgebra.lift ℤ (fun a => if a.2 = b then f a.1 else c a.1) (s p) = 0 := by
  let v (f : ι → B) (a : ι × Bool) : B := if a.2 = b then f a.1 else c a.1
  let Φ (f : ι → B) (p : ι) : B := -((u p b : ℤ) • ((u p !b : ℤ) • c p +
    FreeAlgebra.lift ℤ (v f) (s p - ∑ b, (u p b : ℤ) • FreeAlgebra.ι ℤ (p, b))))
  have hu (f : ι → B) (p) : FreeAlgebra.lift ℤ (v f) (s p) =
      (u p b : ℤ) • f p + ((u p !b : ℤ) • c p + FreeAlgebra.lift ℤ (v f)
        (s p - ∑ b, (u p b : ℤ) • FreeAlgebra.ι ℤ (p, b))) := by
    rw [map_sub, map_sum, Fintype.sum_bool]
    cases b <;> simp [v] <;> abel
  have h1 (p) (x : B) : (u p b : ℤ) • (u p b : ℤ) • x = x := by
    rw [smul_smul, Int.units_coe_mul_self, one_smul]
  have key (f : ι → B) (p) : FreeAlgebra.lift ℤ (v f) (s p) = 0 ↔ f p = Φ f p := by
    rw [hu, add_eq_zero_iff_eq_neg]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h1 p (f p), h, smul_neg]
    · rw [h, smul_neg, h1]
  refine (existsUnique_congr fun f => forall_congr' (key f)).2
    (existsUnique_of_rank rank Φ fun f f' p h => ?_)
  refine congrArg (fun x => -((u p b : ℤ) • ((u p !b : ℤ) • c p + x)))
    (lift_eq_of_mem_products (fun a ha => ?_) (hs p))
  by_cases h2 : a.2 = b
  · simp only [v, if_pos h2, h _ ha]
  · simp only [v, if_neg h2]

/-- The solutions in both directions are inverse to each other. -/
private theorem exists_algHom_of_triangular : ∃ F : Bool → FreeAlgebra ℤ ι →ₐ[ℤ] FreeAlgebra ℤ ι,
    (∀ b p, FreeAlgebra.lift ℤ (fun a => if a.2 = b then F b (FreeAlgebra.ι ℤ a.1) else
      FreeAlgebra.ι ℤ a.1) (s p) = 0) ∧ ∀ b, (F b).comp (F !b) = AlgHom.id ℤ _ := by
  choose f hf using fun b => (existsUnique_lift_eq_zero hs b (FreeAlgebra.ι ℤ)).exists
  refine ⟨fun b => FreeAlgebra.lift ℤ (f b), fun b p => by simpa using hf b p, fun b => ?_⟩
  refine FreeAlgebra.hom_ext ((existsUnique_lift_eq_zero hs (!b) (f b)).unique (fun p => ?_)
    fun p => ?_)
  · have h1 : (FreeAlgebra.lift ℤ (f b)).comp (FreeAlgebra.lift ℤ fun a : ι × Bool =>
        if a.2 = !b then f (!b) a.1 else FreeAlgebra.ι ℤ a.1) = FreeAlgebra.lift ℤ fun a =>
          if a.2 = !b then FreeAlgebra.lift ℤ (f b) (f (!b) a.1) else f b a.1 := by
      ext a
      by_cases h : a.2 = !b <;> simp [h]
    have h2 := DFunLike.congr_fun h1 (s p)
    rw [AlgHom.comp_apply, hf, map_zero] at h2
    simpa using h2.symm
  · refine Eq.trans (congrArg (fun v => FreeAlgebra.lift ℤ v (s p)) (funext fun a => ?_)) (hf b p)
    obtain ⟨q, b'⟩ := a
    cases b <;> cases b' <;> simp

end Triangular

/-- Matrices that differ from the unit matrix at one place off the diagonal are invertible. -/
theorem isUnit_one_sub_single {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] {i j : ι}
    (h : i ≠ j) (a : A) : IsUnit (1 - Matrix.single i j a) := by
  have h1 : Matrix.single i j a * Matrix.single i j a = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ h.symm _
  refine isUnit_iff_exists.2 ⟨1 + Matrix.single i j a, ?_, ?_⟩
  · rw [sub_mul, one_mul, mul_add, mul_one, h1, add_zero, add_sub_cancel_right]
  · rw [mul_sub, mul_one, add_mul, one_mul, h1, add_zero, add_sub_cancel_right]

namespace StepCounts

variable {n : ℕ} {D : StepCounts n} {N : ℤ}

/-- **The passage of a step.**  The integers of a step through a letter give a twist. -/
theorem IsTriangular.exists_isPassage (h : D.IsTriangular N) (k : ℕ) (g : Fin (n - 1) × Bool) :
    ∃ t, D.IsPassage k g t := by
  obtain ⟨rank, hs⟩ := h.short k g
  choose x y hs using hs
  obtain ⟨F, hF, hF'⟩ := exists_algHom_of_triangular (rank := rank) (s := D.short k g)
    (u := fun p b => if b then y p else x p) fun p => by
      rw [Fintype.sum_bool, add_comm]
      exact hs p
  have hφ (p) : FreeAlgebra.lift ℤ (fun a => if a.2 then FreeAlgebra.ι ℤ a.1 else
      F false (FreeAlgebra.ι ℤ a.1)) (D.short k g p) = 0 := by
    refine Eq.trans (congrArg (fun v => FreeAlgebra.lift ℤ v (D.short k g p)) (funext fun a => ?_))
      (hF false p)
    obtain ⟨q, b⟩ := a
    cases b <;> simp
  have key {p : OffDiag (Fin n)} {x y : ℤˣ} (hp : D.short k g p =
      (x : ℤ) • FreeAlgebra.ι ℤ (p, false) + (y : ℤ) • FreeAlgebra.ι ℤ (p, true)) :
      F false (FreeAlgebra.ι ℤ p) = -((x * y : ℤ) • FreeAlgebra.ι ℤ p) := by
    have h1 := hφ p
    rw [hp] at h1
    simp only [map_add, map_zsmul, FreeAlgebra.lift_ι_apply, Bool.false_eq_true, if_true,
      if_false] at h1
    rw [mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left h1, smul_smul, Int.units_coe_mul_self,
      one_smul]
  have hz (x y : ℤˣ) (z : CordAlg ℤ (Fin n)) (a b c d : ℤ) :
      -((x * (y * a - x * b + (y * c - x * d)) : ℤ) • z) =
        b • z + d • z + (a • -((x * y : ℤ) • z) + c • -((x * y : ℤ) • z)) := by
    have h1 : (x * x : ℤ) = 1 := Int.units_coe_mul_self x
    match_scalars
    linear_combination (b + d) * h1
  obtain ⟨x₁, y₁, h1, ν₁, hν₁⟩ := h.finish k g
  obtain ⟨x₂, y₂, h2, ν₂, hν₂⟩ := h.start k g
  refine ⟨⟨F false,
    1 - Matrix.single (outer g) (inner g) (-((x₁ * ν₁ : ℤ) • FreeAlgebra.ι ℤ (outward g))),
    1 - Matrix.single (inner g) (outer g) (-((x₂ * ν₂ : ℤ) • FreeAlgebra.ι ℤ (inward g)))⟩,
    ?_, hφ, fun j => ?_, fun i => ?_⟩
  · exact Twist.isUnit_of_comp (hF' false) (hF' true) (isUnit_one_sub_single (outer_ne_inner g) _)
      (isUnit_one_sub_single (outer_ne_inner g).symm _)
  · rw [← hν₁ j]
    simp only [Fintype.sum_bool, key h1, if_true, if_false, Bool.false_eq_true]
    rw [hz]
  · rw [← hν₂ i]
    simp only [Fintype.sum_bool, key h2, if_true, if_false, Bool.false_eq_true]
    rw [hz, add_add_add_comm]

/-- Up to products of two cords the passage of a step keeps each cord, up to sign. -/
theorem IsPassage.exists_sign (h : D.IsTriangular N) {k : ℕ} {g : Fin (n - 1) × Bool}
    {t : Twist ℤ (Fin n)} (ht : D.IsPassage k g t) :
    ∃ s : OffDiag (Fin n) → ℤˣ, ∀ (S : Type) [CommRing S] (c : OffDiag (Fin n) → S)
      (p : OffDiag (Fin n)),
      FreeAlgebra.lift ℤ (fun p => c p • (DualNumber.eps : DualNumber S))
        (t.φ (FreeAlgebra.ι ℤ p)) = ((s p : ℤ) • c p) • (DualNumber.eps : DualNumber S) := by
  obtain ⟨rank, hs⟩ := h.short k g
  choose x y hs using hs
  refine ⟨fun p => -(x p * y p), fun S _ c p => ?_⟩
  set E := FreeAlgebra.lift ℤ fun p => c p • (DualNumber.eps : DualNumber S)
  set v : OffDiag (Fin n) × Bool → CordAlg ℤ (Fin n) := fun a =>
    if a.2 then FreeAlgebra.ι ℤ a.1 else t.φ (FreeAlgebra.ι ℤ a.1)
  induction hr : rank p using Nat.strong_induction_on generalizing p with
  | _ r ih =>
    have hv (a : OffDiag (Fin n) × Bool) (ha : rank a.1 < rank p) :
        ∃ e : S, E (v a) = e • DualNumber.eps := by
      obtain ⟨q, b⟩ := a
      cases b
      · exact ⟨_, ih _ (hr ▸ ha) q rfl⟩
      · exact ⟨c q, by simp [v, E]⟩
    have h0 {z} (hz : z ∈ products rank (rank p)) : E (FreeAlgebra.lift ℤ v z) = 0 := by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨w, hw, hw', rfl⟩ := hz
        obtain _ | ⟨a, _ | ⟨b, w⟩⟩ := w
        · simp at hw
        · simp at hw
        · obtain ⟨e, he⟩ := hv a (hw' a (by simp))
          obtain ⟨e', he'⟩ := hv b (hw' b (by simp))
          simp [he, he', ← mul_assoc]
      | zero => simp only [map_zero]
      | add x y _ _ hx hy => simp only [map_add, hx, hy, add_zero]
      | smul n x _ hx => simp only [map_zsmul, hx, smul_zero]
    have h1 := h0 (hs p)
    rw [map_sub, ht.short p, zero_sub] at h1
    simp only [map_neg, map_add, map_zsmul, FreeAlgebra.lift_ι_apply, v, Bool.false_eq_true,
      if_true, if_false, neg_eq_zero] at h1
    have h2 : E (FreeAlgebra.ι ℤ p) = c p • DualNumber.eps := FreeAlgebra.lift_ι_apply _ _
    have h3 := congrArg (fun z => (x p : ℤ) • z) (eq_neg_of_add_eq_zero_left h1)
    simp only [smul_smul, Int.units_coe_mul_self, one_smul, h2] at h3
    rw [h3, smul_neg, smul_smul, ← neg_smul, ← smul_assoc]
    simp

end StepCounts

end KnotContact.Thin

end
