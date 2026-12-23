/-
Closed labellings of the half space by signs are products of loops.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.ToricString

/-!
# Closed labellings are products of loops

The labellings of the edges of `exampleLattice` by signs form a group, those that are closed at all
nodes a subgroup, and the loops of the plaquettes lie in it. They generate it, up to what happens
far away.

## Main results

* `exists_isTrivialAt_mul_prod_loopFlip`: a labelling that is closed at the nodes of a box agrees at
  all sites there with a finite product of loops.
* `exists_eq_prod_loopFlip`: a closed labelling with finitely many signs is a finite product of
  loops.
-/

namespace FurtherTheory.WalkerWang

open HigherFusion.WalkerWang HalfSpaceLattice

/-! ### The cubic edges of a loop -/

/-- The cubic edge by which the visits of a corner go on is that of its second axis. -/
theorem exists_corner_forth_iff (S : HalfSpaceLattice) (p : Point) (u w : Fin 3 × Bool)
    (e : Point × Fin 3) :
    (∃ v ∈ S.cornerVisits p u w, endEdge v.node v.forth = Sum.inl e) ↔
      endEdge ⟨p, S.nodeOf p w⟩ (Sum.inl w) = Sum.inl e := by
  constructor
  · rintro ⟨v, hv, he⟩
    simp only [HalfSpaceLattice.cornerVisits, List.mem_map] at hv
    obtain ⟨t, -, rfl⟩ := hv
    simp only [Visit.node, Visit.forth] at he
    by_cases hq : (if (S.nodeOf p u : ℕ) ≤ S.nodeOf p w then (S.nodeOf p u : ℕ) + t
        else S.nodeOf p u - t) = S.nodeOf p w
    · rw [if_pos hq] at he
      exact he
    · rw [if_neg hq] at he
      cases he
  · intro he
    obtain ⟨v, hv, hn, hf⟩ := cornerVisits_getLast S p u w
    exact ⟨v, List.mem_of_mem_getLast? hv, by rw [hn, hf]; exact he⟩

/-- The cubic edges of the loop of a plaquette are the four sides of its square. -/
theorem exists_forth_eq_inl_iff (S : HalfSpaceLattice) (P : Plaquette) (e : Point × Fin 3) :
    (∃ k, (Sum.inl e : Edge) = endEdge (visit S P k).node (visit S P k).forth) ↔
      e = (P.1, P.2 + 1) ∨ e = (step P.1 (P.2 + 1), P.2 + 2) ∨
        e = (step P.1 (P.2 + 2), P.2 + 1) ∨ e = (P.1, P.2 + 2) := by
  have h : (∃ k, (Sum.inl e : Edge) = endEdge (visit S P k).node (visit S P k).forth) ↔
      ∃ v ∈ S.visits P, endEdge v.node v.forth = Sum.inl e :=
    ⟨fun ⟨k, hk⟩ => ⟨_, List.get_mem _ k, hk.symm⟩, fun ⟨v, hv, he⟩ => by
      obtain ⟨k, hk⟩ := List.mem_iff_get.1 hv
      exact ⟨k, he.symm.trans (congrArg (fun v : Visit => endEdge v.node v.forth) hk.symm)⟩⟩
  rw [h]
  simp only [visits, List.mem_append, or_and_right, exists_or, exists_corner_forth_iff]
  obtain ⟨⟨a, b, c⟩, n⟩ := P
  obtain ⟨⟨x, y, z⟩, d⟩ := e
  fin_cases n <;> simp [endEdge, step, eq_comm, or_assoc]

/-! ### Closed labellings at a point -/

/-- The sign of a labelling at the cubic edge from a point along an axis; there is none below the
boundary plane. -/
def axisSign (f : Edge → ℤˣ) (d : Fin 3) (a b c : ℤ) : ℤˣ :=
  if 0 ≤ c then f (Sum.inl ((a, b, c.toNat), d)) else 1

theorem axisSign_natCast (f : Edge → ℤˣ) (d : Fin 3) (a b : ℤ) (c : ℕ) :
    axisSign f d a b c = f (Sum.inl ((a, b, c), d)) := by
  simp [axisSign]

/-- Three products of signs along a segment on the boundary plane. -/
theorem signs_three : ∀ x₁ x₂ x₃ x₄ x₅ m₀ m₁ : ℤˣ, x₁ * (x₂ * m₀) = 1 → x₃ * (m₁ * m₀) = 1 →
    x₄ * (x₅ * m₁) = 1 → x₃ * x₁ * (x₄ * x₂) * (x₅ * 1) = 1 ∧
      (x₃ = 1 → x₁ = 1 → x₄ = 1 → x₂ = 1 → x₅ = 1 → (1 : ℤˣ) = 1 → m₀ = 1 ∧ m₁ = 1) := by
  decide

set_option synthInstance.maxSize 2000 in
/-- Four products of signs along a segment above the boundary plane. -/
theorem signs_four : ∀ x₁ x₂ x₃ x₄ x₅ x₆ m₀ m₁ m₂ : ℤˣ, x₆ * (x₂ * m₀) = 1 →
    x₁ * (m₁ * m₀) = 1 → x₃ * (m₂ * m₁) = 1 → x₄ * (x₅ * m₂) = 1 →
      x₃ * x₁ * (x₄ * x₂) * (x₅ * x₆) = 1 ∧
      (x₃ = 1 → x₁ = 1 → x₄ = 1 → x₂ = 1 → x₅ = 1 → x₆ = 1 → m₀ = 1 ∧ m₁ = 1 ∧ m₂ = 1) := by
  decide

/-- Where a labelling is closed at all nodes of a point the signs of the cubic edges there multiply
to one, and if all of them are one, so are those of the pieces of the segment. -/
theorem isClosedAt_point {f : Edge → ℤˣ} {a b : ℤ} {c : ℕ}
    (h : ∀ k, IsClosedAt f ⟨(a, b, c), k⟩) :
    axisSign f 0 a b c * axisSign f 0 (a - 1) b c *
          (axisSign f 1 a b c * axisSign f 1 a (b - 1) c) *
        (axisSign f 2 a b c * axisSign f 2 a b (c - 1)) = 1 ∧
      (axisSign f 0 a b c = 1 → axisSign f 0 (a - 1) b c = 1 → axisSign f 1 a b c = 1 →
        axisSign f 1 a (b - 1) c = 1 → axisSign f 2 a b c = 1 → axisSign f 2 a b (c - 1) = 1 →
          ∀ k, f (Sum.inr ⟨(a, b, c), k⟩) = 1) := by
  classical
  have hh : ∀ q (hq : q < nodeCount (a, b, c)),
      ∏ e ∈ intEnds ![1, 2, 3] (decide (c = 0)) q, f (endEdge ⟨(a, b, c), q, hq⟩ e) = 1 :=
    fun q hq => by
      have := h ⟨q, hq⟩
      unfold IsClosedAt at this
      rwa [ends_exampleLattice] at this
  rcases c with - | c
  · have h0 := hh 0 (by simp [nodeCount])
    have h1 := hh 1 (by simp [nodeCount])
    have h2 := hh 2 (by simp [nodeCount])
    rw [show intEnds ![1, 2, 3] (decide (0 = 0)) 0 =
      {Sum.inl (0, false), Sum.inl (1, false), Sum.inr true} by decide +kernel] at h0
    rw [show intEnds ![1, 2, 3] (decide (0 = 0)) 1 =
      {Sum.inl (0, true), Sum.inr true, Sum.inr false} by decide +kernel] at h1
    rw [show intEnds ![1, 2, 3] (decide (0 = 0)) 2 =
      {Sum.inl (1, true), Sum.inl (2, true), Sum.inr false} by decide +kernel] at h2
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      reduceCtorEq, Prod.mk.injEq, Fin.reduceEq, false_and, or_self, not_false_eq_true,
      Finset.prod_singleton, endEdge, Sum.inr.injEq, Bool.true_eq_false] at h0 h1 h2
    simp [nodeCount] at h0 h1 h2
    have e : ∀ (d : Fin 3) (x y : ℤ), axisSign f d x y ((0 : ℕ) : ℤ) = f (Sum.inl ((x, y, 0), d)) :=
      fun d x y => axisSign_natCast f d x y 0
    have e' : axisSign f 2 a b (((0 : ℕ) : ℤ) - 1) = 1 := by simp [axisSign]
    have key : (∀ k, f (Sum.inr ⟨(a, b, 0), k⟩) = 1) ↔
        f (Sum.inr ⟨(a, b, 0), (0 : Fin 2)⟩) = 1 ∧ f (Sum.inr ⟨(a, b, 0), (1 : Fin 2)⟩) = 1 :=
      Fin.forall_fin_two
    rw [e, e, e, e, e, e', key]
    exact signs_three _ _ _ _ _ _ _ h0 h1 h2
  · have h0 := hh 0 (by simp [nodeCount])
    have h1 := hh 1 (by simp [nodeCount])
    have h2 := hh 2 (by simp [nodeCount])
    have h3 := hh 3 (by simp [nodeCount])
    rw [show decide (c + 1 = 0) = false by simp] at h0 h1 h2 h3
    rw [show intEnds ![1, 2, 3] false 0 =
      {Sum.inl (2, false), Sum.inl (1, false), Sum.inr true} by decide +kernel] at h0
    rw [show intEnds ![1, 2, 3] false 1 =
      {Sum.inl (0, false), Sum.inr true, Sum.inr false} by decide +kernel] at h1
    rw [show intEnds ![1, 2, 3] false 2 =
      {Sum.inl (0, true), Sum.inr true, Sum.inr false} by decide +kernel] at h2
    rw [show intEnds ![1, 2, 3] false 3 =
      {Sum.inl (1, true), Sum.inl (2, true), Sum.inr false} by decide +kernel] at h3
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      reduceCtorEq, Prod.mk.injEq, Fin.reduceEq, false_and, or_self, not_false_eq_true,
      Finset.prod_singleton, endEdge, Sum.inr.injEq, Bool.true_eq_false] at h0 h1 h2 h3
    simp [nodeCount] at h0 h1 h2 h3
    have e : ∀ (d : Fin 3) (x y : ℤ), axisSign f d x y ((c + 1 : ℕ) : ℤ) =
        f (Sum.inl ((x, y, c + 1), d)) := fun d x y => axisSign_natCast f d x y (c + 1)
    have e' : axisSign f 2 a b (((c + 1 : ℕ) : ℤ) - 1) = f (Sum.inl ((a, b, c), 2)) := by
      rw [show ((c + 1 : ℕ) : ℤ) - 1 = (c : ℕ) by push_cast; ring, axisSign_natCast]
    have key : (∀ k, f (Sum.inr ⟨(a, b, c + 1), k⟩) = 1) ↔
        f (Sum.inr ⟨(a, b, c + 1), (0 : Fin 3)⟩) = 1 ∧
          f (Sum.inr ⟨(a, b, c + 1), (1 : Fin 3)⟩) = 1 ∧
            f (Sum.inr ⟨(a, b, c + 1), (2 : Fin 3)⟩) = 1 :=
      (Fin.forall_fin_succ (n := 2)).trans (and_congr Iff.rfl Fin.forall_fin_two)
    rw [e, e, e, e, e, e', key]
    exact signs_four _ _ _ _ _ _ _ _ _ h0 h1 h2 h3

/-! ### Products of loops -/

/-- The sign of a family of squares at the square at a point with a given normal axis; there is none
below the boundary plane. -/
def squareSign (σ : Plaquette → ℤˣ) (n : Fin 3) (a b c : ℤ) : ℤˣ :=
  if 0 ≤ c then σ ((a, b, c.toNat), n) else 1

/-- At a cubic edge a product of loops has the product of the signs of the squares that it
bounds. -/
theorem prod_loopFlip_inl {σ : Plaquette → ℤˣ} {F : Finset Plaquette} (hF : ∀ P ∉ F, σ P = 1)
    (e : Point × Fin 3) (T : Finset Plaquette)
    (hT : ∀ P : Plaquette, (e = (P.1, P.2 + 1) ∨ e = (step P.1 (P.2 + 1), P.2 + 2) ∨
        e = (step P.1 (P.2 + 2), P.2 + 1) ∨ e = (P.1, P.2 + 2)) ↔ P ∈ T) :
    (∏ P ∈ F, loopFlip P (σ P)) (Sum.inl e) = ∏ P ∈ T, σ P := by
  classical
  rw [Finset.prod_apply]
  have h : ∀ P ∈ F, loopFlip P (σ P) (Sum.inl e) = if P ∈ T then σ P else 1 := fun P _ => by
    unfold loopFlip
    exact if_congr ((exists_forth_eq_inl_iff exampleLattice P e).trans (hT P)) rfl rfl
  rw [Finset.prod_congr rfl h, Finset.prod_ite_mem]
  exact Finset.prod_subset Finset.inter_subset_right fun P hP hP' =>
    hF P fun h => hP' (Finset.mem_inter.2 ⟨h, hP⟩)

/-- The signs of a product of loops at the three cubic edges from a point. -/
theorem axisSign_prod_loopFlip {σ : Plaquette → ℤˣ} {F : Finset Plaquette}
    (hF : ∀ P ∉ F, σ P = 1) (a b : ℤ) (c : ℕ) :
    axisSign (∏ P ∈ F, loopFlip P (σ P)) 0 a b c =
        squareSign σ 1 a b c * squareSign σ 1 a b (c - 1) *
          (squareSign σ 2 a b c * squareSign σ 2 a (b - 1) c) ∧
      axisSign (∏ P ∈ F, loopFlip P (σ P)) 1 a b c =
        squareSign σ 2 a b c * squareSign σ 2 (a - 1) b c *
          (squareSign σ 0 a b c * squareSign σ 0 a b (c - 1)) ∧
      axisSign (∏ P ∈ F, loopFlip P (σ P)) 2 a b c =
        squareSign σ 0 a b c * squareSign σ 0 a (b - 1) c *
          (squareSign σ 1 a b c * squareSign σ 1 (a - 1) b c) := by
  classical
  have hs : ∀ (n : Fin 3) (x y : ℤ) (z : ℕ), squareSign σ n x y z = σ ((x, y, z), n) :=
    fun n x y z => by simp [squareSign]
  have hne : ∀ x : ℤ, x ≠ x - 1 := fun x => by omega
  simp only [axisSign_natCast, hs]
  rcases c with - | c
  · have h0 : ∀ (n : Fin 3) (x y : ℤ), squareSign σ n x y (((0 : ℕ) : ℤ) - 1) = 1 :=
      fun n x y => by simp [squareSign]
    refine ⟨?_, ?_, ?_⟩
    · rw [prod_loopFlip_inl hF _ {((a, b, 0), 1), ((a, b, 0), 2), ((a, b - 1, 0), 2)}, h0,
        Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp [hne]),
        Finset.prod_singleton]
      · simp only [mul_one]
      · rintro ⟨⟨x, y, z⟩, n⟩
        fin_cases n <;> simp [step] <;> omega
    · rw [prod_loopFlip_inl hF _ {((a, b, 0), 2), ((a - 1, b, 0), 2), ((a, b, 0), 0)}, h0,
        Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp), Finset.prod_singleton]
      · simp only [mul_one, mul_assoc]
      · rintro ⟨⟨x, y, z⟩, n⟩
        fin_cases n <;> simp [step] <;> omega
    · rw [prod_loopFlip_inl hF _ {((a, b, 0), 0), ((a, b - 1, 0), 0), ((a, b, 0), 1),
        ((a - 1, b, 0), 1)}, Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp [hne]),
        Finset.prod_insert (by simp [hne]), Finset.prod_singleton]
      · simp only [mul_assoc]
      · rintro ⟨⟨x, y, z⟩, n⟩
        fin_cases n <;> simp [step] <;> omega
  · have h0 : ∀ (n : Fin 3) (x y : ℤ),
        squareSign σ n x y (((c + 1 : ℕ) : ℤ) - 1) = σ ((x, y, c), n) := fun n x y => by
      rw [show ((c + 1 : ℕ) : ℤ) - 1 = (c : ℕ) by push_cast; ring, hs]
    refine ⟨?_, ?_, ?_⟩
    · rw [prod_loopFlip_inl hF _ {((a, b, c + 1), 1), ((a, b, c), 1), ((a, b, c + 1), 2),
        ((a, b - 1, c + 1), 2)}, h0, Finset.prod_insert (by simp [hne]),
        Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp [hne]),
        Finset.prod_singleton]
      · simp only [mul_assoc]
      · rintro ⟨⟨x, y, z⟩, n⟩
        fin_cases n <;> simp [step] <;> omega
    · rw [prod_loopFlip_inl hF _ {((a, b, c + 1), 2), ((a - 1, b, c + 1), 2), ((a, b, c + 1), 0),
        ((a, b, c), 0)}, h0, Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp),
        Finset.prod_insert (by simp), Finset.prod_singleton]
      · simp only [mul_assoc]
      · rintro ⟨⟨x, y, z⟩, n⟩
        fin_cases n <;> simp [step] <;> omega
    · rw [prod_loopFlip_inl hF _ {((a, b, c + 1), 0), ((a, b - 1, c + 1), 0), ((a, b, c + 1), 1),
        ((a - 1, b, c + 1), 1)}, Finset.prod_insert (by simp [hne]),
        Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp [hne]),
        Finset.prod_singleton]
      · simp only [mul_assoc]
      · rintro ⟨⟨x, y, z⟩, n⟩
        fin_cases n <;> simp [step] <;> omega

/-- Signs multiply edge by edge. -/
theorem axisSign_mul (f g : Edge → ℤˣ) (d : Fin 3) (a b c : ℤ) :
    axisSign (f * g) d a b c = axisSign f d a b c * axisSign g d a b c := by
  unfold axisSign
  split_ifs <;> simp

/-- A finite family of signs of squares is a product of loops: it gives each cubic edge the product
of the signs of the squares that it bounds. -/
theorem exists_prod_loopFlip {σ : Plaquette → ℤˣ} {R : Finset Plaquette}
    (hR : ∀ P ∉ R, σ P = 1) :
    ∃ F : Finset Plaquette, (∀ P ∈ F, P ∈ R) ∧
      ∏ P ∈ F, loopFlip P (-1) = ∏ P ∈ F, loopFlip P (σ P) ∧ ∀ P ∉ F, σ P = 1 := by
  classical
  refine ⟨R.filter fun P => σ P = -1, fun P hP => (Finset.mem_filter.1 hP).1,
    Finset.prod_congr rfl fun P hP => by rw [(Finset.mem_filter.1 hP).2], fun P hP => ?_⟩
  by_cases h : P ∈ R
  · exact (Int.units_eq_one_or _).resolve_right fun h' => hP (Finset.mem_filter.2 ⟨h, h'⟩)
  · exact hR P h

/-- A product of signs over an interval, less one. -/
theorem prod_Ioc_mul_prod_Ioc_pred (g : ℤ → ℤˣ) {A a : ℤ} (h : A < a) :
    (∏ x ∈ Finset.Ioc A a, g x) * ∏ x ∈ Finset.Ioc A (a - 1), g x = g a := by
  have : Finset.Ioc A a = insert a (Finset.Ioc A (a - 1)) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [this, Finset.prod_insert (by simp), mul_assoc, Int.units_mul_self, mul_one]

/-- A labelling without signs at the cubic edges and the pieces of a point is trivial at the sites
there. -/
theorem isTrivialAt_of_axisSign {φ : Edge → ℤˣ} {Q : Finset Point}
    (h : ∀ a b c, ((a, b, c) : Point) ∈ Q →
      ((axisSign φ 0 a b c = 1 ∧ axisSign φ 0 (a - 1) b c = 1) ∧
        (axisSign φ 1 a b c = 1 ∧ axisSign φ 1 a (b - 1) c = 1) ∧
          axisSign φ 2 a b c = 1 ∧ axisSign φ 2 a b (c - 1) = 1) ∧
        ∀ k, φ (Sum.inr ⟨(a, b, c), k⟩) = 1) (y : Site) (hy : sitePoint y ∈ Q) :
    IsTrivialAt φ y := by
  rcases y with (⟨⟨a, b, c⟩, d⟩ | ⟨⟨a, b, c⟩, k⟩) | ⟨⟨a, b, c⟩, q⟩
  · obtain ⟨⟨⟨e₀, -⟩, ⟨e₁, -⟩, e₂, -⟩, -⟩ := h a b c hy
    rw [axisSign_natCast] at e₀ e₁ e₂
    fin_cases d
    exacts [e₀, e₁, e₂]
  · exact (h a b c hy).2 k
  · obtain ⟨⟨⟨e₀, e₀'⟩, ⟨e₁, e₁'⟩, e₂, e₂'⟩, hk⟩ := h a b c hy
    rw [axisSign_natCast] at e₀ e₀' e₁ e₁' e₂
    rintro (⟨d, _ | _⟩ | t) he
    · have he' : HasAxis (a, b, c) (d, false) := by
        simp only [ends, Finset.mem_filter] at he
        exact he.2.1
      fin_cases d
      · exact e₀'
      · exact e₁'
      · have hc : c ≠ 0 := fun hc => he' ⟨rfl, hc⟩
        obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
        rw [show ((c.succ : ℕ) : ℤ) - 1 = (c : ℕ) by push_cast; ring, axisSign_natCast] at e₂'
        exact e₂'
    · fin_cases d
      exacts [e₀, e₁, e₂]
    · exact hk _

/-- The step of the induction along the first axis. -/
theorem signs_step {z p q r s t u x₁ x₂ x₃ x₄ : ℤˣ}
    (h : z * (p * q * (r * s * (t * u))) * (x₁ * x₂) * (x₃ * x₄) = 1) :
    x₃ * p * (x₄ * q) * (x₁ * r * s * (x₂ * t * u)) = z := by
  have h' : z * (x₃ * p * (x₄ * q) * (x₁ * r * s * (x₂ * t * u))) = 1 := by
    rw [← h]
    ac_rfl
  rw [← one_mul (x₃ * p * _ * _), ← Int.units_mul_self z, mul_assoc, h', mul_one]

/-- **A labelling that is closed on a box is there a product of loops.** -/
theorem exists_isTrivialAt_mul_prod_loopFlip {f : Edge → ℤˣ} {u v : Point}
    (hf : ∀ x : Node, x.1 ∈ Finset.Icc u v → IsClosedAt f x) :
    ∃ F : Finset Plaquette, ∀ y : Site, sitePoint y ∈ Finset.Icc u v →
      IsTrivialAt (f * ∏ P ∈ F, loopFlip P (-1)) y := by
  classical
  obtain ⟨u₁, u₂, u₃⟩ := u
  obtain ⟨v₁, v₂, v₃⟩ := v
  have hmem : ∀ a b c, ((a, b, c) : Point) ∈ Finset.Icc ((u₁, u₂, u₃) : Point) (v₁, v₂, v₃) ↔
      (u₁ ≤ a ∧ a ≤ v₁) ∧ (u₂ ≤ b ∧ b ≤ v₂) ∧ u₃ ≤ c ∧ c ≤ v₃ := fun a b c => by
    simp only [Finset.mem_Icc, Prod.mk_le_mk]
    tauto
  -- the signs of the squares
  let s₁ : ℤ → ℤ → ℤ → ℤˣ := fun a b c => ∏ x ∈ Finset.Ioc (u₁ - 1) a, axisSign f 2 x b c
  let s₂ : ℤ → ℤ → ℤ → ℤˣ := fun a b c => (∏ x ∈ Finset.Ioc (u₁ - 1) a, axisSign f 1 x b c) *
    ∏ y ∈ Finset.Ioc (u₂ - 1) b, axisSign f 0 (u₁ - 1) y c
  let σ : Plaquette → ℤˣ := fun P =>
    if (u₁ - 1 ≤ P.1.1 ∧ P.1.1 ≤ v₁) ∧ (u₂ - 1 ≤ P.1.2.1 ∧ P.1.2.1 ≤ v₂) ∧ P.1.2.2 ≤ v₃ then
      if P.2 = 1 then s₁ P.1.1 P.1.2.1 P.1.2.2 else if P.2 = 2 then s₂ P.1.1 P.1.2.1 P.1.2.2 else 1
    else 1
  obtain ⟨F, -, hF, hσ⟩ := exists_prod_loopFlip (σ := σ)
    (R := Finset.Icc ((u₁ - 1, u₂ - 1, 0) : Point) (v₁, v₂, v₃) ×ˢ Finset.univ) fun P hP => by
      refine if_neg fun h => hP ?_
      obtain ⟨⟨a, b, c⟩, n⟩ := P
      simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_Icc, Prod.mk_le_mk]
      simp only at h
      omega
  refine ⟨F, ?_⟩
  set g := ∏ P ∈ F, loopFlip P (-1) with hg
  have hlow : ∀ (h : Edge → ℤˣ) (d : Fin 3) (a b c : ℤ), c < 0 → axisSign h d a b c = 1 :=
    fun h d a b c hc => if_neg (not_le.2 hc)
  have hs₀ : ∀ a b c, squareSign σ 0 a b c = 1 := fun a b c => by
    simp [squareSign, σ]
  have hs₁ : ∀ a b c : ℤ, u₁ - 1 ≤ a → a ≤ v₁ → u₂ - 1 ≤ b → b ≤ v₂ → c ≤ v₃ →
      squareSign σ 1 a b c = s₁ a b c := fun a b c h₁ h₂ h₃ h₄ h₅ => by
    by_cases hc : 0 ≤ c
    · lift c to ℕ using hc
      simp only [squareSign, Int.natCast_nonneg, if_true, Int.toNat_natCast, σ]
      exact if_pos ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, by exact_mod_cast h₅⟩
    · simp only [squareSign, if_neg hc, s₁, hlow f _ _ _ c (not_le.1 hc), Finset.prod_const_one]
  have hs₂ : ∀ a b c : ℤ, u₁ - 1 ≤ a → a ≤ v₁ → u₂ - 1 ≤ b → b ≤ v₂ → c ≤ v₃ →
      squareSign σ 2 a b c = s₂ a b c := fun a b c h₁ h₂ h₃ h₄ h₅ => by
    by_cases hc : 0 ≤ c
    · lift c to ℕ using hc
      simp only [squareSign, Int.natCast_nonneg, if_true, Int.toNat_natCast, σ]
      exact if_pos ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, by exact_mod_cast h₅⟩
    · simp only [squareSign, if_neg hc, s₂, hlow f _ _ _ c (not_le.1 hc), Finset.prod_const_one,
        mul_one]
  -- the signs of the edges
  have h₂ : ∀ a b c : ℤ, u₁ ≤ a → a ≤ v₁ → u₂ ≤ b → b ≤ v₂ → c ≤ v₃ →
      axisSign g 2 a b c = axisSign f 2 a b c := fun a b c h₁ h₂ h₃ h₄ h₅ => by
    by_cases hc : 0 ≤ c
    · lift c to ℕ using hc
      rw [hF, (axisSign_prod_loopFlip hσ a b c).2.2, hs₀, hs₀,
        hs₁ _ _ _ (by omega) h₂ (by omega) h₄ h₅,
        hs₁ _ _ _ (by omega) (by omega) (by omega) h₄ h₅, one_mul, one_mul]
      exact prod_Ioc_mul_prod_Ioc_pred (fun x => axisSign f 2 x b c) (by omega)
    · rw [hlow _ _ _ _ _ (not_le.1 hc), hlow _ _ _ _ _ (not_le.1 hc)]
  have h₁ : ∀ (a b : ℤ) (c : ℕ), u₁ ≤ a → a ≤ v₁ → u₂ - 1 ≤ b → b ≤ v₂ → c ≤ v₃ →
      axisSign g 1 a b c = axisSign f 1 a b c := fun a b c h₁ h₂ h₃ h₄ h₅ => by
    have h₅' : (c : ℤ) ≤ v₃ := by exact_mod_cast h₅
    rw [hF, (axisSign_prod_loopFlip hσ a b c).2.1, hs₀, hs₀,
      hs₂ _ _ _ (by omega) h₂ h₃ h₄ h₅', hs₂ _ _ _ (by omega) (by omega) h₃ h₄ h₅', mul_one,
      mul_one, mul_mul_mul_comm, Int.units_mul_self, mul_one]
    exact prod_Ioc_mul_prod_Ioc_pred (fun x => axisSign f 1 x b c) (by omega)
  have h₀ : ∀ (b : ℤ) (c : ℕ), u₂ ≤ b → b ≤ v₂ → u₃ ≤ c → c ≤ v₃ → ∀ a : ℤ, u₁ - 1 ≤ a → a ≤ v₁ →
      axisSign g 0 a b c = axisSign f 0 a b c := fun b c h₃ h₄ h₅ h₆ a ha => by
    have h₆' : (c : ℤ) ≤ v₃ := by exact_mod_cast h₆
    have hval : ∀ a : ℤ, u₁ - 1 ≤ a → a ≤ v₁ → axisSign g 0 a b c =
        s₁ a b c * s₁ a b (c - 1) * (s₂ a b c * s₂ a (b - 1) c) := fun a h₁ h₂ => by
      rw [hF, (axisSign_prod_loopFlip hσ a b c).1, hs₁ _ _ _ h₁ h₂ (by omega) h₄ h₆',
        hs₁ _ _ _ h₁ h₂ (by omega) h₄ (by omega), hs₂ _ _ _ h₁ h₂ (by omega) h₄ h₆',
        hs₂ _ _ _ h₁ h₂ (by omega) (by omega) h₆']
    induction a, ha using Int.leInduction with
    | base =>
      intro h
      rw [hval _ le_rfl h]
      simp only [s₁, s₂, Finset.Ioc_self, Finset.prod_empty, one_mul]
      exact prod_Ioc_mul_prod_Ioc_pred (fun y => axisSign f 0 (u₁ - 1) y c) (by omega)
    | succ a ha ih =>
      intro h
      have ih := ih (by omega)
      have hsucc : ∀ k : ℤ → ℤˣ, ∏ x ∈ Finset.Ioc (u₁ - 1) (a + 1), k x =
          k (a + 1) * ∏ x ∈ Finset.Ioc (u₁ - 1) a, k x := fun k => by
        have := prod_Ioc_mul_prod_Ioc_pred k (show u₁ - 1 < a + 1 by omega)
        rw [add_sub_cancel_right] at this
        rw [← this, mul_assoc, Int.units_mul_self, mul_one]
      have hcl := (isClosedAt_point fun k => hf ⟨(a + 1, b, c), k⟩
        ((hmem _ _ _).2 ⟨⟨by omega, h⟩, ⟨h₃, h₄⟩, h₅, h₆⟩)).1
      rw [add_sub_cancel_right, ← ih, hval _ ha (by omega)] at hcl
      rw [hval _ (by omega) h]
      simp only [s₁, s₂, hsucc] at hcl ⊢
      exact signs_step hcl
  -- the remaining signs
  have hclosed : ∀ x : Node, IsClosedAt g x := fun x =>
    Finset.prod_induction _ (IsClosedAt · x) (fun _ _ h h' => h.mul h')
      (Finset.prod_eq_one fun _ _ => rfl) fun P _ => prod_loopFlip P _ x
  have key : ∀ a b c, ((a, b, c) : Point) ∈ Finset.Icc ((u₁, u₂, u₃) : Point) (v₁, v₂, v₃) →
      ((axisSign (f * g) 0 a b c = 1 ∧ axisSign (f * g) 0 (a - 1) b c = 1) ∧
        (axisSign (f * g) 1 a b c = 1 ∧ axisSign (f * g) 1 a (b - 1) c = 1) ∧
          axisSign (f * g) 2 a b c = 1 ∧ axisSign (f * g) 2 a b (c - 1) = 1) ∧
        ∀ k, (f * g) (Sum.inr ⟨(a, b, c), k⟩) = 1 := fun a b c hp => by
    obtain ⟨⟨k₁, k₂⟩, ⟨k₃, k₄⟩, k₅, k₆⟩ := (hmem a b c).1 hp
    have hone : ∀ (d : Fin 3) (x y z : ℤ), axisSign g d x y z = axisSign f d x y z →
        axisSign (f * g) d x y z = 1 := fun d x y z h => by
      rw [axisSign_mul, h, Int.units_mul_self]
    have e₀ := hone _ _ _ _ (h₀ b c k₃ k₄ k₅ k₆ a (by omega) k₂)
    have e₀' := hone _ _ _ _ (h₀ b c k₃ k₄ k₅ k₆ (a - 1) (by omega) (by omega))
    have e₁ := hone _ _ _ _ (h₁ a b c k₁ k₂ (by omega) k₄ k₆)
    have e₁' := hone _ _ _ _ (h₁ a (b - 1) c k₁ k₂ (by omega) (by omega) k₆)
    have e₂ := hone _ _ _ _ (h₂ a b c k₁ k₂ k₃ k₄ (by omega))
    have e₂' := hone _ _ _ _ (h₂ a b (c - 1) k₁ k₂ k₃ k₄ (by omega))
    exact ⟨⟨⟨e₀, e₀'⟩, ⟨e₁, e₁'⟩, e₂, e₂'⟩,
      (isClosedAt_point fun k => (hf _ hp).mul (hclosed _)).2 e₀ e₀' e₁ e₁' e₂ e₂'⟩
  exact isTrivialAt_of_axisSign key

/-! ### Labellings with finitely many signs -/

/-- A telescoping product of signs. -/
theorem prod_Ioc_mul_pred (k : ℤ → ℤˣ) {A B : ℤ} (h : A ≤ B) :
    ∏ x ∈ Finset.Ioc A B, k x * k (x - 1) = k A * k B := by
  induction B, h using Int.leInduction with
  | base => simp [Int.units_mul_self]
  | succ B hB ih =>
    have : Finset.Ioc A (B + 1) = insert (B + 1) (Finset.Ioc A B) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [this, Finset.prod_insert (by simp), ih, add_sub_cancel_right, mul_comm (k A), ← mul_assoc,
      mul_assoc (k (B + 1)), Int.units_mul_self, mul_one, mul_comm]

/-- The step of the induction on the boundary plane. -/
theorem signs_floor {z p q r s : ℤˣ} (h : z * (p * q) * (r * p * (s * q)) = 1) : r * s = z := by
  rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at h
  rw [← mul_one z, ← Int.units_mul_self (p * q), ← mul_assoc z, h]
  rw [show r * p * (s * q) * (p * q) = r * s * (p * q * (p * q)) by ac_rfl, Int.units_mul_self,
    mul_one]

/-- **A closed labelling with finitely many signs is a product of loops.** -/
theorem exists_eq_prod_loopFlip {f : Edge → ℤˣ} (hfin : {e | f e ≠ 1}.Finite)
    (hf : ∀ x, IsClosedAt f x) : ∃ F : Finset Plaquette, f = ∏ P ∈ F, loopFlip P (-1) := by
  classical
  -- a bound for the signs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ (d : Fin 3) (a b c : ℤ),
      (a ≤ -N ∨ N ≤ a) ∨ (b ≤ -N ∨ N ≤ b) ∨ N ≤ c → axisSign f d a b c = 1 := by
    refine ⟨∑ e ∈ hfin.toFinset, (((sitePoint (Sum.inl e)).1.natAbs +
      (sitePoint (Sum.inl e)).2.1.natAbs + (sitePoint (Sum.inl e)).2.2) + 1), fun d a b c h => ?_⟩
    by_contra hne
    have hc : 0 ≤ c := by
      by_contra hc
      exact hne (if_neg hc)
    lift c to ℕ using hc
    rw [axisSign_natCast] at hne
    have hle := Finset.single_le_sum (f := fun e : Edge => (((sitePoint (Sum.inl e)).1.natAbs +
      (sitePoint (Sum.inl e)).2.1.natAbs + (sitePoint (Sum.inl e)).2.2) + 1))
      (fun _ _ => Nat.zero_le _) (hfin.mem_toFinset.2 hne)
    simp only [sitePoint] at hle h
    omega
  -- the signs above an edge, and those of a half line on the boundary plane
  let col : Fin 3 → ℤ → ℤ → ℤ → ℤˣ := fun d a b c => ∏ h ∈ Finset.Ioc c N, axisSign f d a b h
  let floor : ℤ → ℤ → ℤˣ := fun a b => ∏ x ∈ Finset.Ioc (-(N : ℤ)) a, col 1 x b (-1)
  have hout : ∀ (d : Fin 3) (a b c : ℤ), (a ≤ -N ∨ N ≤ a) ∨ (b ≤ -N ∨ N ≤ b) ∨ N ≤ c →
      col d a b c = 1 :=
    fun d a b c h => Finset.prod_eq_one fun x hx => by
      rw [Finset.mem_Ioc] at hx
      exact hN _ _ _ _ (by omega)
  have hpred : ∀ d a b c, col d a b c * col d a b (c - 1) = axisSign f d a b c := fun d a b c => by
    by_cases hc : c ≤ N
    · have : Finset.Ioc (c - 1) (N : ℤ) = insert c (Finset.Ioc c N) := by
        ext x
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      simp only [col]
      rw [this, Finset.prod_insert (by simp), mul_left_comm, Int.units_mul_self, mul_one]
    · rw [hout _ _ _ _ (by omega), hout _ _ _ _ (by omega), hN _ _ _ _ (by omega), mul_one]
  have hcol : ∀ a b c, -1 ≤ c → col 0 a b c * col 0 (a - 1) b c *
      (col 1 a b c * col 1 a (b - 1) c) = axisSign f 2 a b c := fun a b c hc => by
    by_cases hcN : c ≤ N
    · rw [← mul_one (axisSign f 2 a b c), ← hN 2 a b N (by omega),
        ← prod_Ioc_mul_pred (fun h => axisSign f 2 a b h) hcN]
      simp only [col, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun h hh => ?_
      rw [Finset.mem_Ioc] at hh
      have h0 : 0 ≤ h := by omega
      lift h to ℕ using h0
      have := (isClosedAt_point fun k => hf ⟨(a, b, h), k⟩).1
      rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at this
      exact this
    · rw [hout _ _ _ _ (by omega), hout _ _ _ _ (by omega), hout _ _ _ _ (by omega),
        hout _ _ _ _ (by omega), hN _ _ _ _ (by omega)]
      rfl
  have hfloor₁ : ∀ a b, floor a b * floor (a - 1) b = col 1 a b (-1) := fun a b => by
    by_cases ha : -(N : ℤ) < a
    · exact prod_Ioc_mul_prod_Ioc_pred (fun x => col 1 x b (-1)) ha
    · simp only [floor]
      rw [Finset.Ioc_eq_empty (by omega), Finset.Ioc_eq_empty (by omega), hout _ _ _ _ (by omega)]
      rfl
  have hfloor₀ : ∀ a b, floor a b * floor a (b - 1) = col 0 a b (-1) := fun a b => by
    by_cases ha : -(N : ℤ) ≤ a
    · induction a, ha using Int.leInduction with
      | base =>
        simp only [floor]
        rw [Finset.Ioc_self, hout _ _ _ _ (by omega)]
        rfl
      | succ a ha ih =>
        have h := hfloor₁ (a + 1) b
        have h' := hfloor₁ (a + 1) (b - 1)
        have hc := hcol (a + 1) b (-1) le_rfl
        rw [add_sub_cancel_right] at h h' hc
        rw [← h, ← h', ← ih, show axisSign f 2 (a + 1) b (-1) = 1 from if_neg (by omega)] at hc
        exact signs_floor hc
    · simp only [floor]
      rw [Finset.Ioc_eq_empty (by omega), hout _ _ _ _ (by omega)]
      rfl
  have hfloor : ∀ a b, (N : ℤ) ≤ a → floor a b = 1 := fun a b ha => by
    have hlow : ∀ b : ℤ, b ≤ -N → floor a b = 1 := fun b hb =>
      Finset.prod_eq_one fun x _ => hout _ _ _ _ (by omega)
    by_cases hb : -(N : ℤ) ≤ b
    · induction b, hb using Int.leInduction with
      | base => exact hlow _ le_rfl
      | succ b hb ih =>
        have h := hfloor₀ a (b + 1)
        rwa [add_sub_cancel_right, ih, mul_one, hout _ _ _ _ (by omega)] at h
    · exact hlow b (by omega)
  -- the squares
  let σ : Plaquette → ℤˣ := fun P =>
    if P.2 = 0 then col 1 P.1.1 P.1.2.1 P.1.2.2 else if P.2 = 1 then col 0 P.1.1 P.1.2.1 P.1.2.2
    else if P.1.2.2 = 0 then floor P.1.1 P.1.2.1 else 1
  have hfloor' : ∀ a b : ℤ, a ≤ -N ∨ (b ≤ -N ∨ N ≤ b) → floor a b = 1 := fun a b h =>
    Finset.prod_eq_one fun x hx => by
      rw [Finset.mem_Ioc] at hx
      exact hout _ _ _ _ (by omega)
  obtain ⟨F, -, hF, hσ⟩ := exists_prod_loopFlip (σ := σ)
    (R := Finset.Icc ((-(N : ℤ), -(N : ℤ), 0) : Point) ((N : ℤ), (N : ℤ), N) ×ˢ Finset.univ)
    fun P hP => by
      obtain ⟨⟨a, b, c⟩, n⟩ := P
      simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_Icc, Prod.mk_le_mk] at hP
      simp only [σ]
      split_ifs with h₁ h₂ h₃
      · exact hout _ _ _ _ (by omega)
      · exact hout _ _ _ _ (by omega)
      · by_cases ha : (N : ℤ) ≤ a
        · exact hfloor a b ha
        · exact hfloor' a b (by omega)
      · rfl
  refine ⟨F, ?_⟩
  set g := ∏ P ∈ F, loopFlip P (-1) with hg
  have hs₀ : ∀ (a b : ℤ) (c : ℕ), squareSign σ 0 a b c = col 1 a b c := fun a b c => by
    simp [squareSign, σ]
  have hs₁ : ∀ (a b : ℤ) (c : ℕ), squareSign σ 1 a b c = col 0 a b c := fun a b c => by
    simp [squareSign, σ]
  have hs₂ : ∀ (a b : ℤ) (c : ℕ), squareSign σ 2 a b c = if c = 0 then floor a b else 1 :=
    fun a b c => by simp [squareSign, σ]
  have hsucc : ∀ c : ℕ, ((c + 1 : ℕ) : ℤ) - 1 = (c : ℕ) := fun c => by push_cast; ring
  have hbelow : ∀ (n : Fin 3) (a b : ℤ), squareSign σ n a b (((0 : ℕ) : ℤ) - 1) = 1 :=
    fun n a b => by simp [squareSign]
  have key : ∀ (d : Fin 3) (a b : ℤ) (c : ℕ), axisSign g d a b c = axisSign f d a b c := by
    intro d a b c
    obtain ⟨k₀, k₁, k₂⟩ := axisSign_prod_loopFlip hσ a b c
    rw [← hF] at k₀ k₁ k₂
    fin_cases d
    · refine k₀.trans ?_
      rw [hs₁, hs₂, hs₂]
      rcases c with - | c
      · rw [hbelow, if_pos rfl, if_pos rfl, hfloor₀, mul_one]
        exact hpred 0 a b 0
      · have h := hpred 0 a b ((c + 1 : ℕ) : ℤ)
        rw [hsucc] at h
        rw [if_neg (Nat.succ_ne_zero c), if_neg (Nat.succ_ne_zero c), hsucc, hs₁, mul_one, mul_one]
        exact h
    · refine k₁.trans ?_
      rw [hs₀, hs₂, hs₂]
      rcases c with - | c
      · rw [hbelow, if_pos rfl, if_pos rfl, hfloor₁, mul_one, mul_comm]
        exact hpred 1 a b 0
      · have h := hpred 1 a b ((c + 1 : ℕ) : ℤ)
        rw [hsucc] at h
        rw [if_neg (Nat.succ_ne_zero c), if_neg (Nat.succ_ne_zero c), hsucc, hs₀, mul_one, one_mul]
        exact h
    · refine k₂.trans ?_
      rw [hs₀, hs₀, hs₁, hs₁, mul_comm]
      exact hcol a b c (by omega)
  -- the labelling and the product agree
  have hone : ∀ (d : Fin 3) (a b c : ℤ), axisSign (f * g) d a b c = 1 := fun d a b c => by
    by_cases hc : 0 ≤ c
    · lift c to ℕ using hc
      rw [axisSign_mul, key, Int.units_mul_self]
    · exact if_neg hc
  have hclosed : ∀ x : Node, IsClosedAt g x := fun x =>
    Finset.prod_induction _ (IsClosedAt · x) (fun _ _ h h' => h.mul h')
      (Finset.prod_eq_one fun _ _ => rfl) fun P _ => prod_loopFlip P _ x
  have hfg : f * g = 1 := funext fun e => by
    rcases e with ⟨⟨a, b, c⟩, d⟩ | ⟨⟨a, b, c⟩, k⟩
    · exact (axisSign_natCast _ _ _ _ _).symm.trans (hone d a b c)
    · exact (isClosedAt_point fun k => (hf _).mul (hclosed _)).2 (hone _ _ _ _) (hone _ _ _ _)
        (hone _ _ _ _) (hone _ _ _ _) (hone _ _ _ _) (hone _ _ _ _) k
  exact funext fun e => by
    have := congrFun hfg e
    rw [Pi.mul_apply, Pi.one_apply, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at this
    exact this

end FurtherTheory.WalkerWang
