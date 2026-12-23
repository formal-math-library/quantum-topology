/-
The virtual class of the fixed maps with discs if the circle fixes smoothings of nodes.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BorderedFixedPart
import Canon.Lemmas.GromovWitten.FixedMaps.LocusGlue

/-!
# The virtual class and the fixed smoothings of nodes

Let `u : (Σ, ∂Σ) → (X, L)` be a stable map to the resolved conifold and the brane of a torus knot
that the circle fixes.  In weight `0` the virtual tangent space of the space of stable maps at `u`
is `TF + N - H¹(Σ)` (`GromovWitten.FixedMaps.joinTangent_weight_zero`), in which `F` is the space of
the fixed maps and `N` consists of the smoothings of nodes at discs that the circle fixes.  So the
virtual class of `F` is the Euler class of the obstructions minus `N`.

The circle fixes the smoothing of the node at a disc of winding `μ` only if a cover of degree
`(P + Q) μ` ends there.  Then it fixes two obstructions of this cover.  So either `N` is `0`, or the
rank of the difference is positive.  As both bundles are trivial, its Euler class is `0`, like that
of the obstructions.

## Main results

* `GromovWitten.FixedMaps.NumberedGraph.pullback_glueLocus_locusVirtualClass_eq_of_sum`
-/

open Finset FurtherTheory FurtherNotions GromovWitten.TorusKnotBrane StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)
open StableMappingClass.Recon (isEvenClass_of_isPureDegree)

/-- A polynomial over a complex algebra is determined by its values at the complex numbers. -/
theorem eq_of_eval_algebraMap {A : Type*} [CommRing A] [Algebra ℂ A] {p q : Polynomial A}
    (h : ∀ z : ℂ, p.eval (algebraMap ℂ A z) = q.eval (algebraMap ℂ A z)) : p = q := by
  rw [← sub_eq_zero]
  obtain _ | _ := subsingleton_or_nontrivial A
  · exact Subsingleton.elim _ _
  by_contra h0
  have h1 (i : ℕ) := Polynomial.monic_X_sub_C (algebraMap ℂ A i)
  refine (Polynomial.monic_prod_of_monic (range ((p - q).natDegree + 1)) _
    fun i _ => h1 i).not_dvd_of_natDegree_lt h0 ?_ (prod_dvd_of_coprime (fun i _ j _ hij =>
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_) fun i _ => Polynomial.dvd_iff_isRoot.2 ?_)
  · rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => h1 i]
    simp only [Polynomial.natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
    exact Nat.lt_succ_self _
  · rw [← map_sub]
    exact (IsUnit.mk0 _ (sub_ne_zero.2 (Nat.cast_injective.ne hij))).map _
  · rw [Polynomial.IsRoot, Polynomial.eval_sub, h, sub_self]

/-! ### Tensor products with a line -/

namespace TorusBundle

variable {V : Type} {g n : V → ℕ} (B : TorusBundle g n) (hg : ∀ v, 2 < 2 * g v + n v) (z : ℂ)

theorem twist_zero : B.twist 0 = B :=
  congrArg (fun w => { B with weight := w }) (funext fun i => add_zero (B.weight i))

/-- The Euler class of the tensor product with a line of weight `z` is a polynomial in `z`. -/
theorem exists_eulerClass_twist : ∃ p : Polynomial (evenRing (∀ v, Moduli (g v) (n v))), ∀ z : ℂ,
    (B.twist z).eulerClass hg = p.eval (algebraMap ℂ _ z) := by
  refine ⟨∏ i, ∑ j ∈ range (Fintype.card (B.coord i) + 1),
    Polynomial.C (evenPullback ⟨fun x => x (B.vertex i), continuous_apply _⟩
      ⟨((B.bundle i).eulerPolynomial (fun _ => one_pos) (hg (B.vertex i))).coeff j,
        isEvenClass_of_isPureDegree (even_two_mul _)
          ((B.bundle i).isPureDegree_coeff_eulerPolynomial (fun _ => one_pos) _ j)⟩) *
      (Polynomial.C (algebraMap ℂ _ (B.weight i)) + Polynomial.X) ^ j, fun z => ?_⟩
  rw [Polynomial.eval_prod]
  refine prod_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  refine (map_sum _ _ _).trans (sum_congr rfl fun j _ => ?_)
  rw [← map_add, ← map_pow, mul_comm, ← Algebra.smul_def]
  exact map_smul _ _ _

open Classical in
/-- The Euler class of the tensor product of the fixed part with a line of weight `z`. -/
theorem eulerClass_fixed_twist : (B.fixed.twist z).eulerClass hg =
    ∏ i, if B.weight i = 0 then evenPullback ⟨fun x => x (B.vertex i), continuous_apply _⟩
      ((B.bundle i).eulerAt (hg (B.vertex i)) z) else 1 := by
  refine ((B.twist z).eulerClass_restrict hg fun i => B.weight i = 0).trans
    (prod_congr rfl fun i _ => if_ctx_congr Iff.rfl (fun hi => ?_) fun _ => rfl)
  have h1 : (B.twist z).weight i = z := (congrArg (· + z) hi).trans (zero_add z)
  rw [h1]
  rfl

theorem eulerClass_fixed_twist_pi {κ : Type} [Fintype κ] (B : κ → TorusBundle g n) :
    ((pi B).fixed.twist z).eulerClass hg = ∏ k, ((B k).fixed.twist z).eulerClass hg := by
  simp only [eulerClass_fixed_twist]
  exact Fintype.prod_sigma _

theorem eulerClass_fixed_twist_sum (B B' : TorusBundle g n) :
    ((B.sum B').fixed.twist z).eulerClass hg =
      (B.fixed.twist z).eulerClass hg * (B'.fixed.twist z).eulerClass hg := by
  rw [sum, eulerClass_fixed_twist_pi, Fintype.prod_bool, mul_comm]
  rfl

theorem eulerClass_fixed_twist_of_ne_zero (hB : ∀ i, B.weight i ≠ 0) :
    (B.fixed.twist z).eulerClass hg = 1 := by
  classical
  rw [eulerClass_fixed_twist]
  exact prod_eq_one fun i _ => if_neg (hB i)

theorem eulerClass_fixed_twist_line (v : V) (a : ℂ) [Decidable (a = 0)] :
    ((line v a : TorusBundle g n).fixed.twist z).eulerClass hg =
      if a = 0 then algebraMap ℂ _ z else 1 := by
  classical
  rw [eulerClass_fixed_twist, ← eulerClass_line hg v z, eulerClass_single]
  exact (Fintype.prod_unique (ι := Unit) _).trans (if_congr Iff.rfl rfl rfl)

end TorusBundle

/-! ### The numbers of fixed smoothings and obstructions -/

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)

open Classical in
theorem eulerClass_fixed_twist_obstructionBundle {t w : ℂ} {l : ℤ}
    (hw : ∀ v : Fin a ⊕ Fin b, frameWeight t w l v.isRight ≠ 0) (z : ℂ) :
    ((obstructionBundle Γ m t w l).fixed.twist z).eulerClass (two_lt_numPoints Γ m) =
      algebraMap ℂ _ z ^ ∑ k, #{r : Ioo (0 : ℤ) (-l * Γ.degree k) |
        w + (r : ℤ) * (t / (Γ.degree k : ℕ)) = 0} := by
  refine (TorusBundle.eulerClass_fixed_twist_sum _ _ _ _).trans ((congrArg₂ (· * ·)
    (TorusBundle.eulerClass_fixed_twist_of_ne_zero _ _ z (by exact fun i => hw i.1.1))
    ((TorusBundle.eulerClass_fixed_twist_sum _ _ _ _).trans (congrArg (· * _)
      (TorusBundle.eulerClass_fixed_twist_of_ne_zero _ _ z
        (by exact fun i => hw i.1.1))))).trans ?_)
  rw [one_mul, one_mul, TorusBundle.eulerClass_fixed_twist_pi, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun k _ => ?_
  rw [TorusBundle.eulerClass_fixed_twist_pi]
  simp only [TorusBundle.eulerClass_fixed_twist_line]
  rw [prod_ite, prod_const, prod_const_one, mul_one]

open Classical in
theorem eulerClass_fixed_twist_nodeBundle {x : Fin h → ℂ} (hx : ∀ j, x j ≠ 0) (t z : ℂ) :
    ((nodeBundle Γ m x t).fixed.twist z).eulerClass (two_lt_numPoints Γ m) =
      algebraMap ℂ _ z ^ #{j | IsPoint Γ m (.inl (Γ.leg j)) ∧
        ∑ s ∈ coverEnds Γ m (.inl (Γ.leg j)), endWeight Γ t s + x j = 0} := by
  rw [nodeBundle, TorusBundle.eulerClass_fixed_twist_pi, ← prod_const, prod_filter]
  refine prod_congr rfl fun j _ => ?_
  have hv : slotVertex Γ m (.inr (j.castAdd n)) = .inl (Γ.leg j) := by simp [slotVertex]
  rw [← hv, markBundle]
  split_ifs with h1 h2 h2
  · exact (TorusBundle.eulerClass_fixed_twist_line _ _ _ _).trans (if_pos h2.2)
  · exact (TorusBundle.eulerClass_fixed_twist_line _ _ _ _).trans (if_neg fun h => h2 ⟨h1, h⟩)
  · exact absurd h2.1 h1
  · exact TorusBundle.eulerClass_fixed_twist_of_ne_zero _ _ _ fun _ =>
      (zero_add (x j)).trans_ne (hx j)

/-- If the circle fixes the smoothing of the node at a disc, then a cover ends there, and its degree
is a multiple of `P + Q`. -/
theorem exists_degree_eq {P Q l : ℕ} (hl : 0 < l) {j : Fin h} (hj : IsPoint Γ m (.inl (Γ.leg j)))
    (hs : ∃ s, slotVertex Γ m (.inl s) = .inl (Γ.leg j))
    (h0 : ∑ s ∈ coverEnds Γ m (.inl (Γ.leg j)), endWeight Γ (-(P + Q)) s + 1 / l = 0) :
    ∃ k, (Γ.ends k).1 = Γ.leg j ∧ (Γ.degree k : ℕ) = (P + Q) * l := by
  have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  have hv : slotVertex Γ m (.inr (j.castAdd n)) = .inl (Γ.leg j) := by simp [slotVertex]
  obtain ⟨⟨k, s⟩, hs⟩ := hs
  have h1 := coverEnds_slotVertex_inr (hv ▸ hj) (hs.trans hv.symm)
  rw [hv] at h1
  rw [h1, sum_singleton] at h0
  have h2 := isRight_slotVertex (Γ := Γ) (m := m) (k, s)
  rw [hs] at h2
  obtain rfl : false = s := h2
  have hd : ((Γ.degree k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos k).ne'
  refine ⟨k, Sum.inl_injective hs, ?_⟩
  rw [endWeight, if_neg Bool.false_ne_true] at h0
  have h1 : ((Γ.degree k : ℕ) : ℂ) = (P + Q) * l := by
    field_simp at h0
    linear_combination h0
  exact_mod_cast h1

/-- At most one disc is joined to the end of a cover, if no curve lies there. -/
theorem leg_injective_of_isPoint {j j' : Fin h} (hj : IsPoint Γ m (.inl (Γ.leg j)))
    {s : Fin e × Bool} (hs : slotVertex Γ m (.inl s) = .inl (Γ.leg j)) (h0 : Γ.leg j = Γ.leg j') :
    j = j' := by
  by_contra hjj
  have h1 := (List.subperm_of_subset (l₁ := [.inr (j.castAdd n), .inr (j'.castAdd n), .inl s])
    (by simp [hjj]) (l₂ := slots Γ m (.inl (Γ.leg j))) fun x hx => mem_slots.2 ?_).length_le
  · rw [IsPoint] at hj
    simp only [List.length_cons, List.length_nil] at h1
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by simp [slotVertex], by simp [slotVertex, h0], hs]

open Classical in
theorem card_fixed_smoothings_le {P Q : ℕ} {μ : Fin h → ℕ} (hμ : ∀ j, 0 < μ j)
    (hs : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v) {f : Fin e → ℕ}
    (hf : ∀ k l, (Γ.degree k : ℕ) = (P + Q) * l → 0 < f k) :
    #{j | IsPoint Γ m (.inl (Γ.leg j)) ∧
      ∑ s ∈ coverEnds Γ m (.inl (Γ.leg j)), endWeight Γ (-(P + Q)) s + 1 / μ j = 0} ≤ ∑ k, f k := by
  set F : Finset (Fin h) := {j | IsPoint Γ m (.inl (Γ.leg j)) ∧
    ∑ s ∈ coverEnds Γ m (.inl (Γ.leg j)), endWeight Γ (-(P + Q)) s + 1 / μ j = 0}
  have h1 (j : F) : IsPoint Γ m (.inl (Γ.leg j)) ∧
      ∑ s ∈ coverEnds Γ m (.inl (Γ.leg j)), endWeight Γ (-(P + Q)) s + 1 / μ j = 0 :=
    (mem_filter.1 j.2).2
  choose κ hκ hd using fun j : F => exists_degree_eq Γ m (hμ j) (h1 j).1 (hs _ (h1 j).1) (h1 j).2
  have h2 : Function.Injective κ := fun j j' hjj => Subtype.ext (leg_injective_of_isPoint Γ m
    (h1 j).1 (hs _ (h1 j).1).choose_spec ((hκ j).symm.trans (hjj ▸ hκ j')))
  calc F.card = ∑ j : F, 1 := by simp
    _ ≤ ∑ j : F, f (κ j) := sum_le_sum fun j _ => hf _ _ (hd j)
    _ = ∑ k ∈ univ.map ⟨κ, h2⟩, f k := (sum_map univ ⟨κ, h2⟩ f).symm
    _ ≤ ∑ k, f k := sum_le_sum_of_subset (subset_univ _)

open Classical in
/-- The circle fixes an obstruction of a cover whose degree is a multiple of `P + Q`. -/
theorem card_fixed_obstructions_pos {P Q R : ℕ} (hR : 0 < R) (hRP : R < P + Q) {k : Fin e} {l : ℕ}
    (hk : (Γ.degree k : ℕ) = (P + Q) * l) :
    0 < #{r : Ioo (0 : ℤ) (- -1 * Γ.degree k) |
      (R * 1 : ℂ) + (r : ℤ) * (-(P + Q) / (Γ.degree k : ℕ)) = 0} := by
  have hl : 0 < l := Nat.pos_of_mul_pos_left (hk ▸ Γ.degree_pos k)
  have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  have hPQ : (P + Q : ℂ) ≠ 0 := by exact_mod_cast (hR.trans hRP).ne'
  refine card_pos.2 ⟨⟨R * l, mem_Ioo.2 ⟨by positivity, ?_⟩⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
  · rw [neg_neg, one_mul, hk]
    exact_mod_cast Nat.mul_lt_mul_of_pos_right hRP hl
  · change (R * 1 : ℂ) + ((R * l : ℤ) : ℂ) * (-(P + Q) / (Γ.degree k : ℕ)) = 0
    rw [hk]
    push_cast
    field_simp
    ring

/-! ### The virtual class -/

variable {P Q : ℕ} {μ : Fin h → ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j)

open Classical in
include hP hQ hμ in
/-- The virtual class of the fixed maps with a numbered graph is the Euler class of the obstructions
that the circle fixes, minus the smoothings of nodes at discs that it fixes. -/
theorem eulerClass_eq_virtualClass [Nonempty (AssembledMap Γ m)]
    {B N : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
    (hN : N.HasFibres (NaturalRepresentation.discSmoothings Γ m P Q μ).fixed)
    (hB : (B.sum N).HasFibres
      (NaturalRepresentation.tangentObstructions Γ m (-(P + Q)) (braneWeights P Q 1)).fixed) :
    B.eulerClass (two_lt_numPoints Γ m) = virtualClass Γ m (-(P + Q)) (braneWeights P Q 1) := by
  have hg := two_lt_numPoints Γ m
  have hs (v) (hv : IsPoint Γ m v) : ∃ s, slotVertex Γ m (.inl s) = v :=
    (Classical.arbitrary (AssembledMap Γ m)).isAssembly.exists_slotVertex_eq hv
  have ht := sphereWeight_ne_zero (Nat.add_pos_left hP Q)
  have hw (v : Fin a ⊕ Fin b) (i : Fin 3) :
      conifoldWeight (-(P + Q)) (braneWeights P Q 1) v i ≠ 0 := by
    have h := conifoldWeight_braneWeights_ne_zero hP hQ (one_ne_zero (α := ℂ)) v i
    rwa [mul_one] at h
  -- the fixed smoothings
  set ν := #{j | IsPoint Γ m (.inl (Γ.leg j)) ∧
    ∑ s ∈ coverEnds Γ m (.inl (Γ.leg j)), endWeight Γ (-(P + Q)) s + 1 / μ j = 0}
  have h1 (z : ℂ) : (N.twist z).eulerClass hg = algebraMap ℂ _ z ^ ν :=
    ((hN.twist z).eulerClass_eq ((TorusBundle.HasFibres.fixed (.pi fun j =>
      (hasFibres_markBundle Γ m (-(P + Q)) (j.castAdd n)).twist (1 / μ j))).twist z) hg).trans
        (eulerClass_fixed_twist_nodeBundle Γ m (x := fun j => 1 / μ j)
          (fun j => one_div_ne_zero (Nat.cast_ne_zero.2 (hμ j).ne')) _ z)
  -- the fixed obstructions
  obtain ⟨κ₁, κ₂, hκ₁, hκ₂, h2⟩ : ∃ κ₁ κ₂, ν ≤ κ₁ ∧ ν ≤ κ₂ ∧ ∀ z,
      ((conifoldObstructions Γ m (-(P + Q)) (braneWeights P Q 1)).fixed.twist z).eulerClass hg =
        algebraMap ℂ _ z ^ (κ₁ + κ₂) := by
    refine ⟨_, _, ?_, ?_, fun z => (TorusBundle.eulerClass_fixed_twist_sum _ _ _ _).trans
      ((congrArg₂ (· * ·) (TorusBundle.eulerClass_fixed_twist_of_ne_zero _ _ z ?_)
        ((TorusBundle.eulerClass_fixed_twist_sum _ _ _ _).trans (congrArg₂ (· * ·)
          (eulerClass_fixed_twist_obstructionBundle Γ m (fun v => hw v 1) z)
          (eulerClass_fixed_twist_obstructionBundle Γ m (fun v => hw v 2) z)))).trans
            ((one_mul _).trans (pow_add _ _ _).symm))⟩
    · exact card_fixed_smoothings_le Γ m hμ hs fun k l hk =>
        card_fixed_obstructions_pos Γ hP (Nat.lt_add_of_pos_right hQ) hk
    · exact card_fixed_smoothings_le Γ m hμ hs fun k l hk =>
        card_fixed_obstructions_pos Γ hQ (Nat.lt_add_of_pos_left hP) hk
    · exact fun i => frameWeight_two_ne_zero ht _
  -- the Chern classes of `B`
  obtain ⟨p, hp⟩ := B.exists_eulerClass_twist hg
  have h3 : p = .X ^ (κ₁ + κ₂ - ν) := by
    refine (Polynomial.isRegular_X_pow ν).right (eq_of_eval_algebraMap fun z => ?_)
    beta_reduce
    rw [← pow_add, Nat.sub_add_cancel (hκ₁.trans (Nat.le_add_right _ _)), Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, ← hp, ← h1, ← h2]
    refine Eq.trans ?_ ((hB.twist z).eulerClass_eq
      ((hasFibres_conifoldObstructions Γ m (mul_one _)).fixed.twist z) hg)
    refine Eq.trans ?_ (TorusBundle.eulerClass_pi hg fun b => (bif b then N else B).twist z).symm
    rw [Fintype.prod_bool]
    exact mul_comm _ _
  rw [← B.twist_zero, hp, h3, Polynomial.eval_pow, Polynomial.eval_X, virtualClass,
    ← TorusBundle.twist_zero (TorusBundle.fixed _), h2]
  obtain h0 | h0 := Nat.eq_zero_or_pos (κ₁ + κ₂)
  · rw [h0, Nat.zero_sub]
  · rw [map_zero, zero_pow h0.ne', zero_pow (by omega)]

/-- **The virtual class** of the space of the fixed maps with boundary is the Euler class of the
obstructions of their closed parts that the circle fixes, minus the smoothings `N` of nodes at discs
that it fixes: that of every bundle whose sum with `N` has these obstructions as fibres. -/
theorem NumberedGraph.pullback_glueLocus_locusVirtualClass_eq_of_sum (ε : ℝ) (hPQ : P.Coprime Q)
    (hgd : 0 < d ∨ 2 < 2 * g + (h + n)) (G : NumberedGraph g h n d)
    {B N : TorusBundle (fun v => (G.graph.genus v : ℕ)) (numPoints G.graph G.mark)}
    (hN : N.HasFibres (NaturalRepresentation.discSmoothings G.graph G.mark P Q μ).fixed)
    (hB : (B.sum N).HasFibres (NaturalRepresentation.tangentObstructions G.graph G.mark
      (-(P + Q)) (braneWeights P Q 1)).fixed) :
    ComplexCohomology.pullback (G.glueLocus ε hP hQ hPQ hμ hgd)
      (locusVirtualClass ε hP hQ hPQ hμ) =
        (B.eulerClass (two_lt_numPoints G.graph G.mark)).1 := by
  rw [pullback_glueLocus_locusVirtualClass, mul_one, FixedSpace.pullback_glue_virtualClass,
    eulerClass_eq_virtualClass G.graph G.mark hP hQ hμ hN hB]

end GromovWitten.FixedMaps
