/-
The grid complex of a knot with the variables set to one.
-/
import Canon.Lemmas.FloerAnalysis.Grid.GradedSymmetry
import Canon.Lemmas.Grid.NonTorsionExists
import Canon.Lemmas.GridConcordance.Mirror.TildeFiltered
import Canon.Lemmas.GridConcordance.Symmetry.Presentation

/-!
# Setting the variables of the grid complex to one

Let `G` be a grid diagram of a knot.  The empty rectangles without `X` make the span of the
generators `U^m x` over the field with two elements a complex, whose homology is the minus grid
homology of `G`.  This file compares it with the complexes in which the variables of some columns
are set to one.  With one variable set to one, the classes are those of the minus homology up to
powers of that variable.  The variables of a knot are homotopic, so setting the others to one as
well neither creates nor kills classes; and with all variables set to one the complex is spanned
by the grid states and counts the empty rectangles without `X`: it is the tilde complex of the
diagram in which the `O`s and the `X`s are exchanged.

## Main definitions

* `Grid.Diagram.UnitVariables.setOne B`: set the variables of the columns in `B` to one.
* `Grid.Diagram.UnitVariables.weight G`: the Alexander grading of `U^m x`.
* `Grid.Diagram.UnitVariables.HasClass G B a`: with the variables of `B` set to one, some chain
  of Alexander grading at least `a` is a cycle that does not bound.

## Main results

* `Grid.Diagram.UnitVariables.exists_nonTorsion_iff_hasClass`: the minus grid homology has a
  class of Alexander grading `a` that no power of a variable kills exactly when there is such a
  cycle with all variables set to one.
* `Grid.Diagram.UnitVariables.hasClass_univ_iff`: these cycles in the tilde complex.
-/

namespace Grid

namespace Diagram

namespace UnitVariables

open MonomialGenerators

variable {n : ℕ} (G : Diagram n)

/-- The chains on the generators `U^m x` over the field with two elements. -/
abbrev Chains (n : ℕ) : Type := (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2

/-- Set the variables of the columns in `B` to one. -/
noncomputable def setOne (B : Finset (Fin n)) : Chains n →ₗ[ZMod 2] Chains n :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun g => (g.1, B.piecewise 0 g.2)

/-- Setting variables to one at a generator. -/
theorem setOne_single (B : Finset (Fin n)) (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (c : ZMod 2) :
    setOne B (Finsupp.single g c) = Finsupp.single (g.1, B.piecewise 0 g.2) c := by
  rw [setOne, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Division by `U_b + 1`, where the remainder is the value at `U_b = 1`. -/
noncomputable def divVar (b : Fin n) : Chains n →ₗ[ZMod 2] Chains n :=
  Finsupp.linearCombination (ZMod 2) fun g =>
    ∑ l ∈ Finset.range (g.2 b), Finsupp.single (g.1, Function.update g.2 b l) 1

/-- Division at a generator. -/
theorem divVar_single (b : Fin n) (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    divVar b (Finsupp.single g 1) =
      ∑ l ∈ Finset.range (g.2 b), Finsupp.single (g.1, Function.update g.2 b l) 1 := by
  rw [divVar, Finsupp.linearCombination_single, one_smul]

/-- Two linear maps that agree on the generators agree. -/
theorem ext_chains {f g : Chains n →ₗ[ZMod 2] Chains n}
    (h : ∀ x m, f (Finsupp.single (x, m) 1) = g (Finsupp.single (x, m) 1)) (c : Chains n) :
    f c = g c :=
  LinearMap.congr_fun (Finsupp.lhom_ext' fun p => LinearMap.ext_ring (h p.1 p.2)) c

/-- The count of rectangles is linear over the polynomial ring, so it can be formed after the
variables are set to one. -/
theorem setOne_countOp (B : Finset (Fin n)) (v : Fin n → ℤ) (c : Chains n) :
    setOne B (G.countOp (ZMod 2) ∅ v (setOne B c)) = setOne B (G.countOp (ZMod 2) ∅ v c) := by
  refine ext_chains (f := setOne B ∘ₗ G.countOp (ZMod 2) ∅ v ∘ₗ setOne B)
    (g := setOne B ∘ₗ G.countOp (ZMod 2) ∅ v) (fun x m => ?_) c
  simp only [LinearMap.comp_apply, setOne_single, countOp_single, one_smul, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [setOne_single, setOne_single]
    congr 2
    funext i
    by_cases hi : i ∈ B <;> simp [hi]
  · rfl

/-- A variable that is set to one multiplies by one. -/
theorem setOne_mulVar_of_mem {B : Finset (Fin n)} {b : Fin n} (hb : b ∈ B) (c : Chains n) :
    setOne B (mulVar (ZMod 2) _ b c) = setOne B c := by
  refine ext_chains (f := setOne B ∘ₗ mulVar (ZMod 2) _ b) (g := setOne B) (fun x m => ?_) c
  rw [LinearMap.comp_apply, mulVar_single, setOne_single, setOne_single]
  congr 2
  funext i
  by_cases hi : i ∈ B
  · simp [hi]
  · have : i ≠ b := fun h => hi (h ▸ hb)
    simp [hi, this]

/-- Setting other variables to one commutes with the multiplication by a variable. -/
theorem setOne_mulVar {B : Finset (Fin n)} {b : Fin n} (hb : b ∉ B) (c : Chains n) :
    setOne B (mulVar (ZMod 2) _ b c) = mulVar (ZMod 2) _ b (setOne B c) := by
  refine ext_chains (f := setOne B ∘ₗ mulVar (ZMod 2) _ b) (g := mulVar (ZMod 2) _ b ∘ₗ setOne B)
    (fun x m => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mulVar_single, setOne_single, setOne_single,
    mulVar_single]
  congr 2
  funext i
  by_cases hi : i ∈ B
  · have : i ≠ b := fun h => hb (h ▸ hi)
    simp [hi, this]
  · simp [hi]

/-- Setting other variables to one commutes with the division. -/
theorem setOne_divVar {B : Finset (Fin n)} {b : Fin n} (hb : b ∉ B) (c : Chains n) :
    setOne B (divVar b c) = divVar b (setOne B c) := by
  refine ext_chains (f := setOne B ∘ₗ divVar b) (g := divVar b ∘ₗ setOne B) (fun x m => ?_) c
  simp only [LinearMap.comp_apply, divVar_single, setOne_single, map_sum]
  have h : B.piecewise 0 m b = m b := by simp [hb]
  rw [h]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 2
  funext i
  by_cases hi : i ∈ B
  · have : i ≠ b := fun h => hb (h ▸ hi)
    simp [hi, this]
  · by_cases hib : i = b
    · subst hib; simp [hi]
    · simp [hi, hib]

/-- The variables can be set to one step by step. -/
theorem setOne_insert (B : Finset (Fin n)) (b : Fin n) (c : Chains n) :
    setOne (insert b B) c = setOne {b} (setOne B c) := by
  refine ext_chains (f := setOne (insert b B)) (g := setOne {b} ∘ₗ setOne B) (fun x m => ?_) c
  rw [LinearMap.comp_apply, setOne_single, setOne_single, setOne_single]
  congr 2
  funext i
  by_cases hi : i ∈ B <;> by_cases hib : i = b <;> simp [hi, hib]

/-- Setting variables to one is idempotent. -/
theorem setOne_setOne (B : Finset (Fin n)) (c : Chains n) : setOne B (setOne B c) = setOne B c := by
  refine ext_chains (f := setOne B ∘ₗ setOne B) (g := setOne B) (fun x m => ?_) c
  rw [LinearMap.comp_apply, setOne_single, setOne_single]
  congr 2
  funext i
  by_cases hi : i ∈ B <;> simp [hi]

/-- The coefficients have characteristic two. -/
theorem add_self (c : Chains n) : c + c = 0 := ZModModule.add_self c

/-- Division with remainder: `(U_b + 1) q = c + c(1)`. -/
theorem mulVar_divVar (b : Fin n) (c : Chains n) :
    mulVar (ZMod 2) _ b (divVar b c) + divVar b c = c + setOne {b} c := by
  refine ext_chains (f := mulVar (ZMod 2) _ b ∘ₗ divVar b + divVar b)
    (g := LinearMap.id + setOne {b}) (fun x m => ?_) c
  simp only [LinearMap.add_apply, LinearMap.comp_apply, divVar_single, setOne_single, map_sum,
    mulVar_single, LinearMap.id_apply]
  let f : ℕ → Chains n := fun l => Finsupp.single (x, Function.update m b l) 1
  have h1 : ∀ l, (Finsupp.single (x, Function.update m b l + Pi.single b 1) 1 : Chains n) =
      f (l + 1) := fun l => by
    change Finsupp.single _ _ = Finsupp.single _ _
    congr 2
    funext i
    by_cases hib : i = b
    · subst hib; simp
    · simp [hib]
  have h2 : (Finsupp.single (x, m) 1 : Chains n) = f (m b) := by
    change _ = Finsupp.single _ _
    rw [Function.update_eq_self]
  have h3 : (Finsupp.single (x, ({b} : Finset (Fin n)).piecewise 0 m) 1 : Chains n) = f 0 := by
    change _ = Finsupp.single _ _
    congr 2
    funext i
    by_cases hib : i = b
    · subst hib; simp
    · simp [hib]
  simp only [h1, h2, h3]
  have h4 := (Finset.sum_range_succ' f (m b)).symm.trans (Finset.sum_range_succ f (m b))
  have h5 : ∑ l ∈ Finset.range (m b), f (l + 1) =
      ∑ l ∈ Finset.range (m b), f l + f (m b) + f 0 := by
    rw [← h4, add_assoc, add_self, add_zero]
  change ∑ l ∈ Finset.range (m b), f (l + 1) + ∑ l ∈ Finset.range (m b), f l = _
  rw [h5, add_comm _ (f 0), add_assoc, add_comm _ (f (m b)), add_assoc, add_self, add_zero,
    add_comm]

/-- Dividing a multiple of `U_b + 1` gives back the factor. -/
theorem divVar_mulVar (b : Fin n) (c : Chains n) :
    divVar b (mulVar (ZMod 2) _ b c) + divVar b c = c := by
  refine ext_chains (f := divVar b ∘ₗ mulVar (ZMod 2) _ b + divVar b)
    (g := LinearMap.id) (fun x m => ?_) c
  simp only [LinearMap.add_apply, LinearMap.comp_apply, divVar_single, mulVar_single,
    LinearMap.id_apply]
  have h1 : (m + Pi.single b 1 : Fin n → ℕ) b = m b + 1 := by simp
  have h2 : ∀ l, Function.update (m + Pi.single b 1) b l = Function.update m b l := fun l => by
    funext i
    by_cases hib : i = b
    · subst hib; simp
    · simp [hib]
  rw [h1, Finset.sum_range_succ]
  simp only [h2, Function.update_eq_self]
  rw [add_comm, ← add_assoc, add_self, zero_add]

/-- Multiplication by `U_b + 1` is injective. -/
theorem eq_zero_of_mulVar_add (b : Fin n) {u : Chains n} (h : mulVar (ZMod 2) _ b u + u = 0) :
    u = 0 := by
  rw [← divVar_mulVar b u, ← map_add, h, map_zero]

/-- **One variable more.**  Let `H` be a homotopy between the variables of the columns `b` and
`b₀`, with `b₀` in `B`.  If `w` is a cycle that does not bound when the variables of `B` and `b`
are set to one, then, for some `v`, so is `v` or `w + H v` when the variables of `B` are. -/
theorem exists_of_insert {B : Finset (Fin n)} {b b₀ : Fin n} (hb : b ∉ B) (hb₀ : b₀ ∈ B)
    {D H : Chains n →ₗ[ZMod 2] Chains n} (hDD : ∀ c, D (D c) = 0)
    (hDb : ∀ c, D (mulVar (ZMod 2) _ b c) = mulVar (ZMod 2) _ b (D c))
    (hD : ∀ c, setOne B (D (setOne B c)) = setOne B (D c))
    (hH : ∀ c, setOne B (H (setOne B c)) = setOne B (H c))
    (hDH : ∀ c, D (H c) + H (D c) = mulVar (ZMod 2) _ b c + mulVar (ZMod 2) _ b₀ c)
    {w : Chains n} (hw : setOne (insert b B) (D w) = 0)
    (hne : ∀ y, setOne (insert b B) w ≠ setOne (insert b B) (D y)) :
    ∃ v, v = divVar b (setOne B (D w)) ∧
      (setOne B (D v) = 0 ∧ (∀ y, setOne B v ≠ setOne B (D y)) ∨
        setOne B (D (w + H v)) = 0 ∧ ∀ y, setOne B (w + H v) ≠ setOne B (D y)) := by
  set p := setOne B (D w) with hp
  set v := divVar b p with hv
  have h1 : mulVar (ZMod 2) _ b v + v = p := by
    rw [hv, mulVar_divVar, hp, ← setOne_insert, hw, add_zero]
  have h2 : setOne B v = v := by rw [hv, setOne_divVar hb, hp, setOne_setOne]
  have h3 : setOne B (D v) = 0 := by
    refine eq_zero_of_mulVar_add b ?_
    rw [← setOne_mulVar hb, ← hDb, ← map_add, ← map_add, h1, hp, hD, hDD, map_zero]
  have h4 : setOne B (D (w + H v)) = 0 := by
    have h5 : D (H v) = H (D v) + (mulVar (ZMod 2) _ b v + mulVar (ZMod 2) _ b₀ v) := by
      rw [← hDH, add_left_comm, add_self, add_zero]
    rw [map_add, map_add, h5, map_add, map_add, ← hH (D v), h3, map_zero, map_zero, zero_add,
      setOne_mulVar hb, setOne_mulVar_of_mem hb₀, h2, h1, ← hp, add_self]
  refine ⟨v, rfl, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨q, hq⟩ := hcon.1 h3
  obtain ⟨y, hy⟩ := hcon.2 h4
  refine hne (y + H q) ?_
  have h6 : setOne (insert b B) (H v) = setOne (insert b B) (D (H q)) := by
    rw [setOne_insert, setOne_insert, ← hH v, hq, hH (D q)]
    have h7 : H (D q) = D (H q) + (mulVar (ZMod 2) _ b q + mulVar (ZMod 2) _ b₀ q) := by
      rw [← hDH, ← add_assoc, add_self, zero_add]
    rw [h7, map_add, map_add, ← setOne_insert _ _ (_ + _), map_add,
      setOne_mulVar_of_mem (Finset.mem_insert_self b B),
      setOne_mulVar_of_mem (Finset.mem_insert_of_mem hb₀), add_self, add_zero]
  have h8 : setOne (insert b B) (w + H v) = setOne (insert b B) (D y) := by
    rw [setOne_insert, hy, ← setOne_insert]
  rw [map_add] at h8
  rw [map_add, map_add, ← h8, ← h6, add_assoc, add_self, add_zero]

/-- A cycle that bounds when the variables of `B` and `b` are set to one bounds when those of `B`
are. -/
theorem exists_eq_of_insert {B : Finset (Fin n)} {b b₀ : Fin n} (hb : b ∉ B) (hb₀ : b₀ ∈ B)
    {D H : Chains n →ₗ[ZMod 2] Chains n} (hDD : ∀ c, D (D c) = 0)
    (hDb : ∀ c, D (mulVar (ZMod 2) _ b c) = mulVar (ZMod 2) _ b (D c))
    (hD : ∀ c, setOne B (D (setOne B c)) = setOne B (D c))
    (hH : ∀ c, setOne B (H (setOne B c)) = setOne B (H c))
    (hDH : ∀ c, D (H c) + H (D c) = mulVar (ZMod 2) _ b c + mulVar (ZMod 2) _ b₀ c)
    {c y : Chains n} (hc : D c = 0) (hy : setOne (insert b B) c = setOne (insert b B) (D y)) :
    ∃ y', setOne B c = setOne B (D y') := by
  set p := setOne B (c + D y) with hp
  set v := divVar b p with hv
  have h1 : mulVar (ZMod 2) _ b v + v = p := by
    rw [hv, mulVar_divVar, hp, ← setOne_insert, map_add (setOne (insert b B)), hy, add_self,
      add_zero]
  have h2 : setOne B v = v := by rw [hv, setOne_divVar hb, hp, setOne_setOne]
  have h3 : setOne B (D v) = 0 := by
    refine eq_zero_of_mulVar_add b ?_
    rw [← setOne_mulVar hb, ← hDb, ← map_add, ← map_add, h1, hp, hD, map_add, hc, hDD, add_zero,
      map_zero]
  refine ⟨y + H v, ?_⟩
  have h4 : setOne B (D (H v)) = p := by
    have h5 : D (H v) = H (D v) + (mulVar (ZMod 2) _ b v + mulVar (ZMod 2) _ b₀ v) := by
      rw [← hDH, add_left_comm, add_self, add_zero]
    rw [h5, map_add, map_add, ← hH (D v), h3, map_zero, map_zero, zero_add,
      setOne_mulVar hb, setOne_mulVar_of_mem hb₀, h2, h1]
  rw [map_add, map_add, h4, hp, map_add, add_left_comm, add_self, add_zero]

/-- The Alexander grading of a generator `U^m x`, for a knot. -/
noncomputable def weight (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) : ℤ :=
  G.totalAlexander g.1 - ∑ i, (g.2 i : ℤ)

/-- The chains on the generators whose Alexander grading lies in `s`. -/
noncomputable def weighted (s : Set ℤ) : Submodule (ZMod 2) (Chains n) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {g | weight G g ∈ s}

variable {G}

/-- A linear map respects the Alexander gradings if it does so on the generators. -/
theorem map_mem_weighted {s t : Set ℤ} {T : Chains n →ₗ[ZMod 2] Chains n}
    (h : ∀ g, weight G g ∈ s → T (Finsupp.single g 1) ∈ weighted G t) {c : Chains n}
    (hc : c ∈ weighted G s) : T c ∈ weighted G t := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun g hg => ?_
  rw [← mul_one (c g), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
  exact Submodule.smul_mem _ _ (h g (hc hg))

/-- Counting rectangles with prescribed multiplicities at the `X`s lowers the Alexander grading by
their sum. -/
theorem countOp_mem_weighted {s t : Set ℤ} {v : Fin n → ℤ} (h : ∀ a ∈ s, a - ∑ i, v i ∈ t)
    {c : Chains n} (hc : c ∈ weighted G s) : G.countOp (ZMod 2) ∅ v c ∈ weighted G t := by
  refine map_mem_weighted (fun g hg => ?_) hc
  rw [countOp_single, one_smul]
  refine Submodule.sum_mem _ fun r hr => ?_
  split_ifs with hcond
  · refine Finsupp.single_mem_supported _ _ ?_
    have h1 := h _ hg
    have h2 := FloerAnalysis.Grid.totalAlexander_src_sub_tgt G r
    have h3 : ∀ i, r.rect.chain (i, G.X i) = v i := fun i => congrFun hcond.1 i
    have h4 := G.coe_chainExponent_chain r.rect
    simp only [h3, ← h4, Finset.sum_sub_distrib] at h2
    rw [(Finset.mem_filter.1 hr).2] at h2
    change weight G _ ∈ t
    have h5 : weight G (r.tgt, g.2 + G.chainExponent r.rect.chain) = weight G g - ∑ i, v i := by
      simp only [weight, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
      linarith
    rwa [h5]
  · exact zero_mem _

/-- Setting variables to one does not lower the Alexander grading. -/
theorem setOne_mem_weighted (B : Finset (Fin n)) {a : ℤ} {c : Chains n}
    (hc : c ∈ weighted G (Set.Ici a)) : setOne B c ∈ weighted G (Set.Ici a) := by
  refine map_mem_weighted (fun g hg => ?_) hc
  rw [setOne_single]
  refine Finsupp.single_mem_supported _ _ (le_trans (show a ≤ weight G g from hg) ?_)
  refine sub_le_sub_left (Finset.sum_le_sum fun i _ => ?_) _
  by_cases hi : i ∈ B <;> simp [hi]

/-- The division by `U_b + 1` raises the Alexander grading by at least one. -/
theorem divVar_mem_weighted (b : Fin n) {a : ℤ} {c : Chains n}
    (hc : c ∈ weighted G (Set.Ici a)) : divVar b c ∈ weighted G (Set.Ici (a + 1)) := by
  refine map_mem_weighted (fun g hg => ?_) hc
  rw [divVar_single]
  refine Submodule.sum_mem _ fun l hl => Finsupp.single_mem_supported _ _ ?_
  have h1 : a ≤ weight G g := hg
  have h2 : ∑ i, (Function.update g.2 b l i : ℤ) + 1 ≤ ∑ i, (g.2 i : ℤ) := by
    refine Int.add_one_le_iff.2 (Finset.sum_lt_sum (fun i _ => ?_) ⟨b, Finset.mem_univ _, ?_⟩)
    · by_cases hib : i = b
      · subst hib
        simpa using (Finset.mem_range.1 hl).le
      · simp [hib]
    · simpa using Finset.mem_range.1 hl
  change a + 1 ≤ G.totalAlexander g.1 - _
  unfold weight at h1
  linarith

/-- For a knot the Alexander multi-grading of a generator is its weight. -/
theorem generatorDegree_snd (hG : ∀ i j, G.comp i = G.comp j)
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (c : G.Component) :
    (G.generatorDegree g).2 c = (weight G g : ℚ) := by
  obtain ⟨i₀, rfl⟩ := G.comp_surjective c
  have h1 : (G.totalAlexander g.1 : ℚ) = G.alexander g.1 (G.comp i₀) := by
    rw [G.totalAlexander_cast]
    refine Finset.sum_eq_single _ (fun c _ hc => absurd ?_ hc)
      fun h => absurd (Finset.mem_univ _) h
    obtain ⟨i, rfl⟩ := G.comp_surjective c
    exact hG i i₀
  have h2 : G.columns (G.comp i₀) = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun i => G.mem_columns.2 (hG i i₀)
  simp only [generatorDegree, weight, h2, Int.cast_sub, h1, Int.cast_sum, Int.cast_natCast]

/-- **The variables of one component are homotopic**, by a linear homotopy over the polynomial ring
that lowers the Alexander grading by one. -/
theorem exists_homotopy {b b₀ : Fin n} (h : G.comp b = G.comp b₀) :
    ∃ H : Chains n →ₗ[ZMod 2] Chains n,
      (∀ c, G.countOp (ZMod 2) ∅ 0 (H c) + H (G.countOp (ZMod 2) ∅ 0 c) =
        mulVar (ZMod 2) _ b c + mulVar (ZMod 2) _ b₀ c) ∧
      (∀ B c, setOne B (H (setOne B c)) = setOne B (H c)) ∧
      ∀ a : ℤ, ∀ c ∈ weighted G (Set.Ici (a + 1)), H c ∈ weighted G (Set.Ici a) := by
  obtain ⟨t, rfl⟩ := (G.comp_eq_comp_iff.1 h).exists_nat_pow_eq
  refine ⟨∑ s ∈ Finset.range t, G.countOp (ZMod 2) ∅ (Pi.single ((G.next ^ (s + 1)) b) 1),
    fun c => ?_, fun B c => ?_, fun a c hc => ?_⟩
  · have h1 := LinearMap.congr_fun (G.countOp_homotopy_sum (k := ZMod 2) ∅ b t) c
    have h2 : ∀ j : Fin n, blockedMulVar (ZMod 2) ∅ j = mulVar (ZMod 2) _ j := fun j =>
      if_neg (Finset.notMem_empty j)
    rwa [h2, h2] at h1
  · simp only [LinearMap.sum_apply, map_sum, setOne_countOp]
  · rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun s _ => countOp_mem_weighted (fun e he => ?_) hc
    rw [Finset.sum_pi_single']
    simp only [Finset.mem_univ, if_true]
    have he' : a + 1 ≤ e := he
    change a ≤ e - 1
    linarith

/-- The count of the rectangles without `X` squares to zero. -/
theorem countOp_countOp (c : Chains n) :
    G.countOp (ZMod 2) ∅ 0 (G.countOp (ZMod 2) ∅ 0 c) = 0 :=
  LinearMap.congr_fun (G.countOp_zero_comp_self ∅) c

/-- The count of the rectangles without `X` commutes with the variables. -/
theorem countOp_mulVar (b : Fin n) (c : Chains n) :
    G.countOp (ZMod 2) ∅ 0 (mulVar (ZMod 2) _ b c) =
      mulVar (ZMod 2) _ b (G.countOp (ZMod 2) ∅ 0 c) :=
  (LinearMap.congr_fun (G.mulVar_comp_countOp ∅ 0 b) c).symm

variable (G) in
/-- Some chain of Alexander grading at least `a` is a cycle that does not bound when the variables
of the columns in `B` are set to one. -/
def HasClass (B : Finset (Fin n)) (a : ℤ) : Prop :=
  ∃ c ∈ weighted G (Set.Ici a), setOne B (G.countOp (ZMod 2) ∅ 0 c) = 0 ∧
    ∀ y, setOne B c ≠ setOne B (G.countOp (ZMod 2) ∅ 0 y)

/-- One variable more may be set to one, if some other variable is. -/
theorem HasClass.of_insert (hG : ∀ i j, G.comp i = G.comp j) {B : Finset (Fin n)} {b b₀ : Fin n}
    (hb₀ : b₀ ∈ B) {a : ℤ} (h : HasClass G (insert b B) a) : HasClass G B a := by
  by_cases hb : b ∈ B
  · rwa [Finset.insert_eq_of_mem hb] at h
  obtain ⟨w, hw, hdw, hne⟩ := h
  obtain ⟨H, hDH, hH, hHw⟩ := exists_homotopy (hG b b₀)
  obtain ⟨v, rfl, h⟩ := exists_of_insert hb hb₀ countOp_countOp (countOp_mulVar b)
    (setOne_countOp G B 0) (hH B) hDH hdw hne
  have hv := divVar_mem_weighted b (setOne_mem_weighted B
    (countOp_mem_weighted (t := Set.Ici a) (v := 0) (fun e he => by simpa using he) hw))
  rcases h with h | h
  · exact ⟨_, Finsupp.supported_mono (fun g hg => (Int.le_add_one le_rfl).trans hg) hv, h⟩
  · exact ⟨_, Submodule.add_mem _ hw (hHw _ _ hv), h⟩

/-- A class with all variables set to one comes from a class with one variable set to one. -/
theorem HasClass.of_univ (hG : ∀ i j, G.comp i = G.comp j) (b₀ : Fin n) {a : ℤ}
    (h : HasClass G Finset.univ a) : HasClass G {b₀} a := by
  have key : ∀ s : Finset (Fin n), HasClass G (insert b₀ s) a → HasClass G {b₀} a := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact id
    | insert b s _ ih =>
      intro h
      rw [Finset.insert_comm] at h
      exact ih (h.of_insert hG (Finset.mem_insert_self b₀ s))
  exact key Finset.univ (by rwa [Finset.insert_eq_of_mem (Finset.mem_univ b₀)])

/-- A cycle that bounds with all variables set to one bounds with one variable set to one. -/
theorem exists_eq_of_univ (hG : ∀ i j, G.comp i = G.comp j) (b₀ : Fin n) {c : Chains n}
    (hc : G.countOp (ZMod 2) ∅ 0 c = 0)
    (h : ∃ y, setOne Finset.univ c = setOne Finset.univ (G.countOp (ZMod 2) ∅ 0 y)) :
    ∃ y, setOne {b₀} c = setOne {b₀} (G.countOp (ZMod 2) ∅ 0 y) := by
  have key : ∀ s : Finset (Fin n),
      (∃ y, setOne (insert b₀ s) c = setOne (insert b₀ s) (G.countOp (ZMod 2) ∅ 0 y)) →
        ∃ y, setOne {b₀} c = setOne {b₀} (G.countOp (ZMod 2) ∅ 0 y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact id
    | insert b s hb ih =>
      rintro ⟨y, hy⟩
      rw [Finset.insert_comm] at hy
      refine ih ?_
      by_cases hb' : b ∈ insert b₀ s
      · rw [Finset.insert_eq_of_mem hb'] at hy
        exact ⟨y, hy⟩
      obtain ⟨H, hDH, hH, -⟩ := exists_homotopy (hG b b₀)
      exact exists_eq_of_insert hb' (Finset.mem_insert_self b₀ s) countOp_countOp (countOp_mulVar b)
        (setOne_countOp G _ 0) (hH _) hDH hc hy
  exact key Finset.univ (by rwa [Finset.insert_eq_of_mem (Finset.mem_univ b₀)])

variable (G) in
/-- Multiply every generator of weight at least `a` by the power of the variable of the column
`b₀` that brings its weight down to `a`. -/
noncomputable def homogenise (b₀ : Fin n) (a : ℤ) : Chains n →ₗ[ZMod 2] Chains n :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun g => (g.1, g.2 + Pi.single b₀ (weight G g - a).toNat)

/-- Homogenisation at a generator. -/
theorem homogenise_single (b₀ : Fin n) (a : ℤ) (g : Equiv.Perm (Fin n) × (Fin n → ℕ))
    (c : ZMod 2) :
    homogenise G b₀ a (Finsupp.single g c) =
      Finsupp.single (g.1, g.2 + Pi.single b₀ (weight G g - a).toNat) c := by
  rw [homogenise, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- A chain of weight at least `a` becomes homogeneous of weight `a`. -/
theorem homogenise_mem_weighted (b₀ : Fin n) {a : ℤ} {c : Chains n}
    (hc : c ∈ weighted G (Set.Ici a)) : homogenise G b₀ a c ∈ weighted G {a} := by
  refine map_mem_weighted (fun g hg => ?_) hc
  rw [homogenise_single]
  refine Finsupp.single_mem_supported _ _ ?_
  have h1 : a ≤ weight G g := hg
  change G.totalAlexander g.1 -
    ∑ i, ((g.2 + Pi.single b₀ (weight G g - a).toNat : Fin n → ℕ) i : ℤ) = a
  have h2 : ∑ i, ((Pi.single b₀ (weight G g - a).toNat : Fin n → ℕ) i : ℤ) = weight G g - a := by
    rw [← Nat.cast_sum, Finset.sum_pi_single', if_pos (Finset.mem_univ _),
      Int.toNat_of_nonneg (by omega)]
  simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, h2]
  unfold weight
  ring

/-- Homogenisation does not change the chain at `U_b = 1`. -/
theorem setOne_homogenise (b₀ : Fin n) (a : ℤ) (c : Chains n) :
    setOne {b₀} (homogenise G b₀ a c) = setOne {b₀} c := by
  refine ext_chains (f := setOne {b₀} ∘ₗ homogenise G b₀ a) (g := setOne {b₀}) (fun x m => ?_) c
  rw [LinearMap.comp_apply, homogenise_single, setOne_single, setOne_single]
  congr 2
  funext i
  by_cases hi : i = b₀ <;> simp [hi]

/-- A homogeneous chain is known from its value at `U_b = 1`. -/
theorem eq_of_setOne_eq (b₀ : Fin n) {a : ℤ} {c c' : Chains n} (hc : c ∈ weighted G {a})
    (hc' : c' ∈ weighted G {a}) (h : setOne {b₀} c = setOne {b₀} c') : c = c' := by
  refine Finsupp.mapDomain_injOn {g | weight G g ∈ ({a} : Set ℤ)} ?_ hc hc' h
  rintro ⟨x, m⟩ hg ⟨x', m'⟩ hg' hgg'
  have h1 : x = x' := congrArg Prod.fst hgg'
  subst h1
  have h2 : ({b₀} : Finset (Fin n)).piecewise 0 m = ({b₀} : Finset (Fin n)).piecewise 0 m' :=
    congrArg Prod.snd hgg'
  have h3 : ∀ i, i ≠ b₀ → m i = m' i := fun i hi => by
    have := congrFun h2 i
    simpa [hi] using this
  have h4 : G.totalAlexander x - ∑ i, (m i : ℤ) = a := hg
  have h5 : G.totalAlexander x - ∑ i, (m' i : ℤ) = a := hg'
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i = b₀
  · subst hi
    have h6 : ∑ j ∈ Finset.univ.erase i, (m j : ℤ) = ∑ j ∈ Finset.univ.erase i, (m' j : ℤ) :=
      Finset.sum_congr rfl fun j hj => congrArg _ (h3 j (Finset.ne_of_mem_erase hj))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h4 h5
    change m i = m' i
    omega
  · exact h3 i hi

/-- A class at `U_b = 1` comes from a homogeneous cycle. -/
theorem HasClass.exists_homogeneous {b₀ : Fin n} {a : ℤ} (h : HasClass G {b₀} a) :
    ∃ z ∈ weighted G {a}, G.countOp (ZMod 2) ∅ 0 z = 0 ∧
      ∀ y, setOne {b₀} z ≠ setOne {b₀} (G.countOp (ZMod 2) ∅ 0 y) := by
  obtain ⟨c, hc, hdc, hne⟩ := h
  have hz := homogenise_mem_weighted b₀ hc
  refine ⟨homogenise G b₀ a c, hz, ?_, fun y hy => hne y ?_⟩
  · refine eq_of_setOne_eq b₀ (countOp_mem_weighted (t := {a}) (v := 0) (by simp) hz)
      (zero_mem _) ?_
    rw [map_zero, ← setOne_countOp, setOne_homogenise, setOne_countOp, hdc]
  · rw [← hy, setOne_homogenise]

/-- A power of a variable lowers the Alexander grading by its exponent. -/
theorem iterate_mulVar_mem_weighted (b₀ : Fin n) {a : ℤ} {z : Chains n} (hz : z ∈ weighted G {a})
    (N : ℕ) : (mulVar (ZMod 2) _ b₀)^[N] z ∈ weighted G {a - N} := by
  induction N with
  | zero => simpa using hz
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    refine map_mem_weighted (fun g hg => ?_) ih
    rw [mulVar_single]
    refine Finsupp.single_mem_supported _ _ ?_
    have h1 : weight G g = a - N := hg
    change G.totalAlexander g.1 - ∑ i, ((g.2 + Pi.single b₀ 1 : Fin n → ℕ) i : ℤ) = _
    have h2 : ∑ i, ((Pi.single b₀ 1 : Fin n → ℕ) i : ℤ) = 1 := by
      rw [← Nat.cast_sum, Finset.sum_pi_single', if_pos (Finset.mem_univ _), Nat.cast_one]
    simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, h2]
    unfold weight at h1
    push_cast
    linarith

/-- Powers of `U_b` become one at `U_b = 1`. -/
theorem setOne_iterate_mulVar (b₀ : Fin n) (z : Chains n) (N : ℕ) :
    setOne {b₀} ((mulVar (ZMod 2) _ b₀)^[N] z) = setOne {b₀} z := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', setOne_mulVar_of_mem (Finset.mem_singleton_self b₀), ih]

/-- If a homogeneous cycle bounds at `U_b = 1`, its product with a power of `U_b` bounds. -/
theorem exists_iterate_eq (b₀ : Fin n) {a : ℤ} {z y : Chains n} (hz : z ∈ weighted G {a})
    (h : setOne {b₀} z = setOne {b₀} (G.countOp (ZMod 2) ∅ 0 y)) :
    ∃ (N : ℕ) (y' : Chains n), (mulVar (ZMod 2) _ b₀)^[N] z = G.countOp (ZMod 2) ∅ 0 y' := by
  obtain ⟨L, hL⟩ := (y.support.image (weight G)).bddBelow
  have hy : y ∈ weighted G (Set.Ici (min a L)) := fun g hg =>
    (min_le_right a L).trans (hL (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hg)))
  refine ⟨(a - min a L).toNat, homogenise G b₀ (min a L) y, eq_of_setOne_eq (G := G) b₀
    (a := min a L) ?_ ?_ ?_⟩
  · have h1 := iterate_mulVar_mem_weighted b₀ hz (a - min a L).toNat
    rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at h1
  · exact countOp_mem_weighted (t := {min a L}) (v := 0) (by simp) (homogenise_mem_weighted b₀ hy)
  · rw [setOne_iterate_mulVar, h, ← setOne_countOp _ _ _ (homogenise _ _ _ _), setOne_homogenise,
      setOne_countOp]

/-- Powers of a variable in the two models of the grid complex. -/
theorem monomialEquiv_iterate_mulVar (b₀ : Fin n) (z : Chains n) (N : ℕ) :
    monomialEquiv n (ZMod 2) ((mulVar (ZMod 2) _ b₀)^[N] z) =
      (MvPolynomial.X b₀ : MvPolynomial (Fin n) (ZMod 2)) ^ N • monomialEquiv n (ZMod 2) z := by
  induction N with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ N ih => rw [Function.iterate_succ_apply', monomialEquiv_mulVar, ih, smul_smul, pow_succ']

/-- The differential in the two models of the grid complex. -/
theorem monomialEquiv_countOp (z : Chains n) :
    monomialEquiv n (ZMod 2) (G.countOp (ZMod 2) ∅ 0 z) =
      G.gradedDifferential (ZMod 2) (fun _ => 1) (monomialEquiv n (ZMod 2) z) := by
  rw [← G.blockedBoundary_one_eq_countOp, G.monomialEquiv_blockedBoundary (ZMod 2) (fun _ => 1) z]

/-- **The classes that no power of a variable kills.**  The minus grid homology of a knot has one
of Alexander grading `a` exactly when some chain of Alexander grading at least `a` is a cycle that
does not bound when all variables are set to one. -/
theorem exists_nonTorsion_iff_hasClass (hG : ∀ i j, G.comp i = G.comp j) (b₀ : Fin n) (a : ℤ) :
    (∃ d : ℤ, ∃ ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
      ∀ (i : Fin n) (m : ℕ), (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0) ↔
      HasClass G Finset.univ a := by
  have hD : G.minusDifferential (ZMod 2) (fun _ => 1) =
      G.gradedDifferential (ZMod 2) fun _ => 1 :=
    G.minusDifferential_eq (ZMod 2) _ (isSignFunction_of_two_eq_zero (by decide) _)
  have hvar : ∀ (i : Fin n) (m : ℕ)
      (ξ : endHomology (G.minusDifferential (ZMod 2) fun _ => 1)),
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ =
        (MvPolynomial.X b₀ : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ :=
    fun i m ξ => G.X_pow_smul_eq_X_pow_smul_of_comp_eq (ZMod 2) _ (hG i b₀) m ξ
  unfold minusHomologyPiece minusHomology
  rw [hD] at hvar ⊢
  constructor
  · rintro ⟨d, ξ, hξ, hne⟩
    obtain ⟨⟨z, hz⟩, hmem, rfl⟩ := AddSubgroup.mem_map.1 hξ
    set c := (monomialEquiv n (ZMod 2)).symm z with hc
    have hzc : z = monomialEquiv n (ZMod 2) c := by rw [hc, LinearEquiv.apply_symm_apply]
    have hcw : c ∈ weighted G {a} := by
      have h1 := (G.mem_gradedPiece_iff_monomialEquiv_mem (ZMod 2) d (fun _ => (a : ℚ)) c).2
        (by rw [← hzc]; exact hmem)
      refine Finsupp.supported_mono (fun g hg => ?_) h1
      have h2 : (weight G g : ℚ) = a := by rw [← generatorDegree_snd hG g (G.comp b₀), hg.2]
      exact Int.cast_injective h2
    have hDc : G.countOp (ZMod 2) ∅ 0 c = 0 := by
      apply (monomialEquiv n (ZMod 2)).injective
      rw [monomialEquiv_countOp, ← hzc, map_zero]
      exact hz
    refine ⟨c, Finsupp.supported_mono (fun g hg => ?_) hcw, by rw [hDc, map_zero], fun y hy => ?_⟩
    · exact (show weight G g = a from hg).ge
    obtain ⟨y', hy'⟩ := exists_eq_of_univ hG b₀ hDc ⟨y, hy⟩
    obtain ⟨N, y'', hy''⟩ := exists_iterate_eq b₀ hcw hy'
    refine hne b₀ N ?_
    change (MvPolynomial.X b₀ : MvPolynomial (Fin n) (ZMod 2)) ^ N •
      (Submodule.Quotient.mk ⟨z, hz⟩ : endHomology (G.gradedDifferential (ZMod 2) fun _ => 1)) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    refine ⟨monomialEquiv n (ZMod 2) y'', ?_⟩
    rw [← monomialEquiv_countOp, ← hy'', monomialEquiv_iterate_mulVar, ← hzc]
    rfl
  · intro h
    obtain ⟨z, hz, hDz, hne⟩ := (h.of_univ hG b₀).exists_homogeneous
    by_contra hcon
    push Not at hcon
    have key := G.cycle_induction (ZMod 2) (fun _ => 1) {γ | γ.2 = fun _ => (a : ℚ)}
      (fun v => ∃ m : ℕ, (MvPolynomial.X b₀ : MvPolynomial (Fin n) (ZMod 2)) ^ m •
        monomialEquiv n (ZMod 2) v ∈
          LinearMap.range (G.gradedDifferential (ZMod 2) fun _ => 1))
      ⟨0, by rw [map_zero, smul_zero]; exact Submodule.zero_mem _⟩ ?_ ?_ z ?_ ?_
    · obtain ⟨m, w, hw⟩ := key
      refine hne ((monomialEquiv n (ZMod 2)).symm w) ?_
      rw [← setOne_iterate_mulVar b₀ z m]
      congr 1
      apply (monomialEquiv n (ZMod 2)).injective
      rw [monomialEquiv_iterate_mulVar, monomialEquiv_countOp, LinearEquiv.apply_symm_apply, hw]
    · rintro v w ⟨m₁, h₁⟩ ⟨m₂, h₂⟩
      refine ⟨m₁ + m₂, ?_⟩
      rw [map_add, smul_add]
      refine Submodule.add_mem _ ?_ ?_
      · rw [pow_add, mul_comm, mul_smul]
        exact Submodule.smul_mem _ _ h₁
      · rw [pow_add, mul_smul]
        exact Submodule.smul_mem _ _ h₂
    · rintro ⟨d, s⟩ (rfl : s = _) v hv hv0
      have hmem := (G.mem_gradedPiece_iff_monomialEquiv_mem (ZMod 2) d (fun _ => (a : ℚ)) v).1 hv
      have hker : monomialEquiv n (ZMod 2) v ∈
          LinearMap.ker (G.gradedDifferential (ZMod 2) fun _ => 1) := by
        rw [LinearMap.mem_ker, ← G.monomialEquiv_blockedBoundary (ZMod 2), hv0, map_zero]
      obtain ⟨i, m, hm⟩ := hcon d _ (mk_mem_endHomologyClasses
        (G.gradedDifferential (ZMod 2) fun _ => 1)
        (G.bigradedPiece (ZMod 2) d fun _ => (a : ℚ)).toAddSubgroup
        ⟨monomialEquiv n (ZMod 2) v, hker⟩ hmem)
      refine ⟨m, ?_⟩
      have hm' := (hvar i m _).symm.trans hm
      change (MvPolynomial.X b₀ : MvPolynomial (Fin n) (ZMod 2)) ^ m •
        (Submodule.Quotient.mk ⟨monomialEquiv n (ZMod 2) v, hker⟩ :
          endHomology (G.gradedDifferential (ZMod 2) fun _ => 1)) = 0 at hm'
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hm'
      exact hm'
    · refine Finsupp.supported_mono (fun g hg => ?_) hz
      refine funext fun c => ?_
      rw [generatorDegree_snd hG, show weight G g = a from hg]
    · rw [G.blockedBoundary_one_eq_countOp, hDz]

/-- With all variables set to one only the grid state of a generator is left. -/
theorem setOne_univ_eq (c : Chains n) :
    setOne Finset.univ c = Finsupp.lmapDomain (ZMod 2) (ZMod 2)
      (fun x : Equiv.Perm (Fin n) => (x, (0 : Fin n → ℕ)))
        (Finsupp.lmapDomain (ZMod 2) (ZMod 2) Prod.fst c) := by
  rw [← LinearMap.comp_apply, ← Finsupp.lmapDomain_comp]
  refine congrArg (fun f => Finsupp.lmapDomain (ZMod 2) (ZMod 2) f c) (funext fun g => ?_)
  rw [Finset.piecewise_univ]
  rfl

/-- With all variables set to one the count of the rectangles without `X` is the differential of the
tilde complex of the diagram with exchanged decorations. -/
theorem lmapDomain_fst_countOp (c : Chains n) :
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) Prod.fst (G.countOp (ZMod 2) ∅ 0 c) =
      GridConcordance.tildeDifferential (GridConcordance.swapMarks G)
        (Finsupp.lmapDomain (ZMod 2) (ZMod 2) Prod.fst c) := by
  refine LinearMap.congr_fun (f := Finsupp.lmapDomain (ZMod 2) (ZMod 2) Prod.fst ∘ₗ
    G.countOp (ZMod 2) ∅ 0)
      (g := GridConcordance.tildeDifferential (GridConcordance.swapMarks G) ∘ₗ
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) Prod.fst)
        (Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_) c
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, countOp_single, one_smul, map_sum,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, GridConcordance.tildeDifferential_single]
  rw [← Finset.filter_filter]
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (Finset.sum_filter _ _).symm
  have h : G.ChainCond ∅ 0 r.rect.chain ↔
      GridConcordance.TildeCond (GridConcordance.swapMarks G) r :=
    ⟨fun h i => congrFun h.1 i,
      fun h => ⟨funext h, fun i hi => absurd hi (Finset.notMem_empty i)⟩⟩
  simp only [h]
  split_ifs
  · rw [Finsupp.mapDomain_single]
  · rw [Finsupp.mapDomain_zero]

/-- **With all variables set to one** the cycles that do not bound are those of the tilde complex of
the diagram with exchanged decorations. -/
theorem hasClass_univ_iff (a : ℤ) :
    HasClass G Finset.univ a ↔
      ∃ x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x : Equiv.Perm (Fin n) | a ≤ G.totalAlexander x},
        GridConcordance.tildeDifferential (GridConcordance.swapMarks G) x = 0 ∧
          x ∉ LinearMap.range
            (GridConcordance.tildeDifferential (GridConcordance.swapMarks G)) := by
  have hinj : Function.Injective (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
      fun x : Equiv.Perm (Fin n) => (x, (0 : Fin n → ℕ))) :=
    Finsupp.mapDomain_injective fun x y h => congrArg Prod.fst h
  have hπι : ∀ w : Equiv.Perm (Fin n) →₀ ZMod 2, Finsupp.lmapDomain (ZMod 2) (ZMod 2) Prod.fst
      (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
        (fun x : Equiv.Perm (Fin n) => (x, (0 : Fin n → ℕ))) w) = w := fun w => by
    rw [← LinearMap.comp_apply, ← Finsupp.lmapDomain_comp]
    exact Finsupp.mapDomain_id
  constructor
  · rintro ⟨c, hc, hdc, hne⟩
    refine ⟨Finsupp.lmapDomain (ZMod 2) (ZMod 2) Prod.fst c, ?_, ?_, ?_⟩
    · have h1 := Submodule.mem_map_of_mem (f := Finsupp.lmapDomain (ZMod 2) (ZMod 2) Prod.fst) hc
      rw [weighted, Finsupp.lmapDomain_supported] at h1
      refine Finsupp.supported_mono ?_ h1
      rintro _ ⟨g, hg, rfl⟩
      have h2 : a ≤ G.totalAlexander g.1 - ∑ i, (g.2 i : ℤ) := hg
      have h3 : (0 : ℤ) ≤ ∑ i, (g.2 i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
      change a ≤ G.totalAlexander g.1
      linarith
    · rw [← lmapDomain_fst_countOp]
      refine hinj ?_
      rw [← setOne_univ_eq, hdc, map_zero]
    · rintro ⟨w, hw⟩
      refine hne (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
        (fun x : Equiv.Perm (Fin n) => (x, (0 : Fin n → ℕ))) w) ?_
      rw [setOne_univ_eq, setOne_univ_eq, lmapDomain_fst_countOp, hπι, hw]
  · rintro ⟨x, hx, hdx, hne⟩
    refine ⟨Finsupp.lmapDomain (ZMod 2) (ZMod 2)
        (fun x : Equiv.Perm (Fin n) => (x, (0 : Fin n → ℕ))) x, ?_, ?_, fun y hy => hne ?_⟩
    · have h1 := Submodule.mem_map_of_mem (f := Finsupp.lmapDomain (ZMod 2) (ZMod 2)
        (fun x : Equiv.Perm (Fin n) => (x, (0 : Fin n → ℕ)))) hx
      rw [Finsupp.lmapDomain_supported] at h1
      refine Finsupp.supported_mono ?_ h1
      rintro _ ⟨x, hx, rfl⟩
      change a ≤ G.totalAlexander x - ∑ i, ((0 : Fin n → ℕ) i : ℤ)
      simpa using hx
    · rw [setOne_univ_eq, lmapDomain_fst_countOp, hπι, hdx, map_zero]
    · refine ⟨Finsupp.lmapDomain (ZMod 2) (ZMod 2) Prod.fst y, ?_⟩
      rw [setOne_univ_eq, setOne_univ_eq, hπι] at hy
      rw [← lmapDomain_fst_countOp]
      exact (hinj hy).symm

end UnitVariables

end Diagram

end Grid
