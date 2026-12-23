/-
The grid τ-invariant through the complex `Ĉ(G)`: the condition on chains of the grid complex.
-/
import Canon.Grid.Complex
import Canon.Lemmas.Filtration.NonzeroLevel
import Canon.Lemmas.Grid.ComplexFiltered
import Canon.Lemmas.Grid.CountOp
import Canon.Lemmas.Grid.Diagram
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The grid τ-invariant through the complex `Ĉ(G)`: lemmas

Let `G` be a grid diagram, `C⁻(G)` its grid complex over the field with two elements, with the
differential `∂` that counts all empty rectangles, and `i` a column.  The grid `τ`-invariant of
`Canon/Grid/HatTau.lean` is stated with the homology of the quotient
`Ĉ(G) = C⁻(G) / U_i C⁻(G)`.  This file does not import that definition, so that its results can
be used to test it: the statements are about chains of `C⁻(G)`, and about the quotient of
`C⁻(G)` by a submodule `N` whose members are the multiples of `U_i`.

* `Grid.Diagram.HasHatCycle G i k`: some chain `c` of the level `k` of the Alexander filtration
  with `∂c` a multiple of `U_i` is such that `c - ∂e` is a multiple of `U_i` for no chain `e`;
* `Grid.Diagram.hasHatCycle_iff_le`: these levels are the integers above a given one as soon as
  that one is such a level and its predecessor is not;
* `Grid.Diagram.inducedFiltration_mapQ_ne_bot_iff`: `G.HasHatCycle i k` says that the map from
  the homology of the image of the level `k` in `C⁻(G) / N` to the homology of `C⁻(G) / N` is
  non-zero; `Grid.Diagram.isLeast_inducedFiltration_mapQ_iff` and its variants describe the
  least such level;
* `Grid.Diagram.mapQ_differential_comp_self`: the differential of `C⁻(G) / N` squares to zero;
* `Grid.Diagram.mapQ_differential_mkQ_single`: on the class of a grid state the differential of
  `C⁻(G) / N` counts the empty rectangles that do not contain the `O` of the column `i`;
* `Grid.Diagram.map_mkQ_alexanderFiltration_restrictScalars_eq_span`: the image of the level `m`
  in `C⁻(G) / N` is generated over the field by the classes of the elements `U^a x` with
  `a i = 0` of filtration level at most `m`.
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- Some chain of the level `k` of the Alexander filtration of the grid complex over the field
with two elements is a cycle and not a boundary modulo the variable `U_i`: its differential is
a multiple of `U_i`, and it differs from every boundary by a chain that is not a multiple of
`U_i`. -/
def HasHatCycle (G : Diagram n) (i : Fin n) (k : ℤ) : Prop :=
  ∃ c ∈ G.alexanderFiltration (ZMod 2) fun _ => (k : ℚ),
    (∃ f, G.differential (ZMod 2) (fun _ => 1) c =
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f) ∧
    ∀ e f, c - G.differential (ZMod 2) (fun _ => 1) e ≠
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f

/-- A chain that is a cycle and not a boundary modulo `U_i` in one level of the Alexander
filtration is one in every higher level. -/
theorem HasHatCycle.mono {G : Diagram n} {i : Fin n} {k k' : ℤ} (hk : G.HasHatCycle i k)
    (h : k ≤ k') : G.HasHatCycle i k' := by
  obtain ⟨c, hc, hdc, hce⟩ := hk
  exact ⟨c, G.alexanderFiltration_mono (ZMod 2) (fun _ => Int.cast_le.2 h) hc, hdc, hce⟩

/-- If the level `a` of the Alexander filtration has a chain that is a cycle and not a boundary
modulo `U_i`, and the level `b = a - 1` has none, then the levels with such a chain are the
integers that are at least `a`. -/
theorem hasHatCycle_iff_le {G : Diagram n} {i : Fin n} {a b : ℤ} (h1 : G.HasHatCycle i a)
    (h2 : ¬ G.HasHatCycle i b) (hab : a = b + 1) (k : ℤ) : G.HasHatCycle i k ↔ a ≤ k := by
  refine ⟨fun hk => ?_, fun hk => h1.mono hk⟩
  by_contra hak
  exact h2 (hk.mono (by omega))

/-- The coordinates of a multiple of the variable `U_i` are divisible by `U_i`. -/
theorem X_dvd_apply_of_eq_X_smul {i : Fin n}
    {c f : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hc : c = (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f) (x : Equiv.Perm (Fin n)) :
    (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ∣ c x :=
  ⟨f x, by rw [hc, Finsupp.smul_apply, smul_eq_mul]⟩

section Quotient

variable (G : Diagram n) {i : Fin n}
  {N : Submodule (MvPolynomial (Fin n) (ZMod 2))
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))}

/-- For every column `i` the multiples of the variable `U_i` form a submodule of the chains of
the grid complex. -/
theorem exists_submodule_forall_mem_iff (n : ℕ) (i : Fin n) :
    ∃ N : Submodule (MvPolynomial (Fin n) (ZMod 2))
        (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)),
      ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e = c :=
  ⟨LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin n) (ZMod 2))
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) (MvPolynomial.X i)), fun c => by
      rw [LinearMap.mem_range]
      simp only [LinearMap.lsmul_apply]⟩

/-- A multiple `p · x` of a grid state is a multiple of the variable `U_i` exactly when `U_i`
divides the polynomial `p`. -/
theorem single_mem_iff_X_dvd
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e = c)
    {x : Equiv.Perm (Fin n)} {p : MvPolynomial (Fin n) (ZMod 2)} :
    Finsupp.single x p ∈ N ↔ (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ∣ p := by
  rw [hN]
  constructor
  · rintro ⟨e, he⟩
    simpa using X_dvd_apply_of_eq_X_smul he.symm x
  · rintro ⟨q, rfl⟩
    exact ⟨Finsupp.single x q, by rw [Finsupp.smul_single, smul_eq_mul]⟩

/-- The differential of the grid complex maps the multiples of `U_i` to multiples of `U_i`. -/
theorem le_comap_differential
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e = c) :
    N ≤ N.comap (G.differential (ZMod 2) fun _ => 1) := by
  intro c hc
  obtain ⟨e, rfl⟩ := (hN c).1 hc
  exact (hN _).2 ⟨G.differential (ZMod 2) (fun _ => 1) e, by rw [map_smul]⟩

/-- The condition `Grid.Diagram.HasHatCycle`, stated with a submodule `N` whose members are the
multiples of `U_i`. -/
theorem hasHatCycle_iff_mem
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e = c)
    (k : ℤ) :
    G.HasHatCycle i k ↔ ∃ c ∈ G.alexanderFiltration (ZMod 2) fun _ => (k : ℚ),
      G.differential (ZMod 2) (fun _ => 1) c ∈ N ∧
        ∀ e, c - G.differential (ZMod 2) (fun _ => 1) e ∉ N := by
  unfold HasHatCycle
  refine exists_congr fun c => and_congr_right fun _ => and_congr ?_ (forall_congr' fun e => ?_)
  · rw [hN]
    exact exists_congr fun f => eq_comm
  · rw [hN, not_exists]
    exact forall_congr' fun f => not_congr eq_comm

/-- **The condition of the grid `τ`-invariant on chains.**  Let `N` be the submodule of the
multiples of `U_i`.  The map from the homology of the image of the level `k` of the Alexander
filtration in `C⁻(G) / N` to the homology of `C⁻(G) / N` is non-zero exactly when some chain `c`
of the level `k`, whose differential is a multiple of `U_i`, differs from every boundary `∂e` by
a chain that is not a multiple of `U_i`. -/
theorem inducedFiltration_mapQ_ne_bot_iff
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e = c)
    (h : N ≤ N.comap (G.differential (ZMod 2) fun _ => 1)) (k : ℤ) :
    FilteredComplex.inducedFiltration (N.mapQ N (G.differential (ZMod 2) fun _ => 1) h)
        (fun m => (G.alexanderFiltration (ZMod 2) fun _ => (m : ℚ)).map N.mkQ) k ≠ ⊥ ↔
      G.HasHatCycle i k := by
  rw [FilteredComplex.inducedFiltration_mapQ_ne_bot_iff, G.hasHatCycle_iff_mem hN]

/-- **The least level, through two consecutive levels.**  Let `N` be the submodule of the
multiples of `U_i`.  The integer `m` is the least `k` such that the map from the homology of the
image of the level `k` in `C⁻(G) / N` to the homology of `C⁻(G) / N` is non-zero exactly when
the level `m` has a chain that is a cycle and not a boundary modulo `U_i` and the level `m - 1`
has none. -/
theorem isLeast_inducedFiltration_mapQ_iff
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e = c)
    (h : N ≤ N.comap (G.differential (ZMod 2) fun _ => 1)) (m : ℤ) :
    IsLeast {k : ℤ | FilteredComplex.inducedFiltration
        (N.mapQ N (G.differential (ZMod 2) fun _ => 1) h)
        (fun m => (G.alexanderFiltration (ZMod 2) fun _ => (m : ℚ)).map N.mkQ) k ≠ ⊥} m ↔
      G.HasHatCycle i m ∧ ¬ G.HasHatCycle i (m - 1) := by
  simp only [G.inducedFiltration_mapQ_ne_bot_iff hN h]
  constructor
  · rintro ⟨hm, hlow⟩
    refine ⟨hm, fun hm' => ?_⟩
    have := hlow hm'
    omega
  · rintro ⟨hm, hlow⟩
    refine ⟨hm, fun k hk => ?_⟩
    by_contra hkm
    exact hlow (HasHatCycle.mono hk (by omega))

/-- **The least level, from the set of the levels.**  Let `N` be the submodule of the multiples
of `U_i`, and suppose that the levels of the Alexander filtration with a chain that is a cycle
and not a boundary modulo `U_i` are the integers that are at least `a`.  Then `a` is the least
`k` such that the map from the homology of the image of the level `k` in `C⁻(G) / N` to the
homology of `C⁻(G) / N` is non-zero, and no other integer is. -/
theorem isLeast_inducedFiltration_mapQ_iff_eq
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e = c)
    (h : N ≤ N.comap (G.differential (ZMod 2) fun _ => 1)) {a : ℤ}
    (ha : ∀ k, G.HasHatCycle i k ↔ a ≤ k) (m : ℤ) :
    IsLeast {k : ℤ | FilteredComplex.inducedFiltration
        (N.mapQ N (G.differential (ZMod 2) fun _ => 1) h)
        (fun m => (G.alexanderFiltration (ZMod 2) fun _ => (m : ℚ)).map N.mkQ) k ≠ ⊥} m ↔
      m = a := by
  rw [G.isLeast_inducedFiltration_mapQ_iff hN h, ha, ha]
  omega

/-- **The least level, on chains.**  Let `N` be the submodule of the multiples of `U_i`.  The
integer `m` is the least `k` such that the map from the homology of the image of the level `k`
in `C⁻(G) / N` to the homology of `C⁻(G) / N` is non-zero exactly when some chain `c` of the
level `m` of the Alexander filtration, whose differential is a multiple of `U_i`, differs from
every boundary by a chain that is not a multiple of `U_i`, while every chain of a lower level
whose differential is a multiple of `U_i` differs from some boundary by a multiple of `U_i`. -/
theorem isLeast_inducedFiltration_mapQ_iff_chains
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e = c)
    (h : N ≤ N.comap (G.differential (ZMod 2) fun _ => 1)) (m : ℤ) :
    IsLeast {k : ℤ | FilteredComplex.inducedFiltration
        (N.mapQ N (G.differential (ZMod 2) fun _ => 1) h)
        (fun m => (G.alexanderFiltration (ZMod 2) fun _ => (m : ℚ)).map N.mkQ) k ≠ ⊥} m ↔
      (∃ c ∈ G.alexanderFiltration (ZMod 2) fun _ => (m : ℚ),
        (∃ f, G.differential (ZMod 2) (fun _ => 1) c =
          (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f) ∧
        ∀ e f, c - G.differential (ZMod 2) (fun _ => 1) e ≠
          (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f) ∧
      ∀ k < m, ∀ c ∈ G.alexanderFiltration (ZMod 2) fun _ => (k : ℚ),
        (∃ f, G.differential (ZMod 2) (fun _ => 1) c =
          (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f) →
        ∃ e f, c - G.differential (ZMod 2) (fun _ => 1) e =
          (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f := by
  rw [G.isLeast_inducedFiltration_mapQ_iff hN h]
  refine and_congr_right fun hm => ⟨fun hlow k hk c hc hdc => ?_, fun hlow hm' => ?_⟩
  · by_contra hne
    exact hlow (HasHatCycle.mono ⟨c, hc, hdc, fun e f hef => hne ⟨e, f, hef⟩⟩ (by omega))
  · obtain ⟨c, hc, hdc, hce⟩ := hm'
    obtain ⟨e, f, hef⟩ := hlow (m - 1) (by omega) c hc hdc
    exact hce e f hef

/-- The differential of the quotient of the grid complex over the field with two elements by a
submodule that the differential maps into itself squares to zero. -/
theorem mapQ_differential_comp_self
    (h : N ≤ N.comap (G.differential (ZMod 2) fun _ => 1)) :
    N.mapQ N (G.differential (ZMod 2) fun _ => 1) h ∘ₗ
      N.mapQ N (G.differential (ZMod 2) fun _ => 1) h = 0 := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ q
  have hd : G.differential (ZMod 2) (fun _ => 1) (G.differential (ZMod 2) (fun _ => 1) c) = 0 :=
    LinearMap.congr_fun
      (G.differential_comp_differential_of_two_eq_zero (ZMod 2) (by decide) fun _ => 1) c
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply, hd,
    Submodule.Quotient.mk_zero, LinearMap.zero_apply]

/-! ### Generators of the quotient complex -/

/-- The class modulo the multiples of `U_i` of an element `U^a x` whose exponent of `U_i` is not
zero vanishes. -/
theorem mkQ_single_monomial_eq_zero
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e = c)
    (x : Equiv.Perm (Fin n)) {a : Fin n →₀ ℕ} (ha : a i ≠ 0) :
    N.mkQ (Finsupp.single x (MvPolynomial.monomial a (1 : ZMod 2))) = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, single_mem_iff_X_dvd hN,
    MvPolynomial.X_dvd_monomial]
  exact Or.inr ha

/-- **The differential of the quotient complex on generators.**  Let `N` be the submodule of the
multiples of `U_i`.  The differential of `C⁻(G) / N` sends the class of `p · x`, for a grid state
`x` and a polynomial `p`, to the sum over the empty rectangles `r` starting at `x` that do not
contain the `O` of the column `i` of the classes of `p · ∏_{j ≠ i} U_j^{O_j(r)} · y`, where `y`
is the state at which `r` ends. -/
theorem mapQ_differential_mkQ_single
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e = c)
    (h : N ≤ N.comap (G.differential (ZMod 2) fun _ => 1)) (x : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) (ZMod 2)) :
    N.mapQ N (G.differential (ZMod 2) fun _ => 1) h (N.mkQ (Finsupp.single x p)) =
      ∑ r ∈ Finset.univ.filter
          (fun r : EmptyRectB n => r.src = x ∧ r.rect.chain (i, G.O i) = 0),
        N.mkQ (Finsupp.single r.tgt
          (p * ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) ^
            (r.rect.chain (j, G.O j)).toNat)) := by
  classical
  have hp : (Finsupp.single x p : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) =
      p • Finsupp.single x 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hone : (((1 : ℤˣ) : ℤ) : MvPolynomial (Fin n) (ZMod 2)) = 1 := by simp
  have hfilter : Finset.univ.filter
      (fun r : EmptyRectB n => r.src = x ∧ r.rect.chain (i, G.O i) = 0) =
      (Finset.univ.filter (fun r : EmptyRectB n => r.src = x)).filter
        (fun r => r.rect.chain (i, G.O i) = 0) := by
    rw [Finset.filter_filter]
  rw [Submodule.mkQ_apply, Submodule.mapQ_apply, ← Submodule.mkQ_apply, hp, map_smul, hfilter,
    Finset.sum_filter]
  unfold differential
  rw [Finsupp.linearCombination_single, one_smul, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul, hone, one_mul,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  split_ifs with h0
  · rw [h0, Int.toNat_zero, pow_zero, one_mul]
  · have h1 : r.rect.chain (i, G.O i) = 1 := (r.rect.chain_eq_zero_or_eq_one _).resolve_left h0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, single_mem_iff_X_dvd hN, h1,
      Int.toNat_one, pow_one]
    exact Dvd.dvd.mul_left (Dvd.intro _ rfl) p

/-- **Generators of the levels of the quotient complex, over the field.**  Let `N` be the
submodule of the multiples of `U_i`.  The image in `C⁻(G) / N` of the level `m` of the Alexander
filtration is generated, already as a vector space over the field with two elements, by the
classes of the elements `U^a x`, with `x` a grid state and `a` a family of exponents that
vanishes at `i`, such that for every component the Alexander grading of `x` minus the sum of the
exponents over the columns of the component is at most `m`. -/
theorem map_mkQ_alexanderFiltration_restrictScalars_eq_span
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e = c)
    (m : ℤ) :
    ((G.alexanderFiltration (ZMod 2) fun _ => (m : ℚ)).map N.mkQ).restrictScalars (ZMod 2) =
      Submodule.span (ZMod 2)
        {q | ∃ (x : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ), a i = 0 ∧
          (∀ comp : G.Component, G.alexander x comp - ∑ j ∈ G.columns comp, (a j : ℚ) ≤ m) ∧
          q = N.mkQ (Finsupp.single x (MvPolynomial.monomial a 1))} := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨c, hc, rfl⟩
    have hc' := (G.mem_alexanderFiltration_iff (ZMod 2)).1 hc
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun x _ => ?_
    have hx := hc' x
    rw [← MvPolynomial.support_sum_monomial_coeff (c x), ← Finsupp.singleAddHom_apply,
      map_sum, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hsm : Finsupp.singleAddHom x (MvPolynomial.monomial a (MvPolynomial.coeff a (c x))) =
        MvPolynomial.coeff a (c x) • (Finsupp.single x (MvPolynomial.monomial a (1 : ZMod 2)) :
          Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) := by
      rw [Finsupp.singleAddHom_apply, Finsupp.smul_single, MvPolynomial.smul_monomial,
        smul_eq_mul, mul_one]
    rw [hsm, LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    by_cases hai : a i = 0
    · exact Submodule.subset_span ⟨x, a, hai, hx a ha, rfl⟩
    · rw [mkQ_single_monomial_eq_zero hN x hai]
      exact zero_mem _
  · rintro _ ⟨x, a, -, ha, rfl⟩
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, a, ha, rfl⟩)

/-- For a grid diagram of a knot the columns of the only component are all the columns. -/
theorem columns_eq_univ_of_forall_comp_eq (hG : ∀ j j', G.comp j = G.comp j')
    (comp : G.Component) : G.columns comp = Finset.univ := by
  obtain ⟨j, rfl⟩ := G.comp_surjective comp
  exact Finset.eq_univ_of_forall fun j' => G.mem_columns.2 (hG j' j)

/-- **Generators of the levels of the quotient complex for a knot.**  Let `N` be the submodule
of the multiples of `U_i`.  For a grid diagram `G` of a knot the image in `C⁻(G) / N` of the
level `m` of the Alexander filtration is generated, as a vector space over the field with two
elements, by the classes of the elements `U^a x`, with `x` a grid state and `a` a family of
exponents that vanishes at `i`, such that `A(x) - ∑_j a_j ≤ m`. -/
theorem map_mkQ_alexanderFiltration_restrictScalars_eq_span_of_forall_comp_eq
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e = c)
    (hG : ∀ j j', G.comp j = G.comp j') (m : ℤ) :
    ((G.alexanderFiltration (ZMod 2) fun _ => (m : ℚ)).map N.mkQ).restrictScalars (ZMod 2) =
      Submodule.span (ZMod 2)
        {q | ∃ (x : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ), a i = 0 ∧
          G.alexander x (G.comp i) - ∑ j, (a j : ℚ) ≤ m ∧
          q = N.mkQ (Finsupp.single x (MvPolynomial.monomial a 1))} := by
  rw [G.map_mkQ_alexanderFiltration_restrictScalars_eq_span hN]
  congr 1
  ext q
  refine exists_congr fun x => exists_congr fun a => and_congr_right fun _ =>
    and_congr_left fun _ => ⟨fun h => ?_, fun h comp => ?_⟩
  · have h1 := h (G.comp i)
    rwa [G.columns_eq_univ_of_forall_comp_eq hG] at h1
  · obtain ⟨j, rfl⟩ := G.comp_surjective comp
    rw [G.columns_eq_univ_of_forall_comp_eq hG, hG j i]
    exact h

end Quotient

end Diagram

end Grid
