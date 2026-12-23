/-
The classes below a level that define Υ, read at `U = 1`.
-/
import Canon.Lemmas.FloerAnalysis.ALG.TopClass
import Canon.Lemmas.KnotFloer.Upsilon.Infinity
import Canon.Lemmas.FurtherNotions.Upsilon.SeriesRing

/-!
# The classes that define Υ, at `U = 1`

Setting `U = 1` in the complex `CF⁻` leaves a vector space on the generators with a differential, in
which only the parity of the Maslov grading remains.  A class of grading zero of `CFK^∞` below the
level `s` of `t` is a cycle at `U = 1`, no boundary, on generators of even grading whose degree
`M - t A` is at least `-2 s`.  When the complex at `U = 0` has the homology of the sphere, every
cycle on generators of odd grading is a boundary, so the condition on the parity can be dropped.
Hence `-2` times the least level with a class is the greatest degree of a homogeneous class of the
complex over a ring of series in `v` that no power of `v` kills.

## Main definitions

* `FurtherNotions.Upsilon.atOne δ`: the differential at `U = 1`.

## Main results

* `FurtherNotions.Upsilon.mem_range_atOne_of_odd`: odd cycles bound.
* `FurtherNotions.Upsilon.hasClassBelow_iff_exists_atOne`: the classes below a level.
* `FurtherNotions.Upsilon.isLeast_hasClassBelow_iff`: the least level and the greatest degree.
-/

open HeegaardFloer KnotFloer MvPolynomial

noncomputable section

namespace FurtherNotions.Upsilon

variable {G : Type*}
  (δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G →₀ MvPolynomial (Fin 1) (ZMod 2)))

/-- The endomorphism at `U = 1` of the vector space on the generators. -/
def atOne : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    (δ (Finsupp.single x 1)).mapRange (MvPolynomial.eval fun _ => 1) (map_zero _)

/-- The entries at `U = 1`. -/
@[simp] theorem atOne_single_apply (x y : G) :
    atOne δ (Finsupp.single x 1) y = MvPolynomial.eval (fun _ => 1) (δ (Finsupp.single x 1) y) := by
  rw [atOne, Finsupp.linearCombination_single, one_smul, Finsupp.mapRange_apply]

/-- Forgetting the power of `U` turns the differential of `CFK^∞` into the one at `U = 1`. -/
theorem mapDomain_infDifferential (c : G × ℤ →₀ ZMod 2) :
    (IsUpsilon.infDifferential δ c).mapDomain Prod.fst = atOne δ (c.mapDomain Prod.fst) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.mapDomain_add, hv, hw, Finsupp.mapDomain_add, map_add]
  | single e r =>
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul,
      map_smul, Finsupp.mapDomain_single]
    congr 1
    rw [IsUpsilon.infDifferential, Finsupp.linearCombination_single, one_smul, Finsupp.sum,
      Finsupp.mapDomain_finsetSum, atOne, Finsupp.linearCombination_single, one_smul]
    simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
    rw [← Finsupp.sum_single ((δ (Finsupp.single e.1 1)).mapRange _ _), Finsupp.sum_mapRange_index
      (fun _ => Finsupp.single_zero _), Finsupp.sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finsupp.single_finsetSum, MvPolynomial.eval_eq]
    simp

variable {δ} {M : G → ℤ}

/-- In one grading a basis element is determined by its generator. -/
theorem injOn_fst_degree (d : ℤ) :
    Set.InjOn (Prod.fst : G × ℤ → G) {e | IsUpsilon.degree M e = d} := by
  rintro ⟨x, i⟩ hi ⟨y, j⟩ hj (rfl : x = y)
  simp only [Set.mem_ofPred_eq, IsUpsilon.degree] at hi hj
  exact Prod.ext rfl (by dsimp only; omega)

variable (hM : ∀ x y k, (δ (Finsupp.single x 1) y).coeff k ≠ 0 → M y - 2 * (k 0 : ℤ) = M x - 1)

include hM in
/-- The differential of `CFK^∞` lowers the grading by one. -/
theorem infDifferential_mem_supported {d : ℤ} {c : G × ℤ →₀ ZMod 2}
    (hc : c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {e | IsUpsilon.degree M e = d}) :
    IsUpsilon.infDifferential δ c ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {e | IsUpsilon.degree M e = d - 1} := by
  rw [IsUpsilon.infDifferential, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ =>
    Submodule.sum_mem _ fun k hk => Finsupp.single_mem_supported _ _ ?_)
  have h1 := hM e.1 y k (MvPolynomial.mem_support_iff.1 hk)
  have h2 : IsUpsilon.degree M e = d := hc he
  simp only [Set.mem_ofPred_eq, IsUpsilon.degree] at h2 ⊢
  omega

include hM in
/-- The entries at `U = 1` change the parity of the Maslov grading. -/
theorem odd_sub_of_atOne_ne_zero {x y : G} (h : atOne δ (Finsupp.single x 1) y ≠ 0) :
    Odd (M x - M y) := by
  rw [atOne_single_apply, MvPolynomial.eval_eq] at h
  obtain ⟨k, hk, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have := hM x y k (MvPolynomial.mem_support_iff.1 hk)
  exact ⟨-(k 0 : ℤ), by omega⟩

include hM in
/-- The differential at `U = 1` of the generators of odd grading. -/
theorem atOne_filter_odd (u : G →₀ ZMod 2) :
    atOne δ (u.filter fun x => Odd (M x)) = (atOne δ u).filter fun x => Even (M x) := by
  induction u using Finsupp.induction_linear with
  | zero => rw [Finsupp.filter_zero, map_zero, Finsupp.filter_zero]
  | add v w hv hw => rw [Finsupp.filter_add, map_add, map_add, Finsupp.filter_add, hv, hw]
  | single x r =>
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.filter_smul, Finsupp.filter_smul, map_smul]
    congr 1
    by_cases hx : Odd (M x)
    · rw [Finsupp.filter_single_of_pos (fun x => Odd (M x)) hx, eq_comm,
        Finsupp.filter_eq_self_iff]
      intro y hy
      have := odd_sub_of_atOne_ne_zero hM hy
      rw [Int.odd_sub] at this
      exact this.1 hx
    · rw [Finsupp.filter_single_of_neg (fun x => Odd (M x)) hx, map_zero, eq_comm,
        Finsupp.filter_eq_zero_iff]
      intro y hy
      by_contra hne
      have := odd_sub_of_atOne_ne_zero hM hne
      rw [Int.odd_sub] at this
      exact hx (this.2 hy)

include hM in
/-- **Classes below a level at `U = 1`.**  The generators with a basis element of grading zero are
those of even Maslov grading, and the level of the basis element is `-(M - t A) / 2`. -/
theorem hasClassBelow_iff {A : G → Fin 1 → ℚ} {t s : ℝ} :
    IsUpsilon.HasClassBelow δ M A t s ↔
      ∃ u : G →₀ ZMod 2, (∀ x, u x ≠ 0 → Even (M x) ∧ -2 * s ≤ M x - t * A x 0) ∧
        atOne δ u = 0 ∧ u ∉ LinearMap.range (atOne δ) := by
  classical
  -- the chain of grading `d` of a chain at `U = 1`
  have hlift : ∀ (d : ℤ) (u : G →₀ ZMod 2), (∀ x, u x ≠ 0 → Even (d - M x)) →
      ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {e | IsUpsilon.degree M e = d},
        c.mapDomain Prod.fst = u := fun d u hu => by
    refine ⟨u.mapDomain fun x => (x, (d - M x) / 2), fun e he => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support he)
      obtain ⟨k, hk⟩ := hu x (Finsupp.mem_support_iff.1 hx)
      simp only [Set.mem_ofPred_eq, IsUpsilon.degree]
      omega
    · rw [← Finsupp.mapDomain_comp]
      exact Finsupp.mapDomain_id
  have hinj : ∀ {d : ℤ} {c c' : G × ℤ →₀ ZMod 2},
      c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {e | IsUpsilon.degree M e = d} →
      c' ∈ Finsupp.supported (ZMod 2) (ZMod 2) {e | IsUpsilon.degree M e = d} →
      c.mapDomain Prod.fst = c'.mapDomain Prod.fst → c = c' := fun {d} _ _ h h' =>
    fun heq => Finsupp.mapDomain_injOn _ (injOn_fst_degree (M := M) d) h h' heq
  constructor
  · rintro ⟨c, hc, hdc, hne⟩
    have hc0 : c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {e | IsUpsilon.degree M e = 0} :=
      Finsupp.supported_mono (fun e he => he.1) hc
    have hsupp : ∀ x, c.mapDomain Prod.fst x ≠ 0 → Even (M x) ∧ -2 * s ≤ M x - t * A x 0 := by
      intro x hx
      obtain ⟨⟨y, i⟩, he, rfl⟩ :=
        Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hx))
      obtain ⟨h1, h2⟩ := hc he
      simp only [IsUpsilon.degree, IsUpsilon.level] at h1 h2 ⊢
      refine ⟨⟨-i, by omega⟩, ?_⟩
      have h3 : (M y : ℝ) + 2 * i = 0 := by exact_mod_cast h1
      linarith
    refine ⟨c.mapDomain Prod.fst, hsupp, ?_, ?_⟩
    · rw [← mapDomain_infDifferential, hdc, Finsupp.mapDomain_zero]
    · rintro ⟨b, hb⟩
      obtain ⟨b', hb', hbb'⟩ := hlift 1 (b.filter fun x => Odd (M x)) fun x hx => by
        have : Odd (M x) := of_not_not fun h => hx (Finsupp.filter_apply_neg _ _ h)
        exact Odd.sub_odd odd_one this
      refine hne ⟨b', hinj (infDifferential_mem_supported hM hb') hc0 ?_⟩
      rw [mapDomain_infDifferential, hbb', atOne_filter_odd hM, hb, Finsupp.filter_eq_self_iff]
      exact fun x hx => (hsupp x hx).1
  · rintro ⟨u, hu, hdu, hne⟩
    obtain ⟨c, hc, rfl⟩ := hlift 0 u fun x hx => by simpa using (hu x hx).1
    refine ⟨c, fun e he => ⟨hc he, ?_⟩, ?_, fun ⟨b, hb⟩ => hne ⟨b.mapDomain Prod.fst, ?_⟩⟩
    · have h0 : M e.1 + 2 * e.2 = 0 := hc he
      have h1 := (hu e.1 (by
        rw [Finsupp.mapDomain_apply' _ c hc (injOn_fst_degree (M := M) 0) (hc he)]
        exact Finsupp.mem_support_iff.1 he)).2
      have h3 : (M e.1 : ℝ) + 2 * e.2 = 0 := by exact_mod_cast h0
      rw [IsUpsilon.level]
      linarith
    · refine hinj (infDifferential_mem_supported hM hc) (Submodule.zero_mem _) ?_
      rw [mapDomain_infDifferential, hdu, Finsupp.mapDomain_zero]
    · rw [← mapDomain_infDifferential, hb]

/-- A generator in the image of a chain is in the image of one of its generators. -/
theorem exists_ne_zero_of_apply_ne_zero {A G : Type*} [CommSemiring A]
    {L : (G →₀ A) →ₗ[A] (G →₀ A)} {e : G →₀ A} {y : G} (h : L e y ≠ 0) :
    ∃ x, e x ≠ 0 ∧ L (Finsupp.single x 1) y ≠ 0 := by
  rw [apply_eq_sum] at h
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, Finsupp.mem_support_iff.1 hx, right_ne_zero_of_mul hne⟩

/-- **Odd cycles bound** if they bound for the part of the differential that lowers the grading by
one, the other parts raising it. -/
theorem mem_range_of_odd [Finite G] {D D₀ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {M : G → ℤ}
    (hD : ∀ x y, D (Finsupp.single x 1) y ≠ 0 → M x - 1 ≤ M y ∧ Odd (M x - M y))
    (hD₀ : ∀ x y, D₀ (Finsupp.single x 1) y = if M y = M x - 1 then D (Finsupp.single x 1) y else 0)
    (hdd : D ∘ₗ D = 0)
    (hodd : ∀ m, Odd m → ∀ w : G →₀ ZMod 2, (∀ x, w x ≠ 0 → M x = m) → D₀ w = 0 →
      ∃ b : G →₀ ZMod 2, (∀ x, b x ≠ 0 → M x = m + 1) ∧ D₀ b = w)
    {u : G →₀ ZMod 2} (hu : ∀ x, u x ≠ 0 → Odd (M x)) (hdu : D u = 0) :
    u ∈ LinearMap.range D := by
  -- the lowest part of a chain under `D`
  have hlow : ∀ (m : ℤ) (v : G →₀ ZMod 2), (∀ x, v x ≠ 0 → m ≤ M x) → ∀ y, M y = m - 1 →
      D v y = D₀ (v.filter fun x => M x = m) y := fun m v hv y hy => by
    rw [apply_eq_sum D₀, Finsupp.sum_of_support_subset _ (Finset.filter_subset _ _) _ (by simp),
      apply_eq_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hD₀, Finsupp.filter_apply]
    by_cases hxm : M x = m
    · rw [if_pos hxm, if_pos (by omega)]
    · rw [if_neg hxm, zero_mul]
      by_contra hne
      have h1 := (hD x y (right_ne_zero_of_mul hne)).1
      have h2 := hv x (Finsupp.mem_support_iff.1 hx)
      omega
  obtain ⟨N, hN⟩ := (Set.finite_range M).bddAbove
  suffices h : ∀ (n : ℕ) (u : G →₀ ZMod 2), (∀ x, u x ≠ 0 → Odd (M x) ∧ N + 1 - n ≤ M x) →
      D u = 0 → u ∈ LinearMap.range D by
    obtain ⟨L, hL⟩ := (Set.finite_range M).bddBelow
    refine h (N + 1 - L).toNat u (fun x hx => ⟨hu x hx, ?_⟩) hdu
    have := hL (Set.mem_range_self x)
    have := hN (Set.mem_range_self x)
    omega
  intro n
  induction n with
  | zero =>
    intro u hu _
    have : u = 0 := Finsupp.ext fun x => of_not_not fun hx => by
      have h1 := (hu x hx).2
      have h2 := hN (Set.mem_range_self x)
      simp only [Nat.cast_zero] at h1
      omega
    exact this ▸ Submodule.zero_mem _
  | succ n ih =>
    intro u hu hdu
    set m : ℤ := N + 1 - (n + 1 : ℕ) with hm
    by_cases hmo : Odd m
    · have hw : D₀ (u.filter fun x => M x = m) = 0 := Finsupp.ext fun y => by
        by_cases hy : M y = m - 1
        · rw [← hlow m u (fun x hx => (hu x hx).2) y hy, hdu]
        · by_contra hne
          obtain ⟨x, hx, hxy⟩ := exists_ne_zero_of_apply_ne_zero hne
          rw [hD₀] at hxy
          have hxm : M x = m := of_not_not fun h => hx (Finsupp.filter_apply_neg _ _ h)
          exact hxy (if_neg (by omega))
      obtain ⟨b, hb, hbw⟩ := hodd m hmo (u.filter fun x => M x = m)
        (fun x hx => of_not_not fun h => hx (Finsupp.filter_apply_neg _ _ h)) hw
      have key : u - D b ∈ LinearMap.range D := by
        refine ih (u - D b) (fun y hy => ?_) ?_
        · have h1 : Odd (M y) ∧ m ≤ M y := by
            by_cases huy : u y = 0
            · obtain ⟨x, hx, hxy⟩ := exists_ne_zero_of_apply_ne_zero
                (L := D) (e := b) (y := y) fun h => hy (by simp [huy, h])
              obtain ⟨h2, h3⟩ := hD x y hxy
              rw [hb x hx] at h2 h3
              refine ⟨?_, by omega⟩
              obtain ⟨i, hi⟩ := h3
              obtain ⟨j, hj⟩ := hmo
              exact ⟨j - i, by omega⟩
            · exact hu y huy
          refine ⟨h1.1, ?_⟩
          have h2 : M y ≠ m := fun hym => hy (by
            rw [Finsupp.sub_apply, hlow (m + 1) b (fun x hx => (hb x hx).ge) y (by omega),
              (Finsupp.filter_eq_self_iff _ _).2 hb, hbw, Finsupp.filter_apply, if_pos hym,
              sub_self])
          omega
        · rw [map_sub, hdu, ← LinearMap.comp_apply, hdd, LinearMap.zero_apply, sub_zero]
      simpa using Submodule.add_mem _ key (LinearMap.mem_range_self D b)
    · refine ih u (fun x hx => ⟨(hu x hx).1, ?_⟩) hdu
      have h1 := hu x hx
      have h2 : M x ≠ m := fun h => hmo (h ▸ h1.1)
      omega

/-- Setting `U = 1` commutes with the differentials. -/
theorem atOne_mapRange (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    atOne δ (c.mapRange (eval fun _ => 1) (map_zero _)) =
      (δ c).mapRange (eval fun _ => 1) (map_zero _) := Finsupp.ext fun y => by
  rw [Finsupp.mapRange_apply, apply_eq_sum, apply_eq_sum δ,
    Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [atOne_single_apply, map_mul]

/-- The square of the differential at `U = 1`. -/
theorem atOne_comp_self (hd : δ ∘ₗ δ = 0) : atOne δ ∘ₗ atOne δ = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  have h1 : atOne δ (Finsupp.single x 1) =
      (δ (Finsupp.single x 1)).mapRange (eval fun _ => 1) (map_zero _) :=
    Finsupp.ext fun y => by rw [atOne_single_apply, Finsupp.mapRange_apply]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [h1, atOne_mapRange, ← LinearMap.comp_apply, hd]
  simp

include hM in
/-- The entries at `U = 0` are those at `U = 1` between generators whose gradings differ by one. -/
theorem constantPart_single_apply (x y : G) :
    FloerAnalysis.constantPart δ (Finsupp.single x 1) y =
      if M y = M x - 1 then atOne δ (Finsupp.single x 1) y else 0 := by
  have h0 : FloerAnalysis.constantPart δ (Finsupp.single x 1) y =
      (δ (Finsupp.single x 1) y).coeff 0 := by
    rw [FloerAnalysis.constantPart_single]
    rfl
  rw [h0]
  split_ifs with hy
  · have h1 : δ (Finsupp.single x 1) y = C ((δ (Finsupp.single x 1) y).coeff 0) := by
      refine MvPolynomial.ext _ _ fun k => ?_
      rw [coeff_C]
      split_ifs with hk
      · rw [hk]
      · by_contra hne
        have h2 := hM x y k hne
        exact hk (Finsupp.ext fun i => by rw [Subsingleton.elim i 0, Finsupp.zero_apply]; omega)
    rw [atOne_single_apply, h1, eval_C, coeff_C, if_pos rfl]
  · by_contra hne
    exact hy (by simpa using hM x y 0 hne)

include hM in
/-- **Odd cycles bound** at `U = 1` when the complex at `U = 0` has the homology of the sphere. -/
theorem mem_range_atOne_of_odd [Finite G] (hd : δ ∘ₗ δ = 0)
    (hS : IsKnotFilteredComplex.IsSphereHomology (FloerAnalysis.constantPart δ) M)
    {u : G →₀ ZMod 2} (hu : ∀ x, u x ≠ 0 → Odd (M x)) (hdu : atOne δ u = 0) :
    u ∈ LinearMap.range (atOne δ) := by
  refine mem_range_of_odd (D₀ := FloerAnalysis.constantPart δ) (fun x y hxy => ⟨?_, ?_⟩)
    (constantPart_single_apply hM) (atOne_comp_self hd) (fun m hm w hw hdw => ?_) hu hdu
  · rw [atOne_single_apply, eval_eq] at hxy
    obtain ⟨k, hk, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
    have := hM x y k (mem_support_iff.1 hk)
    omega
  · exact odd_sub_of_atOne_ne_zero hM hxy
  · have hM' : ∀ e, ∀ c ∈ maslovPiece M e, δ c ∈ maslovPiece M (e - 1) := fun e c hc =>
      FloerAnalysis.Grid.map_mem_maslovPiece
        (fun x => IsUpsilon.mem_maslovPiece_iff.2 (hM x)) hc
    obtain ⟨b, hb, hbw⟩ := FloerAnalysis.exists_constantPart_eq_of_isSphereHomology hM' hS (e := m)
      (by rintro rfl; simp at hm) (fun x hx => hw x (Finsupp.mem_support_iff.1 hx)) hdw
    exact ⟨b, fun x hx => hb (Finsupp.mem_support_iff.2 hx), hbw⟩

include hM in
/-- **Classes below a level**: the condition on the parity of the Maslov grading can be dropped when
the complex at `U = 0` has the homology of the sphere. -/
theorem hasClassBelow_iff_exists_atOne [Finite G] (hd : δ ∘ₗ δ = 0)
    (hS : IsKnotFilteredComplex.IsSphereHomology (FloerAnalysis.constantPart δ) M)
    {A : G → Fin 1 → ℚ} {t s : ℝ} :
    IsUpsilon.HasClassBelow δ M A t s ↔
      ∃ u : G →₀ ZMod 2, (∀ x, u x ≠ 0 → -2 * s ≤ M x - t * A x 0) ∧
        atOne δ u = 0 ∧ u ∉ LinearMap.range (atOne δ) := by
  classical
  rw [hasClassBelow_iff hM]
  refine ⟨fun ⟨u, hu, h⟩ => ⟨u, fun x hx => (hu x hx).2, h⟩, fun ⟨u, hu, hdu, hne⟩ => ?_⟩
  have hodd : atOne δ (u.filter fun x => Odd (M x)) = 0 := by
    rw [atOne_filter_odd hM, hdu, Finsupp.filter_zero]
  have hsum := u.filter_add_filter_not fun x => Odd (M x)
  refine ⟨u.filter fun x => ¬Odd (M x), fun x hx => ?_, ?_, fun h => hne ?_⟩
  · have h1 : ¬Odd (M x) := of_not_not fun h => hx (Finsupp.filter_apply_neg _ _ h)
    rw [Finsupp.filter_apply_pos (fun x => ¬Odd (M x)) _ h1] at hx
    exact ⟨Int.not_odd_iff_even.1 h1, hu x hx⟩
  · rw [← hsum, map_add, hodd, zero_add] at hdu
    exact hdu
  · rw [← hsum]
    refine Submodule.add_mem _ (mem_range_atOne_of_odd hM hd hS (fun x hx => ?_) hodd) h
    exact of_not_not fun h => hx (Finsupp.filter_apply_neg _ _ h)

variable {R : Type*} [CommRing R] [Algebra (ZMod 2) R] {S : SeriesRing R}

include hM in
/-- **The least level and the greatest degree.** Let `d` be the differential over a ring of series
in `v` with the entries of the one at `U = 1`, the generator `x` having the degree `M x - t A x`.
Then `-f / 2` is the least level with a class of grading zero exactly if `f` is the greatest degree
of a homogeneous cycle whose class no power of `v` kills. -/
theorem isLeast_hasClassBelow_iff [Finite G] (hd : δ ∘ₗ δ = 0)
    (hS : IsKnotFilteredComplex.IsSphereHomology (FloerAnalysis.constantPart δ) M)
    {A : G → Fin 1 → ℚ} {t f : ℝ} {gr : G → ℝ} (hgr : ∀ x, gr x = M x - t * A x 0)
    (hexp : ∀ x y (n : ℤ), 0 ≤ gr x - gr y + n → gr x - gr y + n ∈ S.exponents)
    {d : (G →₀ R) →ₗ[R] (G →₀ R)} (hd' : ∀ x y, d (Finsupp.single x 1) y =
      atOne δ (Finsupp.single x 1) y • S.v (gr y - gr x + 1))
    (hpos : ∀ x y, atOne δ (Finsupp.single x 1) y ≠ 0 → 0 ≤ gr y - gr x + 1) :
    IsLeast {s | IsUpsilon.HasClassBelow δ M A t s} (-f / 2) ↔
      IsGreatest {g | ∃ c, IsHomogeneous S gr g c ∧ d c = 0 ∧
        ∀ n : ℕ, S.v n • c ∉ LinearMap.range d} f := by
  have hQ := exists_isHomogeneous_iff (S := S) hd'
    (fun x y hxy => by simpa using hexp y x 1 (by simpa using hpos x y hxy)) fun F y => by
      obtain ⟨n, hn⟩ := exists_nat_ge (∑ x ∈ F, |gr x - gr y|)
      refine ⟨n, fun x hx => ?_⟩
      have h1 := Finset.single_le_sum (f := fun x => |gr x - gr y|) (fun _ _ => abs_nonneg _) hx
      have h2 := neg_abs_le (gr x - gr y)
      exact_mod_cast hexp x y n (by push_cast; linarith)
  have hP : ∀ s, IsUpsilon.HasClassBelow δ M A t s ↔
      ∃ u : G →₀ ZMod 2, (∀ x, u x ≠ 0 → -2 * s ≤ gr x) ∧ atOne δ u = 0 ∧
        u ∉ LinearMap.range (atOne δ) := fun s => by
    rw [hasClassBelow_iff_exists_atOne hM hd hS]
    simp only [hgr]
  -- the class of a homogeneous cycle lies below a level, and conversely up to moving the level
  have hPQ : ∀ g, (∃ c, IsHomogeneous S gr g c ∧ d c = 0 ∧
      ∀ n : ℕ, S.v n • c ∉ LinearMap.range d) → IsUpsilon.HasClassBelow δ M A t (-g / 2) :=
    fun g hg => by
      obtain ⟨u, hu, h⟩ := (hQ g).1 hg
      exact (hP _).2 ⟨u, fun x hx => by linarith [S.nonneg _ (hu x hx)], h⟩
  have hQP : ∀ s, IsUpsilon.HasClassBelow δ M A t s → ∃ g ≥ -2 * s, ∃ c, IsHomogeneous S gr g c ∧
      d c = 0 ∧ ∀ n : ℕ, S.v n • c ∉ LinearMap.range d := fun s hs => by
    obtain ⟨u, hu, hdu, hne⟩ := (hP s).1 hs
    have hu0 : u.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h => hne (by simp [h])
    obtain ⟨y, hy, hmin⟩ := u.support.exists_min_image gr hu0
    refine ⟨gr y, hu y (Finsupp.mem_support_iff.1 hy), (hQ _).2 ⟨u, fun x hx => ?_, hdu, hne⟩⟩
    simpa using hexp x y 0 (by simpa using hmin x (Finsupp.mem_support_iff.2 hx))
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨g, hg, hc⟩ := hQP _ h1
    have h3 : -f / 2 ≤ -g / 2 := h2 (hPQ g hc)
    obtain rfl : g = f := by linarith
    exact ⟨hc, fun g' hg' => by have : -g / 2 ≤ -g' / 2 := h2 (hPQ g' hg'); linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hPQ f h1, fun s hs => ?_⟩
    obtain ⟨g, hg, hc⟩ := hQP s hs
    have : g ≤ f := h2 hc
    linarith

end FurtherNotions.Upsilon
