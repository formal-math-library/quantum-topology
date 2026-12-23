/-
Hat grid homology of knots with staircases, determined by the Alexander polynomial.
-/
import Canon.Lemmas.FloerAnalysis.SURG.LSpaceEndgame
import Canon.Lemmas.FloerLinks.Staircase.LiveDegree
import Canon.Lemmas.GridConcordance.Hat.ModelConsequences

/-!
# Staircases and the Alexander polynomial

The live degree above all levels of a staircase is zero, the degree of the homology of the hat
complex of the three-sphere, and the signed counts are the partial sums of the coefficients of the
Alexander polynomial.  So two knots with staircases and one normalised Alexander polynomial have
isomorphic hat grid homology in every bidegree (Ozsváth and Szabó, *On knot Floer homology and
lens space surgeries*, Theorem 1.2).

## Main results

* `FloerLinks.Staircase.nonempty_gridHomology_equiv_of_isStaircaseOf`: the comparison.
-/

open scoped DirectSum Manifold LaurentPolynomial

namespace FloerLinks.Staircase

open Finsupp Module FloerAnalysis FloerAnalysis.Surgery HeegaardFloer KnotFloer Grid

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {G : Type} [Fintype G] {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A M : G → ℤ}

/-- A staircase of a knot has the properties used for its gradings. -/
theorem hyps_of_isStaircaseOf (h : IsStaircaseOf K D A M) : Hyps D A M :=
  ⟨h.sq, h.fil, h.shift, h.deg, h.hook, h.sum_negOnePow⟩

/-- The chain on the basis elements `[x, 0]` of a chain of the column. -/
noncomputable def columnChain (v : G →₀ ZMod 2) : G × ℤ →₀ ZMod 2 :=
  Finsupp.mapDomain (fun x => (x, (0 : ℤ))) v

omit [Fintype G] in
/-- The coefficients of a chain of the column. -/
theorem columnChain_apply (v : G →₀ ZMod 2) (x : G) : columnChain v (x, 0) = v x :=
  Finsupp.mapDomain_apply (fun _ _ h => (Prod.ext_iff.1 h).1) v x

omit [Fintype G] in
/-- A chain of the column lives on the basis elements `[x, 0]`. -/
theorem exists_of_columnChain_ne_zero {v : G →₀ ZMod 2} {p : G × ℤ} (hp : columnChain v p ≠ 0) :
    ∃ x, v x ≠ 0 ∧ p = (x, 0) := by
  classical
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hp))
  exact ⟨x, Finsupp.mem_support_iff.1 hx, rfl⟩

omit [Fintype G] in
/-- The differential of the column read on the full complex. -/
theorem apply_columnChain (v : G →₀ ZMod 2) (y : G) :
    D (columnChain v) (y, 0) = columnDifferential D v y := rfl

/-- **Above all levels the column has its class in degree zero.** -/
theorem hasClass_column_zero (h : IsStaircaseOf K D A M) {B : ℤ} (hB : ∀ x, A x ≤ B) :
    HasClass D M (regionBasis A {p | p.1 = 0 ∧ p.2 < B + 1}) 0 := by
  classical
  obtain ⟨⟨n, E, hE⟩, hall⟩ := h.model
  obtain ⟨m, rfl⟩ := hE.exists_add_two
  obtain ⟨-, -, f, g, k, k', hfG, -, -, -, -, -, -, -, hfd, hgd, hgf, hfg⟩ := hall _ E hE 0
  obtain ⟨z, hz0, hdz, hz1⟩ := GridConcordance.exists_cycle_hatAugmentation_eq_one E 0
  have hmem : ∀ p : G × ℤ, p ∈ regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < B + 1} ↔ p.2 = 0 :=
    fun p => by
      simp only [regionBasis, Set.mem_ofPred_eq]
      have := hB p.1
      omega
  set v : G →₀ ZMod 2 := f z with hv
  have hv0 : v ∈ (columnComplex D A M h.sq h.fil h.deg).grading 0 := hfG 0 z hz0
  have hcyc : columnDifferential D v = 0 := by
    refine (LinearMap.congr_fun hfd z).symm.trans ?_
    rw [LinearMap.comp_apply]
    exact (congrArg f hdz).trans (map_zero f)
  refine ⟨columnChain v, fun p hp => ?_, fun q hq => ?_, fun ⟨y, hy, hDy⟩ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := exists_of_columnChain_ne_zero hp
    refine ⟨(hmem _).2 rfl, ?_⟩
    have h2 : M x = 0 := hv0 (Finsupp.mem_support_iff.2 hx)
    show M x + 2 * (0 : ℤ) = 0
    omega
  · obtain ⟨q, b⟩ := q
    obtain rfl : b = 0 := (hmem _).1 hq
    rw [apply_columnChain, hcyc, Finsupp.zero_apply]
  · set w : G →₀ ZMod 2 := Finsupp.comapDomain (fun x => (x, (0 : ℤ))) y
      (fun _ _ _ _ e => (Prod.ext_iff.1 e).1) with hw
    have hyw : columnChain w = y := by
      ext ⟨x, b⟩
      by_cases hb : b = 0
      · subst hb
        rw [columnChain_apply, hw]
        rfl
      · rw [show y (x, b) = 0 from by
          by_contra hne
          exact hb ((hmem _).1 (hy _ hne))]
        by_contra hne
        obtain ⟨_, -, he⟩ := exists_of_columnChain_ne_zero hne
        exact hb (Prod.ext_iff.1 he).2
    have hdw : columnDifferential D w = v := by
      ext x
      rw [← apply_columnChain, hyw, hDy (x, 0) ((hmem _).2 rfl), columnChain_apply]
    have h1 := congrArg (GridConcordance.hatAugmentation E 0) (LinearMap.congr_fun hgf z)
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      map_add, map_sub] at h1
    have h2 : g (f z) = GridConcordance.hatDifferential E 0 (g w) := by
      rw [← hv, ← hdw]
      exact LinearMap.congr_fun hgd w
    have h3 : GridConcordance.hatDifferential E 0 z = 0 := hdz
    rw [h2, h3, map_zero] at h1
    simp only [GridConcordance.hatDifferential, LinearMap.restrictScalars_apply,
      GridConcordance.hatAugmentation_differential, map_zero, add_zero, zero_sub] at h1
    rw [hz1] at h1
    exact absurd h1 (by decide)

/-- The signed counts up to a level agree for staircases with one Euler characteristic. -/
theorem levelSum_le_congr {G' : Type} [Fintype G'] {A' M' : G' → ℤ}
    (hc : ∀ i, levelSum M A (· = i) = levelSum M' A' (· = i)) (m : ℤ) :
    levelSum M A (· ≤ m) = levelSum M' A' (· ≤ m) := by
  classical
  obtain ⟨L, hL⟩ := (Set.finite_range A).bddBelow
  obtain ⟨L', hL'⟩ := (Set.finite_range A').bddBelow
  set c := min (min (L - 1) (L' - 1)) m with hcdef
  have e0 : levelSum M A (· ≤ c) = 0 := Finset.sum_eq_zero fun x hx => by
    have := hL ⟨x, rfl⟩
    have := (Finset.mem_filter.1 hx).2
    omega
  have e0' : levelSum M' A' (· ≤ c) = 0 := Finset.sum_eq_zero fun x hx => by
    have := hL' ⟨x, rfl⟩
    have := (Finset.mem_filter.1 hx).2
    omega
  have hcm : c ≤ m := min_le_right _ _
  clear_value c
  induction m, hcm using Int.leInduction with
  | base => rw [e0, e0']
  | succ m hm ih =>
    have h1 := levelSum_eq_sub M A (m + 1)
    have h2 := levelSum_eq_sub M' A' (m + 1)
    rw [add_sub_cancel_right] at h1 h2
    have h3 := hc (m + 1)
    have h4 := ih
    omega

variable {K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {G' : Type} [Fintype G'] {D' : (G' × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G' × ℤ →₀ ZMod 2)}
  {A' M' : G' → ℤ}

/-- Staircases with one Euler characteristic have classes of the same degrees at every point. -/
theorem hasClass_point_congr (h : IsStaircaseOf K D A M) (h' : IsStaircaseOf K' D' A' M')
    (hc : ∀ i, levelSum M A (· = i) = levelSum M' A' (· = i)) (m e : ℤ) :
    HasClass D M (regionBasis A {p | p.1 = 0 ∧ p.2 = m}) e ↔
      HasClass D' M' (regionBasis A' {p | p.1 = 0 ∧ p.2 = m}) e := by
  classical
  have H := hyps_of_isStaircaseOf h
  have H' := hyps_of_isStaircaseOf h'
  have hS := levelSum_le_congr hc
  obtain ⟨B₁, hB₁⟩ := (Set.finite_range A).bddAbove
  obtain ⟨B₂, hB₂⟩ := (Set.finite_range A').bddAbove
  set B := max (max B₁ B₂) m with hBdef
  have hB : ∀ x, A x ≤ B := fun x =>
    (hB₁ ⟨x, rfl⟩).trans ((le_max_left B₁ B₂).trans (le_max_left _ m))
  have hB' : ∀ x, A' x ≤ B := fun x =>
    (hB₂ ⟨x, rfl⟩).trans ((le_max_right B₁ B₂).trans (le_max_left _ m))
  have one : levelSum M A (· ≤ B) = 1 := by
    rw [levelSum, Finset.filter_true_of_mem fun x _ => hB x]
    exact H.count
  have top : ∀ d d', IsLive D A M B d → IsLive D' A' M' B d' → d = d' := fun d d' hd hd' =>
    (H.isLive_unique hd (Or.inl ⟨one, hasClass_column_zero h hB⟩)).trans
      (H'.isLive_unique hd' (Or.inl ⟨(hS B).symm.trans one, hasClass_column_zero h' hB'⟩)).symm
  have key : ∀ k : ℕ, ∀ d d', IsLive D A M (B - k) d → IsLive D' A' M' (B - k) d' → d = d' := by
    intro k
    induction k with
    | zero => simpa using top
    | succ k ih =>
      intro d d' hd hd'
      obtain ⟨c, hc₀⟩ := H.exists_isLive (B - k)
      obtain ⟨c', hc₀'⟩ := H'.exists_isLive (B - k)
      obtain rfl := ih c c' hc₀ hc₀'
      have hk : B - ((k + 1 : ℕ) : ℤ) = B - k - 1 := by push_cast; ring
      rw [hk] at hd hd'
      rcases H.count_le (B - k - 1) with s | s
      · exact (H.isLive_unique hd ((H.step hc₀).2.1 s)).trans
          (H'.isLive_unique hd' ((H'.step hc₀').2.1 ((hS _).symm.trans s))).symm
      · exact (H.isLive_unique hd ((H.step hc₀).1 s)).trans
          (H'.isLive_unique hd' ((H'.step hc₀').1 ((hS _).symm.trans s))).symm
  obtain ⟨d, hd⟩ := H.exists_isLive m
  obtain ⟨d', hd'⟩ := H'.exists_isLive m
  have hBm : m ≤ B := le_max_right _ _
  obtain rfl : d = d' := key (B - m).toNat d d'
    (by rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel])
    (by rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel])
  rw [H.hasClass_point_iff hd, H'.hasClass_point_iff hd', hS m, hS (m - 1)]

/-- The hat grid homology in one bidegree has dimension at most one, and one exactly if the point
has a class of that degree. -/
theorem finrank_gridHomology_iff (h : IsStaircaseOf K D A M) {n : ℕ} {E : Diagram n}
    (hE : E.Presents K) (i : Fin n) (d a : ℤ) :
    Module.Finite (ZMod 2) (E.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (a : ℚ)) ∧
      finrank (ZMod 2) (E.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (a : ℚ)) ≤ 1 ∧
      (finrank (ZMod 2) (E.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (a : ℚ)) = 1 ↔
        HasClass D M (regionBasis A {p | p.1 = 0 ∧ p.2 = a}) d) := by
  classical
  let C := columnComplex D A M h.sq h.fil h.deg
  let δ : ({x : G // A x ∈ ({a} : Set ℤ)} →₀ ZMod 2) →ₗ[ZMod 2]
      ({x : G // A x ∈ ({a} : Set ℤ)} →₀ ZMod 2) := levelComponent A A {a} (columnDifferential D)
  let Q : ℤ → Submodule (ZMod 2) ({x : G // A x ∈ ({a} : Set ℤ)} →₀ ZMod 2) := fun j =>
    Finsupp.supported (ZMod 2) (ZMod 2) {x | M x.1 = j}
  obtain ⟨e₁⟩ := nonempty_gridHomology_equiv_gradedPiece i hE.comp_eq (h.model.2 n E hE i) d a
  obtain ⟨e₂⟩ : Nonempty (GridConcordance.GradedPieceHomology C.grading C.filtration C.d d a ≃ₗ[ZMod 2]
      cyclesModBoundaries δ (Q d) (Q (d + 1))) :=
    nonempty_gradedPieceHomology_equiv_levelPiece C d a
  obtain ⟨e₃⟩ : Nonempty ((⨁ m : ℤ, cyclesModBoundaries δ (Q m) (Q (m + 1))) ≃ₗ[ZMod 2]
      differentialHomology δ) :=
    nonempty_directSum_cyclesModBoundaries_equiv δ Q (isInternal_degreePart C a)
      fun m v hv => levelComponent_mem_degreePart C a m hv
  have hfin : Module.Finite (ZMod 2) (cyclesModBoundaries δ (Q d) (Q (d + 1))) :=
    inferInstance
  have hfinD := finite_differentialHomology δ
  have hle : finrank (ZMod 2) (cyclesModBoundaries δ (Q d) (Q (d + 1))) ≤ 1 := by
    refine le_trans (LinearMap.finrank_le_finrank_of_injective
      (f := e₃.toLinearMap ∘ₗ DirectSum.lof (ZMod 2) ℤ
        (fun m => cyclesModBoundaries δ (Q m) (Q (m + 1))) d) ?_) ?_
    · exact e₃.injective.comp (DirectSum.of_injective (β := fun m =>
        cyclesModBoundaries δ (Q m) (Q (m + 1))) d)
    · exact (finrank_levelPiece_columnComplex D A a).trans_le
        (finrank_homology_point_le_one h.sq h.fil h.shift h.hook a)
  have he := (e₁.trans e₂).finrank_eq
  refine ⟨Module.Finite.equiv (e₁.trans e₂).symm, he.trans_le hle, ?_⟩
  rw [he]
  have hmem : ∀ p : G × ℤ, p ∈ regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} ↔
      p.2 = 0 ∧ A p.1 = a := fun p => by
    simp only [regionBasis, Set.mem_ofPred_eq]
    omega
  let L : ({x : G // A x ∈ ({a} : Set ℤ)} →₀ ZMod 2) → (G × ℤ →₀ ZMod 2) := fun w =>
    columnChain (Finsupp.mapDomain Subtype.val w)
  have hL : ∀ w (y : {x : G // A x ∈ ({a} : Set ℤ)}), D (L w) (y.1, 0) = δ w y :=
    fun w y => rfl
  have hLv : ∀ w (y : {x : G // A x ∈ ({a} : Set ℤ)}), L w (y.1, 0) = w y := fun w y =>
    (columnChain_apply _ _).trans (Finsupp.mapDomain_apply Subtype.val_injective w y)
  have hLon : ∀ w p, L w p ≠ 0 →
      ∃ y : {x : G // A x ∈ ({a} : Set ℤ)}, w y ≠ 0 ∧ p = (y.1, 0) := fun w p hp => by
    obtain ⟨x, hx, rfl⟩ := exists_of_columnChain_ne_zero hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hx))
    exact ⟨y, Finsupp.mem_support_iff.1 hy, rfl⟩
  have back : ∀ v : G × ℤ →₀ ZMod 2, IsOn (regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a}) v →
      ∃ w, L w = v := fun v hv => by
    refine ⟨Finsupp.comapDomain (fun y : {x : G // A x ∈ ({a} : Set ℤ)} => (y.1, (0 : ℤ))) v
      (fun _ _ _ _ e => Subtype.ext (Prod.ext_iff.1 e).1), Finsupp.ext fun p => ?_⟩
    by_cases hp : p.2 = 0 ∧ A p.1 = a
    · obtain ⟨x, b⟩ := p
      obtain ⟨rfl, hx⟩ : b = 0 ∧ A x = a := hp
      exact (hLv _ ⟨x, hx⟩).trans (Finsupp.comapDomain_apply _ _ _ _)
    · rw [hv.eq_zero fun h1 => hp ((hmem p).1 h1)]
      by_contra hne
      obtain ⟨y, -, rfl⟩ := hLon _ p hne
      exact hp ⟨rfl, y.2⟩
  constructor
  · intro h1
    obtain ⟨x, hx⟩ : ∃ x : cyclesModBoundaries δ (Q d) (Q (d + 1)), x ≠ 0 := by
      by_contra hne
      push Not at hne
      have := subsingleton_of_forall_eq 0 hne
      rw [Module.finrank_zero_of_subsingleton] at h1
      exact zero_ne_one h1
    obtain ⟨⟨c, hcδ, hcQ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨L c, fun p hp => ?_, fun q hq => ?_, fun ⟨y, hy, hDy⟩ => hx ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hLon c p hp
      refine ⟨(hmem _).2 ⟨rfl, y.2⟩, ?_⟩
      have : M y.1 = d := hcQ (Finsupp.mem_support_iff.2 hy)
      show M y.1 + 2 * (0 : ℤ) = d
      omega
    · obtain ⟨q, b⟩ := q
      obtain ⟨rfl, hq'⟩ : b = 0 ∧ A q = a := (hmem _).1 hq
      exact (hL c ⟨q, hq'⟩).trans (DFunLike.congr_fun (LinearMap.mem_ker.1 hcδ) _)
    · obtain ⟨y', hy', hDy'⟩ := Bounds.exists_homogeneous h.deg (d := d) ⟨y, hy, hDy⟩
        fun p hp => by
          obtain ⟨z, hz, rfl⟩ := hLon c p hp
          have : M z.1 = d := hcQ (Finsupp.mem_support_iff.2 hz)
          show M z.1 + 2 * (0 : ℤ) = d
          omega
      obtain ⟨w, rfl⟩ := back y' (IsOn.mono hy' fun _ hp => hp.1)
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨w, fun z hz => ?_, ?_⟩
      · have h2 := (hy' (z.1, 0) (by rwa [hLv, ← Finsupp.mem_support_iff])).2
        have : M z.1 + 2 * (0 : ℤ) = d + 1 := h2
        show M z.1 = d + 1
        omega
      · exact Finsupp.ext fun z =>
          (hL w z).symm.trans ((hDy' (z.1, 0) ((hmem _).2 ⟨rfl, z.2⟩)).trans (hLv c z))
  · rintro ⟨v, hv, hcyc, hne⟩
    obtain ⟨c, rfl⟩ := back v (IsOn.mono hv fun _ hp => hp.1)
    have hcQ : c ∈ Q d := fun y hy => by
      have h2 : M y.1 + 2 * (0 : ℤ) = d :=
        (hv (y.1, 0) (by rwa [hLv, ← Finsupp.mem_support_iff])).2
      show M y.1 = d
      omega
    have hcδ : c ∈ LinearMap.ker δ := LinearMap.mem_ker.2 (Finsupp.ext fun y =>
      (hL c y).symm.trans (hcyc _ ((hmem _).2 ⟨rfl, y.2⟩)))
    refine le_antisymm hle (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
    have : Subsingleton (cyclesModBoundaries δ (Q d) (Q (d + 1))) := Module.finrank_zero_iff.1 h0
    obtain ⟨w, -, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1
      (Subsingleton.elim (Submodule.Quotient.mk ⟨c, hcδ, hcQ⟩ :
        cyclesModBoundaries δ (Q d) (Q (d + 1))) 0)
    refine hne ⟨L w, fun p hp => ?_, fun q hq => ?_⟩
    · obtain ⟨y, -, rfl⟩ := hLon w p hp
      exact (hmem _).2 ⟨rfl, y.2⟩
    · obtain ⟨q, b⟩ := q
      obtain ⟨rfl, hq'⟩ : b = 0 ∧ A q = a := (hmem _).1 hq
      exact (hL w ⟨q, hq'⟩).trans ((DFunLike.congr_fun hw _).trans (hLv c ⟨q, hq'⟩).symm)

/-- **Knots with staircases and one normalised Alexander polynomial have the same hat grid
homology**, in every Maslov and Alexander grading, on all their diagrams and columns. -/
theorem nonempty_gridHomology_equiv_of_isStaircaseOf (h : IsStaircaseOf K D A M)
    (h' : IsStaircaseOf K' D' A' M') {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ)
    (hΔ' : Alexander.IsNormalizedAlexanderPolynomial ↥K'.complement Δ) {n n' : ℕ}
    {E : Diagram n} {E' : Diagram n'} (hE : E.Presents K) (hE' : E'.Presents K') (i : Fin n)
    (j : Fin n') (d s : ℤ) :
    Nonempty (E.gridHomology (ZMod 2) (fun _ => 1) {i} d (fun _ => (s : ℚ)) ≃ₗ[ZMod 2]
      E'.gridHomology (ZMod 2) (fun _ => 1) {j} d (fun _ => (s : ℚ))) := by
  have hc : ∀ k, levelSum M A (· = k) = levelSum M' A' (· = k) := fun k => by
    rw [← coeff_eulerSum, ← coeff_eulerSum,
      (Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K).unique
        h.isNormalizedAlexanderPolynomial_eulerSum hΔ,
      (Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K').unique
        h'.isNormalizedAlexanderPolynomial_eulerSum hΔ']
  obtain ⟨hf, hle, hiff⟩ := finrank_gridHomology_iff h hE i d s
  obtain ⟨hf', hle', hiff'⟩ := finrank_gridHomology_iff h' hE' j d s
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  have := hiff.trans ((hasClass_point_congr h h' hc s d).trans hiff'.symm)
  omega

end FloerLinks.Staircase
