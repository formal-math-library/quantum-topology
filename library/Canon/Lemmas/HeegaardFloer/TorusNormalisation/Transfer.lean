/-
The homology of a model of the grid complex with every variable set to zero.
-/
import Canon.Lemmas.FloerAnalysis.LINK.HatTransfer
import Canon.Lemmas.HeegaardFloer.MaslovNormalisation
import Canon.Lemmas.HeegaardFloer.TorusNormalisation.GridQuotient

/-!
# The homology of a model of the grid complex with every variable zero

Let a free complex over `F₂[U_1, …, U_{k + 1}]` on finitely many graded generators be
quasi-isomorphic as a filtered complex to the grid complex of a grid diagram, the variable `i`
acting as that of the column `u i`, where `u` is injective.  With every variable set to zero its
homology is that of a torus of dimension `k`, lowered by `k`.

## Main results

* `HeegaardFloer.TorusNormalisation.card_bigradedHomology_of_gridModel`: the dimensions.
* `HeegaardFloer.TorusNormalisation.hasTorusHomology_of_card`: the homology of the torus.
-/

noncomputable section

namespace HeegaardFloer.TorusNormalisation

open FloerAnalysis FloerAnalysis.Link MaslovNormalisation MvPolynomial

variable {n k r : ℕ} (G : Grid.Diagram n)

/-- The pieces of the grid complex, the variable `i` acting as that of the column `u i`, are
spanned by monomials. -/
theorem indexedLevel_gridComplex (u : Fin k → Fin n) :
    letI := (MvPolynomial.rename u : MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2]
      MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
    indexedLevel (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
      (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
        (MvPolynomial (Fin k) (ZMod 2))) = monomialPiece G.maslov G.comp G.alexander := by
  funext i
  ext v
  change v ∈ G.alexanderFiltration (ZMod 2) i.2 ∧ v ∈ G.maslovPiece (ZMod 2) i.1 ↔
    ∀ x m, coeff m (v x) ≠ 0 → InPiece G.maslov G.comp G.alexander i x m
  rw [G.mem_alexanderFiltration_iff, G.mem_maslovPiece_iff]
  simp only [← mem_support_iff]
  exact ⟨fun h x m hm => ⟨h.2 x m hm, h.1 x m hm⟩,
    fun h => ⟨fun x m hm => (h x m hm).2, fun x m hm => (h x m hm).1⟩⟩

/-- The operators of the grid complex, the variable `i` acting as that of the column `u i`. -/
theorem levelOp_gridComplex (u : Fin k → Fin n) :
    letI := (MvPolynomial.rename u : MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2]
      MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
    levelOp (Fin k) G.Component (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) =
      monomialOp u := by
  let := (MvPolynomial.rename u : MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2]
    MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
  funext ω
  rcases ω with i | j
  · refine AddMonoidHom.ext fun v => ?_
    change (X i : MvPolynomial (Fin k) (ZMod 2)) • v = _
    rw [← IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) (ZMod 2))
      (X i : MvPolynomial (Fin k) (ZMod 2)) v,
      show algebraMap (MvPolynomial (Fin k) (ZMod 2)) (MvPolynomial (Fin n) (ZMod 2)) (X i) =
        X (u i) from rename_X u i]
    rfl
  · rfl

/-- The pieces of a free complex on bigraded generators are spanned by monomials. -/
theorem indexedLevel_alexanderLevel {ι Γ : Type} [DecidableEq ι] (c : Fin r ≃ ι)
    (comp : Fin k → Fin r) (M : Γ → ℤ) (A : Γ → Fin r → ℚ) :
    indexedLevel (maslovPiece M) (fun s => alexanderLevel comp A fun j => s (c j)) =
      monomialPiece M (fun i => c (comp i)) fun x j => A x (c.symm j) := by
  funext i
  ext v
  change v ∈ alexanderLevel comp A (fun j => i.2 (c j)) ∧ v ∈ maslovPiece M i.1 ↔
    ∀ x m, coeff m (v x) ≠ 0 →
      InPiece M (fun i => c (comp i)) (fun x j => A x (c.symm j)) i x m
  rw [FloerAnalysis.MinusLaws.mem_alexanderLevel_iff, FloerAnalysis.MinusLaws.mem_maslovPiece_iff]
  simp only [← mem_support_iff]
  have key : ∀ x m j, monomialLevel (fun i => c (comp i)) (fun x j => A x (c.symm j)) x m (c j) =
      A x j - ∑ t ∈ Finset.univ.filter (fun t => comp t = j), (m t : ℚ) := fun x m j => by
    simp [monomialLevel]
  refine ⟨fun h x m hm => ⟨h.2 x m hm, fun j => ?_⟩,
    fun h => ⟨fun x m hm j => ?_, fun x m hm => (h x m hm).1⟩⟩
  · obtain ⟨j, rfl⟩ := c.surjective j
    rw [key]
    exact h.1 x m hm j
  · rw [← key]
    exact (h x m hm).2 (c j)

/-- A free complex modulo its variables, at a level above all generators, has the homology of the
entries of constant coefficient. -/
theorem nonempty_quotientHomology_addEquiv_constantCoeff {ι Γ : Type} [DecidableEq ι]
    (comp : Fin k → ι) (M : Γ → ℤ) (A : Γ → ι → ℚ)
    {d : (Γ →₀ MvPolynomial (Fin k) (ZMod 2)) →+ (Γ →₀ MvPolynomial (Fin k) (ZMod 2))}
    {δ₀ : (Γ →₀ ZMod 2) →ₗ[ZMod 2] (Γ →₀ ZMod 2)}
    (h₀ : ∀ x y, constantCoeff (d (Finsupp.single x 1) y) = δ₀ (Finsupp.single x 1) y)
    {g : Fin k → ι → ℚ} (hg : ∀ i, g i = Pi.single (comp i) 1)
    (hX : IsOperatorComplex (degreeShift ι) (levelShift g 0) (monomialPiece M comp A) d
      (monomialOp id)) {s : ι → ℚ} (hs : ∀ x, A x ≤ s) {l : List (Fin k)} (hl : ∀ i, i ∈ l)
    (e : ℤ) :
    Nonempty (quotientHomology (degreeShift ι) (monomialPiece M comp A)
        (modPart (levelShift g 0) (monomialPiece M comp A) (monomialOp id) (l.map Sum.inl)) d
        (e, s) ≃+
      bigradedHomology δ₀ M (fun _ => (0 : Fin 0 → ℚ)) e 0) := by
  classical
  let ρ : (Γ →₀ MvPolynomial (Fin k) (ZMod 2)) →+ (Γ →₀ ZMod 2) :=
    Finsupp.mapRange.addMonoidHom (constantCoeff (R := ZMod 2) (σ := Fin k)).toAddMonoidHom
  have hρapp : ∀ v y, ρ v y = constantCoeff (v y) := fun v y => rfl
  have hleft : ∀ i : ℤ × (ι → ℚ), i.2 = s → ∀ x m,
      (IsLeft M comp A id 0 (l.map Sum.inl) i x m ↔ m = 0 ∧ M x = i.1) := fun i hi x m => by
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      obtain rfl : m = 0 := Finsupp.ext fun t => by
        have h3 := h2 (.inl t) (List.mem_map_of_mem (hl t))
        simpa [IsReached] using h3
      exact ⟨rfl, by simpa using h1⟩
    · rintro ⟨rfl, h1⟩
      refine ⟨⟨by simpa using h1, fun j => ?_⟩, fun ω hω => ?_⟩
      · simpa [monomialLevel, hi] using hs x j
      · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hω
        simp [IsReached]
  let T : ℤ × (ι → ℚ) → AddSubgroup (Γ →₀ ZMod 2) :=
    fun i => (bigradedPiece M (fun _ => (0 : Fin 0 → ℚ)) i.1 0).toAddSubgroup
  have hT : ∀ i : ℤ × (ι → ℚ), i.2 = s →
      (monomialSpan (IsLeft M comp A id 0 (l.map Sum.inl) i)).map ρ = T i := fun i hi => by
    ext v
    constructor
    · rintro ⟨v, hv, rfl⟩ y hy
      have h1 : coeff 0 (v y) ≠ 0 := by
        simpa [hρapp, constantCoeff_eq] using Finsupp.mem_support_iff.1 hy
      exact ⟨((hleft i hi y 0).1 (hv y 0 h1)).2, rfl⟩
    · intro hv
      have hv' : v ∈ bigradedPiece M (fun _ => (0 : Fin 0 → ℚ)) i.1 0 := hv
      refine ⟨Finsupp.mapRange C (map_zero C) v, fun y m hm => ?_, Finsupp.ext fun y => ?_⟩
      · rw [Finsupp.mapRange_apply, coeff_C] at hm
        split_ifs at hm with h0
        · exact (hleft i hi y m).2 ⟨h0.symm, (hv' (Finsupp.mem_support_iff.2 hm)).1⟩
        · exact absurd rfl hm
      · simp [hρapp]
  have hρ : ∀ i : ℤ × (ι → ℚ), i.2 = s →
      ∀ v ∈ monomialSpan (IsLeft M comp A id 0 (l.map Sum.inl) i), ρ v = 0 → v = 0 :=
      fun i hi v hv h => by
    ext y m
    by_contra hne
    obtain ⟨rfl, -⟩ := (hleft i hi y m).1 (hv y m hne)
    exact hne (by simpa [hρapp, constantCoeff_eq] using DFunLike.congr_fun h y)
  have hdrop : ∀ x y, constantCoeff (d (Finsupp.single x 1) y) ≠ 0 → M y = M x - 1 := by
    intro x y hne
    have hx : Finsupp.single x (1 : MvPolynomial (Fin k) (ZMod 2)) ∈
        monomialPiece M comp A ((M x - 1, A x) + degreeShift ι) := fun y' m hm => by
      rw [Finsupp.single_apply] at hm
      split_ifs at hm with hy
      · subst hy
        rw [coeff_one] at hm
        split_ifs at hm with h0
        · subst h0
          exact ⟨by simp, fun j => by simp [monomialLevel]⟩
        · exact absurd rfl hm
      · simp at hm
    have := (hX.d_mem _ _ hx y 0 (by simpa [constantCoeff_eq] using hne)).1
    simpa using this
  have hsingle : ∀ i x m, i.2 = s → IsLeft M comp A id 0 (l.map Sum.inl) (i + degreeShift ι) x m →
      ρ (monomialFilter (IsLeft M comp A id 0 (l.map Sum.inl) i)
        (d (Finsupp.single x (monomial m 1)))) =
          δ₀.toAddMonoidHom (ρ (Finsupp.single x (monomial m 1))) := fun i x m hi hxm => by
    obtain ⟨rfl, hM⟩ := (hleft _ (by simp [hi]) x m).1 hxm
    have hρx : ρ (Finsupp.single x (monomial (0 : Fin k →₀ ℕ) 1)) = Finsupp.single x 1 := by
      simp [ρ]
    rw [hρx]
    ext y
    change constantCoeff (monomialFilter _ _ y) = δ₀ (Finsupp.single x 1) y
    rw [← h₀, constantCoeff_eq, coeff_monomialFilter, hleft i hi]
    rw [show monomial (0 : Fin k →₀ ℕ) (1 : ZMod 2) = 1 from rfl]
    split_ifs with h1
    · rfl
    · by_contra hne
      refine h1 ⟨rfl, ?_⟩
      rw [hdrop x y (Ne.symm hne), hM]
      simp
  obtain ⟨E⟩ := nonempty_quotientHomology_addEquiv_of_monomial (comp := comp) (u := id) hg
    (fun _ => le_rfl) hX (l.map Sum.inl) ρ T s hT hρ hsingle e
  obtain ⟨F⟩ := nonempty_quotient_addEquiv_submodule (k := ZMod 2)
    (S := T (e, s) ⊓ δ₀.toAddMonoidHom.ker)
    (T := (T ((e, s) + degreeShift ι)).map δ₀.toAddMonoidHom)
    (P := bigradedPiece M (fun _ => (0 : Fin 0 → ℚ)) e 0 ⊓ LinearMap.ker δ₀)
    (N := (bigradedPiece M (fun _ => (0 : Fin 0 → ℚ)) (e + 1) 0).map δ₀)
    (fun v => Iff.rfl) (fun v => by simp [T])
  exact ⟨E.trans F⟩

variable {G}

/-- **The homology of a model of the grid complex** with all `k + 1` variables set to zero has the
dimensions of the homology of a torus of dimension `k`. -/
theorem card_bigradedHomology_of_gridModel {u : Fin (k + 1) → Fin n} (hu : Function.Injective u)
    {comp : Fin (k + 1) → Fin r} (c : Fin r ≃ G.Component) (hc : ∀ i, c (comp i) = G.comp (u i))
    {Γ : Type} {M : Γ → ℤ} {A : Γ → Fin r → ℚ}
    {d : (Γ →₀ MvPolynomial (Fin (k + 1)) (ZMod 2)) →ₗ[MvPolynomial (Fin (k + 1)) (ZMod 2)]
      (Γ →₀ MvPolynomial (Fin (k + 1)) (ZMod 2))}
    {δ₀ : (Γ →₀ ZMod 2) →ₗ[ZMod 2] (Γ →₀ ZMod 2)}
    (h₀ : ∀ x y, constantCoeff (d (Finsupp.single x 1) y) = δ₀ (Finsupp.single x 1) y)
    (hY : Grid.IsFilteredComplex (fun i : Fin (k + 1) => Pi.single (G.comp (u i)) (1 : ℚ))
      (maslovPiece M) (fun s => alexanderLevel comp A fun j => s (c j)) d)
    (h : letI := (MvPolynomial.rename u : MvPolynomial (Fin (k + 1)) (ZMod 2) →ₐ[ZMod 2]
        MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
      Grid.FilteredQuasiIsomorphic (fun i : Fin (k + 1) => Pi.single (G.comp (u i)) (1 : ℚ))
        (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
        (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
          (MvPolynomial (Fin (k + 1)) (ZMod 2)))
        ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
          (MvPolynomial (Fin (k + 1)) (ZMod 2)))
        (maslovPiece M) (fun s => alexanderLevel comp A fun j => s (c j)) d) (e : ℤ) :
    Nat.card (bigradedHomology δ₀ M (fun _ => (0 : Fin 0 → ℚ)) e 0) = torusCard k e := by
  classical
  let := (MvPolynomial.rename u : MvPolynomial (Fin (k + 1)) (ZMod 2) →ₐ[ZMod 2]
    MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
    rcases n with _ | _ | m
    · exact (u 0).elim0
    · exact absurd (Subsingleton.elim (α := Fin 1) _ _) (G.O_ne_X 0)
    · exact ⟨m, rfl⟩
  have hG := isFilteredComplex_gridComplex_along G u
  have hA := indexedLevel_gridComplex G u
  have hAop := levelOp_gridComplex G u
  have hB := indexedLevel_alexanderLevel c comp M A
  have hBop : levelOp (Fin (k + 1)) G.Component (Γ →₀ MvPolynomial (Fin (k + 1)) (ZMod 2)) =
      monomialOp id := by
    funext ω
    rcases ω with i | j <;> rfl
  set g : Fin (k + 1) → G.Component → ℚ := fun i => Pi.single (G.comp (u i)) 1 with hgdef
  have hg : ∀ i, g i = Pi.single (c (comp i)) 1 := fun i => by rw [hc]
  have hg0 : ∀ i, 0 ≤ g i := fun i => Pi.single_nonneg.2 zero_le_one
  -- a level that contains everything
  obtain ⟨s₁, hs₁⟩ := hG.exists_level_eq_top
  obtain ⟨s₂, hs₂⟩ := hY.exists_level_eq_top
  have hL : ∀ i : ℤ × (G.Component → ℚ), s₁ ⊔ s₂ ≤ i.2 → ∀ v,
      v ∈ monomialPiece G.maslov G.comp G.alexander i ↔ v ∈ G.maslovPiece (ZMod 2) i.1 :=
    fun i hi v => by
      rw [← hA]
      exact ⟨fun h => h.2, fun h => ⟨(hs₁ i.2 (le_sup_left.trans hi)).ge Submodule.mem_top, h⟩⟩
  have hs : ∀ x j, A x (c.symm j) ≤ (s₁ ⊔ s₂) j := fun x j => by
    have h1 : Finsupp.single x (1 : MvPolynomial (Fin (k + 1)) (ZMod 2)) ∈
        monomialPiece M (fun i => c (comp i)) (fun x j => A x (c.symm j)) (M x, s₁ ⊔ s₂) := by
      rw [← hB]
      exact ⟨(hs₂ (s₁ ⊔ s₂) le_sup_right).ge Submodule.mem_top,
        AddSubgroup.subset_closure ⟨x, 0, by simp, by rw [monomial_zero', C_1]⟩⟩
    simpa [monomialLevel] using (h1 x 0 (by simp)).2 j
  -- the variables in order
  set l := List.finRange (k + 1) with hl
  have hnd : (l.map Sum.inl : List (Fin (k + 1) ⊕ G.Component)).Nodup :=
    (List.nodup_finRange _).map Sum.inl_injective
  have hXA := isOperatorComplex_of_isFilteredComplex hG (ε := 0) fun _ => le_rfl
  have hXB := isOperatorComplex_of_isFilteredComplex hY (ε := 0) fun _ => le_rfl
  rw [hA, hAop] at hXA
  rw [hB, hBop] at hXB
  have hregA : IsRegularList (levelShift g 0) (monomialPiece G.maslov G.comp G.alexander)
      (monomialOp u) (l.map Sum.inl) :=
    isRegularList_monomialOp (fun _ => rfl) (fun _ => le_rfl) hu _ hnd
  have hregB : IsRegularList (levelShift g 0)
      (monomialPiece M (fun i => c (comp i)) fun x j => A x (c.symm j)) (monomialOp id)
      (l.map Sum.inl) :=
    isRegularList_monomialOp (comp := fun i => c (comp i)) hg (fun _ => le_rfl)
      Function.injective_id _ hnd
  have hregA' := hregA
  rw [← hA, ← hAop] at hregA'
  rw [← hB, ← hBop] at hregB
  obtain ⟨E⟩ := nonempty_quotientHomology_addEquiv_of_filteredQuasiIsomorphic hG hY h (ε := 0)
    (fun _ => le_rfl) (l.map Sum.inl) hregA' hregB (e, s₁ ⊔ s₂)
  rw [hA, hAop, hB, hBop] at E
  have hdiff : ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
      (MvPolynomial (Fin (k + 1)) (ZMod 2))).toAddMonoidHom =
        (G.differential (ZMod 2) fun _ => 1).toAddMonoidHom := by
    rw [Grid.Diagram.gridDifferential,
      if_pos (show Grid.IsSignFunction (ZMod 2) (fun _ => (1 : ℤˣ)) from Or.inl rfl)]
    rfl
  rw [hdiff] at E hXA
  obtain ⟨F⟩ := nonempty_quotientHomology_addEquiv_constantCoeff (fun i => c (comp i)) M
    (fun x j => A x (c.symm j)) h₀ hg hXB (s := s₁ ⊔ s₂) hs List.mem_finRange e
  rw [← Nat.card_congr (E.trans F).toEquiv]
  rw [hl, List.finRange_succ] at hregA ⊢
  rw [card_quotientHomology_grid G u hg0 hL hXA 0 _ hregA _ le_rfl, List.length_map,
    List.length_finRange]

/-- The orders of the homology groups for a shifted grading. -/
theorem card_bigradedHomology_of_eq_add {Γ : Type*} {M M' : Γ → ℤ}
    (δ₀ : (Γ →₀ ZMod 2) →ₗ[ZMod 2] (Γ →₀ ZMod 2)) {t : ℤ} (hM : ∀ x, M' x = M x + t) (e : ℤ) :
    Nat.card (bigradedHomology δ₀ M' (fun _ => (0 : Fin 0 → ℚ)) e 0) =
      Nat.card (bigradedHomology δ₀ M (fun _ => (0 : Fin 0 → ℚ)) (e - t) 0) := by
  have h : ∀ e, bigradedPiece M' (fun _ => (0 : Fin 0 → ℚ)) e 0 =
      bigradedPiece M (fun _ => (0 : Fin 0 → ℚ)) (e - t) 0 := fun e => by
    simp only [bigradedPiece, hM, eq_sub_iff_add_eq]
  unfold bigradedHomology
  rw [h, h, add_sub_right_comm]

/-- A complex whose homology has the dimensions of the homology of a torus, up to a shift, has its
homology. -/
theorem hasTorusHomology_of_card {Γ : Type*} {M : Γ → ℤ}
    {δ₀ : (Γ →₀ ZMod 2) →ₗ[ZMod 2] (Γ →₀ ZMod 2)} {t : ℤ}
    (h : ∀ e, Nat.card (bigradedHomology δ₀ M (fun _ => (0 : Fin 0 → ℚ)) e 0) =
      torusCard k (e - t)) :
    HasTorusHomology δ₀ M k (k - t) := by
  have hfin : ∀ e, Finite (bigradedHomology δ₀ M (fun _ => (0 : Fin 0 → ℚ)) e 0) := fun e =>
    Nat.finite_of_card_ne_zero (by
      rw [h, torusCard]
      split_ifs <;> positivity)
  refine ⟨fun m => ?_, fun e he => ?_⟩
  · have h1 := FloerAnalysis.INV.finite_torusHomology_and_finrank_eq k m
    have := h1.1
    have := hfin (m - (k - t))
    refine ⟨LinearEquiv.ofFinrankEq _ _ (h1.2.symm ▸ ?_)⟩
    refine Nat.pow_right_injective le_rfl ?_
    have h2 := Module.natCard_eq_pow_finrank (K := ZMod 2)
      (V := bigradedHomology δ₀ M (fun _ => (0 : Fin 0 → ℚ)) (m - (k - t)) 0)
    rw [h, Nat.card_zmod, torusCard] at h2
    refine h2.symm.trans ?_
    split_ifs with hm
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
    · rw [show (-((m : ℤ) - (k - t) - t)).toNat = k - m by omega, Nat.choose_symm (by omega)]
  · have := hfin e
    refine Finite.card_le_one_iff_subsingleton.1 ?_
    rw [h, torusCard, if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega), pow_zero]

end HeegaardFloer.TorusNormalisation
