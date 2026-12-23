/-
The torsion of the flags of regular cells is the torsion of the cells.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Value
import Canon.Lemmas.Topology.RegularCells.CellBases
import Canon.Lemmas.Torsion.TwistedMatrix

/-!
# The torsion of the flags of regular cells

Regular cells with an integral incidence and transition matrices `u` along the order of the cells
give two complexes: that of the cells, and that of the flags, where the restriction between two
flags is read at their top cells.  The fundamental chains map the first to the second, and the
integral bases of the flags with a given top make this an expansion that is triangular for the
tops.  So the complexes are acyclic together and have the same absolute torsion.

* `Gauge.IsReidemeisterTorsion.acyclic_iff_and_value_eq_of_flags`: the theorem.
* `Gauge.IsReidemeisterTorsion.mem_faces_triangulation`: the faces of the triangulation by flags.
-/

open Topology CategoryTheory Matrix

noncomputable section

namespace Gauge.IsReidemeisterTorsion

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Type} [Fintype C] [DecidableEq C]
  {R : Topology.RegularCells X C} {n r : ℕ} {e : C ≃ Fin n} {ε : C → C → ℤ}

/-- The faces of the triangulation by flags are the flags. -/
theorem mem_faces_triangulation [CompactSpace X] (R : Topology.RegularCells X C) (e : C ≃ Fin n)
    (s : Finset (Fin n)) :
    s ∈ faces (R.triangulation e) ↔ R.IsFlag (s.map e.symm.toEmbedding) :=
  (Set.toFinite _).mem_toFinset

omit [T2Space X] [DecidableEq C] [Fintype C] in
/-- In a numbering that grows with the dimension every cell of a flag lies below its greatest
cell. -/
theorem below_max' (he : ∀ a b, R.dim a < R.dim b → e a < e b) {s : Finset (Fin n)}
    (hs : R.IsFlag (s.map e.symm.toEmbedding)) (h : s.Nonempty) {v : Fin n} (hv : v ∈ s)
    (hne : v ≠ s.max' h) : R.Below (e.symm v) (e.symm (s.max' h)) := by
  refine (hs.2 _ (Finset.mem_map_of_mem _ hv) _ (Finset.mem_map_of_mem _ (s.max'_mem h))
    fun he' => hne (e.symm.injective he')).resolve_right fun hb => ?_
  have := he _ _ hb.dim_lt
  simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at this
  exact not_le.2 this (s.le_max' v hv)

omit [T2Space X] [DecidableEq C] [Fintype C] in
/-- A flag below a cell and the cell form a flag with the cell as greatest vertex. -/
theorem isFlag_insert (he : ∀ a b, R.dim a < R.dim b → e a < e b) {c : C} {q : ℕ}
    {t : Finset (Fin n)} (ht : RegularCells.IsBoundaryFlag R e c q t) :
    e c ∉ t ∧ (∀ v ∈ insert (e c) t, v ≤ e c) ∧
      R.IsFlag ((insert (e c) t).map e.symm.toEmbedding) ∧ (insert (e c) t).card = q + 1 := by
  obtain ⟨h1, h2, h3⟩ := ht
  have hlt : ∀ v ∈ t, v < e c := fun v hv => by simpa using he _ _ (h2 v hv).dim_lt
  have hnot : e c ∉ t := fun h => (hlt _ h).false
  refine ⟨hnot, (Finset.forall_mem_insert _ _ _).2 ⟨le_rfl, fun v hv => (hlt v hv).le⟩,
    ⟨(Finset.insert_nonempty _ _).map, fun a ha b hb hne => ?_⟩,
    by rw [Finset.card_insert_of_notMem hnot, h1]⟩
  obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
  simp only [Equiv.coe_toEmbedding] at hne ⊢
  rcases Finset.mem_insert.1 ha' with rfl | ha''
  · rcases Finset.mem_insert.1 hb' with rfl | hb''
    · exact absurd rfl hne
    · exact Or.inr (by simpa using h2 b hb'')
  · rcases Finset.mem_insert.1 hb' with rfl | hb''
    · exact Or.inl (by simpa using h2 a ha'')
    · exact h3 a ha'' b hb'' fun h => hne (congrArg _ h)

/-- **The torsion of the flags is the torsion of the cells.** -/
theorem acyclic_iff_and_value_eq_of_flags (hε : R.IsIncidence ε)
    (he : ∀ a b, R.dim a < R.dim b → e a < e b) (u : C → C → Matrix (Fin r) (Fin r) ℝ)
    (hu : ∀ c, u c c = 1) (hcoc : ∀ a b c, R.Below a b → R.Below b c → u b c * u a b = u a c)
    (F : Finset (Finset (Fin n))) (hF : ∀ s, s ∈ F ↔ R.IsFlag (s.map e.symm.toEmbedding))
    (g : Finset (Fin n) → Finset (Fin n) → Matrix (Fin r) (Fin r) ℝ)
    (hg : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → ∀ hs hs',
      g s s' = u (e.symm (s.max' hs)) (e.symm (s'.max' hs')))
    (D : ∀ q, Matrix ({c // R.dim c = q} × Fin r) ({c // R.dim c = q + 1} × Fin r) ℝ)
    (hD : ∀ q a i c j, D q (a, i) (c, j) = ε a.1 c.1 * u a.1 c.1 j i)
    (hDD : ∀ q, D q * D (q + 1) = 0) {K : ℕ → ℕ}
    (e₁ : ∀ q, {c // R.dim c = q} × Fin r ≃ Fin (K q)) :
    ((∀ q, (laplacian F g q).det ≠ 0) ↔ (Torsion.matrixComplex D hDD).Acyclic) ∧
      ((Torsion.matrixComplex D hDD).Acyclic → value (k := 0) F g 0 =
        |Torsion.acyclicTorsion (Torsion.matrixComplex D hDD)
          (Torsion.matrixBasis D hDD e₁)|⁻¹) := by
  classical
  let L : Fin n → Fin n → Matrix (Fin r) (Fin r) ℝ := fun a b => u (e.symm a) (e.symm b)
  have hne : ∀ {q} (x : Face F q), x.1.Nonempty := fun {q} x =>
    Finset.card_pos.1 (by rw [x.2.2]; exact Nat.succ_pos q)
  let top : ∀ q, Face F q → Fin n := fun q x => x.1.max' (hne x)
  have htop : ∀ {q} (x : Face F q) (a : Fin n), a ∈ x.1 → (∀ v ∈ x.1, v ≤ a) → top q x = a :=
    fun x a ha hle => le_antisymm (Finset.max'_le _ _ _ hle) (Finset.le_max' _ _ ha)
  -- the flags with a given top
  let Φ : ∀ q, (Σ c, {t // RegularCells.IsBoundaryFlag R e c q t}) ≃ Face F q := fun q =>
    Equiv.ofBijective (fun x => (⟨insert (e x.1) x.2.1,
        (hF _).2 (isFlag_insert he x.2.2).2.2.1, (isFlag_insert he x.2.2).2.2.2⟩ : Face F q))
      ⟨fun x y h => by
        obtain ⟨c, t, ht⟩ := x
        obtain ⟨c', t', ht'⟩ := y
        have h' : insert (e c) t = insert (e c') t' := congrArg Subtype.val h
        obtain ⟨h1, h2, -⟩ := isFlag_insert he ht
        obtain ⟨h1', h2', -⟩ := isFlag_insert he ht'
        obtain rfl : c = c' := e.injective <| le_antisymm
          (h2' _ (h' ▸ Finset.mem_insert_self _ _)) (h2 _ (h'.symm ▸ Finset.mem_insert_self _ _))
        obtain rfl : t = t' := by
          rw [← Finset.erase_insert h1, h', Finset.erase_insert h1']
        rfl,
      fun x => by
        have hm := x.1.max'_mem (hne x)
        have hfl := (hF _).1 x.2.1
        refine ⟨⟨e.symm (top q x), ⟨x.1.erase (top q x), ?_, fun v hv => ?_, fun a ha b hb h =>
          hfl.2 _ (Finset.mem_map_of_mem _ (Finset.mem_of_mem_erase ha)) _
            (Finset.mem_map_of_mem _ (Finset.mem_of_mem_erase hb))
            fun h' => h (e.symm.injective h')⟩⟩, Subtype.ext ?_⟩
        · rw [Finset.card_erase_of_mem hm, x.2.2]
          rfl
        · exact below_max' he hfl _ (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
        · show insert (e (e.symm (top q x))) (x.1.erase (top q x)) = x.1
          rw [e.apply_symm_apply]
          exact Finset.insert_erase hm⟩
  have hΦ : ∀ q c t, (Φ q ⟨c, t⟩).1 = insert (e c) t.1 := fun _ _ _ => rfl
  have hΦtop : ∀ q c t, top q (Φ q ⟨c, t⟩) = e c := fun q c t =>
    htop _ _ (Finset.mem_insert_self _ _) (isFlag_insert he t.2).2.1
  choose σ s hσ0 hsupp hbasis using fun c => RegularCells.exists_cellBasis hε he c
  choose b hb using hbasis
  let τ : ℕ → Type := fun q => Σ c, Fin (σ c q)
  have : IsEmpty (τ 0) := ⟨fun x => (finCongr (hσ0 x.1) x.2).elim0⟩
  let cells : ∀ q, {c // R.dim c = q} ≃ Σ c, {_u : Unit // R.dim c = q} := fun q =>
    ⟨fun c => ⟨c.1, (), c.2⟩, fun x => ⟨x.1, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  let eqc : ∀ c q, ({_u : Unit // R.dim c = q} ⊕ (Fin (σ c (q + 1)) ⊕ Fin (σ c q))) ≃
      {t // RegularCells.IsBoundaryFlag R e c q t} := fun c q =>
    (b c q).indexEquiv (Pi.basisFun ℤ _)
  let E : ∀ q, {c // R.dim c = q} ⊕ (τ (q + 1) ⊕ τ q) ≃ Face F q := fun q =>
    ((((cells q).sumCongr (Equiv.sigmaSumDistrib _ _).symm).trans
      (Equiv.sigmaSumDistrib _ _).symm).trans (Equiv.sigmaCongrRight fun c => eqc c q)).trans (Φ q)
  have hE1 : ∀ q c, E q (Sum.inl c) = Φ q ⟨c.1, eqc c.1 q (Sum.inl ⟨(), c.2⟩)⟩ := fun _ _ => rfl
  have hE2 : ∀ q (a : τ (q + 1)),
      E q (Sum.inr (Sum.inl a)) = Φ q ⟨a.1, eqc a.1 q (Sum.inr (Sum.inl a.2))⟩ := fun _ _ => rfl
  have hE3 : ∀ q (a : τ q),
      E q (Sum.inr (Sum.inr a)) = Φ q ⟨a.1, eqc a.1 q (Sum.inr (Sum.inr a.2))⟩ := fun _ _ => rfl
  -- the boundary of flags, the fundamental chains and the chosen chains
  let D' : ∀ q, Matrix (Face F q) (Face F (q + 1)) ℤ := fun q => RegularCells.flagMatrix
    (fun s => s ∈ F ∧ s.card = q + 1) (fun s => s ∈ F ∧ s.card = q + 1 + 1)
  let P : ∀ q, Matrix (Face F q) {c // R.dim c = q} ℤ := fun q =>
    Matrix.of fun x c => R.fundamentalChain e ε q c.1 x.1
  let S : ∀ q, Matrix (Face F q) (τ q) ℤ := fun q =>
    Matrix.of fun x a => RegularCells.cone (e a.1) (s a.1 q a.2) x.1
  have hD' : ∀ q (z : Finset (Fin n) → ℤ), (∀ t, z t ≠ 0 → t ∈ F ∧ t.card = q + 1 + 1) →
      ∀ x : Face F q, ∑ y : Face F (q + 1), D' q x y * z y.1 = RegularCells.flagBoundary z x.1 :=
    fun q z hz x => RegularCells.sum_flagMatrix_mul z hz x
  have hcone : ∀ c q a t, RegularCells.cone (e c) (s c q a) t ≠ 0 →
      (t ∈ F ∧ t.card = q + 1) ∧ e c ∈ t ∧ ∀ v ∈ t, v ≤ e c := by
    intro c q a t h
    rw [RegularCells.cone] at h
    split_ifs at h with ht
    · obtain ⟨-, -, h3, h4⟩ := isFlag_insert he (hsupp c q a _ h)
      rw [Finset.insert_erase ht.1] at h3 h4
      exact ⟨⟨(hF _).2 h3, h4⟩, ht⟩
    · exact absurd rfl h
  have hfund : ∀ c q t, R.fundamentalChain e ε q c t ≠ 0 →
      (t ∈ F ∧ t.card = q + 1) ∧ e c ∈ t ∧ ∀ v ∈ t, v ≤ e c := by
    intro c q t h
    obtain ⟨-, h1, h2, h3, h4, -⟩ := RegularCells.of_fundamentalChain_ne_zero hε he q c t h
    exact ⟨⟨(hF _).2 h4, h3⟩, h1, h2⟩
  have hDS : ∀ q (x : Face F q) (a : τ (q + 1)), (D' q * S (q + 1)) x a =
      RegularCells.flagBoundary (RegularCells.cone (e a.1) (s a.1 (q + 1) a.2)) x.1 :=
    fun q x a => hD' q _ (fun t ht => (hcone _ _ _ t ht).1) x
  have hP : ∀ q, D' q * P (q + 1) =
      P q * Matrix.of fun (a : {c // R.dim c = q}) (c : {c // R.dim c = q + 1}) => ε a.1 c.1 := by
    intro q
    ext x c
    refine ((hD' q _ (fun t ht => (hfund _ _ t ht).1) x).trans
      (RegularCells.flagBoundary_fundamentalChain hε he q c.1 x.1 x.2.2)).trans ?_
    rw [Matrix.mul_apply]
    simp only [P, Matrix.of_apply, mul_comm (R.fundamentalChain e ε q _ x.1)]
    rw [← Finset.sum_subtype (Finset.univ.filter fun f => R.dim f = q) (by simp)
      fun f => ε f c.1 * R.fundamentalChain e ε q f x.1]
    refine (Finset.sum_filter_of_ne fun f _ hf => ?_).symm
    exact (RegularCells.of_fundamentalChain_ne_zero hε he q f x.1 (right_ne_zero_of_mul hf)).1
  -- the cocycle of the tops
  have hcocL : ∀ (s₁ s₂ s₃ : Finset (Fin n)) (_ : s₁ ∈ F) (h₂ : s₂ ∈ F) (h₃ : s₃ ∈ F)
      (_ : s₁ ⊆ s₂) (_ : s₂ ⊆ s₃) (n₁ n₂ n₃),
      L (s₂.max' n₂) (s₃.max' n₃) * L (s₁.max' n₁) (s₂.max' n₂) =
        L (s₁.max' n₁) (s₃.max' n₃) := by
    intro s₁ s₂ s₃ _ h₂ h₃ h12 h23 n₁ n₂ n₃
    by_cases h : s₁.max' n₁ = s₂.max' n₂
    · rw [h]
      simp [L, hu]
    by_cases h' : s₂.max' n₂ = s₃.max' n₃
    · rw [h']
      simp [L, hu]
    exact hcoc _ _ _ (below_max' he ((hF _).1 h₂) n₂ (h12 (s₁.max'_mem n₁)) h)
      (below_max' he ((hF _).1 h₃) n₃ (h23 (s₂.max'_mem n₂)) h')
  have hgd : ∀ q, coboundary F g (q + 2) (q + 1) * coboundary F g (q + 1) q = 0 :=
    coboundary_mul_coboundary F g
      (fun t ht t' h h0 => (hF _).2 (((hF _).1 ht).mono (Finset.map_subset_map.2 h) h0.map))
      fun s₁ h₁ s₂ h₂ s₃ h₃ h12 h23 => by
        have n₁ := Finset.map_nonempty.1 ((hF _).1 h₁).1
        rw [hg _ h₂ _ h₃ h23 (n₁.mono h12) ((n₁.mono h12).mono h23),
            hg _ h₁ _ h₂ h12 n₁ (n₁.mono h12),
          hg _ h₁ _ h₃ (h12.trans h23) n₁ ((n₁.mono h12).mono h23)]
        exact hcocL _ _ _ h₁ h₂ h₃ h12 h23 n₁ _ _
  have htw : ∀ q, Torsion.twist L (top q) (top (q + 1)) (D' q) =
      (coboundary F g (q + 1) q)ᵀ := by
    intro q
    ext ⟨x, i⟩ ⟨y, j⟩
    show ((∑ v ∈ y.1, if x.1 = y.1.erase v then RegularCells.flagSign y.1 v else 0 : ℤ) : ℝ) *
      L _ _ j i = _
    rw [Int.cast_sum, Finset.sum_mul, Matrix.transpose_apply, coboundary]
    refine Finset.sum_congr rfl fun v hv => ?_
    split_ifs with h
    · rw [hg _ x.2.1 _ y.2.1 (h ▸ Finset.erase_subset _ _) (hne x) (hne y)]
      simp [RegularCells.flagSign, L, top]
    · simp
  -- the expansion
  let p : ∀ q, {c // R.dim c = q} → Fin n := fun q c => e c.1
  let Dz : ∀ q, Matrix {c // R.dim c = q} {c // R.dim c = q + 1} ℤ := fun q =>
    Matrix.of fun a c => ε a.1 c.1
  have hDtw : D = fun q => Torsion.twist L (p q) (p (q + 1)) (Dz q) := by
    funext q
    ext ⟨a, i⟩ ⟨c, j⟩
    simp [hD, Torsion.twist, L, p, Dz]
  subst hDtw
  have hblock : ∀ q l, (((fromCols (P q) (fromCols (D' q * S (q + 1)) (S q))).submatrix id
      (E q).symm).toSquareBlock (top q) l).det.natAbs = 1 := by
    intro q l
    obtain ⟨c, rfl⟩ := e.surjective l
    let Φc : {t // RegularCells.IsBoundaryFlag R e c q t} ≃ {x // top q x = e c} :=
      Equiv.ofBijective (fun t => ⟨Φ q ⟨c, t⟩, hΦtop q c t⟩)
        ⟨fun t t' h => eq_of_heq (Sigma.mk.inj ((Φ q).injective (congrArg Subtype.val h))).2,
          fun x => by
            obtain ⟨⟨c', t⟩, ht⟩ := (Φ q).surjective x.1
            obtain rfl : c' = c := e.injective (by rw [← hΦtop q c' t, ht, x.2])
            exact ⟨t, Subtype.ext ht⟩⟩
    rw [← Matrix.det_submatrix_equiv_self Φc, ← Int.isUnit_iff_natAbs_eq]
    have hmat : (((fromCols (P q) (fromCols (D' q * S (q + 1)) (S q))).submatrix id
        (E q).symm).toSquareBlock (top q) (e c)).submatrix Φc Φc =
        (Pi.basisFun ℤ _).toMatrix ((b c q).reindex (eqc c q)) := by
      ext t t'
      obtain ⟨j, rfl⟩ := (eqc c q).surjective t'
      rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr, Module.Basis.reindex_apply,
        Equiv.symm_apply_apply, hb c q]
      show fromCols (P q) (fromCols (D' q * S (q + 1)) (S q)) (Φ q ⟨c, t⟩)
        ((E q).symm (Φ q ⟨c, eqc c q j⟩)) = _
      have herase : (insert (e c) t.1).erase (e c) = t.1 :=
        Finset.erase_insert (isFlag_insert he t.2).1
      have hcone' : ∀ φ, RegularCells.cone (e c) φ (insert (e c) t.1) = φ t.1 := fun φ => by
        rw [RegularCells.cone, if_pos ⟨Finset.mem_insert_self _ _, (isFlag_insert he t.2).2.1⟩,
          herase]
      rcases j with u | a | a
      · rw [show (E q).symm _ = Sum.inl ⟨c, u.2⟩ from (E q).symm_apply_eq.2 (hE1 q ⟨c, u.2⟩).symm]
        rfl
      · rw [show (E q).symm _ = Sum.inr (Sum.inl ⟨c, a⟩) from
          (E q).symm_apply_eq.2 (hE2 q ⟨c, a⟩).symm]
        simp only [fromCols_apply_inr, fromCols_apply_inl, hDS, hΦ, Sum.elim_inr, Sum.elim_inl]
        rw [RegularCells.flagBoundary_cone _ _ (fun w hw v hv => ?_) (Finset.mem_insert_self _ _)
          (isFlag_insert he t.2).2.1, herase]
        simpa using he _ _ ((hsupp c _ a w hw).2.1 v hv).dim_lt
      · rw [show (E q).symm _ = Sum.inr (Sum.inr ⟨c, a⟩) from
          (E q).symm_apply_eq.2 (hE3 q ⟨c, a⟩).symm]
        exact hcone' _
    rw [hmat]
    have := (Pi.basisFun ℤ _).invertibleToMatrix ((b c q).reindex (eqc c q))
    exact Matrix.isUnit_det_of_invertible _
  have hsuppA : ∀ q y x, (fromCols (P q) (fromCols (D' q * S (q + 1)) (S q))) y
      ((E q).symm x) ≠ 0 → top q y ≤ top q x := by
    intro q y x h
    obtain ⟨j, rfl⟩ := (E q).surjective x
    rw [Equiv.symm_apply_apply] at h
    rcases j with c | a | a
    · rw [hE1, hΦtop]
      exact ((htop y _ (hfund _ _ _ h).2.1 (hfund _ _ _ h).2.2)).le
    · rw [hE2, hΦtop]
      simp only [fromCols_apply_inr, fromCols_apply_inl, hDS] at h
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      split_ifs at hv with hvy
      · exact absurd rfl hv
      · exact Finset.max'_le _ _ _ fun w hw =>
          (hcone _ _ _ _ (right_ne_zero_of_mul hv)).2.2 w (Finset.mem_insert_of_mem hw)
    · rw [hE3, hΦtop]
      exact ((htop y _ (hcone _ _ _ _ h).2.1 (hcone _ _ _ _ h).2.2)).le
  have hM' : ∀ q, Torsion.twist L (top q) (top (q + 1)) (D' q) *
      Torsion.twist L (top (q + 1)) (top (q + 1 + 1)) (D' (q + 1)) = 0 := fun q => by
    rw [htw, htw, ← Matrix.transpose_mul, hgd q, Matrix.transpose_zero]
  let e' : ∀ q, Face F q × Fin r ≃ Fin (Fintype.card (Face F q × Fin r)) := fun q =>
    Fintype.equivFin _
  have hb' : ∀ q, n < q → Fintype.card (Face F q × Fin r) = 0 := fun q hq => by
    have := isEmpty_face_of_le F hq.le
    exact Fintype.card_eq_zero
  obtain ⟨h1, h2⟩ := Torsion.abs_acyclicTorsion_twist_eq L (fun a => hu _) p top Dz D' P hP
    (fun q x y z _ hz => by
      rw [htop y _ (hfund _ _ _ hz).2.1 (hfund _ _ _ hz).2.2]
      simp [L, p, hu])
    (fun q x y z hy _ => by
      rw [htop x _ (hfund _ _ _ hy).2.1 (hfund _ _ _ hy).2.2]
      simp [L, p, hu])
    S E (fun q c => by rw [hE1, hΦtop])
    (fun q x a h => by rw [hE3, hΦtop, htop x _ (hcone _ _ _ _ h).2.1 (hcone _ _ _ _ h).2.2])
    (fun q a => by rw [hE2, hE3, hΦtop, hΦtop]) hsuppA hblock hDD hM' e₁ e' n hb'
  have hcongr : ∀ (M₁ M₂ : ∀ q, Matrix (Face F q × Fin r) (Face F (q + 1) × Fin r) ℝ), M₁ = M₂ →
      ∀ h₁ h₂, ((Torsion.matrixComplex M₁ h₁).Acyclic ↔ (Torsion.matrixComplex M₂ h₂).Acyclic) ∧
        |Torsion.acyclicTorsion (Torsion.matrixComplex M₁ h₁) (Torsion.matrixBasis M₁ h₁ e')| =
          |Torsion.acyclicTorsion (Torsion.matrixComplex M₂ h₂)
            (Torsion.matrixBasis M₂ h₂ e')| := by
    rintro _ _ rfl _ _
    exact ⟨Iff.rfl, rfl⟩
  obtain ⟨h3, h4⟩ := hcongr _ (fun q => (coboundary F g (q + 1) q)ᵀ) (funext htw) hM'
    fun q => by rw [← Matrix.transpose_mul, hgd q, Matrix.transpose_zero]
  refine ⟨(acyclic_chainComplex_iff F g hgd).symm.trans (h3.symm.trans h1), fun hac => ?_⟩
  rw [value_eq_inv_abs_acyclicTorsion F g hgd
    ((acyclic_chainComplex_iff F g hgd).1 (h3.1 (h1.2 hac))) e', ← h2 hac, h4]
  rfl

end Gauge.IsReidemeisterTorsion
