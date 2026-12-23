import Canon.Lemmas.GeometricCanonicalBasis.FlagIrreducible
import Canon.Lemmas.GeometricCanonicalBasis.FlagMorphisms

/-!
# The order of the charts of the variety of representations with a stable subspace

A flag of type `l : Fin 2 → I → ℕ` is a graded subspace. Its charts belong to the ways to choose
which coordinates carry the second block at each vertex; `placeSum` is the sum of their places. At a
point of a chart where one of the coordinates of the flag that could lower this sum does not vanish,
the flag also lies in a chart with a smaller sum. Where all of them vanish, it lies in no other
chart whose sum is smaller or equal. So the charts can be added one after the other, and each of
them meets the union of the earlier ones in the complement of a coordinate subspace.

## Main results

* `exists_chart_induction`: the principle of induction for open subsets that follows.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section Matrices

variable {m n : ℕ} {μ : Fin m → ℕ} {R : Type*} [CommRing R]

/-- The sum of the places at which the numbering `σ` puts the vectors of the blocks from the second
one on. -/
def placeSum (σ : (Σ r : Fin m, Fin (μ r)) ≃ Fin n) : ℕ :=
  ∑ j : {j : Σ r : Fin m, Fin (μ r) // 1 ≤ level j}, (σ j : ℕ)

/-- Let the entries of a block unipotent matrix at pairs of vectors whose places are increasing be
in the maximal ideal. If the flag of the matrix lies in the chart of another numbering, then this
one has a larger sum of places, or it puts the vectors at the same places. -/
theorem placeSum_le_of_isUnit [IsLocalRing R] {σ σ' : (Σ r : Fin m, Fin (μ r)) ≃ Fin n}
    {u : Matrix (Σ r : Fin m, Fin (μ r)) (Σ r : Fin m, Fin (μ r)) R} (hu : IsBlockUnipotent level u)
    (h : ∀ p q, level p < level q → σ p < σ q → ¬ IsUnit (u p q))
    (h' : IsUnit (stepMinor (chartVector σ u) σ' 1).det) : placeSum σ ≤ placeSum σ' ∧
      (placeSum σ' = placeSum σ →
        ∃ π : Equiv.Perm {j : Σ r : Fin m, Fin (μ r) // 1 ≤ level j}, ∀ j, σ' (π j) = σ j) := by
  have h₁ := h'.map (IsLocalRing.residue R)
  rw [RingHom.map_det, Matrix.det_apply] at h₁
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁.ne_zero
  have key (j : {j : Σ r : Fin m, Fin (μ r) // 1 ≤ level j}) : σ j ≤ σ' (π j) := by
    have h₂ : IsLocalRing.residue R (u (σ.symm (σ' (π j))) j) ≠ 0 := by
      refine fun h₀ => hπ ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h₀, smul_zero]
    have h₃ : IsUnit (u (σ.symm (σ' (π j))) j) := by
      by_contra h₀
      exact h₂ ((IsLocalRing.residue_eq_zero_iff _).2 h₀)
    by_cases hl : level (σ.symm (σ' (π j))) < level j.1
    · refine not_lt.1 fun hlt => h _ _ hl ?_ h₃
      simpa using hlt
    · rw [hu _ _ hl, Matrix.one_apply] at h₃
      have : σ.symm (σ' (π j)) = j := by
        by_contra h₀
        rw [if_neg h₀] at h₃
        exact not_isUnit_zero h₃
      rw [← this, Equiv.apply_symm_apply]
  have hsum : placeSum σ' = ∑ j, (σ' (π j) : ℕ) := (Equiv.sum_comp π fun j => (σ' j : ℕ)).symm
  refine ⟨?_, fun he => ⟨π, fun j => ?_⟩⟩
  · rw [hsum]
    exact Finset.sum_le_sum fun j _ => key j
  · rw [hsum] at he
    exact Fin.ext ((Finset.sum_eq_sum_iff_of_le fun j _ => Fin.le_def.1 (key j)).1 he.symm j
      (Finset.mem_univ j)).symm

/-- The minor of a permuted numbering. -/
theorem isUnit_det_stepMinor_iff {σ σ' : (Σ r : Fin m, Fin (μ r)) ≃ Fin n}
    (b : (Σ r : Fin m, Fin (μ r)) → Fin n → R) {r : ℕ}
    (π : Equiv.Perm {j : Σ r : Fin m, Fin (μ r) // r ≤ level j}) (h : ∀ j, σ' (π j) = σ j) :
    IsUnit (stepMinor b σ r).det ↔ IsUnit (stepMinor b σ' r).det := by
  have : stepMinor b σ r = (stepMinor b σ' r).submatrix π (Equiv.refl _) := by
    ext i j
    simp [stepMinor, h]
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_iff_isUnit_det, this,
    Matrix.isUnit_submatrix_equiv]

variable {l : Fin 2 → ℕ}

/-- If the entry of a block unipotent matrix with two blocks at a pair of vectors is invertible,
then the flag of the matrix also lies in the chart where the places of the two vectors are
exchanged. -/
theorem isUnit_det_stepMinor_swap {σ : (Σ r : Fin 2, Fin (l r)) ≃ Fin n}
    {u : Matrix (Σ r : Fin 2, Fin (l r)) (Σ r : Fin 2, Fin (l r)) R} (hu : IsBlockUnipotent level u)
    {p q : Σ r : Fin 2, Fin (l r)} (hpq : level p < level q) (h : IsUnit (u p q)) (r : ℕ) :
    IsUnit (stepMinor (chartVector σ u) ((Equiv.swap p q).trans σ) r).det := by
  have hS (i j : Σ r : Fin 2, Fin (l r)) (hi : 1 ≤ level i) :
      u i j = (1 : Matrix _ _ R) i j := hu i j (by have := j.1.2; unfold level at *; omega)
  have hp : ¬ 1 ≤ level p := by have := q.1.2; unfold level at *; omega
  have hq : 1 ≤ level q := by omega
  obtain _ | _ | r := r
  · have : stepMinor (chartVector σ u) ((Equiv.swap p q).trans σ) 0 = u.submatrix
        ((Equiv.subtypeUnivEquiv fun _ => Nat.zero_le _).trans (Equiv.swap p q))
        (Equiv.subtypeUnivEquiv fun _ => Nat.zero_le _) := by
      ext i j
      simp [stepMinor, chartVector]
    rw [← Matrix.isUnit_iff_isUnit_det, this, Matrix.isUnit_submatrix_equiv,
      Matrix.isUnit_iff_isUnit_det]
    exact hu.isUnit_det
  · have : (stepMinor (chartVector σ u) ((Equiv.swap p q).trans σ) 1).transpose =
        (1 : Matrix {j : Σ r : Fin 2, Fin (l r) // 1 ≤ level j} _ R).updateCol ⟨q, hq⟩
          fun j => u p j := by
      ext j i
      rw [Matrix.updateCol_apply, Matrix.transpose_apply]
      simp only [stepMinor, chartVector, Matrix.of_apply, Equiv.trans_apply,
        Equiv.symm_apply_apply]
      split_ifs with hi
      · rw [hi, Equiv.swap_apply_right]
      · have h₁ : i.1 ≠ p := fun h => hp (h ▸ i.2)
        have h₂ : i.1 ≠ q := fun h => hi (Subtype.ext h)
        rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, hS _ _ i.2, Matrix.one_apply, Matrix.one_apply]
        simp only [Subtype.ext_iff, eq_comm]
    rw [← Matrix.det_transpose, this, ← Matrix.cramer_apply, Matrix.cramer_one]
    exact h
  · have : IsEmpty {j : Σ r : Fin 2, Fin (l r) // r + 1 + 1 ≤ level j} :=
      ⟨fun j => by have := j.2; have := j.1.1.2; unfold level at *; omega⟩
    simp

/-- If a vector of the first block exchanges its place with a vector of the second block that has a
larger place, then the sum of the places becomes smaller. -/
theorem placeSum_swap_lt {σ : (Σ r : Fin 2, Fin (l r)) ≃ Fin n} {p q : Σ r : Fin 2, Fin (l r)}
    (hpq : level p < level q) (h : σ p < σ q) :
    placeSum ((Equiv.swap p q).trans σ) < placeSum σ := by
  have hp : ¬ 1 ≤ level p := by have := q.1.2; unfold level at *; omega
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨⟨q, by omega⟩, Finset.mem_univ _, ?_⟩
  · by_cases hj : j.1 = q
    · rw [Equiv.trans_apply, hj, Equiv.swap_apply_right]
      exact h.le
    · have h₁ : j.1 ≠ p := fun h => hp (h ▸ j.2)
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h₁ hj]
  · rw [Equiv.trans_apply, Equiv.swap_apply_right]
    exact h

end Matrices

section Chart

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ} {l : Fin 2 → I → ℕ}
  {T : Scheme.{u}} {σ σ' : ∀ i, (Σ r, Fin (l r i)) ≃ Fin (d i)} {c : ChartIndex out inn l → Γ(T, ⊤)}
  {x : T ⟶ repSpace out inn k d} {V : ∀ i, BundleFlag (d i) (fun r => l r i) T}

/-- A flag in the chart of `σ` lies in the chart of `σ'` if certain minors are invertible. -/
theorem IsChartPoint.inChart_iff (h : IsChartPoint σ c x V) (s : T) (i : I)
    (τ : (Σ r, Fin (l r i)) ≃ Fin (d i)) : (V i).InChart τ s ↔ ∀ r, IsUnit (stepMinor
      (chartVector (σ i) ((flagMatrix c i).map (T.presheaf.germ ⊤ s trivial))) τ r).det := by
  obtain ⟨b, hb⟩ := ((isBlockUnipotent_flagMatrix c i).map
    (T.presheaf.germ ⊤ s trivial).hom).exists_basis (σ i)
  have := (V i).inChart_iff (σ := τ) b fun r => by rw [h.sub i s r, hb]
  rwa [hb] at this

/-- The chart of a numbering with two blocks depends only on the places of the second block. -/
theorem BundleFlag.inChart_iff_of_perm {n : ℕ} {l : Fin 2 → ℕ} (V : BundleFlag n l T)
    {τ τ' : (Σ r, Fin (l r)) ≃ Fin n}
    (h : ∃ π : Equiv.Perm {j : Σ r, Fin (l r) // 1 ≤ level j}, ∀ j, τ' (π j) = τ j) (s : T) :
    V.InChart τ s ↔ V.InChart τ' s := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨b, hb⟩ := V.exists_basis_stalk s
  rw [V.inChart_iff b hb, V.inChart_iff b hb]
  refine forall_congr' fun r => ?_
  obtain _ | _ | r := r
  · refine isUnit_det_stepMinor_iff b ((Equiv.subtypeUnivEquiv fun _ => Nat.zero_le _).trans
      ((τ.trans τ'.symm).trans (Equiv.subtypeUnivEquiv fun _ => Nat.zero_le _).symm)) fun j => ?_
    simp
  · exact isUnit_det_stepMinor_iff b π hπ
  · have : IsEmpty {j : Σ r : Fin 2, Fin (l r) // r + 1 + 1 ≤ level j} :=
      ⟨fun j => by have := j.2; have := j.1.1.2; unfold level at *; omega⟩
    simp

/-- At a point where the coordinates for pairs of vectors with increasing places vanish, a flag lies
in another chart only if the sum of the places is larger or the two charts agree. -/
theorem IsChartPoint.placeSum_le (h : IsChartPoint σ c x V) {s : T}
    (hc : ∀ i p q (hpq : level p < level q), σ i p < σ i q →
      s ∉ T.basicOpen (c (.inl ⟨i, (p, q), hpq⟩))) (i : I) (hV : (V i).InChart (σ' i) s) :
    placeSum (σ i) ≤ placeSum (σ' i) ∧ (placeSum (σ' i) = placeSum (σ i) →
      ∃ π : Equiv.Perm {j : Σ r, Fin (l r i) // 1 ≤ level j}, ∀ j, σ' i (π j) = σ i j) := by
  refine placeSum_le_of_isUnit ((isBlockUnipotent_flagMatrix c i).map
    (T.presheaf.germ ⊤ s trivial).hom) (fun p q hpq hσ hu => hc i p q hpq hσ ?_)
    ((h.inChart_iff s i _).1 hV 1)
  rw [Scheme.mem_basicOpen_top]
  simpa [flagMatrix, hpq] using hu

/-- At a point where one of the coordinates for pairs of vectors with increasing places does not
vanish, the flag also lies in a chart where the sum of the places is smaller. -/
theorem IsChartPoint.exists_inChart (h : IsChartPoint σ c x V) {s : T} {i : I}
    {p q : Σ r, Fin (l r i)} (hpq : level p < level q)
    (hc : s ∈ T.basicOpen (c (.inl ⟨i, (p, q), hpq⟩))) :
    (V i).InChart ((Equiv.swap p q).trans (σ i)) s := by
  refine (h.inChart_iff s i _).2 fun r => isUnit_det_stepMinor_swap
    ((isBlockUnipotent_flagMatrix c i).map (T.presheaf.germ ⊤ s trivial).hom) hpq ?_ r
  rw [Scheme.mem_basicOpen_top] at hc
  simpa [flagMatrix, hpq] using hc

end Chart

section Range

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {m : ℕ} {d : I → ℕ}
  {ν : Fin m → I → ℕ} {σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)}
  {φ : 𝔸(ChartIndex out inn ν; Spec (.of k)) ⟶ flagScheme out inn k d ν}

/-- The image of a chart consists of the points where the flag lies in the chart. -/
theorem IsChartPoint.mem_range_iff
    (h : IsChartPoint σ (AffineSpace.coord _) (φ ≫ flagMap out inn k d ν) (flagPoint φ))
    (hk : φ ≫ flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k)) =
      (𝔸(ChartIndex out inn ν; Spec (.of k)) ↘ Spec (.of k))) (x : flagScheme out inn k d ν) :
    x ∈ Set.range φ ↔ ∀ i, (flagPoint (𝟙 (flagScheme out inn k d ν)) i).InChart (σ i) x := by
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨x, rfl⟩ i
    have := h.inChart i x
    rw [← Category.comp_id φ, flagPoint_comp] at this
    exact (BundleFlag.inChart_pullback_iff _ _).1 this
  · let U : (flagScheme out inn k d ν).Opens :=
      ⟨_, isOpen_inChart σ (flagPoint (𝟙 (flagScheme out inn k d ν)))⟩
    obtain ⟨c, hc⟩ := (isStableFlag_flagPoint U.ι).exists_isChartPoint (σ := σ) fun i t => by
      rw [← Category.comp_id U.ι, flagPoint_comp]
      exact (BundleFlag.inChart_pullback_iff _ _).2 (t.2 i)
    let g := AffineSpace.homOfVector
      (U.ι ≫ flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k))) c
    have hg := h.pullback g
    rw [show g.appTop ∘ _ = c from funext (AffineSpace.homOfVector_appTop_coord _ _)] at hg
    obtain ⟨h₁, h₂⟩ := hg.ext hc (by
      simp only [Category.assoc, hk]
      exact AffineSpace.homOfVector_over _ _)
    have : g ≫ φ = U.ι := hom_flagScheme_ext (by rw [Category.assoc, h₁]) fun i => by
      rw [flagPoint_comp]
      exact congrFun h₂ i
    exact ⟨g ⟨x, hx⟩, congrArg (fun f : U.toScheme ⟶ flagScheme out inn k d ν => f ⟨x, hx⟩) this⟩

end Range

section Order

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ}
  {l : Fin 2 → I → ℕ} {φ : (∀ i, (Σ r, Fin (l r i)) ≃ Fin (d i)) →
    (𝔸(ChartIndex out inn l; Spec (.of k)) ⟶ flagScheme out inn k d l)}

/-- The charts of the variety of representations with a stable subspace can be added one after the
other in such a way that every new chart is an affine space that meets the union of the earlier ones
in the complement of a coordinate subspace. -/
theorem exists_chart_induction [Infinite k] (hd : ∀ i, ∑ r, l r i = d i)
    (h : ∀ σ, IsChartPoint σ (AffineSpace.coord _) (φ σ ≫ flagMap out inn k d l) (flagPoint (φ σ)))
    (hk : ∀ σ, φ σ ≫ flagMap out inn k d l ≫ (repSpace out inn k d ↘ Spec (.of k)) =
      (𝔸(ChartIndex out inn l; Spec (.of k)) ↘ Spec (.of k))) [∀ σ, IsOpenImmersion (φ σ)] :
    ∃ σ₁, ∀ P : (flagScheme out inn k d l).Opens → Prop, P (φ σ₁).opensRange →
      (∀ O σ (A : Set (Σ i, {p : (Σ r, Fin (l r i)) × (Σ r, Fin (l r i)) //
        level p.1 < level p.2})), A.Nonempty → (φ σ₁).opensRange ≤ O → (∀ x, φ σ x ∈ O ↔ ∃ a ∈ A,
          x ∈ (𝔸(ChartIndex out inn l; Spec (.of k))).basicOpen (AffineSpace.coord _ (.inl a))) →
        P O → P (O ⊔ (φ σ).opensRange)) → P ⊤ := by
  classical
  have := irreducibleSpace_flagScheme out inn k hd
  have := Fintype.ofFinite I
  have : Nonempty (∀ i, (Σ r, Fin (l r i)) ≃ Fin (d i)) :=
    ⟨fun i => finSigmaFinEquiv.trans (finCongr (hd i))⟩
  have range (σ) (x) := (h σ).mem_range_iff (hk σ) x
  let W (σ : ∀ i, (Σ r, Fin (l r i)) ≃ Fin (d i)) : ℕ := ∑ i, placeSum (σ i)
  let A (σ : ∀ i, (Σ r, Fin (l r i)) ≃ Fin (d i)) :
      Set (Σ i, {p : (Σ r, Fin (l r i)) × (Σ r, Fin (l r i)) // level p.1 < level p.2}) :=
    {a | σ a.1 a.2.1.1 < σ a.1 a.2.1.2}
  have hcomp (σ) (i) : flagPoint (φ σ) i = (flagPoint (𝟙 (flagScheme out inn k d l)) i).pullback
      (φ σ) := by rw [← flagPoint_comp, Category.comp_id]
  have K₁ (σ) (x) (hx : ∃ a ∈ A σ, x ∈ (𝔸(ChartIndex out inn l; Spec (.of k))).basicOpen
      (AffineSpace.coord _ (.inl a))) : ∃ σ', W σ' < W σ ∧ φ σ x ∈ Set.range (φ σ') := by
    obtain ⟨⟨i, ⟨p, q⟩, hpq⟩, ha, hx⟩ := hx
    have hi := (h σ).exists_inChart hpq hx
    rw [hcomp, BundleFlag.inChart_pullback_iff] at hi
    refine ⟨Function.update σ i ((Equiv.swap p q).trans (σ i)), Finset.sum_lt_sum (fun j _ => ?_)
      ⟨i, Finset.mem_univ _, ?_⟩, (range _ _).2 fun j => ?_⟩
    · obtain rfl | hj := eq_or_ne j i
      · rw [Function.update_self]
        exact (placeSum_swap_lt hpq ha).le
      · rw [Function.update_of_ne hj]
    · rw [Function.update_self]
      exact placeSum_swap_lt hpq ha
    · obtain rfl | hj := eq_or_ne j i
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact (range σ _).1 ⟨x, rfl⟩ j
  have K₂ (σ σ') (x) (hx : ¬ ∃ a ∈ A σ, x ∈ (𝔸(ChartIndex out inn l; Spec (.of k))).basicOpen
      (AffineSpace.coord _ (.inl a))) (hσ' : φ σ x ∈ Set.range (φ σ')) :
      W σ ≤ W σ' ∧ (W σ' = W σ → (φ σ').opensRange = (φ σ).opensRange) := by
    have key (i) := (h σ).placeSum_le (σ' := σ') (s := x)
      (fun i p q hpq ha hc => hx ⟨⟨i, (p, q), hpq⟩, ha, hc⟩) i (by
        rw [hcomp, BundleFlag.inChart_pullback_iff]
        exact (range σ' _).1 hσ' i)
    refine ⟨Finset.sum_le_sum fun i _ => (key i).1, fun he => ?_⟩
    have he := (Finset.sum_eq_sum_iff_of_le fun i _ => (key i).1).1 he.symm
    ext y
    refine ((range σ' y).trans (forall_congr' fun i => ?_)).trans (range σ y).symm
    exact (BundleFlag.inChart_iff_of_perm _ ((key i).2 (he i (Finset.mem_univ i)).symm) y).symm
  have inter (σ σ') : ∃ x, φ σ x ∈ Set.range (φ σ') := by
    let x : 𝔸(ChartIndex out inn l; Spec (.of k)) :=
      AffineSpace.homOfVector (𝟙 (Spec (.of k))) 0 (default : PrimeSpectrum k)
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := nonempty_preirreducible_inter (φ σ).opensRange.2
      (φ σ').opensRange.2 ⟨_, x, rfl⟩ ⟨_, x, rfl⟩
    exact ⟨x, hx⟩
  obtain ⟨σ₁, hσ₁⟩ := Finite.exists_min W
  refine ⟨σ₁, fun P hP step => ?_⟩
  have key (s : Finset (∀ i, (Σ r, Fin (l r i)) ≃ Fin (d i))) : s.Nonempty →
      (∀ σ ∈ s, ∀ σ', W σ' < W σ → σ' ∈ s) →
        (φ σ₁).opensRange ≤ ⨆ σ ∈ s, (φ σ).opensRange ∧ P (⨆ σ ∈ s, (φ σ).opensRange) := by
    induction s using Finset.induction_on_max_value W with
    | empty => exact fun h => absurd h (by simp)
    | insert σ s hσ hs ih =>
      intro _ hclosed
      rw [Finset.iSup_insert, sup_comm]
      have hlt {σ'} (h : W σ' < W σ) : σ' ∈ s := (Finset.mem_insert.1 (hclosed σ
        (Finset.mem_insert_self _ _) σ' h)).resolve_left fun e => h.ne (congrArg W e)
      obtain rfl | hne := s.eq_empty_or_nonempty
      · obtain ⟨x, hx⟩ := inter σ σ₁
        have := K₂ σ σ₁ x (fun hx => by
          obtain ⟨σ', h, -⟩ := K₁ σ x hx
          exact absurd (hlt h) (by simp)) hx
        have := this.2 ((hσ₁ σ).antisymm this.1)
        simpa [← this] using hP
      · obtain ⟨hle, ih⟩ := ih hne fun σ' hσ' σ'' h => hlt (h.trans_le (hs σ' hσ'))
        refine ⟨hle.trans le_sup_left, ?_⟩
        by_cases hσO : (φ σ).opensRange ≤ ⨆ σ ∈ s, (φ σ).opensRange
        · rwa [sup_of_le_left hσO]
        · have hO (x) : φ σ x ∈ (⨆ σ ∈ s, (φ σ).opensRange : (flagScheme out inn k d l).Opens) ↔
              ∃ a ∈ A σ, x ∈ (𝔸(ChartIndex out inn l; Spec (.of k))).basicOpen
                (AffineSpace.coord _ (.inl a)) := by
            simp only [TopologicalSpace.Opens.mem_iSup]
            refine ⟨?_, fun hx => ?_⟩
            · rintro ⟨σ', hσ', hx⟩
              by_contra hA
              have := K₂ σ σ' x hA hx
              refine hσO ?_
              rw [← this.2 ((hs σ' hσ').antisymm this.1)]
              exact le_iSup₂_of_le σ' hσ' le_rfl
            · obtain ⟨σ', h, hx⟩ := K₁ σ x hx
              exact ⟨σ', hlt h, hx⟩
          refine step _ σ (A σ) ?_ hle hO ih
          obtain ⟨x, hx⟩ := inter σ σ₁
          obtain ⟨a, ha, -⟩ := (hO x).1 (hle hx)
          exact ⟨a, ha⟩
  have htop : ⨆ σ ∈ Finset.univ, (φ σ).opensRange = ⊤ := by
    refine top_unique fun x _ => ?_
    choose σ hσ using fun i => (flagPoint (𝟙 (flagScheme out inn k d l)) i).exists_inChart x
    simp only [TopologicalSpace.Opens.mem_iSup]
    exact ⟨σ, Finset.mem_univ _, (range σ x).2 hσ⟩
  rw [← htop]
  exact (key Finset.univ Finset.univ_nonempty fun _ _ _ _ => Finset.mem_univ _).2

end Order

end ComparisonTheorems.GeometricCanonicalBasis
