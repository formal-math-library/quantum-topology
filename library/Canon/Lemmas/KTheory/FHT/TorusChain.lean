/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CellTwist

/-!
# Shifting the classes of the points to the classes of the coordinate space

Freeing the coordinates one after the other takes the groups of every point to those of the
coordinate space.  The shifts commute with translations, with multiplication by characters and
with restriction, so the two ends of a class on a segment parallel to an axis go to one class of
the coordinate space.

## Main definitions

* `KTheory.CompactOperatorBundle.boxPull`: restriction to a box closed in another one.
* `KTheory.CompactOperatorBundle.lineShift`: the shift that frees one coordinate.

## Main results

* `KTheory.CompactOperatorBundle.exists_pointShift`: the maps from the groups of the points.
-/

open Topology Function Set

noncomputable section

namespace KTheory

/-- The coordinates of a point at the indices of `Z` and the line at the others. -/
def pointBox {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (Z : Finset ι) : ι → Set ℝ :=
  fun i => if i ∈ Z then {a i} else univ

theorem pointBox_zero {ι : Type*} [DecidableEq ι] (Z : Finset ι) :
    pointBox (0 : ι → ℝ) Z = axisBox Z univ := by
  funext i
  by_cases hi : i ∈ Z <;> simp [pointBox, axisBox, hi]

theorem pointBox_empty {ι : Type*} [DecidableEq ι] (a : ι → ℝ) :
    pointBox a (∅ : Finset ι) = axisBox (∅ : Finset ι) univ := by
  funext i
  simp [pointBox, axisBox]

theorem isCellCoord_pointBox {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (Z : Finset ι) (i : ι) :
    IsCellCoord (pointBox a Z i) := by
  by_cases hi : i ∈ Z
  · exact Or.inl ⟨a i, if_pos hi⟩
  · exact Or.inr (by simp [pointBox, hi, ordConnected_univ])

theorem pointBox_of_notMem {ι : Type*} [DecidableEq ι] (a : ι → ℝ) {Z : Finset ι} {i : ι}
    (hi : i ∉ Z) : pointBox a Z i = univ :=
  if_neg hi

theorem pointBox_insert {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (Z : Finset ι) (k : ι) :
    pointBox a (insert k Z) = update (pointBox a Z) k {a k} := by
  funext i
  rcases eq_or_ne i k with rfl | hi <;> simp [pointBox, *]

/-- The segment from `a` to the point with `b` in coordinate `c`, with the coordinates outside `Z`
free. -/
def segmentBox {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (c : ι) (b : ℝ) (Z : Finset ι) :
    ι → Set ℝ :=
  update (pointBox a Z) c (Icc (a c) b)

theorem segmentBox_insert {ι : Type*} [DecidableEq ι] (a : ι → ℝ) {c : ι} (b : ℝ) (Z : Finset ι)
    {k : ι} (hk : k ≠ c) :
    segmentBox a c b (insert k Z) = update (segmentBox a c b Z) k {a k} := by
  rw [segmentBox, segmentBox, pointBox_insert, update_comm hk]

namespace CompactOperatorBundle

section Parts

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {S S' O O' : SubMulAction G X}

/-- Restriction to closed parts commutes with extension from open parts that correspond. -/
theorem pullK_id_pushK_id (hO : (O : Set X) ⊆ S) (ho : IsOpenEmbedding (Set.inclusion hO))
    (hO' : (O' : Set X) ⊆ S') (ho' : IsOpenEmbedding (Set.inclusion hO'))
    (hS : (S' : Set X) ⊆ S) (hSp : IsProperMap (Set.inclusion hS))
    (hOO : (O' : Set X) ⊆ O) (hOp : IsProperMap (Set.inclusion hOO))
    (hpre : ∀ x ∈ S', x ∈ O → x ∈ O') (j : ℕ) (x : τ.PartK O j) :
    τ.isBundleMap_id.pullK hS hSp j (τ.isBundleMap_id.pushK hO ho j x) =
      τ.isBundleMap_id.pushK hO' ho' j (τ.isBundleMap_id.pullK hOO hOp j x) := by
  have k := τ.isBundleMap_id.restrictParts (S := S) (S' := O) hO
  have k' := τ.isBundleMap_id.restrictParts (S := S') (S' := O') hO'
  refine (AlgAction.k0Map_k0Map _ _ x).trans (Eq.trans (AlgAction.k0Map_congr _ _ (fun φ =>
    ZeroAtInftyContinuousMap.ext fun y => Sections.ext (τ := τ.restrict S') fun q => ?_) x)
    (AlgAction.k0Map_k0Map _ _ x).symm)
  show k.extend ho (φ y) ⟨q.1, hS q.2⟩ =
    k'.extend ho' ((τ.isBundleMap_id.restrictParts (S := O) (S' := O') hOO).pullback hOp (φ y)) q
  by_cases hq : τ.proj q.1 ∈ (O' : Set X)
  · refine (k.extend_apply_map ho (φ y) ⟨q.1, hOO hq⟩).trans ?_
    exact (k'.extend_apply_map ho'
      ((τ.isBundleMap_id.restrictParts (S := O) (S' := O') hOO).pullback hOp (φ y))
      ⟨q.1, hq⟩).symm
  · refine (k.extend_apply_of_not_mem ho _ ?_).trans (k'.extend_apply_of_not_mem ho' _ ?_).symm
    · rintro ⟨z, hz⟩
      refine hq (hpre _ q.2 ?_)
      rw [← show z.1 = τ.proj q.1 from congrArg Subtype.val hz]
      exact z.2
    · rintro ⟨z, hz⟩
      exact hq ((show z.1 = τ.proj q.1 from congrArg Subtype.val hz) ▸ z.2)

end Parts

variable {G ι H Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] [Finite ι] [DecidableEq ι]
  (σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [DecidableEq ι] [Finite ι] in
/-- A box whose sides are relatively closed in those of a larger one is closed in it. -/
theorem isProperMap_coordBox {s s' : ι → Set ℝ} (h : ∀ i, s i ⊆ s' i)
    (hc : ∀ i, ∃ C, IsClosed C ∧ s i = s' i ∩ C) :
    IsProperMap (Set.inclusion (coordBox_mono (G := G) h)) := by
  choose C hC hs using hc
  refine IsClosedEmbedding.isProperMap ⟨IsEmbedding.inclusion (coordBox_mono h), ?_⟩
  rw [range_inclusion]
  rw [show {x : (coordBox (G := G) s' : Set (WithTrivialAction G (ι → ℝ))) |
      (x : WithTrivialAction G (ι → ℝ)) ∈
        (coordBox (G := G) s : Set (WithTrivialAction G (ι → ℝ)))} = Subtype.val ⁻¹'
        ⋂ i, (fun x : WithTrivialAction G (ι → ℝ) => x.out i) ⁻¹' C i from Set.ext fun x => by
    simp only [mem_preimage, mem_iInter, SetLike.mem_coe, mem_coordBox, hs, mem_inter_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun hx i => (hx i).2, fun hx i => ⟨x.2 i, hx i⟩⟩]
  exact (isClosed_iInter fun i => (hC i).preimage (continuous_coord i)).preimage
    continuous_subtype_val

omit [DecidableEq ι] in
/-- Restriction to a box closed in another one. -/
def boxPull {s s' : ι → Set ℝ} (h : ∀ i, s i ⊆ s' i)
    (hc : ∀ i, ∃ C, IsClosed C ∧ s i = s' i ∩ C) (j : ℕ) :
    σ.PartK (coordBox s') j →+ σ.PartK (coordBox s) j :=
  σ.isBundleMap_id.pullK (coordBox_mono h) (isProperMap_coordBox h hc) j

omit [DecidableEq ι] [Finite ι] in
/-- Restrictions to boxes compose. -/
theorem boxPull_boxPull {s s' s'' : ι → Set ℝ} (h : ∀ i, s i ⊆ s' i)
    (hc : ∀ i, ∃ C, IsClosed C ∧ s i = s' i ∩ C) (h' : ∀ i, s' i ⊆ s'' i)
    (hc' : ∀ i, ∃ C, IsClosed C ∧ s' i = s'' i ∩ C) (h'' : ∀ i, s i ⊆ s'' i)
    (hc'' : ∀ i, ∃ C, IsClosed C ∧ s i = s'' i ∩ C) (j : ℕ) (x : σ.PartK (coordBox s'') j) :
    σ.boxPull h hc j (σ.boxPull h' hc' j x) = σ.boxPull h'' hc'' j x :=
  IsBundleMap.pullK_pullK _ _ _ _ _ _ (isProperMap_coordBox h'' hc'') j x

omit [DecidableEq ι] in
/-- Restriction commutes with extension. -/
theorem boxPull_boxPush {o s o' s' : ι → Set ℝ} (hs : ∀ i, o i ⊆ s i)
    (hso : ∀ i, ∃ U, IsOpen U ∧ o i = s i ∩ U) (hs' : ∀ i, o' i ⊆ s' i)
    (hso' : ∀ i, ∃ U, IsOpen U ∧ o' i = s' i ∩ U) (h : ∀ i, s' i ⊆ s i)
    (hc : ∀ i, ∃ C, IsClosed C ∧ s' i = s i ∩ C) (ho : ∀ i, o' i ⊆ o i)
    (hoc : ∀ i, ∃ C, IsClosed C ∧ o' i = o i ∩ C) (hpre : ∀ i, s' i ∩ o i ⊆ o' i) (j : ℕ)
    (x : σ.PartK (coordBox o) j) :
    σ.boxPull h hc j (σ.boxPush hs hso j x) = σ.boxPush hs' hso' j (σ.boxPull ho hoc j x) :=
  pullK_id_pushK_id (coordBox_mono hs) (isOpenEmbedding_coordBox hs hso) (coordBox_mono hs')
    (isOpenEmbedding_coordBox hs' hso') (coordBox_mono h) (isProperMap_coordBox h hc)
    (coordBox_mono ho) (isProperMap_coordBox ho hoc) (fun _ hx hx' i => hpre i ⟨hx i, hx' i⟩) j x

omit [Finite ι] in
theorem update_subset_of_eq_univ {s : ι → Set ℝ} {k : ι} (hk : s k = univ) (A : Set ℝ) (i : ι) :
    update s k A i ⊆ s i := by
  rcases eq_or_ne i k with rfl | hi
  · simp [hk]
  · simp [hi]

omit [Finite ι] in
theorem exists_isOpen_update_of_eq_univ {s : ι → Set ℝ} {k : ι} (hk : s k = univ) {A : Set ℝ}
    (hA : IsOpen A) (i : ι) : ∃ U, IsOpen U ∧ update s k A i = s i ∩ U := by
  rcases eq_or_ne i k with rfl | hi
  · exact ⟨A, hA, by simp [hk]⟩
  · exact ⟨univ, isOpen_univ, by simp [hi]⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem locallyCompactSpace_update {s : ι → Set ℝ} (hs : ∀ i, IsLocallyClosed (s i)) (k : ι)
    {B : Set ℝ} (hB : IsLocallyClosed B) :
    LocallyCompactSpace (coordBox (G := G) (update s k B)) :=
  locallyCompactSpace_coordBox fun i => by
    rcases eq_or_ne i k with rfl | hi
    · simpa using hB
    · simpa [hi] using hs i

/-- **The shift that frees one coordinate**: the boundary to the ray above a point, extended by
zero. -/
def lineShift {s t : ι → Set ℝ} (hs : ∀ i, IsLocallyClosed (s i)) {k : ι} (hk : s k = univ)
    {a : ℝ} (ht : t = update s k {a}) (j : ℕ) :
    σ.PartK (coordBox t) (j + 1) →+ σ.PartK (coordBox s) j :=
  have := locallyCompactSpace_update (G := G) hs k (B := Ici a) isClosed_Ici.isLocallyClosed
  ((σ.boxPush (update_subset_of_eq_univ hk (Ioi a))
      (exists_isOpen_update_of_eq_univ hk isOpen_Ioi) j).comp
    ((isCut_Ioi (G := G) (s := s) (k := k) a).boundary j)).comp (σ.boxCast ht (j + 1))

theorem lineShift_eq {s t : ι → Set ℝ} (hs : ∀ i, IsLocallyClosed (s i)) {k : ι}
    (hk : s k = univ) {a : ℝ} (ht : t = update s k {a}) (j : ℕ)
    [LocallyCompactSpace (coordBox (G := G) (update s k (Ici a)))] :
    σ.lineShift hs hk ht j = ((σ.boxPush (update_subset_of_eq_univ hk (Ioi a))
      (exists_isOpen_update_of_eq_univ hk isOpen_Ioi) j).comp
        ((isCut_Ioi (G := G) (s := s) (k := k) a).boundary j)).comp (σ.boxCast ht (j + 1)) :=
  rfl

/-- With cell coordinates the shift is the shift of degree from a coordinate point. -/
theorem lineShift_eq_upperBoundary {s t : ι → Set ℝ} (hs : ∀ i, IsLocallyClosed (s i)) {k : ι}
    (hk : s k = univ) {a : ℝ} (ht : t = update s k {a}) (hc : ∀ i, i ≠ k → IsCellCoord (s i))
    (j : ℕ) (x : σ.PartK (coordBox t) (j + 1)) :
    σ.lineShift hs hk ht j x = σ.boxCast (update_eq_self_iff.2 hk.symm) j
      (σ.upperBoundary hc a j (σ.boxCast ht (j + 1) x)) := by
  have := locallyCompactSpace_update (G := G) hs k (B := Ici a) isClosed_Ici.isLocallyClosed
  rw [σ.lineShift_eq hs hk ht, σ.upperBoundary_eq hc, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, boxCast, boxCast]
  exact (σ.boxPush_boxPush _ _ _ _ _ _ j _).symm

/-- The shift is bijective. -/
theorem bijective_lineShift (hσ : σ.HalfBoxesVanish) {s t : ι → Set ℝ}
    (hs : ∀ i, IsLocallyClosed (s i)) {k : ι} (hk : s k = univ) {a : ℝ} (ht : t = update s k {a})
    (hc : ∀ i, i ≠ k → IsCellCoord (s i)) (j : ℕ) : Bijective (σ.lineShift hs hk ht j) := by
  have h := ((σ.bijective_boxCast (update_eq_self_iff.2 hk.symm) j).comp
    (σ.bijective_upperBoundary hc hσ a j)).comp (σ.bijective_boxCast ht (j + 1))
  exact (funext (σ.lineShift_eq_upperBoundary hs hk ht hc j) :
    ⇑(σ.lineShift hs hk ht j) = _) ▸ h

/-- The shift commutes with multiplication by a character. -/
theorem lineShift_twistPart {ν : G →* ℂ} (hν : Continuous ν) {s t : ι → Set ℝ}
    (hs : ∀ i, IsLocallyClosed (s i)) {k : ι} (hk : s k = univ) {a : ℝ} (ht : t = update s k {a})
    (j : ℕ) (x : σ.PartK (coordBox t) (j + 1)) :
    σ.lineShift hs hk ht j (twistPart hν σ _ (j + 1) x) =
      twistPart hν σ _ j (σ.lineShift hs hk ht j x) := by
  have := locallyCompactSpace_update (G := G) hs k (B := Ici a) isClosed_Ici.isLocallyClosed
  rw [σ.lineShift_eq hs hk ht]
  simp only [AddMonoidHom.comp_apply, boxCast]
  rw [boxPush_twistPart, IsCut.boundary_twistPart, boxPush_twistPart]

/-- **The shift commutes with restriction to closed sides.** -/
theorem boxPull_lineShift {s s' t t' : ι → Set ℝ} (hs : ∀ i, IsLocallyClosed (s i))
    (hs' : ∀ i, IsLocallyClosed (s' i)) {k : ι} (hk : s k = univ) (hk' : s' k = univ) {a : ℝ}
    (ht : t = update s k {a}) (ht' : t' = update s' k {a}) (h : ∀ i, s' i ⊆ s i)
    (hc : ∀ i, ∃ C, IsClosed C ∧ s' i = s i ∩ C) (h₀ : ∀ i, t' i ⊆ t i)
    (hc₀ : ∀ i, ∃ C, IsClosed C ∧ t' i = t i ∩ C) (j : ℕ)
    (x : σ.PartK (coordBox t) (j + 1)) :
    σ.boxPull h hc j (σ.lineShift hs hk ht j x) =
      σ.lineShift hs' hk' ht' j (σ.boxPull h₀ hc₀ (j + 1) x) := by
  have := locallyCompactSpace_update (G := G) hs k (B := Ici a) isClosed_Ici.isLocallyClosed
  have := locallyCompactSpace_update (G := G) hs' k (B := Ici a) isClosed_Ici.isLocallyClosed
  subst ht; subst ht'
  have hsub : ∀ (A : Set ℝ) i, update s' k A i ⊆ update s k A i := fun A i => by
    rcases eq_or_ne i k with rfl | hi
    · simp
    · simpa [hi] using h i
  have hclo : ∀ (A : Set ℝ) i, ∃ C, IsClosed C ∧ update s' k A i = update s k A i ∩ C :=
    fun A i => by
    rcases eq_or_ne i k with rfl | hi
    · exact ⟨univ, isClosed_univ, by simp⟩
    · simpa [hi] using hc i
  rw [σ.lineShift_eq hs hk rfl, σ.lineShift_eq hs' hk' rfl]
  simp only [AddMonoidHom.comp_apply, boxCast]
  rw [σ.boxPull_boxPush _ _ (update_subset_of_eq_univ hk' (Ioi a))
    (exists_isOpen_update_of_eq_univ hk' isOpen_Ioi) h hc (hsub (Ioi a)) (hclo (Ioi a))
    (fun i => ?_)]
  · refine congrArg _ ?_
    rw [boxPull, (isCut_Ioi (G := G) (s := s) (k := k) a).boundary_pullK
      (isCut_Ioi (G := G) (s := s') (k := k) a) σ.isBundleMap_id (coordBox_mono (hsub (Ici a)))
      (coordBox_mono (hsub (Ioi a))) (coordBox_mono (hsub {a}))
      (isProperMap_coordBox (hsub (Ici a)) (hclo (Ici a)))
      (isProperMap_coordBox (hsub (Ioi a)) (hclo (Ioi a)))
      (isProperMap_coordBox (hsub {a}) (hclo {a}))]
    exact congrArg _ (σ.boxPull_boxPush (fun i => subset_rfl)
      (fun i => ⟨univ, isOpen_univ, (inter_univ _).symm⟩) (fun i => subset_rfl)
      (fun i => ⟨univ, isOpen_univ, (inter_univ _).symm⟩) (hsub {a}) (hclo {a}) h₀ hc₀
      (fun i => inter_subset_left) (j + 1) x)
  · rcases eq_or_ne i k with rfl | hi
    · simp
    · simp [hi]

omit [DecidableEq ι] in
/-- The casts to equal boxes are the identity. -/
theorem boxCast_self {s : ι → Set ℝ} (h : s = s) (j : ℕ) (x : σ.PartK (coordBox s) j) :
    σ.boxCast h j x = x :=
  pushK_id IsOpenEmbedding.id j x

/-- The shifts of equal boxes are equal. -/
theorem boxCast_lineShift {s s' t t' : ι → Set ℝ} (hs : ∀ i, IsLocallyClosed (s i))
    (hs' : ∀ i, IsLocallyClosed (s' i)) {k : ι} (hk : s k = univ) (hk' : s' k = univ) {a a' : ℝ}
    (ht : t = update s k {a}) (ht' : t' = update s' k {a'}) (hss : s = s') (haa : a = a')
    (htt : t = t') (j : ℕ) (x : σ.PartK (coordBox t) (j + 1)) :
    σ.boxCast hss j (σ.lineShift hs hk ht j x) =
      σ.lineShift hs' hk' ht' j (σ.boxCast htt (j + 1) x) := by
  subst hss; subst haa; subst htt
  rw [σ.boxCast_self, σ.boxCast_self]

/-- **The two ends of a class on a closed side are shifted to one class.** -/
theorem lineShift_boxPull_eq {s : ι → Set ℝ} (hc : ∀ i, IsCellCoord (s i)) {k : ι}
    (hk : s k = univ) {a b : ℝ} (hab : a < b) {u ta tb : ι → Set ℝ}
    (hu : u = update s k (Icc a b)) (hta : ta = update s k {a}) (htb : tb = update s k {b})
    (ha₁ : ∀ i, ta i ⊆ u i) (ha₂ : ∀ i, ∃ C, IsClosed C ∧ ta i = u i ∩ C)
    (hb₁ : ∀ i, tb i ⊆ u i) (hb₂ : ∀ i, ∃ C, IsClosed C ∧ tb i = u i ∩ C) (j : ℕ)
    (z : σ.PartK (coordBox u) (j + 1)) :
    σ.lineShift (fun i => (hc i).isLocallyClosed) hk hta j (σ.boxPull ha₁ ha₂ (j + 1) z) =
      σ.lineShift (fun i => (hc i).isLocallyClosed) hk htb j
        (σ.boxPull hb₁ hb₂ (j + 1) z) := by
  subst hu; subst hta; subst htb
  have hs : ∀ i, i ≠ k → IsCellCoord (s i) := fun i _ => hc i
  have hlc := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := Icc a b) isClosed_Icc.isLocallyClosed)
  have hpair : ({a, b} : Set ℝ) = {a} ∪ {b} := (singleton_union).symm
  have ha : IsCut (coordBox (G := G) (update s k {a})) (coordBox (update s k {a, b}))
      (coordBox (update s k {b})) :=
    coordBox_isCut s k hpair (by simp [hab.ne]) ⟨Iio b, isOpen_Iio, by
      ext r; simp only [mem_singleton_iff, mem_inter_iff, mem_insert_iff, mem_Iio]
      exact ⟨fun h => ⟨Or.inl h, h ▸ hab⟩, fun h => h.1.resolve_right h.2.ne⟩⟩
  have hb : IsCut (coordBox (G := G) (update s k {b})) (coordBox (update s k {a, b}))
      (coordBox (update s k {a})) :=
    coordBox_isCut s k (hpair.trans (union_comm _ _)) (by simp [hab.ne']) ⟨Ioi a, isOpen_Ioi, by
      ext r; simp only [mem_singleton_iff, mem_inter_iff, mem_insert_iff, mem_Ioi]
      exact ⟨fun h => ⟨Or.inr h, h ▸ hab⟩, fun h => h.1.resolve_left h.2.ne'⟩⟩
  have key := σ.boxPush_boundary_segment hs hab j hlc ha hb ((isCut_segment hab).pull (j + 1) z)
  rw [((isCut_segment (G := G) (s := s) (k := k) hab).exact_pull_boundary (τ := σ) j _).2 ⟨z, rfl⟩,
    map_zero, eq_comm, sub_eq_zero] at key
  have e₁ : hb.pull (j + 1) ((isCut_segment hab).pull (j + 1) z) = σ.boxPull ha₁ ha₂ (j + 1) z :=
    σ.isBundleMap_id.pullK_pullK σ.isBundleMap_id _ _ _ _ (isProperMap_coordBox ha₁ ha₂) _ z
  have e₂ : ha.pull (j + 1) ((isCut_segment hab).pull (j + 1) z) = σ.boxPull hb₁ hb₂ (j + 1) z :=
    σ.isBundleMap_id.pullK_pullK σ.isBundleMap_id _ _ _ _ (isProperMap_coordBox hb₁ hb₂) _ z
  rw [e₁, e₂] at key
  rw [σ.lineShift_eq_upperBoundary _ hk rfl hs, σ.lineShift_eq_upperBoundary _ hk rfl hs,
    σ.boxCast_self, σ.boxCast_self, key]

variable {σ}

/-- **The shifts commute with translations.** -/
theorem translateK_lineShift {v : ι → ℝ}
    {f : WithTrivialAction G (ι → ℝ) → WithTrivialAction G (ι → ℝ)}
    (hf : ∀ x i, (f x).out i = x.out i + v i) {F : Q → Q} (hb : IsBundleMap σ σ f F)
    {s s' t t' : ι → Set ℝ} (hc : ∀ i, IsCellCoord (s i)) (hc' : ∀ i, IsCellCoord (s' i)) {k : ι}
    (hk : s k = univ) (hk' : s' k = univ) {a a' : ℝ} (ha : a + v k = a')
    (ht : t = update s k {a}) (ht' : t' = update s' k {a'})
    (h : ∀ i r, r + v i ∈ s' i ↔ r ∈ s i) (h₀ : ∀ i r, r + v i ∈ t' i ↔ r ∈ t i) (j : ℕ)
    (x : σ.PartK (coordBox t) (j + 1)) :
    σ.translateK hf hb h j (σ.lineShift (fun i => (hc i).isLocallyClosed) hk ht j x) =
      σ.lineShift (fun i => (hc' i).isLocallyClosed) hk' ht' j
        (σ.translateK hf hb h₀ (j + 1) x) := by
  subst ht; subst ht'
  rw [σ.lineShift_eq_upperBoundary _ hk rfl (fun i _ => hc i),
    σ.lineShift_eq_upperBoundary _ hk' rfl (fun i _ => hc' i)]
  simp only [boxCast]
  have hu : ∀ i r, r + v i ∈ update s' k univ i ↔ r ∈ update s k univ i :=
    update_translation (fun i _ => h i) fun r => by simp
  rw [σ.translateK_boxPush hf hb _ _
      (fun i => (congrFun (update_eq_self_iff.2 hk'.symm) i).subset)
      (fun i => ⟨univ, isOpen_univ, by rw [congrFun (update_eq_self_iff.2 hk'.symm) i, inter_univ]⟩)
      hu h,
    σ.upperBoundary_translateK hf hb (fun i _ => hc i) (fun i _ => hc' i) (fun i _ => h i) ha j
      h₀ hu,
    σ.translateK_boxPush hf hb _ _ (fun i => subset_rfl)
      (fun i => ⟨univ, isOpen_univ, (inter_univ _).symm⟩) h₀ h₀]

omit [Finite ι] in
theorem segment_ends_subset {a b : ι → ℝ} {c : ι} (hb : ∀ i, i ≠ c → b i = a i)
    (hab : a c < b c) {Z : Finset ι} (hc : c ∈ Z) (i : ι) :
    pointBox a Z i ⊆ segmentBox a c (b c) Z i ∧ pointBox b Z i ⊆ segmentBox a c (b c) Z i := by
  rcases eq_or_ne i c with rfl | hi
  · simp [segmentBox, pointBox, hc, hab.le]
  · by_cases hZ : i ∈ Z <;> simp [segmentBox, pointBox, hi, hZ, hb i hi]

omit [Finite ι] in
theorem exists_isClosed_segment_ends {a b : ι → ℝ} {c : ι} (hb : ∀ i, i ≠ c → b i = a i)
    (hab : a c < b c) {Z : Finset ι} (hc : c ∈ Z) (i : ι) :
    (∃ C, IsClosed C ∧ pointBox a Z i = segmentBox a c (b c) Z i ∩ C) ∧
      ∃ C, IsClosed C ∧ pointBox b Z i = segmentBox a c (b c) Z i ∩ C := by
  rcases eq_or_ne i c with rfl | hi
  · exact ⟨⟨{a i}, isClosed_singleton, by simp [segmentBox, pointBox, hc, hab.le]⟩,
      ⟨{b i}, isClosed_singleton, by simp [segmentBox, pointBox, hc, hab.le]⟩⟩
  · exact ⟨⟨univ, isClosed_univ, by by_cases hZ : i ∈ Z <;> simp [segmentBox, pointBox, hi, hZ]⟩,
      ⟨univ, isClosed_univ, by
        by_cases hZ : i ∈ Z <;> simp [segmentBox, pointBox, hi, hZ, hb i hi]⟩⟩

omit [Finite ι] in
theorem pointBox_congr {a b : ι → ℝ} {Z : Finset ι} (h : ∀ i ∈ Z, b i = a i) :
    pointBox b Z = pointBox a Z := by
  funext i
  by_cases hi : i ∈ Z <;> simp [pointBox, hi]
  exact h i hi

omit [Finite ι] in
theorem pointBox_translation (a v : ι → ℝ) (Z : Finset ι) (i : ι) (r : ℝ) :
    r + v i ∈ pointBox (a + v) Z i ↔ r ∈ pointBox a Z i := by
  by_cases hi : i ∈ Z <;> simp [pointBox, hi]

omit [Finite ι] in
theorem isLocallyClosed_segmentBox (a : ι → ℝ) (c : ι) (b : ℝ) (Z : Finset ι) (i : ι) :
    IsLocallyClosed (segmentBox a c b Z i) := by
  rcases eq_or_ne i c with rfl | hi
  · simpa [segmentBox] using isClosed_Icc.isLocallyClosed
  · simpa [segmentBox, hi] using (isCellCoord_pointBox a Z i).isLocallyClosed

variable {a b : ι → ℝ} {c k : ι} {Z : Finset ι} {j : ℕ}

/-- Freeing another coordinate keeps the ends of a segment on a segment. -/
private theorem exists_segment_lineShift (hb : ∀ i, i ≠ c → b i = a i) (hab : a c < b c)
    (hc : c ∈ Z) (hk : k ∉ Z) (hc' : c ∈ insert k Z)
    (z : σ.PartK (coordBox (segmentBox a c (b c) (insert k Z))) (j + 1)) :
    ∃ z' : σ.PartK (coordBox (segmentBox a c (b c) Z)) j,
      σ.boxPull (fun i => (segment_ends_subset hb hab hc i).1)
          (fun i => (exists_isClosed_segment_ends hb hab hc i).1) j z' =
        σ.lineShift (fun i => (isCellCoord_pointBox a Z i).isLocallyClosed)
          (pointBox_of_notMem a hk) (pointBox_insert a Z k) j
          (σ.boxPull (fun i => (segment_ends_subset hb hab hc' i).1)
            (fun i => (exists_isClosed_segment_ends hb hab hc' i).1) (j + 1) z) ∧
      σ.boxPull (fun i => (segment_ends_subset hb hab hc i).2)
          (fun i => (exists_isClosed_segment_ends hb hab hc i).2) j z' =
        σ.lineShift (fun i => (isCellCoord_pointBox b Z i).isLocallyClosed)
          (pointBox_of_notMem b hk) (pointBox_insert b Z k) j
          (σ.boxPull (fun i => (segment_ends_subset hb hab hc' i).2)
            (fun i => (exists_isClosed_segment_ends hb hab hc' i).2) (j + 1) z) := by
  have hkc : k ≠ c := fun h => hk (h ▸ hc)
  have hk₁ : segmentBox a c (b c) Z k = univ := by
    simp [segmentBox, hkc, pointBox_of_notMem a hk]
  have hb' : pointBox b (insert k Z) = update (pointBox b Z) k {a k} := by
    rw [pointBox_insert, hb k hkc]
  refine ⟨σ.lineShift (isLocallyClosed_segmentBox a c (b c) Z) hk₁
    (segmentBox_insert a (b c) Z hkc) j z, ?_, ?_⟩
  · exact σ.boxPull_lineShift _ _ hk₁ (pointBox_of_notMem a hk) _ _ _ _ _ _ j z
  · refine (σ.boxPull_lineShift _ (fun i => (isCellCoord_pointBox b Z i).isLocallyClosed) hk₁
      (pointBox_of_notMem b hk) _ hb' _ _ (fun i => (segment_ends_subset hb hab hc' i).2)
      (fun i => (exists_isClosed_segment_ends hb hab hc' i).2) j z).trans ?_
    exact ((σ.boxCast_self rfl j _).symm.trans (σ.boxCast_lineShift _ _ _ _ hb'
      (pointBox_insert b Z k) rfl (hb k hkc).symm rfl j _)).trans
        (congrArg _ (σ.boxCast_self rfl (j + 1) _))

/-- Freeing the coordinate of a segment takes its two ends to one class. -/
private theorem boxCast_lineShift_ends (hb : ∀ i, i ≠ k → b i = a i) (hab : a k < b k)
    (hk : k ∉ Z) (hZ : pointBox b Z = pointBox a Z)
    (z : σ.PartK (coordBox (segmentBox a k (b k) (insert k Z))) (j + 1)) :
    σ.boxCast hZ j (σ.lineShift (fun i => (isCellCoord_pointBox b Z i).isLocallyClosed)
        (pointBox_of_notMem b hk) (pointBox_insert b Z k) j
        (σ.boxPull (fun i => (segment_ends_subset hb hab (Finset.mem_insert_self k Z) i).2)
          (fun i => (exists_isClosed_segment_ends hb hab (Finset.mem_insert_self k Z) i).2)
          (j + 1) z)) =
      σ.lineShift (fun i => (isCellCoord_pointBox a Z i).isLocallyClosed)
        (pointBox_of_notMem a hk) (pointBox_insert a Z k) j
        (σ.boxPull (fun i => (segment_ends_subset hb hab (Finset.mem_insert_self k Z) i).1)
          (fun i => (exists_isClosed_segment_ends hb hab (Finset.mem_insert_self k Z) i).1)
          (j + 1) z) := by
  have hu : segmentBox a k (b k) (insert k Z) = update (pointBox a Z) k (Icc (a k) (b k)) := by
    rw [segmentBox, pointBox_insert, update_idem]
  have htt : pointBox b (insert k Z) = update (pointBox a Z) k {b k} := by
    rw [pointBox_insert, hZ]
  refine (σ.boxCast_lineShift _ (fun i => (isCellCoord_pointBox a Z i).isLocallyClosed) _
    (pointBox_of_notMem a hk) _ htt hZ rfl rfl j _).trans ?_
  rw [σ.boxCast_self]
  exact (σ.lineShift_boxPull_eq (isCellCoord_pointBox a Z) (pointBox_of_notMem a hk) hab hu
    (pointBox_insert a Z k) htt _ _ _ _ j z).symm

variable (σ) [Fintype ι]


/-- **From the groups of the points to those of the coordinate space.**  Maps from the groups of
all points, bijective when half boxes vanish, that commute with translations and characters and
take the two ends of a class on a segment parallel to an axis to one class. -/
theorem exists_pointShift (hσ : σ.HalfBoxesVanish) (Z : Finset ι) {j m : ℕ}
    (hm : j + (Finset.univ \ Z).card = m) :
    ∃ Φ : ∀ a, σ.PartK (coordBox (pointBox a Finset.univ)) m →+
        σ.PartK (coordBox (pointBox a Z)) j,
      (∀ a, Bijective (Φ a)) ∧
      (∀ (ν : G →* ℂ) (hν : Continuous ν) a x,
        Φ a (twistPart hν σ _ m x) = twistPart hν σ _ j (Φ a x)) ∧
      (∀ (v : ι → ℝ) (f : WithTrivialAction G (ι → ℝ) → WithTrivialAction G (ι → ℝ)) (F : Q → Q)
        (hf : ∀ x i, (f x).out i = x.out i + v i) (hb : IsBundleMap σ σ f F) (a : ι → ℝ) x,
        σ.translateK hf hb (pointBox_translation a v Z) j (Φ a x) =
          Φ (a + v) (σ.translateK hf hb (pointBox_translation a v Finset.univ) m x)) ∧
      ∀ (a b : ι → ℝ) (c : ι) (hb : ∀ i, i ≠ c → b i = a i) (hab : a c < b c)
        (z : σ.PartK (coordBox (segmentBox a c (b c) Finset.univ)) m),
        (∀ hc : c ∈ Z, ∃ z' : σ.PartK (coordBox (segmentBox a c (b c) Z)) j,
          σ.boxPull (fun i => (segment_ends_subset hb hab hc i).1)
              (fun i => (exists_isClosed_segment_ends hb hab hc i).1) j z' =
            Φ a (σ.boxPull (fun i => (segment_ends_subset hb hab (Finset.mem_univ c) i).1)
              (fun i => (exists_isClosed_segment_ends hb hab (Finset.mem_univ c) i).1) m z) ∧
          σ.boxPull (fun i => (segment_ends_subset hb hab hc i).2)
              (fun i => (exists_isClosed_segment_ends hb hab hc i).2) j z' =
            Φ b (σ.boxPull (fun i => (segment_ends_subset hb hab (Finset.mem_univ c) i).2)
              (fun i => (exists_isClosed_segment_ends hb hab (Finset.mem_univ c) i).2) m z)) ∧
        ∀ hc : c ∉ Z, σ.boxCast
            (pointBox_congr fun i hi => hb i fun h => hc (h ▸ hi)) j
            (Φ b (σ.boxPull (fun i => (segment_ends_subset hb hab (Finset.mem_univ c) i).2)
              (fun i => (exists_isClosed_segment_ends hb hab (Finset.mem_univ c) i).2) m z)) =
          Φ a (σ.boxPull (fun i => (segment_ends_subset hb hab (Finset.mem_univ c) i).1)
            (fun i => (exists_isClosed_segment_ends hb hab (Finset.mem_univ c) i).1) m z) := by
  generalize hn : (Finset.univ \ Z).card = n at hm
  induction n generalizing Z j m with
  | zero =>
    obtain rfl : Z = Finset.univ := Finset.eq_univ_of_forall fun i => by
      by_contra hi
      exact Finset.notMem_empty i (Finset.card_eq_zero.1 hn ▸
        Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)
    obtain rfl : j = m := by simpa using hm
    exact ⟨fun _ => AddMonoidHom.id _, fun _ => bijective_id, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ => rfl, fun a b c hb hab z => ⟨fun _ => ⟨z, rfl, rfl⟩,
        fun hc => absurd (Finset.mem_univ c) hc⟩⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ : (Finset.univ \ Z).Nonempty := Finset.card_pos.1 (hn ▸ n.succ_pos)
    have hkZ : k ∉ Z := (Finset.mem_sdiff.1 hk).2
    obtain ⟨Ψ, hΨb, hΨν, hΨv, hΨs⟩ := ih (insert k Z)
      (by rw [Finset.sdiff_insert, Finset.card_erase_of_mem hk, hn, Nat.add_sub_cancel])
      (by omega : j + 1 + n = m)
    let L : ∀ a : ι → ℝ, σ.PartK (coordBox (pointBox a (insert k Z))) (j + 1) →+
        σ.PartK (coordBox (pointBox a Z)) j := fun a =>
      σ.lineShift (fun i => (isCellCoord_pointBox a Z i).isLocallyClosed)
        (pointBox_of_notMem a hkZ) (pointBox_insert a Z k) j
    refine ⟨fun a => (L a).comp (Ψ a), fun a => by
        rw [AddMonoidHom.coe_comp]
        exact (σ.bijective_lineShift hσ (fun i => (isCellCoord_pointBox a Z i).isLocallyClosed)
          (pointBox_of_notMem a hkZ) (pointBox_insert a Z k)
          (fun i _ => isCellCoord_pointBox a Z i) j).comp (hΨb a), fun ν hν a x => ?_,
      fun v f F hf hb a x => ?_, fun a b c hb hab z => ?_⟩
    · rw [AddMonoidHom.comp_apply, hΨν ν hν a x]
      exact σ.lineShift_twistPart hν (fun i => (isCellCoord_pointBox a Z i).isLocallyClosed)
        (pointBox_of_notMem a hkZ) (pointBox_insert a Z k) j (Ψ a x)
    · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← hΨv v f F hf hb a x]
      exact translateK_lineShift hf hb (isCellCoord_pointBox a Z)
        (isCellCoord_pointBox (a + v) Z) (pointBox_of_notMem a hkZ)
        (pointBox_of_notMem (a + v) hkZ) (Pi.add_apply a v k).symm (pointBox_insert a Z k)
        (pointBox_insert (a + v) Z k) (pointBox_translation a v Z)
        (pointBox_translation a v (insert k Z)) j (Ψ a x)
    obtain ⟨hin, hout⟩ := hΨs a b c hb hab z
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨z', h₁, h₂⟩ := hin (Finset.mem_insert_of_mem hc)
      simp only [AddMonoidHom.comp_apply]
      rw [← h₁, ← h₂]
      exact exists_segment_lineShift hb hab hc hkZ (Finset.mem_insert_of_mem hc) z'
    · simp only [AddMonoidHom.comp_apply]
      rcases eq_or_ne k c with rfl | hkc
      · obtain ⟨z', h₁, h₂⟩ := hin (Finset.mem_insert_self k Z)
        rw [← h₁, ← h₂]
        exact boxCast_lineShift_ends hb hab hkZ _ z'
      · have hci : c ∉ insert k Z := fun h => (Finset.mem_insert.1 h).elim (Ne.symm hkc) hc
        rw [← hout hci]
        exact σ.boxCast_lineShift _ (fun i => (isCellCoord_pointBox a Z i).isLocallyClosed) _
          (pointBox_of_notMem a hkZ) _ (pointBox_insert a Z k) _ (hb k hkc) _ j _

end CompactOperatorBundle

end KTheory
