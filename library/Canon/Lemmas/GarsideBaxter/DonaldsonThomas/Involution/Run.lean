import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.MonomialRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SideIso
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.Steps
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TriangleRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TropicalRun

/-!
# The run of the involution of a triangle

The run mutates the vertices inside a face stage by stage, row by row.  It returns to the matrix
of the face, relabelled by `reflectVertex`, with whole arrows added along the sides; and values
that change by the exchange relations of the rows give the coordinates along it wherever it is
regular.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.Involution.involutionRun`: the list of mutations.

## Main statements

* `GarsideBaxter.DonaldsonThomas.Involution.foldl_involutionRun`: the matrix at the end.
* `GarsideBaxter.DonaldsonThomas.Involution.xMutationRun_involutionRun`: coordinates
  from values.
-/

open Cluster Finset

namespace GarsideBaxter.DonaldsonThomas.Involution

variable {m : ℕ}

/-- The vertex of a face with the weights `z` and `x` at the corners `0` and `2`; a fixed vertex
where there is none. -/
def placeVertex (hm : 2 ≤ m) (x z : ℕ) : TriangleVertex m :=
  if h : x + z ≤ m ∧ x < m ∧ z < m ∧ 0 < x + z then
    .of z x (m - x - z) ⟨by omega, h.2.2.1, h.2.1, by omega⟩
  else .of 1 (m - 1) 0 ⟨by omega, by omega, by omega, by omega⟩

/-- The mutations of the involution of a face, in turn. -/
def involutionRun (hm : 2 ≤ m) : List (TriangleVertex m) :=
  triangleRun (placeVertex hm) m

/-- The weights of a vertex inside the face. -/
theorem forall_faceWeight_ne_zero {v : TriangleVertex m} :
    (∀ k, faceWeight v k ≠ 0) ↔ v.x ≠ 0 ∧ v.y ≠ 0 ∧ v.z ≠ 0 := by
  simp [Fin.forall_fin_succ, faceWeight]
  tauto

/-- The arrows inside a face are skew. -/
theorem innerArrows_skew (p r : TriangleVertex m) :
    innerArrows m p r = -innerArrows m r p := by
  simp only [innerArrows, Matrix.of_apply, Surface.triangleExchange, ← sum_neg_distrib, neg_sub]

/-- The vertices inside see no half arrow. -/
theorem sum_sideArrow_of_inner {v : TriangleVertex m} (hv : ∀ k, faceWeight v k ≠ 0)
    (w : TriangleVertex m) : ∑ k, sideArrow k v w = 0 ∧ ∑ k, sideArrow k w v = 0 := by
  constructor <;> refine sum_eq_zero fun k _ => if_neg ?_
  exacts [fun e => hv _ e.1, fun e => hv _ e.2]

/-- The vertices of a row of the run. -/
theorem mem_triangleRow_placeVertex (hm : 2 ≤ m) {i d r : ℕ} (hr : r + 2 + i = m + d)
    {v : TriangleVertex m} :
    v ∈ triangleRow (placeVertex hm) i d ↔ IsRowVertex r v := by
  have := v.valid
  rw [mem_triangleRow]
  constructor
  · rintro ⟨x, z, hx, hz, hd, rfl⟩
    rw [placeVertex, dif_pos (by omega)]
    exact ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
  · rintro ⟨hz, hx, hy⟩
    refine ⟨v.y, v.x, by omega, by omega, by omega, ?_⟩
    rw [placeVertex, dif_pos (by omega)]
    exact TriangleVertex.ext rfl rfl (by simp only; omega)

/-- A row of the run repeats no vertex. -/
theorem nodup_triangleRow_placeVertex (hm : 2 ≤ m) {i d : ℕ} (hi : i + 2 ≤ m) :
    (triangleRow (placeVertex hm) i d).Nodup := by
  refine List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range
  rw [List.mem_range] at ha hb
  rw [placeVertex, placeVertex, dif_pos (by omega), dif_pos (by omega)] at e
  have := congrArg TriangleVertex.x e
  simp only at this
  omega

/-- Every mutation is at a vertex inside the face. -/
theorem faceWeight_ne_zero_of_mem (hm : 2 ≤ m) :
    ∀ v ∈ involutionRun hm, ∀ k, faceWeight v k ≠ 0 := by
  intro v hv
  simp only [involutionRun, triangleRun, triangleStage, List.mem_flatMap, List.mem_range] at hv
  obtain ⟨a, ha, d, hd, hv⟩ := hv
  obtain ⟨r, hr⟩ : ∃ r, r + 2 + (a + 1) = m + d := ⟨m + d - 2 - (a + 1), by omega⟩
  obtain ⟨hz, hx, hy⟩ := (mem_triangleRow_placeVertex hm hr).1 hv
  exact forall_faceWeight_ne_zero.2 ⟨hx, hy, by omega⟩

/-- The weights after the relabelling. -/
theorem reflectVertex_weights (v : TriangleVertex m) :
    (v.z = 0 → (reflectVertex v).x = v.y ∧ (reflectVertex v).y = v.x ∧ (reflectVertex v).z = 0) ∧
    (v.x = 0 → (reflectVertex v).x = 0 ∧ (reflectVertex v).y = v.z ∧ (reflectVertex v).z = v.y) ∧
    (v.y = 0 → (reflectVertex v).x = v.z ∧ (reflectVertex v).y = 0 ∧ (reflectVertex v).z = v.x) ∧
    (v.x ≠ 0 ∧ v.y ≠ 0 ∧ v.z ≠ 0 →
      (reflectVertex v).x = v.y ∧ (reflectVertex v).y = v.x ∧ (reflectVertex v).z = v.z) := by
  obtain ⟨x, y, z, h⟩ := v
  by_cases h₁ : z = 0 <;> by_cases h₂ : x = 0 <;> by_cases h₃ : y = 0 <;>
    first | omega | simp [reflectVertex, Function.Involutive.toPerm, h₁, h₂, h₃]

/-- The relabelling reverses the half arrows. -/
theorem sum_sideArrow_reflectVertex (p r : TriangleVertex m) :
    ∑ k, sideArrow k (reflectVertex p) (reflectVertex r) = -∑ k, sideArrow k p r := by
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : faceWeight p (k + 2) = 0 ∧ faceWeight r (k + 2) = 0
  · obtain ⟨hp, hp', -⟩ := faceWeight_reflectVertex h.1
    obtain ⟨hr, hr', -⟩ := faceWeight_reflectVertex h.2
    have := sum_faceWeight p k
    have := sum_faceWeight r k
    simp only [sideArrow, hp, hr, hp', hr', h.1, h.2, and_self, if_true]
    split_ifs <;> omega
  · have h' : ¬(faceWeight (reflectVertex p) (k + 2) = 0 ∧
        faceWeight (reflectVertex r) (k + 2) = 0) := fun e => h
      ⟨by simpa [reflectVertex_reflectVertex] using (faceWeight_reflectVertex e.1).1,
        by simpa [reflectVertex_reflectVertex] using (faceWeight_reflectVertex e.2).1⟩
    simp only [sideArrow, h, h', if_false, neg_zero]

/-- The form at the end, relabelled, is the form at the start. -/
theorem formAt_final (hm : 2 ≤ m) (p r : TriangleVertex m) :
    formAt m (height m (m - 1) 0) (Pi.single (reflectVertex p) 1)
        (Pi.single (reflectVertex r) 1) = triangleMatrix m p r := by
  rw [formAt_apply, ← triangleForm_single]
  have key : ∀ (v : TriangleVertex m),
      (∀ a, a ≤ m → placeValue (Pi.single v (1 : ℤ)) a 0 =
        placeValue (Pi.single (reflectVertex v) 1) (m - a) 0) ∧
      (∀ q, q ≤ m → placeValue (Pi.single v (1 : ℤ)) 0 q =
        placeValue (Pi.single (reflectVertex v) 1) 0 (m - q)) ∧
      (∀ a, a ≤ m → placeValue (Pi.single v (1 : ℤ)) a (m - a) =
        placeValue (Pi.single (reflectVertex v) 1) (m - a) a) ∧
      ∀ a q, a ≠ 0 → q ≠ 0 → a + q < m → placeValue (Pi.single v (1 : ℤ)) a q =
        placeValue (Pi.single (reflectVertex v) 1) (m - q - a) q := by
    intro v
    obtain ⟨v₁, v₂, v₃, v₄⟩ := reflectVertex_weights v
    have := v.valid
    have := (reflectVertex v).valid
    simp only [placeValue_single]
    refine ⟨fun a _ => ?_, fun q _ => ?_, fun a _ => ?_, fun a q _ _ _ => ?_⟩ <;>
      exact if_congr (by omega) rfl rfl
  obtain ⟨p₁, p₂, p₃, p₄⟩ := key p
  obtain ⟨r₁, r₂, r₃, r₄⟩ := key r
  exact stateForm_final hm (isCornerFree_pairValue _ _)
    (fun a ha => Prod.ext (p₁ a ha) (r₁ a ha)) (fun q hq => Prod.ext (p₂ q hq) (r₂ q hq))
    (fun a ha => Prod.ext (p₃ a ha) (r₃ a ha))
    fun a q h h' h'' => Prod.ext (p₄ a q h h' h'') (r₄ a q h h' h'')

/-- The form at the start is twice the matrix with the half arrows. -/
theorem formAt_start (hm : 2 ≤ m) (p r : TriangleVertex m) :
    2 * innerArrows m p r + ∑ k, sideArrow k p r =
      formAt m (height m 1 0) (Pi.single p 1) (Pi.single r 1) := by
  rw [formAt_apply, stateForm_start hm (isCornerFree_pairValue _ _), triangleForm_single,
    triangleMatrix_eq]
  rfl

/-- The mutations before the row `d` of the stage `i + 1`. -/
def runPrefix (hm : 2 ≤ m) (i d : ℕ) : List (TriangleVertex m) :=
  (List.range i).flatMap (fun a => triangleStage (placeVertex hm) (a + 1)) ++
    (List.range d).flatMap (triangleRow (placeVertex hm) (i + 1))

/-- The next row of a stage. -/
theorem runPrefix_succ (hm : 2 ≤ m) (i d : ℕ) :
    runPrefix hm i (d + 1) = runPrefix hm i d ++ triangleRow (placeVertex hm) (i + 1) d := by
  simp [runPrefix, List.range_succ, List.flatMap_append]

/-- The next stage. -/
theorem runPrefix_stage (hm : 2 ≤ m) (i : ℕ) :
    runPrefix hm (i + 1) 0 = runPrefix hm i (i + 1) := by
  simp [runPrefix, List.range_succ, List.flatMap_append, triangleStage]

/-- The whole run. -/
theorem runPrefix_last {i : ℕ} (hm : 2 ≤ i + 2) : runPrefix hm i 0 = involutionRun hm := by
  simp [runPrefix, involutionRun, triangleRun]

/-- The matrix after a prefix of the run. -/
def prefixMatrix (hm : 2 ≤ m) (i d : ℕ) : Matrix (TriangleVertex m) (TriangleVertex m) ℤ :=
  (runPrefix hm i d).foldl (matrixMutation id) (innerArrows m)

/-- The matrices along the run are skew. -/
theorem prefixMatrix_skew (hm : 2 ≤ m) (i d : ℕ) (p r : TriangleVertex m) :
    prefixMatrix hm i d p r = -prefixMatrix hm i d r p :=
  foldl_matrixMutation_skew _ innerArrows_skew p r

/-- One row: if the matrix is given by the form before it, so it is after it. -/
theorem prefix_row (hm : 2 ≤ m) {i d : ℕ} (hd : d < i + 1) (hi : i + 3 ≤ m)
    (h : ∀ p r, 2 * prefixMatrix hm i d p r + ∑ k, sideArrow k p r =
      formAt m (height m (i + 1) d) (Pi.single p 1) (Pi.single r 1)) :
    IsIndependent (prefixMatrix hm i d) (triangleRow (placeVertex hm) (i + 1) d) ∧
      ∀ p r, 2 * prefixMatrix hm i (d + 1) p r + ∑ k, sideArrow k p r =
        formAt m (height m (i + 1) (d + 1)) (Pi.single p 1) (Pi.single r 1) := by
  obtain ⟨r, hr⟩ : ∃ r, r + 2 + (i + 1) = m + d := ⟨m + d - 2 - (i + 1), by omega⟩
  obtain ⟨h0, h1, h2, h1', hle, htop, hne, hnext⟩ := height_row hd hr (by omega)
  have h' := two_mul_foldl_row (S := Matrix.of fun p r => ∑ k, sideArrow k p r)
    (M := prefixMatrix hm i d) (ℓ' := height m (i + 1) (d + 1)) (i := r) (by omega)
    (h0.trans h1.symm) (by omega) hle htop (by omega) hne (fun e => by rw [hnext e, h1])
    (prefixMatrix_skew hm i d)
    (fun v hv w => sum_sideArrow_of_inner
      (forall_faceWeight_ne_zero.2 ⟨hv.2.1, hv.2.2, by have := hv.1; omega⟩) w) h
    (nodup_triangleRow_placeVertex hm (by omega))
    fun v => mem_triangleRow_placeVertex hm hr
  refine ⟨h'.1, fun p q => ?_⟩
  rw [prefixMatrix, runPrefix_succ, List.foldl_append]
  exact h'.2 p q

/-- The matrix along the run is given by the form. -/
theorem two_mul_prefixMatrix (hm : 2 ≤ m) :
    ∀ {i d : ℕ}, d ≤ i + 1 → (i + 3 ≤ m ∨ d = 0 ∧ i + 2 ≤ m) → ∀ p r,
      2 * prefixMatrix hm i d p r + ∑ k, sideArrow k p r =
        formAt m (height m (i + 1) d) (Pi.single p 1) (Pi.single r 1) := by
  intro i
  induction i with
  | zero =>
    intro d hd hi
    induction d with
    | zero => exact formAt_start hm
    | succ d ih => exact (prefix_row hm hd (by omega) (ih (by omega) (by omega))).2
  | succ i ihi =>
    intro d hd hi
    induction d with
    | zero =>
      intro p r
      rw [prefixMatrix, runPrefix_stage, ← height_stage m (i + 1)]
      exact ihi le_rfl (by omega) p r
    | succ d ih => exact (prefix_row hm hd (by omega) (ih (by omega) (by omega))).2

/-- **The matrix at the end**: relabelled, that of the face with whole arrows added along the
sides, against the orientation. -/
theorem foldl_involutionRun (hm : 2 ≤ m) (p r : TriangleVertex m) :
    (involutionRun hm).foldl (matrixMutation id) (innerArrows m) (reflectVertex p)
        (reflectVertex r) = innerArrows m p r + ∑ k, sideArrow k p r := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 2 := ⟨m - 2, by omega⟩
  have h := two_mul_prefixMatrix hm (i := i) (d := 0) (by omega) (.inr ⟨rfl, le_rfl⟩)
    (reflectVertex p) (reflectVertex r)
  rw [show i + 1 = i + 2 - 1 from rfl, formAt_final hm, sum_sideArrow_reflectVertex,
    triangleMatrix_eq] at h
  rw [prefixMatrix, runPrefix_last] at h
  simp only [innerArrows, Matrix.of_apply] at h ⊢
  omega

section Values

variable {K : Type*} [Field K] (hm : 2 ≤ m) (A : (ℕ → ℕ) → TriangleVertex m → K)
  (hlocal : ∀ {ℓ ℓ' : ℕ → ℕ} {v}, ((∀ k, faceWeight v k ≠ 0) → ℓ v.z = ℓ' v.z) → A ℓ v = A ℓ' v)
  (hex : ∀ {ℓ ℓ' : ℕ → ℕ} {i : ℕ}, ℓ i = ℓ (i + 1) → ℓ (i + 1 + 1) = ℓ (i + 1) + 1 →
    ℓ (i + 1) ≤ i → ℓ' (i + 1) = ℓ (i + 1) + 1 → ∀ v, IsRowVertex i v →
      A ℓ v * A ℓ' v =
        ∏ j, A ℓ j ^ outValue m ℓ (placeValue (Pi.single j 1)) v.z v.x +
          ∏ j, A ℓ j ^ inValue m ℓ (placeValue (Pi.single j 1)) v.z v.x)

include hlocal hex in
/-- One row of values. -/
theorem values_row {i d : ℕ} (hd : d < i + 1) (hi : i + 3 ≤ m)
    (hA : ∀ v, A (height m (i + 1) d) v ≠ 0)
    (hreg : IsRegularRun (prefixMatrix hm i d) (triangleRow (placeVertex hm) (i + 1) d)
      (monomialPoint (prefixMatrix hm i d) (A (height m (i + 1) d)))) :
    (∀ v, A (height m (i + 1) (d + 1)) v ≠ 0) ∧
      xMutationRun (prefixMatrix hm i d) (triangleRow (placeVertex hm) (i + 1) d)
          (monomialPoint (prefixMatrix hm i d) (A (height m (i + 1) d))) =
        monomialPoint (prefixMatrix hm i (d + 1)) (A (height m (i + 1) (d + 1))) := by
  have hM := two_mul_prefixMatrix hm (i := i) (d := d) hd.le (.inl hi)
  obtain ⟨hind, -⟩ := prefix_row hm hd hi hM
  obtain ⟨r, hr⟩ : ∃ r, r + 2 + (i + 1) = m + d := ⟨m + d - 2 - (i + 1), by omega⟩
  obtain ⟨h0, h1, h2, h1', hle, -, hne, -⟩ := height_row hd hr (by omega)
  have hli : height m (i + 1) d (r + 1) ≤ r := by have := hle r (by omega); omega
  have hmem : ∀ {v}, v ∈ triangleRow (placeVertex hm) (i + 1) d ↔ IsRowVertex r v :=
    mem_triangleRow_placeVertex hm hr
  rw [show prefixMatrix hm i (d + 1) = (triangleRow (placeVertex hm) (i + 1) d).foldl
      (matrixMutation id) (prefixMatrix hm i d) by
    rw [prefixMatrix, runPrefix_succ, List.foldl_append]; rfl]
  refine xMutationRun_monomialPoint _ _ (prefixMatrix_skew hm i d) _ _ hA hind.1 hind.2 hreg
    (fun v hv => hlocal fun hv' => ?_) fun v hv => ?_
  · obtain ⟨hx, hy, hz⟩ := forall_faceWeight_ne_zero.1 hv'
    have hzr : v.z ≠ r + 1 := fun e => hv (hmem.2 ⟨e, hx, hy⟩)
    have := v.valid
    exact hne v.z (by omega) hzr (by omega)
  · have e := fun j => matrix_row (S := Matrix.of fun p r => ∑ k, sideArrow k p r)
      (h0.trans h1.symm) (by omega) hli hM (hmem.1 hv)
      (fun b => (sum_sideArrow_of_inner
        (forall_faceWeight_ne_zero.2 ⟨(hmem.1 hv).2.1, (hmem.1 hv).2.2,
          by have := (hmem.1 hv).1; omega⟩) b).1) j
    rw [hex (h0.trans h1.symm) (by omega) hli (by omega) v (hmem.1 hv), exchangeSum]
    simp only [← (e _).2.1, ← (e _).2.2, ← zpow_natCast, Int.toNat_eq_max]

include hlocal hex in
/-- The values give the coordinates along the run. -/
theorem values_prefix (hA : ∀ v, A (height m 1 0) v ≠ 0) :
    ∀ {i d : ℕ}, d ≤ i + 1 → (i + 3 ≤ m ∨ d = 0 ∧ i + 2 ≤ m) →
      IsRegularRun (innerArrows m) (runPrefix hm i d)
        (monomialPoint (innerArrows m) (A (height m 1 0))) →
      (∀ v, A (height m (i + 1) d) v ≠ 0) ∧
        xMutationRun (innerArrows m) (runPrefix hm i d)
            (monomialPoint (innerArrows m) (A (height m 1 0))) =
          monomialPoint (prefixMatrix hm i d) (A (height m (i + 1) d)) := by
  have step : ∀ {j d}, d < j + 1 → j + 3 ≤ m →
      (IsRegularRun (innerArrows m) (runPrefix hm j d)
          (monomialPoint (innerArrows m) (A (height m 1 0))) →
        (∀ v, A (height m (j + 1) d) v ≠ 0) ∧
          xMutationRun (innerArrows m) (runPrefix hm j d)
              (monomialPoint (innerArrows m) (A (height m 1 0))) =
            monomialPoint (prefixMatrix hm j d) (A (height m (j + 1) d))) →
      IsRegularRun (innerArrows m) (runPrefix hm j (d + 1))
        (monomialPoint (innerArrows m) (A (height m 1 0))) →
      (∀ v, A (height m (j + 1) (d + 1)) v ≠ 0) ∧
        xMutationRun (innerArrows m) (runPrefix hm j (d + 1))
            (monomialPoint (innerArrows m) (A (height m 1 0))) =
          monomialPoint (prefixMatrix hm j (d + 1)) (A (height m (j + 1) (d + 1))) := by
    intro j d hd hj ih hreg
    rw [runPrefix_succ, isRegularRun_append] at hreg
    obtain ⟨hne, heq⟩ := ih hreg.1
    rw [heq] at hreg
    obtain ⟨hne', heq'⟩ := values_row hm A hlocal hex hd hj hne hreg.2
    refine ⟨hne', ?_⟩
    rw [runPrefix_succ, xMutationRun_append, heq]
    exact heq'
  intro i
  induction i with
  | zero =>
    intro d hd hi
    induction d with
    | zero => exact fun _ => ⟨hA, rfl⟩
    | succ d ih => exact step hd (by omega) (ih (by omega) (by omega))
  | succ i ihi =>
    intro d hd hi
    induction d with
    | zero =>
      rw [runPrefix_stage, ← height_stage m (i + 1), prefixMatrix, runPrefix_stage]
      exact ihi le_rfl (by omega)
    | succ d ih => exact step hd (by omega) (ih (by omega) (by omega))

include hlocal hex in
/-- **Values that change by the exchange relations give the coordinates at the end.** -/
theorem xMutationRun_involutionRun (hA : ∀ v, A (height m 1 0) v ≠ 0)
    (hreg : IsRegularRun (innerArrows m) (involutionRun hm)
      (monomialPoint (innerArrows m) (A (height m 1 0)))) :
    (∀ v, A (height m (m - 1) 0) v ≠ 0) ∧ ∀ p,
      xMutationRun (innerArrows m) (involutionRun hm)
          (monomialPoint (innerArrows m) (A (height m 1 0))) (reflectVertex p) =
        ∏ r, A (height m (m - 1) 0) (reflectVertex r) ^
          (innerArrows m p r + ∑ k, sideArrow k p r) := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 2 := ⟨m - 2, by omega⟩
  have h := values_prefix hm A hlocal hex hA (i := i) (d := 0) (by omega) (.inr ⟨rfl, le_rfl⟩)
    ((runPrefix_last hm).symm ▸ hreg)
  rw [prefixMatrix, runPrefix_last] at h
  refine ⟨h.1, fun p => ?_⟩
  rw [h.2, monomialPoint, ← Equiv.prod_comp reflectVertex]
  exact prod_congr rfl fun r _ => by rw [foldl_involutionRun]; rfl

end Values

end GarsideBaxter.DonaldsonThomas.Involution
