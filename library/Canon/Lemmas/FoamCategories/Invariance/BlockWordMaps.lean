/-
The maps of a column under a change of the marked elements.
-/
import Canon.Lemmas.FoamCategories.Invariance.ColumnFixed

/-!
# The maps of a column under a change of the marked elements

The idempotents and maps of a column are words in the marked idempotents, dots and crossings.  So
a map that respects products carries them to the same words in the images
(`FoamCat.map_kIdem`, `FoamCat.map_cornerColumn`), and two families that agree below an idempotent
have the same ones (`FoamCat.kIdem_agree`, `FoamCat.cornerColumn_agree`).  Both come from
`FoamCat.MergedColumn.Paired` for a subalgebra of pairs with the generators.
-/

namespace FoamCat

open KLRAlgebra MarkedColumn

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- Two columns are paired by a set of pairs when their maps are. -/
structure MergedColumn.Paired (S : Set (A × B)) (M : MergedColumn A) (M' : MergedColumn B) :
    Prop where
  cross : (M.cross, M'.cross) ∈ S
  low : (M.low, M'.low) ∈ S
  projA : (M.projA, M'.projA) ∈ S
  projB : (M.projB, M'.projB) ∈ S
  inclA : (M.inclA, M'.inclA) ∈ S
  inclB : (M.inclB, M'.inclB) ∈ S
  back : (M.back, M'.back) ∈ S

variable {S : Subalgebra k (A × B)} {P X T : ℕ → A} {P' X' T' : ℕ → B} {n p : ℕ}
  (hP : ∀ j, j < n → (P j, P' j) ∈ S) (hX : ∀ c, c < n → (X c, X' c) ∈ S)
  (hT : ∀ c, c + 1 < n → (T c, T' c) ∈ S)

include hT in
/-- Runs to the right are paired. -/
theorem upRun_pair {lo m : ℕ} (hm : lo + m < n) : (upRun T lo m, upRun T' lo m) ∈ S := by
  induction m with
  | zero => exact S.one_mem
  | succ m ih => exact S.mul_mem (ih (by omega)) (hT (lo + m) (by omega))

include hT in
/-- Runs to the left are paired. -/
theorem downRun_pair {lo m : ℕ} (hm : lo + m < n) : (downRun T lo m, downRun T' lo m) ∈ S := by
  induction m with
  | zero => exact S.one_mem
  | succ m ih =>
    rw [downRun_succ, downRun_succ]
    exact S.mul_mem (hT (lo + m) (by omega)) (ih (by omega))

include hX in
/-- Products of linear forms are paired. -/
theorem linProd_pair (a b : k) {y : A} {y' : B} (hy : (y, y') ∈ S) {lo m : ℕ} (hm : lo + m ≤ n) :
    (linProd a b X y lo m, linProd a b X' y' lo m) ∈ S := by
  induction m generalizing lo with
  | zero => exact S.one_mem
  | succ m ih =>
    exact S.mul_mem (S.add_mem (S.smul_mem (hX lo (by omega)) a) (S.smul_mem hy b))
      (ih (lo := lo + 1) (by omega))

include hT in
/-- Longest crossings of blocks are paired. -/
theorem nilLong_pair {lo N : ℕ} (hN : lo + N ≤ n) :
    (nilLong (fun c => T (lo + c)) N, nilLong (fun c => T' (lo + c)) N) ∈ S := by
  induction N with
  | zero => exact S.one_mem
  | succ N ih =>
    rw [nilLong_succ, nilLong_succ]
    exact S.mul_mem (ih (by omega)) (downRun_pair hT (lo := lo) (m := N) (by omega))

include hX in
/-- Staircases of blocks are paired. -/
theorem nilStair_pair {lo N : ℕ} (hN : lo + N ≤ n) :
    (nilStair (fun c => X (lo + c)) N, nilStair (fun c => X' (lo + c)) N) ∈ S := by
  have hd : ∀ j, lo + j ≤ n →
      (nilDots (fun c => X (lo + c)) j, nilDots (fun c => X' (lo + c)) j) ∈ S := fun j hj => by
    induction j with
    | zero => exact S.one_mem
    | succ j ih =>
      rw [nilDots_succ, nilDots_succ]
      exact S.mul_mem (ih (by omega)) (hX (lo + j) (by omega))
  induction N with
  | zero => exact S.one_mem
  | succ N ih =>
    rw [nilStair_succ, nilStair_succ]
    exact S.mul_mem (hd N (by omega)) (ih (by omega))

include hP hX hT

/-- The idempotents of a column are paired. -/
theorem kIdem_pair {j lo N : ℕ} (hj : j < n) (hN : lo + N ≤ n) :
    (kIdem P X T j lo N, kIdem P' X' T' j lo N) ∈ S :=
  S.mul_mem (hP j hj) (S.mul_mem (nilLong_pair hT hN) (nilStair_pair hX hN))

/-- The maps of a column are paired. -/
theorem cornerColumn_pair (b : k) (u : kˣ) (hn : p + 2 ≤ n) :
    (cornerColumn b P X T u p).Paired (S : Set (A × B)) (cornerColumn b P' X' T' u p) := by
  have hB : ∀ {j lo N : ℕ}, j < n → lo + N ≤ n →
      (P j * blockIdem X T lo N, P' j * blockIdem X' T' lo N) ∈ S := fun hj hN =>
    S.mul_mem (hP _ hj) (S.mul_mem (nilStair_pair hX hN) (nilLong_pair hT hN))
  have hC : ∀ {lo N lo' N' : ℕ} {x : A} {x' : B}, lo + N ≤ n → lo' + N' ≤ n → (x, x') ∈ S →
      (cornerMap X T lo N lo' N' x, cornerMap X' T' lo N lo' N' x') ∈ S := fun hN hN' hx =>
    S.mul_mem (S.mul_mem (nilLong_pair hT hN) hx) (nilStair_pair hX hN')
  have hX0 : (X 0, X' 0) ∈ S := hX 0 (by omega)
  constructor
  · exact hC (by omega) (by omega)
      (S.mul_mem (hB (j := 0) (lo := 2) (N := p) (by omega) (by omega)) (hT 0 (by omega)))
  · exact hC (by omega) (by omega) (S.mul_mem (hB (j := 0) (lo := 1) (N := p + 1) (by omega)
      (by omega)) (upRun_pair hT (lo := 0) (m := p + 1) (by omega)))
  · exact hC (by omega) (by omega) (S.mul_mem (hB (j := 0) (lo := 2) (N := p) (by omega)
      (by omega)) (upRun_pair hT (lo := 1) (m := p) (by omega)))
  · exact hC (by omega) (by omega) (S.mul_mem (hB (j := 1) (lo := 2) (N := p) (by omega)
      (by omega)) (S.mul_mem (upRun_pair hT (lo := 1) (m := p) (by omega))
        (upRun_pair hT (lo := 0) (m := p) (by omega))))
  · exact S.smul_mem (hC (by omega) (by omega) (S.mul_mem (hB (j := 0) (lo := 1) (N := p + 1)
      (by omega) (by omega)) (linProd_pair hX _ _ hX0 (lo := 2) (m := p) (by omega)))) _
  · exact S.smul_mem (hC (by omega) (by omega) (S.mul_mem (hB (j := p + 1) (lo := 0) (N := p + 1)
      (by omega) (by omega)) (downRun_pair hT (lo := 1) (m := p) (by omega)))) _
  · refine S.smul_mem (hC (by omega) (by omega) ?_) _
    obtain _ | m := p
    · exact S.zero_mem
    · exact S.neg_mem (S.mul_mem (hB (j := 1) (lo := 2) (N := m + 1) (by omega) (by omega))
        (S.mul_mem (hT 0 (by omega)) (S.mul_mem (hT 1 (by omega))
          (S.mul_mem (linProd_pair hX _ _ hX0 (lo := 3) (m := m) (by omega))
            (upRun_pair hT (lo := 2) (m := m) (by omega))))))

omit hP hX hT

/-- The pairs `(y, y')` with `φ (x * y) = φ x * y'` and `φ (y * x) = y' * φ x` for every `x`. -/
def mapPairs (φ : A →ₙₐ[k] B) : Subalgebra k (A × B) where
  carrier := {q | ∀ x, φ (x * q.1) = φ x * q.2 ∧ φ (q.1 * x) = q.2 * φ x}
  mul_mem' {q r} hq hr x :=
    ⟨by rw [Prod.fst_mul, Prod.snd_mul, ← mul_assoc, (hr _).1, (hq _).1, mul_assoc],
      by rw [Prod.fst_mul, Prod.snd_mul, mul_assoc, (hq _).2, (hr _).2, mul_assoc]⟩
  add_mem' {q r} hq hr x :=
    ⟨by rw [Prod.fst_add, Prod.snd_add, mul_add, map_add, (hq _).1, (hr _).1, mul_add],
      by rw [Prod.fst_add, Prod.snd_add, add_mul, map_add, (hq _).2, (hr _).2, add_mul]⟩
  algebraMap_mem' r x := by
    simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one,
      Prod.snd_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, map_smul, and_self]

/-- The image of an element is paired with it. -/
theorem mem_mapPairs (φ : A →ₙₐ[k] B) (y : A) : (y, φ y) ∈ mapPairs φ :=
  fun _ => ⟨map_mul φ _ _, map_mul φ _ _⟩

/-- A map that respects products carries the idempotents of a column to those of the images. -/
theorem map_kIdem (φ : A →ₙₐ[k] B) (P X T : ℕ → A) (j lo N : ℕ) :
    φ (kIdem P X T j lo N) =
      kIdem (fun c => φ (P c)) (fun c => φ (X c)) (fun c => φ (T c)) j lo N := by
  have h : (nilLong (fun c => T (lo + c)) N * nilStair (fun c => X (lo + c)) N,
      nilLong (fun c => φ (T (lo + c))) N * nilStair (fun c => φ (X (lo + c))) N) ∈ mapPairs φ :=
    (mapPairs φ).mul_mem
      (nilLong_pair (n := lo + N) (T' := fun c => φ (T c)) (fun _ _ => mem_mapPairs φ _) le_rfl)
      (nilStair_pair (n := lo + N) (X' := fun c => φ (X c)) (fun _ _ => mem_mapPairs φ _) le_rfl)
  exact (h (P j)).1

/-- A paired element that begins with an element carries its image to its partner. -/
theorem map_eq_of_pair {φ : A →ₙₐ[k] B} {e x : A} {x' : B} (hx : (x, x') ∈ mapPairs φ)
    (he : e * x = x) (he' : φ e * x' = x') : φ x = x' := by
  rw [← he, (hx e).1, he']

/-- **A map that respects products carries a column to the column of the images.** -/
theorem map_cornerColumn {b : k} {u : kˣ} (φ : A →ₙₐ[k] B)
    (h : IsLinearMarked (-(u : k)) b P X T n)
    (h' : IsLinearMarked (-(u : k)) b (fun c => φ (P c)) (fun c => φ (X c)) (fun c => φ (T c)) n)
    (hn : p + 2 ≤ n) :
    (cornerColumn b P X T u p).Paired {q | φ q.1 = q.2}
      (cornerColumn b (fun c => φ (P c)) (fun c => φ (X c)) (fun c => φ (T c)) u p) := by
  have hp := cornerColumn_pair (n := n) (S := mapPairs φ) (P := P) (X := X) (T := T)
    (P' := fun c => φ (P c)) (X' := fun c => φ (X c)) (T' := fun c => φ (T c))
    (fun _ _ => mem_mapPairs φ _) (fun _ _ => mem_mapPairs φ _) (fun _ _ => mem_mapPairs φ _)
    b u hn
  have e := h.columnEnds_corner (p := p) hn
  have e' := h'.columnEnds_corner (p := p) hn
  constructor
  · exact map_eq_of_pair hp.cross e.cross.1 (map_kIdem φ P X T _ _ _ ▸ e'.cross.1)
  · exact map_eq_of_pair hp.low e.low.1 (map_kIdem φ P X T _ _ _ ▸ e'.low.1)
  · exact map_eq_of_pair hp.projA e.projA.1 (map_kIdem φ P X T _ _ _ ▸ e'.projA.1)
  · exact map_eq_of_pair hp.projB e.projB.1 (map_kIdem φ P X T _ _ _ ▸ e'.projB.1)
  · exact map_eq_of_pair hp.inclA e.inclA.1 (map_kIdem φ P X T _ _ _ ▸ e'.inclA.1)
  · exact map_eq_of_pair hp.inclB e.inclB.1 (map_kIdem φ P X T _ _ _ ▸ e'.inclB.1)
  · exact map_eq_of_pair hp.back e.back.1 (map_kIdem φ P X T _ _ _ ▸ e'.back.1)

/-- The pairs that agree after `e`, the second one commuting with it. -/
def agreePairs (e : A) : Subalgebra k (A × A) where
  carrier := {q | e * q.1 = e * q.2 ∧ Commute e q.2}
  mul_mem' {q r} hq hr := by
    refine ⟨?_, hq.2.mul_right hr.2⟩
    rw [Prod.fst_mul, Prod.snd_mul, ← mul_assoc, hq.1, hq.2.eq, mul_assoc, hr.1, ← mul_assoc,
      ← hq.2.eq, mul_assoc]
  add_mem' {q r} hq hr :=
    ⟨by rw [Prod.fst_add, Prod.snd_add, mul_add, mul_add, hq.1, hr.1], hq.2.add_right hr.2⟩
  algebraMap_mem' r := ⟨rfl, (Algebra.commutes r e).symm⟩

variable {e : A} {P' X' T' : ℕ → A} (hPP : ∀ j, j < n → e * P j = P j ∧ P' j = P j ∧ P j * e = P j)
  (hXX : ∀ c, c < n → (X c, X' c) ∈ agreePairs (k := k) e)
  (hTT : ∀ c, c + 1 < n → (T c, T' c) ∈ agreePairs (k := k) e)

include hPP in
/-- A sequence below `e` agrees with itself. -/
theorem mem_agreePairs_idem {j : ℕ} (hj : j < n) : (P j, P' j) ∈ agreePairs (k := k) e := by
  obtain ⟨h1, h2, h3⟩ := hPP j hj
  exact ⟨by rw [h2], by rw [h2]; exact h1.trans h3.symm⟩

include hPP hXX hTT

/-- Families that agree below `e` have the same idempotents of a column. -/
theorem kIdem_agree {j lo N : ℕ} (hj : j < n) (hN : lo + N ≤ n) :
    kIdem P X T j lo N = kIdem P' X' T' j lo N := by
  obtain ⟨h1, h2, -⟩ := hPP j hj
  have h := (kIdem_pair (fun _ hj => mem_agreePairs_idem hPP hj) hXX hTT hj hN).1
  simp only [kIdem, ← mul_assoc, h1, h2] at h ⊢
  exact h

/-- **Families that agree below `e` have the same column.** -/
theorem cornerColumn_agree {b : k} {u : kˣ} (h : IsLinearMarked (-(u : k)) b P X T n)
    (h' : IsLinearMarked (-(u : k)) b P' X' T' n) (hn : p + 2 ≤ n) :
    cornerColumn b P X T u p = cornerColumn b P' X' T' u p := by
  have hp := cornerColumn_pair (fun _ hj => mem_agreePairs_idem hPP hj) hXX hTT b u hn
  have ee := h.columnEnds_corner (p := p) hn
  have ee' := h'.columnEnds_corner (p := p) hn
  have key : ∀ {j lo N : ℕ} {x x' : A}, j < n → lo + N ≤ n → (x, x') ∈ agreePairs (k := k) e →
      kIdem P X T j lo N * x = x → kIdem P' X' T' j lo N * x' = x' → x = x' := by
    intro j lo N x x' hj hN hx h1 h2
    have he : kIdem P X T j lo N * e = kIdem P X T j lo N := by
      obtain ⟨g1, g2, g3⟩ := hPP j hj
      have hc := (kIdem_pair (fun _ hj => mem_agreePairs_idem hPP hj) hXX hTT hj hN).2
      rw [kIdem_agree hPP hXX hTT hj hN]
      refine hc.eq.symm.trans ?_
      simp only [kIdem, ← mul_assoc, g2, g1]
    rw [← h1, ← h2, ← kIdem_agree hPP hXX hTT hj hN, ← he, mul_assoc, hx.1, ← mul_assoc, he]
  have heq : ∀ M N : MergedColumn A, M.cross = N.cross → M.low = N.low → M.projA = N.projA →
      M.projB = N.projB → M.inclA = N.inclA → M.inclB = N.inclB → M.back = N.back → M = N := by
    rintro ⟨⟩ ⟨⟩ rfl rfl rfl rfl rfl rfl rfl; rfl
  refine heq _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact key (by omega) (by omega) hp.cross ee.cross.1 ee'.cross.1
  · exact key (by omega) (by omega) hp.low ee.low.1 ee'.low.1
  · exact key (by omega) (by omega) hp.projA ee.projA.1 ee'.projA.1
  · exact key (by omega) (by omega) hp.projB ee.projB.1 ee'.projB.1
  · exact key (by omega) (by omega) hp.inclA ee.inclA.1 ee'.inclA.1
  · exact key (by omega) (by omega) hp.inclB ee.inclB.1 ee'.inclB.1
  · exact key (by omega) (by omega) hp.back ee.back.1 ee'.back.1

end FoamCat
