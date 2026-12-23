/-
Lemmas only: one turn by the jumps at the loops makes the lenses of three pairs cancel.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.AuxOperators

/-!
# Turns by the jumps at the loops

In each band the jump of a domain across the graph of a family is one or minus one on exactly one
of the two lenses of a pair with that family and zero on the two lenses of the other pairs.  So
the weight that is the product of a sign for each band and family to the power of the jump turns
the two lenses of a band of the pair `(a, b)` against each other by the product of the signs of
`a` and `b`.  One such weight makes the lenses to the
flips of the tops cancel on the three pairs of consecutive families at once (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Section 9.1, with
signs).

## Main definitions

* `FloerTheory.SignedRectangles.jumpTurn`: the weight.

## Main results

* `FloerTheory.SignedRectangles.jumpTurn_lens_mul`: the turn of one band.
* `FloerTheory.SignedRectangles.exists_jumpTurn_lensSign_cancel`: the three pairs at once.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
open FloerAnalysis.Degeneration (Gen Cls Disc)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.SignedRectangles

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

/-- The product, over the bands and families, of a sign to the power of the jump at the loop. -/
def jumpTurn (ε : ℝ) (u : Fin t → Fin 4 → ℤˣ) (f : S → ℤ) : ℤˣ :=
  ∏ i, ∏ c, u i c ^ F.loopJump ε i c f

variable {hε : 0 < ε} {hε' : ε ≤ 1} {a b : Fin 4}
  {T : RegionTable (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
    (F.auxMarked ε a b) (Fin t × Bool) ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b))}

/-- The jumps on the two lenses of a band add up to an odd number at the loops of the two
families and are zero elsewhere. -/
theorem loopJump_lens_add (hT : F.IsAuxTable T) (hε20 : ε < 1 / 20) (hab : a < b) (i j : Fin t)
    (c : Fin 4) :
    (i ≠ j ∨ c ≠ a ∧ c ≠ b →
      F.loopJump ε i c (T.spread (Pi.single (j, true) 1)) +
        F.loopJump ε i c (T.spread (Pi.single (j, false) 1)) = 0) ∧
      (i = j → c = a ∨ c = b →
        Odd (F.loopJump ε i c (T.spread (Pi.single (j, true) 1)) +
          F.loopJump ε i c (T.spread (Pi.single (j, false) 1)))) := by
  classical
  have hy := abs_le.1 (abs_auxGraphs_le hε c (2 * π / 3))
  have hab' := lt_abs.1 (abs_auxGraphs_sub_gt hε hab.ne)
  have hsep : ∀ d, c ≠ d → ε / 3 < auxGraphs ε c (2 * π / 3) - auxGraphs ε d (2 * π / 3) ∨
      ε / 3 < auxGraphs ε d (2 * π / 3) - auxGraphs ε c (2 * π / 3) := fun d hd => by
    simpa only [neg_sub] using lt_abs.1 (abs_auxGraphs_sub_gt hε hd)
  have hval : ∀ s r, |r| ≤ ε / 10 →
      T.spread (Pi.single (j, s) 1) (F.loopPoint ε i r c) = if j = i ∧
        (if s then auxGraphs ε a (2 * π / 3) < auxGraphs ε c (2 * π / 3) + r ∧
            auxGraphs ε c (2 * π / 3) + r < auxGraphs ε b (2 * π / 3)
        else auxGraphs ε b (2 * π / 3) < auxGraphs ε c (2 * π / 3) + r ∧
            auxGraphs ε c (2 * π / 3) + r < auxGraphs ε a (2 * π / 3)) then 1 else 0 :=
    fun s r hr => by
    have hr' := abs_le.1 hr
    have hiff := F.band_mem_auxBand_lens_iff hε hε20 hab (i := i) (l := j) (u := 2 * π / 3)
      (y := auxGraphs ε c (2 * π / 3) + r) (abs_lt.2 ⟨by linarith, by linarith⟩) s
    rw [← hT.region (j, s)] at hiff
    by_cases h : F.loopPoint ε i r c ∈ T.region (j, s)
    · rw [T.spread_apply _ h, Pi.single_eq_same, if_pos (hiff.1 h)]
    · rw [if_neg (mt hiff.2 h), RegionTable.spread]
      split_ifs with h'
      · rw [Pi.single_eq_of_ne fun (he : h'.choose = (j, s)) => h (he ▸ h'.choose_spec)]
      · rfl
  have hpos : |ε / 10| ≤ ε / 10 := (abs_of_pos (by linarith : (0 : ℝ) < ε / 10)).le
  have hneg : |-(ε / 10)| ≤ ε / 10 := by rwa [abs_neg]
  simp only [TriangleFrame.loopJump, hval _ _ hpos, hval _ _ hneg, if_true, Bool.false_eq_true,
    if_false]
  constructor
  · intro h
    rcases eq_or_ne i j with rfl | hne
    · obtain ⟨ha, hb⟩ := h.resolve_left (fun h => h rfl)
      have := hsep a ha
      have := hsep b hb
      split_ifs <;> grind
    · simp [hne.symm]
  · rintro rfl (rfl | rfl) <;> rcases hab' with h' | h' <;> split_ifs <;> grind

/-- **The turn of one band**: the two lenses are turned against each other by the product of
the signs of the two families. -/
theorem jumpTurn_lens_mul (hT : F.IsAuxTable T) (hε20 : ε < 1 / 20) (hab : a < b)
    (u : Fin t → Fin 4 → ℤˣ) (j : Fin t) :
    jumpTurn F ε u (T.spread (Pi.single (j, true) 1)) *
      jumpTurn F ε u (T.spread (Pi.single (j, false) 1)) = u j a * u j b := by
  classical
  have hval : ∀ i c, u i c ^ (F.loopJump ε i c (T.spread (Pi.single (j, true) 1)) +
      F.loopJump ε i c (T.spread (Pi.single (j, false) 1))) =
        if i = j ∧ (c = a ∨ c = b) then u i c else 1 := fun i c => by
    obtain ⟨h0, h1⟩ := loopJump_lens_add F hT hε20 hab i j c
    split_ifs with h
    · obtain ⟨k, hk⟩ := h1 h.1 h.2
      rw [hk, zpow_add, zpow_mul, zpow_one, zpow_two, Int.units_mul_self, one_zpow, one_mul]
    · rw [h0 (by tauto), zpow_zero]
  simp only [jumpTurn, ← Finset.prod_mul_distrib, ← zpow_add, hval]
  rw [Finset.prod_eq_single j (fun i _ hi => Finset.prod_eq_one fun c _ => by simp [hi])
    fun h => absurd (Finset.mem_univ j) h]
  rw [Finset.prod_eq_mul a b hab.ne (fun c _ hc => by simp [hc.1, hc.2])
    (fun h => absurd (Finset.mem_univ a) h) fun h => absurd (Finset.mem_univ b) h]
  simp

variable [RiemannSurface S] [Nonempty S]

open scoped Classical in
/-- With the turn, the signed count of a lens is its count times the weight of the lens. -/
theorem lensSign_jumpTurn {hε8 : ε < 1 / 8} {hr : ε ≤ F.radius}
    {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
    {hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ} (hab : a ≠ b)
    {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (u : Fin t → Fin 4 → ℤˣ)
    {sg wt : ∀ y x, Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) J y x → ℤ}
    (hwt : ∀ y x d f, IsDomain (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
      d.1.1 f → wt y x d = (jumpTurn F ε u f : ℤ) * sg y x d)
    (y x : ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab).Generator) (n : Fin t × Bool) :
    lensSign (D := (F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab) T wt y x n =
      (jumpTurn F ε u (T.spread (Pi.single n 1)) : ℤ) *
        lensSign (D := (F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab) T sg y x n := by
  unfold lensSign
  rw [mul_finsum]
  refine finsum_congr fun d => ?_
  convert hwt y x d.1 _ d.2
  congr 3
  exact Subsingleton.elim _ _

/-- Four signs with opposite products cancel. -/
private theorem units_mul_add_eq_zero : ∀ {v v' p q : ℤˣ}, -(p * q) = v * v' →
    (v : ℤ) * p + (v' : ℤ) * q = 0 := by
  decide

open scoped Classical in
/-- **The three pairs of consecutive families at once.**  For units at the lenses of these pairs
there are signs of the bands and families such that the weighted lenses to each flip of their
tops cancel. -/
theorem exists_jumpTurn_lensSign_cancel (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius)
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
    {T : ∀ c : Fin 3, RegionTable (range ∘ F.auxFamilies hε hε' c.castSucc)
      (range ∘ F.auxFamilies hε hε' c.succ) (F.auxMarked ε c.castSucc c.succ) (Fin t × Bool)
      ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' c.castSucc c.succ))}
    (hT : ∀ c, F.IsAuxTable (T c))
    {J : Fin 3 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (sg : ∀ c : Fin 3, ∀ y x,
      Disc (F.auxFamilies hε hε' c.castSucc) (F.auxFamilies hε hε' c.succ) (J c) y x → ℤ)
    (hunit : ∀ (c : Fin 3) (y x : ((F.auxQuadruple hε hε' (hε20.trans (by norm_num)) hr hS
        hconn).pair c.castSucc c.succ (Fin.castSucc_lt_succ).ne).Generator) i s,
      IsFlip (T c) Sum.inl y.1 x.1 i →
        IsUnit (lensSign (D := (F.auxQuadruple hε hε' (hε20.trans (by norm_num)) hr hS
          hconn).pair c.castSucc c.succ (Fin.castSucc_lt_succ).ne) (T c) (sg c) y x (i, s))) :
    ∃ u : Fin t → Fin 4 → ℤˣ, ∀ (c : Fin 3)
      (top y : ((F.auxQuadruple hε hε' (hε20.trans (by norm_num)) hr hS hconn).pair c.castSucc
        c.succ (Fin.castSucc_lt_succ).ne).Generator) i,
      lowerCount (T c) Sum.inl top.1 = 0 → IsFlip (T c) Sum.inl top.1 y.1 i →
      (jumpTurn F ε u ((T c).spread (Pi.single (i, true) 1)) : ℤ) *
          lensSign (D := (F.auxQuadruple hε hε' (hε20.trans (by norm_num)) hr hS hconn).pair
            c.castSucc c.succ (Fin.castSucc_lt_succ).ne) (T c) (sg c) top y (i, true) +
        (jumpTurn F ε u ((T c).spread (Pi.single (i, false) 1)) : ℤ) *
          lensSign (D := (F.auxQuadruple hε hε' (hε20.trans (by norm_num)) hr hS hconn).pair
            c.castSucc c.succ (Fin.castSucc_lt_succ).ne) (T c) (sg c) top y (i, false) = 0 := by
  have hε4 : ε < 1 / 4 := by linarith
  have hε8 : ε < 1 / 8 := by linarith
  -- the turn that each pair asks for in each band
  let τ : Fin 3 → Fin t → ℤˣ := fun c i =>
    if h : ∃ z : ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair c.castSucc c.succ
        (Fin.castSucc_lt_succ).ne).Generator × ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair
          c.castSucc c.succ (Fin.castSucc_lt_succ).ne).Generator,
        lowerCount (T c) Sum.inl z.1.1 = 0 ∧ IsFlip (T c) Sum.inl z.1.1 z.2.1 i then
      -((hunit c h.choose.1 h.choose.2 i true h.choose_spec.2).unit *
        (hunit c h.choose.1 h.choose.2 i false h.choose_spec.2).unit)
    else 1
  refine ⟨fun i => ![1, τ 0 i, τ 0 i * τ 1 i, τ 0 i * τ 1 i * τ 2 i], fun c top y i h0 hflip => ?_⟩
  have hu : ∀ c : Fin 3, ![1, τ 0 i, τ 0 i * τ 1 i, τ 0 i * τ 1 i * τ 2 i] c.castSucc *
      ![1, τ 0 i, τ 0 i * τ 1 i, τ 0 i * τ 1 i * τ 2 i] c.succ = τ c i := by
    intro c
    have h2 : ∀ x y : ℤˣ, x * (x * y) = y := fun x y => by
      rw [← mul_assoc, Int.units_mul_self, one_mul]
    fin_cases c <;> simp [h2]
  have h : ∃ z : ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair c.castSucc c.succ
      (Fin.castSucc_lt_succ).ne).Generator × ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair
        c.castSucc c.succ (Fin.castSucc_lt_succ).ne).Generator,
      lowerCount (T c) Sum.inl z.1.1 = 0 ∧ IsFlip (T c) Sum.inl z.1.1 z.2.1 i :=
    ⟨(top, y), h0, hflip⟩
  have hd := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr c.castSucc
  obtain rfl : h.choose.1 = top := Subtype.ext ((hT c).eq_of_lowerCount_eq_zero hε4 hr
    Fin.castSucc_lt_succ hd h.choose.1.2 top.2 h.choose_spec.1 h0
    fun ha hb => absurd hb (by rw [Fin.castSucc_eq_zero_iff.1 ha]; decide))
  obtain rfl : h.choose.2 = y := Subtype.ext (LensTable.eq_of_points_eq
    (h.choose_spec.2.points_eq hflip
      ((hT c).choice hd h.choose.2.2).1 ((hT c).choice hd y.2).1))
  have key : (-((hunit c h.choose.1 h.choose.2 i true h.choose_spec.2).unit *
      (hunit c h.choose.1 h.choose.2 i false h.choose_spec.2).unit) : ℤˣ) = τ c i :=
    by simp only [τ]; rw [dif_pos h]
  have hmul := (jumpTurn_lens_mul F (hT c) hε20 Fin.castSucc_lt_succ
    (fun i => ![1, τ 0 i, τ 0 i * τ 1 i, τ 0 i * τ 1 i * τ 2 i]) i).trans (hu c)
  rw [← key] at hmul
  exact units_mul_add_eq_zero hmul.symm

end FloerTheory.SignedRectangles

end
