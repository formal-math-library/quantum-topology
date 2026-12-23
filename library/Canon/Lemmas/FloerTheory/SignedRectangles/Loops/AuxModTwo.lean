/-
Lemmas only: the map from the two tops of a pair modulo two.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.AuxSymmetric
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.UnitLensPaths

/-!
# The map out of the tops modulo two

In a signed auxiliary quadruple modulo two a loop takes a tuple to its flips in one band, and
passes through the triangles of each label of the second kind.  So without the basepoint those
into the top of `(0, 3)` come only from tops of `(0, 2)`, the identity of the two cuts at the
labels next to the base shows that from each of these two tops there is an odd number at some
label, and at that label the flips of the top go to those of the other by the identity (Ozsváth
and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Section 9.1).

## Main results

* `FloerTheory.SignedRectangles.IsSignedQuadruple.finsum_flips_comm`: the loops pass through.
* `FloerTheory.SignedRectangles.IsSignedQuadruple.exists_coeff_top_eq_one`: odd at each top.
* `FloerTheory.SignedRectangles.IsSignedQuadruple.coeff_flips_eq`: the identity on the flips.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
open FloerAnalysis.FlavourLevels (convolve)
open FloerAnalysis.Degeneration (Gen Disc)
open FloerAnalysis.Weighted (Triangle Rectangle coeff_mul_of_axes coeff_mul_of_lines coeff_finsum
  coeff_mul_single_zero)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.SignedRectangles

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {hε8 : ε < 1 / 8}
  {hr : ε ≤ F.radius} {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
  {Λ : Type*} [CommRing Λ] {U : Λ}
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}

variable {sg : ∀ (a b : Fin 4) (x y : Gen ((TriangleFrame.auxFamilies F hε hε') a)
    ((TriangleFrame.auxFamilies F hε hε') b)), Disc ((TriangleFrame.auxFamilies F hε hε') a)
    ((TriangleFrame.auxFamilies F hε hε') b) (J a b) x y → ZMod 2}
  {s₁ : ∀ (x : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      1)) (y : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε')
      2)) (v : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      2)),
    Triangle ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1)
        ((TriangleFrame.auxFamilies F hε hε') 2) K₁ x y v → ZMod 2}
  {s₂ : ∀ (x : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      2)) (y : Gen ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε')
      3)) (v : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      3)),
    Triangle ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 2)
        ((TriangleFrame.auxFamilies F hε hε') 3) K₂ x y v → ZMod 2}
  {s₃ : ∀ (x : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε')
      2)) (y : Gen ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε')
      3)) (v : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε')
      3)),
    Triangle ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2)
        ((TriangleFrame.auxFamilies F hε hε') 3) K₃ x y v → ZMod 2}
  {s₄ : ∀ (x : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      1)) (y : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε')
      3)) (v : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      3)),
    Triangle ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1)
        ((TriangleFrame.auxFamilies F hε hε') 3) K₄ x y v → ZMod 2}
  {r : ∀ (x : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1))
      (y : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2))
      (z : Gen ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3))
      (v : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 3)),
    Rectangle ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1)
        ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3) Jr x y z v
        → ZMod 2}
  {κ : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1) → ZMod
      2} {κ' : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1)
      → Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2) → ZMod
      2}
  {μ : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1) → ZMod
      2} {κ₂ : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 2)
      → ZMod 2}
  {κ₄ : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1) → ZMod
      2} {θη : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      1)} {θ : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε')
      2)}
  {θ' : Gen ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)}
  {N : ℕ}
  (h : IsSignedQuadruple F hε hε' hε8 hr hS hconn U sg s₁ s₂ s₃ s₄ r κ κ' μ κ₂ κ₄ θη θ θ' N)
  (hε20 : ε < 1 / 20)
  {T : RegionTable (range ∘ (TriangleFrame.auxFamilies F hε hε') 0)
      (range ∘ (TriangleFrame.auxFamilies F hε hε') 2) (F.auxMarked ε 0 2) (Fin t × Bool)
    ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' 0 2))}
  (hT : F.IsAuxTable T)
  {T' : RegionTable (range ∘ (TriangleFrame.auxFamilies F hε hε') 0)
      (range ∘ (TriangleFrame.auxFamilies F hε hε') 3) (F.auxMarked ε 0 3) (Fin t × Bool)
    ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' 0 3))}
  (hT' : F.IsAuxTable T')
  (hθ' : θ'.1 = F.topSecond ε)

omit [RiemannSurface S] [Nonempty S] in
/-- The tables of a pair have the same flips. -/
theorem isFlip_iff_of_isAuxTable {a b : Fin 4}
    {T₀ T₁ : RegionTable (range ∘ (TriangleFrame.auxFamilies F hε hε') a)
        (range ∘ (TriangleFrame.auxFamilies F hε hε') b) (F.auxMarked ε a b) (Fin t × Bool)
      ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b))}
    (h₀ : F.IsAuxTable T₀) (h₁ : F.IsAuxTable T₁) {y x : SymmetricProductSpace S (t + 1)}
    {i : Fin t} : IsFlip T₀ Sum.inl y x i ↔ IsFlip T₁ Sum.inl y x i := by
  refine forall_congr' fun c => ?_
  rw [show (T₀.crossing c : S) = T₁.crossing c by
    cases c <;> simp [h₀.crossing_band, h₁.crossing_band, h₀.crossing_meet, h₁.crossing_meet]]

omit [Nonempty S] in
/-- A flip into a flip of the top of `(0, 3)` starts at that top. -/
theorem eq_auxTop_of_flip (hr : ε ≤ F.radius) (hε20 : ε < 1 / 20)
    {T' : RegionTable (range ∘ (TriangleFrame.auxFamilies F hε hε') 0)
        (range ∘ (TriangleFrame.auxFamilies F hε hε') 3) (F.auxMarked ε 0 3) (Fin t × Bool)
      ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' 0 3))}
    (hT' : F.IsAuxTable T') {θW : Gen ((TriangleFrame.auxFamilies F hε hε') 0)
        ((TriangleFrame.auxFamilies F hε hε') 3)} (hθW : θW.1 = F.auxTopThird ε)
    {v' v : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 3)}
        {i j : Fin t}
    (hf : IsFlip T' Sum.inl v'.1 v.1 i) (hv : IsFlip T' Sum.inl θW.1 v.1 j) : v' = θW := by
  have hε4 : ε < 1 / 4 := by linarith
  have h0 : lowerCount T' Sum.inl θW.1 = 0 := hθW ▸ lowerCount_auxTuple_upper hT'
    ⟨_, (F.mem_auxMeets_iff hε hε' hε4 hr (by decide)).2 (Or.inl rfl)⟩
  exact Subtype.ext (hT'.eq_of_lowerCount_eq_zero hε4 hr (by decide)
    (F.isCurveFamily_auxFamilies hε hε' (by linarith) hr 0) v'.2 θW.2
    ((Nat.succ.inj ((hf.lowerCount_eq Sum.inl_injective).symm.trans
      (hv.lowerCount_eq Sum.inl_injective))).trans h0) h0 fun _ h32 => absurd h32 (by decide))

namespace IsSignedQuadruple

include h hε20 hT hT' hθ'

open scoped Classical in
/-- **The loops pass through the triangles of each label modulo two.** -/
theorem finsum_flips_comm (i : Fin t) (q : Gen ((TriangleFrame.auxFamilies F hε hε') 0)
    ((TriangleFrame.auxFamilies F hε hε') 2)) (v : Gen ((TriangleFrame.auxFamilies F hε hε') 0)
    ((TriangleFrame.auxFamilies F hε hε') 3)) (e : ℤ × ℤ) :
    ∑ᶠ q', (if IsFlip T Sum.inl q.1 q'.1 i then
        (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0)
        ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
        (TriangleFrame.auxPoints F ε)
        (auxBaseIndex t) s₂ (auxSteps t) q' θ' v 0).coeff e else 0) =
      ∑ᶠ v', (if IsFlip T' Sum.inl v'.1 v.1 i then
          (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0)
          ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
          (TriangleFrame.auxPoints F ε)
        (auxBaseIndex t) s₂ (auxSteps t) q θ' v' 0).coeff e else 0) := by
  have hε4 : ε < 1 / 4 := by linarith
  have hoff : ∀ j c i, (TriangleFrame.auxPoints F ε) j ∉ range ((TriangleFrame.auxFamilies F hε hε')
      c i) := fun j c => auxPoints_notMem_range hε8 hr j c
  have : Finite (Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      2)) :=
    ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair 0 2 (by decide)).finite_generator
  have : Finite (Gen ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε')
      3)) :=
    ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair 2 3 (by decide)).finite_generator
  have : Finite (Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      3)) :=
    ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair 0 3 (by decide)).finite_generator
  obtain ⟨T₀, hT₀, hl, hunit, -⟩ := h.lens 0 2 (by decide)
  obtain ⟨T₀', hT₀', hl', hunit', -⟩ := h.lens 0 3 (by decide)
  simp only [isFlip_iff_of_isAuxTable hT hT₀, isFlip_iff_of_isAuxTable hT' hT₀']
  obtain ⟨sideX, cX, hacX⟩ := exists_lensValue_auxLoopValues_eq (Λ := ZMod 2) F hT₀ hε20
    (by decide) (third := false) (Or.inl rfl)
  obtain ⟨sideW, cW, hacW⟩ := exists_lensValue_auxLoopValues_eq (Λ := ZMod 2) F hT₀' hε20
    (by decide) (third := false) (Or.inl rfl)
  have hEX := loopLevels_zero_mod_two (a := fun i => auxLoopValues false i) (c := fun _ => cX)
    (side := fun _ => sideX) hl hunit fun i j s => (hacX i j s).trans (by convert rfl)
  have hEW := loopLevels_zero_mod_two (a := fun i => auxLoopValues false i) (c := fun _ => cW)
    (side := fun _ => sideW) hl' hunit' fun i j s => (hacW i j s).trans (by convert rfl)
  have z02 := h.levels_eq_zero hε20 (a := 0) (b := 2) (Or.inl ⟨rfl, rfl⟩)
  have z03 := h.levels_eq_zero hε20 (a := 0) (b := 3) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have z23 := (h.lens 2 3 (by decide)).levelCount_eq_zero
    ((F.mem_auxMeets_iff hε hε' hε4 hr (by decide)).2 (Or.inl rfl)) (top := θ')
    (hθ'.trans (F.topSecond_eq_auxTuple ε))
  have key := convolve_loopLevels_labelledLevels (α := (TriangleFrame.auxFamilies F hε hε') 0)
      (β := (TriangleFrame.auxFamilies F hε hε') 2) (γ := (TriangleFrame.auxFamilies F hε hε') 3)
    (fun j c => ⟨hoff j 0 c, hoff j 2 c, hoff j 3 c⟩) (h.levels 0 2 (by decide))
    (h.levels 2 3 (by decide)) (h.levels 0 3 (by decide)) h.levels₂ 0 (h.leibniz₂ q v)
    (auxSteps t) (auxLoopValues false i) (fun x => h.label_eq_zero (by decide) q x)
    (fun y => h.label_eq_zero (by decide) θ' y) (fun x => h.label_eq_zero (by decide) x v)
    (fun x => z02 q x) z23 (fun x => z03 x v) e
  have hz : ∀ y, loopLevels ((TriangleFrame.auxFamilies F hε hε') 2)
      ((TriangleFrame.auxFamilies F hε hε') 3) (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
      (sg 2 3)
      (auxLoopValues false i : Fin (auxCount t) → ZMod 2) θ' y 0 = 0 :=
    fun y => loopLevels_auxLoop_eq_zero hε8 hr (by decide) (by decide) (h.levels 2 3 (by decide))
      i θ' y 0
  simp only [convolve_zero, hz, zero_mul, finsum_zero, mul_zero, add_zero] at key
  refine Eq.trans (finsum_congr fun q' => ?_) (key.trans (finsum_congr fun v' => ?_))
  · refine Eq.trans ?_ (congrArg (· * _) (hEX i q q').symm)
    split_ifs <;> first | contradiction | simp
  · refine Eq.trans (congrArg (_ * ·) (hEW i v' v)) ?_
    split_ifs <;> first | contradiction | simp

variable {θW : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
    3)} (hθW : θW.1 = F.auxTopThird ε)
include hθW

/-- **Into the top of `(0, 3)` the triangles come only from tops.** -/
theorem coeff_eq_zero_of_lowerCount_ne_zero {q : Gen ((TriangleFrame.auxFamilies F hε hε') 0)
    ((TriangleFrame.auxFamilies F hε hε') 2)}
    (hne : lowerCount T Sum.inl q.1 ≠ 0) (e : ℤ × ℤ) :
    (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
        2) ((TriangleFrame.auxFamilies F hε hε') 3) (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
        s₂ (auxSteps t) q θ' θW 0).coeff e =
      0 := by
  classical
  have hε4 : ε < 1 / 4 := by linarith
  have hd := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr 0
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨y', hy', hflip, -⟩ := hT.exists_flip hε4 hr hd q.2 hi
  have key := h.finsum_flips_comm hε20 hT hT' hθ' i ⟨y', hy'⟩ θW e
  rw [finsum_eq_single _ q fun q' hq' => if_neg fun hf => hq' (Subtype.ext (eq_of_points_eq
      (hf.points_eq hflip (hT.choice hd q'.2).1 (hT.choice hd q.2).1))),
    if_pos hflip] at key
  rw [key]
  refine finsum_eq_zero_of_forall_eq_zero fun v' => if_neg fun hf => ?_
  have h0 : lowerCount T' Sum.inl θW.1 = 0 := hθW ▸ lowerCount_auxTuple_upper hT'
    ⟨_, (F.mem_auxMeets_iff hε hε' hε4 hr (by decide)).2 (Or.inl rfl)⟩
  exact Nat.succ_ne_zero _ ((hf.lowerCount_eq Sum.inl_injective).symm.trans h0)

/-- **From each top an odd number of triangles go to the top of `(0, 3)`** at some label. -/
theorem exists_coeff_top_eq_one (hθη : θη.1 = F.auxTopFirst ε) (hθ : θ.1 = F.topFirst ε)
    {θN : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 3)}
        {k₀ l₀ : ℤ}
    (product_base : ∀ q, (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 1)
        ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
        (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₃ (auxSteps t)
      θ θ' q 0).coeff (k₀, 0) = open Classical in if q = θN then 1 else 0)
    (map_base : ∀ j, j = l₀ ∨ j = l₀ + 1 → (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0)
        ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 3)
        (TriangleFrame.auxPoints F ε)
      (auxBaseIndex t) s₄ (auxSteps t) θη θN θW 0).coeff (0, j) = 1)
    {X : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 2)}
        (hX0 : lowerCount T Sum.inl X.1 = 0) :
    ∃ e, (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0)
        ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
        (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₂ (auxSteps t) X θ' θW 0).coeff e =
      1 := by
  classical
  have hε4 : ε < 1 / 4 := by linarith
  have hε2 : ε < 1 / 2 := by linarith
  have hoff : ∀ j c i, (TriangleFrame.auxPoints F ε) j ∉ range ((TriangleFrame.auxFamilies F hε hε')
      c i) := fun j c => auxPoints_notMem_range hε8 hr j c
  have hnot := F.auxPoints_notMem hε hε' hε8 hr
  have hm := F.sum_auxSteps ε
  have hd := F.isCurveFamily_auxFamilies hε hε' hε2 hr
  have hfin : ∀ {a b : Fin 4}, a < b → Finite (Gen ((TriangleFrame.auxFamilies F hε hε') a)
      ((TriangleFrame.auxFamilies F hε hε') b)) := fun {a b} hab =>
    ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab.ne).finite_generator
  have := hfin (a := 0) (b := 1) (by decide)
  have := hfin (a := 1) (b := 2) (by decide)
  have := hfin (a := 2) (b := 3) (by decide)
  have := hfin (a := 0) (b := 2) (by decide)
  have := hfin (a := 1) (b := 3) (by decide)
  have := hfin (a := 0) (b := 3) (by decide)
  have hmeet : ∀ {a b : Fin 4}, a < b →
      F.squeezedTorus ε (auxMeetCoord a b) ∈ F.auxMeets hε hε' a b := fun hab =>
    (F.mem_auxMeets_iff hε hε' hε4 hr hab).2 (Or.inl rfl)
  obtain ⟨l, hl₀, hpar⟩ : ∃ l, (l = l₀ ∨ l = l₀ + 1) ∧
      (Even (k₀ + l) ↔ F.lowCrossing ε ∈ SymmetricProductSpace.points X.1) := by
    by_cases h0 : Even (k₀ + l₀) ↔ F.lowCrossing ε ∈ SymmetricProductSpace.points X.1
    · exact ⟨l₀, Or.inl rfl, h0⟩
    · refine ⟨l₀ + 1, Or.inr rfl, ?_⟩
      rw [← add_assoc, Int.even_add_one]
      tauto
  have key := labelledLevels_assoc (α := (TriangleFrame.auxFamilies F hε hε') 0)
      (β := (TriangleFrame.auxFamilies F hε hε') 1) (γ := (TriangleFrame.auxFamilies F hε hε') 2)
      (δ := (TriangleFrame.auxFamilies F hε hε') 3)
    (fun i c => ⟨hoff i 0 c, hoff i 1 c, hoff i 2 c, hoff i 3 c⟩)
    (h.levels 0 1 (by decide)) (h.levels 1 2 (by decide)) (h.levels 2 3 (by decide))
    (h.levels 0 3 (by decide)) h.levels₁ h.levels₂ h.levels₃ h.levels₄ h.levels_rect (n := 0)
      (Int.natCast_nonneg N)
    (h.assoc θW) (auxSteps t) (fun x => h.label_eq_zero (by decide) θη x)
    (fun y => h.label_eq_zero (by decide) θ y) (fun z => h.label_eq_zero (by decide) θ' z)
    (fun x => h.label_eq_zero (by decide) x θW)
    ((h.lens 0 1 (by decide)).levelCount_eq_zero (hmeet (by decide)) (top := θη) hθη)
    ((h.lens 1 2 (by decide)).levelCount_eq_zero (hmeet (by decide)) (top := θ)
      (hθ.trans (F.topFirst_eq_auxTuple ε)))
    ((h.lens 2 3 (by decide)).levelCount_eq_zero (hmeet (by decide)) (top := θ')
      (hθ'.trans (F.topSecond_eq_auxTuple ε)))
    fun x => h.levels_eq_zero hε20 (a := 0) (b := 3) (Or.inr (Or.inl ⟨rfl, rfl⟩)) x θW
  have haxes : ∀ q, (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 1)
      ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
      (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₃ (auxSteps t)
        θ θ' q 0 * labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0)
            ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 3)
            (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₄ (auxSteps t)
        θη q θW 0).coeff (k₀, l) =
      if q = θN then 1 else 0 := fun q => by
    rw [coeff_mul_of_axes (fun e he => ?_) fun e he => ?_, product_base]
    rotate_left
    · have := (h.levels₃ θ θ' q).finite 0
      obtain ⟨d, rfl⟩ := exists_of_coeff_labelledLevels_ne_zero he
      exact F.sum_triangleExponent_upper hm hε hε' hε2 hr hnot d.1.1
        fun j r hj => (h.levels₃ θ θ' q).nonneg j d r hj
    · have := (h.levels₄ θη q θW).finite 0
      obtain ⟨d, rfl⟩ := exists_of_coeff_labelledLevels_ne_zero he
      exact F.sum_triangleExponent_middle hm hε hε' hε2 hr hnot d.1.1
        fun j r hj => (h.levels₄ θη q θW).nonneg j d r hj
    split_ifs with hq
    · rw [hq, map_base l hl₀, one_mul]
    · rw [zero_mul]
  have key' := congrArg (fun u => AddMonoidAlgebra.coeff u (k₀, l)) key
  simp only [convolve_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at key'
  rw [mul_comm (AddMonoidAlgebra.single 0 _), coeff_mul_single_zero,
    coeff_finsum (Set.toFinite _), coeff_finsum (Set.toFinite _), finsum_congr haxes,
    finsum_eq_single _ θN fun q hq => if_neg hq, if_pos rfl,
    (show ∀ z : ZMod 2, IsUnit z → z = 1 from fun z hz => by
      have := hz.ne_zero
      revert z
      decide) _ h.isUnit_μ, mul_one] at key'
  obtain ⟨q, hq⟩ : ∃ q, (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0)
      ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2)
      (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₁ (auxSteps t)
      θη θ q 0 * labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0)
          ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
          (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₂ (auxSteps t)
        q θ' θW 0).coeff (k₀, l) ≠ 0 := by
    by_contra! h0
    rw [finsum_eq_zero_of_forall_eq_zero h0] at key'
    exact absurd key' (by decide)
  rw [coeff_mul_of_lines (a := 0) (b := F.sectorLabel ε q) (fun e he => ?_)
    fun e he => ?_] at hq
  rotate_left
  · have := (h.levels₁ θη θ q).finite 0
    obtain ⟨d, rfl⟩ := exists_of_coeff_labelledLevels_ne_zero he
    exact F.sum_triangleExponent_longitude hm hε hε' hε2 hr hnot d.1.1
      fun j r hj => (h.levels₁ θη θ q).nonneg j d r hj
  · have := (h.levels₂ q θ' θW).finite 0
    obtain ⟨d, rfl⟩ := exists_of_coeff_labelledLevels_ne_zero he
    exact F.sum_triangleExponent_meridian hm hε hε' hε4 hr hnot d.1.1
      fun j r hj => (h.levels₂ q θ' θW).nonneg j d r hj
  split_ifs at hq with hev
  · have hne := right_ne_zero_of_mul hq
    have hq0 : lowerCount T Sum.inl q.1 = 0 := by_contra fun h0 => hne
      (h.coeff_eq_zero_of_lowerCount_ne_zero hε20 hT hT' hθ' hθW h0 _)
    obtain rfl : q = X := Subtype.ext (hT.eq_of_lowerCount_eq_zero hε4 hr (by decide) (hd 0)
      q.2 X.2 hq0 hX0 fun _ _ => by
        rw [← hpar, ← F.even_sectorLabel_iff ε q.1, zero_add]
        rw [sub_zero, Int.even_sub] at hev
        exact hev.symm)
    exact ⟨_, (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hne⟩
  · exact absurd rfl hq

open scoped Classical in
/-- **The flips of a top of `(0, 2)` go to those of the other top by its count.** -/
theorem coeff_flips_eq {X y : Gen ((TriangleFrame.auxFamilies F hε hε') 0)
    ((TriangleFrame.auxFamilies F hε hε') 2)} {v : Gen ((TriangleFrame.auxFamilies F hε hε') 0)
    ((TriangleFrame.auxFamilies F hε hε') 3)} {i j : Fin t}
    (hy : IsFlip T Sum.inl X.1 y.1 i) (hv : IsFlip T' Sum.inl θW.1 v.1 j) (e : ℤ × ℤ) :
    (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
        2) ((TriangleFrame.auxFamilies F hε hε') 3) (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
        s₂ (auxSteps t) y θ' v 0).coeff e =
      if i = j then (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0)
          ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
          (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₂ (auxSteps t)
        X θ' θW 0).coeff e else 0 := by
  have hd := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr 0
  have key := h.finsum_flips_comm hε20 hT hT' hθ' i X v e
  rw [finsum_eq_single _ y fun q' hq' => if_neg fun hf => hq' (Subtype.ext (eq_of_points_eq
      (hf.points_eq hy (hT.choice hd q'.2).1 (hT.choice hd y.2).1))), if_pos hy,
    finsum_eq_single _ θW fun v' hv' => if_neg fun hf =>
      hv' (eq_auxTop_of_flip hr hε20 hT' hθW hf hv)] at key
  rw [key]
  exact ite_congr (propext ⟨fun hf => IsFlip.band_unique
    (D := (F.auxQuadruple hε hε' hε8 hr hS hconn).pair 0 3 (by decide))
    Sum.inl_injective hf hv, fun e => e ▸ hv⟩)
    (fun _ => rfl) fun _ => rfl

end IsSignedQuadruple

end FloerTheory.SignedRectangles

end
