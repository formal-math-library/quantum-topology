/-
Lemmas only: signed counts of each multiplicity over the discs of a table of lenses.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Configurations
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.ExponentLevels
import Canon.Lemmas.FloerTheory.SignedRectangles.SymmetricLevels
import Canon.Lemmas.FloerAnalysis.SURG.Plus.LensOperators

/-!
# Signed loop operators of lenses

Give the discs of index one values in a commutative ring, for example signs, and times them the
value of a loop.  In a table of lenses a disc that avoids the basepoint has one lens as domain, so
in multiplicity zero the count is the sum over the lenses to the flips, each with the total value
of its discs.  So a loop that is zero on all lenses but one of a band, where it is a unit, flips
that band times a unit when every lens has a unit, as the signed labelled product needs.  When
the two lenses to each flip of a tuple of upper crossings cancel, no arrow leaves that tuple in
any multiplicity (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Section 9.1, with signs).

## Main definitions

* `FloerTheory.SignedRectangles.lensSign`: the total value of the discs of one lens.

## Main results

* `FloerTheory.SignedRectangles.levelCount_top_eq_zero`: the top is a cycle.
* `FloerTheory.SignedRectangles.isFlipped_loopLevels`: the loops flip one band at a time.
-/

open Set Function Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Isotopy
open FloerAnalysis.Degeneration (Gen Disc exponent exponent_apply existsUnique_mult)
open FloerAnalysis.Isotopy.LensTable (IsFlip IsLensPair lensExponent lensExponent_apply lensValue
  lowerCount)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.SignedRectangles

variable {R : Type*} [CommRing R] {D : PointedDiagram} {W : Set D.Surface} {ι C : Type*} [Fintype ι]
  {l : ℕ} {J : ℝ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}

open scoped Classical in
/-- The total value of the discs whose domain is one lens. -/
def lensSign (T : RegionTable (range ∘ D.lower) (range ∘ D.upper) W (ι × Bool) C)
    (sg : ∀ y x, Disc D.lower D.upper J y x → R) (y x : D.Generator) (n : ι × Bool) : R :=
  ∑ᶠ t : {t : Disc D.lower D.upper J y x //
    IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 (T.spread (Pi.single n 1))}, sg y x t.1

variable {T : RegionTable (range ∘ D.lower) (range ∘ D.upper) W (ι × Bool) C} {e : ι × Bool → C}
  {Λ : Type*} [CommRing Λ] {u : Fin l → Λ} {w : Fin l → D.Surface} {i₀ : Fin l}
  {sg : ∀ y x, Disc D.lower D.upper J y x → R}

open scoped Classical in
/-- **Without the basepoint a signed sum over the discs**, of a function of their exponents, is
the sum over the lenses to the flips of its values times those of the lenses. -/
theorem levelCount_zero_eq (h : IsLensPair T e u w i₀ J) (g : (Fin l →₀ ℕ) → R)
    (y x : D.Generator) :
    levelCount
        (fun t : Disc D.lower D.upper J y x => g (exponent D.lower D.upper w t.1.1) * sg y x t)
        (fun t m => IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i₀) t.1.1 m) 0 =
      ∑ i, if IsFlip T e y.1 x.1 i then
        ∑ s, g (lensExponent T w (i, s)) * lensSign T sg y x (i, s) else 0 := by
  set P := fun (n : ι × Bool) (t : Disc D.lower D.upper J y x) =>
    IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 (T.spread (Pi.single n 1))
  have hexp : ∀ n t, P n t → exponent D.lower D.upper w t.1.1 = lensExponent T w n :=
    fun n t hn => Finsupp.ext fun k => by
      rw [exponent_apply h.off ((hn _ (h.off k) _).2 rfl), lensExponent_apply, RegionTable.spread]
      split_ifs with hk hk' hk'
      · rw [T.region_eq hk.choose_spec hk', Pi.single_eq_same]
        rfl
      · rw [Pi.single_eq_of_ne fun he => hk' (by rw [← he]; exact hk.choose_spec)]
        rfl
      · exact absurd ⟨_, hk'⟩ hk
      · rfl
  have huniq : ∀ n n' t, P n t → P n' t → n = n' := fun n n' t hn hn' => by
    obtain ⟨p, hp⟩ := T.region_nonempty n
    have hpo := RegionTable.mem_offCurves (T.region_mem n) hp
    have h1 := (hn p hpo _).2 rfl
    rw [hn' p hpo, T.spread_apply _ hp, T.spread_apply _ hp, Pi.single_eq_same] at h1
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at h1
    exact one_ne_zero h1
  have hbase : ∀ n t, P n t →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i₀) t.1.1 0 := fun n t hn =>
    (hn _ (h.off i₀) _).2
      (T.spread_eq_zero _ h.base_mem (mem_connectedComponentIn (h.off i₀))).symm
  have hlens : ∀ t : Disc D.lower D.upper J y x,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i₀) t.1.1 0 →
        ∃ i s, P (i, s) t ∧ IsFlip T e y.1 x.1 i := fun t ht =>
    h.exists_lens t (by rw [exponent_apply h.off ht, Int.toNat_zero])
  have hflip : ∀ n t, P n t → IsFlip T e y.1 x.1 n.1 := fun n t hn => by
    obtain ⟨i, s, hdom, hfl⟩ := hlens t (hbase n t hn)
    rwa [huniq n (i, s) t hn hdom]
  have hPfin : ∀ n, {t | P n t}.Finite := fun n => by
    by_cases hn : IsFlip T e y.1 x.1 n.1
    · refine Set.finite_of_ncard_ne_zero ?_
      rw [← Nat.card_coe_set_eq]
      exact (h.odd y x n.1 n.2 hn).pos.ne'
    · exact Set.finite_empty.subset fun t ht => hn (hflip n t ht)
  have : ∀ n, Finite {t // P n t} := fun n => (hPfin n).to_subtype
  let ε : (Σ n : ι × Bool, {t // P n t}) ≃
      {t : Disc D.lower D.upper J y x //
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i₀) t.1.1 0} :=
    Equiv.ofBijective (fun t => ⟨t.2.1, hbase t.1 t.2.1 t.2.2⟩) ⟨fun ⟨n, t, ht⟩ ⟨n', t', ht'⟩ he =>
      by
        obtain rfl : t = t' := congrArg Subtype.val he
        obtain rfl := huniq n n' t ht ht'
        rfl,
      fun ⟨t, ht⟩ => by
        obtain ⟨i, s, hdom, -⟩ := hlens t ht
        exact ⟨⟨(i, s), t, hdom⟩, rfl⟩⟩
  have := fun n => Fintype.ofFinite {t // P n t}
  rw [levelCount, ← finsum_comp_equiv ε, finsum_eq_sum_of_fintype, Fintype.sum_sigma,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ s, ∑ t : {t // P (i, s) t},
      g (exponent D.lower D.upper w t.1.1.1) * sg y x t.1 =
        g (lensExponent T w (i, s)) * lensSign T sg y x (i, s) := fun s => by
    rw [lensSign, finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [hexp (i, s) t.1 t.2]
  refine (Finset.sum_congr rfl fun s _ => key s).trans ?_
  split_ifs with hi
  · rfl
  · refine Finset.sum_eq_zero fun s _ => ?_
    have : IsEmpty {t // P (i, s) t} := ⟨fun t => hi (hflip (i, s) t.1 t.2)⟩
    rw [lensSign, finsum_of_isEmpty, mul_zero]

open scoped Classical in
/-- **A tuple of upper crossings has no arrow** in any multiplicity when the two lenses to each of
its flips cancel. -/
theorem levelCount_top_eq_zero (h : IsLensPair T e u w i₀ J) {top : D.Generator}
    (h0 : lowerCount T e top.1 = 0)
    (hcancel : ∀ (y : D.Generator) i, IsFlip T e top.1 y.1 i →
      lensSign T sg top y (i, true) + lensSign T sg top y (i, false) = 0)
    (y : D.Generator) (n : ℤ) :
    levelCount (sg top y)
      (fun t m => IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i₀) t.1.1 m) n =
        0 := by
  have hbase : ∀ t : Disc D.lower D.upper J top y,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i₀) t.1.1 0 := fun t => by
    obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain t.1.1
    have hn := h.nonneg top y t f hf _ (h.off i₀)
    have hμ := LensTable.maslovIndex_eq_lowerCount h.injective h.quarter h.quarter_other h.k_eq
      (h.choice top) (h.choice y) t.1.2 hf (h.flat top y _ f hf)
    exact (hf _ (h.off i₀) _).2 (by omega)
  rcases eq_or_ne n 0 with rfl | hn
  · have key := levelCount_zero_eq (sg := sg) h (fun _ => 1) top y
    simp only [one_mul, Fintype.sum_bool] at key
    refine key.trans (Finset.sum_eq_zero fun i _ => ?_)
    split_ifs with hi
    · exact hcancel y i hi
    · rfl
  · have : IsEmpty {t : Disc D.lower D.upper J top y //
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i₀) t.1.1 n} :=
      ⟨fun t => hn ((existsUnique_mult t.1.1.1 (h.off i₀)).unique t.2 (hbase t.1))⟩
    exact finsum_of_isEmpty _

variable {a : ι → Fin l → R} {c : ι → Rˣ} {side : ι → Bool}

open scoped Classical in
/-- **A loop that sees one lens, with a unit, flips that band** times a unit, without the
basepoint. -/
theorem loopLevels_zero (h : IsLensPair T e u w i₀ J)
    (ha : ∀ i j s, lensValue T w (a i) (j, s) = if (j, s) = (i, side i) then (c i : R) else 0)
    (i : ι) (y x : D.Generator) :
    loopLevels D.lower D.upper w i₀ sg (a i) y x 0 =
      if IsFlip T e y.1 x.1 i then c i * lensSign T sg y x (i, side i) else 0 := by
  have hval : ∀ n, ∑ k, lensExponent T w n k • a i k = lensValue T w (a i) n := fun n =>
    Finset.sum_congr rfl fun k _ => by rw [lensExponent_apply]; split_ifs <;> simp
  refine (levelCount_zero_eq (sg := sg) h (fun ε => ∑ k, ε k • a i k) y x).trans ?_
  rw [Finset.sum_eq_single i
    (fun j _ hj => by simp only [hval, ha, Prod.mk.injEq, hj, false_and, if_false, zero_mul,
      Finset.sum_const_zero, ite_self]) fun hne => absurd (Finset.mem_univ i) hne]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  rw [Finset.sum_eq_single (side i) (fun s _ hne => by
      simp only [hval, ha, Prod.mk.injEq, hne, and_false, if_false, zero_mul])
    fun hne => absurd (Finset.mem_univ _) hne, hval, ha, if_pos rfl]

open scoped Classical in
/-- **The loops flip one band at a time** in a sector that the classes do not leave, in which
every lower crossing can be flipped up and the top is the only tuple of upper crossings. -/
theorem isFlipped_loopLevels (h : IsLensPair T e u w i₀ J)
    (hunit : ∀ (y x : D.Generator) i s, IsFlip T e y.1 x.1 i → IsUnit (lensSign T sg y x (i, s)))
    (ha : ∀ i j s, lensValue T w (a i) (j, s) = if (j, s) = (i, side i) then (c i : R) else 0)
    {X : Set D.Generator}
    (hclosed : ∀ x ∈ X, ∀ y : D.Generator,
      Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) → y ∈ X)
    {top : D.Generator} (htop : top ∈ X) (hmin : ∀ x ∈ X, lowerCount T e x.1 = 0 → x = top)
    (hgen : ∀ x ∈ X, ∀ i,
      (SymmetricProductSpace.points x.1).count (T.crossing (e (i, false)) : D.Surface) ≠ 0 →
        ∃ y ∈ X, IsFlip T e y.1 x.1 i) :
    IsFlipped (fun i => loopLevels D.lower D.upper w i₀ sg (a i)) (fun x => lowerCount T e x.1) top
      X := by
  refine ⟨htop, fun i x hx y hy n => ?_, fun i y _ x hle => ?_, fun x hx hne => ?_⟩
  · have : IsEmpty (Disc D.lower D.upper J x y) := ⟨fun t => hy (hclosed x hx y ⟨t.1.1⟩)⟩
    exact finsum_of_isEmpty _
  · rw [loopLevels_zero h ha,
      if_neg fun hf => by have := hf.lowerCount_eq h.injective; omega]
  · obtain ⟨i, hi⟩ : ∃ i, (SymmetricProductSpace.points x.1).count
        (T.crossing (e (i, false)) : D.Surface) ≠ 0 := by
      by_contra! h0
      exact hne (hmin x hx (Finset.sum_eq_zero fun i _ => h0 i))
    obtain ⟨y, hy, hflip⟩ := hgen x hx i hi
    refine ⟨i, y, hy, hflip.lowerCount_eq h.injective,
      c i * (hunit y x i (side i) hflip).unit, fun x' => ?_⟩
    rw [loopLevels_zero h ha]
    by_cases hx' : x' = x
    · subst hx'
      simp [hflip]
    · rw [if_neg hx', if_neg fun hf : IsFlip T e y.1 x'.1 i => hx' (Subtype.ext
        (LensTable.eq_of_points_eq (hf.points_eq hflip (h.choice x').1 (h.choice x).1)))]

end FloerTheory.SignedRectangles
