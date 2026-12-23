/-
Upright bands in a thick piece.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.Upright
import Canon.Lemmas.Skein.OpensRestrict

/-!
# Upright bands in a piece

A piece of a manifold is the product of a plane region with an interval.  The closed curves in the
plane region give bands which stand upright in the piece.

## Main definitions and results

* `FurtherNotions.KirbySlide.wideThick W`: the product of a plane region with the interval `(-2, 2)`.
* `FurtherNotions.KirbySlide.uprightBand P c`: the upright band over the closed curve `c`.
* `FurtherNotions.KirbySlide.IsPiece.isBandFamily`: upright bands over disjoint curves are a family of
  bands.
-/

open Set Function Filter Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbySlide

/-- The product of the plane region `W` with the interval `(-2, 2)`. -/
def wideThick (W : Opens ℂ) : Opens (ℂ × ℝ) where
  carrier := (W : Set ℂ) ×ˢ Ioo (-2) 2
  is_open' := W.isOpen.prod isOpen_Ioo

/-- A point lies in the product exactly if it lies over the plane region at a height of absolute
value less than `2`. -/
theorem mem_wideThick {W : Opens ℂ} {y : ℂ × ℝ} : y ∈ wideThick W ↔ y.1 ∈ W ∧ |y.2| < 2 := by
  rw [abs_lt]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {W : Opens ℂ}
  {P : ℂ × ℝ → M} {C : FramedLink I M} {n : ℕ}

/-- A piece of half the thickness, in coordinates of the double thickness. -/
theorem IsPiece.double (h : IsPiece P (thick W) C) :
    IsPiece (fun y => P (y.1, y.2 / 2)) (wideThick W) C := by
  let A : (ℂ × ℝ) →L[ℝ] ℂ × ℝ := (ContinuousLinearMap.fst ℝ ℂ ℝ).prod
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℂ ℝ)
  have hA : ∀ y, A y = (y.1, y.2 / 2) := fun y => by simp [A, div_eq_inv_mul]
  have hi : Injective A := fun y z h => by
    rw [hA, hA, Prod.mk.injEq] at h
    exact Prod.ext h.1 (by linarith [h.2])
  have e : (fun y : ℂ × ℝ => P (y.1, y.2 / 2)) = P ∘ A := funext fun y => congrArg P (hA y).symm
  rw [e]
  refine h.comp A.contDiff.contDiffOn (fun y _ => by rwa [A.fderiv]) hi.injOn fun y hy => ?_
  obtain ⟨h1, h2⟩ := mem_wideThick.1 hy
  rw [hA]
  exact mem_thick.2 ⟨h1, by rw [abs_div, abs_two]; linarith⟩

/-- The upright band over the closed curve `c` of the piece `P`. -/
def uprightBand (P : ℂ × ℝ → M) (c : ℝ → ℂ) (q : ℝ × ℝ) : M :=
  P (c q.1, widthClamp 1 q.2)

/-- The maps `c i` are disjoint simple closed curves in the plane region `W`, with parameters modulo
`1`. -/
structure IsLoopFamily (W : Opens ℂ) (c : Fin n → ℝ → ℂ) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (c i)
  mem : ∀ i s, c i s ∈ W
  add_one : ∀ i s, c i (s + 1) = c i s
  deriv_ne_zero : ∀ i s, deriv (c i) s ≠ 0
  exists_eq_add : ∀ i j s s', c i s = c j s' → i = j ∧ ∃ k : ℤ, s' = s + k

/-- **Upright bands.** -/
theorem IsPiece.isBandFamily [BoundarylessManifold I M] (h : IsPiece P (wideThick W) C)
    {c : Fin n → ℝ → ℂ} (hc : IsLoopFamily W c) :
    IsBandFamily I (fun i => uprightBand P (c i)) := by
  have hmem : ∀ (i : Fin n) (q : ℝ × ℝ), (c i q.1, widthClamp 1 q.2) ∈ wideThick W :=
    fun i q => mem_wideThick.2
      ⟨hc.mem i q.1, (abs_widthClamp_lt one_pos q.2).trans_eq one_add_one_eq_two⟩
  have hs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (c i q.1, widthClamp 1 q.2) := fun i =>
    ((hc.contDiff i).comp contDiff_fst).prodMk ((contDiff_widthClamp 1).comp contDiff_snd)
  have hid : ∀ t : ℝ, |t| ≤ 1 → widthClamp 1 t = t := fun t ht =>
    widthClamp_of_abs_le one_pos (by linarith)
  refine ⟨fun i => h.contMDiffOn.comp_contMDiff (hs i).contMDiff (hmem i), fun i s t => ?_,
    fun i s t ht => ?_, fun i j s t s' t' ht ht' e => ?_, fun _ _ _ _ =>
    BoundarylessManifold.isInteriorPoint⟩
  · simp only [uprightBand, hc.add_one]
  · have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℝ)
        (fun q : ℝ × ℝ => (c i q.1, widthClamp 1 q.2)) (s, t) :=
      ((hs i).differentiable (by simp) _).mdifferentiableAt
    have hP : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) I P (c i s, widthClamp 1 t) :=
      (h.contMDiffOn.contMDiffAt ((wideThick W).isOpen.mem_nhds
        (hmem i (s, t)))).mdifferentiableAt (by simp)
    have hd : HasDerivAt (widthClamp 1) 1 t := by
      refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |t| < 3 / 2 by linarith)] with x hx
      exact widthClamp_of_abs_le one_pos (by linarith [(show |x| < 3 / 2 from hx)])
    have hi : Injective (fderiv ℝ (fun q : ℝ × ℝ => (c i q.1, widthClamp 1 q.2)) (s, t)) := by
      refine injective_fderiv_of_hasDerivAt ((hs i).differentiable (by simp) _)
        ((((hc.contDiff i).differentiable (by simp)) s).hasDerivAt.prodMk
          (hasDerivAt_const s (widthClamp 1 t)))
        ((hasDerivAt_const t (c i s)).prodMk hd) fun a b h1 => ?_
      have h2 := congrArg Prod.fst h1
      have h3 := congrArg Prod.snd h1
      simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.snd_add, Prod.smul_snd,
        mul_zero, zero_add, smul_eq_mul, mul_one, Prod.fst_zero, Prod.snd_zero] at h2 h3
      exact ⟨(smul_eq_zero.1 h2).resolve_right (hc.deriv_ne_zero i s), h3⟩
    show Injective (mfderiv _ _ (P ∘ fun q : ℝ × ℝ => (c i q.1, widthClamp 1 q.2)) (s, t))
    rw [mfderiv_comp (s, t) hP hg, mfderiv_eq_fderiv]
    exact (h.injective_mfderiv _ (hmem i (s, t))).comp hi
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.injOn (hmem i (s, t)) (hmem j (s', t')) e)
    obtain ⟨h3, h4⟩ := hc.exists_eq_add i j s s' h1
    have h5 : widthClamp 1 t = widthClamp 1 t' := h2
    rw [hid t ht, hid t' ht'] at h5
    exact ⟨h3, h5, h4⟩

omit [TopologicalSpace M] in
/-- The points of upright bands. -/
theorem bandSet_uprightBand (P : ℂ × ℝ → M) (c : Fin n → ℝ → ℂ) :
    bandSet (fun i => uprightBand P (c i)) = P '' ((⋃ i, range (c i)) ×ˢ Icc (-1) 1) := by
  have hid : ∀ t : ℝ, |t| ≤ 1 → widthClamp 1 t = t := fun t ht =>
    widthClamp_of_abs_le one_pos (by linarith)
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨(c i s, t), ⟨mem_iUnion.2 ⟨i, s, rfl⟩, abs_le.1 ht⟩,
      by simp only [uprightBand, hid t ht]⟩
  · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
    exact ⟨i, s, t, abs_le.2 ht, by simp only [uprightBand, hid t (abs_le.2 ht)]⟩

end FurtherNotions.KirbySlide

end
