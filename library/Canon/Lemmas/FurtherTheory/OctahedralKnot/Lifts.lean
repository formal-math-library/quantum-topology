/-
The lifts of placed straightened tetrahedra and their ideal vertices.
-/
import Canon.Lemmas.FurtherTheory.OctahedralKnot.Cells
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CuspCoordinates
import Canon.Lemmas.ThreeDIndex.LiftTorsor
import Canon.Lemmas.Hyperbolic.IdealVertex

/-!
# Lifts of placed tetrahedra

The placed straightened tetrahedra and their translates are the lifts of a triangulation to
hyperbolic space.  Near a truncation triangle a straightened point tends to the point at infinity
of the null vector of that vertex.

## Main results

* `Hyperbolic.tendsto_idealPoint`: limits at infinity in the coordinates of the sheet.
* `TuraevViro.IdealDeveloping.existsUnique_deckMap`: every lift is a translate.
* `TuraevViro.IdealDeveloping.hasIdealVertices_of_deckMap`: its ideal vertices.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold
open UpperHalfSpace (minkowskiPairing minkowskiPairing_smul_left minkowskiPairing_smul_right)
open Hyperbolic Hyperbolic.UpperHalfSpace
open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping
open scoped OnePoint

namespace FurtherTheory.OctahedralKnot

/-- Points of the sheet that shrink to a null vector of the future tend to its point at
infinity. -/
theorem tendsto_idealPoint {α : Type*} {l : Filter α} {X : α → Hyperbolic.UpperHalfSpace} {r : α → ℝ}
    {v : Fin 4 → ℝ} (hv0 : 0 < v 0) (hr0 : ∀ᶠ x in l, 0 < r x)
    (hr : Tendsto r l (𝓝 0)) (hX : Tendsto (fun x => r x • sheetVector (X x)) l (𝓝 v)) :
    Tendsto X l (idealNhds (idealPoint v)) := by
  have hi : ∀ i, Tendsto (fun x => (r x • sheetVector (X x)) i) l (𝓝 (v i)) := fun i =>
    ((continuous_apply i).tendsto v).comp hX
  have hw : Tendsto (fun x => r x / (X x).t) l (𝓝 (v 0 - v 3)) := by
    refine ((hi 0).sub (hi 3)).congr fun x => ?_
    rw [← mul_one_div, ← (IdealDeveloping.planeWeight_sheetVector (X x)).1, IdealDeveloping.planeWeight]
    simp [mul_sub]
  rcases eq_or_ne (v 0) (v 3) with e | e
  · rw [idealPoint, if_pos e, tendsto_idealNhds_infty_iff, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    have hsum : Tendsto (fun x => (r x • sheetVector (X x)) 0 + (r x • sheetVector (X x)) 3) l
        (𝓝 (2 * v 0)) := by
      have := (hi 0).add (hi 3)
      rwa [← e, ← two_mul] at this
    -- the square of the norm is the quotient of the two null coordinates
    have hq : Tendsto (fun x => ((r x • sheetVector (X x)) 0 + (r x • sheetVector (X x)) 3) *
        (r x / (X x).t)⁻¹) l atTop := by
      refine hsum.pos_mul_atTop (by linarith) (Tendsto.inv_tendsto_nhdsGT_zero ?_)
      refine tendsto_nhdsWithin_iff.2 ⟨by rwa [e, sub_self] at hw, ?_⟩
      filter_upwards [hr0] with x hx
      exact div_pos hx (X x).t_pos
    refine tendsto_atTop_mono' l ?_ ((Real.tendsto_sqrt_atTop.comp hq).atTop_div_const
      (show (0 : ℝ) < 2 by norm_num))
    filter_upwards [hr0] with x hx
    have hs : sheetVector (X x) = ![((X x).z.re ^ 2 + (X x).z.im ^ 2 + (X x).t ^ 2 + 1) /
        (2 * (X x).t), (X x).z.re / (X x).t, (X x).z.im / (X x).t,
        ((X x).z.re ^ 2 + (X x).z.im ^ 2 + (X x).t ^ 2 - 1) / (2 * (X x).t)] := rfl
    have hval : ((r x • sheetVector (X x)) 0 + (r x • sheetVector (X x)) 3) * (r x / (X x).t)⁻¹ =
        ‖(X x).z‖ ^ 2 + (X x).t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have := (X x).t_pos
      simp [hs]
      field_simp
      ring
    have h1 : ‖(X x).z‖ ≤ ‖((X x).z, (X x).t)‖ := norm_fst_le _
    have h2 : (X x).t ≤ ‖((X x).z, (X x).t)‖ :=
      (le_abs_self _).trans (norm_snd_le ((X x).z, (X x).t))
    simp only [Function.comp_apply, hval]
    rw [div_le_iff₀ two_pos, Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg (X x).z, (X x).t_pos]
  · have hne : v 0 - v 3 ≠ 0 := sub_ne_zero.2 e
    rw [idealPoint, if_neg e, tendsto_idealNhds_coe_iff]
    refine Tendsto.prodMk_nhds ?_ ?_
    · have hm : Tendsto (fun x => (⟨(r x • sheetVector (X x)) 1, (r x • sheetVector (X x)) 2⟩ : ℂ))
          l (𝓝 ⟨v 1, v 2⟩) := by
        have := (Complex.continuous_ofReal.tendsto _).comp (hi 1)
        have := this.add (((Complex.continuous_ofReal.tendsto _).comp (hi 2)).mul_const Complex.I)
        simpa [Complex.mk_eq_add_mul_I, Function.comp_def] using this
      have hd := hm.div ((Complex.continuous_ofReal.tendsto _).comp hw) (by exact_mod_cast hne)
      rw [show (⟨v 1 / (v 0 - v 3), v 2 / (v 0 - v 3)⟩ : ℂ) =
          (⟨v 1, v 2⟩ : ℂ) / ((v 0 - v 3 : ℝ) : ℂ) by
        apply Complex.ext <;> simp only [Complex.div_ofReal_re, Complex.div_ofReal_im]]
      refine hd.congr' ?_
      filter_upwards [hr0] with x hx
      have hm' : (⟨(r x • sheetVector (X x)) 1, (r x • sheetVector (X x)) 2⟩ : ℂ) =
          (r x : ℂ) * ((X x).z / ((X x).t : ℂ)) := by
        rw [← (IdealDeveloping.planeWeight_sheetVector (X x)).2, IdealDeveloping.planeMoment]
        apply Complex.ext <;> simp
      have ht : ((X x).t : ℂ) ≠ 0 := by exact_mod_cast (X x).t_pos.ne'
      have hrx : (r x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      simp only [Pi.div_apply, Function.comp_apply, hm', Complex.ofReal_div]
      field_simp
    · have := hr.div hw hne
      rw [zero_div] at this
      refine this.congr' ?_
      filter_upwards [hr0] with x hx
      simp only [Pi.div_apply]
      field_simp

end FurtherTheory.OctahedralKnot

namespace FurtherTheory.OctahedralKnot

variable {E : Fin 4 → Fin 4 → ℝ} (hE : IsDecoration E)

/-- **A straightened point near a truncation triangle tends to the point of its vertex.** -/
theorem tendsto_straighten (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) {a : Fin 4}
    {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) (hya : y a = 2 / 3)
    (hfv : 0 < linearOf f (E a) 0) :
    Tendsto (fun x : OpenTruncated => f (straighten hE x)) (comap Subtype.val (𝓝 y))
      (idealNhds (idealPoint (linearOf f (E a)))) := by
  set φ : Fin 4 → (Fin 4 → ℝ) → ℝ := fun b x =>
    if b = a then 1 else x b / (2 / 3 - x b) * ((2 / 3 - x a) / x a)
  set u : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x => ∑ b, φ b x • linearOf f (E b)
  have hle : ∀ b ≠ a, y b ≤ 1 / 3 := fun b hb => by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := y) (Finset.subset_univ {a, b})
      fun c _ _ => hy.1 c
    rw [Finset.sum_pair hb.symm, hy.2, hya] at h
    linarith
  have hφ : ∀ b, ContinuousAt (φ b) y := fun b => by
    simp only [φ]
    split_ifs with hb
    · exact continuousAt_const
    · have := hle b hb
      exact ((continuous_apply b).continuousAt.div
        (continuousAt_const.sub (continuous_apply b).continuousAt) (fun h => by
          simp only [Pi.sub_apply] at h
          linarith)).mul
        ((continuousAt_const.sub (continuous_apply a).continuousAt).div
          (continuous_apply a).continuousAt (by rw [hya]; norm_num))
  have huy : u y = linearOf f (E a) := by
    simp [u, φ, hya, ite_smul]
  have hu : ContinuousAt u y :=
    tendsto_finsetSum _ fun b _ => ((hφ b).smul continuousAt_const).tendsto
  have hq : ContinuousAt (fun x => √(minkowskiPairing (u x) (u x))) y := by
    have hP : Continuous fun v : Fin 4 → ℝ => √(minkowskiPairing v v) := by
      simp only [minkowskiPairing]
      fun_prop
    exact hP.continuousAt.comp hu
  have hnull : minkowskiPairing (linearOf f (E a)) (linearOf f (E a)) = 0 := by
    rw [minkowskiPairing_linearOf, hE.null]
  have hev : ∀ᶠ x : OpenTruncated in comap Subtype.val (𝓝 y), 1 / 2 < x.1 a :=
    (eventually_comap.2 (((continuous_apply a).continuousAt.eventually
      (eventually_gt_nhds (show (1 / 2 : ℝ) < y a by rw [hya]; norm_num))).mono
        fun z hz x hx => hx ▸ hz))
  -- the combination is a positive multiple
  have hkey : ∀ x : OpenTruncated, 1 / 2 < x.1 a →
      0 < minkowskiPairing (u x.1) (u x.1) ∧
        √(minkowskiPairing (u x.1) (u x.1)) • sheetVector (f (straighten hE x)) = u x.1 := by
    intro x hx
    set s := (2 / 3 - x.1 a) / x.1 a
    have hs : 0 < s := div_pos (by linarith [x.2.2 a]) (by linarith)
    have hux : u x.1 = s • linearOf f (combination E x) := by
      simp only [u, φ, combination, map_sum, map_smul, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      split_ifs with hb
      · subst hb
        have := x.2.2 b
        have h1 : 2 / 3 - x.1 b ≠ 0 := by linarith
        have h2 : x.1 b ≠ 0 := by linarith
        simp only [s, weight]
        rw [div_mul_div_cancel₀ h2, div_self h1]
      · rw [weight]; ring
    have hc := combination_sq_pos hE x
    have hq : minkowskiPairing (u x.1) (u x.1) =
        s * s * minkowskiPairing (combination E x) (combination E x) := by
      rw [hux, minkowskiPairing_smul_left, minkowskiPairing_smul_right, minkowskiPairing_linearOf,
        mul_assoc]
    refine ⟨hq ▸ mul_pos (mul_pos hs hs) hc, ?_⟩
    rw [hq, Real.sqrt_mul (mul_self_nonneg s), Real.sqrt_mul_self hs.le, mul_smul, hux,
      ← linearOf_sheetVector, sheetVector_straighten, map_smul,
      smul_inv_smul₀ (Real.sqrt_pos.2 hc).ne']
  refine tendsto_idealPoint (r := fun x : OpenTruncated => √(minkowskiPairing (u x.1) (u x.1)))
    hfv (hev.mono fun x hx => Real.sqrt_pos.2 (hkey x hx).1) ?_ ?_
  · have := hq.tendsto.comp (tendsto_comap (f := (Subtype.val : OpenTruncated → Fin 4 → ℝ)))
    rwa [huy, hnull, Real.sqrt_zero] at this
  · refine (huy ▸ hu.tendsto.comp (tendsto_comap (f := (Subtype.val : OpenTruncated → Fin 4 → ℝ))) :
      Tendsto _ _ (𝓝 (linearOf f (E a)))).congr' (hev.mono fun x hx => (hkey x hx).2.symm)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {z : T.Tet → ℂ} {hI : ∀ t a, T.ideal t a} {F : FittedDecoration T z}
  {S₀ : CompleteStructure (InteriorSpace T)} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

/-- The map `L` is the translate by `g` of the placed straightened tetrahedron. -/
def IsDeckMap (F : FittedDecoration T z)
    (G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (L : T.Lift S)
    (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) : Prop :=
  g ∈ S.Γ ∧ ∀ x : puncturedTetrahedron,
    L.map x = g (G L.tet (straighten (F.isDecoration L.tet) ⟨x.1, x.2⟩))

variable (hG : IsPlacement hI F S₀ G) (hproj : ∀ p, (S.proj p : M) = (S₀.proj p : M))
include hG hproj

/-- Every translate of a placed tetrahedron is a lift. -/
theorem exists_isDeckMap {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hg : g ∈ S.Γ) (t : T.Tet) : ∃ L : T.Lift S, L.tet = t ∧ IsDeckMap F G L g := by
  refine ⟨⟨t, ⟨fun x => g (G t (straighten (F.isDecoration t) ⟨x.1, x.2⟩)),
    g.continuous.comp ((G t).continuous.comp ((continuous_straighten _).comp
      (continuous_subtype_val.subtype_mk _)))⟩, fun x => ?_⟩, rfl, hg, fun x => rfl⟩
  show (S.proj (g _) : M) = _
  rw [S.proj_apply_of_mem hg, hproj, hG]
  rfl

/-- **Every lift is one translate of a placed tetrahedron.** -/
theorem existsUnique_deckMap (L : T.Lift S) : ∃! g, IsDeckMap F G L g := by
  obtain ⟨L₁, h₁, -, hmap⟩ := exists_isDeckMap hG hproj S.Γ.one_mem L.tet
  obtain ⟨g, ⟨hg, hgx⟩, huniq⟩ := L₁.existsUnique_deck L h₁.symm
  have e : ∀ x, L₁.map x = G L.tet (straighten (F.isDecoration L.tet) ⟨x.1, x.2⟩) := fun x => by
    have : ∀ t, L₁.tet = t → L₁.map x = G t (straighten (F.isDecoration t) ⟨x.1, x.2⟩) := by
      rintro t rfl
      exact hmap x
    exact this _ h₁
  exact ⟨g, ⟨hg, fun x => (hgx x).trans (by rw [e])⟩,
    fun g' hg' => huniq g' ⟨hg'.1, fun x => (hg'.2 x).trans (by rw [e])⟩⟩

omit hG hproj in
/-- **The ideal vertices of a translate** are the points of its placed null vectors. -/
theorem hasIdealVertices_of_deckMap {L : T.Lift S}
    {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (h : IsDeckMap F G L g) :
    L.HasIdealVertices fun a => idealPoint (linearOf g (linearOf (G L.tet) (F.vec L.tet a))) := by
  intro a y hy hya
  have hd := F.isDecoration L.tet
  have hpos : 0 < linearOf (g * G L.tet) (F.vec L.tet a) 0 :=
    linearOf_zero_pos _ (hd.null a) (hd.future a)
  have := tendsto_straighten hd (g * G L.tet) hy hya hpos
  rw [linearOf_mul, LinearMap.comp_apply] at this
  refine Tendsto.congr (fun x => (h.2 x).symm) ?_
  exact this.comp (tendsto_comap_iff.2 tendsto_comap)

end FurtherTheory.OctahedralKnot

end
