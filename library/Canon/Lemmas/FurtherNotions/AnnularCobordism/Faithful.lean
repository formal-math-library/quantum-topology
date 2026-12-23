/-
Morphisms of the dotted Temperley-Lieb category are determined by their dotted surfaces.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.AllDots
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Beside
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Independence

/-!
# Faithfulness

A linear functor from the dotted Temperley–Lieb category to the Bar-Natan category of the annulus
that sends the dot, the cup and the cap to their surfaces of revolution is faithful, over a field of
characteristic zero.  The morphisms that it sends to zero form an ideal which is stable under one
more strand on the left.  This ideal would contain a multiple of the parallel strands with a dot on
each, but the cylinder over the concentric circles with a dot on each component is not zero.

## Main definitions

* `FurtherNotions.AnnularCobordism.dottedCircles`: this cylinder.

## Main results

* `FurtherNotions.AnnularCobordism.cls_dottedCircles_ne_zero`: it is not zero.
* `FurtherNotions.AnnularCobordism.injective_of_genMor`: faithfulness.
-/

open Set TopologicalSpace Function FoamCat
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open Block DottedSurface

/-- The cylinder over the concentric circles with a dot on each component. -/
def dottedCircles : ∀ n : ℕ, DottedSurface (roundCurve n) (roundCurve n)
  | 0 => cylinder _
  | n + 1 => (dottedCircles n).beside.addDot (1, 1 / 2)
      ⟨Or.inl norm_one, mem_univ _, by norm_num, by norm_num⟩

/-- The cylinder with a dot on each component is, as a surface, the product of the concentric
circles with the line. -/
theorem carrier_dottedCircles (n : ℕ) : (dottedCircles n).carrier = circles n ×ˢ univ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext q
    have h1 : q ∈ (dottedCircles (n + 1)).carrier ↔
        ‖q.1‖ = 1 ∨ 1 < ‖q.1‖ ∧ radial (-1) q ∈ (dottedCircles n).carrier := Iff.rfl
    rw [h1, ih, mem_prod, and_iff_left (mem_univ _), mem_prod, and_iff_left (mem_univ _),
      mem_circles_succ]

/-- The dots lie on different circles. -/
theorem injOn_dots_dottedCircles (n : ℕ) :
    InjOn (fun q : ℂ × ℝ => ‖q.1‖) (dottedCircles n).dots := by
  induction n with
  | zero => exact injOn_empty _
  | succ n ih =>
    have h0 : ∀ q ∈ (dottedCircles n).dots, q.1 ≠ 0 := fun q hq =>
      ((dottedCircles n).dots_subset_slab hq).1
    have h1 : ∀ q ∈ (dottedCircles n).dots, ‖(radial 1 q).1‖ = ‖q.1‖ + 1 := fun q hq =>
      norm_radial (h0 q hq) (by positivity)
    have h2 : ∀ q ∈ (dottedCircles n).dots, 0 < ‖q.1‖ := fun q hq => norm_pos_iff.2 (h0 q hq)
    rintro p (rfl | ⟨p, hp, rfl⟩) q (rfl | ⟨q, hq, rfl⟩) h
    · rfl
    · have : ‖(1 : ℂ)‖ = ‖(radial 1 q).1‖ := h
      rw [h1 q hq, norm_one] at this
      linarith [h2 q hq]
    · have : ‖(radial 1 p).1‖ = ‖(1 : ℂ)‖ := h
      rw [h1 p hp, norm_one] at this
      linarith [h2 p hp]
    · have h : ‖(radial 1 p).1‖ = ‖(radial 1 q).1‖ := h
      rw [h1 p hp, h1 q hq] at h
      rw [ih hp hq (add_right_cancel h)]

variable {k : Type} [Field k]

/-- **The cylinder with a dot on each component is not zero.** -/
theorem cls_dottedCircles_ne_zero (n : ℕ) : cls k (dottedCircles n) ≠ 0 := by
  let α : Picture n n := picture (List.replicate n strand) 0 (by simp [strand]) (by simp [strand])
  have hα : ∀ p : ℂ, p ∈ α.carrier ↔ ∃ i < n, p.re = i + 1 := fun p =>
    mem_slice_replicate_strand.trans (exists_congr fun i => and_congr_right fun _ => by
      constructor <;> intro h <;> linarith)
  have hW : (dottedCircles n).carrier = revolve α.carrier := by
    rw [carrier_dottedCircles]
    ext q
    exact (and_iff_left (mem_univ _)).trans (hα (profile q)).symm
  -- a component contains a vertical line
  have hline : ∀ p ∈ α.carrier, ¬ IsCompact (connectedComponentIn α.carrier p) := fun p hp hK => by
    have h1 : IsPreconnected {q : ℂ | q.re = p.re} := by
      have : Convex ℝ {q : ℂ | q.re = p.re} := convex_hyperplane Complex.reLm.isLinear p.re
      exact this.isPreconnected
    have h2 : {q : ℂ | q.re = p.re} ⊆ connectedComponentIn α.carrier p :=
      h1.subset_connectedComponentIn rfl fun q hq => (hα q).2 (by
        rw [show q.re = p.re from hq]
        exact (hα p).1 hp)
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have h3 := hR _ (h2 (show (⟨p.re, |R| + 1⟩ : ℂ).re = p.re from rfl))
    have h4 := (Complex.abs_im_le_norm _).trans h3
    have h5 : |R| + 1 ≤ R := (le_abs_self _).trans h4
    linarith [le_abs_self R]
  -- the radius is constant on a component
  have hconst : ∀ p q : ℂ, q ∈ connectedComponentIn α.carrier p → q.re = p.re := fun p q hq => by
    refine isPreconnected_connectedComponentIn.constant_of_mapsTo
      (T := (fun i : ℕ => (i + 1 : ℝ)) '' Iio n) ((finite_Iio n).image _).isDiscrete
      Complex.continuous_re.continuousOn (fun x hx => ?_) hq
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨q, hq⟩))
    obtain ⟨i, hi, h⟩ := (hα x).1 (connectedComponentIn_subset _ _ hx)
    exact ⟨i, hi, h.symm⟩
  obtain ⟨φ, h1, -⟩ := exists_closing (k := k) hW hline fun p hp q hq h =>
    injOn_dots_dottedCircles n hp hq (hconst _ _ h).symm
  intro h0
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

open CategoryTheory FoamCat.DottedTL in
/-- **Faithfulness.**  Over a field of characteristic zero, a morphism of the dotted
Temperley–Lieb category is determined by its linear combination of dotted surfaces. -/
theorem injective_of_genMor [CharZero k]
    (F : ∀ n m : ℕ, (obj k n ⟶ obj k m) →ₗ[k] Mor k (roundCurve n) (roundCurve m))
    (hid : ∀ n, F n n (𝟙 _) = cls k (cylinder (roundCurve n)))
    (hcomp : ∀ {n m l : ℕ} (f : obj k n ⟶ obj k m) (g : obj k m ⟶ obj k l),
      F n l (f ≫ g) = comp _ _ _ (F n m f) (F m l g))
    (hgen : ∀ {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
      (hm : a + g.cod + b = m), F n m (gen g a b hn hm) = genMor k g a b hn hm) (n m : ℕ) :
    Injective (F n m) := by
  have hbeside : ∀ {n m : ℕ} (f : obj k n ⟶ obj k m),
      F (n + 1) (m + 1) (AnnularCob.beside f) = besideMap k n m (F n m f) := by
    intro n m f
    induction f using AnnularCob.hom_induction with
    | id n => rw [AnnularCob.beside_id, hid, hid, besideMap_cls, beside_cylinder]
    | zero n m => rw [AnnularCob.beside_zero, map_zero, map_zero, map_zero]
    | add n m f g hf hg => rw [AnnularCob.beside_add, map_add, map_add, map_add, hf, hg]
    | smul n m c f hf => rw [AnnularCob.beside_smul, map_smul, map_smul, map_smul, hf]
    | gen n n' m g a b hn hn' f hf =>
      rw [AnnularCob.beside_comp, AnnularCob.beside_gen g a b hn hn' (by omega) (by omega), hcomp,
        hcomp, besideMap_comp, hf, hgen, hgen, besideMap_genMor]
  have hdots : ∀ n, F n n (AnnularCob.allDots k n) = cls k (dottedCircles n) := by
    intro n
    induction n with
    | zero => exact hid 0
    | succ n ih =>
      rw [AnnularCob.allDots, hcomp, hbeside, ih, besideMap_cls, AnnularCob.dotAt, hgen, genMor,
        genSurface_dot 0 _ _ _ n.succ_pos]
      refine comp_dottedCylinder_left _ _ _ ?_ ?_
      · rintro ⟨q, hq, h⟩
        have h0 : q.1 ≠ 0 := ((dottedCircles n).dots_subset_slab hq).1
        have h1 : ‖(radial 1 q).1‖ = ‖(1 : ℂ)‖ := congrArg (fun q : ℂ × ℝ => ‖q.1‖) h
        rw [norm_radial h0 (by positivity), norm_one, add_eq_right, norm_eq_zero] at h1
        exact h0 h1
      · have e : (((0 : ℕ) + 1 : ℝ) : ℂ) = 1 := by simp
        rw [e]
        exact joinedIn_vertical fun _ _ => Or.inl norm_one
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  refine AnnularCob.eq_zero_of_ideal_of_allDots (Z := fun {n m} f => F n m f = 0) ?_ ?_ ?_ ?_ hf
  · intro n m p f g hg
    rw [hcomp, hg, map_zero]
  · intro n m p f g hf
    rw [hcomp, hf, map_zero, LinearMap.zero_apply]
  · intro n m f hf
    rw [hbeside, hf, map_zero]
  · intro n c hc
    rw [map_smul, hdots] at hc
    exact (smul_eq_zero.1 hc).resolve_right (cls_dottedCircles_ne_zero n)

end FurtherNotions.AnnularCobordism
