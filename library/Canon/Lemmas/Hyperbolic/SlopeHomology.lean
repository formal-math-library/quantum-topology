/-
The slopes of a cusp in the first homology of its horospherical torus.
-/
import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Hyperbolic.CuspSlope
import Canon.Lemmas.Hyperbolic.CuspTorus
import Canon.Lemmas.Hyperbolic.PinchedFilling.ModelFilling
import Canon.Lemmas.Hyperbolic.SlopeGeodesic
import Canon.Lemmas.Manifold3.SeifertFibred.BoundaryHomology

/-!
# Slopes as homology classes

The slope `p m + q l` of a cusp is a class in the first homology of the boundary torus.  The
library writes it as an element of the group of the cusp.  The two agree: a closed curve of the
horospherical torus, with a lift to the horosphere that the element `γ` of the group moves forward
by one turn, has the class `p μ + q l` exactly when `γ` is the slope `(p, q)`.

## Main results

* `Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem.exists_homeomorph_horotorus`:
  coordinates of the torus in which the meridian and the longitude are the two circles.
* `Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem.exists_eq_slope_iff_homologyOne_map`:
  the slopes are the classes `p μ + q l`.
-/

open CategoryTheory Set

noncomputable section

namespace Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem

open SlopeGeodesic TorusCircle

variable {X : Type} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {B : S.CuspBasis k}
  {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}

/-- The horospherical torus of a cusp is the product of two circles, which run along the
translation vectors of the meridian and the longitude. -/
theorem exists_homeomorph_horotorus (hg : B.IsHoroballSystem g) (i : Fin k) {a b : ℂ}
    (hli : LinearIndependent ℝ ![a, b])
    (hm : ∀ p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift a p)
    (hl : ∀ p, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift b p) :
    ∃ e : Circle × Circle ≃ₜ S.horotorus hg i, ∀ x y : ℝ,
      (e (Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)) : X) =
        S.proj (g i • UpperHalfSpace.mk (x * a + y * b) 1 one_pos) := by
  have := S.metrizableSpace
  obtain ⟨G, hG, -, hGf⟩ := exists_isClosedEmbedding_torus_prod_Ici (B.meridian i).2
    (B.longitude i).2 hm hl hli fun p q hp hq h => by
      obtain ⟨x, y, rfl⟩ := exists_shift_of_proj_eq hm hl
        (fun γ hγ hne => (hg.2.1 i i γ hγ hne).2) hp hq h
      exact ⟨x, y, rfl, rfl⟩
  have hmem : ∀ u : Circle × Circle, G (u.1, u.2, ⟨1, mem_Ici.2 le_rfl⟩) ∈ S.horotorus hg i := by
    rintro ⟨u, v⟩
    obtain ⟨x, rfl⟩ := exists_eq_exp u
    obtain ⟨y, rfl⟩ := exists_eq_exp v
    rw [hGf]
    exact ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
  let E : Circle × Circle → S.horotorus hg i := fun u =>
    ⟨G (u.1, u.2, ⟨1, mem_Ici.2 le_rfl⟩), hmem u⟩
  have hE : Continuous E := (hG.continuous.comp (by fun_prop)).subtype_mk _
  have hbij : Function.Bijective E := by
    refine ⟨fun u v h => ?_, ?_⟩
    · have h1 := hG.injective (congrArg Subtype.val h)
      simp only [Prod.mk.injEq, and_true] at h1
      exact Prod.ext h1.1 h1.2
    · rintro ⟨_, _, ⟨p, hp, rfl⟩, rfl⟩
      have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [Complex.finrank_real_complex])
      have hz : p.z ∈ Submodule.span ℝ (range ![a, b]) := hspan ▸ Submodule.mem_top
      obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1
        (by simpa [Matrix.range_cons, Matrix.range_empty, Set.pair_comm] using hz :
          p.z ∈ Submodule.span ℝ {a, b})
      refine ⟨(Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), Subtype.ext ?_⟩
      refine (hGf x y ⟨1, mem_Ici.2 le_rfl⟩).trans ?_
      congr 2
      rw [← Complex.real_smul, ← Complex.real_smul, hxy]
      exact UpperHalfSpace.ext rfl hp.symm
  exact ⟨hE.homeoOfEquivCompactToT2 (f := Equiv.ofBijective E hbij), fun x y => hGf x y _⟩

/-- **The slopes of a cusp are the classes `p μ + q l` in the first homology of its torus.**  For a
horoball system there are classes `μ` and `l` in the first homology of the horospherical torus of
the `i`-th cusp such that every closed curve `c` of the torus, with a lift `z` to the horosphere
which the element `γ` of the group moves forward by one turn, has the class `p μ + q l` exactly when
`γ` is the slope `(p, q)`.  So `μ` is the class of the meridian and `l` that of the longitude.  The
class of a closed curve is given by the map that it induces on the homology of the circle. -/
theorem exists_eq_slope_iff_homologyOne_map (hg : B.IsHoroballSystem g) (i : Fin k) :
    ∃ μ l : homologyOne.obj (TopCat.of Circle) ⟶ homologyOne.obj (TopCat.of (S.horotorus hg i)),
      ∀ (c : C(Circle, S.horotorus hg i)) (γ : S.Γ) (z : ℝ → ℂ), Continuous z →
        (∀ s : ℝ, (c (Circle.exp (2 * Real.pi * s)) : X) =
          S.proj (g i • UpperHalfSpace.mk (z s) 1 one_pos)) →
        (∀ s : ℝ, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • UpperHalfSpace.mk (z s) 1 one_pos) =
          g i • UpperHalfSpace.mk (z (s + 1)) 1 one_pos) →
        ∀ d : ℤ × ℤ, γ = B.slope i d ↔ homologyOne.map (TopCat.ofHom c) = d.1 • μ + d.2 • l := by
  obtain ⟨a, b, hli, hm, hl⟩ := hg.1 i
  obtain ⟨e, he⟩ := exists_homeomorph_horotorus hg i hli hm hl
  let E : TopCat.of (Circle × Circle) ≅ TopCat.of (S.horotorus hg i) := TopCat.isoOfHomeo e
  refine ⟨homologyOne.map (TopCat.ofHom (Torus.powerLoop 1 0)) ≫ homologyOne.map E.hom,
    homologyOne.map (TopCat.ofHom (Torus.powerLoop 0 1)) ≫ homologyOne.map E.hom,
    fun c γ z hz hc hγ d => ?_⟩
  -- the coordinates of the curve
  let bas : Module.Basis (Fin 2) ℝ ℂ := basisOfLinearIndependentOfCardEqFinrank hli
    (by simp [Complex.finrank_real_complex])
  have hcoord : ∀ w : ℂ, w = (bas.repr w 0 : ℝ) * a + (bas.repr w 1 : ℝ) * b := fun w => by
    have h := bas.sum_repr w
    rw [Fin.sum_univ_two] at h
    simpa [bas, Complex.real_smul] using h.symm
  let σ : C(Circle, Circle × Circle) := (e.symm : C(_, _)).comp c
  have hσ : ∀ s : ℝ, σ (Circle.exp (2 * Real.pi * s)) =
      (Circle.exp (2 * Real.pi * bas.repr (z s) 0),
        Circle.exp (2 * Real.pi * bas.repr (z s) 1)) := by
    intro s
    refine e.injective (Subtype.ext ?_)
    rw [he, ← hcoord, ← hc]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  -- the element of the group is a slope
  obtain ⟨d', hd'⟩ : ∃ d', B.slope i d' = γ := by
    have hball : ∀ w, g i • UpperHalfSpace.mk w 1 one_pos ∈ closedHoroball (g i) := fun w =>
      ⟨_, (UpperHalfSpace.mk_t w 1 one_pos).ge, rfl⟩
    obtain ⟨d', h⟩ := (B.mem_closure_pair_iff i γ).1 (hg.2.1 i i γ γ.2
      ⟨_, ⟨_, hball (z 0), rfl⟩, by rw [hγ]; exact hball _⟩).2
    exact ⟨d', Subtype.ext h⟩
  have hz1 : ∀ s : ℝ, z (s + 1) = z s + (d'.1 * a + d'.2 * b) := by
    intro s
    have h1 := B.zpow_mul_zpow_apply_smul i hm hl d' (UpperHalfSpace.mk (z s) 1 one_pos)
    have h2 := hγ s
    rw [← hd'] at h2
    exact congrArg UpperHalfSpace.z (MulAction.injective (g i) (h2.symm.trans h1))
  have hrepr : ∀ s : ℝ, bas.repr (z (s + 1)) 0 = bas.repr (z s) 0 + d'.1 ∧
      bas.repr (z (s + 1)) 1 = bas.repr (z s) 1 + d'.2 := by
    intro s
    have h0 : bas 0 = a := by simp [bas]
    have h1 : bas 1 = b := by simp [bas]
    have h2 : z (s + 1) = z s + ((d'.1 : ℝ) • bas 0 + (d'.2 : ℝ) • bas 1) := by
      rw [hz1, h0, h1, Complex.real_smul, Complex.real_smul]
      push_cast
      rfl
    rw [h2, map_add, map_add, map_smul, map_smul, bas.repr_self, bas.repr_self]
    constructor <;> simp
  have hdeg : ∀ (pr : C(Circle × Circle, Circle)) (j : Fin 2) (n : ℤ),
      (∀ s : ℝ, pr (σ (Circle.exp (2 * Real.pi * s))) =
        Circle.exp (2 * Real.pi * bas.repr (z s) j)) →
      (∀ s : ℝ, bas.repr (z (s + 1)) j = bas.repr (z s) j + n) → Circle.degree (pr.comp σ) = n := by
    intro pr j n h1 h2
    have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    refine Circle.degree_eq_of_lift (F := fun t => 2 * Real.pi * bas.repr (z (t / (2 * Real.pi))) j)
      (t := 0) ?_ (fun t => ?_) ?_
    · exact continuous_const.mul ((bas.coord j).continuous_of_finiteDimensional.comp
        (hz.comp (continuous_id.div_const _)))
    · rw [← h1, mul_div_cancel₀ _ hpi]
      rfl
    · simp only [zero_add, zero_div, div_self hpi]
      have h3 := h2 0
      rw [zero_add] at h3
      rw [h3]
      ring
  have hcls : Torus.loopClass σ = ![d'.1, d'.2] :=
    congrArg₂ (fun p q => ![p, q])
      (hdeg ContinuousMap.fst 0 _ (fun s => by rw [hσ]; rfl) fun s => (hrepr s).1)
      (hdeg ContinuousMap.snd 1 _ (fun s => by rw [hσ]; rfl) fun s => (hrepr s).2)
  have hc' : TopCat.ofHom c = TopCat.ofHom σ ≫ E.hom := by
    ext u
    exact congrArg Subtype.val (e.apply_symm_apply (c u)).symm
  rw [hc', Functor.map_comp, ← Preadditive.zsmul_comp, ← Preadditive.zsmul_comp,
    ← Preadditive.add_comp, cancel_mono, homologyOne_map_eq_iff, hcls, Torus.loopClass_powerLoop,
    Torus.loopClass_powerLoop, ← hd']
  constructor
  · intro h
    obtain rfl := B.zpow_mul_zpow_injective i h
    ext j
    fin_cases j <;> simp
  · intro h
    have h0 : d'.1 = d.1 := by simpa using congrFun h 0
    have h1 : d'.2 = d.2 := by simpa using congrFun h 1
    rw [Prod.ext h0 h1]

end Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem
