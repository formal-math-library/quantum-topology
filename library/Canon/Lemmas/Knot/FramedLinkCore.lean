/-
The core of a component of a framed link up to homotopy.
-/
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

/-!
# The core of a component of a framed link

The core circle of a component of a framed link is read off a parametrisation of its annulus.  Up
to homotopy and reversal it depends on the annulus alone, and isotopic components have homotopic
cores.

## Main results

* `FramedLink.homotopic_core_of_image_eq`: the statement above.
* `FramedLink.abs_degree_core_eq_of_isotopic`: isotopic framed knots run equally often round a
  circle, up to the sign.
-/

open Set Function unitInterval

namespace FramedLink

variable {M : Type*} [TopologicalSpace M]

/-- The annulus of a component as a map of `S¹ × [-1, 1]`. -/
noncomputable def annulusMap (L : FramedLink M) (k : L.ι) : C(Circle × Icc (-1 : ℝ) 1, M) where
  toFun p := L.ribbonMap (k, p.1, ⟨(1 + (p.2 : ℝ)) / 2, by
    constructor <;> linarith [p.2.2.1, p.2.2.2]⟩)
  continuous_toFun := by
    unfold ribbonMap band
    fun_prop

theorem annulusMap_injective (L : FramedLink M) (k : L.ι) : Injective (L.annulusMap k) := by
  rintro ⟨z, s⟩ ⟨w, t⟩ h
  have h1 := L.injective (a₁ := (k, z, band _, _)) (a₂ := (k, w, band _, _)) h
  have h2 := congrArg (fun q => ((q.2.2.1 : I) : ℝ)) h1
  simp only [band] at h2
  exact Prod.ext (congrArg (fun q => q.2.1) h1) (Subtype.ext (by linarith))

theorem range_annulusMap (L : FramedLink M) (k : L.ι) :
    range (L.annulusMap k) = range fun p : Circle × I => L.ribbonMap (k, p) := by
  ext x
  constructor
  · rintro ⟨⟨z, s⟩, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨⟨z, u⟩, rfl⟩
    refine ⟨(z, ⟨2 * (u : ℝ) - 1, by constructor <;> linarith [u.2.1, u.2.2]⟩), ?_⟩
    show L.ribbonMap (k, z, ⟨(1 + (2 * (u : ℝ) - 1)) / 2, _⟩) = L.ribbonMap (k, z, u)
    congr 3
    exact Subtype.ext (by ring)

theorem annulusMap_comp_core (L : FramedLink M) (k : L.ι) :
    (L.annulusMap k).comp AnnulusCore.core = L.core k := by
  ext1 z
  show L.toFun k (z, band ⟨(1 + 0) / 2, _⟩, _) = L.toFun k (z, ⟨1 / 2, _⟩, _)
  congr 3
  exact Subtype.ext (by simp only [band]; norm_num)

/-- If a deformation of a Hausdorff space through continuous maps, injective at its end, carries
the annulus of one component onto that of another, their cores are homotopic up to reversal. -/
theorem homotopic_core_of_image_eq [T2Space M] {L L' : FramedLink M} {k : L.ι} {k' : L'.ι}
    {φ : C(M, M)} (hφ : (ContinuousMap.id M).Homotopic φ) (hi : Injective φ)
    (h : φ '' range (fun p : Circle × I => L.ribbonMap (k, p)) =
      range fun p : Circle × I => L'.ribbonMap (k', p)) :
    (L.core k).Homotopic (L'.core k') ∨
      (L.core k).Homotopic ((L'.core k').comp Circle.invMap) := by
  have h1 : (L.core k).Homotopic ((φ.comp (L.annulusMap k)).comp AnnulusCore.core) := by
    rw [ContinuousMap.comp_assoc, annulusMap_comp_core]
    exact hφ.comp (ContinuousMap.Homotopic.refl (L.core k))
  have h2 := AnnulusCore.homotopic_or_homotopic_inv (φ.comp (L.annulusMap k)) (L'.annulusMap k')
    (hi.comp (L.annulusMap_injective k)) (L'.annulusMap_injective k') (by
      rw [ContinuousMap.coe_comp, range_comp, range_annulusMap, range_annulusMap, h])
  rw [annulusMap_comp_core] at h2
  exact h2.imp h1.trans h1.trans

/-- The ribbon of a framed knot is one annulus. -/
theorem ribbon_eq_range (L : FramedLink M) [Unique L.ι] :
    L.ribbon = range fun p : Circle × I => L.ribbonMap (default, p) := by
  ext x
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    obtain rfl := Unique.eq_default k
    exact ⟨(θ, s), rfl⟩
  · rintro ⟨⟨θ, s⟩, rfl⟩
    exact ⟨default, θ, s, rfl⟩

/-- Isotopic framed knots in a Hausdorff space have homotopic cores, up to reversal. -/
theorem homotopic_core_of_isotopic [T2Space M] {L L' : FramedLink M} [Unique L.ι] [Unique L'.ι]
    (h : L.Isotopic L') : (L.core default).Homotopic (L'.core default) ∨
      (L.core default).Homotopic ((L'.core default).comp Circle.invMap) := by
  obtain ⟨φ, ⟨F⟩, h⟩ := h
  obtain ⟨e, he⟩ := F.prop 1
  have hi : Injective φ := by
    have h1 : ⇑e = φ := he.trans (funext fun x => F.apply_one x)
    exact h1 ▸ e.injective
  rw [ribbon_eq_range L, ribbon_eq_range L'] at h
  exact homotopic_core_of_image_eq ⟨F.toHomotopy⟩ hi h

/-- A continuous map to the circle has the same degree on the cores of isotopic framed knots, up to
the sign. -/
theorem abs_degree_core_eq_of_isotopic [T2Space M] {L L' : FramedLink M} [Unique L.ι]
    [Unique L'.ι] (h : L.Isotopic L') (f : C(M, Circle)) :
    |Circle.degree (f.comp (L.core default))| = |Circle.degree (f.comp (L'.core default))| := by
  rcases homotopic_core_of_isotopic h with h | h
  · rw [Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl f).comp h)]
  · have e : Circle.degree Circle.invMap = -1 := by
      have : Circle.invMap = ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ := by
        ext1 z
        simp
      rw [this, Circle.degree_zpow]
    rw [Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl f).comp h),
      ← ContinuousMap.comp_assoc, Circle.degree_comp, e, mul_neg_one, abs_neg]

end FramedLink
