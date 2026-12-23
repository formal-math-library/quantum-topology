/-
The torus with the foliations by lines of a given slope and by vertical lines.
-/
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.Links2.HalfTranslation.Descent
import Canon.Lemmas.Links2.HalfTranslation.Plane
import Mathlib.Topology.Covering.AddCircle

/-!
# Linear foliations of the torus

## Main definitions

* `Published2.Links.HalfTranslation.torusCover a`: the covering of the torus by the plane that takes
  the horizontal lines to those of slope `a`.
* `Published2.Links.HalfTranslation.torus a`: the torus with these lines as horizontal leaves.
-/

open Filter Set Topology
open Published2.HalfTranslation

namespace Published2.Links.HalfTranslation

/-- The covering of the torus by the plane that takes the horizontal lines to those of slope `a`,
and the vertical ones to vertical ones. -/
noncomputable def torusCover (a : ℝ) : ℂ →+ UnitAddCircle × UnitAddCircle where
  toFun z := (z.re, (a * z.re + z.im : ℝ))
  map_zero' := by simp
  map_add' z w := Prod.ext rfl (congrArg QuotientAddGroup.mk (by
    rw [Complex.add_re, Complex.add_im]
    ring : a * (z + w).re + (z + w).im = (a * z.re + z.im) + (a * w.re + w.im)))

theorem torusCover_apply (a : ℝ) (z : ℂ) : torusCover a z =
    ((z.re : UnitAddCircle), ((a * z.re + z.im : ℝ) : UnitAddCircle)) :=
  rfl

/-- The linear map of the plane that takes the horizontal lines to those of slope `a`. -/
def shear (a : ℝ) : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (z.re, a * z.re + z.im)
  invFun p := ⟨p.1, p.2 - a * p.1⟩
  left_inv z := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2 - a * p.1))

theorem isCoveringMap_torusCover (a : ℝ) : IsCoveringMap (torusCover a) :=
  ((AddCircle.isCoveringMap_coe 1).prodMap (AddCircle.isCoveringMap_coe 1)).comp_homeomorph
    (shear a)

theorem surjective_torusCover (a : ℝ) : Function.Surjective (torusCover a) := by
  rintro ⟨x, y⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨(shear a).symm (x, y), congrArg
    (Prod.map QuotientAddGroup.mk QuotientAddGroup.mk) ((shear a).apply_symm_apply (x, y))⟩

/-- Points of the plane over the same point of the torus differ by a translation, which is locally
constant. -/
theorem descends_torusCover (a : ℝ) : Descends plane (torusCover a) where
  isLocalHomeomorph := (isCoveringMap_torusCover a).isLocalHomeomorph
  surjective := surjective_torusCover a
  mem_singular _ _ _ h := h
  eventually_chart e he e' he' x _ x' _ h := by
    rw [mem_singleton_iff.1 he, mem_singleton_iff.1 he']
    obtain ⟨s, hs, hsπ⟩ := (isCoveringMap_torusCover a).isLocalHomeomorph (x' - x)
    refine ⟨1, x' - x, ?_⟩
    have hc : Continuous fun p : ℂ × ℂ => p.2 - p.1 := continuous_snd.sub continuous_fst
    filter_upwards [(hc.tendsto (x, x')).eventually (s.open_source.mem_nhds hs)] with p hp hpp
    have := s.injOn hp hs (by rw [← hsπ, map_sub, map_sub, hpp, h, sub_self, sub_self])
    simp [← this]

/-- The torus with the lines of slope `a` as horizontal leaves and the vertical lines as vertical
leaves. -/
noncomputable def torus (a : ℝ) : FlatStructure (UnitAddCircle × UnitAddCircle) :=
  (descends_torusCover a).flatStructure

end Published2.Links.HalfTranslation
