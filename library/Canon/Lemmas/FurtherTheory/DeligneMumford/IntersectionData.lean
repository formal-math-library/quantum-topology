/-
The Deligne–Mumford spaces as intersection data.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Maps
import Canon.Lemmas.FurtherTheory.DeligneMumford.Integral

/-!
# The intersection data of the Deligne–Mumford spaces

The maps, integrals and cotangent line classes of the Deligne–Mumford spaces form intersection
data, which are Deligne–Mumford data.  So what is proved for such data holds for these spaces.

## Main definitions

* `FurtherTheory.DeligneMumford.data`.

## Main results

* `FurtherTheory.DeligneMumford.isDeligneMumford_data`.
-/

open Set ModuliIntersectionData AlgebraicTopology StableMappingClass.Moduli

noncomputable section

namespace FurtherTheory.DeligneMumford

open StableNodalCurve (Moduli)

variable {g n : ℕ}

/-- The classes above the top degree `2(3g - 3 + n)` vanish. -/
theorem eq_zero_of_degree_lt {k : ℕ} (hk : 2 * (3 * g + n - 3) < k)
    (a : singularCohomologyB ℂ (Moduli g n) ℂ k) : a = 0 := by
  have := t2Space g n
  have := compactSpace_moduli g n
  by_cases hs : 2 < 2 * g + n
  swap
  · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hs)
    have := subsingleton_cohomology_of_isEmpty (X := Moduli g n)
    exact DirectSum.of_injective (β := fun i => singularCohomologyB ℂ (Moduli g n) ℂ i) k
      (Subsingleton.elim _ _)
  by_cases hd : 3 * g + n - 3 = 0
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
    have hsub := subsingleton_moduli_zero_three
    have := subsingleton_singularCohomology_of_subsingleton (R := ℂ) (A := ℂ)
      (X := Moduli 0 3) (n := k) (by omega)
    exact Subsingleton.elim _ _
  · obtain ⟨weight, chart, h, -⟩ := exists_isOrbifoldAtlas_integral g n
    exact h.eq_zero_of_degree_lt hd hk a

/-- The self-intersection of the section at a marked point is a class of degree two. -/
theorem exists_isMinusNormalClass (i : Fin n) :
    ∃ c : singularCohomologyB ℂ (Moduli g n) ℂ 2,
      IsMinusNormalClass (pointSection i) (existsUnique_integral g n).choose
        (existsUnique_integral g (n + 1)).choose (ComplexCohomology.of 2 c) := by
  have := fun n => t2Space g n
  have := fun n => compactSpace_moduli g n
  by_cases h : 2 < 2 * g + n
  · obtain ⟨weight, chart, hatlas, hI⟩ := exists_isOrbifoldAtlas_integral g n
    obtain ⟨weight', chart', hatlas', hI'⟩ := exists_isOrbifoldAtlas_integral g (n + 1)
    obtain ⟨D, hD⟩ := hatlas.exists_isPushforward hatlas' (pointSection i) (k := 2) (by omega)
      (by omega)
    rw [(existsUnique_integral g n).unique (existsUnique_integral g n).choose_spec.1 hI,
      (existsUnique_integral g (n + 1)).unique (existsUnique_integral g (n + 1)).choose_spec.1 hI']
    refine ⟨-singularCohomologyB.map ℂ ℂ 2 (pointSection i) D, _, hD, ?_⟩
    rw [map_neg]
    exact congrArg Neg.neg (singularCohomologyRingMap_of ℂ (pointSection i) 2 D).symm
  · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 h)
    have := subsingleton_cohomology_of_isEmpty (X := Moduli g n)
    refine ⟨0, 0, fun γ => ?_, Subsingleton.elim _ _⟩
    rw [zero_mul, map_zero, Subsingleton.elim (1 * _) (0 : ComplexCohomology (Moduli g n)),
      map_zero]

/-- The section at a marked point relabels the curve, glues a sphere to the last point and relabels
again. -/
theorem pointSection_apply {m : ℕ} (i : Fin (m + 1)) (pt : Moduli 0 3) (x : Moduli g (m + 1)) :
    pointSection i x = relabel (Equiv.swap i.castSucc (Fin.last m).castSucc)
      (glueSep (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl
        (relabel (Equiv.swap i (Fin.last m)) x, pt)) := by
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨P, rfl⟩ := exists_mk_eq pt
  let Cs : ∀ b : Bool, StableNodalCurve (cond b 0 g) (cond b 3 (m + 1))
    | false => C
    | true => P
  obtain ⟨D, hD⟩ := exists_isGluing (isGluingPattern_section g i) Cs
  rw [relabel_eq, relabel_eq, glueSep_eq]
  exact ((existsUnique_pointSection i).choose_spec.1 Cs D hD).trans
    (mk_eq_of_isGluing_section hD).symm

/-- The relabelling and gluing maps of the Deligne–Mumford spaces are those of curves. -/
theorem gluesStableCurves_gluing : gluing.GluesStableCurves fun _ _ => Homeomorph.refl _ := by
  refine ⟨fun g n σ => (existsUnique_relabel σ).choose_spec.1, fun gs ns g n h h' Cs C hC => ?_,
    fun g g' n h => (existsUnique_glueNonsep h).choose_spec.1⟩
  obtain ⟨g₁, g₂, rfl⟩ : ∃ a b, gs = fun v => cond v b a :=
    ⟨gs false, gs true, funext fun v => by cases v <;> rfl⟩
  obtain ⟨n₁, n₂, rfl⟩ : ∃ a b, ns = fun v => cond v b a :=
    ⟨ns false, ns true, funext fun v => by cases v <;> rfl⟩
  exact (existsUnique_glueSep h h').choose_spec.1 Cs C hC

/-- The **intersection data of the Deligne–Mumford spaces**. -/
def data : ModuliIntersectionData.{1} where
  toModularGluingData := gluing
  forget h := forget h
  glueGraph Γ := glueGraph Γ
  psi i := (exists_isMinusNormalClass i).choose
  integral g n := (existsUnique_integral g n).choose
  productIntegral gs ns := (existsUnique_integratesCrossProducts gs ns fun i =>
    (existsUnique_integral (gs i) (ns i)).choose_spec.1).choose
  exists_gluesStableCurves _ := ⟨_, gluesStableCurves_gluing⟩
  of_stableCurves _ := ⟨fun _ _ => Homeomorph.refl _, gluesStableCurves_gluing,
    fun g n Γ => (existsUnique_glueGraph Γ).choose_spec.1,
    fun g n h => (existsUnique_forget h).choose_spec.1,
    fun g n _ => (existsUnique_integral g n).choose_spec.1,
    fun gs ns => (existsUnique_integratesCrossProducts gs ns fun i =>
      (existsUnique_integral (gs i) (ns i)).choose_spec.1).choose_spec.1,
    fun g m i pt _ => by
      rw [show gluing.pointSection i pt = pointSection i from
        ContinuousMap.ext fun x => (pointSection_apply i pt x).symm]
      exact (exists_isMinusNormalClass i).choose_spec⟩

/-- The class `ψ_i` of the data is minus the self-intersection of the section. -/
theorem psiClass_data_eq {i : Fin n} {D : ComplexCohomology (Moduli g (n + 1))}
    (hD : IsPushforward (pointSection i) (existsUnique_integral g n).choose
      (existsUnique_integral g (n + 1)).choose 1 D) :
    data.psiClass i = -ComplexCohomology.pullback (pointSection i) D := by
  obtain ⟨D', hD', h⟩ := (exists_isMinusNormalClass (g := g) i).choose_spec
  rwa [(existsUnique_dual (existsUnique_integral g (n + 1)).choose_spec.1
    (((existsUnique_integral g n).choose.comp (LinearMap.mulLeft ℂ 1)).comp
      (ComplexCohomology.pullback (pointSection i)).toLinearMap)).unique hD' hD] at h

/-- **The data are Deligne–Mumford data.** -/
theorem isDeligneMumford_data : data.IsDeligneMumford := by
  refine ⟨fun g n => Homeomorph.refl _, gluesStableCurves_gluing.1, gluesStableCurves_gluing.2.1,
    gluesStableCurves_gluing.2.2, fun g n Γ => (existsUnique_glueGraph Γ).choose_spec.1,
    fun g n h => (existsUnique_forget h).choose_spec.1,
    fun g n _ => (existsUnique_integral g n).choose_spec.1,
    fun N gs ns => (existsUnique_integratesCrossProducts gs ns fun i =>
      (existsUnique_integral (gs i) (ns i)).choose_spec.1).choose_spec.1,
    fun g m i pt h s hs => ?_⟩
  obtain rfl : s = pointSection i :=
    ContinuousMap.ext fun x => (hs x).trans (pointSection_apply i pt x).symm
  exact (exists_isMinusNormalClass i).choose_spec

end FurtherTheory.DeligneMumford
