/-
The functions on the K-theory of the spaces of flags of ideals for the fixed points.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.GenericParameters
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartTangent
import Canon.Lemmas.FurtherNotions.HilbertAction.DiagramFlags
import Canon.Lemmas.FurtherNotions.HilbertAction.FixedPointClasses
import Canon.Lemmas.FurtherNotions.HilbertAction.LocalIsomorphisms
import Canon.Lemmas.FurtherNotions.HilbertAction.PointCharacters

/-!
# The functions of the fixed points

For each fixed point there is an additive function of the coherent sheaves with the value `1` at its
skyscraper sheaf and `0` at those of the others.  Its value at the structure sheaf is the inverse of
the class of the tangent space.

## Main results

* `Supplements.HilbertKTheory.exists_pointFunctions`: the functions.
* `Supplements.HilbertKTheory.IsAdditive.exists_isCharacter`: they are Euler characteristics.
* `Supplements.HilbertKTheory.eq_structureSheaf_singleton`,
  `Supplements.HilbertKTheory.eq_structureSheaf_pair`: their values at the structure sheaf.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site GradedModule YoungDiagram

variable {s : Finset ℕ} {K : Type*} [Field K] [CharZero K] {q t : K}
  {F G : Site s ⥤ ModuleCat.{0} ℂ}

/-- Sheaves that are isomorphic over the chart of a fixed point have the same sections there. -/
def IsoOver.degreesIso {c : FixedFlag s} (φ : IsoOver c.frames F G) :
    c.degrees ⋙ F ≅ c.degrees ⋙ G :=
  NatIso.ofComponents (fun v => (φ.app (c.site v.val) (subset_refl _)).toModuleIso) fun f =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => φ.naturality (c.degrees.map f) _ _ x

theorem eq_zero_of_character_eq_one (hqt : AlgebraicIndependent ℚ ![q, t]) (w : ℤ × ℤ)
    (hw : q ^ w.1 * t ^ w.2 = 1) : w = 0 :=
  Prod.ext_iff.2 (FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one hqt hw)

open scoped Classical in
/-- For each fixed point there is an additive function that takes its skyscraper sheaf to `1` and
the others to `0`.  It only depends on the sheaf near the point. -/
theorem exists_pointFunctions (hqt : AlgebraicIndependent ℚ ![q, t]) (s : Finset ℕ) :
    ∃ χ : FixedFlag s → (Site s ⥤ ModuleCat.{0} ℂ) → K, ∀ c, IsAdditive q t (χ c) ∧
      (∀ F G, IsCoherent F → IsCoherent G → IsoOver c.frames F G → χ c F = χ c G) ∧
      ∀ c', χ c c'.skyscraper = if c = c' then 1 else 0 := by
  choose e he using fun c : FixedFlag s =>
    c.exists_isCharacter (eq_zero_of_character_eq_one hqt) (hqt.ne_zero 0) (hqt.ne_zero 1)
  refine ⟨fun c F => e c (c.degrees ⋙ F), fun c => ⟨c.isAdditive (he c), fun F G hF _ φ =>
    (he c).isAdditiveOn.eq_of_isIso φ.degreesIso.hom (c.isKilled hF), fun c' => ?_⟩⟩
  split_ifs with h
  · subst h
    exact c.character_skyscraper (he c)
  · exact c.character_skyscraper_of_ne h (he c)

open scoped Classical in
/-- The function of a fixed point is the Euler characteristic near the point. -/
theorem IsAdditive.exists_isCharacter (hqt : AlgebraicIndependent ℚ ![q, t]) {c : FixedFlag s}
    {χ : (Site s ⥤ ModuleCat.{0} ℂ) → K} (hχ : IsAdditive q t χ)
    (h : ∀ c', χ c'.skyscraper = if c = c' then 1 else 0) :
    ∃ e : (Degree (piece c.frames) ⥤ ModuleCat.{0} ℂ) → K,
      IsCharacter (fun w : ℤ × ℤ => q ^ w.1 * t ^ w.2) c.eval ∅ e ∧
        ∀ F, IsCoherent F → χ F = e (c.degrees ⋙ F) := by
  obtain ⟨e, he⟩ := c.exists_isCharacter (eq_zero_of_character_eq_one hqt) (hqt.ne_zero 0)
    (hqt.ne_zero 1)
  have h1 := c.isAdditive he
  have hd : IsAdditive q t fun F => χ F - e (c.degrees ⋙ F) :=
    { eq_add := fun hF hG hH f g w hS => by
        rw [hχ.eq_add hF hG hH f g w hS, h1.eq_add hF hG hH f g w hS, add_sub_add_comm]
      eq_smul := fun hF hG w i => by rw [hχ.eq_smul hF hG w i, h1.eq_smul hF hG w i, smul_sub] }
  refine ⟨e, he, fun F hF => sub_eq_zero.1 <| hd.eq_zero_of_forall_skyscraper
    (eq_zero_of_character_eq_one hqt) (hqt.ne_zero 0) (hqt.ne_zero 1) (fun c' => ?_) hF⟩
  rw [h, sub_eq_zero]
  split_ifs with hc
  · exact hc ▸ (c.character_skyscraper he).symm
  · exact (c.character_skyscraper_of_ne hc he).symm

open scoped Classical in
/-- The value of the function of a fixed point at the structure sheaf. -/
theorem mul_exteriorClass_eq_one (hqt : AlgebraicIndependent ℚ ![q, t]) {c : FixedFlag s}
    [Algebra.FormallySmooth ℂ (Functions c.frames)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : ℤ × ℤ → Submodule ℂ V}
    (hT : ∀ w, Module.finrank ℂ (tangentPart c.frames w) = Module.finrank ℂ (T (-w)))
    {χ : (Site s ⥤ ModuleCat.{0} ℂ) → K} (hχ : IsAdditive q t χ)
    (h : ∀ c', χ c'.skyscraper = if c = c' then 1 else 0) :
    χ (structureSheaf s) * FurtherNotions.HilbertAction.exteriorClass q t T = 1 := by
  obtain ⟨e, he, hχe⟩ := hχ.exists_isCharacter hqt h
  rw [hχe _ (isCoherent_structureSheaf s)]
  exact c.character_structureSheaf (hqt.ne_zero 0) (hqt.ne_zero 1) he hT

variable {d : ℕ}

open scoped Classical in
/-- The values at the structure sheaf of the Hilbert scheme. -/
theorem eq_structureSheaf_singleton (hqt : AlgebraicIndependent ℚ ![q, t]) (ν : ofCard d)
    {χ : (Site {d} ⥤ ModuleCat.{0} ℂ) → K} (hχ : IsAdditive q t χ)
    (h : ∀ c, χ c.skyscraper = if diagramFlag ν = c then 1 else 0) :
    χ (structureSheaf {d}) = (FurtherNotions.HilbertAction.tangentClass q t ν.1)⁻¹ := by
  have hM : (diagramFlag ν).frames = {ν.1.cells} := Finset.image_singleton _ _
  have : Algebra.FormallySmooth ℂ (Functions (diagramFlag ν).frames) := by
    rw [hM]
    exact formallySmooth_singleton _
  rw [← FurtherNotions.HilbertAction.exteriorClass_homPart]
  exact eq_inv_of_mul_eq_one_left (mul_exteriorClass_eq_one hqt (fun w => by
    rw [hM, finrank_tangentPart_singleton]) hχ h)

open scoped Classical in
/-- The values at the structure sheaf of the nested Hilbert scheme. -/
theorem eq_structureSheaf_pair (hqt : AlgebraicIndependent ℚ ![q, t])
    (p : (ν : ofCard d) × ν.1.upperCovers) {χ : (Site {d, d + 1} ⥤ ModuleCat.{0} ℂ) → K}
    (hχ : IsAdditive q t χ) (h : ∀ c, χ c.skyscraper = if coverFlag p = c then 1 else 0) :
    χ (structureSheaf {d, d + 1}) =
      (FurtherNotions.HilbertAction.nestedTangentClass q t p.1.1 p.2.1)⁻¹ := by
  obtain ⟨hle, hcard⟩ := mem_upperCovers.1 p.2.2
  have hM : (coverFlag p).frames = {p.1.1.cells, p.2.1.cells} :=
    (Finset.image_insert _ _ _).trans (congrArg _ (Finset.image_singleton _ _))
  have : Algebra.FormallySmooth ℂ (Functions (coverFlag p).frames) := by
    rw [hM]
    exact formallySmooth_pair hcard
  rw [← FurtherNotions.HilbertAction.exteriorClass_nestedPart (covBy_iff.2 ⟨hle, hcard⟩)]
  exact eq_inv_of_mul_eq_one_left (mul_exteriorClass_eq_one hqt (fun w => by
    rw [hM, finrank_tangentPart_pair hle (hcard ▸ Nat.lt_succ_self _)]) hχ h)

end Supplements.HilbertKTheory

end
