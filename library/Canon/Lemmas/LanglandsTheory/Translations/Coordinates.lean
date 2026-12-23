import Canon.Lemmas.LanglandsTheory.Tori.OnePointDisc
import Canon.Lemmas.LanglandsTheory.Translations.LoopsHom

/-!
# Coordinates at a moving point

Near each prime of the parameters one function generates the ideal of a moving point of a smooth
projective curve and is invertible on its punctured disc, also after every change of parameters
there: so there are units at which cocharacters give translation chains.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.Translations.exists_coordinateUnit`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Translations

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ρ : FactorisationOperation.{w}}
  (hρ : (colour ρ).isHecke = true) {R : CommAlgCat.{u} k} (x : testScheme R ⟶ X)

/-- The disc around the point. -/
abbrev pointDisc : PuncturedDiscData X where
  algebra := R
  points := ChainNode.pointsAt (fun _ : Label ρ => x) Set.univ
  punctured := ∅
  punctured_subset := Finset.empty_subset _

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- It is the disc of one point. -/
theorem card_pointDisc : (pointDisc (ρ := ρ) x).points.card = 1 := by
  refine Finset.card_eq_one.2 ⟨x, Finset.ext fun q => ?_⟩
  rw [Finset.mem_singleton]
  refine (ChainNode.mem_pointsAt _).trans ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, trivial, h.symm⟩⟩

/-- **Near each prime there is a coordinate at the point**, invertible on the punctured disc after
every change of parameters that inverts a given element outside the prime. -/
theorem exists_coordinateUnit (p : Ideal R) [p.IsPrime] :
    ∃ g ∉ p, ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S) (y : testScheme S ⟶ X),
      y = testHom φ ≫ x → IsUnit (φ.hom g) →
        ∃ (ϖ : discRing ((offNode hρ).disc fun _ => y).tuple)
          (v : (PuncturedDiscData.functionsFunctor.obj ((offNode hρ).disc fun _ => y) : Type u)ˣ),
          (∀ i, pointDiscIdeal ((offNode hρ).disc fun _ => y).tuple i = Ideal.span {ϖ}) ∧
            v.val = (toPuncturedAt ((offNode hρ).disc fun _ => y).tuple
              ((offNode hρ).disc fun _ => y).puncturedLabels).hom ϖ := by
  obtain ⟨g, hg, a, ha⟩ := exists_coordinate (D := pointDisc (ρ := ρ) x) rfl (card_pointDisc x) p
  refine ⟨g, hg, fun S φ y hy hu => ?_⟩
  let D' : PuncturedDiscData X := pointDisc (ρ := ρ) y
  let f : pointDisc (ρ := ρ) x ⟶ D' :=
    ⟨φ, fun q hq => by
      obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact ⟨x, (ChainNode.mem_pointsAt _).2 ⟨0, trivial, rfl⟩, hy.symm⟩,
      fun q hq => absurd hq (Finset.notMem_empty q)⟩
  have hgen := ha D' f rfl (card_pointDisc y) hu
  obtain ⟨ϖ, hϖ⟩ := (bijective_toPuncturedAt (D := D') rfl).2
    ((PuncturedDiscData.functionsFunctor.map f).hom a)
  have hspan : discKer D'.tuple 0 = Ideal.span {ϖ} := by
    have hb := bijective_toPuncturedAt (D := D') rfl
    rw [← Ideal.comap_map_of_bijective _ hb (I := discKer D'.tuple 0),
      ← Ideal.comap_map_of_bijective _ hb (I := Ideal.span {ϖ}), Ideal.map_span,
      Set.image_singleton, hϖ]
    exact congrArg (Ideal.comap _) hgen
  have hi : ∀ i, pointDiscIdeal ((offNode hρ).disc fun _ => y).tuple i = Ideal.span {ϖ} :=
    fun i => (pointDiscIdeal_eq_discKer_of_card (card_pointDisc y) i).trans hspan
  let f' : D' ⟶ punctureAll D' :=
    ⟨𝟙 _, fun q hq => ⟨q, hq, by simp [testHom]⟩, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  obtain ⟨-, -, hunit, -⟩ := coordinate_properties (f := f') rfl rfl hgen
  have hv : IsUnit ((toPuncturedAt ((offNode hρ).disc fun _ => y).tuple
      ((offNode hρ).disc fun _ => y).puncturedLabels).hom ϖ) := by
    rw [← hϖ] at hunit
    have e := ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple f').discMap
      (PuncturedDiscData.puncturedAt_le f')
    have h' : (PuncturedDiscData.functionsFunctor.map f').hom
        ((toPuncturedAt D'.tuple D'.puncturedLabels).hom ϖ) =
        (toPuncturedAt (punctureAll D').tuple (punctureAll D').puncturedLabels).hom ϖ :=
      (congrArg (fun m => m.hom ϖ) e).trans (congrArg
        (toPuncturedAt (punctureAll D').tuple (punctureAll D').puncturedLabels).hom
        (congrArg (fun m => m.hom ϖ) ((PuncturedDiscData.isSubtuple f').discMap_id
          (PuncturedDiscData.testHom_id _))))
    exact h' ▸ hunit
  exact ⟨ϖ, hv.unit, hi, rfl⟩

end LanglandsTheory.Translations

end
