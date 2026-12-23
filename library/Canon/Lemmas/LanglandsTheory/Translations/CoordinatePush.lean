import Canon.Lemmas.LanglandsTheory.Translations.Coordinates

/-!
# Coordinates after a change of parameters

A coordinate at a moving point stays one on the disc of every image of the point: it is no unit
there when the parameters are non-trivial, and restriction to the punctured disc is injective.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.Translations.exists_coordinate_push`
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
  {hρ : (colour ρ).isHecke = true} {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}

omit [IsAlgClosed k] in
/-- Puncturing more points keeps a function on the disc. -/
theorem map_toPuncturedAt_of_map_eq_id {D : PuncturedDiscData X} (f : D ⟶ punctureAll D)
    (hf : f.map = 𝟙 D.algebra) (r : discRing D.tuple) :
    (PuncturedDiscData.functionsFunctor.map f).hom
        ((toPuncturedAt D.tuple D.puncturedLabels).hom r) =
      (toPuncturedAt (punctureAll D).tuple (punctureAll D).puncturedLabels).hom r :=
  (congrArg (fun m => m.hom r) (ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple f).discMap
    (PuncturedDiscData.puncturedAt_le f))).trans (congrArg
      (toPuncturedAt (punctureAll D).tuple (punctureAll D).puncturedLabels).hom
      (congrArg (fun m => m.hom r) ((PuncturedDiscData.isSubtuple f).discMap_id (by
        rw [hf]; exact PuncturedDiscData.testHom_id _))))

/-- **A coordinate stays a coordinate** on the disc `D` of an image of the point. -/
theorem exists_coordinate_push
    {ϖ : discRing ((offNode hρ).disc fun _ => x).tuple}
    {v : (PuncturedDiscData.functionsFunctor.obj ((offNode hρ).disc fun _ => x) : Type u)ˣ}
    (hgen : ∀ i, pointDiscIdeal ((offNode hρ).disc fun _ => x).tuple i = Ideal.span {ϖ})
    (hv : v.val = (toPuncturedAt ((offNode hρ).disc fun _ => x).tuple
      ((offNode hρ).disc fun _ => x).puncturedLabels).hom ϖ)
    {D : PuncturedDiscData X} [Nontrivial (D.algebra : Type u)] (hD : D.punctured = ∅)
    (hone : D.points.card = 1) (e : pointDisc (ρ := ρ) x ⟶ D) (f : D ⟶ punctureAll D)
    (hf : f.map = 𝟙 D.algebra) (d : (offNode hρ).disc (fun _ => x) ⟶ punctureAll D)
    (hd : d.map = e.map) :
    Function.Injective (PuncturedDiscData.functionsFunctor.map f).hom ∧
      ∃ a : (PuncturedDiscData.functionsFunctor.obj D : Type u), ¬ IsUnit a ∧
        (PuncturedDiscData.functionsFunctor.map d).hom v.val =
          (PuncturedDiscData.functionsFunctor.map f).hom a := by
  let D₀ : PuncturedDiscData X := pointDisc (ρ := ρ) x
  let a₀ := (toPuncturedAt D₀.tuple D₀.puncturedLabels).hom ϖ
  have hgen₀ : graphsFunctionsIdeal D₀ = Ideal.span {a₀} := by
    obtain ⟨q, hq⟩ := Finset.card_pos.1 ((card_pointDisc (ρ := ρ) x).symm ▸ Nat.one_pos)
    have h : discKer D₀.tuple 0 = Ideal.span {ϖ} :=
      (pointDiscIdeal_eq_discKer_of_card (card_pointDisc x) ⟨q, hq⟩).symm.trans (hgen ⟨q, hq⟩)
    exact (congrArg (Ideal.map _) h).trans
      ((Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton))
  let a := (PuncturedDiscData.functionsFunctor.map e).hom a₀
  have hgenD : graphsFunctionsIdeal D = Ideal.span {a} := by
    rw [← map_graphsFunctionsIdeal e (card_pointDisc x) hone, hgen₀, Ideal.map_span,
      Set.image_singleton]
    rfl
  obtain ⟨-, hinj, -, -⟩ := coordinate_properties (f := f) hD hf hgenD
  refine ⟨hinj, a, fun hu => ?_, ?_⟩
  · obtain ⟨π, hπ, -⟩ := exists_retraction_disc hD hone
    have h₀ : π a = 0 := (hπ a).2 (hgenD ▸ Ideal.mem_span_singleton_self a)
    exact not_isUnit_zero (h₀ ▸ hu.map π)
  · let f₀ : D₀ ⟶ punctureAll D₀ :=
      ⟨𝟙 _, fun q hq => ⟨q, hq, by simp [testHom]⟩, fun q hq => absurd hq (Finset.notMem_empty q)⟩
    have h₁ : (PuncturedDiscData.functionsFunctor.map f₀).hom a₀ = v.val :=
      (map_toPuncturedAt_of_map_eq_id f₀ rfl ϖ).trans hv.symm
    have e₁ : f₀ ≫ d = e ≫ f := PuncturedDiscData.Hom.ext
      ((Category.id_comp _).trans (hd.trans
        ((Category.comp_id e.map).symm.trans (congrArg (e.map ≫ ·) hf.symm))))
    have h₂ := congrArg (fun g => (PuncturedDiscData.functionsFunctor.map g).hom a₀) e₁
    simp only [Functor.map_comp] at h₂
    rw [← h₁]
    exact h₂

end LanglandsTheory.Translations

end
