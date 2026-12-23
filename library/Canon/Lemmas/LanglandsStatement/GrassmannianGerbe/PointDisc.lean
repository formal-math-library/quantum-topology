import Canon.Lemmas.LanglandsTheory.Tori.OnePointDisc
import Canon.Lemmas.LanglandsStatement.Hecke.ChartDisc

/-!
# The disc around a point with values in a field

The functions that vanish at a point with values in a field form a maximal ideal of the functions
on the disc around it, which is the only one.  So the functions that generate a maximal ideal are
the uniformisers.

## Main results

* `LanglandsStatement.PuncturedDiscData.isMaximal_discKer_zero`: the ideal is maximal.
* `LanglandsStatement.PuncturedDiscData.isMaximal_span_iff`: its generators.
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite ClassicalLanglands

namespace LanglandsStatement.PuncturedDiscData

/-- The smallest neighbourhood of the graph of one point is the graph. -/
theorem isIso_neighbourhoodToTest {B : Scheme.{u}} {X S : Over B} [IsSeparated X.hom] {ι : Type u}
    [Fintype ι] [Subsingleton ι] (x : ι → (S ⟶ X)) (i : ι) : IsIso (neighbourhoodToTest x 0) := by
  let g : S.left ⟶ pullback X.hom S.hom := pullback.lift (x i).left (𝟙 S.left) (by simp)
  have := isClosedImmersion_graph (x i)
  suffices h : ∀ I : (pullback X.hom S.hom).IdealSheafData, I = g.ker →
      IsIso (I.subschemeι ≫ pullback.snd X.hom S.hom) from
    h _ ((pow_one _).trans (Fintype.prod_subsingleton _ i))
  rintro _ rfl
  have e : g.toImage ≫ g.imageι ≫ pullback.snd X.hom S.hom = 𝟙 _ := by
    rw [g.toImage_imageι_assoc]
    exact pullback.lift_snd _ _ _
  exact IsIso.eq_inv_of_hom_inv_id e ▸ inferInstance

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The functions that vanish at a point with values in a field form a maximal ideal. -/
theorem isMaximal_discKer_zero {D : PuncturedDiscData X} (hone : D.points.card = 1)
    (hk : IsField D.algebra) : (discKer D.tuple 0).IsMaximal := by
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (hone.symm ▸ Nat.one_pos)
  have : Subsingleton {p // p ∈ D.points} :=
    Fintype.card_le_one_iff_subsingleton.1 (by rw [Fintype.card_coe, hone])
  have := isIso_neighbourhoodToTest D.tuple ⟨p, hp⟩
  let e : Γ((testScheme D.algebra).left, ⊤) ≅ Γ((graphsNeighbourhood D.tuple).obj 0, ⊤) :=
    Scheme.Γ.mapIso (asIso (neighbourhoodToTest D.tuple 0)).op
  have h : discTestMap D.tuple ≫ limit.π ((graphsNeighbourhood D.tuple).op ⋙ Scheme.Γ) (op 0) =
      e.hom := discTestMap_π D.tuple (op 0)
  have hf : IsField Γ((graphsNeighbourhood D.tuple).obj 0, ⊤) :=
    MulEquiv.isField hk (e.symm ≪≫
      Scheme.ΓSpecIso (CommRingCat.of D.algebra)).commRingCatIsoToRingEquiv.toMulEquiv
  let := hf.toField
  refine RingHom.ker_isMaximal_of_surjective (discRestrict D.tuple 0) fun r =>
    ⟨(discTestMap D.tuple).hom (e.inv.hom r), ?_⟩
  exact (congrArg (fun φ => φ.hom (e.inv.hom r)) h).trans (congrArg (fun φ => φ.hom r) e.inv_hom_id)

/-- Around a point with values in a field the uniformisers are the generators of the ideal of the
point. -/
theorem isMaximal_span_iff {D : PuncturedDiscData X} (hD : D.punctured = ∅)
    (hone : D.points.card = 1) (hk : IsField D.algebra) {ϖ : discRing D.tuple} :
    (Ideal.span {(toPuncturedAt D.tuple D.puncturedLabels).hom ϖ}).IsMaximal ↔
      ∀ i, pointDiscIdeal D.tuple i = Ideal.span {ϖ} := by
  let e := RingEquiv.ofBijective _ (LanglandsSpectral.bijective_toPuncturedAt hD)
  have he : Ideal.span {(toPuncturedAt D.tuple D.puncturedLabels).hom ϖ} =
      (Ideal.span {ϖ}).map e := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hm := isMaximal_discKer_zero hone hk
  have h : (Ideal.span {ϖ}).IsMaximal ↔ discKer D.tuple 0 = Ideal.span {ϖ} := by
    refine ⟨fun h => hm.eq_of_le h.ne_top fun r hr => ?_, fun h => h ▸ hm⟩
    refine Ideal.mem_sInf.1 (Ideal.mem_jacobson_bot.2 fun y => ?_) ⟨bot_le, h⟩
    rw [add_comm]
    exact isUnit_one_add_of_mem_discKer (Ideal.mul_mem_right _ _ hr)
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (hone.symm ▸ Nat.one_pos)
  refine Iff.trans ⟨fun H => ?_, fun H => he ▸ Ideal.map_isMaximal_of_equiv e (hp := H)⟩ (h.trans
    ⟨fun h i => (LanglandsTheory.pointDiscIdeal_eq_discKer_of_card hone i).trans h,
      fun h => (LanglandsTheory.pointDiscIdeal_eq_discKer_of_card hone ⟨p, hp⟩).symm.trans (h _)⟩)
  rw [he] at H
  have := Ideal.comap_isMaximal_of_equiv e (p := (Ideal.span {ϖ}).map e)
  rwa [Ideal.comap_map_of_bijective e e.bijective] at this

end LanglandsStatement.PuncturedDiscData
