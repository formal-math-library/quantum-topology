import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.LanglandsStatement.Hecke.DiscMaps
import Canon.Lemmas.LanglandsStatement.Hecke.PuncturedAt

/-!
# Gluing away from some of the points, and maps of glued torsors

Away from some of the points of a tuple, the complement of all graphs and the disc punctured at
those points have gluing charts; so torsors there are identified by identifications off all
graphs and on the partly punctured disc.  A glued torsor maps to a torsor on another scheme as
soon as its two pieces do compatibly.

## Main results

* `ClassicalLanglands.IsDiscInclusion.hasGlueCharts_partial`
* `BeilinsonDrinfeldGrassmannian.HasGlueCharts.exists_mapOver`
* `ClassicalLanglands.IsDiscInclusion.exists_mapOver_of_glued`
-/

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian AlgebraicGeometry.SchemeTorsor

namespace BeilinsonDrinfeldGrassmannian

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y Y₀ U D Dp : Over (Spec (CommRingCat.of k))} {jU : U ⟶ Y} {i : D ⟶ Y} {u : Dp ⟶ U}
  {w : Dp ⟶ D} {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) U}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) D}
  {M : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Dp}
  {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {N₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y₀}

/-- A glued torsor maps to a torsor over a map of the base as soon as its pieces do compatibly. -/
theorem HasGlueCharts.exists_mapOver (h : HasGlueCharts jU i) (hDp : IsPullback u w jU i)
    (eP : MapOver u M P) (eQ : MapOver w M Q) (a : MapOver jU P N) (b : MapOver i Q N)
    (hab : eP.hom ≫ a.hom = eQ.hom ≫ b.hom) {f : Y ⟶ Y₀} {fU : U ⟶ Y₀} {fD : D ⟶ Y₀}
    (hU : jU ≫ f = fU) (hD : i ≫ f = fD) (a₀ : MapOver fU P N₀) (b₀ : MapOver fD Q N₀)
    (hab₀ : eP.hom ≫ a₀.hom = eQ.hom ≫ b₀.hom) :
    ∃ m : MapOver f N N₀, a.hom ≫ m.hom = a₀.hom ∧ b.hom ≫ m.hom = b₀.hom := by
  let e := MapOver.ofPullback N₀ f
  obtain ⟨φ, ha, hb⟩ := h.exists_hom hDp eP eQ a b hab (e.lift a₀ jU hU) (e.lift b₀ i hD)
    (e.isPullback.hom_ext
      (by rw [Category.assoc, Category.assoc, MapOver.lift_hom_fst, MapOver.lift_hom_fst, hab₀])
      (by simp only [Category.assoc, (e.lift a₀ jU hU).isPullback.w,
        (e.lift b₀ i hD).isPullback.w, reassoc_of% eP.isPullback.w,
        reassoc_of% eQ.isPullback.w, hDp.w]))
  have := isIso_hom φ
  refine ⟨(MapOver.ofIso (isoMk (asIso φ.hom) φ.hom_proj φ.act_hom)).compOver e
    (Category.id_comp f), ?_, ?_⟩
  · show a.hom ≫ φ.hom ≫ e.hom = a₀.hom
    rw [reassoc_of% ha, MapOver.lift_hom_fst]
  · show b.hom ≫ φ.hom ≫ e.hom = b₀.hom
    rw [reassoc_of% hb, MapOver.lift_hom_fst]

end BeilinsonDrinfeldGrassmannian

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {i : Spec (discRing x) ⟶ pullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom}

section Partial

variable (hi : IsDiscInclusion x i) {μ : Type w} [Fintype μ] (φ : μ → I)
  {D : Over (Spec (CommRingCat.of k))} (pD : D ⟶ discTupleOver i)
  (q : D ⟶ graphsComplement (x ∘ φ)) [IsOpenImmersion pD.left]
  (hpD : pD.left.opensRange = puncturedAt x (Set.range φ))
  (hq : pD ≫ discTupleOverι i = q ≫ graphsComplementι (x ∘ φ))

omit [IsAlgClosed k] in
include hi hpD hq in
/-- The disc punctured at some of the points is the part of the disc off their graphs. -/
theorem IsDiscInclusion.isPullback_puncturedAt :
    IsPullback pD q (discTupleOverι i) (graphsComplementι (x ∘ φ)) := by
  refine isPullback_of_preimage hq fun z y hy => ?_
  have hz : z ∈ i ⁻¹ᵁ graphsComplementOpens (x ∘ φ) := by
    show i z ∈ graphsComplementOpens (x ∘ φ)
    rw [← show (graphsComplementι (x ∘ φ)).left y = i z from hy]
    exact y.2
  rw [hi.preimage_graphsComplementOpens φ, ← hpD] at hz
  exact hz

include hi hpD hq in
/-- Off the graphs of some of the points, the complement of all graphs and the disc punctured at
those points have gluing charts. -/
theorem IsDiscInclusion.hasGlueCharts_partial :
    HasGlueCharts (graphsComplementRelabel φ x) q := by
  have : IsOpenImmersion (𝟙 (graphsComplement x) : _ ⟶ _).left := by
    rw [Over.id_left]
    infer_instance
  exact (hi.hasGlueCharts (exists_regular_equation x)).of_isPullback
    (isPullback_of_preimage (i' := 𝟙 (graphsComplement x))
      (by rw [Category.id_comp, graphsComplementRelabel_ι]) fun z _ _ => ⟨z, rfl⟩)
    (hi.isPullback_puncturedAt φ pD q hpD hq)

omit [IsAlgClosed k] in
include hi hpD hq in
/-- The punctured disc is the part of the partly punctured disc off all graphs. -/
theorem IsDiscInclusion.isPullback_puncturedDisc_partial
    (u : Over.mk ((puncturedDisc x).ι ≫ (discTupleOver i).hom) ⟶ graphsComplement x)
    (w : Over.mk ((puncturedDisc x).ι ≫ (discTupleOver i).hom) ⟶ D)
    (hw : (w ≫ pD).left = (puncturedDisc x).ι)
    (h : u ≫ graphsComplementι x = w ≫ pD ≫ discTupleOverι i) :
    IsPullback u w (graphsComplementRelabel φ x) q := by
  refine (IsPullback.of_right (h₁₂ := pD) (v₁₃ := discTupleOverι i)
    (h₂₂ := graphsComplementι (x ∘ φ)) ?_ ?_ (hi.isPullback_puncturedAt φ pD q hpD hq)).flip
  · rw [graphsComplementRelabel_ι]
    exact (hi.isPullback_puncturedDisc u (w ≫ pD) hw (by rw [Category.assoc, h])).flip
  · refine graphsComplement.hom_ext ?_
    rw [Category.assoc, Category.assoc, graphsComplementRelabel_ι, ← hq, h]

end Partial

variable (hi : IsDiscInclusion x i)
  (u : Over.mk ((puncturedDisc x).ι ≫ (discTupleOver i).hom) ⟶ graphsComplement x)
  (w : Over.mk ((puncturedDisc x).ι ≫ (discTupleOver i).hom) ⟶ discTupleOver i)
  (hw : w.left = (puncturedDisc x).ι) (h : u ≫ graphsComplementι x = w ≫ discTupleOverι i)
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Y₀ : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (graphsComplement x)}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (discTupleOver i)}
  {M : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (Over.mk ((puncturedDisc x).ι ≫ (discTupleOver i).hom))}
  {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {N₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y₀}
  (eP : MapOver u M P) (eQ : MapOver w M Q)

include hi hw h in
/-- A torsor on the product maps to another over a map of bases as soon as its pieces off the
graphs and on the disc do compatibly; this is the functoriality of gluing in the test scheme. -/
theorem IsDiscInclusion.exists_mapOver_of_glued
    (a : MapOver (graphsComplementι x) P N) (b : MapOver (discTupleOverι i) Q N)
    (hab : eP.hom ≫ a.hom = eQ.hom ≫ b.hom)
    {f : X ⊗ (Spec (.of R)).asOver (Spec (.of k)) ⟶ Y₀} {fU : graphsComplement x ⟶ Y₀}
    {fD : discTupleOver i ⟶ Y₀} (hU : graphsComplementι x ≫ f = fU)
    (hD : discTupleOverι i ≫ f = fD) (a₀ : MapOver fU P N₀) (b₀ : MapOver fD Q N₀)
    (hab₀ : eP.hom ≫ a₀.hom = eQ.hom ≫ b₀.hom) :
    ∃ m : MapOver f N N₀, a.hom ≫ m.hom = a₀.hom ∧ b.hom ≫ m.hom = b₀.hom :=
  (hi.hasGlueCharts (exists_regular_equation x)).exists_mapOver
    (hi.isPullback_puncturedDisc u w hw h) eP eQ a b hab hU hD a₀ b₀ hab₀

end ClassicalLanglands
