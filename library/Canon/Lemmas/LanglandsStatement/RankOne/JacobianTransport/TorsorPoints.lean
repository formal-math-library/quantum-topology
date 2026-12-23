import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.FrameBundle

/-!
# Points of torsors of the multiplicative group

Two points of a torsor over the same point of its base differ by exactly one point of the group;
a generator of the line over an open gives a section over it.  A morphism that is constant on the
points over each point of the base factors through the base as soon as there are local sections.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.fibreQuotient`: the element carrying one point to another.

## Main results

* `AlgebraicGeometry.SchemeTorsor.existsUnique_act`: two points of a fibre differ by one element.
* `AlgebraicGeometry.existsUnique_descend`: morphisms constant on fibres descend along maps with
  local sections.
* `AlgebraicGeometry.SchemeTorsor.exists_sectionCover`: torsors of the multiplicative group have
  local sections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace AlgebraicGeometry

variable {B : Scheme.{u}} {W Y G : Over B}

/-- **A morphism constant on fibres descends** along a map with local sections. -/
theorem existsUnique_descend (p : W ⟶ Y) {I : Type u} {U : I → Y.left.Opens} (hU : IsOpenCover U)
    (hσ : ∀ i, ∃ σ : openOver (U i) ⟶ W, σ ≫ p = openι (U i)) (f : W ⟶ G)
    (hf : ∀ (Z : Over B) (a b : Z ⟶ W), a ≫ p = b ≫ p → a ≫ f = b ≫ f) :
    ∃! c : Y ⟶ G, p ≫ c = f := by
  choose σ hσ using hσ
  obtain ⟨c, hc, huniq⟩ := existsUnique_openOver_glue hU (fun i => σ i ≫ f) fun i j Z a b h => by
    rw [← Category.assoc, ← Category.assoc]
    exact hf Z _ _ (by rw [Category.assoc, hσ, Category.assoc, hσ, h])
  refine ⟨c, openOver_hom_ext (hU.comap p.left.base.hom :
    IsOpenCover fun i => p.left ⁻¹ᵁ U i) fun i => ?_, fun c' hc' => huniq c' fun i => ?_⟩
  · change openι (p.left ⁻¹ᵁ U i) ≫ p ≫ c = openι (p.left ⁻¹ᵁ U i) ≫ f
    obtain ⟨q, hq, -⟩ := openOver_lift (U i) (openι (p.left ⁻¹ᵁ U i) ≫ p) (by
      rintro _ ⟨z, rfl⟩
      exact (Scheme.Opens.ι_preimage_self (p.left ⁻¹ᵁ U i)).ge (Set.mem_univ z))
    rw [← Category.assoc, ← hq, Category.assoc, hc, ← Category.assoc]
    exact hf _ _ _ (by rw [Category.assoc, hσ, hq])
  · rw [← hσ i, Category.assoc, hc']

namespace SchemeTorsor

/-- **Two points of a fibre differ by exactly one element of the group.** -/
theorem existsUnique_act [GrpObj G] (P : SchemeTorsor G Y) {Z : Over B} (p q : Z ⟶ P.tot)
    (h : p ≫ P.proj = q ≫ P.proj) : ∃! g : Z ⟶ G, lift p g ≫ P.act = q := by
  obtain ⟨x, hx₁, hx₂⟩ := P.isPullback.exists_lift q p h.symm
  refine ⟨x ≫ snd P.tot G, ?_, fun g hg => ?_⟩
  · change lift p (x ≫ snd P.tot G) ≫ P.act = q
    rw [← hx₂, ← comp_lift, lift_fst_snd, Category.comp_id, hx₁]
  · have e : lift p g = x := P.isPullback.hom_ext (hg.trans hx₁.symm)
      ((lift_fst _ _).trans hx₂.symm)
    rw [← e, lift_snd]

/-- The element of the group that carries `p` to `q`, two points of one fibre. -/
def fibreQuotient [GrpObj G] (P : SchemeTorsor G Y) {Z : Over B} (p q : Z ⟶ P.tot)
    (h : p ≫ P.proj = q ≫ P.proj) : Z ⟶ G :=
  (P.existsUnique_act p q h).choose

/-- The element carries the first point to the second. -/
theorem act_fibreQuotient [GrpObj G] (P : SchemeTorsor G Y) {Z : Over B} (p q : Z ⟶ P.tot)
    (h : p ≫ P.proj = q ≫ P.proj) : lift p (P.fibreQuotient p q h) ≫ P.act = q :=
  (P.existsUnique_act p q h).choose_spec.1

/-- It is the only one. -/
theorem eq_fibreQuotient [GrpObj G] (P : SchemeTorsor G Y) {Z : Over B} {p q : Z ⟶ P.tot}
    (h : p ≫ P.proj = q ≫ P.proj) {g : Z ⟶ G} (hg : lift p g ≫ P.act = q) :
    g = P.fibreQuotient p q h :=
  (P.existsUnique_act p q h).choose_spec.2 g hg

/-- It is natural. -/
theorem comp_fibreQuotient [GrpObj G] (P : SchemeTorsor G Y) {Z Z' : Over B} (z : Z' ⟶ Z)
    (p q : Z ⟶ P.tot) (h : p ≫ P.proj = q ≫ P.proj) :
    z ≫ P.fibreQuotient p q h =
      P.fibreQuotient (z ≫ p) (z ≫ q) (by rw [Category.assoc, h, Category.assoc]) :=
  P.eq_fibreQuotient _ (by rw [← comp_lift, Category.assoc, act_fibreQuotient])

variable {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}

/-- **Torsors of the multiplicative group have local sections.** -/
theorem exists_sectionCover (P : SchemeTorsor (multiplicativeGroup k) Y) :
    ∃ U : Y.left → Y.left.Opens, IsOpenCover U ∧
      ∀ y, ∃ σ : openOver (U y) ⟶ P.tot, σ ≫ P.proj = openι (U y) := by
  obtain ⟨U, s, hU, -, hs⟩ := P.exists_generators
  refine ⟨U, hU, fun y => ?_⟩
  obtain ⟨σ, hσ, -⟩ := existsUnique_point_of_isUnit (P.isUnit_lineFun (hs y)) (openι (U y))
    (Scheme.Opens.ι_preimage_self (U y)).ge 1
  exact ⟨σ, hσ.1⟩

end SchemeTorsor

end AlgebraicGeometry

end
