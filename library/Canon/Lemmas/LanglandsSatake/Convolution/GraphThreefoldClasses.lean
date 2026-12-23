import Canon.Lemmas.LanglandsSatake.Convolution.CompositeInjective
import Canon.Lemmas.LanglandsSatake.Convolution.GraphSpaces
import Canon.Lemmas.LanglandsSatake.Convolution.ProductImageInvariance
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.LanglandsSatake.Exact.SectionGeometry
import Canon.Lemmas.LanglandsSatake.Fibre.SmoothSystemInstances

/-!
# The classes of three windows on the graphs

For windows `A`, `B` and `C` on `(c, d)`, `(b, c)` and `(a, b)` the classes of three windows are
the maps of graded classes along `(graphComp × 1) ≫ graphComp` of the families graded by
codimension, shifted by the dimensions of the jets of the two middle levels; such families are
even, and the products of the graphs are compact.

## Main definitions

* `LanglandsSatake.threefoldMult`, `LanglandsSatake.threefoldClasses`

## Main results

* `LanglandsSatake.isEven_of_mem_codimensionClasses_threefoldMult`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The composition of three graphs, the first two composed first. -/
abbrev threefoldMult (a b c d : ℕ) :
    ((graphSpace ρ c d).prod (graphSpace ρ b c)).prod (graphSpace ρ a b) ⟶ graphSpace ρ a d :=
  (smoothExternalSystem k).tmap (graphMult ρ b c d) (𝟙 (graphSpace ρ a b)) ≫ graphMult ρ a b d

theorem threefoldMult_map (a b c d : ℕ) :
    (threefoldMult ρ a b c d).map =
      prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b d :=
  congrArg (· ≫ graphComp ρ a b d) ((prod.map_map (graphComp ρ b c d) (𝟙 _) (𝟙 _) (𝟙 _)).trans
    (by rw [Category.comp_id, Category.comp_id]))

/-- The families of two middle levels along the composition of three graphs are even. -/
theorem isEven_of_mem_codimensionClasses_threefoldMult {a b c d : ℕ} (m m' : ℕ) {δ : ℕ}
    (hδ : δ = jetsDimension k H (2 * m) + jetsDimension k H (2 * m'))
    {M : (graphSpace ρ a d).Modules}
    {N : (((graphSpace ρ c d).prod (graphSpace ρ b c)).prod (graphSpace ρ a b)).Modules}
    {x : ∀ n, Abelian.Ext ((modulePullback (threefoldMult ρ a b c d).map).obj M) N n}
    (hx : x ∈ codimensionClasses (threefoldMult ρ a b c d).map δ M N) : IsEven x := by
  have := (((graphSpace ρ c d).prod (graphSpace ρ b c)).prod (graphSpace ρ a b)).smooth
  have := (graphSpace ρ a d).smooth
  refine isEven_of_mem_codimensionClasses (fun n z hz => ?_) hx
  rw [codimensionLocus_eq_relativeDimensionPart] at hz
  have hne : relativeDimensionPart (threefoldMult ρ a b c d).map ((δ : ℤ) + n) ≠ ⊥ :=
    (TopologicalSpace.Opens.ne_bot_iff_nonempty _).2 ⟨z, hz⟩
  rw [threefoldMult_map] at hne
  have h := even_partIndex_graphComp_map_id_comp ρ a b c d m m' ⟨_, hne⟩
  subst hδ
  simp only [add_sub_cancel_left, Int.even_coe_nat] at h
  exact h

omit [CharZero k] in
/-- The product of two graph spaces is compact. -/
theorem compactSpace_graphSpace_prod (a b c d : ℕ) :
    CompactSpace ((graphSpace ρ a b).prod (graphSpace ρ c d)).toOver.left :=
  have := quasiCompact_graphAmbient ρ a b
  have := quasiCompact_graphAmbient ρ c d
  compactSpace_prod _ _

omit [CharZero k] in
/-- The product of three graph spaces, bracketed on the left, is compact. -/
theorem compactSpace_graphSpace_prod_prod (a b c d e f : ℕ) :
    CompactSpace
      (((graphSpace ρ a b).prod (graphSpace ρ c d)).prod (graphSpace ρ e f)).toOver.left :=
  have : QuasiCompact ((graphSpace ρ a b).prod (graphSpace ρ c d)).toOver.hom :=
    (smoothSeparated_prod (smoothSeparated_graphAmbient ρ a b)
      (smoothSeparated_graphAmbient ρ c d)).2.2
  have := quasiCompact_graphAmbient ρ e f
  compactSpace_prod _ _

omit [CharZero k] in
/-- The product of three graph spaces, bracketed on the right, is compact. -/
theorem compactSpace_graphSpace_prod_prod' (a b c d e f : ℕ) :
    CompactSpace
      ((graphSpace ρ a b).prod ((graphSpace ρ c d).prod (graphSpace ρ e f))).toOver.left :=
  have : QuasiCompact ((graphSpace ρ c d).prod (graphSpace ρ e f)).toOver.hom :=
    (smoothSeparated_prod (smoothSeparated_graphAmbient ρ c d)
      (smoothSeparated_graphAmbient ρ e f)).2.2
  have := quasiCompact_graphAmbient ρ a b
  compactSpace_prod _ _

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)

open PullbackSystem PullbackSystem.Classes

/-- **The classes of three windows.** -/
def threefoldClasses {a b c d : ℕ} (Z : (windowModules ρ P a d).FullSubcategory)
    (A : (windowModules ρ P c d).FullSubcategory) (B : (windowModules ρ P b c).FullSubcategory)
    (C : (windowModules ρ P a b).FullSubcategory) :
    Set ((⟨graphSpace ρ a d, (moduleWindowLift ρ P a d).obj Z⟩ : (smoothPullbackSystem k).Classes) ⟶
      ⟨((graphSpace ρ c d).prod (graphSpace ρ b c)).prod (graphSpace ρ a b),
        ((externalProduct (graphAmbient ρ c d ⨯ graphAmbient ρ b c) (graphAmbient ρ a b)).obj
          (liftProduct ρ b c d A.obj B.obj)).obj ((moduleWindowLift ρ P a b).obj C)⟩) :=
  {q | ∃ x, ∃ hx : IsEven x, x ∈ codimensionClasses (threefoldMult ρ a b c d).map
    (jetsDimension k H (2 * c) + jetsDimension k H (2 * b)) ((moduleWindowLift ρ P a d).obj Z) _ ∧
    q = classHom (threefoldMult ρ a b c d) x hx}

end LanglandsSatake

end
