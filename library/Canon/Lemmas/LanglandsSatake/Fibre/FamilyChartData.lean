import Canon.Lemmas.LanglandsSatake.Fibre.FamilyPairChart
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyShear
import Canon.Lemmas.LanglandsSatake.Fibre.FrameChartImmersion
import Canon.Lemmas.LanglandsSatake.Fibre.GraphTranslations

/-!
# The charts of the family of pairs

Let `F` be frames with a root over `R`, where `Spec R` is a chart `W` of the windows times the
line of roots, and let a chart of the graphs over an open `U` be the jets grafted with `F` over
`W`.  The map to pairs is there the shear of the second lattice by the jets, the projection
forgetting the jets and the action of the rows of `F`: so the family of pairs has a chart over `U`
whose target is closed, and a module invariant under the jets on the second factor satisfies its
hypothesis.

## Main definitions

* `LanglandsSatake.jetVariety`, `LanglandsSatake.jetActMap`, `LanglandsSatake.jetShear`
* `LanglandsSatake.chartGraft`
* `LanglandsSatake.FrameRows.rowsMap`, `LanglandsSatake.FrameRows.pairChart`

## Main results

* `LanglandsSatake.FrameRows.isClosedImmersion_pairChart_ι`
* `LanglandsSatake.FrameRows.nonempty_pairChart_invariance`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison
open scoped Polynomial
open Polynomial (X)

namespace LanglandsSatake

attribute [local simp] prod.lift_fst prod.lift_snd prod.lift_fst_assoc prod.lift_snd_assoc
  prod.map_fst prod.map_snd prod.map_fst_assoc prod.map_snd_assoc

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N a : ℕ}

section Jets

variable {Z : Over (Spec (CommRingCat.of k))}

/-- A lattice moved by matrices over the jets of a point. -/
def shearHom (j₀ : Z ⟶ baseOver k (JetAlgebra k H (2 * a)))
    (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) (JetAlgebra k H (2 * a)))
    (hC : ∀ j, ∃ D, C j * D = 1) : Z ⨯ ρ.latticeAmbient a k ⟶ Z ⨯ ρ.latticeAmbient a k :=
  prod.lift prod.fst (latticeShear ρ (prod.fst ≫ j₀) prod.snd C hC)

/-- Moving by matrices and then by inverse ones changes nothing. -/
theorem shearHom_comp (j₀ : Z ⟶ baseOver k (JetAlgebra k H (2 * a)))
    {C D : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) (JetAlgebra k H (2 * a))}
    (hC : ∀ j, ∃ E, C j * E = 1) (hD : ∀ j, ∃ E, D j * E = 1) (h : ∀ j, C j * D j = 1) :
    shearHom j₀ C hC ≫ shearHom j₀ D hD = 𝟙 _ := by
  refine Limits.prod.hom_ext (by simp [shearHom]) ?_
  refine Eq.trans ?_ (((latticeShear_latticeShear ρ
    (prod.fst ≫ j₀ : Z ⨯ ρ.latticeAmbient a k ⟶ _) prod.snd hC hD h)).trans
      (Category.id_comp _).symm)
  simp [shearHom, latticeShear, prod.comp_lift_assoc]

/-- The shear keeps the point. -/
@[reassoc]
theorem shearHom_jet_fst (j₀ : Z ⟶ affineJetScheme k H (2 * a)) :
    shearHom j₀ (fun j => ρ.jetMatrix j a) (fun j => ρ.jetMatrix_rightInverse j a) ≫ prod.fst =
      prod.fst :=
  prod.lift_fst _ _

/-- The lattice after the shear by jets is that moved by the jet. -/
@[reassoc]
theorem shearHom_jet_snd (j₀ : Z ⟶ affineJetScheme k H (2 * a)) :
    shearHom j₀ (fun j => ρ.jetMatrix j a) (fun j => ρ.jetMatrix_rightInverse j a) ≫ prod.snd =
      prod.lift (prod.fst ≫ j₀ ≫ jetGraph ρ a) prod.snd ≫ graphAct ρ a a := by
  refine (prod.lift_snd _ _).trans (congrArg (· ≫ graphAct ρ a a) ?_)
  exact congrArg (fun v => prod.lift v prod.snd) (Category.assoc _ _ _)

variable [Algebra.Smooth k (JetAlgebra k H (2 * a))]

variable (k H a) in
/-- The jets of order `2a` as a smooth variety. -/
abbrev jetVariety : SmoothVariety k :=
  parameterVariety k (JetAlgebra k H (2 * a))

variable (ρ a) in
/-- The jets acting on the windows. -/
def jetActMap : prodVariety (jetVariety k H a) (ambientVariety ρ a) ⟶ ambientVariety ρ a :=
  ObjectProperty.homMk (prod.map (jetGraph ρ a) (𝟙 _) ≫ graphAct ρ a a)

variable (ρ) in
/-- **The shear of a lattice by the jets of a point.** -/
def jetShear {Z : SmoothVariety k} (j₀ : Z ⟶ jetVariety k H a) :
    prodVariety Z (ambientVariety ρ a) ≅ prodVariety Z (ambientVariety ρ a) where
  hom := ObjectProperty.homMk
    (shearHom j₀.hom (fun j => ρ.jetMatrix j a) fun j => ρ.jetMatrix_rightInverse j a)
  inv := ObjectProperty.homMk (shearHom j₀.hom (fun j => (ρ.jetMatrix j a)⁻¹) fun j =>
    ⟨_, Matrix.nonsing_inv_mul _ (isUnit_det_jetMatrix ρ a j)⟩)
  hom_inv_id := ObjectProperty.hom_ext _ (shearHom_comp j₀.hom _ _ fun j =>
    Matrix.mul_nonsing_inv _ (isUnit_det_jetMatrix ρ a j))
  inv_hom_id := ObjectProperty.hom_ext _ (shearHom_comp j₀.hom _ _ fun j =>
    Matrix.nonsing_inv_mul _ (isUnit_det_jetMatrix ρ a j))

end Jets

/-- A map on a chart times a line: a map of the chart beside the coordinates of the line,
followed by a map out of both. -/
def chartGraft {C : Type*} [Category C] [HasBinaryProducts C] {Z S J W R A : C} (j : Z ⟶ J)
    (x : Z ⟶ W) (θ : W ⨯ S ≅ R) (G : J ⨯ R ⟶ A) : Z ⨯ S ⟶ A :=
  prod.lift (prod.fst ≫ j) (prod.map x (𝟙 S) ≫ θ.hom) ≫ G

/-- A graft over a line, multiplied with an identity. -/
theorem parameterProdMap_chartGraft {C : Type*} [Category C] [HasBinaryProducts C]
    {Z S J W R A L : C} {j : Z ⟶ J} {x : Z ⟶ W} {θ : W ⨯ S ≅ R} {G : J ⨯ R ⟶ A ⨯ S}
    {g : Z ⨯ S ⟶ A ⨯ S} (hg' : g = chartGraft j x θ G) (hg : g ≫ prod.snd = prod.snd) :
    parameterProdMap g (𝟙 (L ⨯ S)) =
      prod.lift (prod.map prod.fst (𝟙 S) ≫ prod.lift (prod.fst ≫ j) (prod.map x (𝟙 S) ≫ θ.hom))
          (prod.fst ≫ prod.snd) ≫
        prod.lift (prod.lift (prod.fst ≫ G ≫ prod.fst) prod.snd) (prod.fst ≫ G ≫ prod.snd) := by
  subst hg'
  rw [chartGraft, Category.assoc] at hg
  apply Limits.prod.hom_ext
  · apply Limits.prod.hom_ext <;> simp [parameterProdMap, chartGraft, prod.comp_lift_assoc]
  · have h := congrArg (prod.map (prod.fst : Z ⨯ L ⟶ Z) (𝟙 S) ≫ ·) hg
    simp [parameterProdMap, prod.comp_lift_assoc] at h ⊢
    exact h.symm

namespace FrameRows

variable {R : Type u} [CommRing R] [Algebra k R] (F : FrameRows ρ N a R)

section Rows

variable {W : Over (Spec (CommRingCat.of k))} (θ : W ⨯ baseOver k k[X] ≅ baseOver k R)

/-- The parameters of a chart moved to the last place. -/
def baseExchange (V : Over (Spec (CommRingCat.of k))) :
    (W ⨯ V) ⨯ baseOver k k[X] ≅ V ⨯ baseOver k R where
  hom := prod.lift (prod.fst ≫ prod.snd) (prod.map prod.fst (𝟙 _) ≫ θ.hom)
  inv := prod.lift (prod.lift (prod.snd ≫ θ.inv ≫ prod.fst) prod.fst)
    (prod.snd ≫ θ.inv ≫ prod.snd)
  hom_inv_id := by
    apply Limits.prod.hom_ext
    · apply Limits.prod.hom_ext <;> simp
    · simp
  inv_hom_id := by
    apply Limits.prod.hom_ext
    · simp
    · have e : prod.lift (prod.lift (prod.snd ≫ θ.inv ≫ prod.fst) prod.fst)
          (prod.snd ≫ θ.inv ≫ prod.snd) ≫ prod.map prod.fst (𝟙 (baseOver k k[X])) =
          (prod.snd : V ⨯ baseOver k R ⟶ _) ≫ θ.inv := by
        apply Limits.prod.hom_ext <;> simp
      simp [reassoc_of% e]

/-- The action of the rows of a chart. -/
def rowsHom : (W ⨯ ρ.latticeAmbient a k) ⨯ baseOver k k[X] ⟶
    (W ⨯ ρ.latticeAmbient (N + a) k) ⨯ baseOver k k[X] :=
  (baseExchange θ _).hom ≫ familyActHom ρ F.rows F.exists_rightInverse_rows ≫
    (baseExchange θ _).inv

/-- The rows keep the chart and the parameter. -/
theorem rowsHom_map_fst :
    F.rowsHom θ ≫ prod.map prod.fst (𝟙 _) = prod.map prod.fst (𝟙 _) := by
  have e : ∀ V : Over (Spec (CommRingCat.of k)),
      (baseExchange θ V).inv ≫ prod.map prod.fst (𝟙 _) = prod.snd ≫ θ.inv := fun V => by
    apply Limits.prod.hom_ext <;> simp [baseExchange]
  rw [rowsHom, Category.assoc, Category.assoc, e, reassoc_of% familyActHom_snd ρ F.rows
    F.exists_rightInverse_rows]
  simp [baseExchange]

/-- The rows are a closed immersion. -/
theorem isClosedImmersion_rowsHom : IsClosedImmersion (F.rowsHom θ).left := by
  have := isClosedImmersion_familyActHom ρ F.rows F.exists_rightInverse_rows
  have h₁ : IsIso (baseExchange θ (ρ.latticeAmbient a k)).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (baseExchange θ (ρ.latticeAmbient a k)).hom))
  have h₂ : IsIso (baseExchange θ (ρ.latticeAmbient (N + a) k)).inv.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (baseExchange θ (ρ.latticeAmbient (N + a) k)).inv))
  exact inferInstanceAs (IsClosedImmersion ((baseExchange θ (ρ.latticeAmbient a k)).hom.left ≫
    (familyActHom ρ F.rows F.exists_rightInverse_rows).left ≫
      (baseExchange θ (ρ.latticeAmbient (N + a) k)).inv.left))

variable {Z : Over (Spec (CommRingCat.of k))} (j₀ : Z ⟶ affineJetScheme k H (2 * a)) (x₀ : Z ⟶ W)

/-- The second lattice of the pairs of the grafted jets. -/
theorem familyRootPair_graphMap (g : Z ⨯ baseOver k k[X] ⟶ graphAmbient ρ a (N + a) ⨯ baseOver k k[X])
    (hg : g ≫ prod.snd = prod.snd)
    (hg' : g = chartGraft j₀ x₀ θ F.graphMap)
    (hf : (rootPolynomial (X : k[X]) a).Monic)
    (hfa : (rootPolynomial (X : k[X]) a).natDegree = a) :
    parameterProdMap g (𝟙 (ρ.latticeAmbient a k ⨯ baseOver k k[X])) ≫
        familyRootPair ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa ≫ prod.fst ≫ prod.snd =
      prod.map (shearHom j₀ (fun j => ρ.jetMatrix j a) fun j => ρ.jetMatrix_rightInverse j a)
          (𝟙 _) ≫
        prod.map (prod.map x₀ (𝟙 _)) (𝟙 _) ≫ F.rowsHom θ ≫ prod.fst ≫ prod.snd := by
  have hs := parameterProdMap_chartGraft (L := ρ.latticeAmbient a k) hg' hg
  have hl : familyRootPair ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa ≫
      prod.fst ≫ prod.snd = pairShift ρ (X : k[X]) (N + a) ≫ prod.fst ≫ graphAct ρ a (N + a) := by
    simp [familyRootPair, familyPair]
  rw [hl, hs, Category.assoc, F.graphMap_rootShift_act]
  simp [shearHom_jet_fst_assoc, shearHom_jet_snd, rowsHom, baseExchange,
    prod.comp_lift_assoc]

end Rows

attribute [local instance] smooth_line

section Rows

variable {W : SmoothVariety k} (θ : W.obj ⨯ baseOver k k[X] ≅ baseOver k R)

/-- **The action of the rows of a chart.** -/
def rowsMap :
    prodVariety (prodVariety W (ambientVariety ρ a)) (parameterVariety k k[X]) ⟶
      prodVariety (prodVariety W (ambientVariety ρ (N + a))) (parameterVariety k k[X]) :=
  ObjectProperty.homMk (F.rowsHom θ)

/-- The rows keep the chart and the parameter. -/
theorem rowsMap_fst :
    F.rowsMap θ ≫ parameterFst W (ambientVariety ρ (N + a)) (parameterVariety k k[X]) =
      parameterFst W (ambientVariety ρ a) (parameterVariety k k[X]) :=
  ObjectProperty.hom_ext _ (F.rowsHom_map_fst θ)

instance : IsClosedImmersion (toSchemeHom (F.rowsMap θ)) :=
  F.isClosedImmersion_rowsHom θ

end Rows

/-- The shear keeps the point of the chart. -/
theorem map_shear_map_fst {Z W X' S : Over (Spec (CommRingCat.of k))}
    (j₀ : Z ⟶ affineJetScheme k H (2 * a)) (x₀ : Z ⟶ W) (u : W ⟶ X') :
    ((prod.map (shearHom j₀ (fun j => ρ.jetMatrix j a) fun j => ρ.jetMatrix_rightInverse j a)
          (𝟙 S) ≫ prod.map (prod.map x₀ (𝟙 _)) (𝟙 S)) ≫ prod.map prod.fst (𝟙 S)) ≫
        prod.map u (𝟙 S) = prod.map prod.fst (𝟙 S) ≫ prod.map (x₀ ≫ u) (𝟙 S) := by
  apply Limits.prod.hom_ext <;> simp [shearHom_jet_fst_assoc]

/-- A map to pairs over a parameter is determined by its two parts. -/
theorem pair_hom_ext {A Y Y' S : Over (Spec (CommRingCat.of k))} {f g : A ⟶ (Y ⨯ Y') ⨯ S}
    (h₁ : f ≫ prod.map prod.fst (𝟙 S) = g ≫ prod.map prod.fst (𝟙 S))
    (h₂ : f ≫ prod.fst ≫ prod.snd = g ≫ prod.fst ≫ prod.snd) : f = g := by
  have h₃ := congrArg (· ≫ prod.fst) h₁
  have h₄ := congrArg (· ≫ prod.snd) h₁
  apply Limits.prod.hom_ext
  · apply Limits.prod.hom_ext
    · simpa using h₃
    · simpa using h₂
  · simpa using h₄

/-- A product with an identity keeps the second part. -/
theorem parameterProdMap_id_snd {X₁ Y₁ Z S : Over (Spec (CommRingCat.of k))}
    (f : X₁ ⨯ S ⟶ Y₁ ⨯ S) :
    parameterProdMap f (𝟙 (Z ⨯ S)) ≫ prod.fst ≫ prod.snd = prod.fst ≫ prod.snd := by
  simp [parameterProdMap]

/-- The point and the lattice after the shear are those of the action of the jets. -/
theorem map_shear_point {Z X' S : Over (Spec (CommRingCat.of k))}
    (j₀ : Z ⟶ affineJetScheme k H (2 * a)) (r : Z ⟶ X') :
    prod.map (shearHom j₀ (fun j => ρ.jetMatrix j a) fun j => ρ.jetMatrix_rightInverse j a)
        (𝟙 S) ≫ prod.fst ≫ prod.map r (𝟙 _) =
      prod.lift (prod.fst ≫ prod.fst ≫ r) (prod.fst ≫ prod.map j₀ (𝟙 (ρ.latticeAmbient a k))) ≫
        prod.map (𝟙 X') (prod.map (jetGraph ρ a) (𝟙 _) ≫ graphAct ρ a a) := by
  apply Limits.prod.hom_ext <;>
    simp [shearHom_jet_fst_assoc, shearHom_jet_snd, prod.comp_lift_assoc]
  rw [← Category.assoc prod.fst (prod.map _ _)]
  congr 1
  apply Limits.prod.hom_ext <;> simp

/-- The point and the lattice are those of the projection from the jets. -/
theorem map_point {Z X' S : Over (Spec (CommRingCat.of k))}
    (j₀ : Z ⟶ affineJetScheme k H (2 * a)) (r : Z ⟶ X') :
    (prod.fst : (Z ⨯ ρ.latticeAmbient a k) ⨯ S ⟶ _) ≫ prod.map r (𝟙 _) =
      prod.lift (prod.fst ≫ prod.fst ≫ r) (prod.fst ≫ prod.map j₀ (𝟙 (ρ.latticeAmbient a k))) ≫
        prod.map (𝟙 X') prod.snd := by
  apply Limits.prod.hom_ext <;> simp

variable (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)

/-- The graphs keep the parameter. -/
theorem rootLatticeMap_snd :
    rootLatticeMap (N := N) ρ a hf hfa ≫ prodVarietySnd _ _ = prodVarietySnd _ _ :=
  ObjectProperty.hom_ext _ (prod.lift_snd _ _)

/-- The windows keep the parameter. -/
theorem rootInclusionMap_snd :
    rootInclusionMap (N := N) ρ a hf hfa ≫ prodVarietySnd _ _ = prodVarietySnd _ _ :=
  ObjectProperty.hom_ext _ (familyActHom_snd ρ _ _)

/-- The map to pairs lies over the lattice of the graph. -/
theorem familyRootPairMap_parameterFst :
    familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa ≫
        parameterFst (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))
          (parameterVariety k k[X]) =
      parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a) (parameterVariety k k[X]) ≫
        rootLatticeMap ρ a hf hfa :=
  (familyRootPairMap_first ρ X (N + a) (rootPolynomial X a) hf hfa).trans
    (ObjectProperty.hom_ext _ (insertFactor_map_fst (R := k[X]) (ρ.latticeAmbient a k)
      (familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) hf hfa) (prod.lift_snd _ _)))

variable [Algebra.Smooth k (JetAlgebra k H (2 * a))] {W : SmoothVariety k}
  (θ : W.obj ⨯ baseOver k k[X] ≅ baseOver k R)
  {D : (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj.left.Opens}
  {off U : (ambientVariety ρ N).obj.left.Opens}
  (Γ : SourceChart (rootLatticeMap (N := N) ρ a hf hfa) (rootInclusionMap ρ a hf hfa) D off U)
  (j₀ : Γ.source ⟶ jetVariety k H a) (x₀ : Γ.source ⟶ W)
  (hΓ : (Γ.γ ≫ openInclusion _ _).hom = chartGraft j₀.hom x₀.hom θ F.graphMap)
  (u : W ⟶ ambientVariety ρ N) (hx : x₀ ≫ u = Γ.point₀)

/-- The shear of the second lattice over the parameters. -/
def chartShear :
    prodVariety (prodVariety Γ.source (ambientVariety ρ a)) (parameterVariety k k[X]) ≅
      prodVariety (prodVariety Γ.source (ambientVariety ρ a)) (parameterVariety k k[X]) where
  hom := prodVarietyMap (jetShear ρ j₀).hom _
  inv := prodVarietyMap (jetShear ρ j₀).inv _
  hom_inv_id := ObjectProperty.hom_ext _ ((prod.map_map _ _ _ _).trans (by
    rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id, Category.comp_id]
    exact prod.map_id_id))
  inv_hom_id := ObjectProperty.hom_ext _ ((prod.map_map _ _ _ _).trans (by
    rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id, Category.comp_id]
    exact prod.map_id_id))

include hΓ hx in
/-- **The map to pairs on the chart.** -/
theorem pairSource_familyRootPairMap
    (π : prodVariety (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a))
        (parameterVariety k k[X]) ⟶
      prodVariety (prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a)))
        (parameterVariety k k[X]))
    (hπhom : π.hom = familyRootPair ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)
    (hπ : π ≫ parameterFst _ _ _ = parameterFst _ _ _ ≫ rootLatticeMap ρ a hf hfa) :
    Γ.pairSource (ambientVariety ρ a) ≫ π =
      (chartShear hf hfa Γ j₀).hom ≫
        prodVarietyMap (prodVarietyMap x₀ (ambientVariety ρ a)) (parameterVariety k k[X]) ≫
          F.rowsMap θ ≫
            pairTarget (rootInclusionMap ρ a hf hfa) (ambientVariety ρ (N + a)) u := by
  have hq := rootLatticeMap_snd (ρ := ρ) (N := N) hf hfa
  have he := rootInclusionMap_snd (ρ := ρ) (N := N) hf hfa
  have hfst : (Γ.pairSource (ambientVariety ρ a) ≫ π) ≫ parameterFst _ _ _ =
      ((chartShear hf hfa Γ j₀).hom ≫
        prodVarietyMap (prodVarietyMap x₀ (ambientVariety ρ a)) (parameterVariety k k[X]) ≫
          F.rowsMap θ ≫ pairTarget (rootInclusionMap ρ a hf hfa) (ambientVariety ρ (N + a)) u) ≫
        parameterFst _ _ _ := by
    simp only [Category.assoc]
    rw [hπ, ← Category.assoc, Γ.pairSource_fst hq he, pairTarget_fst he,
      ← Category.assoc (F.rowsMap θ), rowsMap_fst, Category.assoc, Category.assoc, Γ.γ_comp, ← hx]
    refine ObjectProperty.hom_ext _ ?_
    simp only [← Category.assoc]
    exact congrArg (· ≫ (rootInclusionMap (N := N) ρ a hf hfa).hom)
      (map_shear_map_fst (ρ := ρ) (a := a) j₀.hom x₀.hom u.hom).symm
  refine ObjectProperty.hom_ext _ (pair_hom_ext (congrArg (fun m => m.hom) hfst) ?_)
  have h := F.familyRootPair_graphMap θ j₀.hom x₀.hom (Γ.γ ≫ openInclusion _ _).hom
    (congrArg (fun m => m.hom) (Γ.γ_snd hq he)) hΓ hf hfa
  rw [ObjectProperty.FullSubcategory.comp_hom, hπhom]
  refine (Category.assoc _ _ _).trans (h.trans ?_)
  symm
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
  refine congrArg (fun m => _ ≫ _ ≫ _ ≫ m) ?_
  exact parameterProdMap_id_snd _

omit [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
/-- The map `q` of pairs is that of the graphs with an identity. -/
theorem familyQMap_eq :
    familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a) hf hfa =
      prodVarietyParameterMap (rootLatticeMap (N := N) ρ a hf hfa)
        (𝟙 (prodVariety (ambientVariety ρ a) (parameterVariety k k[X]))) :=
  ObjectProperty.hom_ext _ (familyQ_eq_parameterProdMap ρ (rootPolynomial (X : k[X]) a) hf hfa)

omit [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
/-- The map `e` of pairs is that of the windows with an identity. -/
theorem familyEMap_eq :
    familyEMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
        (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) =
      prodVarietyParameterMap (rootInclusionMap (N := N) ρ a hf hfa)
        (𝟙 (prodVariety (ambientVariety ρ a) (parameterVariety k k[X]))) :=
  ObjectProperty.hom_ext _ (insertFactor_eq_parameterProdMap (R := k[X]) (ρ.latticeAmbient a k)
    (familyInclusion ρ (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N) (rootPolynomial (X : k[X]) a)
      (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa))

variable [IsOpenImmersion (toSchemeHom u)] (hu : Set.range (toSchemeHom u) = U)

/-- **The chart of the family of pairs.** -/
def pairChart :
    FamilyChart (prodVarietyFst (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
        (parameterVariety k k[X]))
      (familyEMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
        (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N))
      (familyQMap ρ a (N + a) (rootPolynomial X a) hf hfa)
      (toSchemeHom (parameterFst _ _ _) ⁻¹ᵁ D) (toSchemeHom (prodVarietyFst _ _) ⁻¹ᵁ off)
      (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)
      (prodVarietySnd _ _)
      (parameterFst (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))
        (parameterVariety k k[X]))
      (rootInclusionMap ρ a hf hfa) (prodVarietyFst _ _) U :=
  Γ.pairChart (rootLatticeMap_snd hf hfa) (rootInclusionMap_snd hf hfa)
    (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)
    (familyRootPairMap_parameterFst hf hfa) u hu (prodVarietyMap x₀ _) (chartShear hf hfa Γ j₀)
    (F.rowsMap θ) (F.rowsMap_fst θ) (F.pairSource_familyRootPairMap hf hfa θ Γ j₀ x₀ hΓ u hx
      (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa) rfl
      (familyRootPairMap_parameterFst hf hfa))
    (familyQMap_eq hf hfa) (familyEMap_eq hf hfa)

/-- **Its target is closed in the open.** -/
theorem isClosedImmersion_pairChart_ι :
    IsClosedImmersion (toSchemeHom (F.pairChart hf hfa θ Γ j₀ x₀ hΓ u hx hu).ι) :=
  Γ.isClosedImmersion_pairChart_ι _ _ _ _ u hu _ _ _ _ _ _ _

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  {M : Hol.{w} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}

include I in
/-- **Invariance under the jets on the second factor gives the invariance of the chart.** -/
theorem nonempty_pairChart_invariance
    (hM : Nonempty ((P.holPull (ObjectProperty.homMk
        (prod.map (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom) :
          prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
            prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M ≅
      (P.holPull (ObjectProperty.homMk (prod.map (𝟙 (ambientVariety ρ N).obj)
        (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom) :
          prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
            prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M)) :
    Nonempty ((P.holPull ((F.pairChart hf hfa θ Γ j₀ x₀ hΓ u hx hu).τ.inv ≫
          (F.pairChart hf hfa θ Γ j₀ x₀ hΓ u hx hu).forget ≫
          (F.pairChart hf hfa θ Γ j₀ x₀ hΓ u hx hu).point₀)).obj M ≅
      (P.holPull ((F.pairChart hf hfa θ Γ j₀ x₀ hΓ u hx hu).forget ≫
          (F.pairChart hf hfa θ Γ j₀ x₀ hΓ u hx hu).point₀)).obj M) := by
  let C := F.pairChart hf hfa θ Γ j₀ x₀ hΓ u hx hu
  let g : prodVariety (prodVariety Γ.source (ambientVariety ρ a)) (parameterVariety k k[X]) ⟶
      prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) :=
    ObjectProperty.homMk (prod.lift (prod.fst ≫ prod.fst ≫ Γ.point₀.hom)
      (prod.fst ≫ prod.map j₀.hom (𝟙 _)))
  refine C.nonempty_pull_invariance P I g ?_ ?_ hM
  · exact ObjectProperty.hom_ext _ (map_shear_point (ρ := ρ) (a := a) j₀.hom Γ.point₀.hom)
  · exact ObjectProperty.hom_ext _ (map_point (ρ := ρ) (a := a) j₀.hom Γ.point₀.hom)

end FrameRows

end LanglandsSatake

end
