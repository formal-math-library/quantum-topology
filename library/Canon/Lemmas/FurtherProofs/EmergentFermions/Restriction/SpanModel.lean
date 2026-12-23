/-
A connected fusion 2-category is the span of the endomorphisms of its unit.
-/
import Canon.Lemmas.FurtherTheory.FusionTwo.MonoidalEquivalenceTrans
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceSymm
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ConnectedModel
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.SpanLinear

/-!
# Recognition of spans

Let `S` be a fusion subcategory of the endomorphisms of the unit of a fusion 2-category.  A
connected fusion 2-category with `S` as the braided category of endomorphisms of its unit is the
span of `S`.

* `FurtherProofs.EmergentFermions.toSpan`: functors to the endomorphisms of the unit of the span.
* `FurtherProofs.EmergentFermions.areMonoidallyEquivalent_span`: the recognition.
-/

universe w w₁ v u w₂ v₂ u₂

open CategoryTheory Bicategory Limits TensorCat HigherFusion Functor.LaxMonoidal

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w₁, v} M] {MC : MonoidalBicategory M}

section Lift

variable {S : ObjectProperty (EndMonoidal MC.tensorUnit.unit)} [S.IsMonoidal]
  [S.IsStableUnderRetracts] {E : Type*} [Category E] (φ : E ⥤ EndMonoidal MC.tensorUnit.unit)
  (hφ : ∀ X, S (φ.obj X))

/-- A functor to the endomorphisms of the unit in `S`, as one to those of the unit of the span. -/
def toSpan : E ⥤ EndMonoidal (span S).monoidal.tensorUnit.unit where
  obj X := ⟨φ.obj X, S.prop_of_iso (λ_ _ ≪≫ ρ_ _).symm (hφ X)⟩
  map f := ⟨φ.map f⟩
  map_id X := Restriction.Cell.ext (φ.map_id X)
  map_comp f g := Restriction.Cell.ext (φ.map_comp f g)

instance [MonoidalCategory E] [φ.Monoidal] : (toSpan φ hφ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Restriction.iso (Functor.Monoidal.εIso φ)
      μIso X Y := Restriction.iso (Functor.Monoidal.μIso φ X Y)
      μIso_hom_natural_left f X := Restriction.Cell.ext (μ_natural_left φ f X)
      μIso_hom_natural_right X f := Restriction.Cell.ext (μ_natural_right φ X f)
      associativity X Y Z := Restriction.Cell.ext (associativity φ X Y Z)
      left_unitality X := Restriction.Cell.ext (left_unitality φ X)
      right_unitality X := Restriction.Cell.ext (right_unitality φ X) }

instance [φ.Full] : (toSpan φ hφ).Full where
  map_surjective η := ⟨φ.preimage (Restriction.Cell.val η), Restriction.Cell.ext (φ.map_preimage _)⟩

instance [φ.Faithful] : (toSpan φ hφ).Faithful where
  map_injective h := φ.map_injective (congrArg Restriction.Cell.val h)

/-- A functor which meets all of `S` meets all endomorphisms of the unit of the span. -/
theorem essSurj_toSpan (hS : φ.essImage = S) : (toSpan φ hφ).EssSurj where
  mem_essImage p := by
    obtain ⟨X, ⟨e⟩⟩ : φ.essImage (Restriction.Hom.hom p) :=
      hS ▸ S.prop_of_iso (X := 𝟙 _ ≫ Restriction.Hom.hom p ≫ 𝟙 _) (λ_ _ ≪≫ ρ_ _)
        (Restriction.Hom.mem p)
    exact ⟨X, ⟨Restriction.iso e⟩⟩

variable {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [Preadditive E]

instance [φ.Additive] : (toSpan φ hφ).Additive where
  map_add := Restriction.Cell.ext φ.map_add

instance [Linear k E] [φ.Linear k] : (toSpan φ hφ).Linear k where
  map_smul η c := Restriction.Cell.ext (φ.map_smul c η)

end Lift

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [IsFusion k (EndMonoidal MC.tensorUnit.unit)]
  (S : ObjectProperty (EndMonoidal MC.tensorUnit.unit)) [IsFusionSubcategory k S]
  {D : Type u₂} [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopIsMultifusion

/-- **A connected fusion 2-category is the span of the endomorphisms of its unit.** -/
theorem areMonoidallyEquivalent_span (hC : IsFusionTwoCategory k MC)
    (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
    (hD : IsFusionTwoCategory k MD)
    (hconn : ∀ d : D, ¬ IsZero (𝟙 d) → ∃ f : MD.tensorUnit.unit ⟶ d, ¬ IsZero f)
    (θ' : MD.tensorUnit.lApp MD.tensorUnit.unit ≅ MD.tensorUnit.rApp MD.tensorUnit.unit)
    (φ : EndMonoidal MD.tensorUnit.unit ⥤ EndMonoidal MC.tensorUnit.unit)
    (hφ : letI := UnitBraiding.endSwapBraided MD.tensorUnit θ'
      letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      Nonempty φ.Braided)
    (hφk : φ.Additive ∧ φ.Linear k) [φ.Full] [φ.Faithful] (hS : φ.essImage = S) :
    AreMonoidallyEquivalent k MD (span S).monoidal := by
  have := hD.isLinear.toLocallyLinear
  have := isFusion_endUnit hD
  have := isFusion_span S hC
  let := UnitBraiding.endSwapBraided MD.tensorUnit θ'
  let := UnitBraiding.endSwapBraided MC.tensorUnit θ
  obtain ⟨hφ⟩ := hφ
  obtain ⟨hφa, hφl⟩ := hφk
  obtain ⟨B, _, _, _, _, _, hB, Φ, _, hΦ, _⟩ :=
    exists_isBraidedEquivalent_small k (EndMonoidal MD.tensorUnit.unit)
  have : MonoidalPreadditive B := hB.monoidalPreadditiveB
  have : MonoidalLinear k B := hB.monoidalLinear
  obtain ⟨Pr⟩ := Suspension.nonempty_products.{w, w, w} k B
  have hmem (X) : S (φ.obj X) := hS ▸ φ.obj_mem_essImage X
  have := essSurj_toSpan φ hmem hS
  have : (toSpan φ hmem).IsEquivalence := {}
  have := hΦ.1
  have := hΦ.2.1
  refine FurtherTheory.areMonoidallyEquivalent_trans (areMonoidallyEquivalent_symm k
    (Reduction.areMonoidallyEquivalent_products hD hconn Pr θ' Φ hΦ
      fun X Y => Functor.LaxBraided.braided X Y))
    (Reduction.areMonoidallyEquivalent_products_of_generated (MD := (span S).monoidal)
      ((span S).isLinear_monoidal k hC.isLinear) (isFiniteSemisimple_span S hC)
      (separableMonadsSplit_span S hC) (fun X => ?_) Pr (Restriction.iso θ) (Φ ⋙ toSpan φ hmem)
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
      fun X Y => Restriction.Cell.ext (Functor.LaxBraided.braided (F := Φ ⋙ φ) X Y))
  obtain ⟨adj, σ, hσ⟩ := X.mark.exists_adjunction
  exact ⟨⟨X.mark.point, S.prop_of_iso (λ_ _).symm X.mark.mem⟩,
    ⟨X.mark.back, S.prop_of_iso (whiskerLeftIso _ (ρ_ _)).symm X.mark.mem⟩,
    ⟨⟨adj.unit⟩, ⟨adj.counit⟩, Restriction.Cell.ext adj.left_triangle,
      Restriction.Cell.ext adj.right_triangle⟩, ⟨σ⟩, Restriction.Cell.ext hσ⟩

end FurtherProofs.EmergentFermions
