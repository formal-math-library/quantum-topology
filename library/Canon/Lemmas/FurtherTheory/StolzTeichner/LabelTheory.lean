import Canon.Lemmas.FurtherTheory.StolzTeichner.ConstantTheory
import Canon.Lemmas.FurtherTheory.StolzTeichner.LabelTwist
import Canon.Lemmas.FurtherTheory.StolzTeichner.Summand

/-!
# Field theories of the twist of a set of labels

An element `i` of a finite set `F` of labels gives a field theory twisted by `labelTwist F`: a
function on the labellings of the components of a bordism acts by its value at the labelling with
the constant label `i`.

## Main definitions

* `FurtherTheory.labelTheory i g`: the field theory.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open ModuleSheaf Bordism FiniteCovering

variable {S : CSManifold.{0}} {Y₀ Y₁ : Collar S} {F : Type} [Finite F] (i : F)

/-- The labelling with a constant label. -/
def Bordism.constLabels (B : Bordism Y₀ Y₁) (U : Opens S.space) : (B.labels F).Section U :=
  ⟨fun _ => ⟨fun _ => i, .const i⟩, .const i⟩

/-- The value at the labelling with a constant label. -/
def Bordism.evalLabel (B : Bordism Y₀ Y₁) :
    Hom (.id S) ((B.labels F).sheaf (functionsSheaf S)) (functionsSheaf S) :=
  .ofLinear
    (fun U => { value le_rfl (B.constLabels i U) with
      map_smul' := fun a x => (value_smul le_rfl _ a x).trans
        (congrArg (· • value le_rfl (B.constLabels i U) x) (S.restrict_refl U a)) })
    (fun _ => continuous_value' _ _)
    (fun {_ U'} h x => (restrict_value le_rfl h (B.constLabels i U') x).symm) fun _ _ => rfl

/-- The function that is one on the labelling with the constant label `j` and zero elsewhere. -/
theorem Bordism.evalLabel_delta {B : Bordism Y₀ Y₁} (h : ∀ s, ∃ x : B.core, B.surface.proj x = s)
    (j : F) : (B.evalLabel i).app ⊤ (delta (B.constLabels j ⊤)) = truthValue S ⊤ (i = j) := by
  refine value_delta _ le_rfl (B.constLabels i ⊤) fun s => ⟨fun e => ?_, fun e => ?_⟩
  · exact congrFun (congrArg Subtype.val e) ⟨(h s).choose, (h s).choose_spec⟩
  · subst e
    rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} [K.Boundaryless]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]

/-- The field theory of a label. -/
def labelTheory (g : C^∞⟮I, X; K, Z⟯) : FieldTheory (labelTwist F K Z) I X g :=
  let Φ := constantTheory g
  { obj := Φ.obj
    map := Φ.map
    isPullback_map := Φ.isPullback_map
    map_id := Φ.map_id
    map_comp := Φ.map_comp
    map_flip := Φ.map_flip
    act := fun {S} _ _ B => (mulBilinear S).precomp (B.toBordism.evalLabel i) (Hom.id _)
    one_act := fun {S} _ U x => one_mul (M := S.functions U) _
    glue_act := fun {S} _ _ _ _ _ _ _ U x₂ x₁ e => mul_assoc (G := S.functions U) _ _ _
    map_act := fun {_ S f} _ _ _ _ _ B φ _ _ _ _ U x e => by
      have hx := φ.value_pullLabels φ.isFibrewise le_rfl (B.toBordism.constLabels i U) le_rfl x
        le_rfl
      rw [(functionsSheaf _).restrict_refl] at hx
      exact (map_mul (f.pullback U).toAlgHom _ _).trans
        (congrArg (mulBilinear _ |>.app _ · ((pullbackMap f).app U e)) hx.symm)
    union := Φ.union
    isTensor_union := Φ.isTensor_union
    union_comm := Φ.union_comm
    union_assoc := Φ.union_assoc
    map_union := Φ.map_union
    act_union := fun {S} _ _ _ _ _ _ _ C _ _ _ _ _ _ _ _ U _ _ _ _ p q h h' => mul_comm q p ▸
      mul_mul_mul_comm_of_parity (S.functions U).toSuperCommAlgebra h'
        (h.value le_rfl (C.toBordism.constLabels i U))
    unit := Φ.unit
    isFreeOn_unit := Φ.isFreeOn_unit
    map_unit := Φ.map_unit
    unit_union := Φ.unit_union }

end FurtherTheory

end
