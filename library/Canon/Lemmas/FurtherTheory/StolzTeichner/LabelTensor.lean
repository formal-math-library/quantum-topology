import Canon.Lemmas.FurtherTheory.StolzTeichner.LabelTheory
import Canon.Lemmas.FurtherTheory.StolzTeichner.TensorTheory

/-!
# Tensor products of the field theories of labels

The tensor product of the twists of two sets of labels is the twist of the set of pairs, and the
tensor product of the field theories of two labels is the field theory of their pair.

## Main definitions

* `FurtherTheory.labelProduct F G`: the tensor product of the twists.
* `FurtherTheory.labelTensor i j g`: the tensor product of the field theories.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open ModuleSheaf Bordism FiniteCovering

variable {F G : Type} [Finite F] [Finite G]

/-- The map of labellings given by a map of labels. -/
def Bordism.mapLabels {S : CSManifold.{0}} {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁) (a : F → G) :
    FiniteCovering.Map (.id S) (B.labels F) (B.labels G) where
  app _ l := ⟨a ∘ l.1, l.2.comp a⟩
  isSection h _ hσ := ((B.labels F).isSection_restrict h hσ).comp a

/-- The product of functions on the labellings by elements of two sets. -/
def Bordism.pairLabels {S : CSManifold.{0}} {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁) :
    Bilinear ((B.labels F).sheaf (functionsSheaf S)) ((B.labels G).sheaf (functionsSheaf S))
      ((B.labels (F × G)).sheaf (functionsSheaf S)) :=
  mul (B.mapLabels Prod.fst) (B.mapLabels Prod.snd)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} [K.Boundaryless]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]

variable (F G K Z) in
/-- The tensor product of the twists of two sets of labels is the twist of the pairs. -/
def labelProduct : (labelTwist F K Z).Product (labelTwist G K Z) (labelTwist (F × G) K Z) where
  mul B := B.pairLabels
  isTensor_mul B := isTensor_mul fun s => ⟨fun l l' h => Subtype.ext (funext fun x => Prod.ext
      (congrFun (congrArg Subtype.val (congrArg Prod.fst h)) x)
      (congrFun (congrArg Subtype.val (congrArg Prod.snd h)) x)),
    fun l => ⟨⟨fun x => (l.1.1 x, l.2.1 x), l.1.2.prodMk l.2.2⟩, rfl⟩⟩
  map_mul {S' _ f} _ _ _ _ _ B φ U x y :=
    φ.ext_pullLabels φ.isFibrewise fun V hV σ W hW hU => by
      refine (φ.value_pullLabels φ.isFibrewise hV σ hW _ hU).trans (Eq.symm ?_)
      exact (congrArg₂ (mulBilinear S' |>.app W · ·)
        (φ.value_pullLabels φ.isFibrewise hV ((B.mapLabels Prod.fst).push σ) hW x hU)
        (φ.value_pullLabels φ.isFibrewise hV ((B.mapLabels Prod.snd).push σ) hW y hU)).trans
          (map_mul ((S'.restrict hW).toAlgHom.comp (f.pullback V).toAlgHom) _ _).symm
  glue_mul {S} _ _ _ _ _ _ _ U _ _ _ _ p _ hp hq := ext_value fun V hV σ => by
    rw [mul_comm p]
    refine Eq.trans ?_ (map_zsmul (value hV σ) _ _).symm
    exact mul_mul_mul_comm_of_parity (S.functions V).toSuperCommAlgebra (hq.value hV _)
      (hp.value hV _)
  mul_one {S} _ := ext_value fun V _ σ => one_mul (M := S.functions V) _
  union_mul {S} _ _ _ _ _ _ _ _ _ _ U _ _ _ _ p _ hp hq := ext_value fun V hV σ => by
    rw [mul_comm p]
    refine Eq.trans ?_ (map_zsmul (value hV σ) _ _).symm
    exact mul_mul_mul_comm_of_parity (S.functions V).toSuperCommAlgebra (hq.value hV _)
      (hp.value hV _)

/-- The tensor product of the field theories of two labels is the field theory of their pair. -/
def labelTensor (i : F) (j : G) (g : C^∞⟮I, X; K, Z⟯) :
    FieldTheory.TensorProduct (labelProduct F G K Z) (labelTheory i g) (labelTheory j g)
      (labelTheory (i, j) g) where
  mul {S} _ := mulBilinear S
  isTensor_mul {S} _ := isTensor_mulBilinear S
  map_mul {_ S f} _ _ _ U e e' := map_mul (f.pullback U).toAlgHom (show S.functions U from e) e'
  act_mul {S} _ _ B U x y e e' p q hp hq := by
    rw [mul_comm p]
    exact mul_mul_mul_comm_of_parity (S.functions U).toSuperCommAlgebra hq
      (hp.value le_rfl (B.toBordism.constLabels j U))
  union_mul {S} _ _ _ _ U _ _ _ _ p _ hp hq := by
    rw [mul_comm p]
    exact mul_mul_mul_comm_of_parity (S.functions U).toSuperCommAlgebra hq hp
  mul_unit {S} _ _ := one_mul (1 : S.functions ⊤)

end FurtherTheory

end
