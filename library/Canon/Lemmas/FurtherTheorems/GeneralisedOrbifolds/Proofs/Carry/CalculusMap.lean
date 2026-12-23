/-
Bordisms with graphs that are equal by graphical calculus have one map.
-/
import Canon.DefectTQFT.Proofs.FRS.ClosedSubstitution
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.MapSubstitution
import Canon.Homfly.GraphBasis.Proofs.Closed.Unique
import Canon.Homfly.GraphBasis.Proofs.Theory.DiagramSubstitution
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Calculus
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.CubeColumn

/-!
# Graphical calculus does not change the maps of a theory

A local function of bordisms with graphs, such as the map that a Reshetikhin–Turaev theory gives to
them, takes one value on bordisms that are equal by graphical calculus.

## Main results

* `DefectTQFT.RTTheory.isLocalFunction_map`: the map of a bordism is a local function.
* `FurtherTheorems.GeneralisedOrbifolds.IsEqualInCalculus.apply_eq`: local functions do not see
  graphical calculus.
* `DefectTQFT.RTTheory.map_eq_of_isEqualInCalculus`: bordisms equal by graphical calculus have one
  map.
-/

open BordismB CategoryTheory DGGPR DGGPR.Spanning MonoidalCategory RibbonGraphB Set
open SkeinStructure.GraphBasis
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

section Theory

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- **The map of a bordism is a local function** of the bordism with its graph. -/
theorem DefectTQFT.RTTheory.isLocalFunction_map (hθ : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hr : r ^ 2 = TensorCat.premodularDim k θ)
    (Z : RTTheory k θ r) {S S' : DecoratedSurface C} :
    IsLocalFunction k θ fun W : DecoratedCobordism S S' => Z.map W where
  congr h := Z.isGraphTQFT.1.map_congr _ _ h
  substitution {ι} _ X Y E F hF c hsum W hW := by
    have huniq : HasUniqueInvariant k θ r := hasUniqueInvariant hθ
    cases isEmpty_or_nonempty ι
    · exact Finset.sum_eq_zero fun a _ => isEmptyElim a
    apply ModuleCat.hom_ext
    refine LinearMap.ext_on_range
      (IsUniversalConstruction.span_fillings Z.isGraphTQFT.2.1 S) fun M => ?_
    change _ = (0 : Z.obj S')
    refine Z.eq_zero_of_forall_value _ fun N => ?_
    choose V hV using fun a => DecoratedCobordism.exists_isGluing M (W a)
    choose P hP using fun a => DecoratedCobordism.exists_isGluing (V a) N
    have hfam : IsDiagramFamily V F := by
      obtain ⟨B, χ, U, rest, n, hU, hcU, hχ, hinj, hpos, hr₁, hr₂, hW⟩ := hW
      obtain ⟨B', χ', rest', n', hχ', hr₁', hr₂', hV'⟩ := RT.exists_columnChart_of_isGluing_right
        (Fs := fun a => diagramColumnFigure (F a)) ⟨hU, hχ, hinj, hpos⟩ hcU hr₁ hr₂
        (fun _ _ hz => hz.2) hW hV
      exact ⟨B', χ', U, rest', n', hU, hcU, hχ'.contMDiffOn, hχ'.injOn, hχ'.preservesAt, hr₁', hr₂',
        hV'⟩
    obtain ⟨A, Q, hA, hAQ⟩ := (hfam.glued_left hP).exists_parts
    have key : ∀ a, DefectTQFT.closedValue Z.map Z.unit (A a) =
        SkeinStructure.GraphBasis.closedValue k θ r (A a) := fun a => by
      obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ :=
        SkeinStructure.GraphBasis.exists_closedValue_eq hθ hS hr huniq (A a) (hAQ a).1
      obtain ⟨T', hT', hval'⟩ := Z.exists_closedValue_eq (A a) (hAQ a).1
      obtain rfl := InManifold.ext_figure (hT'.trans hT.symm)
      exact (hval' z hz).trans (hval z hz).symm
    calc _ = (∑ a, c a * SkeinStructure.GraphBasis.closedValue k θ r (A a)) *
            DefectTQFT.closedValue Z.map Z.unit Q := by
          simp only [ModuleCat.hom_sum, ModuleCat.hom_smul, LinearMap.sum_apply,
            LinearMap.smul_apply, map_sum, map_smul, Finset.sum_mul, smul_eq_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← key, mul_assoc, ← Z.closedValue_of_isGluing (hAQ a).2, DefectTQFT.closedValue,
            Z.vector_of_isGluing (hP a), Z.vector_of_isGluing (hV a)]
          rfl
      _ = 0 := by
          rw [sum_mul_closedValue_eq_zero_of_connected hθ hS hr huniq hF hA (fun a => (hAQ a).1) c
            hsum, zero_mul]

end Theory

namespace FurtherTheorems.GeneralisedOrbifolds

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S S' : DecoratedSurface V} {W : BordismB S.surface S'.surface}
  {k : Type*} [CommRing k] [Preadditive V] [Linear k V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  {N : Type*} [AddCommGroup N] [Module k N] {v : DecoratedCobordism S S' → N}

/-- A local function vanishes on the relations of graphical calculus. -/
theorem IsSkeinRelation.sum_smul_eq_zero (hv : IsLocalFunction k θ v) {n : ℕ} {c : Fin n → k}
    {R : Fin n → CobordismGraph (S := S) (S' := S') W} (h : IsSkeinRelation θ c R) (w : ℤ) :
    ∑ i, c i • v ⟨W, R i, w⟩ = 0 := by
  obtain ⟨β, X, Y, D, E, hβ, hout, hin, hdef, hsum⟩ := h
  cases isEmpty_or_nonempty (Fin n)
  · exact Finset.sum_eq_zero fun i _ => isEmptyElim i
  obtain ⟨χ, U, rest, hU, hcU, hχ, hinj, hor, hr₁, hr₂, hfig⟩ :=
    exists_column_of_cube hβ D (fun i => (R i).figure) hout hin
  exact hv.substitution D hdef c hsum _ ⟨W, χ, U, rest, w, hU, hcU, hχ, hinj, hor, hr₁, hr₂,
    fun i => ⟨.refl _ _ _, ⟨fun x => W.orientation.preservesAt_id x,
      ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩, rfl,
      (BordismFigure.map_id_eq _).trans (hfig i)⟩⟩

/-- **Local functions do not see graphical calculus.** -/
theorem IsEqualInCalculus.apply_eq (hv : IsLocalFunction k θ v) {M M' : DecoratedCobordism S S'}
    (h : IsEqualInCalculus k θ M M') : v M = v M' := by
  have key : skeinRelations k θ S S' ≤ LinearMap.ker (Finsupp.linearCombination k v) := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨M, M', hM, rfl⟩ | ⟨W, w, n, c, R, hR, rfl⟩)
    · simp [hv.congr hM]
    · simpa [Finsupp.linearCombination_single] using hR.sum_smul_eq_zero hv w
  simpa [sub_eq_zero] using key h.2

end FurtherTheorems.GeneralisedOrbifolds

/-- **Graphical calculus does not change the map** that a theory of a modular category gives to a
bordism with a graph. -/
theorem DefectTQFT.RTTheory.map_eq_of_isEqualInCalculus {k : Type v} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) {S S' : DecoratedSurface C}
    {M M' : DecoratedCobordism S S'}
    (h : FurtherTheorems.GeneralisedOrbifolds.IsEqualInCalculus k θ M M') : Z.map M = Z.map M' :=
  have : TensorCat.IsFusion k C := hθ.1.1
  h.apply_eq (Z.isLocalFunction_map hθ
    (fun X => (isSimpleObject_iff_simple_of_isSemisimple k X).2) hr)

end
