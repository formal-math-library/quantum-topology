import Canon.Lemmas.DerivedGeometry.NegatedSheaves.ComplexTensor
import Canon.Lemmas.FurtherTheory.SheafColimits.Sheaves
import Canon.Lemmas.LanglandsStatement.HalfTwistedModule.InvertibleEdges
import Canon.Lemmas.LanglandsStatement.TwistedCohomologyLaws
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs

/-!
# Tensoring half-twisted D-modules with complexes

Tensoring complexes with a half-twisted D-module gives half-twisted D-modules and preserves small
colimits.

## Main results

* `LanglandsStatement.exists_isTensorWith_halfTwisted`: complexes tensored with a half-twisted
  D-module.
* `LanglandsStatement.IsTensorWith.preservesSmallColimits`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A component of a transport is a coCartesian edge between the values at a vertex. -/
theorem _root_.SatakeTheory.IsTransport.exists_edge {E S K : SSet.{u}} {p : E ⟶ S} {s t : S _⦋0⦌}
    {f : Edge s t} {a : K ⟶ (fibre p s : SSet.{u})} {b : K ⟶ (fibre p t : SSet.{u})}
    {h : K ⊗ Δ[1] ⟶ E} (hh : SatakeTheory.IsTransport p f a b h) (l : K _⦋0⦌) :
    ∃ e : Edge (a.app _ l).1 (b.app _ l).1, IsCoCartesianEdge p e.edge ∧
      p.app _ e.edge = f.edge := by
  refine ⟨MapEdge.component h hh.2.1 hh.2.2 l, hh.1.2 l, (SSet.yonedaEquiv_comp _ _).symm.trans ?_⟩
  rw [Category.assoc, hh.1.1, lift_snd_assoc, Category.id_comp]
  exact Equiv.apply_symm_apply _ _

/-- **The values of the tensor product with a sheaf** are the tensor products with the sheaf. -/
theorem IsTensorWith.isTensorOf {K : SSet.{u + 1}} {Z : Prestack k}
    {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {Q T : K ⟶ Prestack.QCoh Z}
    (h : IsTensorWith x Q T) (l : K _⦋0⦌) :
    IsTensorOf (Prestack.qcohProj Z) ![(Q.app _ l).1, x.1] (T.app _ l).1 := by
  have hq := (isSymmetricMonoidal_sheaves Z).isCoCartesianFibration
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁, hT⟩ := h
  obtain ⟨_, ht⟩ := SatakeTheory.isTransport_comp_of_isAssociatedFunctor hF W
  obtain ⟨_, hr₀⟩ := SatakeTheory.isTransport_comp_of_isAssociatedFunctor hG₀ W
  obtain ⟨_, hr₁⟩ := SatakeTheory.isTransport_comp_of_isAssociatedFunctor hG₁ W
  obtain ⟨t, ht⟩ := ht.exists_of_target hq.1 hT
  obtain ⟨r₀, hr₀⟩ := hr₀.exists_of_target hq.1 h₀
  obtain ⟨r₁, hr₁⟩ := hr₁.exists_of_target hq.1 h₁
  refine ⟨(W.app _ l).1, Fin.forall_fin_two.2 ⟨hr₀.exists_edge l, ?_⟩, ht.exists_edge l⟩
  have e := hr₁.exists_edge l
  rwa [SSet.const_app_vertex] at e

/-- **Tensoring with a sheaf preserves small colimits.** -/
theorem IsTensorWith.preservesSmallColimits {D : SSet.{u + 1}} [Quasicategory D] {Z : Prestack k}
    {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {Q T : D ⟶ Prestack.QCoh Z}
    (h : IsTensorWith x Q T) (hQ : PreservesSmallColimits.{u} Q) : PreservesSmallColimits.{u} T := by
  have := Prestack.quasicategory_qcoh Z
  have hZ := isSymmetricMonoidal_sheaves Z
  obtain ⟨G, hG⟩ := exists_isTensorWith hZ x (𝟙 _)
  have e := (hG.comp_left Q).unique hZ h
    (by rw [Category.comp_id]; exact areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _)
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁, hT⟩ := hG
  rw [preservesSmallColimits_iff] at hQ ⊢
  intro K hK d y hd
  have hc := ((isCompatibleWithColimitsOfShape_id_iff K _).1
    (FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_qcohProj hK Z)).2 2 0
      (fun _ => x) (W ≫ F) ⟨![G₀, G₁], F, W, Fin.forall_fin_two.2 ⟨hG₀, hG₁⟩, hF, rfl, h₀,
        fun ⟨j, hj⟩ => by
          obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
          exact h₁⟩
  exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent ((hT.comp_left Q).trans e) hd.1).1
    (hc _ _ (hQ K hK d y hd))

variable {X : ClassicalPrestack k} {L : StackLine X}

/-- Tensoring a half-twisted D-module with complexes gives half-twisted D-modules. -/
theorem mem_halfTwisted_of_isTensorWith
    {A : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (hA : A ∈ (halfTwisted L).obj (op ⦋0⦌))
    {T : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶
      Prestack.QCoh (squareRootGerbe L).deRham}
    (hT : IsTensorWith A
      (Prestack.underlyingPullback (Prestack.toPoint (squareRootGerbe L).deRham)) T)
    (V : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌) :
    T.app _ V ∈ (halfTwisted L).obj (op ⦋0⦌) := by
  obtain ⟨_, hw, _, hm, em⟩ := hT.isTensorOf V
  obtain ⟨_, h₀, e₀⟩ := hw 0
  obtain ⟨_, h₁, e₁⟩ := hw 1
  exact (vertex_mem_fullSubcomplex_iff _).2 fun e he => Prestack.IsNegatedBy.tensor_complex
    h₀ h₁ hm e₀ e₁ em ((vertex_mem_fullSubcomplex_iff _).1 hA e he) (δ_zero_eq_of_mem_negLoops he)

/-- **Tensoring a half-twisted D-module with complexes** is a functor to half-twisted D-modules. -/
theorem exists_isTensorWith_halfTwisted (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    ∃ Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted L,
      IsTensorWith A.1 (Prestack.underlyingPullback (Prestack.toPoint (squareRootGerbe L).deRham))
        (Ψ ≫ (halfTwisted L).ι) := by
  obtain ⟨T, hT⟩ := exists_isTensorWith (isSymmetricMonoidal_sheaves _) A.1
    (Prestack.underlyingPullback (Prestack.toPoint (squareRootGerbe L).deRham))
  exact ⟨Subcomplex.lift T (range_le_fullSubcomplex _ fun V =>
    (vertex_mem_fullSubcomplex_iff _).1 (mem_halfTwisted_of_isTensorWith A.2 hT V)),
      (Subcomplex.lift_ι _ _).symm ▸ hT⟩

end LanglandsStatement

end
