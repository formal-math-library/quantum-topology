import Canon.Lemmas.InfinityCat.ArrowLifting
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.ExtensionFamily
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.ModuleValues

/-!
# Functors to the members of a family of monoidal infinity-categories

Let `q` be a family of symmetric monoidal infinity-categories over `S`, let `v : K ⟶ S`, and let `M`
be tensored over sheaves on `v`, through `r`.  For every point of `K` there are the functors over
the action from `M` to the member of the family there, given by their values over `Δ[1]`.  As the
point varies they form a coCartesian fibration over `K`, and the linear functors are a full
subfamily.

## Main definitions and results

* `FurtherTheorems.PerfectTransforms.functorFamily`: the functors, over the points.
* `FurtherTheorems.PerfectTransforms.isCoCartesianFibration_functorFamilyProj`
* `FurtherTheorems.PerfectTransforms.linearObjects`: the linear ones, closed under pushforward.
* `FurtherTheorems.PerfectTransforms.restrictFunctors`: restriction along `M' ⟶ M`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open MonoidalClosed (curry uncurry)

noncomputable section

namespace FurtherTheorems.PerfectTransforms

variable {E S K M Q W B : SSet.{u}}

/-- If a family of diagrams moves along coCartesian edges, then it moves an edge with a coCartesian
value to such an edge. -/
theorem isCoCartesianEdge_of_moved {p : E ⟶ B} [Quasicategory B] (hp : InnerFibration p)
    (F : Q ⊗ W ⟶ E) (x : Q _⦋1⦌) (w : W _⦋1⦌)
    (hw : ∀ y : Q _⦋0⦌, IsCoCartesianEdge p (F.app _ (Q.σ 0 y, w)))
    (h : IsCoCartesianEdge p (F.app _ (x, W.σ 0 (W.δ 1 w)))) :
    IsCoCartesianEdge p (F.app _ (x, W.σ 0 (W.δ 0 w))) := by
  let l : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ E :=
    lift (snd _ _ ≫ SSet.yonedaEquiv.symm x) (fst _ _ ≫ SSet.yonedaEquiv.symm w) ≫ F
  have h₁ (i : Fin 2) :
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ l) =
        F.app _ (x, W.σ 0 ((SSet.yonedaEquiv.symm w).app _ (stdSimplex.obj₀Equiv.symm i))) := by
    rw [← SSet.yonedaEquiv_const_one, ← SSet.const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg (F.app _) (Prod.ext (SSet.yonedaEquiv.apply_symm_apply x) rfl)
  have h₂ (i : Fin 2) :
      SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ l) =
        F.app _ (Q.σ 0 ((SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm i)), w) := by
    rw [← SSet.yonedaEquiv_const_one, ← SSet.const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg (F.app _) (Prod.ext rfl (SSet.yonedaEquiv.apply_symm_apply w))
  have := isCoCartesianEdge_square hp l (by rw [h₁, yonedaEquiv_symm_app_zero]; exact h)
    (by rw [h₂]; exact hw _) (by rw [h₂]; exact hw _)
  rwa [h₁, yonedaEquiv_symm_app_one] at this

/-- The marked shape of a composite. -/
theorem whiskerLeft_markedShape (g : Q ⟶ M) (n : M ⟶ NDelta.{u} 1) :
    Δ[1] ◁ g ≫ markedShape n = markedShape (g ≫ n) := by
  rw [markedShape, markedShape, ← Category.assoc, ← MonoidalClosed.uncurry_natural_left,
    Category.assoc g]

/-- At the end of `Δ[1]` the marked shape is the given one. -/
theorem endIncl_markedShape {n : M ⟶ NDelta.{u} 1} :
    endIncl 1 M ≫ markedShape n = n ≫ NDelta.cut.{u} 1 := by
  rw [markedShape, ← Category.assoc, InfinityCat.lift_const_uncurry, Category.assoc n,
    NDelta.markedArrow_arrowEnd_one, Category.comp_id]

variable (q : E ⟶ S ⊗ NFin.{u}) (v : K ⟶ S) (r : M ⟶ sheaves q v)

/-- The base of the values of functors out of `M`: the points, with the marked shape. -/
abbrev functorBase : (Δ[1] ⊗ M) ⊗ K ⟶ S ⊗ NFin.{u} :=
  lift (snd _ _ ≫ v) (fst _ _ ≫ markedShape (r ≫ sheavesProj q v))

/-- The values of the acting sheaves, where the values of all functors end. -/
abbrev functorEnd : M ⊗ K ⟶ E :=
  lift (snd _ _) (fst _ _ ≫ r) ≫ sheafValues q v

/-- The values of the acting sheaves lie over the points. -/
theorem functorEnd_comp :
    functorEnd q v r ≫ q = endIncl 1 M ▷ K ≫ functorBase q v r := by
  rw [functorEnd, Category.assoc, sheafValues_comp, lift_map, comp_lift, whiskerRight_snd_assoc,
    whiskerRight_fst_assoc, endIncl_markedShape]
  simp only [Category.assoc]

variable {q v} in
/-- The values of the acting sheaves move along coCartesian edges. -/
theorem isCoCartesianEdge_functorEnd (κ : K _⦋1⦌) (x : M _⦋0⦌) :
    IsCoCartesianEdge q ((functorEnd q v r).app _ (M.σ 0 x, κ)) := by
  have h := isCoCartesianEdge_sheafValues κ (r.app _ x)
  rw [← σ_naturality_apply] at h
  exact h

/-- The functors from `M` to the members of the family at the points of `K`. -/
abbrev functorFamily : SSet.{u} :=
  (extensionFamily (endIncl 1 M) q (functorBase q v r) (functorEnd q v r) : SSet.{u})

/-- The map to the points. -/
abbrev functorFamilyProj : functorFamily q v r ⟶ K :=
  extensionFamily.proj (endIncl 1 M) q (functorBase q v r) (functorEnd q v r)

/-- The values of the functors. -/
abbrev functorValues : (Δ[1] ⊗ M) ⊗ functorFamily q v r ⟶ E :=
  extensionFamily.diagram (endIncl 1 M) q (functorBase q v r) (functorEnd q v r)

variable {q}

/-- **The functors are a coCartesian fibration** over the points. -/
theorem isCoCartesianFibration_functorFamilyProj [Quasicategory (S ⊗ NFin.{u})]
    (hq : IsCoCartesianFibration q) : IsCoCartesianFibration (functorFamilyProj q v r) :=
  extensionFamily.isCoCartesianFibration_proj hq (functorEnd_comp q v r)
    (isCoCartesianEdge_functorEnd r)

/-- An edge of functors is coCartesian exactly when its values are. -/
theorem isCoCartesianEdge_functorFamilyProj_iff [Quasicategory (S ⊗ NFin.{u})] [Quasicategory K]
    (hq : IsCoCartesianFibration q) (w : (functorFamily q v r) _⦋1⦌) :
    IsCoCartesianEdge (functorFamilyProj q v r) w ↔ ∀ x : (Δ[1] ⊗ M : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q ((functorValues q v r).app _ ((Δ[1] ⊗ M : SSet.{u}).σ 0 x, w)) :=
  extensionFamily.isCoCartesianEdge_iff hq (functorEnd_comp q v r)
    (isCoCartesianEdge_functorEnd r) w

variable (q) in
/-- The linear functors among all: the edges of `Δ[1]` have coCartesian values, and so do the
coCartesian edges of `M` at the start of `Δ[1]`. -/
def linearObjects : Set ((functorFamily q v r) _⦋0⦌) :=
  {z | (∀ m : M _⦋0⦌, IsCoCartesianEdge q ((functorValues q v r).app _
      ((SSet.yonedaEquiv (𝟙 Δ[1]), M.σ 0 m), (functorFamily q v r).σ 0 z))) ∧
    ∀ e : M _⦋1⦌, IsCoCartesianEdge (r ≫ sheavesProj q v) e →
      IsCoCartesianEdge q ((functorValues q v r).app _
        (((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e), (functorFamily q v r).σ 0 z))}

/-- Linear functors are carried to linear functors. -/
theorem isPushforwardClosed_linearObjects [Quasicategory (S ⊗ NFin.{u})] [Quasicategory K]
    (hq : IsCoCartesianFibration q) :
    IsPushforwardClosed (functorFamilyProj q v r) (linearObjects q v r) := fun w hw h =>
  ⟨fun m => isCoCartesianEdge_of_moved hq.1 _ _ w
      ((isCoCartesianEdge_functorFamilyProj_iff v r hq w).1 hw) (h.1 m),
    fun e he => isCoCartesianEdge_of_moved hq.1 _ _ w
      ((isCoCartesianEdge_functorFamilyProj_iff v r hq w).1 hw) (h.2 e he)⟩

section Restriction

variable {M' : SSet.{u}} {r} (φ : M' ⟶ M) {r' : M' ⟶ sheaves q v} (hφ : φ ≫ r = r')

include hφ

/-- The base of the values of restricted functors. -/
theorem whiskerRight_functorBase :
    (Δ[1] ◁ φ) ▷ K ≫ functorBase q v r = functorBase q v r' := by
  rw [functorBase, comp_lift, whiskerRight_snd_assoc, whiskerRight_fst_assoc,
    whiskerLeft_markedShape, reassoc_of% hφ]

/-- The end of the values of restricted functors. -/
theorem whiskerRight_functorEnd : φ ▷ K ≫ functorEnd q v r = functorEnd q v r' := by
  rw [functorEnd, comp_lift_assoc, whiskerRight_snd, whiskerRight_fst_assoc, hφ]

/-- Functors out of `M` restrict to functors out of `M'`. -/
theorem exists_restrictFunctors :
    ∃ U : functorFamily q v r ⟶ functorFamily q v r',
      (Δ[1] ⊗ M') ◁ U ≫ functorValues q v r' = (Δ[1] ◁ φ) ▷ _ ≫ functorValues q v r ∧
        U ≫ functorFamilyProj q v r' = functorFamilyProj q v r := by
  refine extensionFamily.exists_lift _ _ ?_ ?_
  · rw [Category.assoc, extensionFamily.diagram_comp, ← whisker_exchange_assoc,
      whiskerRight_functorBase v φ hφ]
  · rw [← comp_whiskerRight_assoc, ← endIncl_naturality, comp_whiskerRight_assoc,
      extensionFamily.restrict_diagram, ← whisker_exchange_assoc, whiskerRight_functorEnd v φ hφ]

/-- Restriction of functors along `φ`. -/
def restrictFunctors : functorFamily q v r ⟶ functorFamily q v r' :=
  (exists_restrictFunctors v φ hφ).choose

/-- The values of restricted functors. -/
theorem restrictFunctors_values : (Δ[1] ⊗ M') ◁ restrictFunctors v φ hφ ≫ functorValues q v r' =
    (Δ[1] ◁ φ) ▷ _ ≫ functorValues q v r :=
  (exists_restrictFunctors v φ hφ).choose_spec.1

/-- Restriction of functors keeps the points. -/
theorem restrictFunctors_proj :
    restrictFunctors v φ hφ ≫ functorFamilyProj q v r' = functorFamilyProj q v r :=
  (exists_restrictFunctors v φ hφ).choose_spec.2

/-- Restriction of functors preserves coCartesian edges. -/
theorem isCoCartesianEdge_restrictFunctors [Quasicategory (S ⊗ NFin.{u})] [Quasicategory K]
    (hq : IsCoCartesianFibration q) (e : (functorFamily q v r) _⦋1⦌)
    (he : IsCoCartesianEdge (functorFamilyProj q v r) e) :
    IsCoCartesianEdge (functorFamilyProj q v r') ((restrictFunctors v φ hφ).app _ e) := by
  refine (isCoCartesianEdge_functorFamilyProj_iff v r' hq _).2 fun x => ?_
  have h := (isCoCartesianEdge_functorFamilyProj_iff v r hq e).1 he ((Δ[1] ◁ φ).app _ x)
  rw [← σ_naturality_apply] at h
  exact (congrArg (fun ψ : (Δ[1] ⊗ M') ⊗ functorFamily q v r ⟶ E => IsCoCartesianEdge q
    (ψ.app (op ⦋1⦌) ((Δ[1] ⊗ M' : SSet.{u}).σ 0 x, e))) (restrictFunctors_values v φ hφ)).mpr h

end Restriction

end FurtherTheorems.PerfectTransforms

end
