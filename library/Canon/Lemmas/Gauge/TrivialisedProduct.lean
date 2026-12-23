/-
The product bundle of a manifold and a Lie group, with the connections of its trivialisations.
-/
import Canon.Bordism.Basic
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.Gauge.ProductUnitsBundle
import Canon.Lemmas.Gauge.TrivializationForm

/-!
# Trivialised products

For a smooth function `u` on a manifold with values in a Lie group `G` the pull-back of the
Maurer–Cartan form by `(x, g) ↦ u x * g` is a connection on the product bundle, and an equivariant
map that commutes with these functions pulls one such connection back to another.

## Main results

* `ChernSimons.TrivialisedFields.product`, `ChernSimons.TrivialisedFields.form`: the bundle and
  the connections.
* `ChernSimons.TrivialisedFields.mem_connectionMaps`: the maps between them.
-/

open Bundle MulOpposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.TrivialisedFields

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

attribute [local instance] PrincipalBundle.rightMulAction

/-- The product bundle `M × G`. -/
abbrev product (M : Type) [TopologicalSpace M] : PrincipalBundle.{0} G M :=
  { E := M × G
    mulAction := PrincipalBundle.rightMulAction M G
    continuousSMul := @ContinuousSMul.mk _ _ (PrincipalBundle.rightMulAction M G).toSMul _ _
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).mul (continuous_unop.comp continuous_fst)))
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ =>
      ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (M × G)).toOpenPartialHomeomorph
         baseSet := univ
         open_baseSet := isOpen_univ
         source_eq := by simp
         target_eq := by simp
         proj_toFun := fun _ _ => rfl }, mem_univ _, fun _ _ _ => rfl⟩ }

variable {EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]

/-- The product bundle is smooth. -/
theorem isSmooth_product : (product G M).IsSmooth IM I (IM.prod I) :=
  ⟨contMDiff_fst, fun _ =>
    ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (M × G)).toOpenPartialHomeomorph
       baseSet := univ
       open_baseSet := isOpen_univ
       source_eq := by simp
       target_eq := by simp
       proj_toFun := fun _ _ => rfl }, mem_univ _, fun _ _ _ => rfl,
      (show ContMDiff (IM.prod I) (IM.prod I) ∞ (fun q : M × G => q) from
        contMDiff_id).contMDiffOn,
      (show ContMDiff (IM.prod I) (IM.prod I) ∞ (fun q : M × G => q) from
        contMDiff_id).contMDiffOn⟩,
    show ContMDiff ((IM.prod I).prod I) (IM.prod I) ∞
      (fun x : (M × G) × G => (x.1.1, x.1.2 * x.2)) from
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd)⟩

variable {G}

/-- The connection of the trivialisation `(x, g) ↦ u x * g`. -/
abbrev form (u : M → G) : ∀ q : (product G M).E,
    TangentSpace (IM.prod I) q →L[ℝ] GroupLieAlgebra I G :=
  PrincipalBundle.trivializationForm I (IM.prod I) fun q : (product G M).E => u q.1 * q.2

variable {u : M → G}

omit [IsManifold IM ∞ M] in
/-- The trivialisation is smooth. -/
theorem contMDiff_coord (hu : ContMDiff IM I ∞ u) :
    ContMDiff (IM.prod I) I ∞ fun q : (product G M).E => u q.1 * q.2 :=
  (hu.comp contMDiff_fst).mul contMDiff_snd

/-- The form of a smooth function is a connection. -/
theorem isConnection_form (hu : ContMDiff IM I ∞ u) :
    (product G M).IsConnection I (IM.prod I) (isSmooth_product I G IM) (form I IM u) :=
  PrincipalBundle.isConnection_trivializationForm (isSmooth_product I G IM)
    (contMDiff_coord I IM hu) fun g q => (mul_assoc (u q.1) q.2 g).symm

omit [LieGroup I ∞ G] [IsManifold IM ∞ M] in
/-- A constant turns the trivialisation without changing its connection. -/
theorem form_const (a : G) :
    form I IM (fun _ : M => a) = form I IM fun _ : M => (1 : G) := by
  funext q
  show mfderiv (IM.prod I) I (fun p : (product G M).E => (a * q.2)⁻¹ * (a * p.2)) q =
    mfderiv (IM.prod I) I (fun p : (product G M).E => (1 * q.2)⁻¹ * (1 * p.2)) q
  congr 1
  funext p
  simp [mul_assoc]

variable {EN HN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  (IN : ModelWithCorners ℝ EN HN) {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
  [IsManifold IN ∞ N] {v : N → G}

omit [IsManifold IM ∞ M] [IsManifold IN ∞ N] in
/-- An equivariant map that carries the trivialisation of `v` to that of `u` pulls the connection
of `u` back to that of `v`. -/
theorem mem_connectionMaps (hu : ContMDiff IM I ∞ u) {F : N × G → M × G}
    (hF : ContMDiff (IN.prod I) (IM.prod I) ∞ F)
    (hFg : ∀ (g : G) (q : (product G N).E), (F (op g • q) : (product G M).E) = op g • F q)
    (huv : ∀ q, u (F q).1 * (F q).2 = v q.1 * q.2) :
    (F : (product G N).E → (product G M).E) ∈
      PrincipalBundle.connectionMaps (IQ := IN.prod I) (IP := IM.prod I)
        (form I IM u) (form I IN v) := by
  refine ⟨hF, hFg, fun q => ?_⟩
  have hτ : MDifferentiable (IM.prod I) I
      fun p : (product G M).E => (u (F q).1 * (F q).2)⁻¹ * (u p.1 * p.2) :=
    (contMDiff_const.mul (contMDiff_coord I IM hu)).mdifferentiable (by simp)
  refine ContinuousLinearMap.ext fun w => ?_
  have e := mfderiv_comp_apply_of_eq
    (g := fun p : (product G M).E => (u (F q).1 * (F q).2)⁻¹ * (u p.1 * p.2)) (f := F) q
    (hτ (F q)) (hF.mdifferentiableAt (by simp)) rfl w
  rw [show ((fun p : (product G M).E => (u (F q).1 * (F q).2)⁻¹ * (u p.1 * p.2)) ∘ F) =
    fun p : (product G N).E => (v q.1 * q.2)⁻¹ * (v p.1 * p.2) from
    funext fun p => by simp only [Function.comp_apply, huv]] at e
  exact e.symm

end ChernSimons.TrivialisedFields

end
