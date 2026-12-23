import Canon.Lemmas.FurtherTheory.StolzTeichner.MoveCoordinates
import Canon.Lemmas.FurtherTheory.StolzTeichner.WholePlane

/-!
# Functions on the super line that do not change under odd shifts

On `ℝ^{1|1}` with the coordinates `x` and `ξ`, a function that does not change if `x` is replaced by
`x + ξη`, for a further odd coordinate `η`, has a constant body.

## Main definitions

* `FurtherTheory.body`: the value of a function at odd coordinates zero.
* `FurtherTheory.superLine q`: the line with `q` odd coordinates.

## Main results

* `FurtherTheory.partialDeriv_body_eq_zero`: the derivative of the body vanishes.
* `FurtherTheory.exists_onGlobal_eq`: all pullbacks to the point are equal.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open CSManifold
open Supermanifold (openImage)

/-- The inclusion of the first of two coordinates. -/
def firstCoord : (Fin 1 → ℂ) →ₗ[ℂ] Fin 2 → ℂ :=
  (LinearMap.single ℂ (fun _ : Fin 2 => ℂ) 0).comp (LinearMap.proj 0)

theorem firstCoord_single : firstCoord (Pi.single 0 1) = Pi.single 0 1 := by
  simp [firstCoord]

theorem algebraMapInv_eq_zero_of_mul {w : ExteriorAlgebra ℂ (Fin 1 → ℂ)}
    (h : ExteriorAlgebra.ι ℂ (Pi.single 0 1 : Fin 2 → ℂ) * ExteriorAlgebra.ι ℂ (Pi.single 1 1) *
      ExteriorAlgebra.map firstCoord w = 0) : ExteriorAlgebra.algebraMapInv w = 0 := by
  have h₁ : ExteriorAlgebra.map firstCoord (ExteriorAlgebra.ι ℂ (Pi.single 0 1) * w) =
      ExteriorAlgebra.ι ℂ (Pi.single 0 1) * ExteriorAlgebra.map firstCoord w := by
    rw [map_mul, ExteriorAlgebra.map_apply_ι, firstCoord_single]
  have h₂ := map_eq_zero_of_ι_mul (d := LinearMap.proj 1) (v := (Pi.single 1 1 : Fin 2 → ℂ))
    (l := firstCoord) (w := ExteriorAlgebra.ι ℂ (Pi.single 0 1) * w) (by simp)
    (fun m => by simp [firstCoord]) (by
      rw [h₁, ← mul_assoc, eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap _ _),
        neg_mul, h, neg_zero])
  have h₃ := algebraMapInv_eq_zero_of_ι_mul (d := LinearMap.proj 0) (by simp) (h₁.symm.trans h₂)
  rwa [algebraMapInv_map] at h₃

theorem ofSmooth_partialDeriv_coordinate {V : Opens (EuclideanSpace ℝ (Fin 1))} (q : ℕ)
    (i : Fin 1) : ofSmooth q (partialDeriv 0 (coordinate i : smoothFunctions V)) = 1 := by
  rw [partialDeriv_coordinate, if_pos (Subsingleton.elim 0 i), map_one]

/-- The value of a function on a superdomain at odd coordinates zero. -/
def body {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))} :
    grassmannFunctions p q V →ₐ[ℂ] smoothFunctions V :=
  AlgHom.ofLinearMap (applyForm ExteriorAlgebra.algebraMapInv.toLinearMap)
    (Subtype.ext (funext fun _ => map_one ExteriorAlgebra.algebraMapInv))
    fun _ _ => Subtype.ext (funext fun _ => map_mul ExteriorAlgebra.algebraMapInv _ _)

theorem hasValue_zero_of_mul_self {M : CSManifold} {U : Opens M.space} {x : M.space} (hx : x ∈ U)
    {e : M.functions U} (he : e * e = 0) : M.HasValue e x 0 := by
  obtain ⟨t, ht⟩ := M.locallyTrivial x
  rw [hasValue_iff t ht hx, ← mul_self_eq_zero, ← map_mul, ← map_mul, he, map_zero, map_zero]

/-- The line as a superdomain with `q` odd coordinates. -/
abbrev superLine (q : ℕ) : CSManifold.{0} :=
  superDomain 1 q (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))

/-- A function on `ℝ^{1|1}` with the coordinates `x` and `ξ` that does not change if `x` is replaced
by `x + ξη`, for a further odd coordinate `η`, has a constant body. -/
theorem partialDeriv_body_eq_zero {Z : (superLine 1).functions ⊤}
    (h : ∀ g g' : Hom (superLine 2) (superLine 1), g.onGlobal (evenCoord 0) = evenCoord 0 →
      g.onGlobal (oddCoord 0) = oddCoord 0 →
      g'.onGlobal (evenCoord 0) = evenCoord 0 + oddCoord 0 * oddCoord 1 →
      g'.onGlobal (oddCoord 0) = oddCoord 0 → g.onGlobal Z = g'.onGlobal Z) :
    partialDeriv 0
      (body (V := openImage (⊤ : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))) Z) = 0 := by
  let g : Hom (superLine 2) (superLine 1) := domainMap firstCoord (.id _) contMDiff_subtype_val
  have hg : g.onGlobal (evenCoord 0) = evenCoord 0 :=
    Subtype.ext (funext fun _ => AlgHom.commutes (ExteriorAlgebra.map _) _)
  have hg' : g.onGlobal (oddCoord 0) = oddCoord 0 := Subtype.ext (funext fun _ =>
    (ExteriorAlgebra.map_apply_ι _ _).trans (congrArg (ExteriorAlgebra.ι ℂ) firstCoord_single))
  let e : (superLine 2).functions ⊤ := oddCoord 0 * oddCoord 1
  have he : ((superLine 2).functions ⊤).parity e = e := by
    rw [map_mul, parity_oddCoord, parity_oddCoord, neg_mul_neg]
  have he' : e * e = 0 :=
    ComplexSuperalgebra.mul_mul_mul_self_of_odd _ (parity_oddCoord 0) (parity_oddCoord 1)
  obtain ⟨g', ⟨h₁, h₂⟩, -⟩ := existsUnique_hom (p := 1) (q := 1) (W := ⊤) (superLine 2)
    (fun i => evenCoord i + e) (fun _ => oddCoord 0)
    (fun _ => by rw [map_add, parity_evenCoord, he]) (fun _ => parity_oddCoord 0) fun x => by
      refine ⟨x.1, trivial, fun i => ?_⟩
      have := (hasValue_evenCoord (q := 2) x i).add (U := ⊤) trivial
        (hasValue_zero_of_mul_self (U := ⊤) trivial he')
      rwa [add_zero] at this
  have hX : ∀ i, g'.onGlobal (evenCoord i) = g.onGlobal (evenCoord i) +
      e * g.onGlobal (ofSmooth 1 (partialDeriv 0 (coordinate i))) := fun i => by
    have h₃ : e * g.onGlobal (ofSmooth 1 (partialDeriv 0 (coordinate i))) = e :=
      (congrArg (fun a => e * g.onGlobal a) (ofSmooth_partialDeriv_coordinate 1 i)).trans
        ((congrArg _ (map_one g.onGlobal.toAlgHom)).trans (mul_one e))
    rw [h₁, h₃, Subsingleton.elim i 0, hg]
  have k := onGlobal_eq_add (g := g) (g' := g') he' he (partialDeriv_mul 0) hX
    (fun j => by rw [h₂, Subsingleton.elim j 0, hg']) Z
  rw [← h g g' hg hg' (h₁ 0) (h₂ 0), left_eq_add] at k
  refine Subtype.ext (funext fun x => ?_)
  refine Eq.trans ?_ (algebraMapInv_eq_zero_of_mul (congrFun (congrArg Subtype.val k) x))
  exact (congrFun (congrArg Subtype.val (applyForm_extendDerivation (V := openImage
    (⊤ : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))) (d := partialDeriv 0)
    ExteriorAlgebra.algebraMapInv.toLinearMap Z)) x).symm

theorem exists_eq_const {V : Opens (EuclideanSpace ℝ (Fin 1))} (hV : ∀ x, x ∈ V)
    {f : smoothFunctions V} (hf : partialDeriv 0 f = 0) : ∃ c, ∀ x, f.1 x = c := by
  have h := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := extendZero f.1)
    (fun x => differentiableAt_extendZero f ⟨x, hV x⟩) fun x => by
      refine ContinuousLinearMap.ext fun v => ?_
      have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) := by
        ext i
        simp [Subsingleton.elim i 0]
      have h₀ : fderiv ℝ (extendZero f.1) x (EuclideanSpace.single 0 1) = 0 :=
        congrFun (congrArg Subtype.val hf) ⟨x, hV x⟩
      rw [hv, map_smul, h₀, smul_zero]
      rfl
  exact ⟨extendZero f.1 0, fun x => (extendZero_apply f.1 x).symm.trans (h x.1 0)⟩

theorem eq_algebraMap_of_hasValue {p : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
    {r : (superDomain p 0 W).functions ⊤} {c : ℂ} (h : ∀ x, (superDomain p 0 W).HasValue r x c) :
    r = algebraMap ℂ _ c := by
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨_, x, hx, rfl⟩ := x
  have h₁ := (hasValue_superDomain_iff hx).1 (h x)
  have h₂ : (Algebra.ofId ℂ (ExteriorAlgebra ℂ (Fin 0 → ℂ))).comp ExteriorAlgebra.algebraMapInv =
      .id ℂ _ := ExteriorAlgebra.hom_ext (LinearMap.ext fun v => by
    rw [Subsingleton.elim v 0, map_zero, map_zero])
  exact (DFunLike.congr_fun h₂ _).symm.trans (congrArg (algebraMap ℂ _) h₁)

/-- A function on `ℝ^{1|1}` with constant body has the same pullback under all morphisms from a
supermanifold without odd coordinates. -/
theorem exists_onGlobal_eq {Z : (superLine 1).functions ⊤}
    (h : partialDeriv 0
      (body (V := openImage (⊤ : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))) Z) = 0) {p : ℕ}
    {W : Opens (EuclideanSpace ℝ (Fin p))} : ∃ c : ℂ, ∀ i : Hom (superDomain p 0 W) (superLine 1),
      i.onGlobal Z = algebraMap ℂ _ c := by
  obtain ⟨c, hc⟩ := exists_eq_const (V := openImage (⊤ : Opens
    (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))) (fun x => ⟨⟨x, trivial⟩, trivial, rfl⟩) h
  refine ⟨c, fun i => eq_algebraMap_of_hasValue fun x => ?_⟩
  exact HasValue.onGlobal i ((hasValue_superDomain_iff (x := i x) (V := ⊤) trivial).2 (hc _))

end FurtherTheory

end
