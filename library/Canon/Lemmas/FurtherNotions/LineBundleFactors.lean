import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.FurtherNotions.ModuleAssociativity

/-!
# Factors of line bundles

A module with an inverse for the tensor product is a line bundle, without a condition of
quasi-coherence. So a factor of a line bundle is a line bundle, and a square root of a line bundle
is one.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isInvertible_of_tensorObj_iso_unit`: modules with an inverse.
* `AlgebraicGeometry.Scheme.Modules.IsInvertible.of_tensorObj`: factors of line bundles.
-/

universe u

open CategoryTheory TopologicalSpace Opposite TensorProduct
open FurtherNotions.ModuleAssociativity hiding hom_ext
open Checks.ModulePullback (app_res)
open ClassicalLanglands.CurveBridge (tensorMap_app_tmul)

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

/-- If a tensor product is trivial, then near every point it has a generator that is a product of
sections. -/
theorem exists_isUnit_tmul (e : tensorObj M N ≅ structureModule X) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : Γ(M, U)) (n : Γ(N, U)),
      IsUnit (show Γ(X, U) from e.hom.app U (tmul m n)) := by
  by_contra! h
  let P : Presheaves X := MonoidalCategory.tensorObj (C := Presheaves X) M.val N.val
  obtain ⟨W, j, ⟨p, hp⟩, hx⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf)
    (e.inv.app ⊤ (1 : Γ(X, ⊤)) : Γ(tensorObj M N, ⊤)) x trivial
  let φ : Γ(M, W) ⊗[Γ(X, W)] Γ(N, W) →+ Γ(X, W) :=
    ((e.hom.app W).hom : Γ(tensorObj M N, W) →+ Γ(X, W)).comp (tmulLinear M N W).toAddMonoidHom
  have hmem (t) : X.presheaf.germ W x hx (φ t) ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | tmul m n =>
      refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_
      let U := X.basicOpen (φ (m ⊗ₜ n))
      have hU : U ≤ W := X.basicOpen_le _
      refine h U ((X.mem_basicOpen _ x hx).2 hu) (M.res hU m) (N.res hU n) ?_
      have h2 : e.hom.app U (tmul (M.res hU m) (N.res hU n)) =
          resRing hU (φ (m ⊗ₜ n)) :=
        (congrArg (e.hom.app U) (res_tmul hU m n).symm).trans (app_res e.hom hU _)
      exact h2 ▸ X.toRingedSpace.isUnit_res_basicOpen (φ (m ⊗ₜ n))
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  have h1 : φ p = 1 := by
    refine (congrArg (e.hom.app W) ((ClassicalLanglands.CurveBridge.toSheafify_app_eq P W p).trans
      hp)).trans ((app_res e.hom le_top _).trans ?_)
    refine (congrArg (resRing (le_top : W ≤ ⊤)) (?_ : e.hom.app ⊤ (e.inv.app ⊤ (1 : Γ(X, ⊤))) =
      (1 : Γ(X, ⊤)))).trans (map_one _)
    exact congrArg (fun φ : structureModule X ⟶ _ => φ.app ⊤ (1 : Γ(X, ⊤))) e.inv_hom_id
  have := hmem p
  rw [h1, map_one] at this
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 this)

/-- **A module with an inverse for the tensor product is a line bundle.** -/
theorem isInvertible_of_tensorObj_iso_unit (e : tensorObj M N ≅ structureModule X) :
    M.IsInvertible := by
  let φ : tensorObj (tensorObj M N) M ≅ M := tensorMapIso e (Iso.refl M) ≪≫ tensorUnitIso M
  let s : tensorObj (tensorObj M N) M ⟶ tensorObj (tensorObj M N) M :=
    tensorSwapHom _ _ ≫ tensorMap (𝟙 M) (tensorSwapHom M N) ≫ assocInv M N M
  have hφ {V : X.Opens} (a c : Γ(M, V)) (b : Γ(N, V)) : φ.hom.app V (tmul (tmul a b) c) =
      (show Γ(X, V) from e.hom.app V (tmul a b)) • c :=
    (congrArg ((tensorUnitHom M).app V) ((congrArg ((tensorMap (𝟙 (structureModule X))
      (Iso.refl M).hom).app V) (tensorMap_app_tmul e.hom (𝟙 M) (tmul a b) c)).trans
        (tensorMap_app_tmul _ _ _ _))).trans (tensorUnitHom_tmul _ _)
  have hs {V : X.Opens} (a c : Γ(M, V)) (b : Γ(N, V)) :
      s.app V (tmul (tmul a b) c) = tmul (tmul c b) a := by
    refine (congrArg (fun t => (assocInv M N M).app V
      ((tensorMap (𝟙 M) (tensorSwapHom M N)).app V t)) (tensorSwapHom_tmul (tmul a b) c)).trans ?_
    refine (congrArg ((assocInv M N M).app V) ((tensorMap_app_tmul (𝟙 M) (tensorSwapHom M N) c
      (tmul a b)).trans (congrArg (tmul c) (tensorSwapHom_tmul a b)))).trans (assocInv_tmul _ _ _)
  let g : M ⟶ M := φ.inv ≫ s ≫ φ.hom
  have hg {V : X.Opens} (a c : Γ(M, V)) (b : Γ(N, V)) :
      (show Γ(X, V) from e.hom.app V (tmul a b)) • g.app V c =
        (show Γ(X, V) from e.hom.app V (tmul c b)) • a := by
    rw [← Hom.app_smul, ← hφ, ← hφ, ← hs a c b]
    exact ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.app V)
      (φ.hom_inv_id_assoc (s ≫ φ.hom))) (tmul (tmul a b) c)
  have hss : s ≫ s = 𝟙 _ := FurtherNotions.ModuleAssociativity.hom_ext fun V a b c =>
    (congrArg (s.app V) (hs a c b)).trans (hs c a b)
  have hgg : g ≫ g = 𝟙 M := by
    simp only [g, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hss, Iso.inv_hom_id]
  refine isInvertible_of_isGenerator fun x => ?_
  obtain ⟨U, hx, m, n, hu⟩ := exists_isUnit_tmul e x
  refine ⟨U, hx, m, fun V hV => ?_⟩
  let u : Γ(X, V) := e.hom.app V (tmul (M.res hV m) (N.res hV n))
  have hu' : IsUnit u := by
    have h : u = resRing hV (show Γ(X, U) from e.hom.app U (tmul m n)) :=
      (congrArg (e.hom.app V) (res_tmul hV m n).symm).trans (app_res e.hom hV _)
    exact h ▸ hu.map (resRing hV)
  have hmul (r : Γ(X, V)) : e.hom.app V (tmul (r • M.res hV m) (N.res hV n)) = r * u :=
    (congrArg (e.hom.app V) (smul_tmul_left r _ _)).trans (Hom.app_smul e.hom r _)
  refine ⟨fun a b hab => hu'.mul_right_cancel ?_, fun t => ?_⟩
  · exact (hmul a).symm.trans ((congrArg (fun y => e.hom.app V (tmul y _)) hab).trans (hmul b))
  · have ht : g.app V (g.app V t) = t :=
      ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.app V) hgg) t
    obtain ⟨v, hv⟩ := hu'.exists_left_inv
    refine ⟨v * (show Γ(X, V) from e.hom.app V (tmul (g.app V t) (N.res hV n))), ?_⟩
    refine (mul_smul _ _ _).trans ((congrArg (v • ·) (hg _ _ _).symm).trans ?_)
    rw [ht, ← mul_smul]
    exact (congrArg (· • t) hv).trans (one_smul _ t)

/-- **A factor of a line bundle is a line bundle.** -/
theorem IsInvertible.of_tensorObj (h : (tensorObj M N).IsInvertible) : M.IsInvertible := by
  have : IsIso (dualEval (tensorObj M N)) := isIso_dualEval fun x => by
    obtain ⟨U, hx, e, he⟩ := h.exists_isGenerator x
    exact ⟨U, hx, _, isGenerator_iff_isFrame.1 he⟩
  exact isInvertible_of_tensorObj_iso_unit
    ((assoc M N (dual (tensorObj M N))).symm ≪≫ asIso (dualEval (tensorObj M N)))

end AlgebraicGeometry.Scheme.Modules
