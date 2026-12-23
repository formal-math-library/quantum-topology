/-
The top cohomology of a derived tensor product.
-/
import Canon.Lemmas.FloerLinks.Webster.DerivedTensorExact
import Canon.Lemmas.FloerLinks.Webster.FiniteModules
import Canon.Lemmas.FloerLinks.Webster.EmptyRowCohomology
import Canon.Lemmas.FloerLinks.Webster.Rigidity
import Canon.Lemmas.FloerLinks.Webster.TensorCorner
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferTorTensor

/-!
# The top cohomology of a derived tensor product

Tensoring with a bimodule is right exact. So the derived tensor product of a module placed in
degree `n` has no cohomology above `n`, and in degree `n` the tensor product itself.

## Main results

* `FloerLinks.Webster.exact_piece_tensorWith`: tensoring is right exact, piece by piece.
* `FloerLinks.Webster.finrank_cohomology_tensor_moduleAt`: the top cohomology.
-/

universe u v

open CategoryTheory Limits HomologicalComplex MulOpposite

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open RightGradedModuleCat.GradedBimodule (tmulHom balanced_ext tensorMap tensorMap_tmul)

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}

/-- Tensoring is right exact, piece by piece. -/
theorem exact_piece_tensorWith
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    {X Y Z : Mod C Q D ls ν} (d : X ⟶ Y) (π : Y ⟶ Z)
    (hex : Function.Exact d.hom.1 π.hom.1) (hπ : Function.Surjective π.hom.1)
    (s : StendhalTriple ls' ν') (j : ℤ) :
    Function.Exact ((piece C Q D ls' s j).map ((tensorWith P).map d)).hom
        ((piece C Q D ls' s j).map ((tensorWith P).map π)).hom ∧
      Function.Surjective ((piece C Q D ls' s j).map ((tensorWith P).map π)).hom := by
  let φ := TensorProductAlgebra.flipHom Q ls (ν := ν)
  let A := TensorProductAlgebra Q ls ν
  let M' := fun M : Mod C Q D ls ν => rightModule φ (unop_flipHom_mem C Q D) M.obj
  let T := fun M : Mod C Q D ls ν => BalancedTensorProduct A (M' M).carrier P.carrier
  let rmap : ∀ {M N : Mod C Q D ls ν} (f : M ⟶ N), (M' M).carrier →ₗ[Aᵐᵒᵖ] (M' N).carrier :=
    fun {M N} f =>
    { toFun := f.hom.1
      map_add' := map_add f.hom.1
      map_smul' := fun a x =>
        map_smul f.hom.1 ((AlgHom.opComm φ) a) (show M.obj.carrier from x) }
  have hfun : ∀ {M N : Mod C Q D ls ν} (f : M ⟶ N) (x : T M),
      (show T N from ((toVector C Q D ls').map ((tensorWith P).map f)).hom x) =
        BalancedTensorProduct.map (rmap f) (LinearMap.id : P.carrier →ₗ[A] P.carrier) x :=
    fun {M N} f x => DFunLike.congr_fun (balanced_ext (A := A) (M := (M' M).carrier)
      (P := P.carrier) (f := AddMonoidHom.mk' (fun x : T M =>
        (show T N from ((toVector C Q D ls').map ((tensorWith P).map f)).hom x))
          fun x y => map_add ((toVector C Q D ls').map ((tensorWith P).map f)).hom x y)
      (g := BalancedTensorProduct.map (rmap f) (LinearMap.id : P.carrier →ₗ[A] P.carrier))
      fun m p => rfl) x
  have hexact := BalancedTensorProduct.exact_map_left (f := rmap d) (g := rmap π)
    (N := P.carrier) hex hπ
  have hsurj := BalancedTensorProduct.map_surjective (φ := rmap π)
    (g := (LinearMap.id : P.carrier →ₗ[A] P.carrier)) hπ Function.surjective_id
  have hnat : ∀ {M N : Mod C Q D ls' ν'} (f : M ⟶ N) (x : (toVector C Q D ls').obj M),
      ((piece C Q D ls' s j).map f).hom ((pieceπ C Q D ls' s j).app M x) =
        (pieceπ C Q D ls' s j).app N (((toVector C Q D ls').map f).hom x) := fun f x =>
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((pieceπ C Q D ls' s j).naturality f)) x).symm
  have hfix : ∀ {M : Mod C Q D ls' ν'} (y : (piece C Q D ls' s j).obj M),
      (pieceπ C Q D ls' s j).app M ((pieceι C Q D ls' s j).app M y) = y := fun {M} y =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (congrArg (fun η => NatTrans.app η M) (pieceι_pieceπ C Q D ls' s j))) y
  refine ⟨fun y => ⟨fun hy => ?_, ?_⟩, fun z => ?_⟩
  · have h0 : ((toVector C Q D ls').map ((tensorWith P).map π)).hom
        ((pieceι C Q D ls' s j).app _ y) = 0 := congrArg Subtype.val hy
    obtain ⟨x, hx⟩ := (hexact _).1 ((hfun π _).symm.trans h0)
    refine ⟨(pieceπ C Q D ls' s j).app _
      (show (toVector C Q D ls').obj ((tensorWith P).obj X) from x), ?_⟩
    rw [hnat]
    exact (congrArg _ ((hfun d x).trans hx)).trans (hfix y)
  · rintro ⟨x, rfl⟩
    refine Subtype.ext ?_
    refine (hfun π _).trans ((hexact _).2 ⟨_, (hfun d
      ((pieceι C Q D ls' s j).app _ x)).symm⟩)
  · obtain ⟨x, hx⟩ := hsurj ((pieceι C Q D ls' s j).app _ z)
    refine ⟨(pieceπ C Q D ls' s j).app _ 
      (show (toVector C Q D ls').obj ((tensorWith P).obj Y) from x), ?_⟩
    rw [hnat]
    exact (congrArg _ ((hfun π x).trans hx)).trans (hfix z)

/-- **The top cohomology of a derived tensor product.** On a module in degree `n` there is none
above `n` and in degree `n` it is the tensor product. -/
theorem finrank_cohomology_tensor_moduleAt (h : HasUpperResolutions C Q D ls ν)
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    (hK : IsDerivedTensor P K) (n : ℤ) (M : Mod C Q D ls ν) (s : StendhalTriple ls' ν') :
    (∀ i j, n < i → Module.finrank k ((cohomology C Q D ls' s i j).obj
      (K.obj ((scaledQuasiIso C Q D ls ν).Q.obj (moduleAt n M)))) = 0) ∧
    ∀ j, Module.finrank k ((cohomology C Q D ls' s n j).obj
      (K.obj ((scaledQuasiIso C Q D ls ν).Q.obj (moduleAt n M)))) =
        Module.finrank k ((piece C Q D ls' s j).obj ((tensorWith P).obj M)) := by
  obtain ⟨_, α, hα⟩ := hK
  obtain ⟨R, ε, hR, hε, hzero⟩ := exists_resolution_moduleAt h n M
  have := Localization.inverts (scaledQuasiIso C Q D ls ν).Q (scaledQuasiIso C Q D ls ν) ε
    ((scaledQuasiIso_iff C Q D ls ν ε).2 hε)
  have := isIso_counit_app h α R hR
  let e := (K.mapIso (asIso ((scaledQuasiIso C Q D ls ν).Q.map ε))).symm ≪≫ asIso (α.app R)
  refine ⟨fun i j hi => ?_, fun j => ?_⟩
  · rw [((cohomology C Q D ls' s i j).mapIso e).toLinearEquiv.finrank_eq]
    have hz : IsZero (((termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).obj
        R).obj.X i) := (tensorWith P).map_isZero (hzero i hi)
    refine @Module.finrank_zero_of_subsingleton k _ _ _ _ _
      (subsingleton_cohomology_of_piece C Q D ls' s i j
      ((termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).obj R)
      (ModuleCat.isZero_iff_subsingleton.1 ((piece C Q D ls' s j).map_isZero hz)))
  · rw [((cohomology C Q D ls' s n j).mapIso e).toLinearEquiv.finrank_eq]
    let G := tensorWith P ⋙ piece C Q D ls' s j
    let N := (single (Mod C Q D ls ν) (ComplexShape.up ℤ) n).obj M
    have hg : R.obj.d n (n + 1) = 0 := (hzero (n + 1) (by omega)).eq_of_tgt _ _
    -- the resolution is right exact at its top
    have hq := (quasiIsoAt_iff' ε.hom (n - 1) n (n + 1) (by simp) (by simp)).1 (hε.quasiIsoAt n)
    obtain ⟨hex, hepi⟩ := (ShortComplex.quasiIso_iff_of_zeros'
      ((shortComplexFunctor' (Mod C Q D ls ν) (ComplexShape.up ℤ) (n - 1) n (n + 1)).map ε.hom)
      hg (single_obj_d (ComplexShape.up ℤ) n M (n - 1) n)
        (single_obj_d (ComplexShape.up ℤ) n M n (n + 1))).1 hq
    have := preservesHomology_forget C Q D ls ν
    have hex' : Function.Exact (R.obj.d (n - 1) n).hom.1 (ε.hom.f n).hom.1 :=
      LinearMap.exact_iff.2 <| ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
        (hex.map (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν))).symm
    have : Epi (ε.hom.f n) := hepi
    have hsur := surjective_of_epi_finite (ε.hom.f n)
    obtain ⟨hGex, hGsur⟩ := exact_piece_tensorWith P _ _ hex' hsur s j
    let g := (G.mapHomologicalComplex (ComplexShape.up ℤ)).map ε.hom
    have hG : QuasiIsoAt g n := by
      rw [quasiIsoAt_iff' g (n - 1) n (n + 1) (by simp) (by simp),
        ShortComplex.quasiIso_iff_of_zeros' _ (show G.map (R.obj.d n (n + 1)) = 0 by
          rw [hg, G.map_zero])
          (show G.map (N.d (n - 1) n) = 0 by rw [single_obj_d, G.map_zero])
          (show G.map (N.d n (n + 1)) = 0 by rw [single_obj_d, G.map_zero])]
      refine ⟨(ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 ?_,
        (ModuleCat.epi_iff_surjective (G.map (ε.hom.f n))).2 hGsur⟩
      exact (LinearMap.exact_iff.1 hGex).symm
    have : IsIso (homologyMap g n) := (quasiIsoAt_iff_isIso_homologyMap g n).1 hG
    exact ((asIso (homologyMap g n)) ≪≫
      (HomologicalComplex.homologyFunctor _ _ n).mapIso
        ((HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) n).app M) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n _).toLinearEquiv.finrank_eq

end FloerLinks.Webster
