/-
Coherence of vertical fusion, where vacuum sectors and fusions are given by identifications.
-/
import Canon.Lemmas.ConformalNet.ExchangeNet
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusedOperator

/-!
# Coherence of vertical fusion

The top identity, the bottom identity and the associator of Connes fusion are given along unitaries
of bimodules, which read a bimodule as a standard form or as a fusion. For all such identifications
they exist, are unique and unitary, are natural in isomorphisms of the algebras too, and satisfy the
laws of units and the pentagon.

## Main results

* `FurtherNotions.ConformalNets.exists_topIdentity`, `FurtherNotions.ConformalNets.exists_bottomIdentity`,
  `FurtherNotions.ConformalNets.exists_verticalAssociator`: existence and uniqueness.
* `FurtherNotions.ConformalNets.topIdentity_eq_bottomIdentity`: the two identities agree on the vacuum.
* `FurtherNotions.ConformalNets.verticalAssociator_triangle`,
  `FurtherNotions.ConformalNets.verticalAssociator_pentagon`: coherence.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet
open FieldTheoryResults.ConformalNets FieldTheoryResults.ConnesFusion

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **A canonical unitary lies over an isomorphism.** -/
theorem bijective_of_isCanonicalUnitary {M N : VonNeumannAlgCat.{0}} {S : StandardForm M.alg}
    {S' : StandardForm N.alg} {σ : NormalStarAlgHom M.alg N.alg} {U : S.space ≃ₗᵢ[ℂ] S'.space}
    (h : IsCanonicalUnitary S S' σ U) : Function.Bijective σ.toStarAlgHom := by
  refine ⟨fun x y hxy => S.rep_injective (ContinuousLinearMap.ext fun v => U.injective ?_),
    fun y => ?_⟩
  · rw [h.1, h.1]
    exact congrArg (fun z => S'.rep z (U v)) hxy
  · obtain ⟨x, hx⟩ := S.mem_range_rep ((U.symm : S'.space →L[ℂ] S.space) ∘L S'.rep y ∘L
      (U : S.space →L[ℂ] S'.space)) (Set.mem_centralizer_iff.2 fun z hz => by
        obtain ⟨m, rfl⟩ := (S.mem_commutant z).1 hz
        refine ContinuousLinearMap.ext fun v => U.injective ?_
        show U ((S.right m).unop (U.symm (S'.rep y (U v)))) =
          U (U.symm (S'.rep y (U ((S.right m).unop v))))
        rw [h.right, h.right, U.apply_symm_apply, U.apply_symm_apply]
        exact (DFunLike.congr_fun (S'.toBimodule.left_right_comm y (σ m)) (U v)).symm)
    refine ⟨x, S'.rep_injective (ContinuousLinearMap.ext fun w => ?_)⟩
    obtain ⟨v, rfl⟩ := U.surjective w
    refine (h.1 x v).symm.trans ((congrArg U (DFunLike.congr_fun hx v)).trans ?_)
    exact U.apply_symm_apply _

section FusedOperators

variable {M M' N N' P P' : VonNeumannAlgCat.{0}} {S : StandardForm N.alg} {S' : StandardForm N'.alg}
  {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg} {X' : Bimodule M'.alg N'.alg}
  {Y' : Bimodule N'.alg P'.alg}

/-- The scalars inside an algebra, a normal homomorphism. -/
def scalars (M : VonNeumannAlgCat.{0}) : NormalStarAlgHom scalarAlgebra.alg M.alg where
  toStarAlgHom :=
    { toFun := Exchange.unitMap M
      map_one' := Exchange.unitMap_one M
      map_mul' := Exchange.unitMap_mul M
      map_zero' := map_zero (Exchange.unitMap M)
      map_add' := map_add (Exchange.unitMap M)
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact (map_smul (Exchange.unitMap M) c 1).trans
          (congrArg (c • ·) (Exchange.unitMap_one M))
      map_star' := Exchange.unitMap_star M }
  isNormal := Exchange.isNormalMap_unitMap M

/-- A Connes fusion, where the outer algebras are forgotten. -/
def forgetOuter (R : RelativeTensorProduct S X Y) :
    RelativeTensorProduct S
      (readBimodule (scalars M) (NormalStarAlgHom.id N.alg) X)
      (readBimodule (NormalStarAlgHom.id N.alg) (scalars P) Y) where
  toBimodule := readBimodule (scalars M) (scalars P) R.toBimodule
  tmul := R.tmul
  inner_tmul := R.inner_tmul
  dense_span := R.dense_span
  left_tmul _ := R.left_tmul _
  tmul_right _ := R.tmul_right _

/-- **Two maps that are linear over an isomorphism have exactly one fused operator.** -/
theorem existsUnique_isFusedOperator (R : RelativeTensorProduct S X Y)
    (R' : RelativeTensorProduct S' X' Y') {σ : NormalStarAlgHom N.alg N'.alg}
    {W : S.space ≃ₗᵢ[ℂ] S'.space} (hW : IsCanonicalUnitary S S' σ W)
    {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space}
    (hf : ∀ n, f ∘L (X.right n).unop = (X'.right (σ n)).unop ∘L f)
    (hg : ∀ n, g ∘L Y.left n = Y'.left (σ n) ∘L g) :
    ∃! T : R.toBimodule.space →L[ℂ] R'.toBimodule.space, IsFusedOperator σ R R' W f g T := by
  obtain ⟨T, hT⟩ := exists_isFusedOperator (forgetOuter R) (forgetOuter R')
    (NormalStarAlgHom.id _) (NormalStarAlgHom.id _) (bijective_of_isCanonicalUnitary hW) hW hf hg
  have h : IsFusedOperator σ R R' W f g T := ⟨hT.bijective, hW, hf, hg, hT.map_tmul⟩
  exact ⟨T, h, fun T' h' => h'.unique h⟩

end FusedOperators

section BimoduleUnitaries

variable {M N : VonNeumannAlgCat.{0}} {X Y Z : Bimodule M.alg N.alg}

/-- The identity is a unitary of bimodules. -/
theorem isBimoduleUnitary_refl (X : Bimodule M.alg N.alg) :
    IsBimoduleUnitary X X (LinearIsometryEquiv.refl ℂ _) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The inverse of a unitary of bimodules is one. -/
theorem isBimoduleUnitary_symm {U : X.space ≃ₗᵢ[ℂ] Y.space} (h : IsBimoduleUnitary X Y U) :
    IsBimoduleUnitary Y X U.symm :=
  ⟨fun x ξ => U.injective (by rw [h.1, U.apply_symm_apply, U.apply_symm_apply]),
    fun y ξ => U.injective (by rw [h.2, U.apply_symm_apply, U.apply_symm_apply])⟩

/-- Unitaries of bimodules compose. -/
theorem isBimoduleUnitary_trans {U : X.space ≃ₗᵢ[ℂ] Y.space} {V : Y.space ≃ₗᵢ[ℂ] Z.space}
    (h : IsBimoduleUnitary X Y U) (h' : IsBimoduleUnitary Y Z V) :
    IsBimoduleUnitary X Z (U.trans V) :=
  ⟨fun x ξ => (congrArg V (h.1 x ξ)).trans (h'.1 x _),
    fun y ξ => (congrArg V (h.2 y ξ)).trans (h'.2 y _)⟩

/-- The isomorphism of a unitary of bimodules. -/
def isoOfBimoduleUnitary {U : X.space ≃ₗᵢ[ℂ] Y.space} (h : IsBimoduleUnitary X Y U) : X ≅ Y :=
  Bimodule.isoOfUnitary U h.1 h.2

/-- An isometric isomorphism of bimodules is a unitary. -/
theorem exists_isBimoduleUnitary (i : X ≅ Y) (hi : ∀ v, ‖i.hom.toCLM v‖ = ‖v‖) :
    ∃ U : X.space ≃ₗᵢ[ℂ] Y.space, IsBimoduleUnitary X Y U ∧
      (U.toContinuousLinearEquiv : X.space →L[ℂ] Y.space) = i.hom.toCLM :=
  ⟨LinearIsometryEquiv.ofSurjective ⟨i.hom.toCLM.toLinearMap, hi⟩ fun w =>
    ⟨i.inv.toCLM w, DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM i.inv_hom_id) w⟩,
    ⟨fun x ξ => DFunLike.congr_fun (i.hom.comp_left x) ξ,
      fun y ξ => DFunLike.congr_fun (i.hom.comp_right y) ξ⟩, rfl⟩

/-- The fusion of two unitaries of bimodules is one. -/
theorem norm_fuseIso {P : VonNeumannAlgCat.{0}} {S : StandardForm N.alg} {X' : Bimodule N.alg P.alg}
    {Y' : Bimodule N.alg P.alg} {U : X.space ≃ₗᵢ[ℂ] Y.space} (hU : IsBimoduleUnitary X Y U)
    {V : X'.space ≃ₗᵢ[ℂ] Y'.space} (hV : IsBimoduleUnitary X' Y' V)
    (R : RelativeTensorProduct S X X') (R' : RelativeTensorProduct S Y Y')
    (v : R.toBimodule.space) :
    ‖(fuseIso R R' (isoOfBimoduleUnitary hU) (isoOfBimoduleUnitary hV)).hom.toCLM v‖ = ‖v‖ :=
  IsFusedOperator.norm_apply U.inner_map_map V.inner_map_map
    (isFusedOperator_of_linear (isoOfBimoduleUnitary hU).hom.comp_right
      (isoOfBimoduleUnitary hV).hom.comp_left fun ξ _ η h =>
        (fuseHom_tmul R R' _ _ ξ η).trans (congrArg (fun ζ => R'.tmul ζ (V η))
          (Subtype.ext (ContinuousLinearMap.ext fun v => (h v).symm)))) v

end BimoduleUnitaries

section Units

variable {M N P : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}

/-- A bounded vector of a standard bimodule is an element of the algebra. -/
theorem exists_rep_of_isBimoduleUnitary {X : Bimodule N.alg N.alg} {u : S.space ≃ₗᵢ[ℂ] X.space}
    (hu : IsBimoduleUnitary S.toBimodule X u) (ξ : S.boundedVectors X) :
    ∃ n, ∀ v, ξ.1 v = u (S.rep n v) := by
  obtain ⟨n, hn⟩ := exists_rep_eq (pushVec S (isoOfBimoduleUnitary hu).inv ξ)
  refine ⟨n, fun v => ?_⟩
  rw [hn]
  exact (u.apply_symm_apply (ξ.1 v)).symm

/-- **The top identity exists, is unique and a unitary of bimodules.** -/
theorem exists_topIdentity {X : Bimodule N.alg N.alg} (Y : Bimodule N.alg P.alg)
    {u : S.space ≃ₗᵢ[ℂ] X.space} (hu : IsBimoduleUnitary S.toBimodule X u)
    (R : RelativeTensorProduct S X Y) :
    ∃ U : R.toBimodule.space ≃ₗᵢ[ℂ] Y.space, IsBimoduleUnitary R.toBimodule Y U ∧
      ∀ i : R.toBimodule.space →L[ℂ] Y.space,
        IsTopIdentity u R i ↔
          i = (U.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] Y.space) := by
  let F := VonNeumannAlgebra.ConnesFusion.fusion S S.toBimodule Y
  let c := fuseIso R F (isoOfBimoduleUnitary (isBimoduleUnitary_symm hu))
    (isoOfBimoduleUnitary (isBimoduleUnitary_refl Y))
  obtain ⟨U, hU, hUc⟩ := exists_isBimoduleUnitary (c ≪≫ fuseLeftUnit F) fun v =>
    (norm_fuseLeftUnit F _).trans (norm_fuseIso _ _ R F v)
  have h₀ : IsTopIdentity u R (U.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] Y.space) := by
    refine ⟨hu, fun ξ n η h => ?_⟩
    rw [hUc]
    refine (congrArg (fuseLeftUnit F).hom.toCLM (fuseHom_tmul R F _ _ ξ η)).trans ?_
    refine fuseLeftUnit_tmul F _ n η (ContinuousLinearMap.ext fun v => ?_)
    exact ((congrArg u.symm (h v)).trans (u.symm_apply_apply _)).symm
  refine ⟨U, hU, fun i => ⟨fun h => R.ext_tmul fun ξ η => ?_, fun h => h ▸ h₀⟩⟩
  obtain ⟨n, hn⟩ := exists_rep_of_isBimoduleUnitary hu ξ
  exact (h.map_tmul ξ n η hn).trans (h₀.map_tmul ξ n η hn).symm

/-- **The bottom identity exists, is unique and a unitary of bimodules.** -/
theorem exists_bottomIdentity (X : Bimodule M.alg N.alg) {Y : Bimodule N.alg N.alg}
    {u : S.space ≃ₗᵢ[ℂ] Y.space} (hu : IsBimoduleUnitary S.toBimodule Y u)
    (R : RelativeTensorProduct S X Y) :
    ∃ U : R.toBimodule.space ≃ₗᵢ[ℂ] X.space, IsBimoduleUnitary R.toBimodule X U ∧
      ∀ i : R.toBimodule.space →L[ℂ] X.space,
        IsBottomIdentity u R i ↔
          i = (U.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] X.space) := by
  let F := VonNeumannAlgebra.ConnesFusion.fusion S X S.toBimodule
  let c := fuseIso R F (isoOfBimoduleUnitary (isBimoduleUnitary_refl X))
    (isoOfBimoduleUnitary (isBimoduleUnitary_symm hu))
  obtain ⟨U, hU, hUc⟩ := exists_isBimoduleUnitary (c ≪≫ fuseRightUnit F) fun v =>
    (norm_fuseRightUnit F _).trans (norm_fuseIso _ _ R F v)
  have h₀ : IsBottomIdentity u R (U.toContinuousLinearEquiv :
      R.toBimodule.space →L[ℂ] X.space) := by
    refine ⟨hu, fun ξ v => ?_⟩
    rw [hUc]
    refine (congrArg (fuseRightUnit F).hom.toCLM (fuseHom_tmul R F _ _ ξ (u v))).trans ?_
    refine (fuseRightUnit_tmul F _ _).trans ?_
    exact congrArg ξ.1 (u.symm_apply_apply v)
  refine ⟨U, hU, fun i => ⟨fun h => R.ext_tmul fun ξ η => ?_, fun h => h ▸ h₀⟩⟩
  obtain ⟨v, rfl⟩ := u.surjective η
  exact (h.map_tmul ξ v).trans (h₀.map_tmul ξ v).symm

/-- **Top and bottom identity agree on the vacuum.** -/
theorem topIdentity_eq_bottomIdentity {X : Bimodule N.alg N.alg} {u : S.space ≃ₗᵢ[ℂ] X.space}
    {R : RelativeTensorProduct S X X} {i j : R.toBimodule.space →L[ℂ] X.space}
    (hi : IsTopIdentity u R i) (hj : IsBottomIdentity u R j) : i = j := by
  refine R.ext_tmul fun ξ η => ?_
  obtain ⟨n, hn⟩ := exists_rep_of_isBimoduleUnitary hi.isBimoduleUnitary ξ
  obtain ⟨v, rfl⟩ := u.surjective η
  rw [hi.map_tmul ξ n _ hn, hj.map_tmul, hn]
  exact (hi.isBimoduleUnitary.1 n v).symm

variable {M' N' P' : VonNeumannAlgCat.{0}} {S' : StandardForm N'.alg}
  {σ : NormalStarAlgHom N.alg N'.alg} {W : S.space ≃ₗᵢ[ℂ] S'.space}

/-- **The top identity is natural**, also in isomorphisms of the algebras. -/
theorem topIdentity_natural {X : Bimodule N.alg N.alg} {Y : Bimodule N.alg P.alg}
    {X' : Bimodule N'.alg N'.alg} {Y' : Bimodule N'.alg P'.alg} {u : S.space ≃ₗᵢ[ℂ] X.space}
    {u' : S'.space ≃ₗᵢ[ℂ] X'.space} {R : RelativeTensorProduct S X Y}
    {R' : RelativeTensorProduct S' X' Y'} {i : R.toBimodule.space →L[ℂ] Y.space}
    {i' : R'.toBimodule.space →L[ℂ] Y'.space} (hi : IsTopIdentity u R i)
    (hi' : IsTopIdentity u' R' i') {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space}
    (hf : ∀ v, f (u v) = u' (W v)) {T : R.toBimodule.space →L[ℂ] R'.toBimodule.space}
    (hT : IsFusedOperator σ R R' W f g T) : i' ∘L T = g ∘L i := by
  refine R.ext_tmul fun ξ η => ?_
  obtain ⟨n, hn⟩ := exists_rep_of_isBimoduleUnitary hi.isBimoduleUnitary ξ
  obtain ⟨ξ', hξ⟩ := hT.exists_boundedVector ξ
  show i' (T (R.tmul ξ η)) = g (i (R.tmul ξ η))
  rw [hT.map_tmul ξ ξ' η hξ, hi.map_tmul ξ n η hn, hi'.map_tmul ξ' (σ n) _ fun w => by
    obtain ⟨v, rfl⟩ := W.surjective w
    rw [hξ, hn, hf, hT.isCanonicalUnitary.1]]
  exact (DFunLike.congr_fun (hT.second_linear n) η).symm

/-- **The bottom identity is natural**, also in isomorphisms of the algebras. -/
theorem bottomIdentity_natural {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg N.alg}
    {X' : Bimodule M'.alg N'.alg} {Y' : Bimodule N'.alg N'.alg} {u : S.space ≃ₗᵢ[ℂ] Y.space}
    {u' : S'.space ≃ₗᵢ[ℂ] Y'.space} {R : RelativeTensorProduct S X Y}
    {R' : RelativeTensorProduct S' X' Y'} {i : R.toBimodule.space →L[ℂ] X.space}
    {i' : R'.toBimodule.space →L[ℂ] X'.space} (hi : IsBottomIdentity u R i)
    (hi' : IsBottomIdentity u' R' i') {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space}
    (hg : ∀ v, g (u v) = u' (W v)) {T : R.toBimodule.space →L[ℂ] R'.toBimodule.space}
    (hT : IsFusedOperator σ R R' W f g T) : i' ∘L T = f ∘L i := by
  refine R.ext_tmul fun ξ η => ?_
  obtain ⟨v, rfl⟩ := u.surjective η
  obtain ⟨ξ', hξ⟩ := hT.exists_boundedVector ξ
  show i' (T (R.tmul ξ (u v))) = f (i (R.tmul ξ (u v)))
  rw [hT.map_tmul ξ ξ' _ hξ, hi.map_tmul, hg, hi'.map_tmul, hξ]

end Units

section Associator

variable {M N P Q : VonNeumannAlgCat.{0}} {S : StandardForm N.alg} {T : StandardForm P.alg}
  {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg} {Z : Bimodule P.alg Q.alg}
  {V : Bimodule M.alg P.alg} {V' : Bimodule N.alg Q.alg} {XY : RelativeTensorProduct S X Y}
  {u : XY.toBimodule.space ≃ₗᵢ[ℂ] V.space} {YZ : RelativeTensorProduct T Y Z}
  {w : YZ.toBimodule.space ≃ₗᵢ[ℂ] V'.space}

/-- The bounded vector `u (ξ ⊠ η)`. -/
def readPair (hu : IsBimoduleUnitary XY.toBimodule V u) (ξ : S.boundedVectors X)
    (η : T.boundedVectors Y) : T.boundedVectors V :=
  pushVec T (isoOfBimoduleUnitary hu).hom (pairVector XY ξ η)

/-- Its values. -/
theorem readPair_apply (hu : IsBimoduleUnitary XY.toBimodule V u) (ξ : S.boundedVectors X)
    (η : T.boundedVectors Y) (v : T.space) : (readPair hu ξ η).1 v = u (XY.tmul ξ (η.1 v)) := rfl

/-- Maps out of `(X ⊠ Y) ⊠ Z` that agree on all `(ξ ⊠ η) ⊠ ζ` are equal. -/
theorem ext_readPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hu : IsBimoduleUnitary XY.toBimodule V u) (R : RelativeTensorProduct T V Z)
    {A B : R.toBimodule.space →L[ℂ] E}
    (h : ∀ ξ η ζ, A (R.tmul (readPair hu ξ η) ζ) = B (R.tmul (readPair hu ξ η) ζ)) : A = B := by
  let F := VonNeumannAlgebra.ConnesFusion.fusion T XY.toBimodule Z
  let c := fuseIso F R (isoOfBimoduleUnitary hu) (Iso.refl Z)
  have e : A ∘L c.hom.toCLM = B ∘L c.hom.toCLM := ext_triple F fun ξ η ζ => by
    have e' := fuseHom_tmul F R (isoOfBimoduleUnitary hu).hom (𝟙 Z) (pairVector XY ξ η) ζ
    exact (congrArg A e').trans ((h ξ η ζ).trans (congrArg B e').symm)
  refine ContinuousLinearMap.ext fun v => ?_
  have e' : c.hom.toCLM (c.inv.toCLM v) = v :=
    DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM c.inv_hom_id) v
  rw [← e']
  exact DFunLike.congr_fun e _

/-- Maps out of `((X ⊠ Y) ⊠ Z) ⊠ W` that agree on all `((ξ ⊠ η) ⊠ ζ) ⊠ ω` are equal. -/
theorem ext_readPair_readPair {O : VonNeumannAlgCat.{0}} {T' : StandardForm Q.alg}
    {VZ : RelativeTensorProduct T V Z} {V₂ : Bimodule M.alg Q.alg}
    {u₂ : VZ.toBimodule.space ≃ₗᵢ[ℂ] V₂.space} {Y' : Bimodule Q.alg O.alg} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hu : IsBimoduleUnitary XY.toBimodule V u)
    (hu₂ : IsBimoduleUnitary VZ.toBimodule V₂ u₂) (R : RelativeTensorProduct T' V₂ Y')
    {A B : R.toBimodule.space →L[ℂ] E}
    (h : ∀ ξ η ζ ω, A (R.tmul (readPair hu₂ (readPair hu ξ η) ζ) ω) =
      B (R.tmul (readPair hu₂ (readPair hu ξ η) ζ) ω)) : A = B := by
  let F := VonNeumannAlgebra.ConnesFusion.fusion T XY.toBimodule Z
  let F' := VonNeumannAlgebra.ConnesFusion.fusion T' F.toBimodule Y'
  let c := fuseIso F VZ (isoOfBimoduleUnitary hu) (Iso.refl Z)
  let c' := fuseIso F' R (c ≪≫ isoOfBimoduleUnitary hu₂) (Iso.refl Y')
  have e : A ∘L c'.hom.toCLM = B ∘L c'.hom.toCLM := ext_quadruple F F' fun ξ η ζ ω => by
    have e' : c'.hom.toCLM (F'.tmul (pairVector F (pairVector XY ξ η) ζ) ω) =
        R.tmul (readPair hu₂ (readPair hu ξ η) ζ) ω :=
      (fuseHom_tmul F' R _ _ _ ω).trans (congrArg (fun t => R.tmul t ω)
        (Subtype.ext (ContinuousLinearMap.ext fun v =>
          congrArg u₂ (fuseHom_tmul F VZ _ _ (pairVector XY ξ η) (ζ.1 v)))))
    exact (congrArg A e').trans ((h ξ η ζ ω).trans (congrArg B e').symm)
  refine ContinuousLinearMap.ext fun v => ?_
  have e' : c'.hom.toCLM (c'.inv.toCLM v) = v :=
    DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM c'.inv_hom_id) v
  rw [← e']
  exact DFunLike.congr_fun e _

/-- **The associator exists, is unique and a unitary of bimodules.** -/
theorem exists_verticalAssociator (hu : IsBimoduleUnitary XY.toBimodule V u)
    (hw : IsBimoduleUnitary YZ.toBimodule V' w) (VZ : RelativeTensorProduct T V Z)
    (XV : RelativeTensorProduct S X V') :
    ∃ U : VZ.toBimodule.space ≃ₗᵢ[ℂ] XV.toBimodule.space,
      IsBimoduleUnitary VZ.toBimodule XV.toBimodule U ∧
        ∀ a : VZ.toBimodule.space →L[ℂ] XV.toBimodule.space,
          IsVerticalAssociator XY u YZ w VZ XV a ↔
            a = (U.toContinuousLinearEquiv : VZ.toBimodule.space →L[ℂ] XV.toBimodule.space) := by
  let F := VonNeumannAlgebra.ConnesFusion.fusion T XY.toBimodule Z
  let F' := VonNeumannAlgebra.ConnesFusion.fusion S X YZ.toBimodule
  let c := fuseIso VZ F (isoOfBimoduleUnitary (isBimoduleUnitary_symm hu))
    (isoOfBimoduleUnitary (isBimoduleUnitary_refl Z))
  let c' := fuseIso F' XV (isoOfBimoduleUnitary (isBimoduleUnitary_refl X))
    (isoOfBimoduleUnitary hw)
  obtain ⟨U, hU, hUc⟩ := exists_isBimoduleUnitary (c ≪≫ fuseAssoc XY F YZ F' ≪≫ c') fun v =>
    (norm_fuseIso _ _ F' XV _).trans ((norm_fuseAssoc XY F YZ F' _).trans
      (norm_fuseIso _ _ VZ F v))
  have h₀ : IsVerticalAssociator XY u YZ w VZ XV (U.toContinuousLinearEquiv :
      VZ.toBimodule.space →L[ℂ] XV.toBimodule.space) := by
    refine ⟨hu, hw, fun ξ η θ ζ h => ?_⟩
    rw [hUc]
    have e₁ : c.hom.toCLM (VZ.tmul θ ζ) = F.tmul (pairVector XY ξ η) ζ :=
      (fuseHom_tmul VZ F _ _ θ ζ).trans (congrArg (fun t => F.tmul t ζ)
        (Subtype.ext (ContinuousLinearMap.ext fun v =>
          (congrArg u.symm (h v)).trans (u.symm_apply_apply _))))
    refine (congrArg c'.hom.toCLM ((congrArg (fuseAssoc XY F YZ F').hom.toCLM e₁).trans
      (fuseAssoc_tmul XY F YZ F' ξ η ζ))).trans ((fuseHom_tmul F' XV _ _ ξ _).trans ?_)
    exact congrArg (fun t => XV.tmul t _) (Subtype.ext (ContinuousLinearMap.id_comp ξ.1))
  refine ⟨U, hU, fun a => ⟨fun h => ext_readPair hu VZ fun ξ η ζ => ?_, fun h => h ▸ h₀⟩⟩
  exact (h.map_tmul ξ η _ ζ fun _ => rfl).trans (h₀.map_tmul ξ η _ ζ fun _ => rfl).symm

/-- **The associator is natural**, also in isomorphisms of the algebras. -/
theorem verticalAssociator_natural {M' N' P' Q' : VonNeumannAlgCat.{0}} {S' : StandardForm N'.alg}
    {T' : StandardForm P'.alg} {X' : Bimodule M'.alg N'.alg} {Y' : Bimodule N'.alg P'.alg}
    {Z' : Bimodule P'.alg Q'.alg} {V₁ : Bimodule M'.alg P'.alg} {V₁' : Bimodule N'.alg Q'.alg}
    {XY' : RelativeTensorProduct S' X' Y'} {u' : XY'.toBimodule.space ≃ₗᵢ[ℂ] V₁.space}
    {YZ' : RelativeTensorProduct T' Y' Z'} {w' : YZ'.toBimodule.space ≃ₗᵢ[ℂ] V₁'.space}
    {VZ : RelativeTensorProduct T V Z} {XV : RelativeTensorProduct S X V'}
    {VZ' : RelativeTensorProduct T' V₁ Z'} {XV' : RelativeTensorProduct S' X' V₁'}
    {a : VZ.toBimodule.space →L[ℂ] XV.toBimodule.space}
    {a' : VZ'.toBimodule.space →L[ℂ] XV'.toBimodule.space}
    (ha : IsVerticalAssociator XY u YZ w VZ XV a)
    (ha' : IsVerticalAssociator XY' u' YZ' w' VZ' XV' a')
    {σ : NormalStarAlgHom N.alg N'.alg} {τ : NormalStarAlgHom P.alg P'.alg}
    {W₁ : S.space ≃ₗᵢ[ℂ] S'.space} {W₂ : T.space ≃ₗᵢ[ℂ] T'.space} {f : X.space →L[ℂ] X'.space}
    {g : Y.space →L[ℂ] Y'.space} {h : Z.space →L[ℂ] Z'.space}
    {fg : XY.toBimodule.space →L[ℂ] XY'.toBimodule.space}
    {gh : YZ.toBimodule.space →L[ℂ] YZ'.toBimodule.space} {p : V.space →L[ℂ] V₁.space}
    {q : V'.space →L[ℂ] V₁'.space} {p_h : VZ.toBimodule.space →L[ℂ] VZ'.toBimodule.space}
    {f_q : XV.toBimodule.space →L[ℂ] XV'.toBimodule.space}
    (hfg : IsFusedOperator σ XY XY' W₁ f g fg) (hgh : IsFusedOperator τ YZ YZ' W₂ g h gh)
    (hp : ∀ v, p (u v) = u' (fg v)) (hq : ∀ v, q (w v) = w' (gh v))
    (hp_h : IsFusedOperator τ VZ VZ' W₂ p h p_h) (hf_q : IsFusedOperator σ XV XV' W₁ f q f_q) :
    a' ∘L p_h = f_q ∘L a := by
  refine ext_readPair ha.first_isBimoduleUnitary VZ fun ξ η ζ => ?_
  obtain ⟨ξ', hξ⟩ := hfg.exists_boundedVector ξ
  obtain ⟨η', hη⟩ := hgh.exists_boundedVector η
  show a' (p_h (VZ.tmul _ ζ)) = f_q (a (VZ.tmul _ ζ))
  rw [ha.map_tmul ξ η _ ζ fun _ => rfl, hf_q.map_tmul ξ ξ' _ hξ, hq, hgh.map_tmul η η' ζ hη,
    hp_h.map_tmul _ (readPair ha'.first_isBimoduleUnitary ξ' η') ζ fun v => ?_,
    ha'.map_tmul ξ' η' _ _ fun _ => rfl]
  rw [readPair_apply, readPair_apply, hp, hfg.map_tmul ξ ξ' _ hξ, hη]

end Associator

section Coherence

variable {M N P Q : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}

/-- **Top identity and associator**: the top identity of a fusion is that of its first factor. -/
theorem verticalAssociator_top {T : StandardForm P.alg} {X : Bimodule N.alg N.alg}
    {Y : Bimodule N.alg P.alg} {Z : Bimodule P.alg Q.alg} {V : Bimodule N.alg P.alg}
    {V' : Bimodule N.alg Q.alg} {XY : RelativeTensorProduct S X Y}
    {u : XY.toBimodule.space ≃ₗᵢ[ℂ] V.space} {YZ : RelativeTensorProduct T Y Z}
    {w : YZ.toBimodule.space ≃ₗᵢ[ℂ] V'.space} {VZ : RelativeTensorProduct T V Z}
    {XV : RelativeTensorProduct S X V'} {a : VZ.toBimodule.space →L[ℂ] XV.toBimodule.space}
    (ha : IsVerticalAssociator XY u YZ w VZ XV a) {u₀ : S.space ≃ₗᵢ[ℂ] X.space}
    {i : XY.toBimodule.space →L[ℂ] Y.space} (hi : IsTopIdentity u₀ XY i)
    {i' : XV.toBimodule.space →L[ℂ] V'.space} (hi' : IsTopIdentity u₀ XV i')
    {p : V.space →L[ℂ] Y.space} (hp : ∀ v, p (u v) = i v)
    {k : VZ.toBimodule.space →L[ℂ] YZ.toBimodule.space}
    (hk : IsFusedOperator (NormalStarAlgHom.id P.alg) VZ YZ (LinearIsometryEquiv.refl ℂ _) p
      (ContinuousLinearMap.id ℂ _) k) (v : VZ.toBimodule.space) : i' (a v) = w (k v) := by
  suffices h : i' ∘L a = (w.toContinuousLinearEquiv : YZ.toBimodule.space →L[ℂ] V'.space) ∘L k from
    DFunLike.congr_fun h v
  refine ext_readPair ha.first_isBimoduleUnitary VZ fun ξ η ζ => ?_
  obtain ⟨n, hn⟩ := exists_rep_of_isBimoduleUnitary hi.isBimoduleUnitary ξ
  obtain ⟨η', hη⟩ := hk.exists_boundedVector (readPair ha.first_isBimoduleUnitary ξ η)
  have e : YZ.toBimodule.left n (YZ.tmul η ζ) = YZ.tmul η' ζ :=
    YZ.left_tmul n η η' ζ (ContinuousLinearMap.ext fun v =>
      (hη v).trans ((hp _).trans (hi.map_tmul ξ n _ hn)))
  show i' (a (VZ.tmul _ ζ)) = w (k (VZ.tmul _ ζ))
  rw [ha.map_tmul ξ η _ ζ fun _ => rfl, hi'.map_tmul ξ n _ hn, hk.map_tmul _ η' ζ hη]
  exact (ha.second_isBimoduleUnitary.1 n _).symm.trans (congrArg w e)

/-- **Triangle**: the associator carries the bottom identity of the first fusion to the top identity
of the second. -/
theorem verticalAssociator_triangle {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg N.alg}
    {Z : Bimodule N.alg Q.alg} {V : Bimodule M.alg N.alg} {V' : Bimodule N.alg Q.alg}
    {XY : RelativeTensorProduct S X Y} {u : XY.toBimodule.space ≃ₗᵢ[ℂ] V.space}
    {YZ : RelativeTensorProduct S Y Z} {w : YZ.toBimodule.space ≃ₗᵢ[ℂ] V'.space}
    {VZ : RelativeTensorProduct S V Z} {XV : RelativeTensorProduct S X V'}
    {a : VZ.toBimodule.space →L[ℂ] XV.toBimodule.space}
    (ha : IsVerticalAssociator XY u YZ w VZ XV a) {u₀ : S.space ≃ₗᵢ[ℂ] Y.space}
    {j : XY.toBimodule.space →L[ℂ] X.space} (hj : IsBottomIdentity u₀ XY j)
    {i : YZ.toBimodule.space →L[ℂ] Z.space} (hi : IsTopIdentity u₀ YZ i)
    {p : V.space →L[ℂ] X.space} (hp : ∀ v, p (u v) = j v) {q : V'.space →L[ℂ] Z.space}
    (hq : ∀ v, q (w v) = i v) (XZ : RelativeTensorProduct S X Z)
    {k : VZ.toBimodule.space →L[ℂ] XZ.toBimodule.space}
    (hk : IsFusedOperator (NormalStarAlgHom.id N.alg) VZ XZ (LinearIsometryEquiv.refl ℂ _) p
      (ContinuousLinearMap.id ℂ _) k) {l : XV.toBimodule.space →L[ℂ] XZ.toBimodule.space}
    (hl : IsFusedOperator (NormalStarAlgHom.id N.alg) XV XZ (LinearIsometryEquiv.refl ℂ _)
      (ContinuousLinearMap.id ℂ _) q l) : l ∘L a = k := by
  refine ext_readPair ha.first_isBimoduleUnitary VZ fun ξ η ζ => ?_
  obtain ⟨n, hn⟩ := exists_rep_of_isBimoduleUnitary hi.isBimoduleUnitary η
  obtain ⟨ξ', hξ⟩ := hk.exists_boundedVector (readPair ha.first_isBimoduleUnitary ξ η)
  show l (a (VZ.tmul _ ζ)) = k (VZ.tmul _ ζ)
  rw [ha.map_tmul ξ η _ ζ fun _ => rfl, hl.map_tmul ξ ξ _ fun _ => rfl, hq,
    hi.map_tmul η n ζ hn, hk.map_tmul _ ξ' ζ hξ]
  refine (XZ.tmul_balanced ξ ξ' n ζ (ContinuousLinearMap.ext fun v => ?_)).symm
  refine (hξ v).trans ((hp _).trans ?_)
  exact (congrArg (fun t => j (XY.tmul ξ t)) (hn v)).trans (hj.map_tmul ξ _)

/-- **Bottom identity and associator**: the bottom identity of a fusion is that of its second
factor. -/
theorem verticalAssociator_bottom {T : StandardForm P.alg} {X : Bimodule M.alg N.alg}
    {Y : Bimodule N.alg P.alg} {Z : Bimodule P.alg P.alg} {V : Bimodule M.alg P.alg}
    {V' : Bimodule N.alg P.alg} {XY : RelativeTensorProduct S X Y}
    {u : XY.toBimodule.space ≃ₗᵢ[ℂ] V.space} {YZ : RelativeTensorProduct T Y Z}
    {w : YZ.toBimodule.space ≃ₗᵢ[ℂ] V'.space} {VZ : RelativeTensorProduct T V Z}
    {XV : RelativeTensorProduct S X V'} {a : VZ.toBimodule.space →L[ℂ] XV.toBimodule.space}
    (ha : IsVerticalAssociator XY u YZ w VZ XV a) {u₀ : T.space ≃ₗᵢ[ℂ] Z.space}
    {j : VZ.toBimodule.space →L[ℂ] V.space} (hj : IsBottomIdentity u₀ VZ j)
    {j' : YZ.toBimodule.space →L[ℂ] Y.space} (hj' : IsBottomIdentity u₀ YZ j')
    {q : V'.space →L[ℂ] Y.space} (hq : ∀ v, q (w v) = j' v)
    {l : XV.toBimodule.space →L[ℂ] XY.toBimodule.space}
    (hl : IsFusedOperator (NormalStarAlgHom.id N.alg) XV XY (LinearIsometryEquiv.refl ℂ _)
      (ContinuousLinearMap.id ℂ _) q l) (v : VZ.toBimodule.space) : u (l (a v)) = j v := by
  suffices h : (u.toContinuousLinearEquiv : XY.toBimodule.space →L[ℂ] V.space) ∘L l ∘L a = j from
    DFunLike.congr_fun h v
  refine ext_readPair ha.first_isBimoduleUnitary VZ fun ξ η ζ => ?_
  obtain ⟨v, rfl⟩ := u₀.surjective ζ
  show u (l (a (VZ.tmul _ (u₀ v)))) = j (VZ.tmul _ (u₀ v))
  rw [ha.map_tmul ξ η _ _ fun _ => rfl, hl.map_tmul ξ ξ _ fun _ => rfl, hq, hj'.map_tmul,
    hj.map_tmul, readPair_apply]

/-- **Pentagon** for four bimodules `A`, `B`, `C` and `D`. Each fusion of two or three of them is
read as a bimodule. -/
theorem verticalAssociator_pentagon {O : VonNeumannAlgCat.{0}} {T : StandardForm P.alg}
    {R : StandardForm Q.alg} {A : Bimodule M.alg N.alg} {B : Bimodule N.alg P.alg}
    {C : Bimodule P.alg Q.alg} {D : Bimodule Q.alg O.alg} {AB : Bimodule M.alg P.alg}
    {BC : Bimodule N.alg Q.alg} {CD : Bimodule P.alg O.alg} {AB_C A_BC : Bimodule M.alg Q.alg}
    {BC_D B_CD : Bimodule N.alg O.alg} {rAB : RelativeTensorProduct S A B}
    {uAB : rAB.toBimodule.space ≃ₗᵢ[ℂ] AB.space} {rBC : RelativeTensorProduct T B C}
    {uBC : rBC.toBimodule.space ≃ₗᵢ[ℂ] BC.space} {rCD : RelativeTensorProduct R C D}
    {uCD : rCD.toBimodule.space ≃ₗᵢ[ℂ] CD.space} {rAB_C : RelativeTensorProduct T AB C}
    {uAB_C : rAB_C.toBimodule.space ≃ₗᵢ[ℂ] AB_C.space} {rA_BC : RelativeTensorProduct S A BC}
    {uA_BC : rA_BC.toBimodule.space ≃ₗᵢ[ℂ] A_BC.space} {rBC_D : RelativeTensorProduct R BC D}
    {uBC_D : rBC_D.toBimodule.space ≃ₗᵢ[ℂ] BC_D.space} {rB_CD : RelativeTensorProduct T B CD}
    {uB_CD : rB_CD.toBimodule.space ≃ₗᵢ[ℂ] B_CD.space} {r₁ : RelativeTensorProduct R AB_C D}
    {r₂ : RelativeTensorProduct R A_BC D} {r₃ : RelativeTensorProduct S A BC_D}
    {r₄ : RelativeTensorProduct S A B_CD} {r₅ : RelativeTensorProduct T AB CD}
    {aABC : rAB_C.toBimodule.space →L[ℂ] rA_BC.toBimodule.space}
    (hABC : IsVerticalAssociator rAB uAB rBC uBC rAB_C rA_BC aABC)
    {aBCD : rBC_D.toBimodule.space →L[ℂ] rB_CD.toBimodule.space}
    (hBCD : IsVerticalAssociator rBC uBC rCD uCD rBC_D rB_CD aBCD)
    {a₁ : r₂.toBimodule.space →L[ℂ] r₃.toBimodule.space}
    (h₁ : IsVerticalAssociator rA_BC uA_BC rBC_D uBC_D r₂ r₃ a₁)
    {a₂ : r₁.toBimodule.space →L[ℂ] r₅.toBimodule.space}
    (h₂ : IsVerticalAssociator rAB_C uAB_C rCD uCD r₁ r₅ a₂)
    {a₃ : r₅.toBimodule.space →L[ℂ] r₄.toBimodule.space}
    (h₃ : IsVerticalAssociator rAB uAB rB_CD uB_CD r₅ r₄ a₃) {p : AB_C.space →L[ℂ] A_BC.space}
    (hp : ∀ v, p (uAB_C v) = uA_BC (aABC v)) {p_D : r₁.toBimodule.space →L[ℂ] r₂.toBimodule.space}
    (hp_D : IsFusedOperator (NormalStarAlgHom.id Q.alg) r₁ r₂ (LinearIsometryEquiv.refl ℂ _) p
      (ContinuousLinearMap.id ℂ _) p_D) {q : BC_D.space →L[ℂ] B_CD.space}
    (hq : ∀ v, q (uBC_D v) = uB_CD (aBCD v)) {A_q : r₃.toBimodule.space →L[ℂ] r₄.toBimodule.space}
    (hA_q : IsFusedOperator (NormalStarAlgHom.id N.alg) r₃ r₄ (LinearIsometryEquiv.refl ℂ _)
      (ContinuousLinearMap.id ℂ _) q A_q) : A_q ∘L a₁ ∘L p_D = a₃ ∘L a₂ := by
  refine ext_readPair_readPair hABC.first_isBimoduleUnitary h₂.first_isBimoduleUnitary r₁
    fun α β γ δ => ?_
  let βγ := readPair hABC.second_isBimoduleUnitary β γ
  show A_q (a₁ (p_D (r₁.tmul _ δ))) = a₃ (a₂ (r₁.tmul _ δ))
  rw [h₂.map_tmul _ γ _ δ fun _ => rfl, h₃.map_tmul α β _ _ fun _ => rfl,
    hp_D.map_tmul _ (readPair h₁.first_isBimoduleUnitary α βγ) δ fun v => ?_,
    h₁.map_tmul α βγ _ _ fun _ => rfl, hA_q.map_tmul α α _ fun _ => rfl, hq,
    ContinuousLinearMap.id_apply, hBCD.map_tmul β γ βγ δ fun _ => rfl]
  exact ((hp _).trans (congrArg uA_BC (hABC.map_tmul α β _ _ fun _ => rfl))).symm

end Coherence

end FurtherNotions.ConformalNets
