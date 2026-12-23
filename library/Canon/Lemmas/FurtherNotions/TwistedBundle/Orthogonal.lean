import Canon.ClassicalLanglands.Curve.Evaluation
import Canon.ClassicalLanglands.Representation.Character
import Canon.Lemmas.ClassicalLanglands.CurveBridge.EvalTensor
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunDualTwist
import Canon.Lemmas.Comodule.Biproduct

/-!
# Orthogonal bundles from orthogonal representations

A vector bundle `E` is `W`-orthogonal if it has a symmetric form `E ⊗ E → W` that identifies it with
`E^∨ ⊗ W`. If a representation `V` has a symmetric perfect invariant form and `θ ⊗ θ ≅ ω`, the
bundles `V_P ⊗ θ` of families of torsors are `ω`-orthogonal.

## Main definitions

* `FurtherNotions.TwistedBundle.twistedForm`: the form of a map `E → E^∨ ⊗ W`.
* `FurtherNotions.TwistedBundle.hyperbolicPlane`: the standard representation of `SO₂`.

## Main results

* `FurtherNotions.TwistedBundle.tensorSwap_twistedForm`
* `FurtherNotions.TwistedBundle.tensorSwap_dualTwistIso`
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite
open ClassicalLanglands.CurveBridge (IsFrame HasFrames tensorMap_app_tmul dualEvalTwist_app_tmul)

namespace FurtherNotions.TwistedBundle

section Form

open AlgebraicGeometry Scheme.Modules

variable {X : Scheme.{u}}

/-- Maps of modules that agree on frames around every point are equal. -/
theorem hom_ext_of_isFrame {M N : X.Modules} {φ ψ : M ⟶ N}
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (ι : Type) (_ : Fintype ι) (e : ι → Γ(M, U)),
      IsFrame M e ∧ ∀ i, φ.app U (e i) = ψ.app U (e i)) : φ = ψ := by
  refine hom_ext _ _ fun V => ?_
  ext s
  choose U hxU ι hι e he hφ using h
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨N.presheaf, N.isSheaf⟩ (fun x : X => V ⊓ U x) V
    (fun x => homOfLE inf_le_left)
    (fun x hx => Opens.mem_iSup.2 ⟨x, hx, hxU x⟩) _ _ fun x => ?_
  have key : ∀ χ : M ⟶ N, sectionRes N inf_le_left (χ.app V s) =
      χ.app (V ⊓ U x) (sectionRes M inf_le_left s) := fun χ => (app_sectionRes χ _ s).symm
  refine (key φ).trans (Eq.trans ?_ (key ψ).symm)
  let b := (he x).basis (inf_le_right : V ⊓ U x ≤ U x)
  have hb : ∀ χ : M ⟶ N, χ.app (V ⊓ U x) (sectionRes M inf_le_left s) =
      ∑ i, b.repr (sectionRes M inf_le_left s) i •
        sectionRes N inf_le_right (χ.app (U x) (e x i)) := fun χ => by
      conv_lhs => rw [← b.sum_repr (sectionRes M inf_le_left s)]
      refine (map_sum (χ.app (V ⊓ U x)).hom _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
      refine (Hom.app_smul χ _ _).trans (congrArg _ ?_)
      exact (congrArg (χ.app _) ((he x).basis_apply _ i)).trans (app_sectionRes χ _ _)
  rw [hb, hb]
  exact Finset.sum_congr rfl fun i _ => by rw [hφ x i]

/-- The form `E ⊗ E → W` of a map `E → E^∨ ⊗ W`. -/
def twistedForm {E W : X.Modules} (u : E ⟶ Scheme.Modules.tensorObj (dual E) W) :
    Scheme.Modules.tensorObj E E ⟶ W :=
  tensorMap (𝟙 E) u ≫ dualEvalTwist E W

/-- The value of the form of a map at a product of sections, from the value of the map. -/
theorem twistedForm_tmul {E W : X.Modules} (u : E ⟶ Scheme.Modules.tensorObj (dual E) W)
    {U : X.Opens} (s t : Γ(E, U)) {ι : Type} [Fintype ι] {c : ι → Γ(X, U)}
    {φ : ι → functionals E U} {w : Γ(W, U)}
    (h : u.app U t = ∑ i, c i • tmul (M := dual E) (show Γ(dual E, U) from φ i) w) :
    (twistedForm u).app U (tmul s t) = (∑ i, c i * (φ i).1 ⟨U, le_rfl⟩ s) • w := by
  refine (congrArg ((dualEvalTwist E W).app U) (tensorMap_app_tmul _ _ s t)).trans ?_
  refine (congrArg (fun z => (dualEvalTwist E W).app U (tmul s z)) h).trans ?_
  have hsum : tmul s (∑ i, c i • tmul (M := dual E) (show Γ(dual E, U) from φ i) w) =
      ∑ i, c i • tmul s (tmul (M := dual E) (show Γ(dual E, U) from φ i) w) := by
    refine (map_sum (tmulLinear E _ U |>.comp (TensorProduct.mk Γ(X, U) _ _ s)) _ _).trans ?_
    exact Finset.sum_congr rfl fun i _ => tmul_smul_right _ _ _
  rw [Finset.sum_smul]
  refine (congrArg _ hsum).trans ((map_sum ((dualEvalTwist E W).app U).hom _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_))
  refine (Hom.app_smul _ _ _).trans ?_
  exact (congrArg (c i • ·) (dualEvalTwist_app_tmul E W s _ w)).trans (smul_smul _ _ _)

/-- `(M ⊗ L)^∨ ⊗ W → M^∨ ⊗ L` on a product whose second factor corresponds to `l ⊗ l`. -/
theorem dualTwistHom_tmul {M L W : X.Modules} (hM : HasFrames M) (hL : HasFrames L)
    (ε : W ⟶ Scheme.Modules.tensorObj L L) {U : X.Opens}
    (φ : functionals (Scheme.Modules.tensorObj M L) U) {w : Γ(W, U)} {l : Γ(L, U)}
    (hw : ε.app U w = tmul l l) :
    (dualTwistHom hM hL ε).app U
        (tmul (M := dual (Scheme.Modules.tensorObj M L)) (show Γ(dual _, U) from φ) w) =
      tmul (M := dual M) (show Γ(dual M, U) from contractFunctional φ l) l := by
  let A := tensorAssocOfFrames (hM.tensorObj hL).dual hL hL
  refine (congrArg (fun z => (A.inv ≫ tensorMap (contractHom M L) (𝟙 L)).app U z)
    ((tensorMap_app_tmul _ ε _ w).trans (congrArg _ hw))).trans ?_
  have hA := congrArg (A.inv.app U) (tensorAssocOfFrames_tmul (hM.tensorObj hL).dual hL hL
    (show Γ(dual _, U) from φ) l l)
  refine (congrArg ((tensorMap (contractHom M L) (𝟙 L)).app U)
    (hA.symm.trans congr(($A.hom_inv_id).app U _))).trans ?_
  exact (tensorMap_app_tmul _ _ _ _).trans (congrArg (tmul · _) (contractHom_tmul _ _))

/-- A functional in terms of the dual frame. -/
theorem eq_sum_dualFrame {M : X.Modules} {ι : Type} [Fintype ι] {U : X.Opens} {e : ι → Γ(M, U)}
    (he : IsFrame M e) (φ : functionals M U) :
    (show Γ(dual M, U) from φ) =
      ∑ i, φ.1 ⟨U, le_rfl⟩ (e i) • (show Γ(dual M, U) from he.dualFrame i) := by
  classical
  suffices h : φ = ∑ i, φ.1 ⟨U, le_rfl⟩ (e i) • he.dualFrame i from h
  refine Subtype.ext <| funext fun V => (he.basis V.2).ext fun j => ?_
  rw [he.basis_apply]
  simp only [AddSubgroup.val_finsetSum, Finset.sum_apply, LinearMap.coe_sum,
    functionals_smul_apply]
  rw [Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)]
  · rw [IsFrame.dualFrame_apply, if_pos rfl, mul_one]
    exact (φ.2 U V.1 le_rfl V.2 (e j)).symm
  · rw [IsFrame.dualFrame_apply, if_neg (Ne.symm hi), mul_zero]

/-- The dual frame of a frame of products, with the second factor put in, is the dual frame. -/
theorem contractFunctional_dualFrame {M L : X.Modules} {n : ℕ} {U : X.Opens}
    {e : Fin n → Γ(M, U)} (he : IsFrame M e) {l : Fin 1 → Γ(L, U)} (hl : IsFrame L l) (i : Fin n) :
    contractFunctional ((he.tmul hl).dualFrame (i, 0)) (l 0) = he.dualFrame i := by
  refine Subtype.ext <| funext fun V => (he.basis V.2).ext fun j => ?_
  rw [he.basis_apply]
  refine Eq.trans ?_ (he.dualFrame_apply i j V).symm
  refine (congrArg (((he.tmul hl).dualFrame (i, 0)).1 V) (res_tmul V.2 (e j) (l 0)).symm).trans ?_
  refine ((he.tmul hl).dualFrame_apply (i, 0) (j, 0) V).trans ?_
  simp

/-- A symmetric isomorphism `D : M ≅ M^∨` and `W ≅ L ⊗ L` give a symmetric form on `M ⊗ L`. -/
theorem tensorSwap_twistedForm {M L W : X.Modules} (hM : HasFrames M) (hL : HasFrames L)
    (hL₁ : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (e : Fin 1 → Γ(L, U)), IsFrame L e)
    (ε : W ≅ Scheme.Modules.tensorObj L L) (D : M ≅ dual M)
    (hD : ∀ (U : X.Opens) (m m' : Γ(M, U)),
      (show functionals M U from D.hom.app U m).1 ⟨U, le_rfl⟩ m' =
        (show functionals M U from D.hom.app U m').1 ⟨U, le_rfl⟩ m)
    (u : Scheme.Modules.tensorObj (dual (Scheme.Modules.tensorObj M L)) W ≅
      Scheme.Modules.tensorObj M L)
    (hu : u.hom = dualTwistHom hM hL ε.hom ≫ tensorMap D.inv (𝟙 L)) :
    (tensorSwap _ _).hom ≫ twistedForm u.inv = twistedForm u.inv := by
  classical
  refine hom_ext_of_isFrame fun x => ?_
  obtain ⟨U₁, h₁, n, e, he⟩ := hM x
  obtain ⟨U₂, h₂, l, hl⟩ := hL₁ x
  replace he := he.restrict (inf_le_left : U₁ ⊓ U₂ ≤ U₁)
  replace hl := hl.restrict (inf_le_right : U₁ ⊓ U₂ ≤ U₂)
  set U := U₁ ⊓ U₂
  generalize (fun i => sectionRes M inf_le_left (e i) : Fin n → Γ(M, U)) = e at he
  generalize (fun i => sectionRes L inf_le_right (l i) : Fin 1 → Γ(L, U)) = l at hl
  have hf := he.tmul hl
  refine ⟨U, ⟨h₁, h₂⟩, _, inferInstance, _, hf.tmul hf, fun p => ?_⟩
  let w : Γ(W, U) := ε.inv.app U (tmul (l 0) (l 0))
  have hw : ε.hom.app U w = tmul (l 0) (l 0) := congr(($ε.inv_hom_id).app U _)
  let c : Fin n → Fin n → Γ(X, U) := fun j i =>
    (show functionals M U from D.hom.app U (e j)).1 ⟨U, le_rfl⟩ (e i)
  let t : Fin n → Γ(Scheme.Modules.tensorObj (dual (Scheme.Modules.tensorObj M L)) W, U) :=
    fun i => tmul (M := dual (Scheme.Modules.tensorObj M L)) (hf.dualFrame (i, 0)) w
  have ht : ∀ j, (dualTwistHom hM hL ε.hom).app U (∑ i, c j i • t i) =
      tmul (D.hom.app U (e j)) (l 0) := fun j => by
    refine (map_sum ((dualTwistHom hM hL ε.hom).app U).hom _ _).trans ?_
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((map_sum (tmulLinear (dual M) L U |>.comp ((TensorProduct.mk Γ(X, U) _ _).flip (l 0)))
        (fun i => c j i • (show Γ(dual M, U) from he.dualFrame i)) Finset.univ).symm.trans
          (congrArg (tmul (M := dual M) · (l 0)) (eq_sum_dualFrame he (D.hom.app U (e j))).symm))
    refine (Hom.app_smul _ _ _).trans ((congrArg (c j i • ·)
      (dualTwistHom_tmul hM hL ε.hom (hf.dualFrame (i, 0)) hw)).trans ?_)
    rw [contractFunctional_dualFrame he hl i]
    exact (smul_tmul_left _ _ _).symm
  have key : ∀ j, u.inv.app U (tmul (e j) (l 0)) = ∑ i, c j i • t i := fun j => by
    refine (congrArg (u.inv.app U) ?_).trans congr(($u.hom_inv_id).app U (∑ i, c j i • t i))
    refine (congr(($hu).app U (∑ i, c j i • t i)).trans
      ((congrArg ((tensorMap D.inv (𝟙 L)).app U) (ht j)).trans ?_)).symm
    exact (tensorMap_app_tmul _ _ _ _).trans (congrArg (tmul · _) congr(($D.hom_inv_id).app U _))
  have hv : ∀ i j, (twistedForm u.inv).app U (tmul (tmul (e i) (l 0)) (tmul (e j) (l 0))) =
      c j i • w := fun i j => by
    refine (twistedForm_tmul u.inv _ _ (key j)).trans (congrArg (· • w) ?_)
    have hd : ∀ i', (hf.dualFrame (i', 0)).1 ⟨U, le_rfl⟩ (tmul (e i) (l 0)) =
        if i = i' then 1 else 0 := fun i' => by
      refine (congrArg _ (sectionRes_self _ _).symm).trans
        ((hf.dualFrame_apply (i', 0) (i, 0) ⟨U, le_rfl⟩).trans ?_)
      simp
    simp [hd]
  obtain ⟨⟨i, a⟩, ⟨j, b⟩⟩ := p
  obtain rfl := Subsingleton.elim a 0
  obtain rfl := Subsingleton.elim b 0
  refine (congrArg ((twistedForm u.inv).app U) (tensorSwapHom_tmul _ _)).trans ?_
  exact (hv j i).trans ((congrArg (· • w) (hD U (e i) (e j))).trans (hv i j).symm)

end Form

open AlgebraicGeometry ClassicalLanglands MonoidalCategory CartesianMonoidalCategory

variable {k : Type u} [Field k]

/-- With coefficients a symmetric form is symmetric. -/
theorem pairTensor_symm {V : Type*} [AddCommGroup V] [Module k V] {B : V →ₗ[k] V →ₗ[k] k}
    (hs : ∀ v w, B v w = B w v) (A : Type*) [CommRing A] [Algebra k A]
    (x y : TensorProduct k A V) :
    SquareRoot.pairTensor B A x y = SquareRoot.pairTensor B A y x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | tmul b w => simp only [SquareRoot.pairTensor_tmul, hs v w, mul_comm a b]

/-- The map from an associated bundle to its dual that is given by a symmetric form is symmetric. -/
theorem toDual_symm {H : Type u} [CommRing H] [Bialgebra k H] {Y T : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) (π : T ⟶ Y)
    (α : Limits.pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ T)
    (hα : α ≫ π = Limits.pullback.fst _ _ ≫ π)
    (hfix : ∀ (U : Y.Opens) (a : totalSections f π U), projMap (H := H) f π U a =
      actMap f π α hα U a → ∃! r : Γ(Y, U), SquareRoot.toTotal f π U r = a)
    {V : FDComod.{u, u} k H} (B : V →ₗ[k] V →ₗ[k] k)
    (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V H (V.coact v'))
      (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
    (hs : ∀ v w, B v w = B w v) {U : Y.Opens} (s t : equivariantSections f π α hα V U) :
    (show Scheme.Modules.functionals (associatedBundle f π α hα V) U from
        (SquareRoot.toDual f π α hα hfix B hB).app U s).1 ⟨U, le_rfl⟩ t =
      (show Scheme.Modules.functionals (associatedBundle f π α hα V) U from
        (SquareRoot.toDual f π α hα hfix B hB).app U t).1 ⟨U, le_rfl⟩ s := by
  have hid : ∀ x : equivariantSections f π α hα V U, equivariantRes f π α hα V le_rfl x = x :=
    fun x => ConcreteCategory.congr_hom ((equivariantPresheaf f π α hα V).map_id (op U)) x
  show SquareRoot.sectionPairing f π α hα B hB hfix U (equivariantRes f π α hα V le_rfl s) t =
    SquareRoot.sectionPairing f π α hα B hB hfix U (equivariantRes f π α hα V le_rfl t) s
  rw [hid, hid]
  refine SquareRoot.app_injective f π α hα hfix U ?_
  rw [SquareRoot.app_sectionPairing, SquareRoot.app_sectionPairing, pairTensor_symm hs]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {C : Over (Spec (CommRingCat.of k))}
  {V : FDComod.{u, u} k H} (B : V →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V H (V.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
  {θ ω : C.left.Modules} (eθ : Scheme.Modules.tensorObj θ θ ≅ ω)
  (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ) (hperf : Function.Bijective B)
  (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))

/-- **Orthogonal bundles.** For a symmetric perfect invariant form on `V` and `θ ⊗ θ ≅ ω`, the form
on `V_P ⊗ θ` with values in `ω` that is given by `V_P ⊗ θ ≅ (V_P ⊗ θ)^∨ ⊗ ω` is symmetric. -/
theorem tensorSwap_dualTwistIso (hs : ∀ v w, B v w = B w v) :
    (Scheme.Modules.tensorSwap _ _).hom ≫
        twistedForm (Bun.dualTwistIso B hB eθ hθ hperf P).inv =
      twistedForm (Bun.dualTwistIso B hB eθ hθ hperf P).inv := by
  have h₁ : IsIso (Bun.fromCurveSqrt eθ P) :=
    IsIso.comp_isIso' inferInstance (hθ.isVectorBundle.isIso_tensorPullback _ hθ.isVectorBundle)
  have h₂ : IsIso (Bun.toDualMap B hB P) := Bun.isIso_toDualMap B hB hperf P
  refine tensorSwap_twistedForm
    (CurveBridge.exists_frame_of_isVectorBundle (Bun.isVectorBundle_associatedBundle P V))
    (CurveBridge.exists_frame_of_isVectorBundle (hθ.isVectorBundle.pullback _))
    (fun x => ?_) (asIso (Bun.fromCurveSqrt eθ P)) (asIso (Bun.toDualMap B hB P))
    (fun U m m' => ?_) _ ?_
  · have := hθ.isVectorBundle.isQuasicoherent
    obtain ⟨_, hx, _, he⟩ :=
      CurveBridge.exists_frame_fin hθ (Limits.pullback.fst C.hom P.base.hom x)
    exact ⟨_, hx, _, Scheme.Modules.isFrame_pullbackSec _ he⟩
  · exact toDual_symm (C ⊗ P.base).hom P.torsor.proj.left P.torsor.schemeAct
      P.torsor.schemeAct_proj (Bun.isTorsorAction P).existsUnique_toTotal B hB hs m m'
  · exact Bun.dualTwistIso_hom B hB eθ hθ hperf P _ rfl

/-! ### The hyperbolic plane -/

/-- The hyperbolic form on the sum of two lines. -/
def hyperbolicForm (k : Type u) [Field k] : k × k →ₗ[k] k × k →ₗ[k] k :=
  LinearMap.mk₂ k (fun v w => v.1 * w.2 + v.2 * w.1)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- The hyperbolic plane, on which the multiplicative group acts with the weights `1` and `-1`: the
standard representation of `SO₂`. -/
abbrev hyperbolicPlane (k : Type u) [Field k] : FDComod k (AddMonoidAlgebra k ℤ) :=
  FDComod.prod (FDComod.character k (1 : ℤ)) (FDComod.character k (-1 : ℤ))

theorem hyperbolicForm_apply (v w : k × k) :
    hyperbolicForm k v w = v.1 * w.2 + v.2 * w.1 :=
  rfl

theorem hyperbolicForm_symm (v w : k × k) : hyperbolicForm k v w = hyperbolicForm k w v := by
  rw [hyperbolicForm_apply, hyperbolicForm_apply]
  ring

theorem bijective_hyperbolicForm (k : Type u) [Field k] : Function.Bijective (hyperbolicForm k) :=
  ⟨fun v w h => Prod.ext
      (by simpa [hyperbolicForm_apply] using LinearMap.congr_fun h ((0, 1) : k × k))
      (by simpa [hyperbolicForm_apply] using LinearMap.congr_fun h ((1, 0) : k × k)),
    fun φ => ⟨(φ (0, 1), φ (1, 0)), LinearMap.prod_ext
      (LinearMap.ext_ring (by simp [hyperbolicForm_apply]))
      (LinearMap.ext_ring (by simp [hyperbolicForm_apply]))⟩⟩

theorem coact_hyperbolicPlane (v : k × k) : (hyperbolicPlane k).coact v =
    TensorProduct.tmul k ((v.1, 0) : k × k) (AddMonoidAlgebra.single (1 : ℤ) (1 : k)) +
      TensorProduct.tmul k ((0, v.2) : k × k) (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) :=
  rfl

/-- The hyperbolic form is invariant. -/
theorem pairTensor_hyperbolicForm (v w : k × k) :
    SquareRoot.pairTensor (hyperbolicForm k) (AddMonoidAlgebra k ℤ)
        (TensorProduct.comm k (k × k) _ ((hyperbolicPlane k).coact v))
        (TensorProduct.comm k (k × k) _ ((hyperbolicPlane k).coact w)) =
      algebraMap k (AddMonoidAlgebra k ℤ) (hyperbolicForm k v w) := by
  rw [coact_hyperbolicPlane, coact_hyperbolicPlane, hyperbolicForm_apply]
  simp only [map_add, TensorProduct.comm_tmul, LinearMap.add_apply, SquareRoot.pairTensor_tmul,
    hyperbolicForm_apply, AddMonoidAlgebra.single_mul_single]
  simpa using add_comm _ _

/-- The multiplicative group acts on the hyperbolic plane with determinant one. -/
theorem det_coeff_hyperbolicPlane :
    (Matrix.of (FDComod.coeff (hyperbolicPlane k) (Module.Basis.finTwoProd k))).det = 1 := by
  have h (i j : Fin 2) : FDComod.coeff (hyperbolicPlane k) (Module.Basis.finTwoProd k) i j =
      (Module.Basis.finTwoProd k).repr ((Module.Basis.finTwoProd k j).1, 0) i •
          AddMonoidAlgebra.single (1 : ℤ) (1 : k) +
        (Module.Basis.finTwoProd k).repr (0, (Module.Basis.finTwoProd k j).2) i •
          AddMonoidAlgebra.single (-1 : ℤ) (1 : k) := by
    refine (congrArg (FDComod.coordTensor _ _ i) (coact_hyperbolicPlane _)).trans ?_
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (FDComod.coordTensor_tmul _ _ _ _)
      (FDComod.coordTensor_tmul _ _ _ _))
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, h, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
    zero_smul, add_zero, zero_add, AddMonoidAlgebra.single_mul_single, mul_one, sub_zero, mul_zero]
  exact (congrArg (AddMonoidAlgebra.single · (1 : k)) (add_neg_cancel (1 : ℤ))).trans rfl

end FurtherNotions.TwistedBundle

end
