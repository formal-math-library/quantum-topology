import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SheafTensorOnSheaves
import Canon.Lemmas.LanglandsSatake.FibreDescent
import Canon.Lemmas.LanglandsSatake.Kunneth.BoxPairing
import Canon.Lemmas.LanglandsSatake.Kunneth.ChartValue
import Canon.Lemmas.LanglandsSatake.Kunneth.SurjectiveTensor
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.RingTheory.Flat.Basic

/-!
# The Künneth map at a module extended from a chart

On products `P` of `X` and `Q` of `Y` with `Z` let `F = f × 1` and let
`θ : F^* (N ⊠ C) ⟶ f^* N ⊠ C` send `1 ⊗ (n ⊠ t)` to `(1 ⊗ n) ⊠ t`. Its mate sends
`h ⊠ t` to the homomorphism whose value on a product chart is `h(1) ⊠ t`, so for a module extended
from a chart it is invertible: over a field the kernels of the derivations along the fibres
commute with tensor products.

## Main results

* `LanglandsSatake.boxMate`
* `LanglandsSatake.chartValue_mate_pairing`
* `LanglandsSatake.isIso_mate_app_chartExtended`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.SixOperations
  ClassicalLanglands.SixOperations.SheafRightQuotient
open scoped TensorProduct

namespace LanglandsSatake

section Algebra

variable {k : Type u} [Field k] {M C G : Type u} [AddCommGroup M] [Module k M] [AddCommGroup C]
  [Module k C] [AddCommGroup G] [Module k G] {S S' : Type u} [Ring S] [Ring S'] [Module S M]
  [SMulCommClass k S M] {d : ℕ} {a : Fin d → S} {a' : Fin d → S'} {N : Type u} [AddCommGroup N]
  [Module S' N] {H : Type u}

/-- Over a field, a map out of `G ⊗ C` is bijective if it is, after an injection into an image of
`M ⊗ C` with image killed by the `a'`, the tensor of an injection of `G` onto the part of `M`
killed by the `a`. -/
theorem bijective_of_killed_tensor (χ : G →ₗ[k] M) (hχ : Function.Injective χ)
    (hker : ∀ g, KilledBelow a d (χ g)) (hrange : ∀ m, KilledBelow a d m → ∃ g, χ g = m)
    (Φ : M ⊗[k] C → N) (hΦ : Function.Bijective Φ) (hadd : ∀ x y, Φ (x + y) = Φ x + Φ y)
    (hsmul : ∀ l m t, Φ ((a l • m) ⊗ₜ t) = a' l • Φ (m ⊗ₜ t))
    (β : H → N) (hβ : Function.Injective β) (hβk : ∀ s, KilledBelow a' d (β s))
    (μ : G ⊗[k] C → H) (key : ∀ z, β (μ z) = Φ (χ.rTensor C z)) : Function.Bijective μ := by
  refine ⟨fun z z' h => Module.Flat.rTensor_preserves_injective_linearMap χ hχ
    (hΦ.1 ((key z).symm.trans ((congrArg β h).trans (key z')))), fun s => ?_⟩
  let ψ : M ⊗[k] C →+ N := AddMonoidHom.mk' Φ hadd
  obtain ⟨x, hx⟩ := hΦ.2 (β s)
  have hs : ∀ l y, ψ (a l • y) = a' l • ψ y := fun l y => by
    induction y using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add y y' hy hy' => rw [smul_add, map_add, map_add, hy, hy', smul_add]
    | tmul m t => exact hsmul l m t
  have hk : KilledBelow a d x := fun l hl => hΦ.1
    ((hs l x).trans ((congrArg (a' l • ·) hx).trans ((hβk s l hl).trans (map_zero ψ).symm)))
  let K : Submodule k M :=
    { carrier := {m | KilledBelow a d m}
      add_mem' := fun hm hm' l hl => by rw [smul_add, hm l hl, hm' l hl, add_zero]
      zero_mem' := fun l _ => smul_zero _
      smul_mem' := fun r m hm l hl => by rw [← smul_comm r, hm l hl, smul_zero] }
  obtain ⟨y, rfl⟩ := (killedBelow_tensorProduct_iff (a := a) K (fun _ => Iff.rfl) x).1 hk
  let χK : G →ₗ[k] K := χ.codRestrict K hker
  have hK : Function.Surjective χK := fun m =>
    (hrange m.1 m.2).imp fun g hg => Subtype.ext hg
  obtain ⟨z, rfl⟩ := LinearMap.rTensor_surjective C hK y
  refine ⟨z, hβ ((key z).trans (Eq.trans ?_ hx))⟩
  exact congrArg Φ (LinearMap.rTensor_comp_apply _ K.subtype χK z)

end Algebra

section Mate

variable {C₁ C₂ D₁ D₂ : Type*} [Category C₁] [Category C₂] [Category D₁] [Category D₂]
  {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁} {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
  {G : C₁ ⥤ C₂} {H : D₁ ⥤ D₂} (θ : G ⋙ L₂ ⟶ L₁ ⋙ H)

/-- The mate at an object, with the counit inside the image. -/
theorem mateEquiv_app_eq (M : D₁) :
    (mateEquiv adj₁ adj₂ (TwoSquare.mk _ _ _ _ θ)).natTrans.app M =
      adj₂.unit.app (G.obj (R₁.obj M)) ≫
        R₂.map (θ.app (R₁.obj M) ≫ H.map (adj₁.counit.app M)) := by
  simp [mateEquiv]

end Mate

attribute [local instance] sectionsAlgebra sectionsScalars

variable {k : Type u} [Field k] [CharZero k] {X Y Z P Q : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- The counit sends `1 ⊗ φ` to the value of `φ` at `1`. -/
theorem counit_app_transferUnitOn (f : X ⟶ Y)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {W : X.left.Opens} {V : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ V) (φ : (transferBimodule f).homSections M.val V) :
    ((transferBimodule f).sheafTensorAdjunction.counit.app M).val.app (op W)
        (transferUnitOn f ((transferBimodule f).sheafHom.obj M) h φ) =
      φ.1 ⟨W, h⟩ (pullbackOperator f W) :=
  congrArg (fun g : (transferBimodule f).sheafHom.obj M ⟶ (transferBimodule f).sheafHom.obj M =>
    (show (transferBimodule f).homSections M.val V from g.val.app (op V) φ).1 ⟨W, h⟩
      (pullbackOperator f W))
    ((transferBimodule f).sheafTensorAdjunction.right_triangle_components M)

variable [Smooth Z.hom] {f : X ⟶ Y} {p : P ⟶ X} {q : P ⟶ Z}
  (H : IsPullback p.left q.left X.hom Z.hom) {pY : Q ⟶ Y} {qY : Q ⟶ Z}
  (HY : IsPullback pY.left qY.left Y.hom Z.hom) {F : P ⟶ Q} (hp : F ≫ pY = p ≫ f)
  (hq : F ≫ qY = q) {C : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {a : SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {b : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf P)}
  (φY : ∀ N, DModulePairing pY qY N C (a.obj N))
  (φX : ∀ M, DModulePairing p q M C (b.obj M))
  (hnat : ∀ {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : M ⟶ M')
    (U : X.left.Opens) (V : Z.left.Opens) (m : DSections M U) (t : DSections C V),
    (b.map g).val.app (op _) ((φX M).app U V m t) = (φX M').app U V (g.val.app (op U) m) t)
  (θ : a ⋙ (transferBimodule F).sheafTensorOnSheaves ⟶
    (transferBimodule f).sheafTensorOnSheaves ⋙ b)
  (hθ : ∀ N, IsPairingPullback (a := f) (b := 𝟙 Z) F (φY N)
    (φX (transferPullback f N)) (fun _ => transferUnitOn f N le_rfl)
    (fun _ => AddMonoidHom.id _) (θ.app N))
  {d n : ℕ} (c : FibreChart f d) {W : Z.left.Opens} (hW : IsAffineOpen W)
  (e : CoordinateSystem k Γ(Z.left, W) (Fin n))

omit [CharZero k] in
/-- The part of the product chart above `V × W` is the product of that of the chart above `V`
with `W`. -/
theorem prodFibreChart_source_inf_preimage (V : Y.left.Opens) :
    (prodFibreChart H HY hp hq c hW e).source ⊓ F.left ⁻¹ᵁ prodOpen pY qY V W =
      prodOpen p q (c.source ⊓ f.left ⁻¹ᵁ V) W := by
  have h₁ : F.left ≫ pY.left =
      p.left ≫ f.left := by
    rw [← Over.comp_left, hp, Over.comp_left]
  have h₂ : F.left ≫ qY.left =
      q.left := by
    rw [← Over.comp_left, hq]
  change prodOpen p q c.source W ⊓ F.left ⁻¹ᵁ prodOpen pY qY V W = _
  rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h₁, h₂,
    Scheme.Hom.comp_preimage]
  simp only [prodOpen, Scheme.Hom.preimage_inf]
  ext x
  simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff]
  tauto

/-- The mate of `θ` at a module, as a map from the box of its direct image. -/
def boxMate (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    a.obj ((transferBimodule f).sheafHom.obj M) ⟶ (transferBimodule F).sheafHom.obj (b.obj M) :=
  (mateEquiv (transferBimodule f).sheafTensorAdjunction (transferBimodule F).sheafTensorAdjunction
    (TwoSquare.mk _ _ _ _ θ)).natTrans.app M

omit [CharZero k] in
include hnat hθ in
/-- **The value of the mate.** -/
theorem chartValue_mate_pairing (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (V : Y.left.Opens) (h : DSections ((transferBimodule f).sheafHom.obj M) V)
    (t : DSections C W) :
    chartValue (prodFibreChart H HY hp hq c hW e) (b.obj M) (prodOpen pY qY V W)
        ((boxMate θ M).val.app (op _)
            ((φY ((transferBimodule f).sheafHom.obj M)).app V W h t)) =
      resHom (b.obj M) (prodFibreChart_source_inf_preimage H HY hp hq c hW e V).le
        ((φX M).app (c.source ⊓ f.left ⁻¹ᵁ V) W (chartValue c M V h) t) := by
  let G : SheafOfModules.{u} (differentialOperatorSheaf Y) := (transferBimodule f).sheafHom.obj M
  let adj := (transferBimodule f).sheafTensorAdjunction
  let adj' := (transferBimodule F).sheafTensorAdjunction
  have hmate : boxMate θ M = adj'.unit.app (a.obj G) ≫
        (transferBimodule F).sheafHom.map (θ.app G ≫ b.map (adj.counit.app M)) := by
    exact mateEquiv_app_eq adj adj' θ M
  let T := (prodFibreChart H HY hp hq c hW e).source ⊓ F.left ⁻¹ᵁ prodOpen pY qY V W
  have hT : T ≤ prodOpen p q (f.left ⁻¹ᵁ V) W :=
    (prodFibreChart_source_inf_preimage H HY hp hq c hW e V).le.trans
      (inf_le_inf_right _ (p.left.preimage_mono inf_le_right))
  rw [hmate]
  change (b.map (adj.counit.app M)).val.app (op T) ((θ.app G).val.app (op T)
    (transferUnitOn F (a.obj G) inf_le_right ((φY G).app V W h t))) = _
  rw [hθ G T V W h t inf_le_right hT]
  refine (PresheafOfModules.naturality_apply (b.map (adj.counit.app M)).val (homOfLE hT).op _).trans
    ((congrArg (resHom (b.obj M) hT) ((hnat (adj.counit.app M) _ W _ t).trans
      (congrArg (fun z => (φX M).app (f.left ⁻¹ᵁ V) W z t)
        (counit_app_transferUnitOn f M le_rfl h)))).trans ?_)
  let h' : (transferBimodule f).homSections M.val V := h
  have e₁ : chartValue c M V h = resHom M inf_le_right
      (h'.1 ⟨f.left ⁻¹ᵁ V, le_rfl⟩ (pullbackOperator f _)) := by
    refine Eq.trans ?_ (h'.2 ⟨f.left ⁻¹ᵁ V, le_rfl⟩ ⟨c.source ⊓ f.left ⁻¹ᵁ V, inf_le_right⟩
      (homOfLE inf_le_right) (pullbackOperator f _))
    exact congrArg (h'.1 ⟨c.source ⊓ f.left ⁻¹ᵁ V, _⟩) (OperatorSetting.operators_ext fun _ _ => rfl)
  rw [e₁]
  refine Eq.trans ?_ ((congrArg (resHom (b.obj M) (prodFibreChart_source_inf_preimage H HY hp hq c hW e V).le)
    ((φX M).app_restrict (inf_le_right : c.source ⊓ f.left ⁻¹ᵁ V ≤ f.left ⁻¹ᵁ V) le_rfl
      (h'.1 ⟨f.left ⁻¹ᵁ V, le_rfl⟩ (pullbackOperator f _)) t)).symm.trans
    (congrArg (fun t' => resHom (b.obj M) _ ((φX M).app _ W _ t')) (resHom_self C le_rfl t)))
  exact (resHom_resHom (b.obj M) _ _ _).symm

omit [CharZero k] [Smooth Z.hom] in
/-- The action of the constants commutes with every operator. -/
theorem smulCommClass_sectionsScalars (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (U : X.left.Opens) :
    SMulCommClass k ((differentialOperatorSheaf X).obj.obj (op U)) (M.val.obj (op U)) :=
  ⟨fun r P m => (smul_smul (constantOperator X (op U) r) P m).trans
    ((congrArg (· • m) (constantOperator_comm (op U) r P)).trans (mul_smul _ _ m))⟩

omit [CharZero k] [Smooth Z.hom] in
/-- The value on a chart is linear over the constants. -/
theorem chartValue_scalar (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (V : Y.left.Opens) (r : k) (φ : DSections ((transferBimodule f).sheafHom.obj M) V) :
    chartValue c M V (r • φ) = r • chartValue c M V φ := by
  rw [← functionSMul_algebraMap ((transferBimodule f).sheafHom.obj M) r φ,
    ← functionSMul_algebraMap M r (chartValue c M V φ)]
  refine (chartValue_smul c M (algebraMap k Γ(Y.left, V) r) φ).trans ?_
  exact congrArg (fun z => functionSMul M z (chartValue c M V φ)) ((pullbackSections f _).commutes r)

variable [IsSeparated X.hom] [IsSeparated Y.hom] [IsSeparated Z.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] [IsSeparated Y.hom] [IsSeparated Z.hom] in
include H HY hp hq hW e in
/-- Above a product with `W` the box of a module extended from a chart is extended from the
product chart. -/
theorem bijective_unit_prodFibreChart
    [IsIso ((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M)]
    (hqX : isQuasicoherentDModule P (b.obj M))
    (hbX : ∀ U V, IsAffineOpen U → IsAffineOpen V → Function.Bijective (pairingTensor (φX M) U V))
    (V : Y.left.Opens) (W' : P.left.Opens)
    (hW' : W' ≤ F.left ⁻¹ᵁ prodOpen pY qY V W) :
    Function.Bijective (((extendFromOpenUnit (prodFibreChart H HY hp hq c hW e).source
      (differentialOperatorSheaf P)).app (b.obj M)).val.app (op W')) := by
  have := isIso_extendFromOpenUnit_preimage_fst (φX M) H hqX hbX c.isAffineOpen_source
  let c' := prodFibreChart H HY hp hq c hW e
  have hle : p.left ⁻¹ᵁ c.source ⊓ W' ≤ c'.source ⊓ W' :=
    le_inf (le_inf inf_le_left (inf_le_right.trans (hW'.trans fun x hx => by
      have hx' : (F ≫ qY).left x ∈ W := hx.2
      rwa [hq] at hx'))) inf_le_right
  have hge : c'.source ⊓ W' ≤ p.left ⁻¹ᵁ c.source ⊓ W' :=
    inf_le_inf_right _ inf_le_left
  have h₁ := ConcreteCategory.bijective_of_isIso ((sectionsAt W').map ((extendFromOpenUnit
    (p.left ⁻¹ᵁ c.source) _).app (b.obj M)))
  have h₂ : Function.Bijective (resHom (b.obj M) hge) :=
    Function.bijective_iff_has_inverse.2 ⟨resHom (b.obj M) hle,
      fun z => (resHom_resHom _ _ _ z).trans (resHom_self _ _ z),
      fun z => (resHom_resHom _ _ _ z).trans (resHom_self _ _ z)⟩
  have e₃ : ⇑(resHom (b.obj M) (inf_le_right : c'.source ⊓ W' ≤ W')) =
      resHom (b.obj M) hge ∘ resHom (b.obj M) inf_le_right :=
    funext fun z => (resHom_resHom (b.obj M) hge inf_le_right z).symm
  exact (show Function.Bijective (resHom (b.obj M) (inf_le_right : c'.source ⊓ W' ≤ W')) from
    e₃ ▸ h₂.comp h₁)

omit [IsSeparated Z.hom] in
include hnat hθ H HY hp hq c hW e in
/-- **The mate is bijective over a product of affine opens.** -/
theorem bijective_mate_app_prodOpen
    [IsIso ((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M)] (hqX : isQuasicoherentDModule P (b.obj M))
    (hbX : ∀ U V, IsAffineOpen U → IsAffineOpen V → Function.Bijective (pairingTensor (φX M) U V))
    {V : Y.left.Opens} (hV : IsAffineOpen V)
    (hbY : Function.Bijective (pairingTensor (φY ((transferBimodule f).sheafHom.obj M)) V W)) :
    Function.Bijective ((boxMate θ M).val.app (op (prodOpen pY qY V W))) := by
  let c' := prodFibreChart H HY hp hq c hW e
  let Q := prodOpen pY qY V W
  let G : SheafOfModules.{u} (differentialOperatorSheaf Y) := (transferBimodule f).sheafHom.obj M
  let U := c.source ⊓ f.left ⁻¹ᵁ V
  have hU : IsAffineOpen U := isAffineOpen_source_inf_preimage c hV
  have he := prodFibreChart_source_inf_preimage H HY hp hq c hW e V
  have hc := bijective_unit_prodFibreChart H HY hp hq φX c hW e hqX hbX V
  let μ := ((boxMate θ M).val.app (op Q)).hom
  let αY := pairingTensor (φY G) V W
  let Φ := pairingTensor (φX M) U W
  let χ : DSections G V →ₗ[k] M.val.obj (op U) :=
    { toFun := chartValue c M V
      map_add' := map_add _
      map_smul' := chartValue_scalar c M V }
  have hM : ∀ W' : X.left.Opens, W' ≤ f.left ⁻¹ᵁ V → Function.Bijective
      (((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M).val.app (op W')) :=
    fun W' _ => ConcreteCategory.bijective_of_isIso
      ((sectionsAt W').map ((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M))
  have hχ : Function.Injective χ := injective_chartValue c M hM
  have key : ∀ z, chartValue c' (b.obj M) Q (μ (αY z)) =
      resHom (b.obj M) he.le (Φ (χ.rTensor _ z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul h t => exact chartValue_mate_pairing H HY hp hq φY φX hnat θ hθ c hW e M V h t
  have := smulCommClass_sectionsScalars M U
  let β := fun s => resHom (b.obj M) he.ge (chartValue c' (b.obj M) Q s)
  have hβ : Function.Injective β := fun x y hxy => injective_chartValue c' (b.obj M) hc (by
    have := congrArg (resHom (b.obj M) he.le) hxy
    rwa [resHom_resHom, resHom_resHom, resHom_self, resHom_self] at this)
  let aU : Fin d → (differentialOperatorSheaf X).obj.obj (op U) :=
    resElts (differentialOperatorSheaf X) c.ops inf_le_left
  let aW (l : Fin d) : (differentialOperatorSheaf P).obj.obj (op (prodOpen p q U W)) :=
    resRing (differentialOperatorSheaf P)
      (inf_le_inf_right _ (p.left.preimage_mono inf_le_left) :
        prodOpen p q U W ≤ c'.source) (c'.ops l)
  have hk : ∀ s, KilledBelow aW d (β s) := fun s l _ => by
    refine Eq.trans ?_ ((congrArg (resHom (b.obj M) he.ge) ((mem_killedSections _ _).1
      (chartValue_mem c' (b.obj M) Q s) l)).trans (map_zero _))
    refine Eq.trans ?_ (resHom_smul (b.obj M) he.ge _ _).symm
    exact congrArg (· • resHom (b.obj M) he.ge (chartValue c' (b.obj M) Q s))
      (resRing_resRing _ _ _ (c'.ops l)).symm
  have h := bijective_of_killed_tensor (a := aU) (a' := aW) χ hχ
    (fun g l _ => (mem_killedSections M _).1 (chartValue_mem c M V g) l)
    (fun m hm => exists_chartValue_eq c M hM ((mem_killedSections M _).2 fun l => hm l l.2))
    Φ (hbX U W hU hW) (map_add Φ)
    (fun l m t => (ops_pairing_prodFibreChart_res H HY hp hq c hW e (φX M) inf_le_left l m t).symm)
    β hβ hk (fun z => μ (αY z)) fun z => (congrArg (resHom (b.obj M) he.ge) (key z)).trans
      ((resHom_resHom _ _ _ _).trans (resHom_self _ _ _))
  exact (Function.Bijective.of_comp_iff μ hbY).1 h

include hnat hθ H HY hp hq c in
/-- **The mate is invertible** at a quasi-coherent module extended from a chart. -/
theorem isIso_mate_app_chartExtended [Smooth Y.hom]
    [IsIso ((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M)] (hM : isQuasicoherentDModule X M)
    (hqX : isQuasicoherentDModule P (b.obj M))
    (hbX : ∀ U V, IsAffineOpen U → IsAffineOpen V → Function.Bijective (pairingTensor (φX M) U V))
    (hqY : ∀ N, isQuasicoherentDModule Y N → isQuasicoherentDModule Q (a.obj N))
    (hbY : ∀ N, isQuasicoherentDModule Y N → ∀ U V, IsAffineOpen U → IsAffineOpen V →
      Function.Bijective (pairingTensor (φY N) U V)) :
    IsIso ((mateEquiv (transferBimodule f).sheafTensorAdjunction
      (transferBimodule F).sheafTensorAdjunction
      (TwoSquare.mk _ _ _ _ θ)).natTrans.app M) := by
  have hG := isQuasicoherentDModule_sheafHom_chart c M hM
  have hbij : ∀ (V : Y.left.Opens), IsAffineOpen V → ∀ (W : Z.left.Opens) (_hW : IsAffineOpen W)
      (n : ℕ) (_e : CoordinateSystem k Γ(Z.left, W) (Fin n)),
        Function.Bijective ((boxMate θ M).val.app (op (prodOpen pY qY V W))) :=
    fun V hV W hW n e => bijective_mate_app_prodOpen H HY hp hq φY φX hnat θ hθ c hW e hqX hbX hV
      (hbY _ hG V W hV hW)
  suffices IsIso (boxMate θ M) from this
  refine isIso_of_isLocalizingOn (boxMate θ M) fun y => ?_
  obtain ⟨W, hyW, hW, n, ⟨e⟩⟩ := exists_isAffineOpen_coordinateSystem Z
    (qY.left y)
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset
    (show pY.left y ∈ (⊤ : Y.left.Opens) from trivial)
  have hQ := isAffineOpen_prodOpen HY hV hW
  have : ((forgetAction Q).obj
      (a.obj ((transferBimodule f).sheafHom.obj M))).IsQuasicoherent := hqY _ hG
  have : IsSeparated Q.hom := by
    rw [← Over.w qY]
    have : IsSeparated qY.left := MorphismProperty.of_isPullback HY ‹IsSeparated Y.hom›
    infer_instance
  exact ⟨prodOpen pY qY V W, hQ, ⟨hyV, hyW⟩, Scheme.Modules.isLocalizingOn_of_isAffineOpen hQ,
    isLocalizingOn_sheafHom_chart (prodFibreChart H HY hp hq c hW e) (b.obj M)
      (bijective_unit_prodFibreChart H HY hp hq φX c hW e hqX hbX V) hQ hqX, hbij V hV W hW n e⟩

end LanglandsSatake

end
