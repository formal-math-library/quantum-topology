import Canon.Lemmas.LanglandsSatake.Convolution.CarriedSections
import Canon.Lemmas.LanglandsSatake.ExternalProduct.MapPairing
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionProductUnits

/-!
# The comparisons along projections and products of maps

A natural comparison `snd^* B → M ⊠ B` carrying `b` to `e ⊠ b` is compatible with products of maps,
as both sides carry every section to the same one, and on the functions of the point it is the
product of units.

## Main results

* `LanglandsSatake.carries_theta_emap`, `LanglandsSatake.carries_inv_comp`
* `LanglandsSatake.sndUnit_pullback`, `LanglandsSatake.sndUnit_one`,
  `LanglandsSatake.fstUnit_one`: the laws.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra smooth_prod

variable {k : Type u} [Field k] [CharZero k]

section Maps

variable {P Q U W : Over (Spec (CommRingCat.of k))} [Smooth P.hom] [Smooth Q.hom] [Smooth U.hom]
  [Smooth W.hom] {a : P ⟶ U} {b : Q ⟶ W} {F : P ⨯ Q ⟶ U ⨯ W}
  {M : SheafOfModules.{u} (differentialOperatorSheaf U)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf W)}
  {M' : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {N' : SheafOfModules.{u} (differentialOperatorSheaf Q)}

/-- The comparison over a product of maps followed by a product of maps of modules carries
`m ⊠ n` to the product of what those maps carry `m` and `n` to. -/
theorem carries_theta_emap
    {θ : (modulePullback F).obj (((externalProduct U W).obj M).obj N) ⟶
      ((externalProduct P Q).obj ((modulePullback a).obj M)).obj ((modulePullback b).obj N)}
    (hθ : IsPairingPullback F (externalPairing U W M N)
      (externalPairing P Q ((modulePullback a).obj M) ((modulePullback b).obj N))
      (fun _ => transferUnitOn a M le_rfl) (fun _ => transferUnitOn b N le_rfl) θ)
    (hp : prod.fst ≫ a = F ≫ prod.fst) (hq : prod.snd ≫ b = F ≫ prod.snd)
    {α : (modulePullback a).obj M ⟶ M'} {β : (modulePullback b).obj N ⟶ N'}
    {U₀ : U.left.Opens} {m : DSections M U₀} {U' : P.left.Opens} {m' : DSections M' U'}
    (hm : Carries a α m m') {W₀ : W.left.Opens} {n : DSections N W₀} {W' : Q.left.Opens}
    {n' : DSections N' W'} (hn : Carries b β n n') :
    Carries F (θ ≫ ((externalProduct P Q).map α).app _ ≫ ((externalProduct P Q).obj M').map β)
      ((externalPairing U W M N).app U₀ W₀ m n) ((externalPairing P Q M' N').app U' W' m' n') :=
  Carries.pairing hθ hp hq
    (fun _ _ x y => externalProduct_map_externalPairing α β _ _ x y) hm hn

omit [CharZero k] in
/-- The inverse of a comparison followed by a map carries the unit to the same section. -/
theorem carries_inv_comp {T X Y : Over (Spec (CommRingCat.of k))} {μ : X ⟶ Y} {t : Y ⟶ T}
    {r : X ⟶ T} {hr : μ ≫ t = r}
    {c : (modulePullback r).obj (structureModule T) ⟶
      (modulePullback μ).obj ((modulePullback t).obj (structureModule T))} [IsIso c]
    (hc : IsPullbackComposition hr (structureModule T) c)
    {E : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {ι : (modulePullback r).obj (structureModule T) ⟶ E} {V : X.left.Opens} {s : DSections E V}
    (hι : Carries r ι (oneSection T ⊤) s) : Carries μ (inv c ≫ ι) 
      (transferUnitOn t (structureModule T) le_rfl (oneSection T ⊤)) s := by
  subst hr
  obtain ⟨h, e⟩ := hι
  refine ⟨h, ?_⟩
  let O := structureModule T
  let W := (μ ≫ t).left ⁻¹ᵁ (⊤ : T.left.Opens)
  have hc' : c.val.app (op W) (transferUnitOn (μ ≫ t) O le_rfl (oneSection T ⊤)) =
      transferUnitOn μ ((modulePullback t).obj O) le_rfl (transferUnitOn t (structureModule T) le_rfl (oneSection T ⊤)) :=
    hc W ⊤ (oneSection T ⊤) le_rfl le_rfl
  have hi : ∀ z, ι.val.app (op W) ((inv c).val.app (op W) (c.val.app (op W) z)) =
      ι.val.app (op W) z := fun z =>
    congrArg (fun g : (modulePullback (μ ≫ t)).obj O ⟶ E => g.val.app (op W) z)
      (IsIso.hom_inv_id_assoc c ι)
  show ι.val.app (op W) ((inv c).val.app (op W)
    (transferUnitOn μ ((modulePullback t).obj O) le_rfl (transferUnitOn t (structureModule T) le_rfl (oneSection T ⊤)))) = _
  rw [← hc', hi]
  exact e

end Maps

variable {J A : Over (Spec (CommRingCat.of k))} [Smooth J.hom] [Smooth A.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf J)} {e : DSections M ⊤}
  {B : SheafOfModules.{u} (differentialOperatorSheaf A)}
  {lam : modulePullback (prod.snd : J ⨯ A ⟶ A) ⟶ (externalProduct J A).obj M}
  (hlam : ∀ (N : SheafOfModules.{u} (differentialOperatorSheaf A)) (V : A.left.Opens)
    (n : DSections N V), Carries (prod.snd : J ⨯ A ⟶ A) (lam.app N) n
      ((externalPairing J A M N).app ⊤ V e n))

include hlam

/-- **The comparison along the projection and a product of maps**: over `a × b` it is the
comparison of the source. -/
theorem sndUnit_pullback {P Q : Over (Spec (CommRingCat.of k))} [Smooth P.hom] [Smooth Q.hom]
    {a : P ⟶ J} {b : Q ⟶ A} {F : P ⨯ Q ⟶ J ⨯ A} {s : P ⨯ Q ⟶ A} {hs : F ≫ prod.snd = s}
    {hs' : prod.snd ≫ b = s}
    (hF₁ : prod.fst ≫ a = F ≫ prod.fst) (hF₂ : prod.snd ≫ b = F ≫ prod.snd)
    {γ : (modulePullback s).obj B ⟶
      (modulePullback F).obj ((modulePullback (prod.snd : J ⨯ A ⟶ A)).obj B)}
    (hγ : IsPullbackComposition hs B γ)
    {γ' : (modulePullback s).obj B ⟶
      (modulePullback (prod.snd : P ⨯ Q ⟶ Q)).obj ((modulePullback b).obj B)}
    (hγ' : IsPullbackComposition hs' B γ')
    {M' : SheafOfModules.{u} (differentialOperatorSheaf P)} {e' : DSections M' ⊤}
    {α : (modulePullback a).obj M ⟶ M'} (hα : Carries a α e e')
    {lam' : modulePullback (prod.snd : P ⨯ Q ⟶ Q) ⟶ (externalProduct P Q).obj M'}
    (hlam' : ∀ (N : SheafOfModules.{u} (differentialOperatorSheaf Q)) (V : Q.left.Opens)
      (n : DSections N V), Carries (prod.snd : P ⨯ Q ⟶ Q) (lam'.app N) n
        ((externalPairing P Q M' N).app ⊤ V e' n))
    {θ : (modulePullback F).obj (((externalProduct J A).obj M).obj B) ⟶
      ((externalProduct P Q).obj ((modulePullback a).obj M)).obj ((modulePullback b).obj B)}
    (hθ : IsPairingPullback F (externalPairing J A M B)
      (externalPairing P Q ((modulePullback a).obj M) ((modulePullback b).obj B))
      (fun _ => transferUnitOn a M le_rfl) (fun _ => transferUnitOn b B le_rfl) θ) :
    γ ≫ (modulePullback F).map (lam.app B) ≫ θ ≫ ((externalProduct P Q).map α).app _ ≫
        ((externalProduct P Q).obj M').map (𝟙 _) =
      γ' ≫ lam'.app ((modulePullback b).obj B) := by
  refine Carries.hom_ext (isGeneratedBy_univ B) ?_
  rintro ⟨V, n⟩ -
  refine ⟨_, _, Carries.comp hγ (hlam B V n)
    (carries_theta_emap hθ hF₁ hF₂ hα (carries_id b B n)), ?_⟩
  have h := Carries.comp hγ' (carries_id b B n) (hlam' _ _ (transferUnitOn b B le_rfl n))
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

/-- **The comparison on the functions of the point** is the product of units. -/
theorem sndUnit_one {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom] {t : A ⟶ T}
    {r : J ⨯ A ⟶ T} {hr : prod.snd ≫ t = r}
    {γ : (modulePullback r).obj (structureModule T) ⟶ (modulePullback (prod.snd : J ⨯ A ⟶ A)).obj
      ((modulePullback t).obj (structureModule T))}
    (hγ : IsPullbackComposition hr (structureModule T) γ)
    {ι : (modulePullback r).obj (structureModule T) ⟶
      ((externalProduct J A).obj M).obj ((modulePullback t).obj (structureModule T))}
    (hι : Carries r ι (oneSection T ⊤) ((externalPairing J A M _).app ⊤ (t.left ⁻¹ᵁ ⊤) e
      (transferUnitOn t (structureModule T) le_rfl (oneSection T ⊤)))) :
    γ ≫ lam.app ((modulePullback t).obj (structureModule T)) = ι := by
  refine Carries.hom_ext (isGeneratedBy_one T) ?_
  rintro _ rfl
  have h := Carries.comp hγ (carries_id t (structureModule T) (oneSection T ⊤))
    (hlam _ _ (transferUnitOn t (structureModule T) le_rfl (oneSection T ⊤)))
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact ⟨_, _, h, hι⟩

omit hlam in
/-- **The comparison along the first projection on the functions of the point** is the product of
units. -/
theorem fstUnit_one {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom] {t : J ⟶ T}
    {r : J ⨯ A ⟶ T} {hr : prod.fst ≫ t = r}
    {N : SheafOfModules.{u} (differentialOperatorSheaf A)} {e₂ : DSections N ⊤}
    {kap : modulePullback (prod.fst : J ⨯ A ⟶ J) ⟶ (externalProduct J A).flip.obj N}
    (hkap : ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf J)) (U : J.left.Opens)
      (m : DSections M U), Carries (prod.fst : J ⨯ A ⟶ J) (kap.app M) m
        ((externalPairing J A M N).app U ⊤ m e₂))
    {γ : (modulePullback r).obj (structureModule T) ⟶ (modulePullback (prod.fst : J ⨯ A ⟶ J)).obj
      ((modulePullback t).obj (structureModule T))}
    (hγ : IsPullbackComposition hr (structureModule T) γ)
    {ι : (modulePullback r).obj (structureModule T) ⟶
      ((externalProduct J A).obj ((modulePullback t).obj (structureModule T))).obj N}
    (hι : Carries r ι (oneSection T ⊤) ((externalPairing J A _ N).app (t.left ⁻¹ᵁ ⊤) ⊤
      (transferUnitOn t (structureModule T) le_rfl (oneSection T ⊤)) e₂)) :
    γ ≫ kap.app ((modulePullback t).obj (structureModule T)) = ι := by
  refine Carries.hom_ext (isGeneratedBy_one T) ?_
  rintro _ rfl
  have h := Carries.comp hγ (carries_id t (structureModule T) (oneSection T ⊤))
    (hkap _ _ (transferUnitOn t (structureModule T) le_rfl (oneSection T ⊤)))
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact ⟨_, _, h, hι⟩

end LanglandsSatake

end
