import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesAssociator
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.LanglandsSatake.Fibre.JetInvarianceSpaces
import Canon.Lemmas.LanglandsSatake.Fibre.JetUnitLaws
import Canon.Lemmas.LanglandsSatake.Fibre.PointIota

/-!
# Comparisons along projections over the systems of smooth spaces

For the external system of smooth spaces a comparison `snd^* B ⟶ M ⊠ B` carrying `b` to `e ⊠ b`
commutes with the comparisons of products of maps and with an associativity taking
`x ⊠ (y ⊠ z)` to `(x ⊠ y) ⊠ z`, and gives the products of units of the point.

## Main results

* `LanglandsSatake.sndHom_unit_pullback`, `LanglandsSatake.sndHom_unit_assoc`: the laws.
* `LanglandsSatake.exists_pointUnit_comparisons`: the comparisons for the functions of the point.
* `LanglandsSatake.sndHom_unit_point`, `LanglandsSatake.fstHom_unit_point`: the products of units.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra smooth_prod

variable {k : Type u} [Field k] [CharZero k]

open SmoothSpace

variable {J A : SmoothSpace k}

/-- **The comparisons along both projections for the functions of the point.** -/
theorem exists_pointUnit_comparisons (P Q : SmoothSpace k) :
    ∃ (lam : modulePullback (prod.snd : P.toOver ⨯ Q.toOver ⟶ Q.toOver) ≅
        (externalProduct P.toOver Q.toOver).obj
          ((modulePullback (toPoint P).map).obj (pointModule k)))
      (kap : modulePullback (prod.fst : P.toOver ⨯ Q.toOver ⟶ P.toOver) ≅
        (externalProduct P.toOver Q.toOver).flip.obj
          ((modulePullback (toPoint Q).map).obj (pointModule k))),
      (∀ (N : Q.Modules) (V : Q.toOver.left.Opens) (n : DSections N V),
        Carries (prod.snd : P.toOver ⨯ Q.toOver ⟶ Q.toOver) (lam.hom.app N) n
          ((externalPairing P.toOver Q.toOver _ N).app ⊤ V
            (transferUnitOn (toPoint P).map (pointModule k) le_rfl
              (oneSection (point k).toOver ⊤)) n)) ∧
      ∀ (M : P.Modules) (U : P.toOver.left.Opens) (m : DSections M U),
        Carries (prod.fst : P.toOver ⨯ Q.toOver ⟶ P.toOver) (kap.hom.app M) m
          ((externalPairing P.toOver Q.toOver M _).app U ⊤ m
            (transferUnitOn (toPoint Q).map (pointModule k) le_rfl
              (oneSection (point k).toOver ⊤))) := by
  obtain ⟨lam, hlam⟩ := exists_sndProductIso P.toOver Q.toOver
    (transferPullbackEvalIso (toPoint P).map).symm
  obtain ⟨kap, hkap⟩ := exists_fstProductIso P.toOver Q.toOver
    (transferPullbackEvalIso (toPoint Q).map).symm
  have hP : (transferPullbackEvalIso (toPoint P).map).symm.hom.val.app (op ⊤)
      (oneSection P.toOver ⊤) = transferUnitOn (toPoint P).map (pointModule k) le_rfl
        (oneSection (point k).toOver ⊤) :=
    transferPullbackEvalIso_inv_one (toPoint P).map (W := ⊤) (V := ⊤) le_rfl
  have hQ : (transferPullbackEvalIso (toPoint Q).map).symm.hom.val.app (op ⊤)
      (oneSection Q.toOver ⊤) = transferUnitOn (toPoint Q).map (pointModule k) le_rfl
        (oneSection (point k).toOver ⊤) :=
    transferPullbackEvalIso_inv_one (toPoint Q).map (W := ⊤) (V := ⊤) le_rfl
  rw [hP] at hlam
  rw [hQ] at hkap
  exact ⟨lam, kap, hlam, hkap⟩

/-- **The comparison along the second projection on the functions of the point.** -/
theorem sndHom_unit_point
    {lam : (smoothPullbackSystem k).pull (sndHom J A) ⟶ ((smoothExternalSystem k).ext J A).obj
      ((modulePullback (toPoint J).map).obj (pointModule k))}
    (hlam : ∀ (N : A.Modules) (V : A.toOver.left.Opens) (n : DSections N V),
      Carries (prod.snd : J.toOver ⨯ A.toOver ⟶ A.toOver) (lam.app N) n
        ((externalPairing J.toOver A.toOver _ N).app ⊤ V
          (transferUnitOn (toPoint J).map (pointModule k) le_rfl (oneSection (point k).toOver ⊤))
          n))
    (h : sndHom J A ≫ toPoint A = toPoint (J.prod A)) :
    ((smoothPullbackSystem k).compMap (sndHom J A) (toPoint A) (toPoint (J.prod A)) h).app
        (pointModule k) ≫
      lam.app (((smoothPullbackSystem k).pull (toPoint A)).obj (pointModule k)) = pointIota J A :=
  sndUnit_one hlam (isPullbackComposition_compMap k _ _ h _) (carries_pointIota J A)

/-- **The comparison along the first projection on the functions of the point.** -/
theorem fstHom_unit_point
    {kap : modulePullback (prod.fst : J.toOver ⨯ A.toOver ⟶ J.toOver) ⟶
      (externalProduct J.toOver A.toOver).flip.obj
        ((modulePullback (toPoint A).map).obj (pointModule k))}
    (hkap : ∀ (M : J.Modules) (U : J.toOver.left.Opens) (m : DSections M U),
      Carries (prod.fst : J.toOver ⨯ A.toOver ⟶ J.toOver) (kap.app M) m
        ((externalPairing J.toOver A.toOver M _).app U ⊤ m
          (transferUnitOn (toPoint A).map (pointModule k) le_rfl (oneSection (point k).toOver ⊤))))
    {c : (modulePullback (toPoint (J.prod A)).map).obj (pointModule k) ⟶
      (modulePullback (prod.fst : J.toOver ⨯ A.toOver ⟶ J.toOver)).obj
        ((modulePullback (toPoint J).map).obj (pointModule k))}
    (h : prod.fst ≫ (toPoint J).map = (toPoint (J.prod A)).map)
    (hc : IsPullbackComposition h (pointModule k) c) :
    c ≫ kap.app ((modulePullback (toPoint J).map).obj (pointModule k)) = pointIota J A :=
  fstUnit_one hkap hc (carries_pointIota J A)

/-- **The comparison along the projection commutes with products with the identity.** -/
theorem sndHom_unit_pullback (act : J.prod A ⟶ A)
  (M : J.Modules) (lam : (smoothPullbackSystem k).pull (sndHom J A) ⟶ ((smoothExternalSystem k).ext J A).obj M)
  (lam₃ : (smoothPullbackSystem k).pull (sndHom J (J.prod A)) ⟶ ((smoothExternalSystem k).ext J (J.prod A)).obj M)
  (hp : (smoothExternalSystem k).tmap (𝟙 J) act ≫ sndHom J A = sndHom J (J.prod A) ≫ act)
  (e : DSections M ⊤)
  (hlam : ∀ (N : A.Modules) (V : A.toOver.left.Opens) (n : DSections N V),
    Carries (prod.snd : J.toOver ⨯ A.toOver ⟶ A.toOver) (lam.app N) n
      ((externalPairing J.toOver A.toOver M N).app ⊤ V e n))
  (hlam₃ : ∀ (N : (J.prod A).Modules) (V : (J.prod A).toOver.left.Opens) (n : DSections N V),
    Carries (prod.snd : J.toOver ⨯ (J.prod A).toOver ⟶ (J.prod A).toOver) (lam₃.app N) n
      ((externalPairing J.toOver (J.prod A).toOver M N).app ⊤ V e n))
  (B : A.Modules) :
    ((smoothPullbackSystem k).compMap ((smoothExternalSystem k).tmap (𝟙 J) act) (sndHom J A) (sndHom J (J.prod A) ≫ act) hp).app B ≫
      ((smoothPullbackSystem k).pull ((smoothExternalSystem k).tmap (𝟙 J) act)).map (lam.app B) ≫
        (smoothExternalSystem k).theta (𝟙 J) act M B ≫
        (smoothExternalSystem k).emap (((smoothPullbackSystem k).idMap J).app M) (𝟙 _) =
    ((smoothPullbackSystem k).compMap (sndHom J (J.prod A)) act _ rfl).app B ≫ lam₃.app (((smoothPullbackSystem k).pull act).obj B) := by
  exact sndUnit_pullback hlam (tensorMap_fst (𝟙 J) act) (tensorMap_snd (𝟙 J) act)
    (isPullbackComposition_compMap k ((smoothExternalSystem k).tmap (𝟙 J) act) (sndHom J A) hp B) (isPullbackComposition_compMap k (sndHom J (J.prod A)) act rfl B)
    (carries_idMap J M e) hlam₃ (isPairingPullback_theta (𝟙 J) act M B)

section Assoc

variable {μ : J.prod J ⟶ J} {M : J.Modules} {e : DSections M ⊤}
  {lam : (smoothPullbackSystem k).pull (sndHom J A) ⟶ ((smoothExternalSystem k).ext J A).obj M}
  {lam₃ : (smoothPullbackSystem k).pull (sndHom J (J.prod A)) ⟶
    ((smoothExternalSystem k).ext J (J.prod A)).obj M}
  (hlam : ∀ (N : A.Modules) (V : A.toOver.left.Opens) (n : DSections N V),
    Carries (prod.snd : J.toOver ⨯ A.toOver ⟶ A.toOver) (lam.app N) n
      ((externalPairing J.toOver A.toOver M N).app ⊤ V e n))
  (hlam₃ : ∀ (N : (J.prod A).Modules) (V : (J.prod A).toOver.left.Opens) (n : DSections N V),
    Carries (prod.snd : J.toOver ⨯ (J.prod A).toOver ⟶ (J.prod A).toOver) (lam₃.app N) n
      ((externalPairing J.toOver (J.prod A).toOver M N).app ⊤ V e n))
  {B : A.Modules} {V : A.toOver.left.Opens} (n : DSections B V)

include hlam

/-- Over the product of a multiplication with the identity the comparison carries `n` to
`(e ⊠ e) ⊠ n`. -/
theorem carries_sndHom_unit_mul {γ : ((smoothPullbackSystem k).pull μ).obj M ⟶
      (((smoothExternalSystem k).ext J J).obj M).obj M}
    (hγ : Carries μ.map γ e ((externalPairing J.toOver J.toOver M M).app ⊤ ⊤ e e)) :
    Carries ((smoothExternalSystem k).tmap μ (𝟙 A) ≫ sndHom J A).map
      (((smoothPullbackSystem k).compMap ((smoothExternalSystem k).tmap μ (𝟙 A)) (sndHom J A) _
          rfl).app B ≫
        ((smoothPullbackSystem k).pull ((smoothExternalSystem k).tmap μ (𝟙 A))).map (lam.app B) ≫
          (smoothExternalSystem k).theta μ (𝟙 A) M B ≫
            (smoothExternalSystem k).emap γ (((smoothPullbackSystem k).idMap A).app B)) n
      ((externalPairing (J.prod J).toOver A.toOver _ B).app _ V
        ((externalPairing J.toOver J.toOver M M).app ⊤ ⊤ e e) n) :=
  Carries.comp
    (isPullbackComposition_compMap k ((smoothExternalSystem k).tmap μ (𝟙 A)) (sndHom J A) rfl B)
    (hlam B V n)
    (carries_theta_emap (isPairingPullback_theta μ (𝟙 A) M B) (tensorMap_fst μ (𝟙 A))
      (tensorMap_snd μ (𝟙 A)) hγ (carries_idMap A B n))

include hlam₃ in
/-- The two comparisons along projections carry `n` to `e ⊠ (e ⊠ n)`. -/
theorem carries_sndHom_unit_twice :
    Carries (sndHom J (J.prod A) ≫ sndHom J A).map
      (((smoothPullbackSystem k).compMap (sndHom J (J.prod A)) (sndHom J A) _ rfl).app B ≫
        lam₃.app (((smoothPullbackSystem k).pull (sndHom J A)).obj B) ≫
          (((smoothExternalSystem k).ext J (J.prod A)).obj M).map (lam.app B)) n
      ((externalPairing J.toOver (J.prod A).toOver M _).app ⊤ _ e
        ((externalPairing J.toOver A.toOver M B).app ⊤ V e n)) := by
  have h := Carries.comp
    (isPullbackComposition_compMap k (sndHom J (J.prod A)) (sndHom J A) rfl B) (hlam B V n)
    (hlam₃ (((smoothExternalSystem k).ext J A).obj M |>.obj B) _
      ((externalPairing J.toOver A.toOver M B).app ⊤ V e n))
  exact Eq.mp (congrArg (fun g => Carries _
    (((smoothPullbackSystem k).compMap (sndHom J (J.prod A)) (sndHom J A) _ rfl).app B ≫ g) n _)
      (lam₃.naturality (lam.app B))) h

end Assoc

/-- **The comparison along the projection commutes with the associativity.** -/
theorem sndHom_unit_assoc (N : AssociatorSystem (smoothExternalSystem k))
    (μ : J.prod J ⟶ J) (M : J.Modules) (e : DSections M ⊤)
    (lam : (smoothPullbackSystem k).pull (sndHom J A) ⟶ ((smoothExternalSystem k).ext J A).obj M)
    (lam₃ : (smoothPullbackSystem k).pull (sndHom J (J.prod A)) ⟶
      ((smoothExternalSystem k).ext J (J.prod A)).obj M)
    (hlam : ∀ (N : A.Modules) (V : A.toOver.left.Opens) (n : DSections N V),
      Carries (prod.snd : J.toOver ⨯ A.toOver ⟶ A.toOver) (lam.app N) n
        ((externalPairing J.toOver A.toOver M N).app ⊤ V e n))
    (hlam₃ : ∀ (N : (J.prod A).Modules) (V : (J.prod A).toOver.left.Opens) (n : DSections N V),
      Carries (prod.snd : J.toOver ⨯ (J.prod A).toOver ⟶ (J.prod A).toOver) (lam₃.app N) n
        ((externalPairing J.toOver (J.prod A).toOver M N).app ⊤ V e n))
    (γ : ((smoothPullbackSystem k).pull μ).obj M ⟶
      (((smoothExternalSystem k).ext J J).obj M).obj M)
    (hγ : Carries μ.map γ e ((externalPairing J.toOver J.toOver M M).app ⊤ ⊤ e e))
    (B : A.Modules)
    (hN : ∀ (V : A.toOver.left.Opens) (n : DSections B V),
      Carries (N.assocV J J A).map (N.assocM M M B)
        ((externalPairing J.toOver (J.prod A).toOver M _).app ⊤ _ e
          ((externalPairing J.toOver A.toOver M B).app ⊤ V e n))
        ((externalPairing (J.prod J).toOver A.toOver _ B).app _ V
          ((externalPairing J.toOver J.toOver M M).app ⊤ ⊤ e e) n))
    (hq : (N.assocV J J A ≫ sndHom J (J.prod A)) ≫ sndHom J A =
      (smoothExternalSystem k).tmap μ (𝟙 A) ≫ sndHom J A) :
    ((smoothPullbackSystem k).compMap (N.assocV J J A) (sndHom J (J.prod A) ≫ sndHom J A)
        ((smoothExternalSystem k).tmap μ (𝟙 A) ≫ sndHom J A)
        ((Category.assoc _ _ _).symm.trans hq)).app B ≫
      ((smoothPullbackSystem k).pull (N.assocV J J A)).map
          (((smoothPullbackSystem k).compMap (sndHom J (J.prod A)) (sndHom J A) _ rfl).app B ≫
            lam₃.app (((smoothPullbackSystem k).pull (sndHom J A)).obj B) ≫
              (((smoothExternalSystem k).ext J (J.prod A)).obj M).map (lam.app B)) ≫
        N.assocM _ _ _ =
      ((smoothPullbackSystem k).compMap ((smoothExternalSystem k).tmap μ (𝟙 A)) (sndHom J A) _
          rfl).app B ≫
        ((smoothPullbackSystem k).pull ((smoothExternalSystem k).tmap μ (𝟙 A))).map (lam.app B) ≫
          (smoothExternalSystem k).theta μ (𝟙 A) M B ≫
            (smoothExternalSystem k).emap γ (((smoothPullbackSystem k).idMap A).app B) := by
  refine Carries.hom_ext (isGeneratedBy_univ B) ?_
  rintro ⟨V, n⟩ -
  exact ⟨_, _, Carries.comp
    (isPullbackComposition_compMap k (N.assocV J J A) (sndHom J (J.prod A) ≫ sndHom J A)
      ((Category.assoc _ _ _).symm.trans hq) B)
    (carries_sndHom_unit_twice hlam hlam₃ n) (hN V n), carries_sndHom_unit_mul hlam n hγ⟩

end LanglandsSatake

end
