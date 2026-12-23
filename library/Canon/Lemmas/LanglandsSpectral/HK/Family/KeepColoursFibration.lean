import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepIsofibration
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeptColourPoints
import Canon.Lemmas.LanglandsSpectral.HK.Family.NegationTransport

/-!
# Restriction of the automorphic family to colours is fibred in isofibrations

The automorphic family is a full subfamily of the sheaves on the global spaces, cut out by
negation at loops of roots, and negation passes along invertible edges of a fibre.  So the lifts
of invertible edges of sheaves are lifts in the automorphic family.

## Main results

* `LanglandsSpectral.innerFibration_keepColours`
* `LanglandsSpectral.isIsofibration_fibreMap_keepColours`
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet

noncomputable section

namespace LanglandsSpectral

section Generic

/-- Maps of fibres of a commuting square form a commuting square. -/
theorem fibreMap_square {A A' A'' Z S : SSet.{w}} {qA : A ⟶ S} {qA' : A' ⟶ S} {qA'' : A'' ⟶ S}
    {qZ : Z ⟶ S} {F : A ⟶ A'} {G : A' ⟶ Z} {F' : A ⟶ A''} {G' : A'' ⟶ Z}
    (hF : F ≫ qA' = qA) (hG : G ≫ qZ = qA') (hF' : F' ≫ qA'' = qA) (hG' : G' ≫ qZ = qA'')
    (e : F ≫ G = F' ≫ G') (s : S _⦋0⦌) :
    fibreMap F hF s ≫ fibreMap G hG s = fibreMap F' hF' s ≫ fibreMap G' hG' s := by
  rw [← cancel_mono (fibre qZ s).ι]
  simp only [fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, e]

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ₀ : ComposableArrows O 0}

/-- The section of an object of the fibre coming from sections over the tuple. -/
theorem toFibre_app_vertex (v : (vertexSections ω β p σ₀) _⦋0⦌) :
    ((toFibre ω β p σ₀).app _ v).1.2.1 =
      lift (𝟙 (partPoints ω (constantChain σ₀ 0))) (SSet.const v) ≫ vertexFamily ω β p σ₀ := by
  change toLevel ω σ₀ 0 ≫ _ ◁ SSet.yonedaEquiv.symm v ≫ vertexFamily ω β p σ₀ = _
  rw [← Category.assoc]
  refine congrArg (· ≫ vertexFamily ω β p σ₀) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
    refine (restrict_eq_partsMap ω σ₀ _).trans (Eq.trans ?_ partsMap_id)
    exact congrArg (partsMap ω σ₀) (OrderHom.ext _ _ (funext (by decide)))
  · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd,
      show SSet.yonedaEquiv.symm v = SSet.const v from SSet.yonedaEquiv.injective
        ((Equiv.apply_symm_apply _ v).trans (InfinityCat.const_app_zero v
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{w})))).symm),
      SSet.comp_const]

/-- A part over a tuple has one position at its level. -/
theorem card_leaves_constantChain (x : SubOperation π (constantChain σ₀ 0)) :
    x.leaves.card = 1 := by
  obtain ⟨f, l, la, h, h', r⟩ := x
  obtain rfl : l = la := Subsingleton.elim (α := Fin 1) _ _
  refine (congrArg Finset.card (Finset.ext fun a => ?_)).trans (Finset.card_singleton r)
  rw [SubOperation.mem_leaves, Finset.mem_singleton,
    show (constantChain σ₀ 0).map (homOfLE h') = 𝟙 _ from (constantChain σ₀ 0).map_id l,
    positionMap_id]
  exact ⟨fun e => Option.some_injective _ e, fun e => congrArg some e⟩

/-- The values of sections over a tuple are single modules. -/
theorem vertexFamily_app_pointed {q : E ⟶ NFin.{w}} (hq : p ≫ snd _ _ = q)
    (y : (partPoints ω (constantChain σ₀ 0)) _⦋0⦌) (z : (vertexSections ω β p σ₀) _⦋1⦌) :
    q.app _ ((vertexFamily ω β p σ₀).app _ ((partPoints ω (constantChain σ₀ 0)).σ 0 y, z)) =
      NFin.σ 0 (NFin.pt.{w} 1) := by
  have h := whiskerLeft_vertexFamily_comp ω β p σ₀ (𝟙 (vertexSections ω β p σ₀))
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  subst hq
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (· ≫ snd _ _) h) (op ⦋1⦌))
    (((partPoints ω (constantChain σ₀ 0)).σ 0 y, z) :
      (partPoints ω (constantChain σ₀ 0) ⊗ vertexSections ω β p σ₀) _⦋1⦌)).trans ?_
  refine (σ_naturality_apply (vertexBase ω β σ₀ ≫ snd _ _) 0 y).trans
    (congrArg (fun c => (NFin.{w}).σ 0 c) ?_)
  exact ComposableArrows.ext₀ (congrArg FinPtd.of (card_leaves_constantChain
    (((pullback.fst (nerveMap (SubOperation.toOperation (constantChain σ₀ 0))) ω).app _ y).obj 0)))

end Generic

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

omit [CharZero k] in
/-- A loop changing the signs of roots has equal ends. -/
theorem IsGlobalNegationLoop.ends_eq
    {e : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)) _⦋1⦌}
    (he : IsGlobalNegationLoop χ hχ e) :
    (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)).δ 0 e =
      (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)).δ 1 e := by
  obtain ⟨hz, hR, A, f, -, hc⟩ := he
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
  · rw [δ_naturality_apply, δ_naturality_apply]
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
    · refine (δ_naturality_apply (globalAutomorphicPoints χ hχ).hom 0 _).trans (Eq.trans ?_
        (δ_naturality_apply (globalAutomorphicPoints χ hχ).hom 1 _).symm)
      exact (congrArg _ hz).trans
        ((δ_comp_σ_self_apply (i := (0 : Fin 1)) _).trans rfl)
    · refine (δ_naturality_apply (globalAutomorphicPoints.toChains χ hχ) 0 _).trans (Eq.trans ?_
        (δ_naturality_apply (globalAutomorphicPoints.toChains χ hχ) 1 _).symm)
      rw [hc]
      exact ComposableArrows.ext₀ rfl
  · rw [δ_naturality_apply, δ_naturality_apply]
    exact (congrArg _ hR).trans (δ_comp_σ_self_apply (i := (0 : Fin 1)) _)

/-- The projection of all sheaves on the local spaces. -/
abbrev localProjection (k H : Type u) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] :
    correspondenceFamily (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k) ⟶
      nerve FactorisationOperad.{u + 1} :=
  correspondenceFamily.proj
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)

/-- The projection of all sheaves on the global spaces. -/
abbrev globalProjection : globalHeckeSheaves χ hχ ⟶ nerve HeckeActionOperad.{u + 1} :=
  correspondenceFamily.proj (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)

/-- Restriction of all sheaves to colours, over the operators. -/
abbrev heckeSheavesLift :
    globalHeckeSheaves χ hχ ⟶
      pullback (localProjection k H X) (nerveMap HeckeActionOperad.algebraPart.{u + 1}) :=
  pullback.lift (correspondenceFamily.keep HeckeActionOperad.algebraEmbedding (moduleFamilyProj k)
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _))
    (globalProjection χ hχ)
    (correspondenceFamily.keep_proj HeckeActionOperad.algebraEmbedding (moduleFamilyProj k)
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _))

/-- The half-twisted sheaves among all, over the operators. -/
abbrev colourInclusion (k H : Type u) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] :
    pullback (automorphicFamily.proj k H X) (nerveMap HeckeActionOperad.algebraPart.{u + 1}) ⟶
      pullback (localProjection k H X) (nerveMap HeckeActionOperad.algebraPart.{u + 1}) :=
  pullback.map _ _ _ _ (automorphicFamily k H X).ι (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans rfl) ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The half-twisted sheaves are among all. -/
theorem mono_colourInclusion (k H : Type u) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] :
    Mono (colourInclusion k H X) := by
  have h₁ : colourInclusion k H X ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (automorphicFamily k H X).ι := pullback.lift_fst _ _ _
  have h₂ : colourInclusion k H X ≫ pullback.snd _ _ = pullback.snd _ _ ≫ 𝟙 _ :=
    pullback.lift_snd _ _ _
  refine ⟨fun a b h => pullback.hom_ext ((cancel_mono (automorphicFamily k H X).ι).1 ?_) ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) h₁.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) h).trans
        ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) h₁).trans
          (Category.assoc _ _ _).symm)))))
  · have h₂' := h₂.trans (Category.comp_id _)
    exact (congrArg (a ≫ ·) h₂'.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.snd _ _) h).trans ((Category.assoc _ _ _).trans
        (congrArg (b ≫ ·) h₂'))))

/-- Restriction to colours followed by the inclusion is restriction of all sheaves. -/
theorem keepColours_comp_colourInclusion :
    pullback.lift (globalAutomorphicFamily.keepColours χ hχ)
        (globalAutomorphicFamily.proj χ hχ) (globalAutomorphicFamily.keepColours_proj χ hχ) ≫
      colourInclusion k H X =
      (globalAutomorphicFamily χ hχ).ι ≫ heckeSheavesLift χ hχ := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (pullback.lift_fst_assoc _ _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact (Subcomplex.lift_ι _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (pullback.lift_snd_assoc _ _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact (Category.comp_id _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm)

/-- Negation on the curve passes along an invertible edge of sections over a tuple. -/
theorem isHalfTwistedOnCurve_toFibre {σ₀ : ComposableArrows HeckeActionOperad.{u + 1} 0}
    {v v' : (vertexSections (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
      (moduleFamilyProj k) σ₀) _⦋0⦌} (γ : Edge v v') (hγ : Nonempty γ.InvStruct)
    (h : IsHalfTwistedOnCurve χ hχ ((toFibre _ _ _ σ₀).app _ v).1) :
    IsHalfTwistedOnCurve χ hχ ((toFibre _ _ _ σ₀).app _ v').1 := by
  change ∀ e : (partPoints (globalOperations χ hχ) (constantChain σ₀ 0)) _⦋1⦌, _
  intro e hq hr
  let Φ := vertexFamily (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k) σ₀
  have hΦ := whiskerLeft_vertexFamily_comp (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k) σ₀
    (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at hΦ
  have hd : (partPoints (globalOperations χ hχ) (constantChain σ₀ 0)).δ 0 e =
      (partPoints (globalOperations χ hχ) (constantChain σ₀ 0)).δ 1 e := by
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
    · rw [δ_naturality_apply, δ_naturality_apply]
      exact (congrArg _ hq).trans (δ_comp_σ_self_apply (i := (0 : Fin 1)) _)
    · rw [δ_naturality_apply, δ_naturality_apply]
      exact IsGlobalNegationLoop.ends_eq χ hχ hr
  have hF := h e hq hr
  obtain ⟨I⟩ := hγ
  have key : ∀ {a : (vertexSections (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
      (moduleFamilyProj k) σ₀) _⦋0⦌} (P' : _ → Prop),
      P' ((toFibre _ _ _ σ₀).app _ a).1.2.1 ↔
        P' (lift (𝟙 (partPoints (globalOperations χ hχ) (constantChain σ₀ 0))) (SSet.const a) ≫
          Φ) :=
    fun {a} P' => Iff.of_eq (congrArg P' (toFibre_app_vertex a))
  let Q := fun f : partPoints (globalOperations χ hχ) (constantChain σ₀ 0) ⟶ moduleFamily k =>
    Prestack.IsNegationEdge
      ((pullback.snd _ _ ≫ pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ)
          (toAnimated k)).app _
        ((partPoints (globalOperations χ hχ) (constantChain σ₀ 0)).δ 1 e))
      (f.app _ ((partPoints (globalOperations χ hχ) (constantChain σ₀ 0)).δ 1 e)) (f.app _ e)
  refine (key Q).2 (isNegationEdge_lift_const Φ _ ?_ hd γ ⟨I.ofEq rfl⟩ ?_ ((key Q).1 hF))
  · have := congrArg (· ≫ fst _ _) hΦ
    simp only [moduleFamilyProj, Category.assoc, lift_fst, partPoints.base] at this
    exact this
  · exact vertexFamily_app_pointed (lift_snd _ _) _ _

/-- Restriction of all sheaves to colours is an inner fibration when sections extend from the
parts over inner horns. -/
theorem innerFibration_heckeSheavesLift [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
    (hp : IsCoCartesianFibration (moduleFamilyProj k))
    (hg : ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last (n + 2) →
      ∀ σ : ComposableArrows HeckeActionOperad.{u + 1} (n + 2),
        ExtendsFromParts (globalOperations χ hχ)
          (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
          (moduleFamilyProj k) σ Λ[n + 2, i])
    (hl : ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last (n + 2) →
      ∀ σ : ComposableArrows FactorisationOperad.{u + 1} (n + 2),
        ExtendsFromParts (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
            automorphicPoints.toOperation k H X)
          (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))
          (moduleFamilyProj k) σ Λ[n + 2, i]) :
    InnerFibration (heckeSheavesLift χ hχ) :=
  haveI := mono_keptColourDgPoints χ hχ
  innerFibration_keep HeckeActionOperad.algebraEmbedding (moduleFamilyProj k)
    (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) hp
    hg hl

/-- **Restriction to colours is an inner fibration** over the base change when it is one for all
sheaves. -/
theorem innerFibration_keepColours
    [InnerFibration (heckeSheavesLift χ hχ)] :
    InnerFibration (pullback.lift (globalAutomorphicFamily.keepColours χ hχ)
      (globalAutomorphicFamily.proj χ hχ) (globalAutomorphicFamily.keepColours_proj χ hχ)) := by
  have := mono_colourInclusion k H X
  have : InnerFibration (globalAutomorphicFamily χ hχ).ι := innerFibration_fullSubcomplex_ι _
  have : InnerFibration (pullback.lift (globalAutomorphicFamily.keepColours χ hχ)
      (globalAutomorphicFamily.proj χ hχ) (globalAutomorphicFamily.keepColours_proj χ hχ) ≫
        colourInclusion k H X) :=
    ⟨(keepColours_comp_colourInclusion χ hχ).symm ▸
      innerFibrations.comp_mem (globalAutomorphicFamily χ hχ).ι _
        InnerFibration.mem InnerFibration.mem⟩
  exact innerFibration_of_comp_mono _ (colourInclusion k H X)

/-- **Restriction to colours is fibred in isofibrations** over the base change. -/
theorem isIsofibration_fibreMap_keepColours [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
    (hp : IsCoCartesianFibration (moduleFamilyProj k))
    [InnerFibration (globalProjection χ hχ)] [hL : InnerFibration (localProjection k H X)]
    [InnerFibration (heckeSheavesLift χ hχ)]
    (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌) :
    InfinityCat.IsIsofibration
      (fibreMap (pullback.lift (globalAutomorphicFamily.keepColours χ hχ)
        (globalAutomorphicFamily.proj χ hχ) (globalAutomorphicFamily.keepColours_proj χ hχ))
        (pullback.lift_snd _ _ _) s) := by
  have := mono_keptColourDgPoints χ hχ
  have := mono_colourInclusion k H X
  have := hp.1
  obtain ⟨hqA, -, -, hlift⟩ := isIsofibration_fibreMap_keep HeckeActionOperad.algebraEmbedding
    (moduleFamilyProj k) (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ)
    (pullback.lift_snd _ _ _) hp s
  have hA : InnerFibration (globalAutomorphicFamily.proj χ hχ) := by
    have : InnerFibration (globalAutomorphicFamily χ hχ).ι := innerFibration_fullSubcomplex_ι _
    exact ⟨innerFibrations.comp_mem _ _ InnerFibration.mem InnerFibration.mem⟩
  have hB : InnerFibration (automorphicFamily.proj k H X) := by
    have : InnerFibration (automorphicFamily k H X).ι := innerFibration_fullSubcomplex_ι _
    exact ⟨innerFibrations.comp_mem (automorphicFamily k H X).ι (localProjection k H X)
      InnerFibration.mem hL.mem⟩
  have := innerFibration_keepColours χ hχ
  have hB' : InnerFibration (pullback.snd (automorphicFamily.proj k H X)
      (nerveMap HeckeActionOperad.algebraPart.{u + 1})) :=
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hB.mem⟩
  set F := pullback.lift (globalAutomorphicFamily.keepColours χ hχ)
    (globalAutomorphicFamily.proj χ hχ) (globalAutomorphicFamily.keepColours_proj χ hχ)
  refine ⟨inferInstance, inferInstance, ?_, fun x y f hf => ?_⟩
  · have key : ∀ {q : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶ nerve HeckeActionOperad}
        (h : F ≫ pullback.snd _ _ = q), InnerFibration (fibreMap F h s) := by
      rintro q rfl
      exact innerFibration_fibreMap _ F s
    exact key _
  -- the edge among all sheaves
  let jA : (fibre (globalAutomorphicFamily.proj χ hχ) s : SSet.{u + 1}) ⟶
      tupleFibre (globalOperations χ hχ)
        (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
        (moduleFamilyProj k) s :=
    fibreMap (globalAutomorphicFamily χ hχ).ι rfl s
  let m := colourInclusion k H X
  let jB := fibreMap m ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) s
  have hj : fibreMap F (pullback.lift_snd _ _ _) s ≫ jB = jA ≫
      fibreMap (heckeSheavesLift χ hχ) (pullback.lift_snd _ _ _) s :=
    fibreMap_square _ _ _ _ (keepColours_comp_colourInclusion χ hχ) s
  have hn : ∀ {d : SimplexCategoryᵒᵖ} (z : (fibre (globalAutomorphicFamily.proj χ hχ) s :
      SSet.{u + 1}).obj d), _ = _ :=
    fun z => ConcreteCategory.congr_hom (NatTrans.congr_app hj _) z
  obtain ⟨I⟩ := hf
  obtain ⟨x', e, ⟨J⟩, hef⟩ := hlift (jA.app _ x) (jB.app _ y) ((f.map jB).ofEq (hn x) rfl)
    ⟨(I.map jB).ofEq rfl⟩
  -- its end is half-twisted
  obtain ⟨v, hv⟩ := exists_toFibre_eq (jA.app _ x)
  obtain ⟨v', rfl⟩ := exists_toFibre_eq x'
  obtain ⟨γ, hγ, -⟩ := exists_toFibre_homMk_eq (e.ofEq hv.symm rfl) ⟨J.ofEq rfl⟩
  have hxA : IsHalfTwistedOnCurve χ hχ (jA.app _ x).1 ∧
      IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ (jA.app _ x).1) := by
    have h := x.1.2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h
  let x'' := (toFibre (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
    (moduleFamilyProj k) s).app _ v'
  have hkeep : IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x''.1) := by
    have h₁ : (heckeSheavesLift χ hχ).app _ x''.1 = (colourInclusion k H X).app _ y.1 :=
      congrArg Subtype.val ((congrArg _ e.tgt_eq.symm).trans ((δ_naturality_apply _ 0
        e.edge).trans ((congrArg _ hef).trans ((f.map jB).ofEq (hn x) rfl).tgt_eq)))
    have k₁ : heckeSheavesLift χ hχ ≫ pullback.fst _ _ =
        correspondenceFamily.keep HeckeActionOperad.algebraEmbedding (moduleFamilyProj k)
          (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ)
          (pullback.lift_snd _ _ _) := pullback.lift_fst _ _ _
    have k₂ : colourInclusion k H X ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ (automorphicFamily k H X).ι := pullback.lift_fst _ _ _
    have h₂ := (ConcreteCategory.congr_hom (NatTrans.congr_app k₁ _) x''.1).symm.trans
      ((congrArg ((pullback.fst (localProjection k H X)
        (nerveMap HeckeActionOperad.algebraPart.{u + 1})).app (op ⦋0⦌)) h₁).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app k₂ _) y.1))
    have h₃ := ((pullback.fst (automorphicFamily.proj k H X)
      (nerveMap HeckeActionOperad.algebraPart.{u + 1})).app _ y.1).2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at h₃
    exact Eq.mpr (congrArg IsHalfTwisted h₂) h₃
  have hx' : IsHalfTwistedOnCurve χ hχ x''.1 :=
    isHalfTwistedOnCurve_toFibre χ hχ γ hγ (hv.symm ▸ hxA.1)
  -- the lift in the automorphic family
  let E₀ := e.map (fibre (correspondenceFamily.proj (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
    (moduleFamilyProj k)) s).ι
  have hmem : e.edge.1 ∈ (globalAutomorphicFamily χ hχ).obj _ :=
    mem_fullSubcomplex_of_edge E₀ hxA ⟨hx', hkeep⟩
  let a : (fibre (globalAutomorphicFamily.proj χ hχ) s : SSet.{u + 1}) _⦋1⦌ :=
    ⟨⟨e.edge.1, hmem⟩, e.edge.2⟩
  let d : Edge x ((fibre (globalAutomorphicFamily.proj χ hχ) s : SSet.{u + 1}).δ 0 a) :=
    Edge.mk a (Subtype.ext (Subtype.ext (congrArg Subtype.val e.src_eq :))) rfl
  refine ⟨_, d, IsCoCartesianEdge.invStruct_fibre d ?_, Subtype.ext ?_⟩
  · have hi : InfinityCat.IsInvertibleEdge (Edge.mk' a.1) := by
      refine isInvertibleEdge_fullSubcomplex a.1 ?_
      exact isInvertibleEdge_of_edge_eq (f := E₀) rfl
        ⟨(J.map _).inv, (J.map _).inv, ⟨(J.map _).homInvId⟩, ⟨(J.map _).invHomId⟩⟩
    have : Quasicategory (globalAutomorphicFamily χ hχ : SSet.{u + 1}) :=
      quasicategory_of_innerFibration (globalAutomorphicFamily.proj χ hχ)
    obtain ⟨K⟩ := InfinityCat.IsInvertibleEdge.nonempty_invStruct hi
    exact isCoCartesianEdge_of_isInvertibleEdge hA (Edge.mk' a.1) ⟨K.ofEq rfl⟩
  · have : Mono jB := by
      have : Mono m := mono_colourInclusion k H X
      have : jB ≫ (fibre _ s).ι = (fibre _ s).ι ≫ m := Subcomplex.lift_ι _ _
      exact mono_of_mono_fac this
    exact congrArg Subtype.val ((mono_iff_injective (jB.app _)).1 inferInstance
      ((hn a).trans (hef.trans rfl)))

end LanglandsSpectral
