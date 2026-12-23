import Canon.Lemmas.InfinityCat.CatElements.EdgeTransport
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.TraceFunctor.Cone

/-!
# Classifying equivalences move along transformations of diagrams

A fibration classified by a diagram is classified by every diagram with an invertible
transformation to it, and over each vertex the two classifications differ by the component of the
transformation.

## Main results

* `InfinityCat.areNaturallyEquivalentOver_functor_comp_of_isInvertibleEdge`.
* `InfinityCat.IsClassifyingEquivalence.exists_of_transformation`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

variable {B K X : SSet.{u}}

/-- Invertible edges that become degenerate give functors that commute with every map to a
fibration over the smaller base. -/
theorem areNaturallyEquivalentOver_functor_comp_of_isInvertibleEdge [Quasicategory B]
    (p : SSet.uliftFunctor.{u + 1, u}.obj B ⟶ CatInfty.{u}) {q : X ⟶ K} [InnerFibration q]
    (c : B ⟶ K) (π : catElements p ⟶ X) (hπ : π ≫ q = catElements.proj p ≫ c)
    {s t : B _⦋0⦌} (a : Edge s t) (hi : B.IsInvertibleEdge a.edge)
    (ha : c.app _ a.edge = K.σ 0 (c.app _ s)) :
    AreNaturallyEquivalentOver q (catElements.inclusion p s ≫ π)
      ((CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj B) (ULift.up a.edge)
        (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)).map p)).hom ≫
          catElements.inclusion p t ≫ π) := by
  suffices key : ∀ σ : B _⦋1⦌, B.IsInvertibleEdge σ → c.app _ σ = K.σ 0 (c.app _ (B.δ 1 σ)) →
      AreNaturallyEquivalentOver q (catElements.inclusion p (B.δ 1 σ) ≫ π)
        ((CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj B)
          (x₀ := ULift.up (B.δ 1 σ)) (x₁ := ULift.up (B.δ 0 σ)) (ULift.up σ) rfl rfl).map p)).hom ≫
            catElements.inclusion p (B.δ 0 σ) ≫ π) by
    obtain ⟨σ, rfl, rfl⟩ := a
    exact key σ hi ha
  intro σ hi ha
  let h := edgeTransport p σ ≫ π
  have hT := isCoCartesianTransformation_edgeTransport p σ
  have hp := isCoCartesianFibration_catElementsProj p
  have e : edgeTransport p σ ≫ catElements.proj p = snd _ _ ≫ SSet.yonedaEquiv.symm σ := hT.1
  have hh : h ≫ q = fst _ _ ≫ SSet.const (c.app _ (B.δ 1 σ)) := by
    rw [Category.assoc, hπ, reassoc_of% e, SSet.yonedaEquiv_symm_comp, ha,
      ← SSet.yonedaEquiv_const_one, Equiv.symm_apply_apply, comp_const, comp_const]
  have := hp.1
  have : Quasicategory (catElements p) := quasicategory_of_innerFibration (catElements.proj p)
  have hinv : IsInvertibleTransformation h := fun k => by
    have hk := IsCoCartesianEdge.isInvertibleEdge_of_base hp.1
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ edgeTransport p σ))) (hT.2 k)
      (by
        refine (congrArg B.IsInvertibleEdge ?_).mpr hi
        change (catElements.proj p).app _ _ = σ
        refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
        rw [Category.assoc, e, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply])
    refine isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map π) ?_
      (((isInvertibleEdge_iff_edge _).2 hk).map π)
    exact (SSet.yonedaEquiv_comp _ π).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
  refine areNaturallyEquivalentOver_of_transformation h ?_ ?_ ?_ hinv
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ π) (ι₀_edgeTransport p σ))
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π) (ι₁_edgeTransport p σ)).trans ?_)
    rfl
  · refine hh.trans (congrArg (fst _ _ ≫ ·) ?_)
    refine Eq.symm ((congrArg (· ≫ q) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ π) (ι₀_edgeTransport p σ))).symm).trans ?_)
    rw [Category.assoc, hh, ← Category.assoc, ι₀_fst, Category.id_comp]

/-- **A classified fibration is classified by every diagram equivalent to the given one**, the
classifications differing over each vertex by the component of the transformation. -/
theorem IsClassifyingEquivalence.exists_of_transformation [Quasicategory K]
    {p p' : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {q : X ⟶ K}
    {f' : catElements p' ⟶ X} (hf' : IsClassifyingEquivalence p' q f')
    (H : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶ CatInfty.{u}) (h₀ : ι₀ ≫ H = p)
    (h₁ : ι₁ ≫ H = p') (hH : IsInvertibleTransformation H) :
    ∃ f : catElements p ⟶ X, IsClassifyingEquivalence p q f ∧
      ∀ (k : K _⦋0⦌) (e : Edge (p.app _ ⟨k⟩) (p'.app _ ⟨k⟩)),
        e.edge = SSet.yonedaEquiv (lift
          (SSet.const (⟨k⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K) _⦋0⦌)) (𝟙 Δ[1]) ≫ H) →
        AreNaturallyEquivalentOver q (catElements.inclusion p k ≫ f)
          ((CatInfty.functor e).hom ≫ catElements.inclusion p' k ≫ f') := by
  have hq := hf'.1
  have := hq.1
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  have := quasicategory_tensorObj coherentIso.{u} K
  let L := SSet.uliftFunctor.{u + 1, u}.obj K
  let V : Δ[1] ⊗ L ⟶ CatInfty.{u} := (β_ _ _).hom ≫ H
  obtain ⟨G, -, hG⟩ := exists_extension_coherentIso (⊥ : L.Subcomplex)
    { app := fun d => ↾fun x => x.2.2.elim
      naturality := fun d d' g => by ext x; exact x.2.2.elim } V
    (by ext d x; exact x.2.2.elim) fun k => by
      have hk := (isInvertibleEdge_iff_edge _).1 (hH k)
      refine (congrArg CatInfty.IsInvertibleEdge (congrArg SSet.yonedaEquiv ?_)).mp hk
      change _ = lift (𝟙 Δ[1]) (SSet.const k) ≫ (β_ _ _).hom ≫ H
      rw [lift_braiding_hom_assoc]
  let P := coherentIsoTensorUlift K ≫ G
  let e : coherentIso.{u} _⦋0⦌ → (K ⟶ coherentIso.{u} ⊗ K) := fun x => lift (SSet.const x) (𝟙 K)
  have hp : SSet.uliftFunctor.{u + 1, u}.map (e coherentIso.x₀) ≫ P = p := by
    rw [← Category.assoc, uliftMap_lift_const_comp, ← forwardEdge_app_vertex.1,
      lift_const_forwardEdge_comp 0 G H hG]
    exact h₀
  have hp' : SSet.uliftFunctor.{u + 1, u}.map (e coherentIso.x₁) ≫ P = p' := by
    rw [← Category.assoc, uliftMap_lift_const_comp, ← forwardEdge_app_vertex.2,
      lift_const_forwardEdge_comp 1 G H hG]
    exact h₁
  subst hp hp'
  have hJ := isCoCartesianFibration_catElementsProj P
  have sq := fun x => isPullback_elementsPull CatObj.forget (e x) P
  have he₀ : IsEquivalence (e coherentIso.x₀) := isEquivalence_coherentIso_start
  obtain ⟨-, -, g₀, hg₀, hg₀'⟩ := id he₀
  have hg : AreNaturallyEquivalent g₀ (snd coherentIso.{u} K) := by
    have h := (hg₀'.comp_right (snd coherentIso.{u} K)).symm
    exact (by simpa [e] using h : AreNaturallyEquivalent (snd coherentIso.{u} K) g₀).symm
  have hsnd : IsEquivalence (snd coherentIso.{u} K) := IsEquivalence.of_areNaturallyEquivalent
    ⟨inferInstance, inferInstance, e coherentIso.x₀, hg₀'.symm, hg₀.symm⟩ hg
  have hid : e coherentIso.x₁ ≫ snd coherentIso.{u} K = 𝟙 K := lift_snd _ _
  have he₁ : IsEquivalence (e coherentIso.x₁) := hsnd.of_comp_right
    ((congrArg IsEquivalence hid).mpr (isEquivalence_of_isIso (𝟙 K)))
  -- the projection followed by the other end
  have hgg : AreNaturallyEquivalent (𝟙 (coherentIso.{u} ⊗ K : SSet.{u}))
      (snd coherentIso.{u} K ≫ e coherentIso.x₁) := by
    obtain ⟨-, -, g₁, -, hg₁⟩ := id he₁
    have h := (hg₁.comp_right (snd coherentIso.{u} K)).symm
    have h' : AreNaturallyEquivalent (snd coherentIso.{u} K) g₁ := by simpa [e] using h
    exact hg₁.symm.trans (h'.symm.comp_right (e coherentIso.x₁))
  let p₀ := SSet.uliftFunctor.{u + 1, u}.map (e coherentIso.x₀) ≫ P
  let p₁ := SSet.uliftFunctor.{u + 1, u}.map (e coherentIso.x₁) ≫ P
  let P₀ : catElements p₀ ⟶ catElements P := elementsPull CatObj.forget (e coherentIso.x₀) P
  let P₁ : catElements p₁ ⟶ catElements P := elementsPull CatObj.forget (e coherentIso.x₁) P
  have sq₀ : IsPullback P₀ (catElements.proj p₀) (catElements.proj P) (e coherentIso.x₀) :=
    sq coherentIso.x₀
  have sq₁ : IsPullback P₁ (catElements.proj p₁) (catElements.proj P) (e coherentIso.x₁) :=
    sq coherentIso.x₁
  obtain ⟨ht₁, j, hj, hje⟩ := hJ.exists_isEquivalence_lift_of_isPullback sq₁ he₁ hgg
  obtain ⟨ht₀, -⟩ := hJ.exists_isEquivalence_lift_of_isPullback sq₀ he₀ hg₀'.symm
  have hp₁ := isCoCartesianFibration_catElementsProj p₁
  have := hp₁.1
  have : Quasicategory (catElements p₁) := quasicategory_of_innerFibration (catElements.proj p₁)
  have hw₁ : P₁ ≫ catElements.proj P = catElements.proj p₁ ≫ e coherentIso.x₁ :=
    sq₁.w
  have hφ : (P₁ ≫ j) ≫ catElements.proj p₁ = catElements.proj p₁ := by
    rw [Category.assoc]
    refine ((congrArg (P₁ ≫ ·) hj).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) hw₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hid).trans (Category.comp_id _))))
  obtain ⟨-, -, s, hs, -, hs₁, -⟩ := CatTransfer.exists_inverse_preserving hp₁ hp₁
    ((ht₁.comp hje).isEquivalenceOver hp₁ hp₁ hφ)
  have hs₁' : IsEquivalence s := (ht₁.comp hje).of_comp_left
    ((isEquivalence_of_isIso (𝟙 _)).of_areNaturallyEquivalent hs₁.areNaturallyEquivalent)
  let π : catElements P ⟶ X := j ≫ s ≫ f'
  have hπ : π ≫ q = catElements.proj P ≫ snd _ _ := by
    refine (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) ?_).trans hj)
    exact (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hf'.2.1).trans hs)
  have hf₀ : (P₀ ≫ π) ≫ q = catElements.proj _ := by
    rw [Category.assoc, hπ]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) sq₀.w).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans (Category.comp_id _))))
  have : Quasicategory X := quasicategory_of_innerFibration q
  have hf₁ := hf'.2.isEquivalence (X := catElements p₁)
  refine ⟨P₀ ≫ π, ⟨hq, (ht₀.comp (hje.comp (hs₁'.comp hf₁))).isEquivalenceOver
    (isCoCartesianFibration_catElementsProj _) hq hf₀⟩, fun k f hf => ?_⟩
  -- over the edge between the ends at `k`
  let σ : (coherentIso.{u} ⊗ K : SSet.{u}) _⦋1⦌ :=
    (forwardEdge.{u}.app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))), K.σ 0 k)
  let a : Edge ((e coherentIso.x₀).app _ k) ((e coherentIso.x₁).app _ k) :=
    Edge.mk σ (Prod.ext (coherentIso_ext fun l => by fin_cases l; rfl) (δ_comp_σ_succ_apply 0 k))
      (Prod.ext (coherentIso_ext fun l => by fin_cases l; rfl) (δ_comp_σ_self_apply 0 k))
  have key := areNaturallyEquivalentOver_functor_comp_of_isInvertibleEdge P (snd _ _) π hπ a
    (isInvertibleEdge_mk (isInvertibleEdge_coherentIso _) (isInvertibleEdge_σ k)) rfl
  have hx : ∀ x, catElements.inclusion P ((e x).app _ k) =
      catElements.inclusion (SSet.uliftFunctor.{u + 1, u}.map (e x) ≫ P) k ≫
        elementsPull CatObj.forget (e x) P := fun x =>
    (inclusion_comp_elementsPull P (e x) k).symm
  have hfun : (Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj (coherentIso.{u} ⊗ K))
      (ULift.up a.edge) (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)).map P = f := by
    refine Edge.ext (Eq.trans ?_ hf.symm)
    change G.app _ ((coherentIsoTensorUlift K).app _ ⟨σ⟩) = _
    refine (congrArg (G.app _) (Prod.ext (coherentIso_ext fun l => ?_) rfl :
      (coherentIsoTensorUlift K).app _ ⟨σ⟩ = (forwardEdge.{u + 1} ▷ L).app _
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})), L.σ 0 ⟨k⟩))).trans ?_
    · fin_cases l <;> rfl
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hG _) _).trans ?_
    exact congrArg (H.app _) (Prod.ext (const_app_one (A := (Δ[1] : SSet.{u + 1}))
      (K := L) ⟨k⟩ (SSet.yonedaEquiv (𝟙 _))).symm rfl)
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right f' hf'.2.1
    (CatTransfer.areNaturallyEquivalentOver_comp_left
      (catElements.inclusion p₁ k) (CatTransfer.areNaturallyEquivalentOver_symm hp₁ hs₁))
  rw [hfun, hx, hx] at key
  simp only [Category.assoc] at key h₂
  rw [Category.id_comp] at h₂
  exact CatTransfer.areNaturallyEquivalentOver_trans hq key
    (CatTransfer.areNaturallyEquivalentOver_comp_left _ h₂)

end InfinityCat
