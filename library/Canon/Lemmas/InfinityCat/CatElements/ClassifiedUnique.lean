import Canon.Lemmas.InfinityCat.CatElements.ClassifiedEdge
import Canon.Lemmas.InfinityCat.CatElements.ClassifiedSystems
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedFamily
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.LeftStraighten.FamilyCategory
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.InfinityCat.Straightening.CylinderEnds

/-!
# Maps of classified fibrations come from transformations of their diagrams

Let two diagrams over `K` classify two coCartesian fibrations and let `g` be a map over `K`
between these that preserves coCartesian edges.  The cylinder of `g` is a coCartesian family over
`K ⊗ Δ[1]`, and systems of transports on it that extend those of the two ends give a
transformation of the diagrams whose components are `g` on the fibres.

## Main results

* `InfinityCat.exists_transformation_of_isClassifyingEquivalence`: the transformation.
* `InfinityCat.isInvertibleEdge_of_areNaturallyEquivalentOver`: a component is invertible when
  `g` is an equivalence over `K`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat.LeftStraighten InfinityCat.Straightening InfinityCat.SystemTransports

namespace InfinityCat

variable {K X X' : SSet.{u}}

/-- Systems on the two ends of a family over a cylinder extend to systems on the family. -/
theorem exists_isSystemsOn_ends {E : Family (K ⊗ Δ[1] : SSet.{u})} (hE : Straightening.IsCoCartesianFamily E)
    {L₀ L₁ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ coCartesianSystems (Δ[0] : SSet.{u})}
    (h₀ : IsSystemsOn (E.pull ι₀) L₀) (h₁ : IsSystemsOn (E.pull ι₁) L₁) :
    ∃ L, SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ L = L₀ ∧
      SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ L = L₁ ∧ IsSystemsOn E L := by
  let M : SSet.uliftFunctor.{u + 1, u}.obj (twoCopies K) ⟶
      coCartesianSystems (Δ[0] : SSet.{u}) :=
    { app := fun d => ↾fun b => match b.down with
        | Sum.inl a => L₀.app d ⟨a⟩
        | Sum.inr a => L₁.app d ⟨a⟩
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun b => by
        rcases b with ⟨b | b⟩
        · exact NatTrans.naturality_apply L₀ θ
            (⟨b⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d)
        · exact NatTrans.naturality_apply L₁ θ
            (⟨b⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d) }
  have hM : IsSystemsOn (E.pull (twoCopies.ends K)) M := fun e b => by
    rcases b with b | b
    · refine (h₀ e b).trans ((Family.pull_pull E _ _).trans ((congrArg E.pull ?_).trans
        (Family.pull_pull E _ _).symm))
      rw [Category.assoc, Category.assoc, ← twoCopies.inl_ends,
        ← Category.assoc (SSet.yonedaEquiv.symm b), SSet.yonedaEquiv_symm_comp]
      rfl
    · refine (h₁ e b).trans ((Family.pull_pull E _ _).trans ((congrArg E.pull ?_).trans
        (Family.pull_pull E _ _).symm))
      rw [Category.assoc, Category.assoc, ← twoCopies.inr_ends,
        ← Category.assoc (SSet.yonedaEquiv.symm b), SSet.yonedaEquiv_symm_comp]
      rfl
  obtain ⟨L, hL, hLs⟩ := exists_isSystemsOn_extension (twoCopies.ends K) hE hM
  refine ⟨L, ?_, ?_, hLs⟩
  · rw [← twoCopies.inl_ends, SSet.uliftFunctor.map_comp, Category.assoc, hL]
    rfl
  · rw [← twoCopies.inr_ends, SSet.uliftFunctor.map_comp, Category.assoc, hL]
    rfl

/-- **A map of classified fibrations comes from a transformation of the diagrams.** -/
theorem exists_transformation_of_isClassifyingEquivalence [Quasicategory K]
    {p p' : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {q : X ⟶ K} {q' : X' ⟶ K}
    {f : catElements p ⟶ X} {f' : catElements p' ⟶ X'} (hf : IsClassifyingEquivalence p q f)
    (hf' : IsClassifyingEquivalence p' q' f') (g : X ⟶ X') (hg : g ≫ q' = q)
    (hgc : ∀ a, IsCoCartesianEdge q a → IsCoCartesianEdge q' (g.app _ a)) :
    ∃ H : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶ CatInfty.{u}, ι₀ ≫ H = p ∧ ι₁ ≫ H = p' ∧
      ∀ (k : K _⦋0⦌) (e : Edge (p.app _ ⟨k⟩) (p'.app _ ⟨k⟩)),
        e.edge = SSet.yonedaEquiv (lift
          (SSet.const (⟨k⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K) _⦋0⦌)) (𝟙 Δ[1]) ≫ H) →
        AreNaturallyEquivalentOver q' (catElements.inclusion p k ≫ f ≫ g)
          ((CatInfty.functor e).hom ≫ catElements.inclusion p' k ≫ f') := by
  have hq := hf.1
  have hq' := hf'.1
  have := hq'.1
  -- systems on the two diagrams and their classifying maps
  obtain ⟨E₀, L₀, hE₀, hL₀, rfl⟩ := exists_systemsOn_of_diagram p
  obtain ⟨E₁, L₁, hE₁, hL₁, rfl⟩ := exists_systemsOn_of_diagram p'
  obtain ⟨f₀, hf₀, hv₀⟩ := exists_isClassifyingEquivalence_ofSystems hE₀ hL₀
  obtain ⟨f₁, hf₁, hv₁⟩ := exists_isClassifyingEquivalence_ofSystems hE₁ hL₁
  have hp₀ := isCoCartesianFibration_catElementsProj (L₀ ≫ systemsToCatInfty)
  have hp₁ := isCoCartesianFibration_catElementsProj (L₁ ≫ systemsToCatInfty)
  have := hE₁.1
  obtain ⟨-, -, s₀, hs₀, hs₀c, hs₀u, -⟩ := CatTransfer.exists_inverse_preserving hp₀ hE₀ hf₀.2
  obtain ⟨hf₁p, hf₁c, s₁, hs₁, hs₁c, hs₁u, -⟩ :=
    CatTransfer.exists_inverse_preserving hp₁ hE₁ hf₁.2
  obtain ⟨hfp, hfc, -⟩ := CatTransfer.exists_inverse_preserving hp₀ hq hf.2
  obtain ⟨hf'p, hf'c, s', hs', hs'c, -, hs'u⟩ :=
    CatTransfer.exists_inverse_preserving hp₁ hq' hf'.2
  -- the map between the two families
  let a : E₀.total ⟶ X' := s₀ ≫ f ≫ g
  have ha : a ≫ q' = E₀.proj := by
    simp only [a, Category.assoc, hg, hfp, hs₀]
  let χ : E₀.total ⟶ E₁.total := a ≫ s' ≫ f₁
  have hχ : χ ≫ E₁.proj = E₀.proj := by
    simp only [χ, Category.assoc, hf₁p, hs', ha]
  obtain ⟨E, h₀, h₁, π, hE, hπ, hπc, hπ₀, hπ₁⟩ := exists_family_of_hom hE₀ hE₁
    (Family.Hom.ofTotalMap χ hχ) fun b hb => by
      rw [totalMap_ofTotalMap]
      exact hf₁c _ (hs'c _ (hgc _ (hfc _ (hs₀c b hb))))
  rw [totalMap_ofTotalMap] at hπ₀
  -- its map to the target fibration
  let b : E₁.total ⟶ X' := s₁ ≫ f'
  have hb : b ≫ q' = E₁.proj := by simp only [b, Category.assoc, hf'p, hs₁]
  have hχb : AreNaturallyEquivalentOver q' (χ ≫ b) a := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_right f' hf'p
      (CatTransfer.areNaturallyEquivalentOver_comp_left (a ≫ s')
        (CatTransfer.areNaturallyEquivalentOver_symm hp₁ hs₁u))
    have h' := CatTransfer.areNaturallyEquivalentOver_comp_left a hs'u
    simp only [Category.assoc, Category.comp_id] at h h'
    simp only [χ, b, Category.assoc]
    exact CatTransfer.areNaturallyEquivalentOver_trans hq' h h'
  subst h₀ h₁
  rw [eqToHom_refl, Category.id_comp] at hπ₀
  rw [eqToHom_refl] at hπ₁
  obtain ⟨L, hLa, hLb, hL⟩ := exists_isSystemsOn_ends hE hL₀ hL₁
  subst hLa hLb
  have : Quasicategory (Δ[1] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex 1
  have : Quasicategory (K ⊗ Δ[1] : SSet.{u}) := quasicategory_tensorObj _ _
  obtain ⟨f'', hf'', hv⟩ := exists_isClassifyingEquivalence_ofSystems hE hL
  refine ⟨(Family.uliftTensorIso K ⦋1⦌).hom ≫ L ≫ systemsToCatInfty, rfl, rfl, fun k e he => ?_⟩
  let σ : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]))
  let α : Edge ((ι₀ : K ⟶ K ⊗ Δ[1]).app _ k) ((ι₁ : K ⟶ K ⊗ Δ[1]).app _ k) :=
    Edge.mk σ
      ((congrArg _ (congrArg SSet.yonedaEquiv (Category.comp_id _)).symm).trans
        ((δ_one_component (𝟙 _) k).trans rfl))
      ((congrArg _ (congrArg SSet.yonedaEquiv (Category.comp_id _)).symm).trans
        ((δ_zero_component (𝟙 _) k).trans rfl))
  have key := hf''.areNaturallyEquivalentOver_functor_comp hq' (fst K Δ[1]) (π ≫ b)
    (by rw [Category.assoc, hb, hπ]) (fun z hz => by
      exact hf'c _ (hs₁c _ (hπc z hz))) α (by
      change σ.1 = _
      exact (SSet.yonedaEquiv_const_one k))
  -- the ends
  have hend : ∀ (i : K ⟶ K ⊗ Δ[1])
      (hi : IsSystemsOn (E.pull i) (SSet.uliftFunctor.{u + 1, u}.map i ≫ L))
      (fi : catElements (SSet.uliftFunctor.{u + 1, u}.map i ≫ L ≫ systemsToCatInfty) ⟶
        (E.pull i).total) (_ : i ≫ fst K Δ[1] = 𝟙 K),
      AreNaturallyEquivalentOver (E.pull i).proj
        ((DiagramTransports.ofSystems hi).vertexMap k)
        (catElements.inclusion (SSet.uliftFunctor.{u + 1, u}.map i ≫ L ≫ systemsToCatInfty) k ≫
          fi) →
      AreNaturallyEquivalentOver q'
        (catElements.inclusion (L ≫ systemsToCatInfty) (i.app _ k) ≫ f'' ≫ π ≫ b)
        (catElements.inclusion (SSet.uliftFunctor.{u + 1, u}.map i ≫ L ≫ systemsToCatInfty) k ≫
          fi ≫ E.pullMap i ≫ π ≫ b) := by
    intro i hi fi hfst h
    let w := E.pullMap i ≫ π ≫ b
    have hw : w ≫ q' = (E.pull i).proj := by
      simp only [w, Category.assoc, hb, hπ]
      rw [Family.pullMap_proj_assoc, hfst, Category.comp_id]
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right w hw h
    have hc := CatTransfer.comp_eq_of_areNaturallyEquivalentOver (hv (i.app _ k))
    have hπb : (π ≫ b) ≫ q' = E.proj ≫ fst K Δ[1] := by rw [Category.assoc, hb, hπ]
    have h₂ : AreNaturallyEquivalentOver q'
        ((DiagramTransports.ofSystems hL).vertexMap (i.app _ k) ≫ π ≫ b)
        (catElements.inclusion (L ≫ systemsToCatInfty) (i.app _ k) ≫ f'' ≫ π ≫ b) := by
      have := (hv (i.app _ k)).comp_of_comm (q := q') (π ≫ b) (fst K Δ[1]) hπb
      exact (congrArg₂ (AreNaturallyEquivalentOver q') rfl (Category.assoc _ _ _)).mp this
    refine CatTransfer.areNaturallyEquivalentOver_trans hq'
      (CatTransfer.areNaturallyEquivalentOver_symm hq' h₂) ?_
    exact (congrArg₂ (AreNaturallyEquivalentOver q')
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ π ≫ b) (DiagramTransports.vertexMap_ofSystems_pull i hL hi k)))
      (Category.assoc _ _ _)).mp h₁
  have k₀ := hend ι₀ hL₀ f₀ (ι₀_fst K) (hv₀ k)
  have k₁ := hend ι₁ hL₁ f₁ (ι₁_fst K) (hv₁ k)
  rw [reassoc_of% hπ₀] at k₀
  rw [reassoc_of% hπ₁] at k₁
  -- the two ends in the target
  have c₀ : AreNaturallyEquivalentOver q' (f₀ ≫ χ ≫ b) (f ≫ g) := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left f₀ hχb
    have h' := CatTransfer.areNaturallyEquivalentOver_comp_right (f ≫ g)
      ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hg).trans hfp))
      (CatTransfer.areNaturallyEquivalentOver_symm hp₀ hs₀u)
    simp only [a, Category.assoc, Category.id_comp] at h h'
    exact CatTransfer.areNaturallyEquivalentOver_trans hq' h h'
  have c₁ : AreNaturallyEquivalentOver q' (f₁ ≫ b) f' := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_right f' hf'p
      (CatTransfer.areNaturallyEquivalentOver_symm hp₁ hs₁u)
    simpa only [b, Category.assoc, Category.id_comp] using h
  have m₀ := CatTransfer.areNaturallyEquivalentOver_trans hq' k₀
    (CatTransfer.areNaturallyEquivalentOver_comp_left _ c₀)
  have m₁ := CatTransfer.areNaturallyEquivalentOver_trans hq' k₁
    (CatTransfer.areNaturallyEquivalentOver_comp_left _ c₁)
  have he' : e = (Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1])) (ULift.up α.edge)
      (congrArg ULift.up α.src_eq) (congrArg ULift.up α.tgt_eq)).map (L ≫ systemsToCatInfty) :=
    Edge.ext (he.trans rfl)
  subst he'
  exact CatTransfer.areNaturallyEquivalentOver_trans hq'
    (CatTransfer.areNaturallyEquivalentOver_symm hq' m₀)
    (CatTransfer.areNaturallyEquivalentOver_trans hq' key
      (CatTransfer.areNaturallyEquivalentOver_comp_left _ m₁))

/-- A component is invertible when the map is an equivalence over the base. -/
theorem isInvertibleEdge_of_areNaturallyEquivalentOver [Quasicategory K]
    {p p' : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {q : X ⟶ K} {q' : X' ⟶ K}
    {f : catElements p ⟶ X} {f' : catElements p' ⟶ X'} (hf : IsClassifyingEquivalence p q f)
    (hf' : IsClassifyingEquivalence p' q' f') {g : X ⟶ X'} (hg : IsEquivalenceOver q q' g)
    (k : K _⦋0⦌) (e : Edge (p.app _ ⟨k⟩) (p'.app _ ⟨k⟩))
    (h : AreNaturallyEquivalentOver q' (catElements.inclusion p k ≫ f ≫ g)
      ((CatInfty.functor e).hom ≫ catElements.inclusion p' k ≫ f')) :
    IsInvertibleEdge e := by
  have hp := isCoCartesianFibration_catElementsProj p
  have hp' := isCoCartesianFibration_catElementsProj p'
  have := hp.1
  have := hp'.1
  have := hf.1.1
  have := hf'.1.1
  have hl : IsEquivalence (elements.fibreInclusion CatObj.forget p k ≫
      fibreMap f hf.2.1 k ≫ fibreMap g hg.1 k) :=
    (isEquivalence_fibreInclusion p k).comp
      ((hf.2.isEquivalence_fibreMap k).comp (hg.isEquivalence_fibreMap k))
  have hi' : IsEquivalence (elements.fibreInclusion CatObj.forget p' k ≫ fibreMap f' hf'.2.1 k) :=
    (isEquivalence_fibreInclusion p' k).comp (hf'.2.isEquivalence_fibreMap k)
  refine isInvertibleEdge_catInfty_of_isEquivalence e (hi'.of_comp_right ?_)
  refine hl.of_areNaturallyEquivalent ?_
  obtain ⟨H, h₀, h₁, hH, hHi⟩ := h.exists_invertibleTransformation
  refine areNaturallyEquivalent_fibre (q := q') H h₀ h₁ ?_ hHi
  have hb : catElements.inclusion p k ≫ catElements.proj p = SSet.const k :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ k)).trans (comp_const _ _))
  refine hH.trans ((congrArg (fst _ _ ≫ ·) ?_).trans (comp_const _ _))
  refine Eq.trans ?_ hb
  simp only [Category.assoc, hg.1, hf.2.1]

end InfinityCat
