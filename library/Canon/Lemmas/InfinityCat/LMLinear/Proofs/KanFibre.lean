import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Bridge.Proofs.InfinityCat.SectionsFullyFaithfulFibrewise
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.DescendsSmallModel
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.InitialVertexSections
import Canon.Lemmas.InfinityCat.LMLinear.ArrowFibres
import Canon.Lemmas.InfinityCat.LMLinear.CommaFibration
import Canon.Lemmas.InfinityCat.MarkedDescent.BaseChange
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.Proofs.UniversalAlongTransports
import Canon.Lemmas.LanglandsSpectral.SL.FullInclusionUniversal
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionInclusion
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionPairs

/-!
# Transport along the arrows from an object

Let `α : π ⟶ w` be a transformation of functors `D ⥤ O` and `q : N ⟶ N(O)` a coCartesian fibration.
The transports of an object of `N` over `o` along the components of `α` form a section over the
fibre category of `o`.  If coCartesian sections along all arrows from `o` descend to these
components, then the objects over `o` are fully faithful among the sections over the fibre category,
and their image consists of the coCartesian sections.  For the arrows to the values of a functor `G`
this is the case if `q` is right Kan extended along `G`.

## Main definitions and results

* `InfinityCat.fiberArrows α o`: the components of `α` as arrows from `o`.
* `InfinityCat.isFullyFaithful_fibreMap_lift_of_descends`,
  `InfinityCat.mem_fibrewiseImage_lift_of_descends`: the transports on the fibres.
* `InfinityCat.KanRestriction.isFullyFaithful_fibreMap_lift`,
  `InfinityCat.KanRestriction.mem_fibrewiseImage_lift`: the same along the values of a functor.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Functor
  SatakeTheory

noncomputable section

namespace InfinityCat

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {π w : D ⥤ O}

/-- The arrows of a transformation from an object, on its fibre category. -/
def fiberArrows (α : π ⟶ w) (o : O) : π.Fiber o ⥤ Under o where
  obj d := Under.mk (Y := w.obj d.1) (eqToHom d.2.symm ≫ α.app d.1)
  map {a b} f := Under.homMk ((Fiber.fiberInclusion ⋙ w).map f) (by
    have := f.2
    have h := IsHomLift.fac' π (𝟙 o) f.1
    change (_ ≫ α.app a.1) ≫ w.map f.1 = _ ≫ α.app b.1
    rw [Category.assoc, ← α.naturality, h]
    simp)
  map_id _ := Under.UnderMorphism.ext (CategoryTheory.Functor.map_id _ _)
  map_comp _ _ := Under.UnderMorphism.ext (CategoryTheory.Functor.map_comp _ _ _)

/-- The arrows start at the identity. -/
def toFiberArrows (α : π ⟶ w) (o : O) :
    (Functor.const (π.Fiber o)).obj (Under.mk (𝟙 o)) ⟶ fiberArrows α o where
  app _ := Under.mkIdInitial.to _
  naturality _ _ _ := Under.mkIdInitial.hom_ext _ _

/-- Over the base the arrows are the components. -/
theorem nerveHomotopy_toFiberArrows (α : π ⟶ w) (o : O) :
    nerveHomotopy (toFiberArrows α o) ≫ nerveMap (Under.forget o) =
      nerveMap Fiber.fiberInclusion ▷ Δ[1] ≫ nerveHomotopy α := by
  rw [nerveHomotopy_whiskerRight, nerveMap_whiskerRight_nerveHomotopy]
  refine nerveHomotopy_congr Fiber.fiberInclusion_comp_eq_const.symm rfl fun d => ?_
  have h : (Under.mkIdInitial.to ((fiberArrows α o).obj d)).right = eqToHom d.2.symm ≫ α.app d.1 :=
    (Category.id_comp _).symm.trans (Under.w (Under.mkIdInitial.to ((fiberArrows α o).obj d)))
  exact (heq_of_eq h).trans (eqToHom_comp_heq _ _)

section Fibre

variable {α : π ⟶ w} {N E : SSet.{u}} {q : N ⟶ nerve O} {a : E ⟶ N} {p : E ⟶ nerve D}
  {g : (matchedPairs q (nerveMap π) : SSet.{u}) ⟶ E}
  {H : (matchedPairs q (nerveMap π) : SSet.{u}) ⊗ Δ[1] ⟶ N}

/-- The identity of an object, as a vertex. -/
abbrev underId (o : O) : (nerve (Under o)) _⦋0⦌ :=
  nerveEquiv.symm (Under.mk (𝟙 o))

variable (q) in
/-- The value at the identity of sections along the arrows from an object. -/
def underValue (o : O) : MarkedPair.sectionsOver q (nerveMap (Under.forget o)) ⟶
    fibre q (nerveEquiv.symm o) :=
  Subcomplex.lift (CartesianMonoidalCategory.lift (SSet.const (underId o)) (𝟙 _) ≫
    MarkedPair.familyOver q (nerveMap (Under.forget o))) (range_le_fibre _ _ _ (by
      rw [Category.assoc, MarkedPair.sectionFamily_comp, MarkedPair.baseAt_fst, lift_fst_assoc,
        const_comp]
      rfl))

/-- The value at the identity, among all values. -/
theorem underValue_ι (o : O) : underValue q o ≫ (fibre q _).ι =
    CartesianMonoidalCategory.lift (SSet.const (underId o)) (𝟙 _) ≫
      MarkedPair.familyOver q (nerveMap (Under.forget o)) :=
  Subcomplex.lift_ι _ _

/-- Evaluation at the identity is an equivalence. -/
theorem isEquivalence_underValue (hq : IsCoCartesianFibration q) (o : O) :
    IsEquivalence (underValue q o) := by
  have hw : IsStronglyInitial (underId o) := fun n τ hτ =>
    nerve_boundary_extension_of_isInitial Under.mkIdInitial n τ hτ
  let v := nerveMap (Under.forget o)
  let r : (Δ[0] : SSet.{u}) ⟶ nerve (Under o) := SSet.const (underId o)
  have hr : r.app _ (stdSimplex.obj₀Equiv.symm 0) = underId o := SSet.const_app_vertex _ _
  have hd := MarkedPair.isEquivalence_restriction_of_isStronglyInitial hq hw hr (rfl : r ≫ v = _)
  have := MarkedPair.isIso_sectionsOverValue hq.1 (r ≫ v)
  have := MarkedPair.quasicategory_sectionsOver hq.1 v
  have := MarkedPair.quasicategory_sectionsOver hq.1 (r ≫ v)
  have := hq.1
  have := quasicategory_fibre q ((r ≫ v).app _ (stdSimplex.obj₀Equiv.symm 0))
  have h := hd.comp (isEquivalence_of_isIso
    (MarkedPair.sectionsOverValue q (r ≫ v) (stdSimplex.obj₀Equiv.symm 0)))
  have e : MarkedPair.restriction q r (rfl : r ≫ v = _) ≫
      MarkedPair.sectionsOverValue q (r ≫ v) (stdSimplex.obj₀Equiv.symm 0) = underValue q o :=
    (cancel_mono (fibre q _).ι).1 ((Category.assoc _ _ _).trans
      (MarkedPair.restriction_comp_sectionsOverValue_ι r _))
  exact e ▸ h

variable (hq : IsCoCartesianFibration q) (sq : IsPullback a p q (nerveMap w))
  (hg : g ≫ p = (matchedPairs q (nerveMap π)).ι ≫ snd _ _)
  (hH : H ≫ q = ((matchedPairs q (nerveMap π)).ι ≫ snd _ _) ▷ Δ[1] ≫ nerveHomotopy α)
  (hH₀ : ι₀ ≫ H = (matchedPairs q (nerveMap π)).ι ≫ fst _ _) (hH₁ : ι₁ ≫ H = g ≫ a)
  (hHc : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv
    (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) (o : O)

include hq hH hH₀ hH₁ hHc in
/-- The values of a transport are those of coCartesian sections along the arrows. -/
theorem areNaturallyEquivalentOver_transport_family :
    AreNaturallyEquivalentOver q (nerveMap (fiberArrows α o) ▷ _ ≫
      MarkedPair.familyOver q (nerveMap (Under.forget o)))
      (SectionFamily.fiberPairs (underValue q o) ≫ g ≫ a) := by
  let Sec : SSet.{u} := MarkedPair.sectionsOver q (nerveMap (Under.forget o))
  let A : (nerve (π.Fiber o) ⊗ Sec) ⊗ Δ[1] ⟶ N :=
    CartesianMonoidalCategory.lift (fst _ _ ▷ Δ[1] ≫ nerveHomotopy (toFiberArrows α o))
      (fst _ _ ≫ snd _ _) ≫ MarkedPair.familyOver q (nerveMap (Under.forget o))
  let B : (nerve (π.Fiber o) ⊗ Sec) ⊗ Δ[1] ⟶ N :=
    SectionFamily.fiberPairs (underValue q o) ▷ Δ[1] ≫ H
  have hA₁ : ι₁ ≫ A = nerveMap (fiberArrows α o) ▷ _ ≫
      MarkedPair.familyOver q (nerveMap (Under.forget o)) := by
    rw [← Category.assoc]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ι₁_comp_assoc, ι₁_nerveHomotopy, whiskerRight_fst]
    · rw [Category.assoc, lift_snd, ι₁_fst_assoc, whiskerRight_snd]
  have hB₁ : ι₁ ≫ B = SectionFamily.fiberPairs (underValue q o) ≫ g ≫ a := by
    rw [ι₁_comp_assoc, hH₁]
  rw [← hA₁, ← hB₁]
  refine hq.areNaturallyEquivalentOver_ends A B ?_ (fun k => ?_) (fun k => ?_) ?_
  · have h : SectionFamily.fiberPairs (π := π) (underValue q o) ≫
        (matchedPairs q (nerveMap π)).ι ≫ snd _ _ = fst _ _ ≫ nerveMap Fiber.fiberInclusion := rfl
    rw [Category.assoc, Category.assoc, MarkedPair.sectionFamily_comp, MarkedPair.baseAt_fst,
      lift_fst_assoc, Category.assoc, nerveHomotopy_toFiberArrows, hH, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, h]
  · have e : CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ A =
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (SSet.const k.1) (𝟙 Δ[1]) ≫
          nerveHomotopy (toFiberArrows α o)) (SSet.const k.2) ≫
            MarkedPair.familyOver q (nerveMap (Under.forget o)) := by
      rw [← Category.assoc]
      congr 1
    rw [e, SSet.yonedaEquiv_comp]
    have := MarkedPair.isCoCartesianEdge_sectionFamily (q := q)
      (g := fst _ Δ[0] ≫ nerveMap (Under.forget o)) (t := stdSimplex.obj₀Equiv.symm 0)
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k.1) (𝟙 Δ[1]) ≫
          nerveHomotopy (toFiberArrows α o))) k.2
    rw [← SSet.yonedaEquiv_const_one] at this
    exact this
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hHc _
  · have h : ι₀ ≫ A = ι₀ ≫ B := by
      have h₁ : ι₀ ≫ A = snd _ _ ≫ underValue q o ≫ (fibre q _).ι := by
        rw [underValue_ι, ← Category.assoc, ← Category.assoc]
        congr 1
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, ι₀_comp_assoc, ι₀_nerveHomotopy, Category.assoc, lift_fst,
            comp_const]
          rfl
        · rw [Category.assoc, lift_snd, ι₀_fst_assoc, Category.assoc, lift_snd, Category.comp_id]
      rw [h₁, ι₀_comp_assoc, hH₀]
      rfl
    rw [h]
    have := hq.1
    exact AreNaturallyEquivalentOver.refl q _

include hq sq hH hH₀ hH₁ hHc in
/-- **A transport on the sections over an object** is restriction of coCartesian sections to the
arrows, for the objects seen as sections along all arrows from the object. -/
theorem exists_fibreMap_lift_equivalence [π.IsFibered] :
    ∃ ρ : MarkedPair.sectionsOver q (nerveMap (Under.forget o)) ⟶
        SectionFamily.fiberSections p (Iso.refl (nerve (π.Fiber o))),
      (MarkedPair.Descends q (nerveMap (Under.forget o)) (nerveMap (fiberArrows α o)) →
        IsEquivalence ρ) ∧
      AreNaturallyEquivalent (ρ ≫ SectionFamily.overFiber (SectionFamily.fiberFamily p _)
          (SectionFamily.fiberFamily_comp _))
        (underValue q o ≫ fibreMap (SectionFamily.lift g hg) (SectionFamily.lift_proj g hg)
          (nerveEquiv.symm o)) := by
  have hp := hq.of_isPullback sq
  obtain ⟨F, hF, hFf⟩ := MarkedPair.exists_isIso_sectionsOver_of_isPullback sq hq
    ((Iso.refl (nerve (π.Fiber o))).hom ≫ nerveMap Fiber.fiberInclusion)
  let ρ' := MarkedPair.restriction q (v := nerveMap (Under.forget o)) (nerveMap (fiberArrows α o))
    (u := ((Iso.refl (nerve (π.Fiber o))).hom ≫ nerveMap Fiber.fiberInclusion) ≫ nerveMap w) rfl
  let t := nerveMap (fiberArrows α o)
  let v := nerveMap (Under.forget o)
  let H₁ : nerve (π.Fiber o) ⊗ MarkedPair.sectionsOver q v ⟶ E :=
    sq.lift (t ▷ _ ≫ MarkedPair.familyOver q v) (fst _ _ ≫ nerveMap Fiber.fiberInclusion) (by
      rw [Category.assoc, MarkedPair.sectionFamily_comp, MarkedPair.baseAt_fst,
        whiskerRight_fst_assoc]
      rfl)
  have hH₁' : H₁ ≫ p = fst _ _ ≫ nerveMap Fiber.fiberInclusion := sq.lift_snd _ _ _
  let H₂ : nerve (π.Fiber o) ⊗ MarkedPair.sectionsOver q v ⟶ E :=
    SectionFamily.fiberPairs (underValue q o) ≫ g
  have hH₂ : H₂ ≫ p = fst _ _ ≫ nerveMap Fiber.fiberInclusion := by
    rw [Category.assoc, hg]
    rfl
  refine ⟨ρ' ≫ inv F, fun h => ?_, ?_⟩
  · have := hq.1
    have := hp.1
    have := MarkedPair.quasicategory_sectionsOver hp.1
      ((Iso.refl (nerve (π.Fiber o))).hom ≫ nerveMap Fiber.fiberInclusion)
    have := MarkedPair.quasicategory_sectionsOver hq.1
      (((Iso.refl (nerve (π.Fiber o))).hom ≫ nerveMap Fiber.fiberInclusion) ≫ nerveMap w)
    exact ((MarkedPair.descends_iff_isEquivalence _).1 h).comp (isEquivalence_of_isIso (inv F))
  · have e₁ : (ρ' ≫ inv F) ≫ SectionFamily.overFiber (SectionFamily.fiberFamily p _)
        (SectionFamily.fiberFamily_comp _) = SectionFamily.overFiber H₁ hH₁' := by
      refine SectionFamily.comp_overFiber _ _ _ (sq.hom_ext ?_ ?_) _
      · have h₁ : SectionFamily.fiberFamily p (Iso.refl (nerve (π.Fiber o))) =
            MarkedPair.familyOver p _ := (congrArg (· ≫ _) (id_whiskerRight _ _)).trans
              (Category.id_comp _)
        have h₂ : (ρ' ≫ inv F) ≫ F = ρ' := (Category.assoc _ _ _).trans
          ((congrArg (ρ' ≫ ·) (IsIso.inv_hom_id F)).trans (Category.comp_id _))
        rw [h₁, sq.lift_fst, Category.assoc, ← hFf, ← MonoidalCategory.whiskerLeft_comp_assoc, h₂]
        exact MarkedPair.restriction_family _ _
      · rw [Category.assoc, SectionFamily.fiberFamily_comp, whiskerLeft_fst_assoc, sq.lift_snd]
    have e₂ := SectionFamily.comp_fibreMap_lift hH₂ (underValue q o) hg rfl
    rw [e₁, e₂]
    refine SectionFamily.areNaturallyEquivalent_overFiber _ hp _
      (AreNaturallyEquivalentOver.of_isPullback sq (hH₁'.trans hH₂.symm) ?_)
    have h := areNaturallyEquivalentOver_transport_family hq hH hH₀ hH₁ hHc o
    rw [sq.lift_fst, Category.assoc]
    exact h

variable (h : MarkedPair.Descends q (nerveMap (Under.forget o)) (nerveMap (fiberArrows α o)))

include hq sq hH hH₀ hH₁ hHc h in
/-- **Full faithfulness on the fibres.** -/
theorem isFullyFaithful_fibreMap_lift_of_descends [π.IsFibered] :
    IsFullyFaithful (fibreMap (SectionFamily.lift g hg) (SectionFamily.lift_proj g hg)
      (nerveEquiv.symm o)) := by
  have hp := hq.of_isPullback sq
  have := hq.1
  have := hp.1
  have := SectionFamily.innerFibration_proj (π := π) hp.1
  have := quasicategory_fibre (SectionFamily.proj (nerveMap π) p) (nerveEquiv.symm o)
  have := quasicategory_fibre q (nerveEquiv.symm o)
  have := MarkedPair.quasicategory_sectionsOver hq.1 (nerveMap (Under.forget o))
  have := MarkedPair.quasicategory_sectionsOver hp.1
    ((Iso.refl (nerve (π.Fiber o))).hom ≫ nerveMap Fiber.fiberInclusion)
  obtain ⟨ρ, hρ, e⟩ := exists_fibreMap_lift_equivalence hq sq hg hH hH₀ hH₁ hHc o
  have hff := (isFullyFaithful_comp_of_quasicategory (hρ h).isFullyFaithful
    (LanglandsSpectral.isFullyFaithful_of_isFullInclusion
      (SectionFamily.isFullInclusion_overFiber _))).of_areNaturallyEquivalent e
  obtain ⟨-, -, G, h₁, h₂⟩ := isEquivalence_underValue hq o
  have hG : IsEquivalence G := ⟨inferInstance, inferInstance, _, h₂.symm, h₁.symm⟩
  have h₃ := h₂.comp_right (fibreMap (SectionFamily.lift g hg) (SectionFamily.lift_proj g hg)
    (nerveEquiv.symm o))
  rw [Category.assoc, Category.id_comp] at h₃
  exact (isFullyFaithful_comp_of_quasicategory hG.isFullyFaithful hff).of_areNaturallyEquivalent h₃

include hq sq hH hH₀ hH₁ hHc h in
/-- **The image on the fibres.** -/
theorem mem_fibrewiseImage_lift_of_descends [π.IsFibered]
    (x : (SatakeTheory.sectionFamily (nerveMap π) p) _⦋0⦌)
    (hx : (SectionFamily.proj _ _).app _ x = nerveEquiv.symm o)
    (hxc : ∀ (y : (nerve D) _⦋1⦌) (hy : (nerveMap π).app _ y = (SectionFamily.proj _ _).app _
        ((SatakeTheory.sectionFamily (nerveMap π) p).σ 0 x)),
      IsCoCartesianEdge p (SectionFamily.eval
        ((SatakeTheory.sectionFamily (nerveMap π) p).σ 0 x) y hy)) :
    x ∈ fibrewiseImage (SectionFamily.proj (nerveMap π) p) (SectionFamily.lift g hg) := by
  obtain ⟨ρ, hρ, e⟩ := exists_fibreMap_lift_equivalence hq sq hg hH hH₀ hH₁ hHc o
  let i := SectionFamily.overFiber (SectionFamily.fiberFamily p (Iso.refl (nerve (π.Fiber o))))
    (SectionFamily.fiberFamily_comp _)
  have hp := hq.of_isPullback sq
  have := hp.1
  have := SectionFamily.innerFibration_proj (π := π) hp.1
  have := quasicategory_fibre (SectionFamily.proj (nerveMap π) p) (nerveEquiv.symm o)
  have := MarkedPair.quasicategory_sectionsOver hq.1 (nerveMap (Under.forget o))
  have := MarkedPair.quasicategory_sectionsOver hp.1
    ((Iso.refl (nerve (π.Fiber o))).hom ≫ nerveMap Fiber.fiberInclusion)
  obtain ⟨s, hs⟩ : ∃ s, (i.app _ s).1 = x := by
    let f : (Δ[0] : SSet.{u}) ⟶ SatakeTheory.sectionFamily (nerveMap π) p := SSet.const x
    have hf : f ≫ SectionFamily.proj _ _ = SSet.const (nerveEquiv.symm o) := by
      rw [const_comp, hx]
    obtain ⟨l, hl⟩ := MarkedPair.exists_hom_sectionsAt (q := p)
      (g := fst _ (Δ[0] : SSet.{u}) ≫ (Iso.refl (nerve (π.Fiber o))).hom ≫
        nerveMap Fiber.fiberInclusion)
      (t := stdSimplex.obj₀Equiv.symm 0) (SectionFamily.fiberValues f hf) (by
        rw [SectionFamily.fiberValues_comp, MarkedPair.baseAt_fst]
        rfl) fun e y => by
      have h₁ : f.app _ ((Δ[0] : SSet.{u}).σ 0 y) =
          (SatakeTheory.sectionFamily (nerveMap π) p).σ 0 x :=
        (σ_naturality_apply f 0 y).trans (congrArg _ (const_app_vertex x y))
      have h₂ := SectionFamily.app_eq_of_comp_eq (SectionFamily.snd_comp_proj hf) (n := op ⦋1⦌)
        (e, (Δ[0] : SSet.{u}).σ 0 y)
      exact (congrArg (IsCoCartesianEdge p) (SectionFamily.eval_congr h₁ rfl h₂
        (h₂.trans (congrArg _ h₁)))).mpr (hxc _ _)
    refine ⟨l.app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
    have h₁ : l ≫ SectionFamily.ofFiber (SectionFamily.fiberFamily p (Iso.refl _))
        (SectionFamily.fiberFamily_comp _) = f := by
      refine SectionFamily.eq_of_fiberValues_eq (o := o) rfl hf ?_
      rw [SectionFamily.fiberValues_comp_ofFiber, ← hl]
      exact congrArg (_ ◁ l ≫ ·) ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
        (Category.id_comp _))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) _).trans
      (const_app_vertex x _)
  obtain ⟨-, -, G, -, hG⟩ := hρ h
  let c := G.app _ s
  refine ⟨nerveEquiv.symm o, i.app _ s, (underValue q o).app _ c, hs, ?_⟩
  have h₁ := nonempty_hoIso_map i (vertexIso_app_of_areNaturallyEquivalent hG s)
  have h₂ := vertexIso_app_of_areNaturallyEquivalent e c
  exact ⟨h₂.some.symm ≪≫ h₁.some⟩

end Fibre

namespace KanRestriction

variable {O P : Type u} [Category.{0} O] [Category.{0} P] {G : P ⥤ O} {N E : SSet.{u}}
  {q : N ⟶ nerve O} {a : E ⟶ N} {pE : E ⟶ nerve (Comma (𝟭 O) G)}
  {g : (matchedPairs q (nerveMap (Comma.fst (𝟭 O) G)) : SSet.{u}) ⟶ E}
  {H : (matchedPairs q (nerveMap (Comma.fst (𝟭 O) G)) : SSet.{u}) ⊗ Δ[1] ⟶ N}

/-- Sections that descend to the arrows to values of a functor descend to its fibre category. -/
theorem descends_fiberArrows (hq : IsCoCartesianFibration q) {o : O}
    (h : MarkedPair.Descends q (nerveMap (Under.forget o))
      (nerveMap (StructuredArrow.toUnder o G))) :
    MarkedPair.Descends q (nerveMap (Under.forget o))
      (nerveMap (fiberArrows (Comma.natTrans (𝟭 O) G) o)) := by
  have e : nerveMap (fiberArrows (Comma.natTrans (𝟭 O) G) o) =
      nerveMap (arrowOfFiber G o) ≫ nerveMap (StructuredArrow.toUnder o G) :=
    congrArg (fun F => nerveMap F)
      (Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl : fiberArrows (Comma.natTrans (𝟭 O) G) o =
        arrowOfFiber G o ⋙ StructuredArrow.toUnder o G)
  have h' : IsEquivalence (nerveMap (arrowOfFiber G o)) :=
    CoherentNerve.isEquivalence_nerveMap (arrowOfFiber G o).asEquivalence
  rw [e]
  exact h.comp (MarkedPair.descends_of_isEquivalence hq _ h')

variable (hq : IsCoCartesianFibration q)
  (sq : IsPullback a pE q (nerveMap (Comma.snd (𝟭 O) G ⋙ G)))
  (hg : g ≫ pE = (matchedPairs q (nerveMap (Comma.fst (𝟭 O) G))).ι ≫ snd _ _)
  (hH : H ≫ q = ((matchedPairs q (nerveMap (Comma.fst (𝟭 O) G))).ι ≫ snd _ _) ▷ Δ[1] ≫
    nerveHomotopy (Comma.natTrans (𝟭 O) G))
  (hH₀ : ι₀ ≫ H = (matchedPairs q (nerveMap (Comma.fst (𝟭 O) G))).ι ≫ fst _ _)
  (hH₁ : ι₁ ≫ H = g ≫ a)
  (hHc : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv
    (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) (o : O)
  (h : MarkedPair.Descends q (nerveMap (Under.forget o)) (nerveMap (StructuredArrow.toUnder o G)))

include hq sq hH hH₀ hH₁ hHc h

/-- **Full faithfulness on the fibres.** -/
theorem isFullyFaithful_fibreMap_lift :
    IsFullyFaithful (fibreMap (SectionFamily.lift g hg) (SectionFamily.lift_proj g hg)
      (nerveEquiv.symm o)) :=
  isFullyFaithful_fibreMap_lift_of_descends hq sq hg hH hH₀ hH₁ hHc o (descends_fiberArrows hq h)

/-- **The image on the fibres.** -/
theorem mem_fibrewiseImage_lift
    (x : (SatakeTheory.sectionFamily (nerveMap (Comma.fst (𝟭 O) G)) pE) _⦋0⦌)
    (hx : (SectionFamily.proj _ _).app _ x = nerveEquiv.symm o)
    (hxc : ∀ (y : (nerve (Comma (𝟭 O) G)) _⦋1⦌)
      (hy : (nerveMap (Comma.fst (𝟭 O) G)).app _ y = (SectionFamily.proj _ _).app _
        ((SatakeTheory.sectionFamily (nerveMap (Comma.fst (𝟭 O) G)) pE).σ 0 x)),
      IsCoCartesianEdge pE (SectionFamily.eval
        ((SatakeTheory.sectionFamily (nerveMap (Comma.fst (𝟭 O) G)) pE).σ 0 x) y hy)) :
    x ∈ fibrewiseImage (SectionFamily.proj (nerveMap (Comma.fst (𝟭 O) G)) pE)
      (SectionFamily.lift g hg) :=
  mem_fibrewiseImage_lift_of_descends hq sq hg hH hH₀ hH₁ hHc o (descends_fiberArrows hq h) x hx hxc

end KanRestriction

end InfinityCat
