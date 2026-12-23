import Canon.Lemmas.LanglandsTheory.Family.AdjointPush
import Canon.Lemmas.LanglandsTheory.Family.EndRestriction

/-!
# The crossing of an output with a universal value is universal

Over an edge of operators the map of parts to the end is the crossing to level one followed by a
map at level one.  A value that is universal over the whole map is read on a cylinder on the space
of the operation, whose other end carries the crossing; sections on the points at level one are
sections on the space of the end.  So the crossing is universal among the arrows to pullbacks of
sections on the points at level one.

## Main results

* `LanglandsTheory.exists_crossing_isUniversalOver`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory

/-- Pullback restricts the families of edges. -/
theorem edgeFamily_sectionsPullback {B E K K' : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B}
    {a' : K' ⟶ B} (f : K' ⟶ K) (hf : f ≫ a = a') (e : (sectionsOn p a) _⦋1⦌) :
    edgeFamily ((sectionsPullback p f hf).app _ e) = f ▷ Δ[1] ≫ edgeFamily e := by
  rw [edgeFamily, edgeFamily, ← SSet.yonedaEquiv_symm_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, whiskerLeft_sectionsPullback_familiesMap, whisker_exchange_assoc]

/-- An edge that is the image of another starts at the image of its start. -/
theorem app_src_eq {X Y : SSet.{w}} (r : Y ⟶ X) {y z : Y _⦋0⦌} {x v : X _⦋0⦌} (e' : Edge y z)
    (e : Edge x v) (h : r.app _ e'.edge = e.edge) : r.app _ y = x :=
  (e'.map r).src_eq.symm.trans ((congrArg (X.δ 1) h).trans e.src_eq)

/-- An edge of sections pulls back to one over the same map of pointed sets. -/
theorem proj_sectionsPullback {B E K K' : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B}
    {a' : K' ⟶ B} (f : K' ⟶ K) (hf : f ≫ a = a') (e : (sectionsOn p a) _⦋1⦌) :
    (coCartesianSectionsProj p (a' ▷ NFin.{w})).app _ ((sectionsPullback p f hf).app _ e) =
      (coCartesianSectionsProj p (a ▷ NFin.{w})).app _ e :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (sectionsPullback_proj p f hf) _) e

/-- A square that collapses onto its second direction keeps the base and that direction. -/
theorem whiskerLeft_square_comp {V B' N L L' M : SSet.{w}} {sq : L ⊗ L' ⟶ M} {f : M ⟶ L'}
    (hf : sq ≫ f = snd _ _) (g : L' ⟶ N) (a : V ⟶ B') :
    ((α_ V L L').hom ≫ V ◁ sq) ≫ V ◁ (f ≫ g) ≫ a ▷ N = (V ⊗ L) ◁ g ≫ (fst _ _ ≫ a) ▷ N := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp
  · simp [reassoc_of% hf]

/-- Universality moves between two equivalences over the base that have one source, through an
equivalence at the source. -/
theorem isUniversalOver_of_square {C C₁ C' C'' D : Type*} [Category* C] [Category* C₁]
    [Category* C'] [Category* C''] [Category* D] {P : C ⥤ D} {P₁ : C₁ ⥤ D} {P' : C' ⥤ D}
    {P'' : C'' ⥤ D} (F : C' ⥤ C'') [F.Full] [F.Faithful] (hF : F ⋙ P'' = P') (T : C'' ⥤ C)
    (G : C' ⥤ C₁) (E₀ E₁ : C₁ ⥤ C) [E₀.Full] [E₀.Faithful] [E₁.Full] [E₁.Faithful]
    (hE₀ : E₀ ⋙ P = P₁) (hE₁ : E₁ ⋙ P = P₁) (R : C' ⥤ C) (hR : G ⋙ E₀ = R)
    (hT : G ⋙ E₁ = F ⋙ T) {a b c : D} {φ : a ⟶ b} {ψ : b ⟶ c} {x₁ : C₁} {x : C} {y : C'}
    (Θ : x₁ ⟶ G.obj y) {θ' : x ⟶ T.obj (F.obj y)} (hθ' : E₁.map Θ ≍ θ') (hx₁ : E₁.obj x₁ = x)
    {θ : x ⟶ R.obj y} (hθ : E₀.map Θ ≍ θ) (hx₀ : E₀.obj x₁ = x)
    (hu : IsUniversalOver P P'' T φ ψ θ') : IsUniversalOver P P' R φ ψ θ := by
  have hu₁ : IsUniversalOver P P' (G ⋙ E₁) φ ψ (E₁.map Θ) :=
    (isUniversalOver_congr hT.symm hx₁ hθ').2 (isUniversalOver_precomp F hF hu)
  exact (isUniversalOver_congr hR.symm hx₀ hθ).1
    ((IsUniversalOver.map_iff hE₀).2 ((IsUniversalOver.map_iff hE₁).1 hu₁))

/-- Universality moves along a cylinder between maps to a space: an arrow that is universal for
the map at one end, read on a space with the same sections, gives one for the map at the other. -/
theorem isUniversalOver_of_cylinder {B E V V' K : SSet.{w}} [Quasicategory (B ⊗ NFin.{w})]
    {p : E ⟶ B ⊗ NFin.{w}} (hp : IsCoCartesianFibration p) {a : V ⟶ B} {a' : V' ⟶ B} {b : K ⟶ B}
    (i : V' ⟶ K) (hi : i ≫ b = a') [(sectionsFunctor p i hi).IsEquivalence]
    (t : V ⟶ V') (ht : t ≫ a' = a) (G : V ⊗ Δ[1] ⟶ K) (hG : G ≫ b = fst _ _ ≫ a)
    (j : V ⟶ K) (hj : j ≫ b = a) (hG₀ : ι₀ ≫ G = j) (hG₁ : ι₁ ≫ G = t ≫ i)
    {x : (sectionsOn p a) _⦋0⦌} {y : (sectionsOn p b) _⦋0⦌} {y' : (sectionsOn p a') _⦋0⦌}
    (hy : (sectionsPullback p i hi).app _ y = y')
    {z : (sectionsOn p (fst V (Δ[1] : SSet.{w}) ≫ a)) _⦋0⦌}
    (e : Edge z ((sectionsPullback p G hG).app _ y))
    (θ : Edge x ((sectionsPullback p j hj).app _ y))
    (θ' : Edge x ((sectionsPullback p t ht).app _ y'))
    (h₀ : θ.edge = (sectionsPullback p ι₀ (ι₀_fst_assoc (X := V) a)).app _ e.edge)
    (h₁ : (sectionsPullback p ι₁ (ι₁_fst_assoc (X := V) a)).app _ e.edge = θ'.edge)
    {A A' A'' : FinPtd.{w}} {φ : A ⟶ A'} {ψ : A' ⟶ A''}
    (hu : IsUniversalOver (sectionsIndex p a) (sectionsIndex p a') (sectionsFunctor p t ht) φ ψ
      (y := HomotopyCategory.mk y') (HomotopyCategory.homMk θ'.toTruncated)) :
    IsUniversalOver (sectionsIndex p a) (sectionsIndex p b) (sectionsFunctor p j hj) φ ψ
      (y := HomotopyCategory.mk y) (HomotopyCategory.homMk θ.toTruncated) := by
  subst hy
  have := isEquivalence_sectionsFunctor_ι₀ p hp a
  have := isEquivalence_sectionsFunctor_ι₁ p hp a
  have hf₀ : sectionsFunctor p G hG ⋙ sectionsFunctor p ι₀ (ι₀_fst_assoc (X := V) a) =
      sectionsFunctor p j hj :=
    (sectionsFunctor_comp p _ _ _ _).trans (sectionsFunctor_congr p hG₀ _ _)
  have hf₁ : sectionsFunctor p G hG ⋙ sectionsFunctor p ι₁ (ι₁_fst_assoc (X := V) a) =
      sectionsFunctor p i hi ⋙ sectionsFunctor p t ht := by
    rw [sectionsFunctor_comp, sectionsFunctor_comp]
    exact sectionsFunctor_congr p hG₁ _ _
  refine isUniversalOver_of_square (sectionsFunctor p i hi) (sectionsFunctor_index p i hi) _
    (sectionsFunctor p G hG) _ _ (sectionsFunctor_index p ι₀ (ι₀_fst_assoc (X := V) a))
    (sectionsFunctor_index p ι₁ (ι₁_fst_assoc (X := V) a)) _ hf₀ hf₁
    (y := HomotopyCategory.mk y) (HomotopyCategory.homMk e.toTruncated)
    (θ' := HomotopyCategory.homMk θ'.toTruncated)
    (homMk_heq_of_edge_eq (sectionsPullback p ι₁ _) e θ' h₁).symm
    (congrArg (fun u => (HomotopyCategory.mk u : SectionsHo p a)) ?_)
    (homMk_heq_of_edge_eq (sectionsPullback p ι₀ _) e θ h₀.symm).symm
    (congrArg (fun u => (HomotopyCategory.mk u : SectionsHo p a)) ?_) hu
  · exact app_src_eq (sectionsPullback p ι₁ (ι₁_fst_assoc (X := V) a)) e θ' h₁
  · exact app_src_eq (sectionsPullback p ι₀ (ι₀_fst_assoc (X := V) a)) e θ h₀.symm

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {σ : ComposableArrows O 1}
  {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {s : partPoints ω σ ⟶ E}

/-- The map from the raised part to the end. -/
def endHom (c : Fin (π.obj (σ.obj 1)).card) : raisedPart c ⟶ endPart c :=
  ⟨Fin.zero_le _, le_rfl, le_rfl, positionMap_map_self _ _⟩

/-- The triangle of parts of an output: start, raised, end. -/
abbrev outputTriangle (c : Fin (π.obj (σ.obj 1)).card) :
    (Δ[2] : SSet.{w}) ⟶ nerve (SubOperation π σ) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₂ (crossHom c) (endHom c))

/-- Its operations are those of the map to the end, the first two equal. -/
theorem outputTriangle_toOperation (c : Fin (π.obj (σ.obj 1)).card) :
    outputTriangle c ≫ nerveMap (SubOperation.toOperation σ) =
      stdSimplex.σ 0 ≫ partEdge (pushHom c) ≫ nerveMap (SubOperation.toOperation σ) := by
  refine SSet.yonedaEquiv.injective (((SSet.yonedaEquiv_comp _ _).trans
    (congrArg _ (Equiv.apply_symm_apply _ _))).trans (Eq.trans ?_ (Eq.symm
      ((congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (stdSimplex.σ_comp_yonedaEquiv_symm _ _)))).trans
          ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _)))))))
  refine CategoryTheory.Functor.hext (fun i => by fin_cases i <;> rfl) fun i j f => ?_
  fin_cases i <;> fin_cases j <;> exact heq_of_eq (Operation.Hom.ext rfl rfl)

/-- Its positions are those of the crossing, the last two equal. -/
theorem outputTriangle_positions (c : Fin (π.obj (σ.obj 1)).card) :
    partsPositions (outputTriangle c) =
      stdSimplex.σ 1 ≫ partsPositions (partEdge (crossHom c)) := by
  refine SSet.yonedaEquiv.injective (((SSet.yonedaEquiv_comp _ _).trans
    (congrArg _ (Equiv.apply_symm_apply _ _))).trans (Eq.trans ?_ (Eq.symm
      ((congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (stdSimplex.σ_comp_yonedaEquiv_symm _ _)))).trans
          ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _)))))))
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · obtain ⟨e, he⟩ := toFinPtd_map_of_eq (endHom c) rfl rfl
    obtain ⟨e', he'⟩ := toFinPtd_map_of_eq (((nerve (SubOperation π σ)).σ 1
      (nerve.edgeMk (crossHom c)).edge).map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) rfl rfl
    refine he.trans (Eq.trans ?_ (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) he').symm)
    exact ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm

/-- **The crossing of an output with a universal value is universal**: there is an arrow from the
value at the start to the pullback of the values at level one, with the family of the section and
universal over the map of positions. -/
theorem exists_crossing_isUniversalOver [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p) (hW : leftFibrations (lift ω β))
    (hs : IsCorrespondenceSection ω β p σ s) (c : Fin (π.obj (σ.obj 1)).card)
    (hu : IsUniversalValue hs (pushHom c) (𝟙 _)) :
    ∃ (x : (sectionsOn p (partSpace.base ω β (startPart c))) _⦋0⦌)
      (y : (sectionsOn p (outputBase ω β c)) _⦋0⦌)
      (θ : Edge x ((sectionsPullback p (toOutput ω c) (toOutput_base ω β c)).app _ y)),
      familyAt y = (outputPoints ω c).ι ≫ s ∧
        pointedSetAt p (outputBase ω β c) y = positionsVertex (raisedPart c) ∧
        edgeFamily θ.edge = sourcePoints ω c ≫ s ∧
        (coCartesianSectionsProj p (partSpace.base ω β (startPart c) ▷ NFin.{w})).app _ θ.edge =
          SSet.yonedaEquiv (partsPositions (partEdge (crossHom c))) ∧
        IsUniversalOver (sectionsIndex p (partSpace.base ω β (startPart c)))
          (sectionsIndex p (outputBase ω β c))
          (sectionsFunctor p (toOutput ω c) (toOutput_base ω β c))
          ((SubOperation.toFinPtd σ).map (pushHom c))
          (𝟙 ((SubOperation.toFinPtd σ).obj (endPart c)))
          (y := HomotopyCategory.mk y) (HomotopyCategory.homMk θ.toTruncated) := by
  obtain ⟨h, hh⟩ := hu
  obtain ⟨y, hyn, hyf⟩ := exists_familyAt_eq (p := p) (a := outputBase ω β c)
    ((outputPoints ω c).ι ≫ s) (positionsVertex (raisedPart c))
    (by rw [Category.assoc, hs.1, outputPoints_base]) fun e => hs.2 _ (by
      have hl : ∀ j, (partAt ω σ e.1 j).level = 1 := fun j => by
        rcases e.2 j with h | h <;> exact congrArg SubOperation.level h
      exact (hl 0).trans (hl 1).symm)
  let V := partSpace ω (startPart c)
  let a₀ := partSpace.base ω β (startPart c)
  have hω₂ : (V ◁ stdSimplex.σ 0 ≫ h.path) ≫ ω =
      snd _ _ ≫ outputTriangle c ≫ nerveMap (SubOperation.toOperation σ) := by
    rw [Category.assoc, h.path_toOperation, whiskerLeft_snd_assoc, outputTriangle_toOperation]
  obtain ⟨Pt, hPt, hPt₁, hPt₂⟩ : ∃ Pt : V ⊗ Δ[2] ⟶ partPoints ω σ,
      Pt ≫ partPoints.base ω β σ =
        V ◁ (stdSimplex.σ 1 ≫ partsPositions (partEdge (crossHom c))) ≫ a₀ ▷ NFin.{w} ∧
      Pt ≫ pullback.fst _ ω = snd _ _ ≫ outputTriangle c ∧
      Pt ≫ pullback.snd _ ω = V ◁ stdSimplex.σ 0 ≫ h.path := by
    refine ⟨partsPoints (outputTriangle c) (V ◁ stdSimplex.σ 0 ≫ h.path) hω₂, ?_,
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    rw [partsPoints_base (β := β) _ _ hω₂ a₀ (by rw [Category.assoc, h.path_base,
      whiskerLeft_fst_assoc]), outputTriangle_positions]
  have hδ₂ : V ◁ stdSimplex.δ 2 ≫ Pt = sourcePoints ω c := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hPt₁, whiskerLeft_snd_assoc, pullback.lift_fst]
      refine congrArg (snd _ _ ≫ ·) ((stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
        (congrArg SSet.yonedaEquiv.symm ?_))
      exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
    · rw [Category.assoc, hPt₂, pullback.lift_snd, ← h.ι₀_path,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc]
      refine congrArg (· ≫ h.path) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [whiskerLeft_fst, Category.assoc, ι₀_fst, Category.comp_id]
      rw [whiskerLeft_snd, Category.assoc, ι₀_snd, SSet.comp_const]
      have e : stdSimplex.δ 2 ≫ stdSimplex.σ 0 =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{w}) _⦋0⦌) := by decide
      rw [e, SSet.comp_const]
  have hδ₁ : V ◁ stdSimplex.δ 1 ≫ Pt = partsPoints (partEdge (pushHom c)) h.path
      h.path_toOperation := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hPt₁, whiskerLeft_snd_assoc, pullback.lift_fst]
      refine congrArg (snd _ _ ≫ ·) ((stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
        (congrArg SSet.yonedaEquiv.symm ?_))
      exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
    · rw [Category.assoc, hPt₂, pullback.lift_snd, ← MonoidalCategory.whiskerLeft_comp_assoc]
      have e : stdSimplex.δ 1 ≫ stdSimplex.σ 0 = 𝟙 (Δ[1] : SSet.{w}) :=
        stdSimplex.{w}.δ_comp_σ_succ (i := 0)
      rw [e, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  obtain ⟨G, hGι⟩ : ∃ G : V ⊗ Δ[1] ⟶ (outputPoints ω c : SSet.{w}),
      G ≫ (outputPoints ω c).ι = V ◁ stdSimplex.δ 0 ≫ Pt := by
    refine ⟨Subcomplex.lift (V ◁ stdSimplex.δ 0 ≫ Pt) ?_, Subcomplex.lift_ι _ _⟩
    rintro d _ ⟨z, rfl⟩ i
    refine (congrArg (fun F => F.obj i ∈ outputOf c) (ConcreteCategory.congr_hom
      (NatTrans.congr_app hPt₁ d) ((V ◁ stdSimplex.δ 0).app d z))).mpr ?_
    change (ComposableArrows.mk₂ (crossHom c) (endHom c)).obj
      (Fin.succAbove 0 (stdSimplex.asOrderHom z.2 i)) ∈ _
    generalize stdSimplex.asOrderHom z.2 i = b
    obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hG : G ≫ outputBase ω β c = fst _ _ ≫ a₀ := by
    rw [outputBase, reassoc_of% hGι, reassoc_of% hPt₂, h.path_base,
      whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
  have hG₀ : ι₀ ≫ G = toOutput ω c := by
    rw [← cancel_mono (outputPoints ω c).ι, Category.assoc, hGι,
      show toOutput ω c ≫ (outputPoints ω c).ι = ι₁ ≫ sourcePoints ω c from Subcomplex.lift_ι _ _,
      ← hδ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ Pt) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    simp only [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, ι₁_snd_assoc, SSet.const_comp]
    exact congrArg SSet.const (by decide)
  have hG₁ : ι₁ ≫ G = h.target ≫ toEnd ω c := by
    rw [← cancel_mono (outputPoints ω c).ι, Category.assoc, hGι, Category.assoc, toEnd_ι]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hPt₁, whiskerLeft_snd_assoc, ι₁_snd_assoc,
        Category.assoc, toPoints, pullback.lift_fst, SSet.const_comp]
      exact (congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans (SSet.comp_const _ _).symm
    · rw [Category.assoc, Category.assoc, hPt₂, Category.assoc, toPoints_snd,
        ← h.ι₁_path, ← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc]
      refine congrArg (· ≫ h.path) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      simp only [Category.assoc, whiskerLeft_snd, ι₁_snd, ι₁_snd_assoc, SSet.const_comp]
      exact congrArg SSet.const (by decide)
  let P : (V ⊗ Δ[1]) ⊗ Δ[1] ⟶ V ⊗ Δ[2] :=
    (α_ V (Δ[1] : SSet.{w}) Δ[1]).hom ≫ V ◁ LanglandsSpectral.squareToTriangle
  have hP₀ : (ι₀ : V ⊗ (Δ[1] : SSet.{w}) ⟶ _) ≫ P = fst _ _ ≫ triangleVertex V 0 := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => rfl)
  have hP₁ : (ι₁ : V ⊗ (Δ[1] : SSet.{w}) ⟶ _) ≫ P = V ◁ stdSimplex.δ 0 := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_)
    change (if (1 : Fin 2) = 0 then (0 : Fin 3) else
      if stdSimplex.asOrderHom z.2 i = 0 then 1 else 2) =
        Fin.succAbove 0 (stdSimplex.asOrderHom z.2 i)
    generalize stdSimplex.asOrderHom z.2 i = a
    revert a
    decide
  have hP₀' : (ι₀ : V ⟶ _) ▷ (Δ[1] : SSet.{w}) ≫ P = V ◁ stdSimplex.δ 2 := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_)
    change (if stdSimplex.asOrderHom z.2 i = 0 then (0 : Fin 3) else
      if (0 : Fin 2) = 0 then 1 else 2) = Fin.succAbove 2 (stdSimplex.asOrderHom z.2 i)
    generalize stdSimplex.asOrderHom z.2 i = a
    revert a
    decide
  have hP₁' : (ι₁ : V ⟶ _) ▷ (Δ[1] : SSet.{w}) ≫ P = V ◁ stdSimplex.δ 1 := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_)
    change (if stdSimplex.asOrderHom z.2 i = 0 then (0 : Fin 3) else
      if (1 : Fin 2) = 0 then 1 else 2) = Fin.succAbove 1 (stdSimplex.asOrderHom z.2 i)
    generalize stdSimplex.asOrderHom z.2 i = a
    revert a
    decide
  have hx : ∀ z : V ⟶ V ⊗ Δ[2], z = triangleVertex V 0 → z ≫ Pt = toPoints ω σ (startPart c) := by
    rintro _ rfl
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hPt₁, triangleVertex, lift_snd_assoc, toPoints,
        pullback.lift_fst, SSet.const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    · rw [Category.assoc, hPt₂, toPoints_snd, ← h.ι₀_path, ← Category.assoc]
      refine congrArg (· ≫ h.path) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp [triangleVertex]
      · simp only [triangleVertex, Category.assoc, whiskerLeft_snd, lift_snd_assoc, ι₀_snd,
          SSet.const_comp]
        exact congrArg SSet.const (by decide)
  let x : (sectionsOn p a₀) _⦋0⦌ := SSet.yonedaEquiv (partValue (startPart c) hs)
  obtain ⟨e, hen, hef⟩ := exists_edgeBetween (p := p) (a := fst V (Δ[1] : SSet.{w}) ≫ a₀)
    (y := (sectionsPullback p (fst V Δ[1]) rfl).app _ x) (z := (sectionsPullback p G hG).app _ y)
    (P ≫ Pt ≫ s) (partsPositions (partEdge (crossHom c)))
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (P ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (Pt ≫ ·) hs.1))).trans ?_)
      rw [hPt]
      exact whiskerLeft_square_comp LanglandsSpectral.squareToTriangle_σ _ a₀)
    (by rw [familyAt_sectionsPullback, familyAt_partValue, reassoc_of% hP₀,
      ← Category.assoc (triangleVertex V 0), hx _ rfl])
    (by rw [familyAt_sectionsPullback, hyf, reassoc_of% hP₁, reassoc_of% hGι])
    (by
      rw [pointedSetAt_sectionsPullback, pointedSetAt_partValue]
      exact congrArg ((nerveMap (SubOperation.toFinPtd σ)).app _)
        ((yonedaEquiv_symm_app_zero _).trans (nerve.edgeMk (crossHom c)).src_eq))
    (by
      rw [pointedSetAt_sectionsPullback, hyn]
      exact congrArg ((nerveMap (SubOperation.toFinPtd σ)).app _)
        ((yonedaEquiv_symm_app_one _).trans (nerve.edgeMk (crossHom c)).tgt_eq))
  have hsrc : (sectionsPullback p ι₀ (ι₀_fst_assoc (X := V) a₀)).app _
      ((sectionsPullback p (fst V Δ[1]) rfl).app _ x) = x := by
    refine familyAt_ext ?_ ?_
    · rw [pointedSetAt_sectionsPullback, pointedSetAt_sectionsPullback]
    · rw [familyAt_sectionsPullback, familyAt_sectionsPullback, ι₀_fst_assoc]
  have htgt : (sectionsPullback p ι₀ (ι₀_fst_assoc (X := V) a₀)).app _
      ((sectionsPullback p G hG).app _ y) =
        (sectionsPullback p (toOutput ω c) (toOutput_base ω β c)).app _ y := by
    refine familyAt_ext ?_ ?_
    · rw [pointedSetAt_sectionsPullback, pointedSetAt_sectionsPullback,
        pointedSetAt_sectionsPullback]
    · rw [familyAt_sectionsPullback, familyAt_sectionsPullback, familyAt_sectionsPullback,
        reassoc_of% hG₀]
  let θ : Edge x ((sectionsPullback p (toOutput ω c) (toOutput_base ω β c)).app _ y) :=
    Edge.mk ((sectionsPullback p ι₀ (ι₀_fst_assoc (X := V) a₀)).app _ e.edge)
      ((e.map _).src_eq.trans hsrc) ((e.map _).tgt_eq.trans htgt)
  have he₁ : (sectionsPullback p ι₁ (ι₁_fst_assoc (X := V) a₀)).app _ e.edge =
      (h.valueEdge hs).edge := by
    refine edgeFamily_ext ?_ ?_
    · rw [proj_sectionsPullback, hen, proj_valueEdge, yonedaEquiv_partsPositions,
        yonedaEquiv_partsPositions]
      obtain ⟨r, hr⟩ := toFinPtd_map_of_eq (endHom c) rfl rfl
      refine ComposableArrows.ext₁ rfl rfl ?_
      rw [show pushHom c = crossHom c ≫ endHom c from
        Subsingleton.elim (α := SubOperation.Hom _ _) _ _, Functor.map_comp, hr]
      exact ((Category.id_comp _).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)))).symm
    · rw [edgeFamily_sectionsPullback, hef, edgeFamily_valueEdge, reassoc_of% hP₁',
        reassoc_of% hδ₁]
  refine ⟨x, y, θ, hyf, hyn, ?_, ?_, ?_⟩
  · change edgeFamily ((sectionsPullback p ι₀ _).app _ e.edge) = _
    rw [edgeFamily_sectionsPullback, hef, reassoc_of% hP₀', reassoc_of% hδ₂]
  · exact (proj_sectionsPullback _ _ _).trans hen
  have := isEquivalence_sectionsFunctor_toEnd (β := β) c hp hW
  have hye : (sectionsPullback p (toEnd ω c) (toEnd_base ω β c)).app _ y =
      SSet.yonedaEquiv (partValue (endPart c) hs) := by
    refine familyAt_ext ?_ ?_
    · rw [pointedSetAt_sectionsPullback, hyn, pointedSetAt_partValue]
      exact ComposableArrows.ext₀ rfl
    · rw [familyAt_sectionsPullback, familyAt_partValue, hyf, toEnd_ι_assoc]
  exact isUniversalOver_of_cylinder hp (toEnd ω c) (toEnd_base ω β c) h.target h.target_base G hG
    (toOutput ω c) (toOutput_base ω β c) hG₀ hG₁ hye e θ (h.valueEdge hs) rfl he₁ hh

end LanglandsTheory

end
