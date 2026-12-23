import Canon.InfinityCat.CorrespondenceFamilyPullback
import Canon.Lemmas.InfinityCat.Filtered.LeftLifting
import Canon.Lemmas.InfinityCat.LeftAnodyne
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialModels
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsOperators

/-!
# Values at all the parts under one part

The points over an operation move, coherently and constantly in the base, to every operation under
it: the whole operation is initial among these and left fibrations lift from an initial vertex.  A
section on the parts of a chain then gives a functor from the parts under a given one to the
homotopy category of sections on the points of that one, so equations between values come from
the order of the parts.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7, §1.

## Main definitions and results

* `LanglandsTheory.Sections.UnderPoints`: the points moved to the operations under one.
* `LanglandsTheory.Sections.exists_underPoints`: they exist.
* `LanglandsTheory.Sections.underValues`: the values of a section at the parts under one.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory.Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n m : ℕ} {σ : ComposableArrows O n}
  {B E W : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) {p : E ⟶ B ⊗ NFin.{w}}

/-- The operation itself among those under it. -/
abbrev wholeVertex (ρ : Operation π) {K : SSet.{w}} : K ⟶ nerve (Under ρ) :=
  SSet.const (nerveEquiv.symm (Under.mk (𝟙 ρ)))

/-- The points over an operation moved to the operations under it. -/
structure UnderPoints (ρ : Operation π) where
  /-- The moved points. -/
  path : operationPoints ω ρ ⊗ nerve (Under ρ) ⟶ W
  /-- They lie over the operations. -/
  path_toOperation : path ≫ ω = snd _ _ ≫ nerveMap (Under.forget ρ)
  /-- They are constant in the base. -/
  path_base : path ≫ β = fst _ _ ≫ operationPoints.base ω β ρ
  /-- At the operation itself they are the points. -/
  start : lift (𝟙 _) (wholeVertex ρ) ≫ path = pullback.snd _ _

/-- An initial vertex, times anything, is left anodyne. -/
theorem leftAnodyne_initial_whiskerRight {C : Type w} [Category.{0} C] {c₀ : C}
    (hc₀ : IsInitial c₀) (K : SSet.{w}) :
    leftAnodyne ((SSet.const (nerveEquiv.symm c₀) : (Δ[0] : SSet.{w}) ⟶ nerve C) ▷ K) := by
  have hi₀ : leftAnodyne (SSet.const (nerveEquiv.symm c₀) : (Δ[0] : SSet.{w}) ⟶ nerve C) :=
    (congrArg (fun f : (Δ[0] : SSet.{w}) ⟶ nerve C => leftAnodyne f)
      (SSet.yonedaEquiv_symm_zero (nerveEquiv.symm c₀))).mp
      (sectionArrows.leftAnodyne_vertex_of_isInitial hc₀)
  refine fun {Y T} r hr => ⟨fun {u v} sq => ?_⟩
  let e : ∀ (Z T : SSet.{w}), (Z ⊗ ((⊥ : K.Subcomplex) : SSet.{w}) ⟶ T) := fun Z T =>
    { app := fun _ => ↾fun z => z.2.2.elim
      naturality := fun _ _ _ => by ext z; exact z.2.2.elim }
  obtain ⟨L, hL, hLu, -⟩ := hr.exists_lift_pushoutProduct _ (⊥ : K.Subcomplex).ι
    (leftAnodyne_pushoutObjObjι' _ hi₀) v u (e _ Y) sq.w
    (by ext n z; exact z.2.2.elim) (by ext n z; exact z.2.2.elim)
  exact ⟨⟨⟨L, hLu, hL⟩⟩⟩

/-- **The points over an operation move to all operations under it.** -/
theorem exists_underPoints (hW : leftFibrations (lift ω β)) (ρ : Operation π) :
    Nonempty (UnderPoints ω β ρ) := by
  let K := operationPoints ω ρ
  let i : (Δ[0] : SSet.{w}) ⟶ nerve (Under ρ) := wholeVertex ρ
  have hi : leftAnodyne (i ▷ K) := leftAnodyne_initial_whiskerRight Under.mkIdInitial K
  have hlift := hi _ hW
  have sq : CommSq (snd _ K ≫ pullback.snd _ _) (i ▷ K) (lift ω β)
      (lift (fst _ K ≫ nerveMap (Under.forget ρ)) (snd _ K ≫ operationPoints.base ω β ρ)) := by
    refine ⟨CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · simp only [Category.assoc, lift_fst, whiskerRight_fst_assoc, i]
      rw [← pullback.condition]
      refine (congrArg (snd _ K ≫ ·) (SSet.comp_const _ _)).trans ((SSet.comp_const _ _).trans ?_)
      refine Eq.trans ?_ (congrArg (fst _ K ≫ ·) (SSet.const_comp _ _)).symm
      refine Eq.trans ?_ (SSet.comp_const _ _).symm
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    · simp only [Category.assoc, lift_snd, whiskerRight_snd_assoc, operationPoints.base]
  refine ⟨⟨(β_ K _).hom ≫ sq.lift, ?_, ?_, ?_⟩⟩
  · have h := congrArg (· ≫ fst _ _) sq.fac_right
    simp only [Category.assoc, lift_fst] at h
    rw [Category.assoc, h, braiding_hom_fst_assoc]
  · have h := congrArg (· ≫ snd _ _) sq.fac_right
    simp only [Category.assoc, lift_snd] at h
    rw [Category.assoc, h, braiding_hom_snd_assoc]
  · have e : lift (𝟙 K) (wholeVertex ρ) ≫ (β_ K _).hom =
        lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫ i ▷ K := by
      rw [lift_whiskerRight]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, braiding_hom_fst, lift_snd, lift_fst, i]
        exact (SSet.comp_const _ _).symm
      · simp only [Category.assoc, braiding_hom_snd, lift_fst, lift_snd]
    rw [reassoc_of% e, sq.fac_left, lift_snd_assoc, Category.id_comp]

variable {ω β}

/-- The moved points over the parts under a part. -/
abbrev underPath {x : SubOperation π σ}
    (P : UnderPoints ω β ((SubOperation.toOperation σ).obj x)) :
    partSpace ω x ⊗ nerve (Under x) ⟶ W :=
  _ ◁ nerveMap (Under.post (SubOperation.toOperation σ)) ≫ P.path

/-- They lie over the parts. -/
theorem underPath_toOperation {x : SubOperation π σ}
    (P : UnderPoints ω β ((SubOperation.toOperation σ).obj x)) :
    underPath P ≫ ω = snd _ _ ≫ nerveMap (Under.forget x) ≫
      nerveMap (SubOperation.toOperation σ) := by
  rw [Category.assoc, P.path_toOperation, whiskerLeft_snd_assoc]
  rfl

/-- They are constant in the base. -/
theorem underPath_base {x : SubOperation π σ}
    (P : UnderPoints ω β ((SubOperation.toOperation σ).obj x)) :
    underPath P ≫ β = fst _ _ ≫ partSpace.base ω β x := by
  rw [Category.assoc, P.path_base, whiskerLeft_fst_assoc]

variable {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)

section Along

variable {C : Type w} [Category.{0} C] (Γ : C ⥤ SubOperation π σ) {K : SSet.{w}} {a : K ⟶ B}
  (H : K ⊗ nerve C ⟶ W)
  (hω : H ≫ ω = snd _ _ ≫ nerveMap Γ ≫ nerveMap (SubOperation.toOperation σ))
  (hβ : H ≫ β = fst _ _ ≫ a)

/-- The values of a section along a diagram of parts with points over it, as a functor to the
sections on the parameters. -/
def valuesAlong : C ⥤ SectionsHo p a :=
  nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (partsValue (nerveMap Γ) H hω a hβ hs))

/-- The positions of a value. -/
theorem index_obj_valuesAlong (c : C) :
    (sectionsIndex p a).obj ((valuesAlong hs Γ H hω hβ).obj c) =
      (SubOperation.toFinPtd σ).obj (Γ.obj c) :=
  congrArg (fun F : ComposableArrows FinPtd.{w} 0 => F.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (partsValue_proj (nerveMap Γ) H hω a hβ hs) (op ⦋0⦌)) (nerveEquiv.symm c))

/-- A value on an arrow lies over the map of positions. -/
theorem isHomLift_valuesAlong {c c' : C} (f : c ⟶ c') :
    (sectionsIndex p a).IsHomLift ((SubOperation.toFinPtd σ).map (Γ.map f))
      ((valuesAlong hs Γ H hω hβ).map f) := by
  refine isHomLift_homMk _ ((nerve.edgeMk f).map (partsValue (nerveMap Γ) H hω a hβ hs)) _ ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (partsValue_proj (nerveMap Γ) H hω a hβ hs) (op ⦋1⦌)) (nerve.edgeMk f).edge).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Values along a diagram restrict. -/
theorem valuesAlong_comp {C' : Type w} [Category.{0} C'] (G : C' ⥤ C)
    (hω' : (K ◁ nerveMap G ≫ H) ≫ ω =
      snd _ _ ≫ nerveMap (G ⋙ Γ) ≫ nerveMap (SubOperation.toOperation σ))
    (hβ' : (K ◁ nerveMap G ≫ H) ≫ β = fst _ _ ≫ a) :
    valuesAlong hs (G ⋙ Γ) (K ◁ nerveMap G ≫ H) hω' hβ' =
      G ⋙ valuesAlong hs Γ H hω hβ := by
  have h := partsValue_whiskerLeft (nerveMap Γ) H hω a hβ hs (nerveMap G) hω' hβ'
  rw [valuesAlong, valuesAlong, ← Functor.assoc, ← nerveToHo_comp_nerveMap, Functor.assoc]
  refine congrArg (nerveToHo ⋙ ·) ?_
  refine Eq.trans ?_ (congrArg Cat.Hom.toFunctor
    (SSet.hoFunctor.map_comp (nerveMap G) (partsValue (nerveMap Γ) H hω a hβ hs)))
  exact congrArg (fun r => mapHomotopyCategory ((truncation 2).map r)) h

/-- Values on pulled-back parameters are pullbacks of values. -/
theorem valuesAlong_whiskerRight {K' : SSet.{w}} {a' : K' ⟶ B} (f : K' ⟶ K) (hf : f ≫ a = a')
    {H' : K' ⊗ nerve C ⟶ W} (hH : f ▷ nerve C ≫ H = H')
    (hω' : H' ≫ ω = snd _ _ ≫ nerveMap Γ ≫ nerveMap (SubOperation.toOperation σ))
    (hβ' : H' ≫ β = fst _ _ ≫ a') :
    valuesAlong hs Γ H' hω' hβ' = valuesAlong hs Γ H hω hβ ⋙ sectionsFunctor p f hf := by
  have h := partsValue_comp p (nerveMap Γ) H hω hβ hs f hf hH hω' hβ'
  rw [valuesAlong, valuesAlong, Functor.assoc]
  refine congrArg (nerveToHo ⋙ ·) ?_
  refine Eq.trans ?_ (congrArg Cat.Hom.toFunctor
    (SSet.hoFunctor.map_comp (partsValue (nerveMap Γ) H hω a hβ hs) (sectionsPullback p f hf)))
  exact congrArg (fun r => mapHomotopyCategory ((truncation 2).map r)) h

/-- The values of a section on a restricted chain are values on the chain. -/
theorem valuesAlong_restrict (τ : Fin (m + 1) →o Fin (n + 1))
    (Γ' : C ⥤ SubOperation π (σ.whiskerLeft τ.monotone.functor))
    (hΓ : Γ' ⋙ SubOperation.restrict σ τ = Γ)
    (hω' : H ≫ ω = snd _ _ ≫ nerveMap Γ' ≫ nerveMap (SubOperation.toOperation _)) :
    valuesAlong (hs.restrict _ _ _ τ) Γ' H hω' hβ = valuesAlong hs Γ H hω hβ := by
  rw [valuesAlong, valuesAlong,
    partsValue_restrict (nerveMap Γ) H hω a hβ τ (nerveMap Γ') hω' (by rw [← hΓ]; rfl) hs]

/-- The values of the section pulled back along a map of spaces are those at the image points. -/
theorem valuesAlong_map {W' : SSet.{w}} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B}
    (g : W' ⟶ W) (hgω : g ≫ ω = ω') (hgβ : g ≫ β = β') {H' : K ⊗ nerve C ⟶ W'}
    (hω' : H' ≫ ω' = snd _ _ ≫ nerveMap Γ ≫ nerveMap (SubOperation.toOperation σ))
    (hβ' : H' ≫ β' = fst _ _ ≫ a) (hH : H' ≫ g = H) :
    valuesAlong (hs.comp_map p g hgω hgβ) Γ H' hω' hβ' = valuesAlong hs Γ H hω hβ := by
  subst hH
  rw [valuesAlong, valuesAlong]
  refine congrArg (fun r => nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map r)) ?_
  refine coCartesianSections_hom_ext ?_ ?_
  · rw [uncurry_partsValue, uncurry_partsValue, ← Category.assoc]
    refine congrArg (· ≫ s) (pullback.hom_ext ?_ ?_)
    · simp only [partPoints.map, Category.assoc, pullback.lift_fst]
    · simp only [partPoints.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  · rw [partsValue_proj, partsValue_proj]

variable [Quasicategory B] (hq : IsCoCartesianFamily p)

include hq in
/-- **A value on an arrow that keeps the level is universal.** -/
theorem isUniversalArrow_valuesAlong {c c' : C} (f : c ⟶ c')
    (hl : (Γ.obj c).level = (Γ.obj c').level) :
    Operators.IsUniversalArrow (sectionsIndex p a) ((valuesAlong hs Γ H hω hβ).map f) := by
  have := quasicategory_tensor_NFin B
  refine Operators.isUniversalArrow_edgeClass (sectionsCategory hq a)
    (e := (nerve.edgeMk f).map (partsValue (nerveMap Γ) H hω a hβ hs)) ?_
  refine (hq.1.isCoCartesianEdge_familiesProj_iff _).2 fun v => ?_
  have hu := congrArg (fun r => r.app (op ⦋1⦌) ((K.σ 0 v, (nerve.edgeMk f).edge)))
    (uncurry_partsValue (nerveMap Γ) H hω a hβ hs)
  rw [uncurry_eq_familiesMap] at hu
  refine Eq.mpr (congrArg (IsCoCartesianEdge p) hu) (hs.2 _ ?_)
  have hf : partsPoints (nerveMap Γ) H hω ≫
      pullback.fst (nerveMap (SubOperation.toOperation σ)) ω = snd _ _ ≫ nerveMap Γ :=
    pullback.lift_fst _ _ _
  refine (congrArg SubOperation.IsLevelEdge (ConcreteCategory.congr_hom
    (NatTrans.congr_app hf (op ⦋1⦌))
      ((K.σ 0 v, (nerve.edgeMk f).edge) : (K ⊗ nerve C : SSet.{w}) _⦋1⦌))).mpr ?_
  exact hl

end Along

/-- **The values of a section at the parts under a part**, in the sections on its points. -/
abbrev underValues {x : SubOperation π σ}
    (P : UnderPoints ω β ((SubOperation.toOperation σ).obj x)) :
    Under x ⥤ PartSections ω β p x :=
  valuesAlong hs (Under.forget x) (underPath P) (underPath_toOperation P) (underPath_base P)

/-- The value at the part itself. -/
theorem underValues_obj_mk_id {x : SubOperation π σ}
    (P : UnderPoints ω β ((SubOperation.toOperation σ).obj x)) :
    (underValues hs P).obj (Under.mk (𝟙 x)) = valueObj hs x := by
  refine congrArg HomotopyCategory.mk ?_
  change (partsValue (nerveMap (Under.forget x)) (underPath P) (underPath_toOperation P) _
    (underPath_base P) hs).app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 x))) = _
  let v : (Δ[0] : SSet.{w}) ⟶ nerve (Under x) := SSet.const (nerveEquiv.symm (Under.mk (𝟙 x)))
  have hv : (v ≫ nerveMap (Under.forget x) : _ ⟶ nerve (SubOperation π σ)) = partVertex x :=
    SSet.const_comp _ _
  have hw : v ≫ nerveMap (Under.post (SubOperation.toOperation σ)) =
      wholeVertex ((SubOperation.toOperation σ).obj x) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀
      (congrArg (StructuredArrow.mk (T := 𝟭 (Operation π)))
        ((SubOperation.toOperation σ).map_id x))))
  have hp : partSpace ω x ◁ v ≫ underPath P = fst _ _ ≫ pullback.snd _ _ := by
    rw [← P.start, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hw]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ P.path) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, lift_snd]
      exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm
  have h := partsValue_whiskerLeft (nerveMap (Under.forget x)) (underPath P)
    (underPath_toOperation P) _ (underPath_base P) hs v
    (by rw [Category.assoc, underPath_toOperation, whiskerLeft_snd_assoc, Category.assoc])
    (by rw [Category.assoc, underPath_base, whiskerLeft_fst_assoc])
  simp only [hv, hp] at h
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv h).symm
  rw [SSet.yonedaEquiv_comp]
  rfl

end LanglandsTheory.Sections

end
