import Canon.Lemmas.LanglandsTheory.Family.BoxGeometry
import Canon.Lemmas.LanglandsTheory.Family.RelevelParts

/-!
# Prism sections on one output as maps to sections

A prism section on the points over the parts of one output gives, along maps of a parameter to
times, levels and parameters where it is defined, maps to the coCartesian sections on the space of
the operation and on the points at level one.  Such maps are determined by these components.

## Main definitions and results

* `LanglandsTheory.IsSourceData`, `LanglandsTheory.IsOutputData`
* `LanglandsTheory.exists_isSourceData`, `LanglandsTheory.exists_isOutputData`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat InfinityCat.MarkedPair LanglandsSpectral

noncomputable section

namespace LanglandsTheory

/-- Maps to sections are determined by their families and their pointed sets. -/
theorem sectionsOn_hom_ext {B E K L : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B}
    {k k' : L ⟶ sectionsOn p a}
    (h : K ◁ k ≫ familiesMap p (a ▷ NFin.{w}) = K ◁ k' ≫ familiesMap p (a ▷ NFin.{w}))
    (h' : k ≫ coCartesianSectionsProj p (a ▷ NFin.{w}) =
      k' ≫ coCartesianSectionsProj p (a ▷ NFin.{w})) : k = k' :=
  coCartesianFamilies_hom_ext (by rw [uncurry_eq_familiesMap, uncurry_eq_familiesMap]; exact h) h'

/-- Pullback restricts the tautological family. -/
theorem whiskerLeft_sectionsPullback_familiesMap {B E K K' : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}}
    {a : K ⟶ B} {a' : K' ⟶ B} (f : K' ⟶ K) (hf : f ≫ a = a') :
    K' ◁ sectionsPullback p f hf ≫ familiesMap p (a' ▷ NFin.{w}) =
      f ▷ (sectionsOn p a) ≫ familiesMap p (a ▷ NFin.{w}) := by
  rw [familiesMap, familiesMap, ← MonoidalClosed.uncurry_natural_left,
    reassoc_of% (sectionsPullback_ι p f hf), whiskerRight_fst, ← Category.assoc,
    MonoidalClosed.uncurry_pre_app]

/-- The family of a pulled back map to sections. -/
theorem family_sectionsPullback_app {B E K K' L : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B}
    {a' : K' ⟶ B} (f : K' ⟶ K) (hf : f ≫ a = a') (k : L ⟶ sectionsOn p a) {d : SimplexCategoryᵒᵖ}
    (x : (K' ⊗ L).obj d) :
    (K' ◁ (k ≫ sectionsPullback p f hf) ≫ familiesMap p (a' ▷ NFin.{w})).app d x =
      (K ◁ k ≫ familiesMap p (a ▷ NFin.{w})).app d (f.app d x.1, x.2) := by
  have e : K' ◁ (k ≫ sectionsPullback p f hf) ≫ familiesMap p (a' ▷ NFin.{w}) =
      f ▷ L ≫ K ◁ k ≫ familiesMap p (a ▷ NFin.{w}) := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whiskerLeft_sectionsPullback_familiesMap, whisker_exchange_assoc]
  have key : ∀ g : K ⊗ L ⟶ E, (f ▷ L ≫ g).app d x = g.app d (f.app d x.1, x.2) := fun _ => rfl
  rw [e]
  exact key (K ◁ k ≫ familiesMap p (a ▷ NFin.{w}))

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {σ : ComposableArrows O 1} {p : E ⟶ B ⊗ NFin.{w}}
  {c : Fin (π.obj (σ.obj 1)).card} {L T : SSet.{w}}

variable (ω c) in
/-- The points from the space of the operation at the times, levels and parameters. -/
abbrev sourceAt (time level : L ⟶ Δ[1]) (param : L ⟶ T) :
    partSpace ω (startPart c) ⊗ L ⟶ (partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T :=
  lift (lift (partSpace ω (startPart c) ◁ level ≫ sourcePoints ω c) (snd _ _ ≫ time))
    (snd _ _ ≫ param)

variable (ω c) in
/-- The points at level one at the times and parameters. -/
abbrev outputAt (time : L ⟶ Δ[1]) (param : L ⟶ T) :
    (outputPoints ω c : SSet.{w}) ⊗ L ⟶ (partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T :=
  lift (lift (fst _ _ ≫ (outputPoints ω c).ι) (snd _ _ ≫ time)) (snd _ _ ≫ param)

variable {R : ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T).Subcomplex} (f : (R : SSet.{w}) ⟶ E)

/-- A map to the sections on the space of the operation that is `f` at the given times, levels and
parameters. -/
structure IsSourceData (k : L ⟶ sectionsOn p (partSpace.base ω β (startPart c)))
    (time level : L ⟶ Δ[1]) (param : L ⟶ T) : Prop where
  /-- The pointed sets are the positions at the levels. -/
  proj : k ≫ coCartesianSectionsProj p _ = level ≫ partsPositions (partEdge (crossHom c))
  /-- The family is `f`. -/
  family : ∀ (d : SimplexCategoryᵒᵖ) (x : (partSpace ω (startPart c) ⊗ L).obj d),
    ∃ h : (sourceAt ω c time level param).app d x ∈ R.obj d,
      (partSpace ω (startPart c) ◁ k ≫ familiesMap p _).app d x = f.app d ⟨_, h⟩

/-- A map to the sections on the points at level one that is `f` at the given times and
parameters. -/
structure IsOutputData (k : L ⟶ sectionsOn p (outputBase ω β c))
    (time : L ⟶ Δ[1]) (param : L ⟶ T) : Prop where
  /-- The pointed sets are the positions at level one. -/
  proj : k ≫ coCartesianSectionsProj p _ = SSet.const (positionsVertex (raisedPart c))
  /-- The family is `f`. -/
  family : ∀ (d : SimplexCategoryᵒᵖ) (x : ((outputPoints ω c : SSet.{w}) ⊗ L).obj d),
    ∃ h : (outputAt ω c time param).app d x ∈ R.obj d,
      ((outputPoints ω c : SSet.{w}) ◁ k ≫ familiesMap p _).app d x = f.app d ⟨_, h⟩

variable {f} {k : L ⟶ sectionsOn p (partSpace.base ω β (startPart c))}
  {m : L ⟶ sectionsOn p (outputBase ω β c)} {time level : L ⟶ Δ[1]} {param : L ⟶ T}

/-- Source data are unique. -/
theorem IsSourceData.eq (h : IsSourceData f k time level param)
    {k' : L ⟶ sectionsOn p (partSpace.base ω β (startPart c))} {time' level' : L ⟶ Δ[1]}
    {param' : L ⟶ T} (h' : IsSourceData f k' time' level' param') (ht : time = time')
    (hl : level = level') (hp : param = param') : k = k' := by
  subst ht hl hp
  refine sectionsOn_hom_ext (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    (h.proj.trans h'.proj.symm)
  obtain ⟨_, e⟩ := h.family d x
  obtain ⟨_, e'⟩ := h'.family d x
  exact e.trans e'.symm

/-- Output data are unique. -/
theorem IsOutputData.eq (h : IsOutputData f m time param)
    {m' : L ⟶ sectionsOn p (outputBase ω β c)} {time' : L ⟶ Δ[1]} {param' : L ⟶ T}
    (h' : IsOutputData f m' time' param') (ht : time = time') (hp : param = param') : m = m' := by
  subst ht hp
  refine sectionsOn_hom_ext (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    (h.proj.trans h'.proj.symm)
  obtain ⟨_, e⟩ := h.family d x
  obtain ⟨_, e'⟩ := h'.family d x
  exact e.trans e'.symm

/-- Source data restrict along maps. -/
theorem IsSourceData.comp (h : IsSourceData f k time level param) {L' : SSet.{w}} (φ : L' ⟶ L) :
    IsSourceData f (φ ≫ k) (φ ≫ time) (φ ≫ level) (φ ≫ param) :=
  ⟨by rw [Category.assoc, h.proj, Category.assoc],
    fun d x => h.family d (x.1, φ.app d x.2)⟩

/-- Output data restrict along maps. -/
theorem IsOutputData.comp (h : IsOutputData f m time param) {L' : SSet.{w}} (φ : L' ⟶ L) :
    IsOutputData f (φ ≫ m) (φ ≫ time) (φ ≫ param) :=
  ⟨by rw [Category.assoc, h.proj, SSet.comp_const],
    fun d x => h.family d (x.1, φ.app d x.2)⟩

/-- The space of the operation at level one lies at that level. -/
theorem toOutput_outputAt (time : L ⟶ Δ[1]) (param : L ⟶ T) :
    toOutput ω c ▷ L ≫ outputAt ω c time param =
      sourceAt ω c time (SSet.const (stdSimplex.obj₀Equiv.symm 1)) param := by
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
  · simp only [Category.assoc, lift_fst, whiskerRight_fst_assoc]
    refine (congrArg (fst _ _ ≫ ·) (Subcomplex.lift_ι _ _ : toOutput ω c ≫ _ = _)).trans ?_
    simp only [← Category.assoc]
    refine congrArg (· ≫ sourcePoints ω c) ?_
    ext : 1 <;> simp [SSet.comp_const]
  · simp
  · simp

/-- Output data pull back to source data at level one. -/
theorem IsOutputData.restrict (h : IsOutputData f m time param) :
    IsSourceData f (m ≫ sectionsPullback p (toOutput ω c) (toOutput_base ω β c)) time
      (SSet.const (stdSimplex.obj₀Equiv.symm 1)) param := by
  refine ⟨?_, fun d x => ?_⟩
  · rw [Category.assoc, sectionsPullback_proj, h.proj, SSet.const_comp]
    refine congrArg SSet.const ?_
    refine congrArg ((nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}).app _) ?_
    exact ((yonedaEquiv_symm_app_one _).trans (nerve.edgeMk (crossHom c)).tgt_eq).symm
  · obtain ⟨hm, e⟩ := h.family d ((toOutput ω c).app d x.1, x.2)
    have he : (sourceAt ω c time (SSet.const (stdSimplex.obj₀Equiv.symm 1)) param).app d x =
        (outputAt ω c time param).app d ((toOutput ω c).app d x.1, x.2) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (toOutput_outputAt time param) d) x).symm
    refine ⟨he ▸ hm, Eq.trans (Eq.trans ?_ e) (congrArg (f.app d) (Subtype.ext he.symm))⟩
    exact family_sectionsPullback_app (toOutput ω c) (toOutput_base ω β c) m x

variable (hf : IsMarkedSection p (fst _ _ ≫ partPoints.base ω β σ) (prismEdges ω σ) f)

include hf

/-- Source data exist where the section is defined. -/
theorem exists_isSourceData (time level : L ⟶ Δ[1]) (param : L ⟶ T)
    (hm : Subcomplex.range (sourceAt ω c time level param) ≤ R) :
    ∃ k : L ⟶ sectionsOn p (partSpace.base ω β (startPart c)),
      IsSourceData f k time level param := by
  let Φ : partSpace ω (startPart c) ⊗ L ⟶ E :=
    Subcomplex.lift (sourceAt ω c time level param) hm ≫ f
  obtain ⟨k, hk, hk'⟩ := exists_hom_coCartesianFamilies (q := p)
    (g := partSpace.base ω β (startPart c) ▷ NFin.{w}) Φ
    (level ≫ partsPositions (partEdge (crossHom c))) (by
      rw [Category.assoc, hf.comp, Subcomplex.lift_ι_assoc, lift_fst_assoc, lift_fst_assoc,
        Category.assoc, partsPoints_base (β := β) _ _ _ _ (Category.assoc _ _ _),
        ← MonoidalCategory.whiskerLeft_comp_assoc])
    fun e y => by
      obtain ⟨i, hi⟩ : ∃ i, time.app _ y = i := ⟨_, rfl⟩
      refine hf.edge _ (Or.inl ⟨?_, time.app _ y, σ_naturality_apply time 0 y⟩)
        ⟨param.app _ y, σ_naturality_apply param 0 y⟩
      change SubOperation.level (partAt ω σ _ 0) = SubOperation.level (partAt ω σ _ 1)
      have hl : ∀ j, stdSimplex.asOrderHom (level.app _ (L.σ 0 y)) j =
          stdSimplex.asOrderHom (level.app _ y) 0 := fun j => by
        rw [σ_naturality_apply level]
        exact congrArg (stdSimplex.asOrderHom (level.app _ y)) (Subsingleton.elim (α := Fin 1) _ _)
      exact (congrArg SubOperation.level ((partAt_sourcePoints ω c _ 0).trans
        (congrArg (fun a => if a = 0 then startPart c else raisedPart c) (hl 0)))).trans
          (congrArg SubOperation.level ((partAt_sourcePoints ω c _ 1).trans
            (congrArg (fun a => if a = 0 then startPart c else raisedPart c) (hl 1)))).symm
  rw [uncurry_eq_familiesMap] at hk
  exact ⟨k, hk', fun d x => ⟨hm _ ⟨x, rfl⟩, ConcreteCategory.congr_hom (NatTrans.congr_app hk d) x⟩⟩

/-- Output data exist where the section is defined. -/
theorem exists_isOutputData (time : L ⟶ Δ[1]) (param : L ⟶ T)
    (hm : Subcomplex.range (outputAt ω c time param) ≤ R) :
    ∃ m : L ⟶ sectionsOn p (outputBase ω β c), IsOutputData f m time param := by
  let Φ : (outputPoints ω c : SSet.{w}) ⊗ L ⟶ E :=
    Subcomplex.lift (outputAt ω c time param) hm ≫ f
  obtain ⟨k, hk, hk'⟩ := exists_hom_coCartesianFamilies (q := p)
    (g := outputBase ω β c ▷ NFin.{w}) Φ (SSet.const (positionsVertex (raisedPart c))) (by
      rw [Category.assoc, hf.comp, Subcomplex.lift_ι_assoc, lift_fst_assoc, lift_fst_assoc,
        Category.assoc, outputPoints_base]
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      simp [SSet.comp_const])
    fun e y => by
      refine hf.edge _ (Or.inl ⟨?_, time.app _ y, σ_naturality_apply time 0 y⟩)
        ⟨param.app _ y, σ_naturality_apply param 0 y⟩
      have hl : ∀ j, (partAt ω σ e.1 j).level = 1 := fun j => by
        rcases e.2 j with h | h <;> exact congrArg SubOperation.level h
      exact (hl 0).trans (hl 1).symm
  rw [uncurry_eq_familiesMap] at hk
  exact ⟨k, hk', fun d x => ⟨hm _ ⟨x, rfl⟩, ConcreteCategory.congr_hom (NatTrans.congr_app hk d) x⟩⟩

end LanglandsTheory

end
