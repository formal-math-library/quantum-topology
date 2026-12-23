import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.Positions
import Canon.Lemmas.LanglandsTheory.Sections.ValueArrows
import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges

/-!
# Values at a position of a tuple

A family of points at a position of a tuple reads sections over the tuple as sections along its
parameters with one position.  The values of a section over a constant chain at the parts with that
output are the images of its values in the sections over the tuple.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7, §1.

## Main definitions and results

* `LanglandsTheory.Sections.positionReading`: the reading of sections over the tuple.
* `LanglandsTheory.Sections.valuesAlong_forget`: values at the parts under a part are such readings.
* `LanglandsTheory.Sections.UnderFamily.exists_eq_map_of_valueStep`: comparisons between the
  values at the two middle levels.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory.Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W K : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B}
  {σ₀ : ComposableArrows O 0} {n : ℕ}

/-- A part of a constant chain has one position. -/
theorem card_leaves_constantChain (x : SubOperation π (constantChain σ₀ n)) :
    x.leaves.card = 1 :=
  card_leaves_eq_one x.root fun a =>
    ⟨fun h => Option.some_injective _ ((positionMap_map_self (σ := σ₀) (l := 0) a).symm.trans h),
      fun h => (positionMap_map_self (σ := σ₀) (l := 0) a).trans (congrArg some h)⟩

/-- A map of parts of a constant chain keeps the output. -/
theorem root_eq_of_hom_constantChain {x y : SubOperation π (constantChain σ₀ n)} (f : x ⟶ y) :
    y.root = x.root :=
  Option.some_injective _ ((positionMap_map_self (σ := σ₀) (l := 0) y.root).symm.trans f.map_root)

/-- A map of parts of a constant chain keeps the positions. -/
theorem exists_toFinPtd_map_constantChain {x y : SubOperation π (constantChain σ₀ n)} (f : x ⟶ y) :
    ∃ e, (SubOperation.toFinPtd _).map f = eqToHom e :=
  exists_toFinPtd_map_eq_eqToHom f (card_leaves_constantChain x) (card_leaves_constantChain y)
    fun _ hb => ⟨y.root, SubOperation.mem_leaves.2 (positionMap_map_self (σ := σ₀) (l := 0) y.root),
      (SubOperation.mem_leaves.1 hb).trans (congrArg some (root_eq_of_hom_constantChain f).symm)⟩

/-- The levels of the parts under a part. -/
def underLevels (x : SubOperation π (constantChain σ₀ n)) : Under x ⥤ LevelTriple n where
  obj c := tripleOf c.right
  map f := homOfLE (tripleOf_le f.right)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The parts under a part of a constant chain have its operation. -/
theorem forget_comp_toOperation (x : SubOperation π (constantChain σ₀ n)) :
    Under.forget x ⋙ SubOperation.toOperation _ =
      (Functor.const _).obj (positionOperation σ₀ x.root) := by
  refine CategoryTheory.Functor.hext (fun c => ?_) fun c c' f => ?_
  · exact congrArg (fun b => positionOperation σ₀ b) (root_eq_of_hom_constantChain c.hom)
  · have key : ∀ {b b' : Fin (π.obj (σ₀.obj 0)).card}, b = x.root → b' = x.root →
        ∀ φ : positionOperation σ₀ b ⟶ positionOperation σ₀ b',
          φ.pre = 𝟙 _ → φ.post = 𝟙 _ → HEq φ (𝟙 (positionOperation σ₀ x.root)) := by
      rintro b b' rfl rfl φ h₁ h₂
      exact heq_of_eq (Operation.Hom.ext h₁ h₂)
    exact key (root_eq_of_hom_constantChain c.hom) (root_eq_of_hom_constantChain c'.hom) _
      (σ₀.map_id _) (σ₀.map_id _)

section Reading

variable {r : Fin (π.obj (σ₀.obj 0)).card} (h : K ⟶ W)
  (hω : h ≫ ω = SSet.const (nerveEquiv.symm (positionOperation σ₀ r))) (hβ : h ≫ β = a)

/-- The points at a position among those over the parts. -/
abbrev readingPoints : K ⟶ partPoints ω (constantChain σ₀ 0) :=
  pullback.lift (SSet.const (nerveEquiv.symm (positionPart σ₀ r))) h
    ((const_positionPart_toOperation σ₀ r).trans hω.symm)

include hβ in
/-- They lie over the base with one position. -/
theorem readingPoints_base :
    readingPoints h hω ≫ vertexBase ω β σ₀ =
      MarkedPair.baseAt (a ▷ NFin.{w}) (NFin.pt 1) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [vertexBase, partPoints.base, MarkedPair.baseAt, Category.assoc, lift_fst,
      pullback.lift_snd_assoc, whiskerRight_fst, lift_fst_assoc, hβ, Category.id_comp]
  · simp only [vertexBase, partPoints.base, MarkedPair.baseAt, Category.assoc, lift_snd,
      whiskerRight_snd]
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pullback.lift_fst _ _ _))).trans ?_
    exact (SSet.const_comp _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ (congrArg FinPtd.of (card_leaves_constantChain _))))

/-- **The reading of sections over the tuple** at a family of points at a position. -/
def positionReading :
    vertexSections ω β p σ₀ ⟶
      (MarkedPair.sectionsAt p (a ▷ NFin.{w}) (NFin.pt 1) : SSet.{w}) :=
  (MarkedPair.exists_restrict (q := p) (t := stdSimplex.obj₀Equiv.symm 0) (readingPoints h hω)
    ((congrArg (readingPoints h hω ≫ ·) (MarkedPair.baseAt_fst _)).trans
      (readingPoints_base h hω hβ))).choose

/-- The family of the reading. -/
theorem positionReading_family :
    K ◁ positionReading (p := p) h hω hβ ≫ MarkedPair.sectionFamily p (a ▷ NFin.{w}) (NFin.pt 1) =
      readingPoints h hω ▷ _ ≫ vertexFamily ω β p σ₀ :=
  (MarkedPair.exists_restrict (q := p) (t := stdSimplex.obj₀Equiv.symm 0) (readingPoints h hω)
    ((congrArg (readingPoints h hω ≫ ·) (MarkedPair.baseAt_fst _)).trans
      (readingPoints_base h hω hβ))).choose_spec

/-- The reading in the homotopy category of sections along the parameters. -/
abbrev readingFunctor :
    ((truncation 2).obj (vertexSections ω β p σ₀)).HomotopyCategory ⥤ SectionsHo p a :=
  mapHomotopyCategory ((truncation 2).map (positionReading (p := p) h hω hβ ≫
    (fibre (coCartesianSectionsProj p (a ▷ NFin.{w})) (NFin.pt 1)).ι))

end Reading

variable {s : partPoints ω (constantChain σ₀ n) ⟶ E}
  (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)

/-- Edges with one underlying simplex have one class, up to their ends. -/
theorem exists_homMk_eq_of_edge_eq {V : SSet.{w}} {x y x' y' : V _⦋0⦌} (d : Edge x y)
    (d' : Edge x' y') (e : d.edge = d'.edge) :
    ∃ h₀ h₁, HomotopyCategory.homMk d.toTruncated =
      eqToHom h₀ ≫ HomotopyCategory.homMk d'.toTruncated ≫ eqToHom h₁ := by
  obtain rfl : x = x' := d.src_eq.symm.trans ((congrArg _ e).trans d'.src_eq)
  obtain rfl : y = y' := d.tgt_eq.symm.trans ((congrArg _ e).trans d'.tgt_eq)
  obtain rfl : d = d' := Edge.ext e
  exact ⟨rfl, rfl, by simp⟩

variable {x : SubOperation π (constantChain σ₀ n)} (h : K ⟶ W)
  (hω : h ≫ ω = SSet.const (nerveEquiv.symm (positionOperation σ₀ x.root))) (hβ : h ≫ β = a)

include hω in
/-- The points at the parts under a part. -/
theorem fst_comp_toOperation :
    (fst K (nerve (Under x)) ≫ h) ≫ ω =
      snd _ _ ≫ nerveMap (Under.forget x) ≫ nerveMap (SubOperation.toOperation _) := by
  rw [Category.assoc, hω]
  refine (SSet.comp_const _ _).trans (Eq.trans ?_ (congrArg (fun F => snd _ _ ≫ nerveMap F)
    (forget_comp_toOperation x)).symm)
  exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => rfl)

omit [Category.{0} O] in
include hβ in
/-- They are constant in the base. -/
theorem fst_comp_base {C : SSet.{w}} : (fst K C ≫ h) ≫ β = fst _ _ ≫ a := by
  rw [Category.assoc, hβ]

/-- A value at a chain of parts under a part is a reading. -/
theorem partsValue_forget {m : ℕ} (F : ComposableArrows (Under x) m) :
    SSet.yonedaEquiv.symm F ≫ partsValue (nerveMap (Under.forget x)) (fst _ _ ≫ h)
        (fst_comp_toOperation h hω) a (fst_comp_base h hβ) hs =
      valueSimplex ω β p σ₀ hs ⟨fun i => tripleOf (F.obj i).right,
          fun _ _ l => tripleOf_le (F.map (homOfLE l)).right⟩ ≫ positionReading h hω hβ ≫
        (fibre (coCartesianSectionsProj p (a ▷ NFin.{w})) (NFin.pt 1)).ι := by
  let g : Fin (m + 1) →o LevelTriple n :=
    ⟨fun i => tripleOf (F.obj i).right, fun _ _ l => tripleOf_le (F.map (homOfLE l)).right⟩
  refine coCartesianSections_hom_ext ?_ ?_
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, uncurry_partsValue, Category.assoc,
      Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
    refine Eq.trans ?_ (congrArg (K ◁ _ ≫ ·) (positionReading_family h hω hβ)).symm
    rw [whisker_exchange_assoc, whiskerLeft_valueSimplex]
    simp only [← Category.assoc]
    refine congrArg (· ≫ s) (hom_ext_of_partAt (fun d z k => ?_) ?_)
    · let G : ComposableArrows (Under x) d.unop.len :=
        ((SSet.yonedaEquiv (X := nerve (Under x)) (n := ⦋m⦌)).symm F).app d z.2
      have h₁ : (pullback.fst (nerveMap (SubOperation.toOperation _)) ω).app d
          ((partsPoints (nerveMap (Under.forget x)) (fst _ _ ≫ h)
            (fst_comp_toOperation h hω)).app d ((K ◁ SSet.yonedaEquiv.symm F).app d z)) =
            G ⋙ Under.forget x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app
          (show partsPoints (nerveMap (Under.forget x)) (fst _ _ ≫ h)
              (fst_comp_toOperation h hω) ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _) d) _
      refine (congrArg (fun F => F.obj k) h₁).trans
        (Eq.symm ((partAt_insertParts ω σ₀ g _ k).trans ?_))
      have h₂ := congrArg (fun F => F.obj k) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (show readingPoints h hω ≫ pullback.fst (nerveMap (SubOperation.toOperation _)) ω = _
          from pullback.lift_fst _ _ _) d) z.1)
      exact part_ext rfl ((congr_arg_heq SubOperation.root h₂).trans
        (heq_of_eq (root_eq_of_hom_constantChain (G.obj k).hom).symm))
    · simp only [Category.assoc, partsPoints, insertParts_snd, pullback.lift_snd,
        whiskerLeft_fst_assoc, whiskerRight_fst_assoc]
  · simp only [Category.assoc]
    rw [partsValue_proj]
    refine Eq.trans ?_ ((congrArg (fun t => valueSimplex ω β p σ₀ hs g ≫ positionReading h hω hβ ≫ t)
      (fibre_ι_comp _ _)).trans ((congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans
        (SSet.comp_const _ _))).symm
    refine SSet.yonedaEquiv.injective ?_
    refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_)
    have e : ∀ y : SubOperation π (constantChain σ₀ n),
        (SubOperation.toFinPtd _).obj y = FinPtd.of 1 := fun y =>
      congrArg FinPtd.of (card_leaves_constantChain y)
    refine CategoryTheory.Functor.ext (fun i => e _) fun i j f => ?_
    obtain ⟨e', he⟩ := exists_toFinPtd_map_constantChain (F.map f).right
    refine he.trans ?_
    change _ = eqToHom _ ≫ 𝟙 _ ≫ eqToHom _
    rw [Category.id_comp]
    exact (eqToHom_trans _ _).symm

/-- **Values at the parts under a part are readings of the values over the tuple.** -/
theorem valuesAlong_forget :
    valuesAlong hs (Under.forget x) (fst _ _ ≫ h) (fst_comp_toOperation h hω)
        (fst_comp_base h hβ) =
      underLevels x ⋙ LanglandsSpectral.valueFunctor hs ⋙ readingFunctor h hω hβ := by
  let Φ := partsValue (nerveMap (Under.forget x)) (fst _ _ ≫ h) (fst_comp_toOperation h hω) a
    (fst_comp_base h hβ) hs
  let Ψ := positionReading (p := p) h hω hβ ≫
    (fibre (coCartesianSectionsProj p (a ▷ NFin.{w})) (NFin.pt 1)).ι
  have hΦ : ∀ {m : ℕ} (F : ComposableArrows (Under x) m),
      Φ.app (op ⦋m⦌) F = Ψ.app _ (SSet.yonedaEquiv (valueSimplex ω β p σ₀ hs
        ⟨fun i => tripleOf (F.obj i).right,
          fun _ _ l => tripleOf_le (F.map (homOfLE l)).right⟩)) := fun F => by
    have e := congrArg SSet.yonedaEquiv (partsValue_forget hs h hω hβ F)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at e
    exact (congrArg _ (Equiv.apply_symm_apply _ _)).symm.trans e
  refine CategoryTheory.Functor.ext (fun c => ?_) fun c c' f => ?_
  · refine congrArg (HomotopyCategory.mk (V := (truncation 2).obj _)) ?_
    refine (hΦ (nerveEquiv.symm c)).trans ?_
    exact congrArg (fun g => Ψ.app _ (SSet.yonedaEquiv (valueSimplex ω β p σ₀ hs g)))
      (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  · obtain ⟨h₀, h₁, e⟩ := exists_homMk_eq_of_edge_eq ((nerve.edgeMk f).map Φ)
      ((valueEdge hs (tripleOf_le f.right)).map Ψ) ((hΦ (nerve.edgeMk f).edge).trans
        (congrArg (fun g => Ψ.app _ (SSet.yonedaEquiv (valueSimplex ω β p σ₀ hs g)))
          (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))))
    exact e

namespace UnderFamily

variable {ρ₀ : Operation π} (P : UnderFamily ω β a ρ₀)

/-- The points of a family at the end of an arrow. -/
abbrev pointsAt {ρ : Operation π} (u : ρ₀ ⟶ ρ) : K ⟶ W :=
  lift (𝟙 K) (SSet.const (nerveEquiv.symm (Under.mk u))) ≫ P.path

/-- They lie over the end. -/
theorem pointsAt_toOperation {ρ : Operation π} (u : ρ₀ ⟶ ρ) :
    P.pointsAt u ≫ ω = SSet.const (nerveEquiv.symm ρ) := by
  rw [Category.assoc, P.path_toOperation, lift_snd_assoc]
  refine (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

/-- They are constant in the base. -/
theorem pointsAt_base {ρ : Operation π} (u : ρ₀ ⟶ ρ) : P.pointsAt u ≫ β = a := by
  rw [Category.assoc, P.path_base, lift_fst_assoc, Category.id_comp]

/-- The values under a part of a constant chain are readings. -/
theorem values_constantChain (u : ρ₀ ⟶ positionOperation σ₀ x.root) :
    P.values hs (x := x) u = underLevels x ⋙ LanglandsSpectral.valueFunctor hs ⋙
      readingFunctor (P.pointsAt u) (P.pointsAt_toOperation u) (P.pointsAt_base u) := by
  have hpath : P.partPath (x := x) u = fst _ _ ≫ P.pointsAt u := by
    change _ ≫ P.path = fst _ _ ≫ lift _ _ ≫ P.path
    rw [← Category.assoc (fst _ _)]
    refine congrArg (· ≫ P.path) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
    · simp only [whiskerLeft_snd, Category.assoc, lift_snd]
      refine Eq.trans ?_ (SSet.comp_const _ _).symm
      have key : ∀ {A A' C C' : Under ρ₀}, A = A' → C = C' → ∀ (φ : A ⟶ C) (ψ : A' ⟶ C'),
          HEq φ.right ψ.right → HEq φ ψ := by
        rintro A _ C _ rfl rfl φ ψ h
        exact heq_of_eq (Under.UnderMorphism.ext (eq_of_heq h))
      let G : Under x ⥤ Under ρ₀ := Under.post (X := x) (SubOperation.toOperation _) ⋙
        Under.map (show ρ₀ ⟶ (SubOperation.toOperation _).obj x from u)
      have hobj : ∀ c : Under x, G.obj c = Under.mk u := fun c => by
        have hc := root_eq_of_hom_constantChain c.hom
        have key' : ∀ {b : Fin (π.obj (σ₀.obj 0)).card} (v : positionOperation σ₀ x.root ⟶
            positionOperation σ₀ b), b = x.root → v.pre = 𝟙 _ → v.post = 𝟙 _ →
              Under.mk (u ≫ v) = Under.mk u := by
          rintro b v rfl h₁ h₂
          obtain rfl : v = 𝟙 _ := Operation.Hom.ext h₁ h₂
          rw [Category.comp_id]
        exact key' _ hc (σ₀.map_id _) (σ₀.map_id _)
      change snd _ _ ≫ nerveMap G = _
      rw [show G = (Functor.const _).obj (Under.mk u) from
        CategoryTheory.Functor.hext hobj fun c c' f => key (hobj c) (hobj c') _ _
          ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj (forget_comp_toOperation x) c)
            (Functor.congr_obj (forget_comp_toOperation x) c')).1
              (Functor.congr_hom (forget_comp_toOperation x) f))]
      exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  refine Eq.trans ?_ (valuesAlong_forget hs (P.pointsAt u) (P.pointsAt_toOperation u)
    (P.pointsAt_base u))
  simp only [values, hpath]

/-- **A comparison of the values at two middle levels** is the reading of that of the values over
the tuple. -/
theorem exists_eq_map_of_valueStep [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p]
    (u : ρ₀ ⟶ positionOperation σ₀ x.root) {y y' z : SubOperation π (constantChain σ₀ n)}
    (qy : x ⟶ y) (q : x ⟶ z) (q' : x ⟶ y') (f : y ⟶ z) (f' : y ⟶ y')
    (hl : y.level = z.level)
    (φ : (P.values hs (x := x) u).obj (Under.mk q) ⟶ (P.values hs u).obj (Under.mk q'))
    (hφ : P.valueStep hs u qy q f ≫ φ = P.valueStep hs u qy q' f') :
    ∃ (_ : IsIso ((LanglandsSpectral.valueFunctor hs).map (homOfLE (tripleOf_le f)))) (h₀ : _)
      (h₁ : _), φ = eqToHom h₀ ≫
        (readingFunctor (P.pointsAt u) (P.pointsAt_toOperation u) (P.pointsAt_base u)).map
          (inv ((LanglandsSpectral.valueFunctor hs).map (homOfLE (tripleOf_le f))) ≫
            (LanglandsSpectral.valueFunctor hs).map (homOfLE (tripleOf_le f'))) ≫ eqToHom h₁ := by
  have hF := LanglandsSpectral.isIso_valueFunctor_map hs (homOfLE (tripleOf_le f)) hl
  refine ⟨hF, ?_⟩
  revert φ hφ
  simp only [valueStep]
  rw [P.values_constantChain hs u]
  intro φ hφ
  refine ⟨rfl, rfl, ?_⟩
  refine ((IsIso.eq_inv_comp ((readingFunctor (P.pointsAt u) (P.pointsAt_toOperation u)
    (P.pointsAt_base u)).map ((LanglandsSpectral.valueFunctor hs).map
      (homOfLE (tripleOf_le f))))).2 hφ).trans ?_
  rw [Functor.map_comp, Functor.map_inv]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end UnderFamily

end LanglandsTheory.Sections

end
