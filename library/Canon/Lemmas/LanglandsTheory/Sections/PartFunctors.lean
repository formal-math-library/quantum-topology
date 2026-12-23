import Canon.Lemmas.LanglandsTheory.Sections.PartValues

/-!
# Values at parts through a family of points under one operation

A family of points with parameters over the operations under a fixed one is read at every part
whose operation lies under it.  The values of a section there restrict along maps of levels and
along maps of parts, and those of a pulled-back section are pullbacks of values on the base.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7, §1.

## Main definitions and results

* `LanglandsTheory.Sections.UnderFamily`: the families.
* `LanglandsTheory.Sections.UnderFamily.values`: the values at the parts under a part.
* `LanglandsTheory.Sections.UnderFamily.isUniversalArrow_values_map`: values on coCartesian edges.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n m : ℕ} {σ : ComposableArrows O n}
  {B E W K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {a : K ⟶ B} {ρ₀ : Operation π}

/-- Points with parameters over the operations under one, constant in the base. -/
structure UnderFamily (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (a : K ⟶ B)
    (ρ₀ : Operation π) where
  /-- The points. -/
  path : K ⊗ nerve (Under ρ₀) ⟶ W
  /-- They lie over the operations. -/
  path_toOperation : path ≫ ω = snd _ _ ≫ nerveMap (Under.forget ρ₀)
  /-- They are constant in the base. -/
  path_base : path ≫ β = fst _ _ ≫ a

/-- Moved points, read on parameters over them, are a family. -/
def UnderPoints.family {ρ : Operation π} (P : UnderPoints ω β ρ) (h : K ⟶ operationPoints ω ρ)
    (hh : h ≫ operationPoints.base ω β ρ = a) : UnderFamily ω β a ρ where
  path := h ▷ _ ≫ P.path
  path_toOperation := by rw [Category.assoc, P.path_toOperation, whiskerRight_snd_assoc]
  path_base := by rw [Category.assoc, P.path_base, whiskerRight_fst_assoc, hh]

namespace UnderFamily

variable (P : UnderFamily ω β a ρ₀) {x y : SubOperation π σ}

/-- The points at the parts under a part. -/
abbrev partPath (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj x) : K ⊗ nerve (Under x) ⟶ W :=
  K ◁ nerveMap (Under.post (SubOperation.toOperation σ) ⋙ Under.map u) ≫ P.path

/-- They lie over the parts. -/
theorem partPath_toOperation (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj x) :
    P.partPath u ≫ ω = snd _ _ ≫ nerveMap (Under.forget x) ≫
      nerveMap (SubOperation.toOperation σ) := by
  rw [Category.assoc, P.path_toOperation, whiskerLeft_snd_assoc]
  rfl

/-- They are constant in the base. -/
theorem partPath_base (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj x) :
    P.partPath u ≫ β = fst _ _ ≫ a := by
  rw [Category.assoc, P.path_base, whiskerLeft_fst_assoc]

variable {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)

/-- **The values at the parts under a part**, in the sections along the parameters. -/
abbrev values (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj x) : Under x ⥤ SectionsHo p a :=
  valuesAlong hs (Under.forget x) (P.partPath u) (P.partPath_toOperation u) (P.partPath_base u)

/-- The values at the parts under a smaller part. -/
theorem map_comp_values (f : x ⟶ y) (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj x)
    (u' : ρ₀ ⟶ (SubOperation.toOperation σ).obj y)
    (hu : u ≫ (SubOperation.toOperation σ).map f = u') :
    Under.map f ⋙ P.values hs u = P.values hs u' := by
  subst hu
  have hpath : K ◁ nerveMap (Under.map f) ≫ P.partPath u =
      P.partPath (u ≫ (SubOperation.toOperation σ).map f) := by
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    refine congrArg (fun G : nerve (Under y) ⟶ nerve (Under ρ₀) => K ◁ G ≫ P.path) ?_
    change nerveMap (Under.map f ⋙ Under.post (SubOperation.toOperation σ) ⋙ Under.map u) = _
    have key : ∀ {A A' C C' : Under ρ₀}, A = A' → C = C' → ∀ (φ : A ⟶ C) (ψ : A' ⟶ C'),
        HEq φ.right ψ.right → HEq φ ψ := by
      rintro A _ C _ rfl rfl φ ψ h
      exact heq_of_eq (Under.UnderMorphism.ext (eq_of_heq h))
    have hobj : ∀ c : Under y,
        (Under.map f ⋙ Under.post (SubOperation.toOperation σ) ⋙ Under.map u).obj c =
          (Under.post (SubOperation.toOperation σ) ⋙
            Under.map (u ≫ (SubOperation.toOperation σ).map f)).obj c := fun c => by
      refine congrArg (StructuredArrow.mk (T := 𝟭 (Operation π))) ?_
      change u ≫ (SubOperation.toOperation σ).map (f ≫ c.hom) = _
      rw [Functor.map_comp, ← Category.assoc]
      rfl
    exact congrArg nerveMap (CategoryTheory.Functor.hext hobj
      fun c c' g => key (hobj c) (hobj c') _ _ HEq.rfl)
  have hω' : (K ◁ nerveMap (Under.map f) ≫ P.partPath u) ≫ ω = snd _ _ ≫
      nerveMap (Under.map f ⋙ Under.forget x) ≫ nerveMap (SubOperation.toOperation σ) := by
    rw [Category.assoc, partPath_toOperation, whiskerLeft_snd_assoc]
    rfl
  have hβ' : (K ◁ nerveMap (Under.map f) ≫ P.partPath u) ≫ β = fst _ _ ≫ a := by
    rw [Category.assoc, partPath_base, whiskerLeft_fst_assoc]
  refine Eq.trans (valuesAlong_comp hs _ _ (P.partPath_toOperation u) (P.partPath_base u)
    (Under.map f) hω' hβ').symm ?_
  simp only [hpath]
  rfl

/-- **The values of a restricted section** are values of the section. -/
theorem values_restrict (τ : Fin (m + 1) →o Fin (n + 1))
    (x : SubOperation π (σ.whiskerLeft τ.monotone.functor))
    (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj ((SubOperation.restrict σ τ).obj x)) :
    P.values (hs.restrict ω β p τ) (x := x) u =
      Under.post (SubOperation.restrict σ τ) ⋙ P.values hs u := by
  let G : Under x ⥤ Under ((SubOperation.restrict σ τ).obj x) :=
    Under.post (SubOperation.restrict σ τ)
  have hpath : K ◁ nerveMap G ≫ P.partPath u = P.partPath (x := x) u := by
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    rfl
  have hω' : (K ◁ nerveMap G ≫ P.partPath u) ≫ ω = snd _ _ ≫
      nerveMap (G ⋙ Under.forget _) ≫ nerveMap (SubOperation.toOperation σ) := by
    rw [Category.assoc, partPath_toOperation, whiskerLeft_snd_assoc]
    rfl
  have hβ' : (K ◁ nerveMap G ≫ P.partPath u) ≫ β = fst _ _ ≫ a := by
    rw [Category.assoc, partPath_base, whiskerLeft_fst_assoc]
  refine Eq.trans ?_ (valuesAlong_comp hs _ _ (P.partPath_toOperation u) (P.partPath_base u) G
    hω' hβ')
  simp only [hpath]
  exact valuesAlong_restrict hs _ _ _ (P.partPath_base (x := x) u) τ (Under.forget x) rfl
    (P.partPath_toOperation (x := x) u)

/-- The pointed set of a value. -/
theorem index_obj_values (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj x) (c : Under x) :
    (sectionsIndex p a).obj ((P.values hs u).obj c) = (SubOperation.toFinPtd σ).obj c.right :=
  index_obj_valuesAlong hs _ _ _ _ c

variable [Quasicategory B] (hq : IsCoCartesianFamily p)

include hq in
/-- **A value on an arrow is universal** when the section is coCartesian at the edges of points
over it. -/
theorem isUniversalArrow_values_map (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj x) {c c' : Under x}
    (f : c ⟶ c')
    (hf : ∀ e : (partPoints ω σ) _⦋1⦌,
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e =
        (nerve.edgeMk f.right).edge → IsCoCartesianEdge p (s.app _ e)) :
    Operators.IsUniversalArrow (sectionsIndex p a) ((P.values hs u).map f) := by
  have := quasicategory_tensor_NFin B
  refine Operators.isUniversalArrow_edgeClass (sectionsCategory hq a)
    (e := (nerve.edgeMk f).map (partsValue (nerveMap (Under.forget x)) (P.partPath u)
      (P.partPath_toOperation u) a (P.partPath_base u) hs)) ?_
  refine (hq.1.isCoCartesianEdge_familiesProj_iff _).2 fun v => ?_
  have hu := congrArg (fun r => r.app (op ⦋1⦌) ((K.σ 0 v, (nerve.edgeMk f).edge)))
    (uncurry_partsValue (nerveMap (Under.forget x)) (P.partPath u) (P.partPath_toOperation u) a
      (P.partPath_base u) hs)
  rw [uncurry_eq_familiesMap] at hu
  refine Eq.mpr (congrArg (IsCoCartesianEdge p) hu) (hf _ ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show
    partsPoints (nerveMap (Under.forget x)) (P.partPath u) (P.partPath_toOperation u) ≫
      pullback.fst (nerveMap (SubOperation.toOperation σ)) ω =
        snd _ _ ≫ nerveMap (Under.forget x) from pullback.lift_fst _ _ _) (op ⦋1⦌))
      ((K.σ 0 v, (nerve.edgeMk f).edge) : (K ⊗ nerve (Under x) : SSet.{w}) _⦋1⦌)).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

include hq in
/-- A value on an arrow that keeps the level is universal. -/
theorem isUniversalArrow_values_map_of_level_eq (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj x)
    {c c' : Under x} (f : c ⟶ c') (hl : c.right.level = c'.right.level) :
    Operators.IsUniversalArrow (sectionsIndex p a) ((P.values hs u).map f) :=
  P.isUniversalArrow_values_map hs hq u f fun e he => hs.2 e (by rw [he]; exact hl)

end UnderFamily

end LanglandsTheory.Sections

end
