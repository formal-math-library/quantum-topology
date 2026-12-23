import Canon.Lemmas.LanglandsTheory.Sections.PartFunctors

/-!
# Arrows between values at the parts of edges and triangles

The values at the parts under a part form a diagram indexed by an ordered set, so there is one
arrow between the values at two comparable parts.  These arrows restrict along maps of levels, are
the same for equal simplices, and are invertible when the level stays and no position is left out.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7, §1.

## Main definitions and results

* `LanglandsTheory.Sections.UnderFamily.valueHom`, `valueStep`: the arrows.
* `LanglandsTheory.Sections.UnderFamily.heq_valueHom`: they are those of equal simplices.
* `LanglandsTheory.Sections.UnderFamily.heq_valueStep_restrict`: they restrict.
* `LanglandsTheory.Sections.UnderFamily.isIso_valueStep`: they are invertible where nothing changes.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n m : ℕ}
  {σ σ' : ComposableArrows O n} {B E W K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {ρ₀ : Operation π}

/-- A map of parts that keeps the level and leaves out no position is a bijection of positions. -/
theorem isIso_toFinPtd_map {l fi la fi' la' : Fin (n + 1)} {h₁ : fi ≤ l} {h₂ : l ≤ la}
    {h₁' : fi' ≤ l} {h₂' : l ≤ la'} {r : Fin (π.obj (σ.obj la)).card}
    {r' : Fin (π.obj (σ.obj la')).card}
    (f : (⟨fi, l, la, h₁, h₂, r⟩ : SubOperation π σ) ⟶ ⟨fi', l, la', h₁', h₂', r'⟩)
    (h : ∀ b, b ∈ (⟨fi, l, la, h₁, h₂, r⟩ : SubOperation π σ).leaves →
      b ∈ (⟨fi', l, la', h₁', h₂', r'⟩ : SubOperation π σ).leaves) :
    IsIso ((SubOperation.toFinPtd σ).map f) := by
  let x : SubOperation π σ := ⟨fi, l, la, h₁, h₂, r⟩
  let y : SubOperation π σ := ⟨fi', l, la', h₁', h₂', r'⟩
  have hid : positionMap π (σ.map (homOfLE f.level_le)) = some := by
    rw [show σ.map (homOfLE f.level_le) = 𝟙 _ from σ.map_id _, positionMap_id]
  have he : x.leaves = y.leaves :=
    Finset.ext fun b => ⟨h b, SubOperation.mem_leaves_of_map f (congrFun hid b)⟩
  have key : ∀ (S T : Finset (Fin (π.obj (σ.obj l)).card)) (e : S = T)
      (φ : FinPtd.of.{w} S.card ⟶ FinPtd.of T.card),
      (∀ i : Fin S.card, ∀ (hi : S.orderEmbOfFin rfl i ∈ T),
        φ i = some ((T.orderIsoOfFin rfl).symm ⟨_, hi⟩)) → IsIso φ := by
    rintro S _ rfl φ hφ
    have : φ = 𝟙 _ := funext fun (i : Fin S.card) =>
      (hφ i (S.orderEmbOfFin_mem rfl i)).trans (congrArg some
        (SubOperation.orderIsoOfFin_symm_orderEmbOfFin S i _))
    rw [this]
    infer_instance
  refine key x.leaves y.leaves he _ fun i hi => ?_
  change SubOperation.leavesMap f i = _
  rw [SubOperation.leavesMap]
  refine (congrArg (fun o : Option (Fin (π.obj (σ.obj l)).card) => o.bind _)
    (congrFun hid _)).trans ?_
  exact dif_pos hi

namespace UnderFamily

variable (P : UnderFamily ω β a ρ₀) {x y z : SubOperation π σ} {s : partPoints ω σ ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s) (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj x)

/-- The arrow from the value at a part to that at a part under it. -/
abbrev valueHom (f : x ⟶ y) :
    (P.values hs u).obj (Under.mk (𝟙 x)) ⟶ (P.values hs u).obj (Under.mk f) :=
  (P.values hs u).map (Under.homMk f (Subsingleton.elim (α := SubOperation.Hom _ _) _ _))

/-- The arrow between the values at two parts under a part. -/
abbrev valueStep (f : x ⟶ y) (g : x ⟶ z) (h : y ⟶ z) :
    (P.values hs u).obj (Under.mk f) ⟶ (P.values hs u).obj (Under.mk g) :=
  (P.values hs u).map (Under.homMk h (Subsingleton.elim (α := SubOperation.Hom _ _) _ _))

/-- The arrows between values compose. -/
theorem valueHom_comp_valueStep (f : x ⟶ y) (g : x ⟶ z) (h : y ⟶ z) :
    P.valueHom hs u f ≫ P.valueStep hs u f g h = P.valueHom hs u g := by
  refine ((P.values hs u).map_comp _ _).symm.trans (congrArg (P.values hs u).map ?_)
  exact Under.UnderMorphism.ext (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)

/-- The arrows between values compose. -/
@[reassoc]
theorem valueStep_comp_valueStep {t : SubOperation π σ} (f : x ⟶ y) (g : x ⟶ z) (i : x ⟶ t)
    (h : y ⟶ z) (h' : z ⟶ t) (h'' : y ⟶ t) :
    P.valueStep hs u f g h ≫ P.valueStep hs u g i h' = P.valueStep hs u f i h'' := by
  refine ((P.values hs u).map_comp _ _).symm.trans (congrArg (P.values hs u).map ?_)
  exact Under.UnderMorphism.ext (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)

variable [Quasicategory B] (hq : IsCoCartesianFamily p)

include hq in
/-- **An arrow between values is invertible** where the level stays and no position is left
out. -/
theorem isIso_valueStep (f : x ⟶ y) (g : x ⟶ z) (h : y ⟶ z) (hl : y.level = z.level)
    (hi : IsIso ((SubOperation.toFinPtd σ).map h)) : IsIso (P.valueStep hs u f g h) := by
  have hlift := isHomLift_valuesAlong hs (Under.forget x) (P.partPath u)
    (P.partPath_toOperation u) (P.partPath_base u)
    (Under.homMk h (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) : Under.mk f ⟶ Under.mk g)
  have : IsIso ((sectionsIndex p a).map (P.valueStep hs u f g h)) := by
    have hi' : IsIso ((SubOperation.toFinPtd σ).map ((Under.forget x).map
        (Under.homMk h (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
          Under.mk f ⟶ Under.mk g))) := hi
    rw [@IsHomLift.fac' _ _ _ _ (sectionsIndex p a) _ _ _ _ _ _ hlift]
    infer_instance
  exact (P.isUniversalArrow_values_map_of_level_eq hs hq u _ hl).isIso

end UnderFamily

namespace UnderFamily

variable (P : UnderFamily ω β a ρ₀) {s : partPoints ω σ ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s)

/-- **Equal simplices have the same arrows between values.** -/
theorem heq_valueHom {s' : partPoints ω σ' ⟶ E} (hs' : IsCorrespondenceSection ω β p σ' s')
    (h : (⟨σ, s, hs⟩ : (correspondenceFamily ω β p).obj (op ⦋n⦌)) = ⟨σ', s', hs'⟩)
    {x y : SubOperation π σ} {x' y' : SubOperation π σ'} (hx : HEq x x') (hy : HEq y y')
    (f : x ⟶ y) (f' : x' ⟶ y') (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj x)
    (u' : ρ₀ ⟶ (SubOperation.toOperation σ').obj x') (hpre : HEq u.pre u'.pre)
    (hpost : HEq u.post u'.post) :
    HEq (P.valueHom hs u f) (P.valueHom hs' u' f') := by
  obtain rfl : σ = σ' := congrArg Sigma.fst h
  obtain rfl : s = s' := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  obtain rfl : f = f' := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  obtain rfl : u = u' := Operation.Hom.ext (eq_of_heq hpre) (eq_of_heq hpost)
  exact HEq.rfl

/-- **The arrows of a restricted section** are arrows of the section. -/
theorem heq_valueStep_restrict (τ : Fin (m + 1) →o Fin (n + 1))
    {x' y' : SubOperation π (σ.whiskerLeft τ.monotone.functor)} (f' : x' ⟶ y')
    {w : SubOperation π σ} (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj w)
    (q : w ⟶ (SubOperation.restrict σ τ).obj x') (q' : w ⟶ (SubOperation.restrict σ τ).obj y')
    (u' : ρ₀ ⟶ (SubOperation.toOperation _).obj x')
    (hu : u ≫ (SubOperation.toOperation σ).map q = u') :
    HEq (P.valueHom (hs.restrict ω β p τ) u' f')
      (P.valueStep hs u q q' ((SubOperation.restrict σ τ).map f')) := by
  subst hu
  have key : ∀ {C D : Type w} [Category.{0} C] [Category.{w} D] {F G : C ⥤ D}, F = G →
      ∀ {c c' : C} (φ : c ⟶ c'), HEq (F.map φ) (G.map φ) := by
    rintro C D _ _ F _ rfl c c' φ
    exact HEq.rfl
  refine (key (P.values_restrict hs τ x' _) _).trans ?_
  refine (key (congrArg (Under.post (SubOperation.restrict σ τ) ⋙ ·)
    (P.map_comp_values hs q u _ rfl).symm) _).trans ?_
  have obj : ∀ {C : SubOperation π σ} (φ ψ : w ⟶ C), (Under.mk φ : Under w) = Under.mk ψ :=
    fun φ ψ => congrArg Under.mk (Subsingleton.elim (α := SubOperation.Hom _ _) φ ψ)
  have key' : ∀ {A A' C C' : Under w}, A = A' → C = C' → ∀ (φ : A ⟶ C) (ψ : A' ⟶ C'),
      HEq ((P.values hs u).map φ) ((P.values hs u).map ψ) := by
    rintro A _ C _ rfl rfl φ ψ
    rw [show φ = ψ from Under.UnderMorphism.ext (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)]
  exact key' (obj _ _) (obj _ _) _ _

end UnderFamily

end LanglandsTheory.Sections

end
