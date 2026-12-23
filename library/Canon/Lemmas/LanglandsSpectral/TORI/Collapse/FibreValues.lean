import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges

/-!
# The values along a simplex of a fibre, up to homotopy

In the fibre of a family on correspondences over a tuple, the values of a simplex at the levels
form a chain in the homotopy category of the sections over the tuple: the step from one level to a
later one goes back along the parts that only shorten the interval and forward to the later level.
This is a map from the fibre to the nerve of that category, and it is the class of an edge on the
edges that come from sections over the tuple.  So edges of the fibre may be compared without
composing them there.

## Main definitions and results

* `LanglandsSpectral.diagonalChain`: the chain of a functor on triples of levels.
* `LanglandsSpectral.fibreValues`: the map to the nerve, with `fibreValues_toFibre_map`.
-/

universe v v' w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory HomotopyCategory.homMk)

noncomputable section

namespace LanglandsSpectral

open InfinityCat

section Diagonal

variable {C : Type v} [Category.{v'} C] {n m : ℕ}

/-- The triple with all levels equal. -/
abbrev diagonalTriple (i : Fin (n + 1)) : LevelTriple n :=
  ⟨(i, i, OrderDual.toDual i), le_rfl, le_rfl⟩

/-- The triple at a level whose interval reaches a later one. -/
abbrev longTriple {i j : Fin (n + 1)} (h : i ≤ j) : LevelTriple n :=
  ⟨(i, i, OrderDual.toDual j), le_rfl, h⟩

/-- Shortening the interval. -/
def shorten {i j : Fin (n + 1)} (h : i ≤ j) : longTriple h ⟶ diagonalTriple i :=
  homOfLE ⟨le_rfl, le_rfl, h⟩

/-- Moving to the end of the interval. -/
def advance {i j : Fin (n + 1)} (h : i ≤ j) : longTriple h ⟶ diagonalTriple j :=
  homOfLE ⟨h, h, le_rfl⟩

/-- A functor on triples that inverts the steps keeping the middle level gives a chain on the
levels. -/
def diagonalChain (F : LevelTriple n ⥤ C)
    (hF : ∀ {t t' : LevelTriple n} (f : t ⟶ t'), t.1.2.1 = t'.1.2.1 → IsIso (F.map f)) :
    ComposableArrows C n where
  obj i := F.obj (diagonalTriple i)
  map {i j} f :=
    haveI := hF (shorten f.le) rfl
    inv (F.map (shorten f.le)) ≫ F.map (advance f.le)
  map_id i := by
    have := hF (shorten (le_refl i)) rfl
    rw [IsIso.inv_comp_eq, Category.comp_id]
    rfl
  map_comp {i j l} f g := by
    have := hF (shorten (f ≫ g).le) rfl
    have := hF (shorten f.le) rfl
    have := hF (shorten g.le) rfl
    have hil : longTriple (f ≫ g).le ≤ longTriple f.le := ⟨le_rfl, le_rfl, g.le⟩
    have hjl : longTriple (f ≫ g).le ≤ longTriple g.le := ⟨f.le, f.le, le_rfl⟩
    have := hF (homOfLE hil) rfl
    have e₁ : F.map (shorten (f ≫ g).le) = F.map (homOfLE hil) ≫ F.map (shorten f.le) := by
      rw [← F.map_comp]; rfl
    have e₂ : F.map (homOfLE hil) ≫ F.map (advance f.le) =
        F.map (homOfLE hjl) ≫ F.map (shorten g.le) := by
      rw [← F.map_comp, ← F.map_comp]; rfl
    have e₃ : F.map (advance (f ≫ g).le) = F.map (homOfLE hjl) ≫ F.map (advance g.le) := by
      rw [← F.map_comp]; rfl
    rw [IsIso.inv_comp_eq, e₁, e₃]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [reassoc_of% e₂, IsIso.hom_inv_id_assoc]

/-- Chains of diagonals restrict along maps of levels. -/
theorem diagonalChain_restrict {F : LevelTriple n ⥤ C} {G : LevelTriple m ⥤ C}
    (hF : ∀ {t t' : LevelTriple n} (f : t ⟶ t'), t.1.2.1 = t'.1.2.1 → IsIso (F.map f))
    (hG : ∀ {t t' : LevelTriple m} (f : t ⟶ t'), t.1.2.1 = t'.1.2.1 → IsIso (G.map f))
    (θ : Fin (m + 1) →o Fin (n + 1)) (h : G = (tripleMap θ).monotone.functor ⋙ F) :
    diagonalChain G hG = (diagonalChain F hF).whiskerLeft θ.monotone.functor := by
  subst h
  rfl

end Diagonal

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {σ₀ : ComposableArrows O 0} {n j : ℕ}

/-- The edges of values with the same simplex have the same class. -/
theorem homMk_heq {V : SSet.{w}} {a b a' b' : V _⦋0⦌} (d : Edge a b) (d' : Edge a' b')
    (h : d.edge = d'.edge) :
    HEq (HomotopyCategory.homMk d.toTruncated) (HomotopyCategory.homMk d'.toTruncated) := by
  obtain rfl : a = a' := d.src_eq.symm.trans ((congrArg _ h).trans d'.src_eq)
  obtain rfl : b = b' := d.tgt_eq.symm.trans ((congrArg _ h).trans d'.tgt_eq)
  obtain rfl : d = d' := Edge.ext h
  rfl

/-- The values of a section with changed triples. -/
theorem valueFunctor_partsMap {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)
    {G : LevelTriple j →o LevelTriple n} {s' : partPoints ω (constantChain σ₀ j) ⟶ E}
    (hs' : IsCorrespondenceSection ω β p (constantChain σ₀ j) s')
    (h : partsMap ω σ₀ G ≫ s = s') :
    valueFunctor hs' = G.monotone.functor ⋙ valueFunctor hs := by
  refine CategoryTheory.Functor.hext (fun t => ?_) fun t t' f => homMk_heq _ _ ?_
  · exact congrArg HomotopyCategory.mk
      (congrArg SSet.yonedaEquiv ((valueSimplex_partsMap hs hs' h _).trans rfl))
  · refine congrArg SSet.yonedaEquiv ((valueSimplex_partsMap hs hs' h _).trans ?_)
    exact congrArg (valueSimplex ω β p σ₀ hs)
      (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))

variable [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p]

/-- The chain of values of a section over a constant chain. -/
abbrev valueChain {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s) :
    ComposableArrows ((truncation 2).obj (vertexSections ω β p σ₀)).HomotopyCategory n :=
  diagonalChain (valueFunctor hs) fun f hl => isIso_valueFunctor_map hs f hl

/-- The section of a simplex of the fibre. -/
def fibreSection {d : SimplexCategoryᵒᵖ} (x : (tupleFibre ω β p σ₀).obj d) :
    {s : partPoints ω (constantChain σ₀ d.unop.len) ⟶ E //
      IsCorrespondenceSection ω β p (constantChain σ₀ d.unop.len) s} :=
  ⟨(exists_sectionSimplex_eq (n := d.unop.len) x).choose,
    (exists_sectionSimplex_eq (n := d.unop.len) x).choose_spec.choose⟩

omit [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p] in
/-- It gives the simplex back. -/
theorem sectionSimplex_fibreSection {d : SimplexCategoryᵒᵖ} (x : (tupleFibre ω β p σ₀).obj d) :
    sectionSimplex (fibreSection x).2 = x :=
  (exists_sectionSimplex_eq (n := d.unop.len) x).choose_spec.choose_spec

variable (ω β p σ₀) in
/-- **The values along a simplex of the fibre**, in the nerve of the homotopy category of the
sections over the tuple. -/
def fibreValues :
    tupleFibre ω β p σ₀ ⟶
      nerve ((truncation 2).obj (vertexSections ω β p σ₀)).HomotopyCategory where
  app d := ↾fun x => valueChain (fibreSection x).2
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun x => by
    let τ : ⦋d'.unop.len⦌ ⟶ ⦋d.unop.len⦌ := θ.unop
    have hr : IsCorrespondenceSection ω β p (constantChain σ₀ d'.unop.len)
        (partsMap ω σ₀ (tripleMap τ.toOrderHom) ≫ (fibreSection x).1) :=
      isCorrespondenceSection_partsMap ω β p σ₀ (fibreSection x).2 _
        fun _ _ h => congrArg τ.toOrderHom h
    refine diagonalChain_restrict (fun f hl => isIso_valueFunctor_map _ f hl)
      (fun f hl => isIso_valueFunctor_map _ f hl) τ.toOrderHom
      (valueFunctor_partsMap (fibreSection x).2 (fibreSection _).2 ?_)
    refine sectionSimplex_inj (hs := hr) (hs' := (fibreSection _).2) ?_
    exact (map_sectionSimplex (fibreSection x).2 τ hr).symm.trans
      ((congrArg _ (sectionSimplex_fibreSection x)).trans (sectionSimplex_fibreSection _).symm)

/-- The chain of values may be computed from any section of the simplex. -/
theorem fibreValues_sectionSimplex {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s) :
    (fibreValues ω β p σ₀).app (op ⦋n⦌) (sectionSimplex hs) = valueChain hs := by
  have key : ∀ {s' : partPoints ω (constantChain σ₀ n) ⟶ E}
      (hs' : IsCorrespondenceSection ω β p (constantChain σ₀ n) s'),
      sectionSimplex hs' = sectionSimplex hs → valueChain hs' = valueChain hs := by
    intro s' hs' h
    obtain rfl := sectionSimplex_inj h
    rfl
  exact key _ (sectionSimplex_fibreSection (d := op ⦋n⦌) _)

omit [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p] in
/-- Placing parts of the tuple along triples, then taking point and level. -/
theorem insertParts_toLevel {m : ℕ} (g : Fin (m + 1) →o LevelTriple n)
    (θ : ⦋m⦌ ⟶ ⦋n⦌) (hθ : ∀ i, θ.toOrderHom i = (g i).1.2.1) :
    insertParts ω σ₀ g ≫ toLevel ω σ₀ n =
      partPoints ω (constantChain σ₀ 0) ◁ SSet.stdSimplex.map θ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, whiskerLeft_fst]
    refine hom_ext_of_partAt (fun d x k => ?_) ?_
    · rw [NatTrans.comp_app_apply]
      refine (partAt_restrict ω (constantChain σ₀ 0) (OrderHom.const _ 0) _ k).trans
        ((congrArg (SubOperation.restrict (constantChain σ₀ 0) (OrderHom.const _ 0)).obj
          (partAt_insertParts ω σ₀ g x k)).trans ?_)
      exact part_ext (Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
        (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _))))
        HEq.rfl
    · rw [Category.assoc]
      exact (congrArg (_ ≫ ·) (restrict_snd ω _)).trans (insertParts_snd ω σ₀ g)
  · rw [Category.assoc, lift_snd, whiskerLeft_snd]
    ext d x
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    exact (congrArg SubOperation.level (partAt_insertParts ω σ₀ g x i)).trans
      (hθ (stdSimplex.asOrderHom x.2 i)).symm

omit [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p] in
/-- The values of a simplex of sections over the tuple are its faces. -/
theorem valueSimplex_toLevel (z : Δ[n] ⟶ vertexSections ω β p σ₀) {m : ℕ}
    (g : Fin (m + 1) →o LevelTriple n) (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (hθ : ∀ i, θ.toOrderHom i = (g i).1.2.1) :
    valueSimplex ω β p σ₀ (isCorrespondenceSection_toLevel ω β p σ₀ z) g =
      SSet.stdSimplex.map θ ≫ z := by
  refine MarkedPair.sectionsAt_hom_ext ?_
  change _ ◁ _ ≫ vertexFamily ω β p σ₀ = _ ◁ _ ≫ vertexFamily ω β p σ₀
  rw [whiskerLeft_valueSimplex, ← Category.assoc, insertParts_toLevel g θ hθ]
  exact (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).symm

/-- The value at an object from the sections over the tuple is that object. -/
theorem fibreValues_toFibre_obj (u : (vertexSections ω β p σ₀) _⦋0⦌) :
    (fibreValues ω β p σ₀).app _ ((toFibre ω β p σ₀).app _ u) =
      ComposableArrows.mk₀ (HomotopyCategory.mk u) := by
  refine (fibreValues_sectionSimplex
    (isCorrespondenceSection_toLevel ω β p σ₀ (SSet.yonedaEquiv.symm u))).trans ?_
  refine ComposableArrows.ext₀ (congrArg HomotopyCategory.mk ?_)
  refine (congrArg SSet.yonedaEquiv (valueSimplex_toLevel _ _ (𝟙 _)
    fun _ => Subsingleton.elim (α := Fin 1) _ _)).trans ?_
  refine (congrArg SSet.yonedaEquiv ((congrArg (· ≫ SSet.yonedaEquiv.symm u)
    (CategoryTheory.Functor.map_id SSet.stdSimplex ⦋0⦌)).trans (Category.id_comp _))).trans ?_
  exact Equiv.apply_symm_apply _ _

/-- On the image of an edge of sections over the tuple it is the class of the edge. -/
theorem fibreValues_toFibre_map {u u' : (vertexSections ω β p σ₀) _⦋0⦌} (γ : Edge u u') :
    (fibreValues ω β p σ₀).app _ ((toFibre ω β p σ₀).app _ γ.edge) =
      ComposableArrows.mk₁ (HomotopyCategory.homMk γ.toTruncated) := by
  let hz := isCorrespondenceSection_toLevel ω β p σ₀ (SSet.yonedaEquiv.symm γ.edge)
  have hv : ∀ (g : Fin 1 →o LevelTriple 1) (θ : ⦋0⦌ ⟶ ⦋1⦌)
      (_ : ∀ i, θ.toOrderHom i = (g i).1.2.1),
      SSet.yonedaEquiv (valueSimplex ω β p σ₀ hz g) =
        (vertexSections ω β p σ₀).map θ.op γ.edge := fun g θ hθ =>
    (congrArg SSet.yonedaEquiv (valueSimplex_toLevel _ g θ hθ)).trans
      ((SSet.yonedaEquiv_naturality θ _).symm.trans
        (congrArg ((vertexSections ω β p σ₀).map θ.op) (Equiv.apply_symm_apply _ _)))
  have he : ∀ (g : Fin 2 →o LevelTriple 1) (θ : ⦋1⦌ ⟶ ⦋1⦌)
      (_ : ∀ i, θ.toOrderHom i = (g i).1.2.1),
      SSet.yonedaEquiv (valueSimplex ω β p σ₀ hz g) =
        (vertexSections ω β p σ₀).map θ.op γ.edge := fun g θ hθ =>
    (congrArg SSet.yonedaEquiv (valueSimplex_toLevel _ g θ hθ)).trans
      ((SSet.yonedaEquiv_naturality θ _).symm.trans
        (congrArg ((vertexSections ω β p σ₀).map θ.op) (Equiv.apply_symm_apply _ _)))
  refine (fibreValues_sectionSimplex hz).trans ?_
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  have e₀ : valueVertex hz (diagonalTriple (n := 1) 0) = u :=
    (hv (OrderHom.const _ _) (SimplexCategory.δ 1) fun i => by fin_cases i; rfl).trans γ.src_eq
  have e₁ : valueVertex hz (diagonalTriple (n := 1) 1) = u' :=
    (hv (OrderHom.const _ _) (SimplexCategory.δ 0) fun i => by fin_cases i; rfl).trans γ.tgt_eq
  have e₂ : valueVertex hz (longTriple h01) = u :=
    (hv (OrderHom.const _ _) (SimplexCategory.δ 1) fun i => by fin_cases i; rfl).trans γ.src_eq
  have := isIso_valueFunctor_map hz (shorten h01) rfl
  refine ComposableArrows.ext₁ (congrArg HomotopyCategory.mk e₀)
    (congrArg HomotopyCategory.mk e₁) ?_
  have hs : (valueFunctor hz).map (shorten h01) =
      eqToHom (congrArg HomotopyCategory.mk (e₂.trans e₀.symm)) := by
    refine eq_of_heq ((homMk_heq (valueEdge hz (shorten h01).le) (Edge.id
      (valueVertex hz (longTriple h01))) ?_).trans ?_)
    · refine (he _ (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) fun i => by fin_cases i <;> rfl).trans ?_
      change _ = (vertexSections ω β p σ₀).σ 0 _
      refine Eq.trans ?_
        (congrArg ((vertexSections ω β p σ₀).σ 0) (γ.src_eq.trans e₂.symm))
      change _ = (vertexSections ω β p σ₀).map (SimplexCategory.σ 0).op
        ((vertexSections ω β p σ₀).map (SimplexCategory.δ 1).op γ.edge)
      rw [← Functor.map_comp_apply, ← op_comp]
      exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋1⦌ => (vertexSections ω β p σ₀).map θ.op γ.edge)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)))
    · exact (heq_of_eq (HomotopyCategory.homMk_id _)).trans (eqToHom_heq_id_dom _ _ _).symm
  change inv ((valueFunctor hz).map (shorten h01)) ≫ (valueFunctor hz).map (advance h01) = _
  refine (IsIso.inv_comp_eq _).2 ?_
  rw [hs]
  refine eq_of_heq ?_
  refine (homMk_heq (valueEdge hz (advance h01).le) γ ?_).trans ?_
  · refine (he _ (𝟙 _) fun i => by fin_cases i <;> rfl).trans ?_
    rw [op_id, Functor.map_id_apply]
  · exact ((eqToHom_comp_heq _ _).trans ((eqToHom_comp_heq _ _).trans
      (comp_eqToHom_heq _ _))).symm

end LanglandsSpectral

end
