import Canon.Lemmas.InfinityCat.CoCartesianSectionsCover
import Canon.Lemmas.InfinityCat.MarkedDescent.Equivalence
import Canon.Lemmas.LanglandsSpectral.HK.Family.ConstantChains
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# Invertible edges in the fibres of a family on correspondences

The values of a section over the parts of a constant chain form a functor from the triples of
levels to the homotopy category of the coCartesian sections over the tuple, and steps that keep
the middle level are invertible.  An invertible edge of the fibre over the tuple has an invertible
step from the lower to the upper middle level, so it is homotopic to the image of an invertible
edge of sections over the tuple.

## Main results

* `LanglandsSpectral.valueFunctor`: the values as a functor.
* `LanglandsSpectral.exists_toFibre_homMk_eq`: invertible edges of a fibre come from sections
  over the tuple up to homotopy.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory HomotopyCategory.homMk)

noncomputable section

namespace LanglandsSpectral

open InfinityCat

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})
  (σ₀ : ComposableArrows O 0) {n m j : ℕ}

/-- The triple with given levels. -/
abbrev mkTriple (f l la : Fin (n + 1)) (h : f ≤ l ∧ l ≤ la := by decide) : LevelTriple n :=
  ⟨(f, l, OrderDual.toDual la), h.1, h.2⟩

/-- The middle level of a triple, as a map to the triples of levels of a chain of triples. -/
abbrev levelTriples (g : Fin (m + 1) →o LevelTriple n) : LevelTriple m →o LevelTriple n :=
  g.comp ⟨fun t => t.1.2.1, fun _ _ h => h.2.1⟩

/-- The chain of two triples. -/
def pairHom {t t' : LevelTriple n} (h : t ≤ t') : Fin 2 →o LevelTriple n :=
  ⟨![t, t'], Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact h⟩

/-- The chain of three triples. -/
def tripleHom {t t' t'' : LevelTriple n} (h : t ≤ t') (h' : t' ≤ t'') :
    Fin 3 →o LevelTriple n :=
  ⟨![t, t', t''], Fin.monotone_iff_le_succ.2 fun i => by
    fin_cases i
    exacts [h, h']⟩

variable {ω β p σ₀}

/-- Values depend only on the placed section. -/
theorem valueSimplex_congr {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)
    {s' : partPoints ω (constantChain σ₀ j) ⟶ E}
    (hs' : IsCorrespondenceSection ω β p (constantChain σ₀ j) s')
    {g : Fin (m + 1) →o LevelTriple n} {g' : Fin (m + 1) →o LevelTriple j}
    (h : insertParts ω σ₀ g ≫ s = insertParts ω σ₀ g' ≫ s') :
    valueSimplex ω β p σ₀ hs g = valueSimplex ω β p σ₀ hs' g' := by
  refine MarkedPair.sectionsAt_hom_ext ?_
  change _ ◁ _ ≫ vertexFamily ω β p σ₀ = _ ◁ _ ≫ vertexFamily ω β p σ₀
  rw [whiskerLeft_valueSimplex, whiskerLeft_valueSimplex, h]

/-- Values of a section with changed triples. -/
theorem valueSimplex_partsMap {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)
    {G : LevelTriple j →o LevelTriple n} {s' : partPoints ω (constantChain σ₀ j) ⟶ E}
    (hs' : IsCorrespondenceSection ω β p (constantChain σ₀ j) s')
    (h : partsMap ω σ₀ G ≫ s = s') (g : Fin (m + 1) →o LevelTriple j) :
    valueSimplex ω β p σ₀ hs' g = valueSimplex ω β p σ₀ hs (G.comp g) :=
  valueSimplex_congr hs' hs (by rw [← h, ← Category.assoc, insertParts_partsMap])

variable {s : partPoints ω (constantChain σ₀ n) ⟶ E}
  (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)

/-- The value of a section at a triple. -/
abbrev valueVertex (t : LevelTriple n) : (vertexSections ω β p σ₀) _⦋0⦌ :=
  SSet.yonedaEquiv (valueSimplex ω β p σ₀ hs (OrderHom.const (Fin 1) t))

/-- Faces of values. -/
theorem δ_valueSimplex (g : Fin (m + 2) →o LevelTriple n) (i : Fin (m + 2)) :
    (vertexSections ω β p σ₀).δ i (SSet.yonedaEquiv (valueSimplex ω β p σ₀ hs g)) =
      SSet.yonedaEquiv (valueSimplex ω β p σ₀ hs (g.comp (SimplexCategory.δ i).toOrderHom)) := by
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (map_valueSimplex ω β p σ₀ hs g _))
  exact SSet.yonedaEquiv_naturality (SimplexCategory.δ i) _

/-- The edge of values between two triples. -/
def valueEdge {t t' : LevelTriple n} (h : t ≤ t') :
    Edge (valueVertex hs t) (valueVertex hs t') :=
  Edge.mk (SSet.yonedaEquiv (valueSimplex ω β p σ₀ hs (pairHom h)))
    ((δ_valueSimplex hs _ 1).trans (congrArg (fun g => SSet.yonedaEquiv
      (valueSimplex ω β p σ₀ hs g)) (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))))
    ((δ_valueSimplex hs _ 0).trans (congrArg (fun g => SSet.yonedaEquiv
      (valueSimplex ω β p σ₀ hs g)) (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))))

/-- The edge between equal triples is degenerate. -/
theorem valueEdge_refl (t : LevelTriple n) :
    valueEdge hs (le_refl t) = Edge.id (valueVertex hs t) := by
  refine Edge.ext ?_
  refine Eq.trans ?_
    (SSet.yonedaEquiv_naturality (SimplexCategory.σ (0 : Fin 1)) _).symm
  refine congrArg SSet.yonedaEquiv
    (Eq.trans ?_ (map_valueSimplex ω β p σ₀ hs (OrderHom.const (Fin 1) t) _).symm)
  exact congrArg (valueSimplex ω β p σ₀ hs)
    (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))

/-- Values along three triples compose. -/
def valueCompStruct {t t' t'' : LevelTriple n} (h : t ≤ t') (h' : t' ≤ t'') :
    Edge.CompStruct (valueEdge hs h) (valueEdge hs h') (valueEdge hs (h.trans h')) :=
  Edge.CompStruct.mk (SSet.yonedaEquiv (valueSimplex ω β p σ₀ hs (tripleHom h h')))
    ((δ_valueSimplex hs _ 2).trans (congrArg (fun g => SSet.yonedaEquiv
      (valueSimplex ω β p σ₀ hs g)) (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))))
    ((δ_valueSimplex hs _ 0).trans (congrArg (fun g => SSet.yonedaEquiv
      (valueSimplex ω β p σ₀ hs g)) (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))))
    ((δ_valueSimplex hs _ 1).trans (congrArg (fun g => SSet.yonedaEquiv
      (valueSimplex ω β p σ₀ hs g)) (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))))

/-- **The values of a section** in the homotopy category of the sections over the tuple. -/
def valueFunctor :
    LevelTriple n ⥤ ((truncation 2).obj (vertexSections ω β p σ₀)).HomotopyCategory where
  obj t := HomotopyCategory.mk (valueVertex hs t)
  map f := HomotopyCategory.homMk (valueEdge hs f.le).toTruncated
  map_id t := by
    exact (congrArg (fun e : Edge _ _ => HomotopyCategory.homMk e.toTruncated)
      (valueEdge_refl hs t)).trans (HomotopyCategory.homMk_id _)
  map_comp f g :=
    (HomotopyCategory.homMk_comp_homMk (valueCompStruct hs f.le g.le).toTruncated).symm

/-- The component of a step of values at a vertex is the value of the section at a placed
edge. -/
theorem isCoCartesianEdge_valueEdge {t t' : LevelTriple n} (h : t ≤ t')
    (hl : t.1.2.1 = t'.1.2.1) (k : (partPoints ω (constantChain σ₀ 0)) _⦋0⦌) :
    IsCoCartesianEdge p ((partPoints ω (constantChain σ₀ 0) ◁
      SSet.yonedaEquiv.symm (valueEdge hs h).edge ≫ vertexFamily ω β p σ₀).app _
        ((partPoints ω (constantChain σ₀ 0)).σ 0 k, stdSimplex.objEquiv.symm (𝟙 _))) := by
  have e : SSet.yonedaEquiv.symm (valueEdge hs h).edge = valueSimplex ω β p σ₀ hs (pairHom h) :=
    SSet.yonedaEquiv.symm_apply_apply _
  rw [e, whiskerLeft_valueSimplex]
  let u : (partPoints ω (constantChain σ₀ 0) ⊗ Δ[1] : SSet.{w}) _⦋1⦌ :=
    ((partPoints ω (constantChain σ₀ 0)).σ 0 k, stdSimplex.objEquiv.symm (𝟙 _))
  refine hs.2 ((insertParts ω σ₀ (pairHom h)).app _ u) ?_
  exact (congrArg SubOperation.level (partAt_insertParts ω σ₀ (pairHom h) u 0)).trans
    (hl.trans (congrArg SubOperation.level (partAt_insertParts ω σ₀ (pairHom h) u 1)).symm)

variable [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p]

/-- The sections over a tuple form a quasicategory. -/
instance quasicategory_vertexSections : Quasicategory (vertexSections ω β p σ₀) :=
  MarkedPair.quasicategory_sectionsAt inferInstance

/-- **Steps that keep the middle level are invertible.** -/
theorem isIso_valueFunctor_map {t t' : LevelTriple n} (f : t ⟶ t')
    (hl : t.1.2.1 = t'.1.2.1) : IsIso ((valueFunctor hs).map f) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{w} 0
  obtain ⟨J⟩ := MarkedPair.nonempty_invStruct_sectionsAt (q := p) inferInstance _
    (isCoCartesianEdge_valueEdge hs f.le hl)
  exact isIso_homMk_of_invStruct (J.ofEq (hom' := valueEdge hs f.le) rfl)

omit hs

omit [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p] in
/-- A property of steps that does not see names is carried between sections with the same
value. -/
theorem valueFunctor_map_congr {s' : partPoints ω (constantChain σ₀ j) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)
    (hs' : IsCorrespondenceSection ω β p (constantChain σ₀ j) s')
    (P : ∀ {a b : ((truncation 2).obj (vertexSections ω β p σ₀)).HomotopyCategory},
      (a ⟶ b) → Prop)
    {t t' : LevelTriple n} {u u' : LevelTriple j} (h : t ≤ t') (h' : u ≤ u')
    (e : valueSimplex ω β p σ₀ hs (pairHom h) = valueSimplex ω β p σ₀ hs' (pairHom h'))
    (hP : P ((valueFunctor hs).map (homOfLE h))) : P ((valueFunctor hs').map (homOfLE h')) := by
  have key : ∀ {a b a' b' : (vertexSections ω β p σ₀) _⦋0⦌} (d : Edge a b) (d' : Edge a' b'),
      d.edge = d'.edge → P (HomotopyCategory.homMk d.toTruncated) →
        P (HomotopyCategory.homMk d'.toTruncated) := by
    intro a b a' b' d d' hd hd'
    obtain rfl : a = a' := d.src_eq.symm.trans ((congrArg _ hd).trans d'.src_eq)
    obtain rfl : b = b' := d.tgt_eq.symm.trans ((congrArg _ hd).trans d'.tgt_eq)
    obtain rfl : d = d' := Edge.ext hd
    exact hd'
  exact key (valueEdge hs h) (valueEdge hs' h') (congrArg SSet.yonedaEquiv e) hP

section Halves

variable {S : partPoints ω (constantChain σ₀ 2) ⟶ E}
  (hS : IsCorrespondenceSection ω β p (constantChain σ₀ 2) S)
  {s₀ : partPoints ω (constantChain σ₀ 0) ⟶ E}
  (hs₀ : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s₀)
  {s₁ : partPoints ω (constantChain σ₀ 1) ⟶ E}
  (hs₁ : IsCorrespondenceSection ω β p (constantChain σ₀ 1) s₁)
  (h₁ : partsMap ω σ₀ (tripleMap (SimplexCategory.δ (1 : Fin 3)).toOrderHom) ≫ S =
    partsMap ω σ₀ (tripleMap (SimplexCategory.σ (0 : Fin 1)).toOrderHom) ≫ s₀)

omit [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p] in
include hs₀ h₁ in
/-- The long step of a triangle with degenerate long edge is invertible. -/
theorem isIso_valueFunctor_map_long :
    IsIso ((valueFunctor hS).map (homOfLE
      (show mkTriple (n := 2) 0 0 2 ≤ mkTriple 0 2 2 by decide))) := by
  have hd : IsCorrespondenceSection ω β p (constantChain σ₀ 1)
      (partsMap ω σ₀ (tripleMap (SimplexCategory.σ (0 : Fin 1)).toOrderHom) ≫ s₀) :=
    isCorrespondenceSection_partsMap ω β p σ₀ hs₀ _ fun _ _ h =>
      congrArg (SimplexCategory.σ (0 : Fin 1)).toOrderHom h
  refine valueFunctor_map_congr hd hS (fun {_ _} f => IsIso f)
    (show mkTriple (n := 1) 0 0 1 ≤ mkTriple 0 1 1 by decide) _ ?_ ?_
  · rw [valueSimplex_partsMap hS hd h₁]
    exact congrArg (valueSimplex ω β p σ₀ hS)
      (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  · refine valueFunctor_map_congr hs₀ hd (fun {_ _} f => IsIso f)
      (le_refl (mkTriple (n := 0) 0 0 0)) _ ?_ ?_
    · rw [valueSimplex_partsMap hs₀ hd rfl]
      exact congrArg (valueSimplex ω β p σ₀ hs₀)
        (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
    · exact ((valueFunctor hs₀).map_id _).symm ▸ inferInstance

include hS hs₀ h₁ in
/-- The middle step of an edge with a right inverse is a split monomorphism. -/
theorem isSplitMono_valueFunctor_map
    (h₂ : partsMap ω σ₀ (tripleMap (SimplexCategory.δ (2 : Fin 3)).toOrderHom) ≫ S = s₁) :
    IsSplitMono ((valueFunctor hs₁).map (homOfLE
      (show mkTriple (n := 1) 0 0 1 ≤ mkTriple 0 1 1 by decide))) := by
  refine valueFunctor_map_congr hS hs₁ (fun {_ _} f => IsSplitMono f)
    (show mkTriple (n := 2) 0 0 1 ≤ mkTriple 0 1 1 by decide) _ ?_ ?_
  · rw [valueSimplex_partsMap hS hs₁ h₂]
    exact congrArg (valueSimplex ω β p σ₀ hS)
      (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  let F := valueFunctor hS
  let a : mkTriple (n := 2) 0 0 2 ⟶ mkTriple 0 0 1 := homOfLE (by decide)
  let b : mkTriple (n := 2) 0 0 2 ⟶ mkTriple 0 1 2 := homOfLE (by decide)
  let c : mkTriple (n := 2) 0 1 2 ⟶ mkTriple 0 1 1 := homOfLE (by decide)
  let d : mkTriple (n := 2) 0 1 2 ⟶ mkTriple 0 2 2 := homOfLE (by decide)
  have := isIso_valueFunctor_map hS a rfl
  have := isIso_valueFunctor_map hS c rfl
  have hlong := isIso_valueFunctor_map_long hS hs₀ h₁
  have hbd : IsIso (F.map b ≫ F.map d) := by
    rw [← F.map_comp]
    exact hlong
  have : IsSplitMono (F.map b) := ⟨⟨⟨F.map d ≫ inv (F.map b ≫ F.map d), by
    rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩⟩
  have e : F.map (homOfLE (show mkTriple (n := 2) 0 0 1 ≤ mkTriple 0 1 1 by decide)) =
      inv (F.map a) ≫ F.map b ≫ F.map c := by
    rw [IsIso.eq_inv_comp, ← F.map_comp, ← F.map_comp]
    rfl
  show IsSplitMono (F.map _)
  rw [e]
  infer_instance

include hS hs₀ h₁ in
/-- The middle step of an edge with a left inverse is a split epimorphism. -/
theorem isSplitEpi_valueFunctor_map
    (h₀ : partsMap ω σ₀ (tripleMap (SimplexCategory.δ (0 : Fin 3)).toOrderHom) ≫ S = s₁) :
    IsSplitEpi ((valueFunctor hs₁).map (homOfLE
      (show mkTriple (n := 1) 0 0 1 ≤ mkTriple 0 1 1 by decide))) := by
  refine valueFunctor_map_congr hS hs₁ (fun {_ _} f => IsSplitEpi f)
    (show mkTriple (n := 2) 1 1 2 ≤ mkTriple 1 2 2 by decide) _ ?_ ?_
  · rw [valueSimplex_partsMap hS hs₁ h₀]
    exact congrArg (valueSimplex ω β p σ₀ hS)
      (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  let F := valueFunctor hS
  let a : mkTriple (n := 2) 0 1 2 ⟶ mkTriple 1 1 2 := homOfLE (by decide)
  let b : mkTriple (n := 2) 0 1 2 ⟶ mkTriple 0 2 2 := homOfLE (by decide)
  let c : mkTriple (n := 2) 0 2 2 ⟶ mkTriple 1 2 2 := homOfLE (by decide)
  let d : mkTriple (n := 2) 0 0 2 ⟶ mkTriple 0 1 2 := homOfLE (by decide)
  have := isIso_valueFunctor_map hS a rfl
  have := isIso_valueFunctor_map hS c rfl
  have hlong := isIso_valueFunctor_map_long hS hs₀ h₁
  have hdb : IsIso (F.map d ≫ F.map b) := by
    rw [← F.map_comp]
    exact hlong
  have : IsSplitEpi (F.map b) := ⟨⟨⟨inv (F.map d ≫ F.map b) ≫ F.map d, by
    rw [Category.assoc, IsIso.inv_hom_id]⟩⟩⟩
  have e : F.map (homOfLE (show mkTriple (n := 2) 1 1 2 ≤ mkTriple 1 2 2 by decide)) =
      inv (F.map a) ≫ F.map b ≫ F.map c := by
    rw [IsIso.eq_inv_comp, ← F.map_comp, ← F.map_comp]
    rfl
  show IsSplitEpi (F.map _)
  rw [e]
  infer_instance

end Halves

section Fibre

omit [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p]

/-- The fibre of the family over a tuple. -/
abbrev tupleFibre (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})
    (σ₀ : ComposableArrows O 0) : SSet.{w} :=
  (fibre (correspondenceFamily.proj ω β p) (σ₀ : (nerve O) _⦋0⦌) : SSet.{w})

/-- A section over a constant chain, as a simplex of the fibre over its tuple. -/
def sectionSimplex {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s) :
    (tupleFibre ω β p σ₀) _⦋n⦌ :=
  ⟨⟨constantChain σ₀ n, s, hs⟩,
    (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨⦋n⦌.const ⦋0⦌ 0, rfl⟩⟩

/-- Simplices of the fibre are sections over constant chains. -/
theorem exists_sectionSimplex_eq (x : (tupleFibre ω β p σ₀) _⦋n⦌) :
    ∃ (s : partPoints ω (constantChain σ₀ n) ⟶ E)
      (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s), sectionSimplex hs = x := by
  obtain ⟨⟨σ, s, hs⟩, hx⟩ := x
  obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  obtain rfl := Subsingleton.elim f (⦋n⦌.const ⦋0⦌ 0)
  change constantChain σ₀ n = σ at hf
  subst hf
  exact ⟨s, hs, rfl⟩

/-- A section is determined by its simplex. -/
theorem sectionSimplex_inj {s s' : partPoints ω (constantChain σ₀ n) ⟶ E}
    {hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s}
    {hs' : IsCorrespondenceSection ω β p (constantChain σ₀ n) s'}
    (h : sectionSimplex hs = sectionSimplex hs') : s = s' :=
  congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val h)).2)

/-- Sections with the same simplex. -/
theorem sectionSimplex_congr {s s' : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)
    (hs' : IsCorrespondenceSection ω β p (constantChain σ₀ n) s') (h : s = s') :
    sectionSimplex hs = sectionSimplex hs' := by
  subst h
  rfl

/-- A restricted section. -/
theorem map_sectionSimplex {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s) (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (h : IsCorrespondenceSection ω β p (constantChain σ₀ m)
      (partsMap ω σ₀ (tripleMap θ.toOrderHom) ≫ s)) :
    (tupleFibre ω β p σ₀).map θ.op (sectionSimplex hs) = sectionSimplex h := by
  refine Subtype.ext ?_
  refine congrArg (Sigma.mk (β := fun σ : ComposableArrows O m =>
    {u : partPoints ω σ ⟶ E // IsCorrespondenceSection ω β p σ u}) (constantChain σ₀ m))
    (Subtype.ext ?_)
  exact congrArg (· ≫ s) (restrict_eq_partsMap ω σ₀ θ.toOrderHom)

/-- A change of triples that factors through the middle level keeps equal levels equal. -/
theorem isCorrespondenceSection_levelTriples {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)
    (g : Fin (m + 1) →o LevelTriple n) :
    IsCorrespondenceSection ω β p (constantChain σ₀ m) (partsMap ω σ₀ (levelTriples g) ≫ s) :=
  isCorrespondenceSection_partsMap ω β p σ₀ hs _
    fun _ _ h => congrArg (fun i => (g i).1.2.1) h

/-- The sections over the tuple lie in the fibre. -/
theorem range_toFamily_le :
    SSet.Subcomplex.range (toFamily ω β p σ₀) ≤
      fibre (correspondenceFamily.proj ω β p) (σ₀ : (nerve O) _⦋0⦌) := by
  rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
  exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨⦋k⦌.const ⦋0⦌ 0, rfl⟩

variable (ω β p σ₀) in
/-- **The sections over a tuple in the fibre over it.** -/
def toFibre : vertexSections ω β p σ₀ ⟶ tupleFibre ω β p σ₀ :=
  SSet.Subcomplex.lift (toFamily ω β p σ₀) range_toFamily_le

/-- Values in the fibre are changed sections. -/
theorem toFibre_valueSimplex {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)
    (g : Fin (m + 1) →o LevelTriple n) :
    (toFibre ω β p σ₀).app _ (SSet.yonedaEquiv (valueSimplex ω β p σ₀ hs g)) =
      sectionSimplex (isCorrespondenceSection_levelTriples hs g) :=
  Subtype.ext (toFamily_valueSimplex ω β p σ₀ hs g _)

/-- The identity change of triples. -/
theorem partsMap_id : partsMap ω σ₀ (OrderHom.id (α := LevelTriple n)) = 𝟙 _ :=
  hom_ext_of_partAt (fun _ x k => (partAt_partsMap ω σ₀ _ x k).trans rfl)
    ((partsMap_snd ω σ₀ _).trans (Category.id_comp _).symm)

/-- Placing the one triple of a tuple before taking point and level changes nothing. -/
theorem insertParts_toLevel_zero :
    insertParts ω σ₀ (OrderHom.const (Fin 1) (mkTriple (n := 0) 0 0 0)) ≫ toLevel ω σ₀ 0 =
      𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, lift_fst, Category.id_comp]
  refine hom_ext_of_partAt (fun d x k => ?_) ?_
  · rw [NatTrans.comp_app_apply]
    refine (partAt_restrict ω (constantChain σ₀ 0) (OrderHom.const _ 0) _ k).trans
      ((congrArg (SubOperation.restrict (constantChain σ₀ 0) (OrderHom.const _ 0)).obj
        (partAt_insertParts ω σ₀ _ x k)).trans ?_)
    exact part_ext (Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
      (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _))))
      HEq.rfl
  · rw [Category.assoc]
    exact (congrArg (_ ≫ ·) (restrict_snd ω _)).trans (insertParts_snd ω σ₀ _)

/-- An object of the fibre is the image of the value of its section only. -/
theorem eq_valueVertex {s : partPoints ω (constantChain σ₀ 0) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s)
    {v : (vertexSections ω β p σ₀) _⦋0⦌} (h : (toFibre ω β p σ₀).app _ v = sectionSimplex hs) :
    v = valueVertex hs (mkTriple 0 0 0) := by
  refine SSet.yonedaEquiv.symm.injective (MarkedPair.sectionsAt_hom_ext ?_)
  rw [Equiv.symm_apply_apply]
  change _ ◁ _ ≫ vertexFamily ω β p σ₀ = _ ◁ _ ≫ vertexFamily ω β p σ₀
  have e : toLevel ω σ₀ 0 ≫ _ ◁ SSet.yonedaEquiv.symm v ≫ vertexFamily ω β p σ₀ = s :=
    sectionSimplex_inj (hs := isCorrespondenceSection_toLevel ω β p σ₀ _) h
  rw [whiskerLeft_valueSimplex]
  conv_rhs => rw [← e]
  rw [← Category.assoc, insertParts_toLevel_zero, Category.id_comp]

/-- The only value of a section over the tuple gives it back. -/
theorem toFibre_valueVertex {s : partPoints ω (constantChain σ₀ 0) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s) :
    (toFibre ω β p σ₀).app _ (valueVertex hs (mkTriple 0 0 0)) = sectionSimplex hs := by
  refine (toFibre_valueSimplex hs _).trans (sectionSimplex_congr _ hs ?_)
  refine (congrArg (· ≫ s) ?_).trans (Category.id_comp s)
  refine hom_ext_of_partAt (fun d x k => ?_)
    ((partsMap_snd ω σ₀ _).trans (Category.id_comp _).symm)
  refine (partAt_partsMap ω σ₀ _ x k).trans ?_
  exact part_ext (Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
    (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _))))
    HEq.rfl

/-- Every object of the fibre comes from the sections over the tuple. -/
theorem exists_toFibre_eq (x : (tupleFibre ω β p σ₀) _⦋0⦌) :
    ∃ v, (toFibre ω β p σ₀).app _ v = x := by
  obtain ⟨s, hs, rfl⟩ := exists_sectionSimplex_eq x
  exact ⟨_, toFibre_valueVertex hs⟩

/-- The first shift of the triples of two steps to those of one step: level `0` goes to the
lowest triple and the other levels are moved down. -/
def shiftLow : LevelTriple 2 →o LevelTriple 1 where
  toFun t := if t.1.2.1 = 0 then mkTriple 0 0 1
    else tripleMap (SimplexCategory.σ (0 : Fin 2)).toOrderHom t
  monotone' := by decide

/-- The second shift of the triples of two steps to those of one step. -/
def shiftHigh : LevelTriple 2 →o LevelTriple 1 where
  toFun t := if t.1.2.1 = 0 then mkTriple 0 0 1
    else if t.1.2.1 = 2 ∧ t.1.1 ≠ 0 then mkTriple 1 1 1 else mkTriple 0 1 1
  monotone' := by decide

variable [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p]

/-- **Invertible edges of the fibre come from sections over the tuple** up to homotopy. -/
theorem exists_toFibre_homMk_eq {u u' : (vertexSections ω β p σ₀) _⦋0⦌}
    (a : Edge ((toFibre ω β p σ₀).app _ u) ((toFibre ω β p σ₀).app _ u'))
    (ha : Nonempty a.InvStruct) :
    ∃ γ : Edge u u', Nonempty γ.InvStruct ∧
      HomotopyCategory.homMk (γ.map (toFibre ω β p σ₀)).toTruncated =
        HomotopyCategory.homMk a.toTruncated := by
  obtain ⟨I⟩ := ha
  obtain ⟨e, he₀, he₁⟩ := a
  obtain ⟨s, hs, rfl⟩ := exists_sectionSimplex_eq e
  -- the middle step is invertible
  let F := valueFunctor hs
  let α : mkTriple (n := 1) 0 0 1 ⟶ mkTriple 0 1 1 := homOfLE (by decide)
  have hrest : ∀ {k l : ℕ} {t : partPoints ω (constantChain σ₀ l) ⟶ E}
      (ht : IsCorrespondenceSection ω β p (constantChain σ₀ l) t) (θ : ⦋k⦌ ⟶ ⦋l⦌),
      IsCorrespondenceSection ω β p (constantChain σ₀ k)
        (partsMap ω σ₀ (tripleMap θ.toOrderHom) ≫ t) := fun ht θ =>
    isCorrespondenceSection_partsMap ω β p σ₀ ht _ fun _ _ h => congrArg θ.toOrderHom h
  obtain ⟨S, hS, hS'⟩ := exists_sectionSimplex_eq I.homInvId.simplex
  obtain ⟨T, hT, hT'⟩ := exists_sectionSimplex_eq I.invHomId.simplex
  obtain ⟨s₀, hs₀, hs₀'⟩ := exists_sectionSimplex_eq ((toFibre ω β p σ₀).app _ u)
  obtain ⟨t₀, ht₀, ht₀'⟩ := exists_sectionSimplex_eq ((toFibre ω β p σ₀).app _ u')
  have hmono : IsSplitMono (F.map α) := by
    refine isSplitMono_valueFunctor_map hS hs₀ hs
      (sectionSimplex_inj (hs := hrest hS _) (hs' := hrest hs₀ (SimplexCategory.σ 0)) ?_)
      (sectionSimplex_inj (hs := hrest hS _) (hs' := hs) ?_)
    · exact (map_sectionSimplex hS _ _).symm.trans ((congrArg _ hS').trans
        (I.homInvId.d₁.trans ((congrArg _ hs₀'.symm).trans (map_sectionSimplex hs₀ _ _))))
    · exact (map_sectionSimplex hS _ _).symm.trans ((congrArg _ hS').trans I.homInvId.d₂)
  have hepi : IsSplitEpi (F.map α) := by
    refine isSplitEpi_valueFunctor_map hT ht₀ hs
      (sectionSimplex_inj (hs := hrest hT _) (hs' := hrest ht₀ (SimplexCategory.σ 0)) ?_)
      (sectionSimplex_inj (hs := hrest hT _) (hs' := hs) ?_)
    · exact (map_sectionSimplex hT _ _).symm.trans ((congrArg _ hT').trans
        (I.invHomId.d₁.trans ((congrArg _ ht₀'.symm).trans (map_sectionSimplex ht₀ _ _))))
    · exact (map_sectionSimplex hT _ _).symm.trans ((congrArg _ hT').trans I.invHomId.d₀)
  have : IsIso (F.map α) := isIso_of_mono_of_isSplitEpi _
  -- the ends
  have hu : u = valueVertex hs (mkTriple 0 0 0) := by
    have h := hrest hs (SimplexCategory.δ (1 : Fin 2))
    refine (eq_valueVertex h (he₀.symm.trans (map_sectionSimplex hs _ h))).trans ?_
    refine congrArg SSet.yonedaEquiv ((valueSimplex_partsMap hs h rfl _).trans ?_)
    exact congrArg (valueSimplex ω β p σ₀ hs)
      (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  have hu' : u' = valueVertex hs (mkTriple 1 1 1) := by
    have h := hrest hs (SimplexCategory.δ (0 : Fin 2))
    refine (eq_valueVertex h (he₁.symm.trans (map_sectionSimplex hs _ h))).trans ?_
    refine congrArg SSet.yonedaEquiv ((valueSimplex_partsMap hs h rfl _).trans ?_)
    exact congrArg (valueSimplex ω β p σ₀ hs)
      (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  subst hu hu'
  let i₀ : mkTriple (n := 1) 0 0 1 ⟶ mkTriple 0 0 0 := homOfLE (by decide)
  let i₁ : mkTriple (n := 1) 0 1 1 ⟶ mkTriple 1 1 1 := homOfLE (by decide)
  have : IsIso (F.map i₀) := isIso_valueFunctor_map hs i₀ rfl
  have : IsIso (F.map i₁) := isIso_valueFunctor_map hs i₁ rfl
  let M := inv (F.map i₀) ≫ F.map α ≫ F.map i₁
  obtain ⟨γ, hγ⟩ := TwoCells.exists_homMk_eq (E := vertexSections ω β p σ₀)
    (x := valueVertex hs (mkTriple 0 0 0)) (y := valueVertex hs (mkTriple 1 1 1)) M
  have hM : IsIso M := inferInstance
  have hiso : IsIso (HomotopyCategory.homMk γ.toTruncated) := by
    rw [hγ]
    exact hM
  refine ⟨γ, SSet.nonempty_invStruct_of_isIso_homMk γ hiso, ?_⟩
  -- the two triangles with a common long edge
  let G := Truncated.mapHomotopyCategory ((truncation 2).map (toFibre ω β p σ₀))
  let f : Edge ((toFibre ω β p σ₀).app _ (valueVertex hs (mkTriple 0 0 0)))
      ((toFibre ω β p σ₀).app _ (valueVertex hs (mkTriple 1 1 1))) :=
    Edge.mk (sectionSimplex hs) he₀ he₁
  have hlow : ∀ g : LevelTriple 2 →o LevelTriple 1,
      (∀ t t' : LevelTriple 2, t.1.2.1 = t'.1.2.1 → (g t).1.2.1 = (g t').1.2.1) →
        IsCorrespondenceSection ω β p (constantChain σ₀ 2) (partsMap ω σ₀ g ≫ s) :=
    fun g => isCorrespondenceSection_partsMap ω β p σ₀ hs g
  let T₁ := sectionSimplex (hlow shiftLow (by decide))
  let T₂ := sectionSimplex (hlow shiftHigh (by decide))
  have hcomp : ∀ (g : LevelTriple 2 →o LevelTriple 1) (θ : ⦋1⦌ ⟶ ⦋2⦌) hg,
      (tupleFibre ω β p σ₀).map θ.op (sectionSimplex (hlow g hg)) =
        sectionSimplex (isCorrespondenceSection_partsMap ω β p σ₀ hs
          (g.comp (tripleMap θ.toOrderHom)) fun t t' h => hg _ _ (congrArg θ.toOrderHom h)) :=
    fun g θ hg => (map_sectionSimplex (hlow g hg) θ (hrest (hlow g hg) θ)).trans
      (sectionSimplex_congr _ _ (by rw [← Category.assoc, partsMap_comp]))
  have hf : (tupleFibre ω β p σ₀).δ 0 T₁ = sectionSimplex hs := by
    refine (hcomp shiftLow (SimplexCategory.δ 0) (by decide)).trans
      (sectionSimplex_congr _ hs ?_)
    rw [show shiftLow.comp (tripleMap (SimplexCategory.δ (0 : Fin 3)).toOrderHom) =
      OrderHom.id from OrderHom.ext _ _ (funext (by decide))]
    exact (congrArg (· ≫ s) partsMap_id).trans (Category.id_comp s)
  have hend : (tupleFibre ω β p σ₀).δ 0 ((tupleFibre ω β p σ₀).δ 1 T₁) =
      (toFibre ω β p σ₀).app _ (valueVertex hs (mkTriple 1 1 1)) :=
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl T₁).trans
      ((congrArg ((tupleFibre ω β p σ₀).δ 0) hf).trans he₁)
  let h : Edge ((toFibre ω β p σ₀).app _ (valueVertex hs (mkTriple 0 0 1)))
      ((toFibre ω β p σ₀).app _ (valueVertex hs (mkTriple 1 1 1))) :=
    Edge.mk ((tupleFibre ω β p σ₀).δ 1 T₁) (by
      refine (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl T₁).symm.trans ?_
      refine Eq.trans (congrArg ((tupleFibre ω β p σ₀).δ 1)
        (a₂ := (toFibre ω β p σ₀).app _ (valueEdge hs i₀.le).edge) ?_)
        (((valueEdge hs i₀.le).map (toFibre ω β p σ₀)).src_eq)
      refine (hcomp shiftLow (SimplexCategory.δ 2) (by decide)).trans
        ((sectionSimplex_congr _ _ ?_).trans
        (toFibre_valueSimplex hs _).symm)
      exact congrArg (fun g => partsMap ω σ₀ g ≫ s) (OrderHom.ext _ _ (funext (by decide))))
      hend
  have c₁ : Edge.CompStruct ((valueEdge hs i₀.le).map (toFibre ω β p σ₀)) f h :=
    Edge.CompStruct.mk T₁
      ((hcomp shiftLow (SimplexCategory.δ 2) (by decide)).trans ((sectionSimplex_congr _ _
        (congrArg (fun g => partsMap ω σ₀ g ≫ s)
        (OrderHom.ext _ _ (funext (by decide))))).trans (toFibre_valueSimplex hs _).symm))
      hf
      rfl
  have c₂ : Edge.CompStruct ((valueEdge hs α.le).map (toFibre ω β p σ₀))
      ((valueEdge hs i₁.le).map (toFibre ω β p σ₀)) h :=
    Edge.CompStruct.mk T₂
      ((hcomp shiftHigh (SimplexCategory.δ 2) (by decide)).trans ((sectionSimplex_congr _ _
        (congrArg (fun g => partsMap ω σ₀ g ≫ s)
        (OrderHom.ext _ _ (funext (by decide))))).trans (toFibre_valueSimplex hs _).symm))
      ((hcomp shiftHigh (SimplexCategory.δ 0) (by decide)).trans ((sectionSimplex_congr _ _
        (congrArg (fun g => partsMap ω σ₀ g ≫ s)
        (OrderHom.ext _ _ (funext (by decide))))).trans (toFibre_valueSimplex hs _).symm))
      ((hcomp shiftHigh (SimplexCategory.δ 1) (by decide)).trans (Eq.trans (sectionSimplex_congr _ _
        (congrArg (fun g => partsMap ω σ₀ g ≫ s) (OrderHom.ext _ _ (funext (by decide)))))
          (hcomp shiftLow (SimplexCategory.δ 1) (by decide)).symm))
  have key := (HomotopyCategory.homMk_comp_homMk c₁.toTruncated).trans
    (HomotopyCategory.homMk_comp_homMk c₂.toTruncated).symm
  have hG : G.map (F.map i₀) ≫ HomotopyCategory.homMk f.toTruncated =
      G.map (F.map α) ≫ G.map (F.map i₁) := key
  change G.map (HomotopyCategory.homMk γ.toTruncated) = HomotopyCategory.homMk f.toTruncated
  have e : G.map M = inv (G.map (F.map i₀)) ≫ G.map (F.map α) ≫ G.map (F.map i₁) := by
    simp only [M, Functor.map_comp, Functor.map_inv]
  exact ((congrArg G.map hγ).trans e).trans ((IsIso.inv_comp_eq _).2 hG.symm)

end Fibre

end LanglandsSpectral
