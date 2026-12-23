import Canon.CobordismLurie.HomotopyBicategory.Proofs.EdgeSurjective
import Canon.FusionFieldTheory.Proofs.Adjoints.Unique
import Canon.Lemmas.HigherCat.Proofs.NamedAdjunctions
import Canon.Lemmas.HigherCat.Proofs.ReflectedCellAdjoints

/-!
# Fully dualizable objects of a symmetric monoidal (∞, 3)-category, from right adjoints

An object of a symmetric monoidal (∞, 3)-category is fully dualizable when it has duals, the
evaluations and the coevaluations have adjoints, and the units and the counits of these have right
adjoints.  Left adjoints of the units and counits are not asked for: the right adjoints of the unit
and the counit of an adjunction are the counit and the unit of one in the other direction.

## Main results

* `HigherCat.unitCounitCellOf_unique`: adjunction cells with the same right adjoint.
* `HigherCat.isFullyDualizable_of_rightAdjoints`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLurie FieldTheoryResults StandardForms.AnySize
open CobordismLurie.DualizablePart (arrClass cellClass cellClass_comp_left cellClass_comp_right
  deloopingCells)
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory Published3.Links.FibreAdjoints
open CobordismGeneral.Algebras (exists_markedArr_over)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace HigherCat

section Unique

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hrows hcols in
/-- Adjunction cells with the same right adjoint have the same unit and the same counit, up to
paths. -/
theorem unitCounitCellOf_unique (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌))
    (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌)) {z z' : levelPoint Y 4} {η η' ε ε' : HoArrow (Y _⦋1⦌)}
    (h : UnitCounitCellOf Y z η ε) (h' : UnitCounitCellOf Y z' η' ε')
    (e : SSet.π₀.mk (edgeOf Y z 2 3) = SSet.π₀.mk (edgeOf Y z' 2 3)) :
    η.edgeClass = η'.edgeClass ∧ ε.edgeClass = ε'.edgeClass := by
  obtain ⟨a, b, g, hg⟩ := exists_markedArr_over hrows hcols (edgeOf Y z 2 3)
  obtain ⟨f, adj, -, hη, hε⟩ := exists_adjunction_cellClass hrows hcols hc₁ hc₂ g h
    (congrArg SSet.π₀.mk hg)
  obtain ⟨f', adj', -, hη', hε'⟩ := exists_adjunction_cellClass hrows hcols hc₁ hc₂ g h'
    ((congrArg SSet.π₀.mk hg).trans e)
  let θ : f' ≅ f := (Bicategory.conjugateIsoEquiv adj adj').symm (Iso.refl g)
  have e : Bicategory.conjugateEquiv adj adj' θ.hom = 𝟙 g :=
    congrArg Iso.hom ((Bicategory.conjugateIsoEquiv adj adj').apply_symm_apply (Iso.refl g))
  have e₁ := Bicategory.Adjunction.unit_conjugateEquiv adj adj' θ.hom
  have e₂ := Bicategory.Adjunction.conjugateEquiv_counit adj adj' θ.hom
  rw [e, Bicategory.whiskerLeft_id, Category.comp_id] at e₁
  rw [e, Bicategory.id_whiskerRight, Category.id_comp] at e₂
  rw [← hη, ← hη', ← hε, ← hε', e₁, e₂]
  exact ⟨cellClass_comp_right _ hc₁ _ (Bicategory.whiskerRightIso θ g),
    (cellClass_comp_left _ hc₁ (Bicategory.whiskerLeftIso g θ) _).symm⟩

end Unique

section Criterion

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + 2)}
  (hA : IsSymmetricMonoidalComplete A)
  (G : ∀ k, Set (SSet.π₀ ((((deloopingSpace A).cells k) _⦋1⦌) _⦋0⦌)))

/-- The class of a 1-morphism among the 2-morphisms of the bar construction. -/
abbrev barArrowClass
    {a b : HomotopyBicategory (n := 0 + 1) (A.obj (1 : ℕ)) (hA.2 (1 : ℕ)).1} (f : a ⟶ b) :
    SSet.π₀ ((((deloopingSpace A).cells (1 + 1)) _⦋1⦌) _⦋0⦌) :=
  arrClass (hA.2 (1 : ℕ)) (deloopingCells A one_pos) (HomotopyBicategory.Hom.arrow f)

/-- The classes of the units and the counits of the adjunctions between 1-morphisms with classes
in `G`. -/
def adjunctionClasses :
    Set (SSet.π₀ ((((deloopingSpace A).cells (1 + 1 + 1)) _⦋1⦌) _⦋0⦌)) :=
  {c | ∃ (a b : HomotopyBicategory (n := 0 + 1) (A.obj (1 : ℕ)) (hA.2 (1 : ℕ)).1) (f : a ⟶ b)
    (g : b ⟶ a) (adj : f ⊣ g), barArrowClass hA f ∈ G 2 ∧ barArrowClass hA g ∈ G 2 ∧
      (c = barCellClass (hA.2 (1 : ℕ)) adj.unit ∨ c = barCellClass (hA.2 (1 : ℕ)) adj.counit)}

variable (hG : ∀ ⦃a b : HomotopyBicategory (n := 0 + 1) (A.obj (1 : ℕ)) (hA.2 (1 : ℕ)).1⦄
  (f : a ⟶ b), barArrowClass hA f ∈ G 2 → ∃ (g : b ⟶ a) (adj : f ⊣ g), barArrowClass hA g ∈ G 2 ∧
    (∃ η, (cellAdjoints (hA.2 (1 : ℕ))).rel adj.unit η) ∧
      ∃ ε, (cellAdjoints (hA.2 (1 : ℕ))).rel adj.counit ε)

include hG in
/-- The units and the counits have adjoints on both sides among them. -/
theorem exists_areAdjointClasses (c) (hc : c ∈ adjunctionClasses hA G) :
    (∃ d ∈ adjunctionClasses hA G, AreAdjointClasses c d) ∧
      ∃ d ∈ adjunctionClasses hA G, AreAdjointClasses d c := by
  have c₂ := isCompleteSegalSpace_deloopingCells hA (k := 1 + 1) (by omega) (by omega)
  have c₃ := isCompleteSegalSpace_deloopingCells hA (k := 1 + 1 + 1) (by omega) (by omega)
  obtain ⟨a, b, f, g, adj, hf, hg, hc⟩ := hc
  obtain ⟨_, adj₁, -, hη, hε⟩ := hG f hf
  obtain ⟨k, h₁, h₂⟩ := (cellAdjoints (hA.2 (1 : ℕ))).exists_reversed adj₁ hη hε adj
  obtain ⟨_, adj₂, -, hη, hε⟩ := hG g hg
  obtain ⟨l, h₃, h₄⟩ := (cellAdjoints (hA.2 (1 : ℕ))).exists_reversed adj₂ hη hε k
  obtain ⟨e₁, e₂⟩ := barCellClass_unit_eq (hA.2 (1 : ℕ)) c₂ adj l
  have m₁ : barCellClass (hA.2 (1 : ℕ)) k.unit ∈ adjunctionClasses hA G :=
    ⟨b, a, g, f, k, hg, hf, Or.inl rfl⟩
  have m₂ : barCellClass (hA.2 (1 : ℕ)) k.counit ∈ adjunctionClasses hA G :=
    ⟨b, a, g, f, k, hg, hf, Or.inr rfl⟩
  have r₁ := areAdjointClasses_of_rel (hA.2 (1 : ℕ)) c₃ h₁
  have r₂ := areAdjointClasses_of_rel (hA.2 (1 : ℕ)) c₃ h₂
  have r₃ := areAdjointClasses_of_rel (hA.2 (1 : ℕ)) c₃ h₃
  have r₄ := areAdjointClasses_of_rel (hA.2 (1 : ℕ)) c₃ h₄
  rw [← e₂] at r₃
  rw [← e₁] at r₄
  obtain rfl | rfl := hc
  · exact ⟨⟨_, m₂, r₁⟩, _, m₂, r₄⟩
  · exact ⟨⟨_, m₁, r₂⟩, _, m₁, r₃⟩

/-- Every class of 2-morphisms of the bar construction is that of a 1-morphism. -/
theorem exists_barArrowClass_eq (c : SSet.π₀ ((((deloopingSpace A).cells (1 + 1)) _⦋1⦌) _⦋0⦌)) :
    ∃ (a b : HomotopyBicategory (n := 0 + 1) (A.obj (1 : ℕ)) (hA.2 (1 : ℕ)).1) (f : a ⟶ b),
      barArrowClass hA f = c := by
  obtain ⟨z, rfl⟩ := c.mk_surjective
  have := isIso_deloopingCells A (j := 1) one_pos
  let e := asIso (deloopingCells A one_pos)
  obtain ⟨a, b, f, hf⟩ := HomotopyBicategory.exists_edge_eq (n := 0 + 1) (hA.2 (1 : ℕ)).1
    (mapPoint e.inv z)
  refine ⟨a, b, f, (arrClass_eq_edge (n := 0 + 1) (hA.2 (1 : ℕ)) _ f).trans ?_⟩
  rw [hf]
  exact congrArg (fun t => SSet.π₀.mk (mapPoint t z)) e.inv_hom_id

include hG in
/-- The 1-morphisms have adjoints on both sides among them, with units and counits as above. -/
theorem isAdjointIn_of_adjunctions (G' : ∀ k, Set (SSet.π₀ ((((deloopingSpace A).cells k) _⦋1⦌)
    _⦋0⦌))) (h₂ : G' 2 = G 2) (h₃ : G' 3 = adjunctionClasses hA G) (c) (hc : c ∈ G 2) :
    IsAdjointIn G' 1 2 2 3 c ∧ IsAdjointIn G' 2 3 1 2 c := by
  have c₂ := isCompleteSegalSpace_deloopingCells hA (k := 1 + 1) (by omega) (by omega)
  obtain ⟨a, b, f, rfl⟩ := exists_barArrowClass_eq hA c
  obtain ⟨g, adj, hg, hη, hε⟩ := hG f hc
  obtain ⟨k, -, -⟩ := (cellAdjoints (hA.2 (1 : ℕ))).exists_reversed adj hη hε adj
  obtain ⟨ω, u, v, hω, e₁, e₂, hu, hv⟩ := exists_cells_barCellClass (hA.2 (1 : ℕ)) c₂ adj
  obtain ⟨ω', u', v', hω', e₁', e₂', hu', hv'⟩ := exists_cells_barCellClass (hA.2 (1 : ℕ)) c₂ k
  exact ⟨⟨ω, u, v, hω, e₁, h₂ ▸ e₂ ▸ hg, h₃ ▸ ⟨a, b, f, g, adj, hc, hg, Or.inl hu⟩,
      h₃ ▸ ⟨a, b, f, g, adj, hc, hg, Or.inr hv⟩⟩,
    ω', u', v', hω', e₂', h₂ ▸ e₁' ▸ hg, h₃ ▸ ⟨b, a, g, f, k, hg, hc, Or.inl hu'⟩,
      h₃ ▸ ⟨b, a, g, f, k, hg, hc, Or.inr hv'⟩⟩

include hG in
/-- **Full dualizability from right adjoints.** An object with duals whose evaluations and
coevaluations lie in a class of 1-morphisms with right adjoints in the class, such that the units
and counits have right adjoints, is fully dualizable. -/
theorem isFullyDualizable_of_adjunctions
    (h : ∀ c ∈ G 1, IsAdjointIn G 1 2 2 3 c ∧ IsAdjointIn G 2 3 1 2 c) (x : (A.obj (1 : ℕ)).Obj)
    (hx : SSet.π₀.mk (deloopingArrow A x) ∈ G 1) : IsFullyDualizable A x := by
  let G' : ∀ k, Set (SSet.π₀ ((((deloopingSpace A).cells k) _⦋1⦌) _⦋0⦌)) := fun k =>
    match k with
    | 1 => G 1
    | 2 => G 2
    | 3 => adjunctionClasses hA G
    | _ => Set.univ
  refine isFullyDualizable_of_adjointsAmong A hA G' (fun k hk₀ hk c hc => ?_) x hx
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · exact h c hc
  · exact isAdjointIn_of_adjunctions hA G hG G' rfl rfl c hc
  · obtain ⟨⟨d, hd, ω, η, ε, hω, h₁, h₂⟩, d', hd', ω', η', ε', hω', h₁', h₂'⟩ :=
      exists_areAdjointClasses hA G hG c hc
    exact ⟨⟨ω, η, ε, hω, h₁, h₂ ▸ hd, trivial, trivial⟩,
      ω', η', ε', hω', h₂', h₁' ▸ hd', trivial, trivial⟩

/-- An adjunction cell of the bar construction over a 1-morphism gives an adjunction whose unit and
counit have the classes of those of the cell. -/
theorem exists_adjunction_barCellClass
    {a b : HomotopyBicategory (n := 0 + 1) (A.obj (1 : ℕ)) (hA.2 (1 : ℕ)).1} (f : a ⟶ b)
    {ω : levelPoint ((deloopingSpace A).cells (1 + 1)) 4}
    {η ε : HoArrow (((deloopingSpace A).cells (1 + 1)) _⦋1⦌)}
    (h : UnitCounitCellOf ((deloopingSpace A).cells (1 + 1)) ω η ε)
    (hf : SSet.π₀.mk (edgeOf _ ω 1 2) = barArrowClass hA f) :
    ∃ (g : b ⟶ a) (adj : f ⊣ g), barArrowClass hA g = SSet.π₀.mk (edgeOf _ ω 2 3) ∧
      barCellClass (hA.2 (1 : ℕ)) adj.unit = raise η.edgeClass ∧
      barCellClass (hA.2 (1 : ℕ)) adj.counit = raise ε.edgeClass := by
  have hX := hA.2 (1 : ℕ)
  have hD : IsNUpleSegal (deloopingSpace A) := (hA.1.isNFoldSegal_deloopingSpace fun m K =>
    (hA.2 m).1.1.kanComplex_obj 0 K.unop).1
  have hr := hD.isSegalSpace_cells_row (j := 1 + 1) (by omega)
  have hc := hD.isSegalSpace_cells_column (j := 1 + 1) (by omega) (by omega)
  have hs := CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (j := 1 + 1) (by omega)
    (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (B := A) (i := ⟨1, by omega⟩)
      fun m => (hA.2 m).2.2 _)
  have := isIso_deloopingCells A (j := 1) one_pos
  have hω := (unitCounitCell_iff_exists_unitCounitCellOf ω).2 ⟨η, ε, h⟩
  have side : IsSide ((A.obj (1 : ℕ)).cells 1) 1 2 (HomotopyBicategory.edge f) :=
    isSide_of_iso (asIso (deloopingCells A one_pos))
      ⟨ω, hω, hf.trans (arrClass_eq_edge (n := 0 + 1) hX _ f)⟩
  obtain ⟨g, ⟨adj⟩⟩ := (HomotopyBicategory.exists_rightAdjoint_iff_isAdjointPair (n := 0 + 1)
    hX.1 hX f).2 ((exists_isAdjointPair_iff_isAdjunctionCell hX (k := 1) (by omega)
      (HomotopyBicategory.edge f)).2.2 side)
  obtain ⟨ω', u, v, hω', e₁, e₂, hu, hv⟩ := exists_cells_barCellClass hX (hs _) adj
  have pair : ∀ {z}, AdmitsAdjoints.IsAdjunctionCell ((deloopingSpace A).cells (1 + 1)) z →
      SSet.π₀.mk (edgeOf _ z 1 2) = SSet.π₀.mk (edgeOf _ ω 1 2) →
      AdmitsAdjoints.IsAdjointPair _ (edgeOf _ ω 1 2) (edgeOf _ z 2 3) := fun {z} hz e =>
    isAdjointPair_of_π₀_mk_eq hr (hs _) ⟨z, hz, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩,
      HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩ e.symm rfl
  have e₃ := π₀_mk_eq_of_isAdjointPair hr hc (hs _) (hs _)
    (pair ((unitCounitCell_iff_exists_unitCounitCellOf ω').2 ⟨u, v, hω'⟩) (e₁.trans hf.symm))
    (pair hω rfl)
  obtain ⟨hu', hv'⟩ := unitCounitCellOf_unique hr hc (hs _) (hs _) hω' h e₃
  exact ⟨g, adj, e₂.symm.trans e₃, hu.symm.trans (congrArg raise hu'),
    hv.symm.trans (congrArg raise hv')⟩

include hA in
/-- The criterion below, for the objects of the homotopy 2-category. -/
theorem isFullyDualizable_of_rightAdjoints_aux
    (h : ∀ k, 0 < k → k < 3 → ∀ c ∈ G k, IsAdjointIn G 1 2 2 3 c ∧ IsAdjointIn G 2 3 1 2 c)
    (h₃ : ∀ c ∈ G 3, ∃ d, AreAdjointClasses c d) (x : (A.obj (1 : ℕ)).Obj)
    (hx : SSet.π₀.mk (deloopingArrow A x) ∈ G 1) : IsFullyDualizable A x := by
  refine isFullyDualizable_of_adjunctions hA G (fun a b f hf => ?_) (h 1 one_pos (by omega)) x hx
  obtain ⟨ω, η, ε, hω, e, hd, hη, hε⟩ := (h 2 two_pos (by omega) _ hf).1
  obtain ⟨g, adj, hg, hu, hc⟩ := exists_adjunction_barCellClass hA f hω e
  refine ⟨g, adj, hg ▸ hd, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := h₃ _ (hu ▸ hη)
    exact exists_rel_of_areAdjointClasses (hA.2 (1 : ℕ)) _ hd
  · obtain ⟨d, hd⟩ := h₃ _ (hc ▸ hε)
    exact exists_rel_of_areAdjointClasses (hA.2 (1 : ℕ)) _ hd

end Criterion

/-- **Full dualizability from right adjoints of 2-morphisms.** An object is fully dualizable when it
lies in a family of objects and 1-morphisms that have both adjoints among them, such that the units
and counits have right adjoints. -/
theorem isFullyDualizable_of_rightAdjoints {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}
    (hA : IsSymmetricMonoidalComplete A)
    (G : ∀ k, Set (SSet.π₀ ((((deloopingSpace A).cells k) _⦋1⦌) _⦋0⦌)))
    (h : ∀ k, 0 < k → k < 3 → ∀ c ∈ G k, IsAdjointIn G 1 2 2 3 c ∧ IsAdjointIn G 2 3 1 2 c)
    (h₃ : ∀ c ∈ G (2 + 1), ∃ d, AreAdjointClasses c d) (x : (A.obj (1 : ℕ)).Obj)
    (hx : SSet.π₀.mk (deloopingArrow A x) ∈ G 1) : IsFullyDualizable A x :=
  isFullyDualizable_of_rightAdjoints_aux hA G h h₃ x hx

end HigherCat
