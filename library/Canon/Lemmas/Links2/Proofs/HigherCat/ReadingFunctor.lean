import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.MapFunctor
import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison
import Canon.Lemmas.StatementNotions.HomotopyBicategory.MapComposition

/-!
# Readings of homotopy 2-categories and maps of Segal spaces

When the simplices of an n-fold Segal space are read in a marked bisimplicial space, its homotopy
2-category has a pseudofunctor to the bicategory of edges between marks. Let a map of marked spaces
follow a map of n-fold Segal spaces on these simplices. Then the pseudofunctors of the two maps
agree under the comparison, strictly.

## Main definitions and statements

* `Published2.Links.HigherCat.readingComparison`: the comparison of a reading.
* `Published2.Links.HigherCat.homotopyBicategoryMap_comp_readingComparison`: it is natural.
-/

universe u

open CategoryTheory CategoryTheory.Prod Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLurie CobordismLurie.LabelledSimplex CobordismLurie.IsSegalDiagram
open CobordismLurie.HomotopyBicategory StatementNotions CobordismLow.DimensionTwo.DualPart

namespace Published2.Links.HigherCat

section Arrows

variable {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z} {p q r p' q' r' : HoPoint hZ}

/-- The arrow of a composite is determined by the two arrows. -/
theorem arrow_comp_congr {f : p ⟶ q} {g : q ⟶ r} {f' : p' ⟶ q'} {g' : q' ⟶ r'}
    (hf : HoPoint.arrow f = HoPoint.arrow f') (hg : HoPoint.arrow g = HoPoint.arrow g') :
    HoPoint.arrow (f ≫ g) = HoPoint.arrow (f' ≫ g') := by
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  obtain ⟨r⟩ := r
  obtain rfl : p = p'.point := congrArg HoArrow.src hf
  obtain rfl : q = q'.point := congrArg HoArrow.src hg
  obtain rfl : r = r'.point := congrArg HoArrow.tgt hg
  exact congrArg HoPoint.arrow (congrArg₂ (· ≫ ·) (HoPoint.arrow_injective hf)
    (HoPoint.arrow_injective hg))

/-- Identifications after a morphism do not change its arrow. -/
theorem arrow_comp_eqToHom (f : p ⟶ q) (e : q = r) :
    HoPoint.arrow (f ≫ eqToHom e) = HoPoint.arrow f := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

end Arrows

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}

/-- The arrow of a bracket is determined by the simplex and the arrows of the two sides. -/
theorem arrow_bracket_congr {a b c a' b' c' : MarkedBicat h} {f : MarkedArr h a b}
    {g : MarkedArr h b c} {f' : MarkedArr h a' b'} {g' : MarkedArr h b' c'} {N : ℕ}
    {ω ω' : levelPoint W N} {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k)
    {α : h.isPinned.Cell (edgeOf W ω i j) f.edge} {β : h.isPinned.Cell (edgeOf W ω j k) g.edge}
    {α' : h.isPinned.Cell (edgeOf W ω' i j) f'.edge}
    {β' : h.isPinned.Cell (edgeOf W ω' j k) g'.edge} (ha : a = a') (hb : b = b') (hc : c = c')
    (hω : ω = ω') (hα : HoPoint.arrow α = HoPoint.arrow α')
    (hβ : HoPoint.arrow β = HoPoint.arrow β') :
    HoPoint.arrow (bracket hij hjk α β) = HoPoint.arrow (bracket hij hjk α' β') := by
  subst ha hb hc hω
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  obtain rfl : f = f'.edge := congrArg HoArrow.tgt hα
  obtain rfl : g = g'.edge := congrArg HoArrow.tgt hβ
  exact congrArg HoPoint.arrow (congrArg₂ (bracket hij hjk) (HoPoint.arrow_injective hα)
    (HoPoint.arrow_injective hβ))

section Diagram

variable {O : Type u} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{u, u}}

/-- The comparison of composites in a 2-simplex over two morphisms. -/
theorem exists_comp_eq_bracket (R : DiagramReading P h) (hP : IsSegalDiagram P) {a b c : O}
    {V : level P (triple a b c)} {x : level P (pair a b)} {y : level P (pair b c)}
    (ix : x ≅ (pr P (edge₀₁ a b c)).obj V) (iy : y ≅ (pr P (edge₁₂ a b c)).obj V) :
    ∃ (w : h.isPinned.Cell ((R.hom a c).obj ((hP.compFunctor a b c).obj (x, y))).edge
        (edgeOf W ((R.real (triple a b c)).obj V).point 0 2))
      (α : h.isPinned.Cell (edgeOf W ((R.real (triple a b c)).obj V).point 0 1)
        ((R.hom a b).obj x).edge)
      (β : h.isPinned.Cell (edgeOf W ((R.real (triple a b c)).obj V).point 1 2)
        ((R.hom b c).obj y).edge),
      HoPoint.arrow w = HoPoint.arrow (asCell ((R.hom a c).map
        (hP.fold (DiagramMap.selfTriangle a b c) ix.hom iy.hom))) ∧
      HoPoint.arrow α = HoPoint.arrow (asCell ((R.hom a b).map ix.inv)) ∧
      HoPoint.arrow β = HoPoint.arrow (asCell ((R.hom b c).map iy.inv)) ∧
      asCell (R.comp hP x y).hom = w ≫ bracket (i := (0 : Fin 3)) (j := (1 : Fin 3))
        (k := (2 : Fin 3)) (of_decide_eq_true rfl) (of_decide_eq_true rfl) α β := by
  have hi : horCell (asCell ((R.hom a b).map ix.hom)) (asCell ((R.hom b c).map iy.hom)) ≫
      horCell (asCell ((R.hom a b).map ix.inv)) (asCell ((R.hom b c).map iy.inv)) = 𝟙 _ := by
    rw [horCell_comp, ← asCell_comp, ← asCell_comp, Iso.map_hom_inv_id, Iso.map_hom_inv_id,
      asCell_id, asCell_id, horCell_id]
  have k := congrArg (· ≫ horCell (asCell ((R.hom a b).map ix.inv))
    (asCell ((R.hom b c).map iy.inv))) (R.comp_fold hP (DiagramMap.selfTriangle a b c) ix.hom iy.hom
      (of_decide_eq_true (p := (0 : Fin 3) ≤ 1) rfl) (of_decide_eq_true (p := (1 : Fin 3) ≤ 2) rfl))
  rw [Category.assoc, hi, Category.comp_id, Category.assoc, Category.assoc] at k
  have he : inv (R.edgeSide (edge₀₂ a b c) V) = eqToHom _ := inv_eqToHom _
  rw [he] at k
  have k₁ := k.trans (congrArg (fun v => asCell _ ≫ eqToHom _ ≫ v) (bracket_horCell _ _ _ _))
  rw [← Category.assoc] at k₁
  refine ⟨_, _, _, ?_, ?_, ?_, k₁⟩
  · exact arrow_comp_eqToHom _ _
  · exact (congrArg HoPoint.arrow (Category.assoc _ _ _)).trans
      ((arrow_eqToHom_comp_cell (hW := h.isPinned) _ _).trans
        (arrow_eqToHom_comp_cell (hW := h.isPinned) _ _))
  · exact (congrArg HoPoint.arrow (Category.assoc _ _ _)).trans
      ((arrow_eqToHom_comp_cell (hW := h.isPinned) _ _).trans
        (arrow_eqToHom_comp_cell (hW := h.isPinned) _ _))

variable {O' : Type u} {Q : (LabelledSimplex O')ᵒᵖ ⥤ Cat.{u, u}} {r : O → O'}
  {θ : DiagramMap P Q r} {W' : SimplicialObject (SimplicialObject SSet.{u})} {S' : Type u}
  {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h' : IsMarked σ'} {F : MarkMap h h'}
  {R : DiagramReading P h} {R' : DiagramReading Q h'}

/-- The comparisons of composites of a map of diagrams and of a map of marked spaces agree. -/
theorem arrow_compIso_comp (hm : ∀ a, R'.mark (r a) = F.obj (R.mark a))
    (hr : ∀ {N : ℕ} {x : Fin (N + 1) → O} {y : Fin (N + 1) → O'} (e : ∀ i, r (x i) = y i),
      θ.app e ⋙ R'.real ⟨N, y⟩ = R.real ⟨N, x⟩ ⋙ HoPoint.map (F.space.app (op ⦋N⦌)))
    (hP : IsSegalDiagram P) (hQ : IsSegalDiagram Q) {a b c : O} (x : level P (pair a b))
    (y : level P (pair b c)) :
    HoPoint.arrow (asCell ((R'.hom (r a) (r c)).map (θ.compIso hP hQ x y).inv) ≫
        asCell (R'.comp hQ ((θ.edge a b).obj x) ((θ.edge b c).obj y)).hom) =
      HoPoint.arrow (F.cell (asCell (R.comp hP x y).hom) ≫
        F.compCell ((R.hom a b).obj x) ((R.hom b c).obj y)) := by
  obtain ⟨V, jx, jy, j, hj, hV⟩ := θ.exists_compIso_fold hP hQ x y
  obtain ⟨w, α, β, hw, hα, hβ, k⟩ := exists_comp_eq_bracket R hP jx jy
  let jx' := (θ.edge a b).mapIso jx ≪≫
    (θ.commIso (DiagramMap.image_pair r a b) (DiagramMap.image_triple r a b c) _ (edge₀₁ _ _ _)
      rfl).app V
  let jy' := (θ.edge b c).mapIso jy ≪≫
    (θ.commIso (DiagramMap.image_pair r b c) (DiagramMap.image_triple r a b c) _ (edge₁₂ _ _ _)
      rfl).app V
  obtain ⟨w', α', β', hw', hα', hβ', k'⟩ := exists_comp_eq_bracket R' hQ jx' jy'
  have hj' : (θ.compIso hP hQ x y).inv ≫
      hQ.fold (DiagramMap.selfTriangle (r a) (r b) (r c)) jx'.hom jy'.hom = _ :=
    (Iso.inv_comp_eq _).2 hV.symm
  have hF : F.cell (asCell (R.comp hP x y).hom) ≫
      F.compCell ((R.hom a b).obj x) ((R.hom b c).obj y) =
      h.isPinned.mapCell h'.isPinned F.space rfl (IsPinned.mapPoint_edgeOf F.space _ 0 2) w ≫
        bracket (i := (0 : Fin 3)) (j := (1 : Fin 3)) (k := (2 : Fin 3)) (of_decide_eq_true rfl)
          (of_decide_eq_true rfl) (F.toArr α) (F.toArr β) := by
    rw [k, ← F.toArr_bracket, ← Category.assoc]
    exact congrArg (· ≫ _) (h.isPinned.mapCell_comp h'.isPinned F.space w _)
  have hR : ∀ {p q : O} {z z' : level P (pair p q)} (u : z ⟶ z'),
      HoPoint.arrow (asCell ((R'.hom (r p) (r q)).map ((θ.edge p q).map u))) =
        (HoPoint.arrow (asCell ((R.hom p q).map u))).map (F.space.app (op ⦋1⦌)) :=
    fun {p q _ _} u => congrArg (fun K => HoPoint.arrow (K.map u))
      (hr (DiagramMap.image_pair r p q))
  have hE : ∀ {p q : O'} {z z' z'' : level Q (pair p q)} (u : z ⟶ z') (e : z' = z''),
      HoPoint.arrow (asCell ((R'.hom p q).map (u ≫ eqToHom e))) =
        HoPoint.arrow (asCell ((R'.hom p q).map u)) := by
    rintro p q z z' _ u rfl
    rw [eqToHom_refl, Category.comp_id]
  have hE' : ∀ {p q : O'} {z z' z'' : level Q (pair p q)} (e : z = z') (u : z' ⟶ z''),
      HoPoint.arrow (asCell ((R'.hom p q).map (eqToHom e ≫ u))) =
        HoPoint.arrow (asCell ((R'.hom p q).map u)) := by
    rintro p q z _ z'' rfl u
    rw [eqToHom_refl, Category.id_comp]
  rw [k', hF, ← Category.assoc]
  refine arrow_comp_congr ?_ (arrow_bracket_congr _ _ (hm a) (hm b) (hm c)
    (congrArg (fun K => (K.obj V).point) (hr (DiagramMap.image_triple r a b c))) ?_ ?_)
  · refine (arrow_comp_congr rfl hw').trans ?_
    refine Eq.trans ?_ (IsPinned.arrow_mapCell _ _ _ _).symm
    rw [← asCell_comp, ← Functor.map_comp, hj', hw, hj, ← hR]
    exact (congrArg
      (fun v => HoPoint.arrow (asCell ((R'.hom _ _).map ((θ.edge a c).map j.hom ≫ v))))
      (eqToHom_app (θ.2 (DiagramMap.image_pair r a c) (DiagramMap.image_triple r a b c) _ _ rfl)
        V)).trans (hE _ _)
  · refine hα'.trans (Eq.trans ?_ (IsPinned.arrow_mapCell _ _ _ _).symm)
    rw [hα, ← hR]
    exact (congrArg
      (fun v => HoPoint.arrow (asCell ((R'.hom _ _).map (v ≫ (θ.edge a b).map jx.inv))))
      (eqToHom_app (θ.2 (DiagramMap.image_pair r a b) (DiagramMap.image_triple r a b c) _ _
        rfl).symm V)).trans (hE' _ _)
  · refine hβ'.trans (Eq.trans ?_ (IsPinned.arrow_mapCell _ _ _ _).symm)
    rw [hβ, ← hR]
    exact (congrArg
      (fun v => HoPoint.arrow (asCell ((R'.hom _ _).map (v ≫ (θ.edge b c).map jy.inv))))
      (eqToHom_app (θ.2 (DiagramMap.image_pair r b c) (DiagramMap.image_triple r a b c) _ _
        rfl).symm V)).trans (hE' _ _)

/-- The comparison of units, on arrows. -/
theorem arrow_unitIso {a : MarkedBicat h} {e : MarkedArr h a a} {p : levelPoint W 0}
    (hp : levelMap (SimplexCategory.σ (0 : Fin 1)) p = e.edge) (hm : markOf σ p = a.mark)
    (hi : markAt σ p (0 : Fin 1) = a.mark) :
    HoPoint.arrow (unitIso hp hm).hom = HoPoint.arrow (unitCell p (0 : Fin 1) hi) := by
  have hx : levelMap (SimplexCategory.σ (0 : Fin 1)) p = edgeOf W p (0 : Fin 1) 0 := by
    refine congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => levelMap θ p) ?_
    ext q
    fin_cases q <;> rfl
  rw [← degenerate_comp_unitIso (hp := hp) (hm := hm) hx (𝟙 _) hi]
  have k := face_eqToHom h.isPinned _ hx hp rfl
  rw [eqToHom_refl] at k
  exact ((congrArg (fun v => HoPoint.arrow (v ≫ _)) k).trans
    (arrow_eqToHom_comp_cell (hW := h.isPinned) _ _)).symm

/-- The comparisons of units of a map of diagrams and of a map of marked spaces agree. -/
theorem arrow_unit (hm : ∀ a, R'.mark (r a) = F.obj (R.mark a))
    (hr : ∀ {N : ℕ} {x : Fin (N + 1) → O} {y : Fin (N + 1) → O'} (e : ∀ i, r (x i) = y i),
      θ.app e ⋙ R'.real ⟨N, y⟩ = R.real ⟨N, x⟩ ⋙ HoPoint.map (F.space.app (op ⦋N⦌)))
    {base : ∀ a : O, level P (point a)} {base' : ∀ a : O', level Q (point a)} (a : O)
    (hb : (θ.vertex a).obj (base a) = base' (r a)) :
    HoPoint.arrow (asCell (R'.unit base' (r a)).hom) =
      HoPoint.arrow (F.cell (asCell (R.unit base a).hom) ≫ F.idCell (R.mark a)) := by
  have hi : markAt σ ((R.real (point a)).obj (base a)).point (0 : Fin 1) = (R.mark a).mark :=
    R.marks (point a) (base a) (0 : Fin 1)
  have hp : ((R'.real (point (r a))).obj (base' (r a))).point =
      mapPoint F.space ((R.real (point a)).obj (base a)).point :=
    (congrArg (fun v => ((R'.real (point (r a))).obj v).point) hb.symm).trans
      (congrArg (fun K => (K.obj (base a)).point) (hr (DiagramMap.image_point r a)))
  have hc : ∀ {a a' : MarkedBicat h'} {ω ω' : levelPoint W' 0} (_ : a = a') (_ : ω = ω')
      (hi : markAt σ' ω (0 : Fin 1) = a.mark) (hi' : markAt σ' ω' (0 : Fin 1) = a'.mark),
      HoPoint.arrow (unitCell ω (0 : Fin 1) hi) = HoPoint.arrow (unitCell ω' (0 : Fin 1) hi') := by
    rintro a _ ω _ rfl rfl _ _
    rfl
  refine (arrow_unitIso _ (R'.markOf_real_base base' (r a))
    (R'.marks (point (r a)) (base' (r a)) (0 : Fin 1))).trans
    ((hc (hm a) hp _ (F.markAt_mapPoint hi)).trans ?_)
  rw [← F.toArr_unitCell hi]
  refine (arrow_comp_congr ?_ rfl).symm
  refine (IsPinned.arrow_mapCell _ _ _ _).trans (Eq.trans ?_ (IsPinned.arrow_mapCell _ _ _ _).symm)
  exact congrArg (HoArrow.map _) (arrow_unitIso _ (R.markOf_real_base base a) hi)

end Diagram

/-- Functors to edges between equal marks are equal if they agree on edges and arrows. -/
theorem functor_heq {C : Type*} [Category C] {a b a' b' : MarkedBicat h} {K : C ⥤ (a ⟶ b)}
    {K' : C ⥤ (a' ⟶ b')} (ha : a = a') (hb : b = b')
    (hobj : ∀ x, MarkedArr.edge (K.obj x) = MarkedArr.edge (K'.obj x))
    (hmap : ∀ {x y : C} (f : x ⟶ y),
      HoPoint.arrow (asCell (K.map f)) = HoPoint.arrow (asCell (K'.map f))) : K ≍ K' := by
  subst ha hb
  have hK : ∀ x, K.obj x = K'.obj x := fun x => by
    have e := hobj x
    generalize K.obj x = f at e
    generalize K'.obj x = f' at e
    obtain ⟨f, _, _⟩ := f
    obtain ⟨f', _, _⟩ := f'
    obtain rfl : f = f' := e
    rfl
  have key : ∀ {f f' g g' : a ⟶ b} (s : f ⟶ g) (t : f' ⟶ g'), f = f' → g = g' →
      HoPoint.arrow (asCell s) = HoPoint.arrow (asCell t) → s ≍ t := by
    rintro f _ g _ s t rfl rfl e
    exact heq_of_eq (HoPoint.arrow_injective e)
  exact heq_of_eq (Functor.hext hK fun x y f => key _ _ (hK x) (hK y) (hmap f))

/-- Isomorphisms of edges between equal marks are equal if their arrows are. -/
theorem iso_heq {a b a' b' : MarkedBicat h} {f g : a ⟶ b} {f' g' : a' ⟶ b'} {e : f ≅ g}
    {e' : f' ≅ g'} (ha : a = a') (hb : b = b')
    (he : HoPoint.arrow (asCell e.hom) = HoPoint.arrow (asCell e'.hom)) : e ≍ e' := by
  subst ha hb
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  obtain ⟨f', _, _⟩ := f'
  obtain ⟨g', _, _⟩ := g'
  obtain rfl : f = f' := congrArg HoArrow.src he
  obtain rfl : g = g' := congrArg HoArrow.tgt he
  exact heq_of_eq (Iso.ext (HoPoint.arrow_injective he))

/-- Identifications before an isomorphism do not change its arrow. -/
theorem arrow_map₂Iso_eqToIso {B : Type*} [Bicategory B] (G : Pseudofunctor B (MarkedBicat h))
    {a b : B} {f f' : a ⟶ b} (e : f = f') {g : G.obj a ⟶ G.obj b} (i : G.map f' ≅ g) :
    HoPoint.arrow (asCell (G.map₂Iso (eqToIso e) ≪≫ i).hom) = HoPoint.arrow (asCell i.hom) := by
  subst e
  exact congrArg (fun v => HoPoint.arrow (asCell v)) ((congrArg (· ≫ i.hom) (G.map₂_id _)).trans
    (Category.id_comp i.hom))

section Pseudofunctor

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
  {hY : IsNFoldSegal Y}

/-- The comparison of the homotopy 2-category with the bicategory of a marked space in which its
simplices are read. -/
noncomputable def readingComparison (R : DiagramReading (simplexDiagram hX).toFunctor h) :
    MarkedComparison (HomotopyBicategory X hX) h where
  obj a := R.mark a.obj
  hom a b := R.hom a.obj b.obj
  unit a := R.unit (basePoint hX) a.obj
  comp f g := R.comp (isSegalDiagram_simplexDiagram hX) f g
  comp_left f _ _ ψ := R.comp_left (isSegalDiagram_simplexDiagram hX) f ψ
  comp_right φ g := R.comp_right (isSegalDiagram_simplexDiagram hX) φ g
  associator f g k := by
    obtain ⟨ω, A, B, C, θ, h, h₁, h₂⟩ :=
      R.exists_bracket_assocIso (isSegalDiagram_simplexDiagram hX) f g k
    exact ⟨3, ω, 0, 1, 2, 3, by decide, by decide, by decide, A, B, C, θ, h, h₁, h₂⟩
  leftUnitor f := R.exists_bracket_leftIso (isSegalDiagram_simplexDiagram hX) (basePoint hX) f
  rightUnitor f := R.exists_bracket_rightIso (isSegalDiagram_simplexDiagram hX) (basePoint hX) f

variable {W' : SimplicialObject (SimplicialObject SSet.{u})} {S' : Type u}
  {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h' : IsMarked σ'}

/-- **The comparison is natural.** If the map `F` of marked spaces follows the map `φ` of n-fold
Segal spaces on the simplices that are read, then the pseudofunctor of `φ` between the homotopy
2-categories is that of `F` between the edges. -/
theorem homotopyBicategoryMap_comp_readingComparison (φ : X ⟶ Y) (F : MarkMap h h')
    (R : DiagramReading (simplexDiagram hX).toFunctor h)
    (R' : DiagramReading (simplexDiagram hY).toFunctor h')
    (hm : ∀ a, R'.mark (objMap φ a) = F.obj (R.mark a))
    (hr : ∀ {N : ℕ} {x : Fin (N + 1) → X.Obj} {y : Fin (N + 1) → Y.Obj}
      (e : ∀ i, objMap φ (x i) = y i), (simplexDiagramMap φ hX hY).app e ⋙ R'.real ⟨N, y⟩ =
        R.real ⟨N, x⟩ ⋙ HoPoint.map (F.space.app (op ⦋N⦌))) :
    (homotopyBicategoryMap φ).comp (readingComparison R').pseudofunctor =
      (readingComparison R).pseudofunctor.comp F.pseudofunctor := by
  refine pseudofunctor_ext_mapFunctor (funext fun a => hm a.obj) (fun a b => ?_) (fun a => ?_)
    fun {a b c} f g => ?_
  · refine functor_heq (hm a.obj) (hm b.obj) (fun f => ?_) fun {f f'} η => ?_
    · exact congrArg (fun K => (K.obj f).point) (hr (DiagramMap.image_pair _ a.obj b.obj))
    · exact congrArg (fun K => HoPoint.arrow (K.map η)) (hr (DiagramMap.image_pair _ a.obj b.obj))
  · refine iso_heq (hm a.obj) (hm a.obj) (Eq.trans ?_ (arrow_unit hm hr a.obj
      (simplexDiagramMap_basePoint φ hX hY a.obj)))
    obtain ⟨e, he⟩ := exists_mapId_homotopyBicategoryMap (hX := hX) (hY := hY) φ a
    have k : ((homotopyBicategoryMap (hY := hY) φ).comp (readingComparison R').pseudofunctor).mapId
        a = (readingComparison R').pseudofunctor.map₂Iso (eqToIso e) ≪≫
          (readingComparison R').unit ⟨objMap φ a.obj⟩ := by
      rw [← he]
      rfl
    rw [k]
    exact arrow_map₂Iso_eqToIso _ e _
  · refine iso_heq (hm a.obj) (hm c.obj) ?_
    exact arrow_compIso_comp hm hr (isSegalDiagram_simplexDiagram hX)
      (isSegalDiagram_simplexDiagram hY) f g

end Pseudofunctor

end Published2.Links.HigherCat
