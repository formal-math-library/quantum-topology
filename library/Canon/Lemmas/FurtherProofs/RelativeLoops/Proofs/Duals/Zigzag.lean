import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Paste
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.GammaDiagramMap
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Steps
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PathClasses

/-!
# The zigzag of a staircase

The zigzag of a unit and a counit on the fold of a staircase is one of the tensor product: the unit
and the counit move two of the three labels each, and the cells between the remaining degenerate
edges are isomorphisms.

## Main results

* `FurtherProofs.RelativeLoops.exists_isIso_snake`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace FurtherProofs.RelativeLoops

open HigherCat HigherCat.Bridge HigherCat.SegalDiagram FusionFieldTheory.SegalSnake
open BraidedDualizability.FramedPointing (arrow_comp_congr)
open CobordismLow.DimensionTwo.DualPart (isIso_paste paste_self)

section Cells

variable {Y : SimplicialObject SSet.{u}} {hY : IsSegalSpace Y} {p q₀ q r p' q' r' : HoPoint hY}

/-- An identification of the source does not change the arrow. -/
theorem arrow_eqToHom_comp (e : q₀ = q) (g : q ⟶ r) :
    HoPoint.arrow (eqToHom e ≫ g) = HoPoint.arrow g := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

/-- An invertible morphism between equal objects, as an isomorphism with the same arrow. -/
theorem exists_iso_arrow_eq {c : p' ⟶ q'} (hc : IsIso c) (hp : p = p') (hq : q = q') :
    ∃ c' : p ≅ q, HoPoint.arrow c'.hom = HoPoint.arrow c := by
  subst hp hq
  exact ⟨asIso c, rfl⟩

/-- A composite with the arrows of an invertible composite is invertible. -/
theorem isIso_comp_of_arrow_eq {f : p ⟶ q₀} (e : q₀ = q) {g : q ⟶ r} {f' : p' ⟶ q'}
    {g' : q' ⟶ r'} (hf : HoPoint.arrow f = HoPoint.arrow f')
    (hg : HoPoint.arrow g = HoPoint.arrow g') (h : IsIso (f' ≫ g')) :
    IsIso (f ≫ eqToHom e ≫ g) := by
  rw [HoPoint.isIso_iff, arrow_comp_congr hf ((arrow_eqToHom_comp e g).trans hg),
    ← HoPoint.isIso_iff]
  exact h

variable {V : SimplicialObject (SimplicialObject SSet.{u})} {hV : IsPinned V} {N : ℕ}
  {ω ω' : levelPoint V N} {i j k i' j' k' : Fin (N + 1)} {hij : i ≤ j} {hjk : j ≤ k}
  {hij' : i' ≤ j'} {hjk' : j' ≤ k'}

/-- The arrow of a horizontal composite depends only on the arrows. -/
theorem arrow_hcomp_congr (e : ω = ω') {α : hV.Cell (edgeOf V ω i j) (edgeOf V ω i' j')}
    {β : hV.Cell (edgeOf V ω j k) (edgeOf V ω j' k')}
    {α' : hV.Cell (edgeOf V ω' i j) (edgeOf V ω' i' j')}
    {β' : hV.Cell (edgeOf V ω' j k) (edgeOf V ω' j' k')}
    (hα : HoPoint.arrow α = HoPoint.arrow α') (hβ : HoPoint.arrow β = HoPoint.arrow β') :
    HoPoint.arrow (hV.hcomp hij hjk hij' hjk' α β) =
      HoPoint.arrow (hV.hcomp hij hjk hij' hjk' α' β') := by
  subst e
  rw [HoPoint.arrow_injective hα, HoPoint.arrow_injective hβ]

/-- Horizontal composites of invertible cells are invertible. -/
theorem isIso_hcomp (α : hV.Cell (edgeOf V ω i j) (edgeOf V ω i' j'))
    (β : hV.Cell (edgeOf V ω j k) (edgeOf V ω j' k')) [IsIso α] [IsIso β] :
    IsIso (hV.hcomp hij hjk hij' hjk' α β) :=
  paste_self hV hij hjk hij' hjk' α β ▸ isIso_paste hV

/-- A cell beside an identity, moved past an isomorphism of the last edge. -/
theorem hcomp_eq_of_iso {ω : levelPoint V 3} (e : hV.Cell (edgeOf V ω 0 2) (edgeOf V ω 2 2))
    (ν : (⟨edgeOf V ω 2 3⟩ : HoPoint (hV.segal 1)) ≅ ⟨edgeOf V ω 2 2⟩) :
    hV.hcomp (ω := ω) (i := 0) (j := 2) (k := 3) (i' := 2) (j' := 2) (k' := 3) (by decide)
        (by decide) (by decide) (by decide) e (𝟙 _) =
      hV.hcomp (ω := ω) (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 2) (k' := 2) (by decide)
        (by decide) (by decide) (by decide) (𝟙 _) ν.hom ≫ e ≫ ν.inv := by
  conv_rhs =>
    rw [← hV.hcomp_id_right (i := 0) (k := 2) (i' := 2) (by decide) (by decide) e,
      ← hV.hcomp_id_left (i := 2) (k := 2) (k' := 3) (by decide) (by decide) ν.inv, hV.hcomp_comp,
      hV.hcomp_comp]
  simp

end Cells

variable {W : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  (hW : ∀ m, IsPinned (W.obj m))

/-- The image of a horizontal composite is the horizontal composite of the images. -/
theorem arrow_gammaPr_map {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m') {l : ℕ}
    {ω : levelPoint (W.obj m) l} {i j k i' j' k' : Fin (l + 1)} {hij : i ≤ j} {hjk : j ≤ k}
    {hij' : i' ≤ j'} {hjk' : j' ≤ k'} {α : (hW m).Cell (edgeOf _ ω i j) (edgeOf _ ω i' j')}
    {β : (hW m).Cell (edgeOf _ ω j k) (edgeOf _ ω j' k')} {p q : gammaLevel (simplexDiagram hW 1) m}
    {φ : p ⟶ q} (hφ : HoPoint.arrow φ = HoPoint.arrow ((hW m).hcomp hij hjk hij' hjk' α β)) :
    HoPoint.arrow ((gammaPr (simplexDiagram hW 1) g).map φ) =
      HoPoint.arrow ((hW m').hcomp hij hjk hij' hjk' ((hW m).mapEdge (hW m') (W.map g) α)
        ((hW m).mapEdge (hW m') (W.map g) β)) := by
  rw [← (hW m).mapCell_hcomp (hW m') (W.map g), IsPinned.arrow_mapEdge, ← hφ]
  rfl

variable (hP : ∀ l, SegalDiagram (simplexDiagram hW l))
  {f y : levelPoint (W.obj (1 : ℕ)) 1} {Z : levelPoint (W.obj (3 : ℕ)) 3}
  (hZ : IsStaircase hW Z ![f, y, f])
  {η : (hW (1 : ℕ)).Cell (edgeOf _ (mapPoint (W.map foldThree) Z) 1 1)
    (edgeOf _ (mapPoint (W.map foldThree) Z) 1 3)}
  {ε : (hW (1 : ℕ)).Cell (edgeOf _ (mapPoint (W.map foldThree) Z) 0 2)
    (edgeOf _ (mapPoint (W.map foldThree) Z) 2 2)} (h : IsSnake (hW (1 : ℕ)) η ε)
  {ε' : (hW (2 : ℕ)).Cell (edgeOf _ (mapPoint (W.map foldHeadMap) Z) 0 2)
    (edgeOf _ (mapPoint (W.map foldHeadMap) Z) 2 2)}
  (hε : HoPoint.arrow ((hW (2 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map gammaFold) ε') =
    HoPoint.arrow ε)
  (iε : IsIso ((hW (2 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 2 1)) ε'))
  {F Y : gammaLevel (simplexDiagram hW 1) 1}
  (a : F ≅ (gammaPr (simplexDiagram hW 1) (SegalGamma.segalMorphism 2 0)).obj (headEdge hW Z))
  (b : Y ≅ (gammaPr (simplexDiagram hW 1) (SegalGamma.segalMorphism 2 1)).obj (headEdge hW Z))
  (υ : (hP 1).unitObj ≅ headVertex hW Z)
  (ε₀ : (gammaPr (simplexDiagram hW 1) gammaFold).obj (headEdge hW Z) ⟶ headVertex hW Z)
  (h₀ : HoPoint.arrow ε₀ = HoPoint.arrow
    ((hW (2 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 2 0)) ε'))
  (hy : HasInverseEnds hW (hP 0) f y)
  {η' : (hW (2 : ℕ)).Cell (edgeOf _ (mapPoint (W.map foldLastMap) Z) 1 1)
    (edgeOf _ (mapPoint (W.map foldLastMap) Z) 1 3)}
  (hη : HoPoint.arrow ((hW (2 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map gammaFold) η') =
    HoPoint.arrow η)
  (iη : IsIso ((hW (2 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 2 0)) η'))

include hZ hy in
/-- The last two components of a staircase fold to the unit before the second step. -/
theorem nonempty_iso_unit :
    Nonempty ((gammaPr (simplexDiagram hW 1) (SegalGamma.segalMorphism 2 1)).obj
      ⟨edgeOf _ (mapPoint (W.map foldLastMap) Z) 0 1⟩ ≅ (hP 1).unitObj) := by
  have hs : ∀ e : levelPoint (W.obj (1 : ℕ)) 1,
      (levelFunctor (simplexMap hW (SimplexCategory.σ 0)) 1).obj ⟨startOf e⟩ =
        (⟨edgeOf _ e 0 0⟩ : gammaLevel (simplexDiagram hW 1) 1) := fun e => by
    refine congrArg HoPoint.mk (IsPinned.levelMap_levelMap ?_ e)
    decide
  obtain ⟨c₁⟩ := hZ.nonempty_iso 1 (j := 0) (k := 1) (by decide)
  obtain ⟨c₂⟩ := hZ.nonempty_iso 2 (j := 0) (k := 1) (by decide)
  obtain ⟨c⟩ := hy.1
  rw [gammaPr_obj_edgeOf hW (g'' := SegalGamma.ofFun ![0, 1, 1]) (SegalGamma.hom_ext (by decide))]
  refine ⟨((hP 1).foldIso split₂₃ c₁.symm c₂.symm).symm ≪≫ ?_⟩
  change (hP 1).tensorFunctor.obj (⟨edgeOf _ y 0 0⟩, ⟨edgeOf _ f 0 0⟩) ≅ _
  rw [← hs y, ← hs f]
  exact tensorMapIso _ (hP 0) (hP 1) _ _ ≪≫
    (levelFunctor _ 1).mapIso ((hP 0).braidIso _ _ ≪≫ c) ≪≫ (unitMapIso _ (hP 0) (hP 1)).symm

include hZ hy h hε iε hη iη h₀ in
/-- **The zigzag of the fold of a staircase is one of its long edge.** -/
theorem exists_isIso_snake :
    letI := (hP 1).monoidalCategory
    ∃ c : 𝟙_ (gammaLevel (simplexDiagram hW 1) 1) ⟶ Y ⊗ F,
      IsIso (F ◁ c ≫ (α_ F Y F).inv ≫ ((hP 1).fold split₂ a.hom b.hom ≫ ε₀ ≫ υ.inv) ▷ F) := by
  let P := simplexDiagram hW 1
  let H := mapPoint (W.map foldHeadMap) Z
  let L := mapPoint (W.map foldLastMap) Z
  let V := mapPoint (W.map headPairMap) Z
  let T : gammaLevel P 3 := ⟨edgeOf _ Z 0 3⟩
  -- the unit and the counit beside the identities of the remaining edges
  obtain ⟨φ, hφ⟩ := HoPoint.exists_arrow_eq (HoPoint.arrow ((hW (2 : ℕ)).hcomp (ω := L) (i := 0)
    (j := 1) (k := 1) (i' := 0) (j' := 1) (k' := 3) (by decide) (by decide) (by decide)
      (by decide) (𝟙 _) η')) (p := (⟨edgeOf _ L 0 1⟩ : gammaLevel P 2))
        (q := (gammaPr P foldLastMap).obj T) rfl (IsPinned.mapPoint_edgeOf _ Z 0 3).symm
  obtain ⟨ψ, hψ⟩ := HoPoint.exists_arrow_eq (HoPoint.arrow ((hW (2 : ℕ)).hcomp (ω := H) (i := 0)
    (j := 2) (k := 3) (i' := 2) (j' := 2) (k' := 3) (by decide) (by decide) (by decide)
      (by decide) ε' (𝟙 _))) (p := (gammaPr P foldHeadMap).obj T)
        (q := (⟨edgeOf _ H 2 3⟩ : gammaLevel P 2)) (IsPinned.mapPoint_edgeOf _ Z 0 3).symm rfl
  -- the first two labels do not move in the last step
  have p₀ : headPairMap ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 3 0 :=
    SegalGamma.hom_ext (by decide)
  have p₁ : headPairMap ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 3 1 :=
    SegalGamma.hom_ext (by decide)
  obtain ⟨ν⟩ : Nonempty ((⟨edgeOf _ V 2 3⟩ : gammaLevel P 2) ≅ ⟨edgeOf _ V 2 2⟩) := by
    refine nonempty_iso_of_components (hP 1) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [gammaPr_obj_edgeOf hW p₀, gammaPr_obj_edgeOf hW p₀]
      exact hZ.nonempty_iso_of_eq 0 (by decide) (by decide) rfl rfl
    · rw [gammaPr_obj_edgeOf hW p₁, gammaPr_obj_edgeOf hW p₁]
      exact hZ.nonempty_iso_of_eq 1 (by decide) (by decide) rfl rfl
  obtain ⟨r, hr⟩ := exists_iso_arrow_eq (p := (gammaPr P headPairMap).obj T) (q := headEdge hW Z)
    (isIso_hcomp (hV := hW (2 : ℕ)) (ω := V) (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 2)
      (k' := 2) (hij := by decide) (hjk := by decide) (hij' := by decide) (hjk' := by decide)
        (𝟙 _) ν.hom) (congrArg HoPoint.mk (IsPinned.mapPoint_edgeOf _ Z 0 3)) rfl
  obtain ⟨k⟩ : Nonempty ((gammaPr P (SegalGamma.segalMorphism 3 2)).obj T ≅
      (gammaPr P (SegalGamma.segalMorphism 2 0)).obj (headEdge hW Z)) := by
    obtain ⟨c⟩ := hZ.nonempty_iso 2 (j := 0) (k := 3) (by decide)
    obtain ⟨c'⟩ := hZ.nonempty_iso 0 (j := 0) (k := 2) (by decide)
    rw [gammaPr_obj_edgeOf hW p₀]
    exact ⟨c ≪≫ c'.symm⟩
  obtain ⟨u⟩ := nonempty_iso_unit hW hP hZ hy
  -- the fold of the first two labels
  let H₀ := mapPoint (W.map (SegalGamma.segalMorphism 2 0)) H
  have hV : mapPoint (W.map gammaFold) V = H₀ :=
    (mapPoint_mapPoint (c := SegalGamma.ofFun ![1, 1, 0]) (SegalGamma.hom_ext (by decide))
      Z).trans (mapPoint_mapPoint (SegalGamma.hom_ext (by decide)) Z).symm
  obtain ⟨ν₀, hν⟩ := exists_iso_arrow_eq (p := ⟨edgeOf _ H₀ 2 3⟩) (q := ⟨edgeOf _ H₀ 2 2⟩)
    ((hW (2 : ℕ)).isIso_mapCell (hW (1 : ℕ)) (W.map gammaFold)
      (hx := IsPinned.mapPoint_edgeOf _ V 2 3) (hy := IsPinned.mapPoint_edgeOf _ V 2 2) ν.hom)
        (by rw [hV]) (by rw [hV])
  obtain ⟨i, hi⟩ : ∃ i : headVertex hW Z ≅
      (gammaPr P (SegalGamma.segalMorphism 2 0)).obj ⟨edgeOf _ H 2 3⟩, HoPoint.arrow i.hom =
        HoPoint.arrow ν₀.inv :=
    exists_iso_arrow_eq (hY := (hW (1 : ℕ)).segal 1) ν₀.isIso_inv rfl
      (congrArg HoPoint.mk (IsPinned.mapPoint_edgeOf _ H 2 3))
  refine exists_isIso_snake_of_fold (hP 1) φ ψ r k (u ≪≫ υ) i υ ε₀ a b ?_ ?_ ?_ ?_
  · refine (HoPoint.isIso_iff _).2 ?_
    rw [arrow_gammaPr_map hW _ hφ, ← HoPoint.isIso_iff, IsPinned.mapEdge_id]
    exact isIso_hcomp _ _
  · refine (HoPoint.isIso_iff _).2 ?_
    rw [arrow_gammaPr_map hW _ hψ, ← HoPoint.isIso_iff, IsPinned.mapEdge_id]
    exact isIso_hcomp _ _
  · have hL : mapPoint (W.map gammaFold) L = mapPoint (W.map foldThree) Z :=
      mapPoint_mapPoint (SegalGamma.hom_ext (by decide)) Z
    have hH : mapPoint (W.map gammaFold) H = mapPoint (W.map foldThree) Z :=
      mapPoint_mapPoint (SegalGamma.hom_ext (by decide)) Z
    exact isIso_comp_of_arrow_eq (hY := (hW (1 : ℕ)).segal 1) _
      ((arrow_gammaPr_map hW gammaFold hφ).trans (arrow_hcomp_congr (α' := 𝟙 _) hL
        (by rw [IsPinned.mapEdge_id, hL]) hη))
      ((arrow_gammaPr_map hW gammaFold hψ).trans (arrow_hcomp_congr (β' := 𝟙 _) hH hε
        (by rw [IsPinned.mapEdge_id, hH]))) h.isIso
  · have e₁ := (arrow_gammaPr_map hW gammaFold hr).trans (arrow_hcomp_congr hV
      (by rw [IsPinned.mapEdge_id, hV]) hν.symm)
    have e₂ := arrow_gammaPr_map hW (SegalGamma.segalMorphism 2 0) hψ
    rw [IsPinned.mapEdge_id, hcomp_eq_of_iso _ ν₀] at e₂
    exact HoPoint.arrow_injective (hZ := (hW (1 : ℕ)).segal 1) (e₂.trans
      ((arrow_eqToHom_comp (hY := (hW (1 : ℕ)).segal 1) (foldHeadMap_fst (T := T)) _).trans
        (arrow_comp_congr e₁ (arrow_comp_congr h₀ hi))).symm)

end FurtherProofs.RelativeLoops
