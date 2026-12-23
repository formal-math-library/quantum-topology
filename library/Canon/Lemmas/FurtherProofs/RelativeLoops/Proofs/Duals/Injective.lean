/-
Endomorphisms of a dual are determined by their composites with the pairing.
-/
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Components
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Invertible

/-!
# Endomorphisms of the dual in a staircase

The counit of a staircase gives a pairing of its first two components.  Composites with this pairing
determine the endomorphisms of the second component, because composites with the counit determine
the cells on the second edge of the fold.

## Main statements

* `FurtherProofs.RelativeLoops.injective_whiskerLeft_comp`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace FurtherProofs.RelativeLoops

open HigherCat HigherCat.Bridge HigherCat.SegalDiagram FusionFieldTheory.SegalSnake

/-- A cell on the long side of a triangle which is degenerate on its first side comes from one on
the last side. -/
private theorem exists_hcomp_id_eq {V : SimplicialObject (SimplicialObject SSet.{u})}
    (hV : IsPinned V) {N : ℕ} {ω : levelPoint V N} {i j k : Fin (N + 1)} (hij : i ≤ j)
    (hjk : j ≤ k) {e : levelPoint V 1} (Θ : (⟨triangleOf V ω i j k⟩ : HoPoint (hV.segal 2)) ≅
      ⟨levelMap (SimplexCategory.σ (0 : Fin 2)) e⟩)
    (κ : hV.Cell (edgeOf V ω i k) (edgeOf V ω i k)) :
    ∃ γ : hV.Cell (edgeOf V ω j k) (edgeOf V ω j k),
      hV.hcomp hij hjk hij hjk (𝟙 _) γ = κ := by
  have he : levelMap (SimplexCategory.δ (1 : Fin 3)) (levelMap (SimplexCategory.σ (0 : Fin 2)) e) =
      e := by
    rw [IsPinned.levelMap_levelMap (ψ := 𝟙 _) (by decide)]
    simp [levelMap]
  have h₁ := IsPinned.levelMap_δ_one ω hij hjk
  let t := hV.face _ h₁ he Θ.hom
  let t' := hV.face _ he h₁ Θ.inv
  let s := hV.face (SimplexCategory.σ (0 : Fin 2)) rfl rfl (t' ≫ κ ≫ t)
  let w : hV.Cell (triangleOf V ω i j k) (triangleOf V ω i j k) := Θ.hom ≫ s ≫ Θ.inv
  refine ⟨hV.face _ (IsPinned.levelMap_δ_zero ω hij hjk) (IsPinned.levelMap_δ_zero ω hij hjk) w,
    (hV.hcomp_eq_face w ?_ rfl).trans ?_⟩
  · have hs : hV.face (SimplexCategory.δ (2 : Fin 3)) rfl rfl s = 𝟙 _ := by
      have hv := IsPinned.levelMap_levelMap (θ := SimplexCategory.σ (0 : Fin 2))
        (φ := SimplexCategory.δ (2 : Fin 3)) (ψ := SimplexCategory.σ (0 : Fin 1) ≫
          SimplexCategory.δ (1 : Fin 2)) (by decide) e
      rw [← IsPinned.levelMap_levelMap rfl] at hv
      refine (hV.face_face_eq _ _ (SimplexCategory.δ (1 : Fin 2)) (SimplexCategory.σ (0 : Fin 1))
        (by decide) rfl rfl rfl rfl rfl rfl hv.symm hv.symm _).trans ?_
      rw [hV.cell_zero_eq (hV.face _ _ _ _) (𝟙 _), hV.face_id]
    rw [hV.face_comp _ _ rfl, hV.face_comp _ rfl rfl, hs, Category.id_comp, ← hV.face_comp,
      Iso.hom_inv_id, hV.face_id]
  · have hs : hV.face _ he he s = t' ≫ κ ≫ t := by
      apply HoPoint.arrow_injective
      rw [hV.arrow_face, hV.arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp,
        show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by decide, op_id,
        CategoryTheory.Functor.map_id, HoPoint.map_id_arrow_eq]
    have ht : t ≫ t' = 𝟙 _ := by rw [← hV.face_comp, Iso.hom_inv_id, hV.face_id]
    rw [hV.face_comp _ _ he, hV.face_comp _ he he, hs]
    change t ≫ (t' ≫ κ ≫ t) ≫ t' = κ
    simp [reassoc_of% ht, ht]

/-- The arrow of a composite depends on the arrows of its factors only. -/
private theorem arrow_comp_congr {X : SimplicialObject SSet.{u}} {hX : IsSegalSpace X}
    {p q r p' q' r' : HoPoint hX} {g : p ⟶ q} {h : q ⟶ r} {g' : p' ⟶ q'} {h' : q' ⟶ r'}
    (eg : HoPoint.arrow g = HoPoint.arrow g') (eh : HoPoint.arrow h = HoPoint.arrow h') :
    HoPoint.arrow (g ≫ h) = HoPoint.arrow (g' ≫ h') := by
  obtain rfl : p = p' := congrArg (fun a => (⟨a.src⟩ : HoPoint hX)) eg
  obtain rfl : q = q' := congrArg (fun a => (⟨a.tgt⟩ : HoPoint hX)) eg
  obtain rfl : r = r' := congrArg (fun a => (⟨a.tgt⟩ : HoPoint hX)) eh
  rw [HoPoint.arrow_injective eg, HoPoint.arrow_injective eh]

variable {W : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  (hW : ∀ m, IsPinned (W.obj m))

/-- The arrow of the image of a cell under two maps of labels is that of its image under the
composite. -/
private theorem arrow_map_mapEdge {m k l : ℕ} {g : @Quiver.Hom SegalGamma _ m k}
    {h : @Quiver.Hom SegalGamma _ k l} {c : @Quiver.Hom SegalGamma _ m l} (e : g ≫ h = c) {N : ℕ}
    {ω : levelPoint (W.obj m) N} {i j i' j' : Fin (N + 1)}
    (F : (hW m).Cell (edgeOf _ ω i j) (edgeOf _ ω i' j')) :
    HoPoint.arrow ((gammaPr (simplexDiagram hW 1) h).map ((hW m).mapEdge (hW k) (W.map g) F)) =
      HoPoint.arrow ((hW m).mapEdge (hW l) (W.map c) F) := by
  subst e
  refine (congrArg (fun a => a.map ((W.map h).app (op ⦋1⦌)))
    ((hW m).arrow_mapEdge (hW k) (W.map g) F)).trans ?_
  rw [HoArrow.map_map, IsPinned.arrow_mapEdge, W.map_comp]
  rfl

/-- The image of a cell is an identity when its image under the composite is. -/
private theorem map_mapEdge_eq_id {m k l : ℕ} {g : @Quiver.Hom SegalGamma _ m k}
    {h : @Quiver.Hom SegalGamma _ k l} {c : @Quiver.Hom SegalGamma _ m l} (e : g ≫ h = c) {N : ℕ}
    {ω : levelPoint (W.obj m) N} {i j : Fin (N + 1)}
    {F : (hW m).Cell (edgeOf _ ω i j) (edgeOf _ ω i j)}
    (hF : (hW m).mapEdge (hW l) (W.map c) F = 𝟙 _) :
    (gammaPr (simplexDiagram hW 1) h).map ((hW m).mapEdge (hW k) (W.map g) F) = 𝟙 _ := by
  refine HoPoint.arrow_injective ((arrow_map_mapEdge hW e F).trans ?_)
  rw [hF]
  exact congrArg HoArrow.id (edgeOf_mapPoint e ω i j)

variable {hW} (hP : ∀ l, SegalDiagram (simplexDiagram hW l))
  {Z : levelPoint (W.obj (3 : ℕ)) 3} {x : Fin 3 → levelPoint (W.obj (1 : ℕ)) 1}

include hP in
/-- A cell on the long edge of the head with trivial first component comes from a cell over three
labels on the second edge. -/
private theorem exists_cell (hZ : IsStaircase hW Z x)
    (κ : (hW (1 : ℕ)).Cell (edgeOf _ (mapPoint (W.map (SegalGamma.segalMorphism 3 1)) Z) 0 2)
      (edgeOf _ (mapPoint (W.map (SegalGamma.segalMorphism 3 1)) Z) 0 2)) :
    ∃ G : (hW (3 : ℕ)).Cell (edgeOf _ Z 1 2) (edgeOf _ Z 1 2),
      (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 3 0)) G = 𝟙 _ ∧
      (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 3 2)) G = 𝟙 _ ∧
      (hW (1 : ℕ)).hcomp (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2) (by decide)
        (by decide) (by decide) (by decide) (𝟙 _) ((hW (3 : ℕ)).mapEdge (hW (1 : ℕ))
          (W.map (SegalGamma.segalMorphism 3 1)) G) = κ := by
  obtain ⟨Θ⟩ := hZ.nonempty_iso_image 1 (θ := SimplexCategory.mkOfLeComp 0 1 2 (by decide)
    (by decide)) (ψ := SimplexCategory.σ (0 : Fin 2)) (by decide) rfl
  obtain ⟨γ, hγ⟩ := exists_hcomp_id_eq (hW (1 : ℕ)) (i := 0) (j := 1) (k := 2) (by decide)
    (by decide) Θ κ
  have e (q : Fin 3) := IsPinned.mapPoint_edgeOf (W.map (SegalGamma.segalMorphism 3 q)) Z 1 2
  let p : gammaLevel (simplexDiagram hW 1) 3 := ⟨edgeOf _ Z 1 2⟩
  obtain ⟨γ', hγ'⟩ := HoPoint.exists_arrow_eq (HoPoint.arrow γ)
    (p := (gammaPr (simplexDiagram hW 1) (SegalGamma.segalMorphism 3 1)).obj p)
    (q := (gammaPr (simplexDiagram hW 1) (SegalGamma.segalMorphism 3 1)).obj p) (e 1).symm
    (e 1).symm
  obtain ⟨G, hG, -⟩ := (hP 1).existsUnique_map (W := p) (W' := p)
    (Fin.cons (𝟙 _) (Fin.cons γ' (Fin.cons (𝟙 _) fun i => i.elim0)))
  have hid (q : Fin 3) (h : (gammaPr (simplexDiagram hW 1) (SegalGamma.segalMorphism 3 q)).map G =
      𝟙 _) : (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 3 q)) G = 𝟙 _ := by
    refine HoPoint.arrow_injective (((hW (3 : ℕ)).arrow_mapEdge (hW (1 : ℕ)) _ G).trans
      ((congrArg HoPoint.arrow h).trans ?_))
    exact congrArg HoArrow.id (e q)
  refine ⟨G, hid 0 (hG 0), hid 2 (hG 2), ?_⟩
  rw [← hγ]
  congr 1
  exact HoPoint.arrow_injective (((hW (3 : ℕ)).arrow_mapEdge (hW (1 : ℕ)) _ G).trans
    ((congrArg HoPoint.arrow (hG 1)).trans hγ'))

include hP in
/-- A cell over three labels on the second edge of a staircase, with trivial outer components, is
determined by its fold. -/
private theorem mapEdge_eq_of_fold_eq
    (hinv : ∀ a : gammaLevel (simplexDiagram hW 0) 1, HasInverse (hP 0) a)
    (hZ : IsStaircase hW Z x) {G G' : (hW (3 : ℕ)).Cell (edgeOf _ Z 1 2) (edgeOf _ Z 1 2)}
    (h₀ : (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 3 0)) G = 𝟙 _)
    (h₂ : (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 3 2)) G = 𝟙 _)
    (h₀' : (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 3 0)) G' = 𝟙 _)
    (h₂' : (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 3 2)) G' = 𝟙 _)
    (h : (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map foldThree) G =
      (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map foldThree) G') :
    (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 3 1)) G =
      (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 3 1)) G' := by
  have key {g : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ)}
      {c : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ)} (hg : g ≫ gammaFold = c) (β : Fin 2)
      {q : Fin 3} (hq : g ≫ SegalGamma.segalMorphism 2 β = SegalGamma.segalMorphism 3 q)
      (v : Fin 2) (hv : edgeStep 1 2 q = vertexMap v)
      (hG : (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 3 q)) G = 𝟙 _)
      (hG' : (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 3 q)) G' = 𝟙 _)
      (hc : (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map c) G =
        (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map c) G') :
      (hW (3 : ℕ)).mapEdge (hW (2 : ℕ)) (W.map g) G =
        (hW (3 : ℕ)).mapEdge (hW (2 : ℕ)) (W.map g) G' := by
    refine (existsUnique_map_of_hasInverse (hP 1) β (Iso.refl _)
      (hZ.hasInverse_edge hP hinv v hv (edgeOf_mapPoint hq Z 1 2)) _).unique
      ⟨map_mapEdge_eq_id hW hq hG, rfl⟩ ⟨map_mapEdge_eq_id hW hq hG', ?_⟩
    refine HoPoint.arrow_injective ((arrow_map_mapEdge hW hg G').trans ?_)
    rw [← hc]
    exact (arrow_map_mapEdge hW hg G).symm
  have push {g : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ)}
      {t : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} {c : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ)}
      (e : g ≫ t = c) (hg : (hW (3 : ℕ)).mapEdge (hW (2 : ℕ)) (W.map g) G =
        (hW (3 : ℕ)).mapEdge (hW (2 : ℕ)) (W.map g) G') :
      (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map c) G =
        (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map c) G' := by
    refine HoPoint.arrow_injective ((arrow_map_mapEdge hW e G).symm.trans ?_)
    rw [hg]
    exact arrow_map_mapEdge hW e G'
  have hh := key (g := foldHeadMap) (SegalGamma.hom_ext (by decide)) 1 (q := 2)
    (SegalGamma.hom_ext (by decide)) 0 (by decide) h₂ h₂' h
  exact push (t := SegalGamma.segalMorphism 2 1) (SegalGamma.hom_ext (by decide))
    (key (g := headPairMap) (c := SegalGamma.ofFun ![1, 1, 0]) (SegalGamma.hom_ext (by decide)) 0
      (q := 0) (SegalGamma.hom_ext (by decide)) 1 (by decide) h₀ h₀'
      (push (t := SegalGamma.segalMorphism 2 0) (SegalGamma.hom_ext (by decide)) hh))

variable (hW)
  (hinv : ∀ a : gammaLevel (simplexDiagram hW 0) 1, HasInverse (hP 0) a)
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
  {F Y : gammaLevel (simplexDiagram hW 1) 1}
  (a : F ≅ (gammaPr (simplexDiagram hW 1) (SegalGamma.segalMorphism 2 0)).obj (headEdge hW Z))
  (b : Y ≅ (gammaPr (simplexDiagram hW 1) (SegalGamma.segalMorphism 2 1)).obj (headEdge hW Z))
  (υ : (hP 1).unitObj ≅ headVertex hW Z)
  (ε₀ : (gammaPr (simplexDiagram hW 1) gammaFold).obj (headEdge hW Z) ⟶ headVertex hW Z)
  (h₀ : HoPoint.arrow ε₀ = HoPoint.arrow
    ((hW (2 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 2 0)) ε'))

include hinv hZ h hε h₀ in
/-- **Endomorphisms of the dual are determined by their composites with the pairing.** -/
theorem injective_whiskerLeft_comp :
    letI := (hP 1).monoidalCategory
    Function.Injective fun g : Y ⟶ Y =>
      F ◁ g ≫ (hP 1).fold split₂ a.hom b.hom ≫ ε₀ ≫ υ.inv := by
  let := (hP 1).monoidalCategory
  let C := simplexDiagram hW 1
  have hs₀ : headPairMap ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 3 0 :=
    SegalGamma.hom_ext (by decide)
  have hs₁ : headPairMap ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 3 1 :=
    SegalGamma.hom_ext (by decide)
  have key (g : Y ⟶ Y) : ∃ G : (hW (3 : ℕ)).Cell (edgeOf _ Z 1 2) (edgeOf _ Z 1 2),
      (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 3 0)) G = 𝟙 _ ∧
      (hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 3 2)) G = 𝟙 _ ∧
      HoPoint.arrow ((hW (1 : ℕ)).hcomp (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2)
        (by decide) (by decide) (by decide) (by decide) (𝟙 _)
        ((hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 3 1)) G)) =
        HoPoint.arrow (b.inv ≫ g ≫ b.hom) := by
    obtain ⟨κ, hκ⟩ := HoPoint.exists_arrow_eq (hZ := (hW (1 : ℕ)).segal 1)
      (HoPoint.arrow (b.inv ≫ g ≫ b.hom)) (edgeOf_mapPoint hs₁ Z 0 2).symm
      (edgeOf_mapPoint hs₁ Z 0 2).symm
    obtain ⟨G, hG₀, hG₂, hG₁⟩ := exists_cell hP hZ κ
    exact ⟨G, hG₀, hG₂, (congrArg HoPoint.arrow hG₁).trans hκ⟩
  choose G hG₀ hG₂ hG₁ using key
  let K (g : Y ⟶ Y) : (hW (3 : ℕ)).Cell (edgeOf _ Z 0 2) (edgeOf _ Z 0 2) :=
    (hW (3 : ℕ)).hcomp (j := 1) (j' := 1) (by decide) (by decide) (by decide) (by decide) (𝟙 _)
      (G g)
  have hK (g : Y ⟶ Y) {m : ℕ} (c : @Quiver.Hom SegalGamma _ (3 : ℕ) m) :
      (hW (3 : ℕ)).mapEdge (hW m) (W.map c) (K g) =
        (hW m).hcomp (j := 1) (j' := 1) (by decide) (by decide) (by decide) (by decide) (𝟙 _)
          ((hW (3 : ℕ)).mapEdge (hW m) (W.map c) (G g)) := by
    rw [IsPinned.mapCell_hcomp, IsPinned.mapEdge_id]
  have hK₀ (g : Y ⟶ Y) : (hW (3 : ℕ)).mapEdge (hW (1 : ℕ))
      (W.map (SegalGamma.segalMorphism 3 0)) (K g) = 𝟙 _ := by
    rw [hK, hG₀, IsPinned.hcomp_id]
  have hK₂ (g : Y ⟶ Y) : (hW (3 : ℕ)).mapEdge (hW (1 : ℕ))
      (W.map (SegalGamma.segalMorphism 3 2)) (K g) = 𝟙 _ := by
    rw [hK, hG₂, IsPinned.hcomp_id]
  let k (g : Y ⟶ Y) : headEdge hW Z ⟶ headEdge hW Z :=
    (hW (3 : ℕ)).mapEdge (hW (2 : ℕ)) (W.map headPairMap) (K g)
  have hk (g : Y ⟶ Y) : F ◁ g ≫ (hP 1).fold split₂ a.hom b.hom =
      (hP 1).fold split₂ a.hom b.hom ≫ (gammaPr C gammaFold).map (k g) := by
    have h₁ : (gammaPr C (SegalGamma.segalMorphism 2 1)).map (k g) = b.inv ≫ g ≫ b.hom := by
      refine HoPoint.arrow_injective ((arrow_map_mapEdge hW hs₁ (K g)).trans ?_)
      rw [hK]
      exact hG₁ g
    rw [(hP 1).fold_comp_map, h₁, map_mapEdge_eq_id hW hs₀ (hK₀ g)]
    refine ((hP 1).map_comp_fold split₂ (𝟙 F) g a.hom b.hom).trans ?_
    simp
  intro g g' e
  have e₀ : (gammaPr C gammaFold).map (k g) ≫ ε₀ = (gammaPr C gammaFold).map (k g') ≫ ε₀ := by
    dsimp only at e
    rw [reassoc_of% (hk g), reassoc_of% (hk g')] at e
    rw [← cancel_epi ((hP 1).fold split₂ a.hom b.hom), ← cancel_mono υ.inv]
    simpa using e
  let H (g : Y ⟶ Y) := (hW (3 : ℕ)).mapEdge (hW (2 : ℕ)) (W.map foldHeadMap) (K g)
  have hmap (s : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) (g : Y ⟶ Y) :
      (gammaPr C s).map (H g ≫ ε') = (gammaPr C s).map (H g) ≫ (gammaPr C s).map ε' :=
    (gammaPr C s).map_comp _ _
  have hH : H g ≫ ε' = H g' ≫ ε' := by
    refine ((hP 1).existsUnique_map fun i =>
      (gammaPr C (SegalGamma.segalMorphism 2 i)).map (H g' ≫ ε')).unique
        (Fin.forall_fin_two.2 ⟨?_, ?_⟩) fun _ => rfl
    · have hc (g : Y ⟶ Y) : HoPoint.arrow ((gammaPr C (SegalGamma.segalMorphism 2 0)).map (H g)) =
          HoPoint.arrow ((gammaPr C gammaFold).map (k g)) :=
        (arrow_map_mapEdge hW (c := SegalGamma.ofFun ![1, 1, 0]) (SegalGamma.hom_ext (by decide))
          (K g)).trans (arrow_map_mapEdge hW (SegalGamma.hom_ext (by decide)) (K g)).symm
      have hε₀ := ((hW (2 : ℕ)).arrow_mapEdge (hW (1 : ℕ)) _ ε').symm.trans h₀.symm
      refine (hmap _ g).trans (Eq.trans ?_ (hmap _ g').symm)
      exact HoPoint.arrow_injective ((arrow_comp_congr (hc g) hε₀).trans
        ((congrArg HoPoint.arrow e₀).trans (arrow_comp_congr (hc g') hε₀).symm))
    · have hc (g : Y ⟶ Y) : (gammaPr C (SegalGamma.segalMorphism 2 1)).map (H g) = 𝟙 _ :=
        map_mapEdge_eq_id hW (SegalGamma.hom_ext (by decide)) (hK₂ g)
      refine (hmap _ g).trans (Eq.trans ?_ (hmap _ g').symm)
      rw [hc, hc]
  have hfold (g : Y ⟶ Y) : HoPoint.arrow ((hW (3 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map foldThree)
      (K g) ≫ ε) = HoPoint.arrow ((gammaPr C gammaFold).map (H g ≫ ε')) :=
    ((congrArg HoPoint.arrow (hmap _ g)).trans
      (arrow_comp_congr (arrow_map_mapEdge hW (SegalGamma.hom_ext (by decide)) (K g))
        (((hW (2 : ℕ)).arrow_mapEdge (hW (1 : ℕ)) _ ε').symm.trans hε))).symm
  have hG := mapEdge_eq_of_fold_eq hP hinv hZ (hG₀ g) (hG₂ g) (hG₀ g') (hG₂ g')
    (h.injective (by
      dsimp only
      rw [← hK, ← hK]
      exact HoPoint.arrow_injective ((hfold g).trans
        ((congrArg (fun t => HoPoint.arrow ((gammaPr C gammaFold).map t)) hH).trans
          (hfold g').symm))))
  have hb : b.inv ≫ g ≫ b.hom = b.inv ≫ g' ≫ b.hom := by
    refine HoPoint.arrow_injective ((hG₁ g).symm.trans (Eq.trans ?_ (hG₁ g')))
    rw [hG]
  simpa using hb

end FurtherProofs.RelativeLoops
