import Canon.Lemmas.BraidedDualizability.FramedMonodromy.CellMonodromy
import Canon.Lemmas.HigherCat.EvaluationInvertible
import Canon.Lemmas.FurtherNotions.FilledBordism.EmptyFamily
import Canon.FurtherNotions.FilledBordism

/-!
# The class of a filled cobordism knows whether it is empty

Let a property of the objects and arrows of a simplicial space be constant along paths, and let it
hold for a composite exactly when it holds for both of its parts.  Then the class of an arrow in the
homotopy category knows whether the arrow has the property: it gives a functor to a category of
truth values.  For the bordisms with coloured boundary between closed 3-morphisms being empty is
such a property.

## Main results

* `HigherCat.TruthValue.iff_of_homMk_eq`: the class of an arrow knows such a property.
* `HigherCat.TruthValue.iff_of_homOfEdge_eq`: the same for closed cells.
* `FurtherNotions.toCell_eq_empty_iff_of_homOfEdge_eq`: two filled cobordisms of the same class are both
  empty or neither is.
-/

open Bundle CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherCat

universe u

/-- The edge under an arrow given by an edge. -/
theorem NUpleSimplicialSpace.homSpaceFst_point {X : NUpleSimplicialSpace.{u} 1} {x y : X.Obj}
    (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice e = X.objZero x) (ht : edgeTarget X.zeroSlice e = X.objZero y) :
    (X.homSpaceFst x y (zeroIndex 0)).app (op ⦋0⦌)
      (mapSpace.point X.zeroSlice (x := X.objZero x) (y := X.objZero y) e hs ht) = e := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  unfold homSpaceFst
  erw [hoPullback.lift_fst]
  exact SSet.yonedaEquiv_const _

/-- The cell under a closed cell is natural in the last direction. -/
theorem closedCells.toCell_map {k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)}
    {K K' : Fin 1 → SimplexCategory} (f : K ⟶ K')
    (c : ((closedCells k (n := 1) A).obj (op K')) _⦋0⦌) :
    (closedCells.toCell k (n := 1) A K).app (op ⦋0⦌)
        (((closedCells k (n := 1) A).map f.op).app (op ⦋0⦌) c) =
      ((A.obj (1 : ℕ)).map (loopIndexMap k f).op).app (op ⦋0⦌)
        ((closedCells.toCell k (n := 1) A K').app (op ⦋0⦌) c) :=
  congrArg (fun t => t.app (op ⦋0⦌) c) (BraidedDualizability.FFT.relLooping_toCell_naturality k
    (A.map (SegalGamma.unitHom (1 : ℕ))) f)

/-- The truth values, with a category structure: a morphism from `P` to `Q` is a truth value that
implies both, and a composite is a conjunction. -/
def TruthValue : Type := Prop

namespace TruthValue

instance : Category TruthValue where
  Hom P Q := {R : Prop // R → (P : Prop) ∧ (Q : Prop)}
  id P := ⟨P, fun h => ⟨h, h⟩⟩
  comp f g := ⟨f.1 ∧ g.1, fun h => ⟨(f.2 h.1).1, (g.2 h.2).2⟩⟩
  id_comp f := Subtype.ext (propext ⟨fun h => h.2, fun h => ⟨(f.2 h).1, h⟩⟩)
  comp_id f := Subtype.ext (propext ⟨fun h => h.1, fun h => ⟨h, (f.2 h).2⟩⟩)
  assoc _ _ _ := Subtype.ext (propext and_assoc)

/-- The map of multi-indices given by a map of the simplex category. -/
abbrev indexHom {a b : SimplexCategory} (f : a ⟶ b) :
    (consFunctor 0).obj (a, zeroIndex 0) ⟶ (consFunctor 0).obj (b, zeroIndex 0) :=
  (consFunctor 0).map ((f, 𝟙 (zeroIndex 0)) :
    ((a, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (b, zeroIndex 0))

section Arrows

variable {X : NUpleSimplicialSpace.{u} 1}

/-- **The class of an arrow knows its properties**, if they are constant along paths and hold for a
composite exactly when they hold for both of its parts. -/
theorem iff_of_homMk_eq (P : ∀ {K : Fin 1 → SimplexCategory}, (X.obj (op K)) _⦋0⦌ → Prop)
    (hpath : ∀ {K : Fin 1 → SimplexCategory} {c c' : (X.obj (op K)) _⦋0⦌},
      SSet.π₀.mk c = SSet.π₀.mk c' → (P c ↔ P c'))
    (hmap : ∀ {K K' : Fin 1 → SimplexCategory} {c : (X.obj (op K')) _⦋0⦌} (f : K ⟶ K'), P c →
      P ((X.map f.op).app (op ⦋0⦌) c))
    (hzero : ∀ {K : Fin 1 → SimplexCategory} {x : X.Obj},
      P ((X.map (toZero K).op).app (op ⦋0⦌) x) → P x)
    (hone : ∀ {c : (X.obj (op ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)))) _⦋0⦌},
      P ((X.map (indexHom (SimplexCategory.δ 1)).op).app (op ⦋0⦌) c) → P c)
    (htwo : ∀ {c : (X.obj (op ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)))) _⦋0⦌},
      P ((X.map (indexHom (SimplexCategory.δ 2)).op).app (op ⦋0⦌) c) →
        P ((X.map (indexHom (SimplexCategory.δ 0)).op).app (op ⦋0⦌) c) → P c)
    {x y : X.Obj} {t t' : (X.homSpace x y).Obj} (h : hoCat.homMk t = hoCat.homMk t') :
    P ((X.homSpaceFst x y (zeroIndex 0)).app (op ⦋0⦌) t) ↔
      P ((X.homSpaceFst x y (zeroIndex 0)).app (op ⦋0⦌) t') := by
  have hends : ∀ {x y : X.Obj} (t : (X.homSpace x y).Obj),
      P ((X.homSpaceFst x y (zeroIndex 0)).app (op ⦋0⦌) t) → P x ∧ P y := fun {x y} t ht =>
    ⟨hzero ((hpath (X.π₀_mk_source_homSpaceFst x y (zeroIndex 0) t)).1 (hmap _ ht)),
      hzero ((hpath (X.π₀_mk_target_homSpaceFst x y (zeroIndex 0) t)).1 (hmap _ ht))⟩
  have hquot : ∀ {x y : X.Obj} (t t' : (X.homSpace x y).Obj), SSet.π₀.mk t = SSet.π₀.mk t' →
      (P ((X.homSpaceFst x y (zeroIndex 0)).app (op ⦋0⦌) t) ↔
        P ((X.homSpaceFst x y (zeroIndex 0)).app (op ⦋0⦌) t')) := fun {x y} t t' h =>
    hpath ((SSet.mapπ₀_mk _ _).symm.trans
      ((congrArg (SSet.mapπ₀ (X.homSpaceFst x y (zeroIndex 0))) h).trans (SSet.mapπ₀_mk _ _)))
  let Φ : hoCat X ⥤ TruthValue := hoCat.lift (fun x => P x)
    (fun x y => Quot.lift (fun t => ⟨_, hends t⟩) fun t t' h =>
      Subtype.ext (propext (hquot t t' h)))
    (fun x => Subtype.ext (propext ((iff_of_eq (congrArg P (X.homSpaceFst_idHom_toZero x))).trans
      ⟨hzero, hmap _⟩)))
    (fun x y z t => Subtype.ext (propext (by
      have h2 := congrArg (fun φ => φ.app (op ⦋0⦌) t)
        (X.compFirst_comp_homSpaceFst x y z (zeroIndex 0))
      have h0 := congrArg (fun φ => φ.app (op ⦋0⦌) t)
        (X.compSecond_comp_homSpaceFst x y z (zeroIndex 0))
      have h1 := congrArg (fun φ => φ.app (op ⦋0⦌) t)
        (X.compComposite_comp_homSpaceFst x y z (zeroIndex 0))
      refine ((iff_of_eq (congrArg P h2)).and (iff_of_eq (congrArg P h0))).trans
        (Iff.trans ?_ (iff_of_eq (congrArg P h1)).symm)
      exact ⟨fun h => hmap _ (htwo h.1 h.2), fun h => ⟨hmap _ (hone h), hmap _ (hone h)⟩⟩)))
  exact iff_of_eq (congrArg Subtype.val ((hoCat.lift_map_homMk _ _ _ _ t).symm.trans
    ((congrArg Φ.map h).trans (hoCat.lift_map_homMk _ _ _ _ t'))))

end Arrows

section ClosedCells

variable {k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)}

/-- **The class of an arrow between closed cells knows the properties of its cell**, if they are
constant along paths and hold for a composite exactly when they hold for both of its parts. -/
theorem iff_of_homOfEdge_eq
    (P : ∀ {L : Fin (1 + k) → SimplexCategory}, ((A.obj (1 : ℕ)).obj (op L)) _⦋0⦌ → Prop)
    (hpath : ∀ {L : Fin (1 + k) → SimplexCategory} {p p' : ((A.obj (1 : ℕ)).obj (op L)) _⦋0⦌},
      SSet.π₀.mk p = SSet.π₀.mk p' → (P p ↔ P p'))
    (hmap : ∀ {K K' : Fin 1 → SimplexCategory}
      {p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K'))) _⦋0⦌} (f : K ⟶ K'), P p →
        P (((A.obj (1 : ℕ)).map (loopIndexMap k f).op).app (op ⦋0⦌) p))
    (hzero : ∀ {K : Fin 1 → SimplexCategory}
      {p : ((A.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌},
        P (((A.obj (1 : ℕ)).map (loopIndexMap k (toZero K)).op).app (op ⦋0⦌) p) → P p)
    (hone : ∀ {p : ((A.obj (1 : ℕ)).obj
        (op (loopIndex k ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))))) _⦋0⦌},
      P (((A.obj (1 : ℕ)).map (loopIndexMap k (indexHom (SimplexCategory.δ 1))).op).app
        (op ⦋0⦌) p) → P p)
    (htwo : ∀ {p : ((A.obj (1 : ℕ)).obj
        (op (loopIndex k ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))))) _⦋0⦌},
      P (((A.obj (1 : ℕ)).map (loopIndexMap k (indexHom (SimplexCategory.δ 2))).op).app
          (op ⦋0⦌) p) →
        P (((A.obj (1 : ℕ)).map (loopIndexMap k (indexHom (SimplexCategory.δ 0))).op).app
          (op ⦋0⦌) p) → P p)
    {x y : (closedCells k (n := 1) A).Obj}
    {c c' : ((closedCells k (n := 1) A).zeroSlice _⦋1⦌) _⦋0⦌}
    {hs : edgeSource (closedCells k (n := 1) A).zeroSlice c = (closedCells k (n := 1) A).objZero x}
    {ht : edgeTarget (closedCells k (n := 1) A).zeroSlice c = (closedCells k (n := 1) A).objZero y}
    {hs' : edgeSource (closedCells k (n := 1) A).zeroSlice c' =
      (closedCells k (n := 1) A).objZero x}
    {ht' : edgeTarget (closedCells k (n := 1) A).zeroSlice c' =
      (closedCells k (n := 1) A).objZero y}
    (h : hoCat.homOfEdge c hs ht = hoCat.homOfEdge c' hs' ht') :
    P ((closedCells.toCell k (n := 1) A ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c) ↔
      P ((closedCells.toCell k (n := 1) A
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c') := by
  have key := iff_of_homMk_eq (X := closedCells k (n := 1) A)
    (fun {K} c => P ((closedCells.toCell k (n := 1) A K).app (op ⦋0⦌) c))
    (fun {K _ _} h => hpath ((SSet.mapπ₀_mk _ _).symm.trans
      ((congrArg (SSet.mapπ₀ (closedCells.toCell k (n := 1) A K)) h).trans (SSet.mapπ₀_mk _ _))))
    (fun f h => (iff_of_eq (congrArg P (closedCells.toCell_map f _))).2 (hmap f h))
    (fun h => hzero ((iff_of_eq (congrArg P (closedCells.toCell_map _ _))).1 h))
    (fun h => hone ((iff_of_eq (congrArg P (closedCells.toCell_map _ _))).1 h))
    (fun h h' => htwo ((iff_of_eq (congrArg P (closedCells.toCell_map _ _))).1 h)
      ((iff_of_eq (congrArg P (closedCells.toCell_map _ _))).1 h')) h
  have e : ∀ {c c' : ((closedCells k (n := 1) A).zeroSlice _⦋1⦌) _⦋0⦌}, c = c' →
      (P ((closedCells.toCell k (n := 1) A ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌)
        c) ↔ P ((closedCells.toCell k (n := 1) A ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app
          (op ⦋0⦌) c')) := fun h => h ▸ Iff.rfl
  exact (e (homSpaceFst_point c hs ht)).symm.trans (key.trans (e (homSpaceFst_point c' hs' ht')))

end ClosedCells

end TruthValue

end HigherCat

namespace HigherBord.PBordStrBdryGamma

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {N : ℕ}
  {K K' : Fin 1 → SimplexCategory}

/-- The part of a bordism over some of its intervals in the last direction. -/
theorem mem_map_loopIndexMap_iff (f : K ⟶ K')
    (p : (((PBordStrBdryGamma F E N 4).obj (1 : ℕ)).obj (op (loopIndex 3 K'))) _⦋0⦌)
    {z : GraphInf F E 4 0} :
    z ∈ ((((PBordStrBdryGamma F E N 4).obj (1 : ℕ)).map (loopIndexMap 3 f).op).app
        (op ⦋0⦌) p).1.2 0 ↔
      z ∈ p.1.2 0 ∧ (p.1.1 3).a ((loopIndexMap 3 f 3).toOrderHom 0) z.1.1.2.2 < z.1.1.2.1 3 ∧
        z.1.1.2.1 3 < (p.1.1 3).b ((loopIndexMap 3 f 3).toOrderHom (Fin.last _)) z.1.1.2.2 := by
  refine and_congr_right fun hz => ⟨fun hb => hb 3, fun hb i => ?_⟩
  have hbox := p.subset_box 0 hz
  induction i using Fin.lastCases with
  | last => exact hb
  | cast i => fin_cases i <;> exact hbox _

/-- A bordism is empty when its part from the first interval to the last is. -/
theorem eq_empty_of_map_loopIndexMap (f : K ⟶ K') (h0 : (loopIndexMap 3 f 3).toOrderHom 0 = 0)
    (h1 : (loopIndexMap 3 f 3).toOrderHom (Fin.last _) = Fin.last _)
    {p : (((PBordStrBdryGamma F E N 4).obj (1 : ℕ)).obj (op (loopIndex 3 K'))) _⦋0⦌}
    (h : ((((PBordStrBdryGamma F E N 4).obj (1 : ℕ)).map (loopIndexMap 3 f).op).app
      (op ⦋0⦌) p).1.2 0 = ∅) : p.1.2 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun z hz =>
    h.subset ((mem_map_loopIndexMap_iff f _).2 ⟨hz, ?_⟩)
  rw [h0, h1]
  exact p.subset_box 0 hz 3

/-- A bordism with two intervals in the last direction is empty when its parts over them are. -/
theorem eq_empty_of_map_δ {p : (((PBordStrBdryGamma F E N 4).obj (1 : ℕ)).obj
      (op (loopIndex 3 ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))))) _⦋0⦌}
    (h2 : ((((PBordStrBdryGamma F E N 4).obj (1 : ℕ)).map (loopIndexMap 3
      (TruthValue.indexHom (SimplexCategory.δ 2))).op).app (op ⦋0⦌) p).1.2 0 = ∅)
    (h0 : ((((PBordStrBdryGamma F E N 4).obj (1 : ℕ)).map (loopIndexMap 3
      (TruthValue.indexHom (SimplexCategory.δ 0))).op).app (op ⦋0⦌) p).1.2 0 = ∅) :
    p.1.2 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
  have hb := p.subset_box 0 hz 3
  obtain hlt | hle := lt_or_ge (z.1.1.2.1 3) ((p.1.1 3).b (1 : Fin 3) z.1.1.2.2)
  · exact h2.subset ((mem_map_loopIndexMap_iff _ _).2 ⟨hz, hb.1, hlt⟩)
  · exact h0.subset ((mem_map_loopIndexMap_iff _ _).2
      ⟨hz, ((p.1.1 3).lt (1 : Fin 3) _).trans_le hle, hb.2⟩)

end HigherBord.PBordStrBdryGamma

namespace FurtherNotions

open HigherBord

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]

/-- **The class of a filled cobordism knows whether it is empty.** -/
theorem toCell_eq_empty_iff_of_homOfEdge_eq {x y : ((filledBord E).obj (1 : ℕ)).Obj}
    {c c' : (((filledBord E).obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌}
    {hs : edgeSource ((filledBord E).obj (1 : ℕ)).zeroSlice c =
      ((filledBord E).obj (1 : ℕ)).objZero x}
    {ht : edgeTarget ((filledBord E).obj (1 : ℕ)).zeroSlice c =
      ((filledBord E).obj (1 : ℕ)).objZero y}
    {hs' : edgeSource ((filledBord E).obj (1 : ℕ)).zeroSlice c' =
      ((filledBord E).obj (1 : ℕ)).objZero x}
    {ht' : edgeTarget ((filledBord E).obj (1 : ℕ)).zeroSlice c' =
      ((filledBord E).obj (1 : ℕ)).objZero y}
    (h : hoCat.homOfEdge c hs ht = hoCat.homOfEdge c' hs' ht') :
    ((closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c).1.2 0 = ∅ ↔
      ((closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c').1.2 0 = ∅ :=
  TruthValue.iff_of_homOfEdge_eq (k := 3)
    (A := PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) (fun p => p.1.2 0 = ∅)
    (fun h => PBordStrBdryGamma.eq_empty_iff_of_joined h 0)
    (fun f h => Set.eq_empty_iff_forall_notMem.2 fun _ hz =>
      h.subset ((PBordStrBdryGamma.mem_map_loopIndexMap_iff f _).1 hz).1)
    (fun h => PBordStrBdryGamma.eq_empty_of_map_loopIndexMap _ rfl rfl h)
    (fun h => PBordStrBdryGamma.eq_empty_of_map_loopIndexMap _ rfl rfl h)
    (fun h2 h0 => PBordStrBdryGamma.eq_empty_of_map_δ h2 h0) h

end FurtherNotions
