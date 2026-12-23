/-
The canonical maps between planar stages.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.PlanarStage
import Canon.Lemmas.FoamCategories.Kirby.Planar.TopMap
import Canon.Lemmas.FoamCategories.Kirby.Windows.UnitMultiple
import Mathlib.Algebra.Field.Basic

/-!
# Maps between planar stages

The maps between planar stages in one degree are the maps of their smoothings.  Where the shifts
differ by the degree of the bare disks these give the canonical class, which has no torsion.
Composites of canonical classes are canonical where the degree is still the greatest, and a
saddle followed by the saddle back is exactly the sum of two dots of the stage.

## Main definitions

* `FoamCat.stageClass`: a map of the smoothings as a class between the stages.
* `FoamCat.topClass`: the canonical class.

## Main results

* `FoamCat.isTopPair_planarObj`: when it exists, from the diagrams and circles of the words.
* `FoamCat.topClass_ne_zero`, `FoamCat.exists_eq_smul_topClass`: a free generator.
* `FoamCat.topClass_comp_of_loops_le`, `FoamCat.topClass_comp_of_diagram_ne`: composites.
* `FoamCat.topClass_comp_back`: a saddle and the saddle back.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k] {n b : ℕ} {w w' w'' : List PlanarPiece}
  (hp : IsPlanarWord n b w) (hp' : IsPlanarWord n b w') (hp'' : IsPlanarWord n b w'') (h : ℤ)
  {q q' q'' : ℤ}

/-- The identity of one summand. -/
theorem oneSummandHom_id {N : ℕ} (h : ℤ) (P : ShiftedDotted k N) :
    oneSummandHom (c := ComplexShape.up ℤ) h (𝟙 P) = 𝟙 (summandKom h P).1 :=
  HomologicalComplex.hom_ext _ _ fun p => by
    funext x z
    obtain rfl : x = z := Subsingleton.elim (α := PLift (p = h)) _ _
    exact (Mat_.id_apply_self ((oneSummand (ComplexShape.up ℤ) h P).X p) x).symm

/-! ### Maps of the smoothings -/

/-- A map of the smoothings as a class between the stages. -/
def stageClass (f : planarObj k hp q ⟶ planarObj k hp' q') :
    towerArrow k n [(h, q, w)] hp.after ⟶ towerArrow k n [(h, q', w')] hp'.after :=
  (planarStageIso hp h q).hom ≫ toHtpy.map (oneSummandHom h f) ≫ (planarStageIso hp' h q').inv

/-- The maps of the smoothings are all classes between the stages. -/
theorem stageClass_bijective :
    Function.Bijective (stageClass hp hp' h :
      (planarObj k hp q ⟶ planarObj k hp' q') → _) := by
  refine ⟨fun f g e => ?_, fun u => ?_⟩
  · simp only [stageClass, cancel_epi, cancel_mono] at e
    exact (map_oneSummandHom_bijective h).1 e
  · obtain ⟨f, hf⟩ := (map_oneSummandHom_bijective (P := planarObj k hp q)
      (P' := planarObj k hp' q') h).2
      ((planarStageIso hp h q).inv ≫ u ≫ (planarStageIso hp' h q').hom)
    refine ⟨f, ?_⟩
    simp only [stageClass, ← Iso.eq_inv_comp, Iso.comp_inv_eq, Category.assoc]
    exact hf

/-- Composites. -/
theorem stageClass_comp (f : planarObj k hp q ⟶ planarObj k hp' q')
    (g : planarObj k hp' q' ⟶ planarObj k hp'' q'') :
    stageClass hp hp' h f ≫ stageClass hp' hp'' h g = stageClass hp hp'' h (f ≫ g) := by
  simp only [stageClass, Category.assoc, Iso.inv_hom_id_assoc]
  refine congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm).trans (congrArg (· ≫ _) ?_))
  refine (toHtpy.map_comp _ _).symm.trans (congrArg toHtpy.map ?_)
  exact HomologicalComplex.hom_ext _ _ fun p => funext fun x => funext fun z =>
    Fintype.sum_subsingleton (fun _ : PLift (p = h) => f ≫ g) x

/-- The identity. -/
theorem stageClass_id : stageClass (k := k) hp hp h (𝟙 (planarObj k hp q)) = 𝟙 _ := by
  rw [stageClass, ← Iso.eq_inv_comp, Iso.comp_inv_eq, Category.comp_id, Iso.inv_hom_id]
  exact (congrArg toHtpy.map (oneSummandHom_id h _)).trans (toHtpy.map_id _)

/-- Multiples. -/
theorem stageClass_smul (c : k) (f : planarObj k hp q ⟶ planarObj k hp' q') :
    stageClass hp hp' h (c • f) = c • stageClass hp hp' h f := by
  rw [stageClass, stageClass, ← Linear.comp_smul, ← Linear.smul_comp]
  exact congrArg (fun u => _ ≫ u ≫ _) ((congrArg toHtpy.map
    (HomologicalComplex.hom_ext _ (c • oneSummandHom h f) fun _ => rfl)).trans
      (toHtpy.map_smul c _))

/-- Sums. -/
theorem stageClass_add (f g : planarObj k hp q ⟶ planarObj k hp' q') :
    stageClass hp hp' h (f + g) = stageClass hp hp' h f + stageClass hp hp' h g := by
  rw [stageClass, stageClass, stageClass, ← Preadditive.comp_add, ← Preadditive.add_comp]
  exact congrArg (fun u => _ ≫ u ≫ _) ((congrArg toHtpy.map
    (HomologicalComplex.hom_ext _ (oneSummandHom h f + oneSummandHom h g) fun _ => rfl)).trans
      toHtpy.map_add)

/-- The dot at a point of a stage is that of the smoothing. -/
theorem stageDot_eq_stageClass (x : Fin (n + b)) :
    stageDot (k := k) h q w hp.after x =
      stageClass hp hp h (smoothingDot (planarSmoothing k hp) x q) := by
  rw [stageClass, ← Category.assoc, Iso.eq_comp_inv]
  exact stageDot_planarStageIso hp h q x

/-! ### The diagram and the circles of a planar stage -/

variable {hp hp' hp''} [Nontrivial k] {D D' D'' : Diagram n b} {l l' l'' : ℕ}

/-- The diagram of the smoothing is that of the word. -/
theorem toDiagram_planarSmoothing (hs : HasSmoothing k n w D l) :
    (planarSmoothing k hp).toDiagram = D :=
  ((hasSmoothing_planarSmoothing hp).unique hs).1

/-- The circles of the smoothing are those of the word. -/
theorem card_loop_planarSmoothing (hs : HasSmoothing k n w D l) :
    Fintype.card (planarSmoothing k hp).Loop = l :=
  ((hasSmoothing_planarSmoothing hp).unique hs).2

/-- Without circles the smoothing has none. -/
theorem isEmpty_loop_planarSmoothing (hs : HasSmoothing k n w D 0) :
    IsEmpty (planarSmoothing k hp).Loop :=
  Fintype.card_eq_zero_iff.1 (card_loop_planarSmoothing hs)

/-- Different diagrams give different pairings. -/
theorem pair_planarSmoothing_ne (hs : HasSmoothing k n w D l) (hs' : HasSmoothing k n w' D' l')
    (hne : D ≠ D') : (planarSmoothing k hp).pair ≠ (planarSmoothing k hp').pair := fun e => hne (by
  rw [← toDiagram_planarSmoothing (hp := hp) hs, ← toDiagram_planarSmoothing (hp := hp') hs']
  apply Subtype.ext
  funext u
  change (boundaryEquiv n b).symm ((planarSmoothing k hp).pair (boundaryEquiv n b u)) =
    (boundaryEquiv n b).symm ((planarSmoothing k hp').pair (boundaryEquiv n b u))
  rw [e])

/-- **The canonical class exists** where the shifts differ by the distance of the words. -/
theorem isTopPair_planarObj {δ : ℤ} (hs : HasSmoothing k n w D l)
    (hs' : HasSmoothing k n w' D' l') (ha : IsApart δ D l D' l') (hq : q - q' = δ) :
    IsTopPair (planarObj k hp q) (planarObj k hp' q') :=
  hq.trans (((ha (planarSmoothing k hp) (planarSmoothing k hp') (toDiagram_planarSmoothing hs)
    (card_loop_planarSmoothing hs) (toDiagram_planarSmoothing hs')
    (card_loop_planarSmoothing hs')).1.symm).trans (deg_bareDisks_eq_degree _ _))

/-! ### The canonical classes -/

omit [Nontrivial k]

/-- **The canonical class** between two planar stages. -/
def topClass (ht : IsTopPair (planarObj k hp q) (planarObj k hp' q')) :
    towerArrow k n [(h, q, w)] hp.after ⟶ towerArrow k n [(h, q', w')] hp'.after :=
  stageClass hp hp' h (topMap _ _ ht)

/-- Every class is a multiple of it. -/
theorem exists_eq_smul_topClass (ht : IsTopPair (planarObj k hp q) (planarObj k hp' q'))
    (u : towerArrow k n [(h, q, w)] hp.after ⟶ towerArrow k n [(h, q', w')] hp'.after) :
    ∃ c : k, u = c • topClass h ht := by
  obtain ⟨f, rfl⟩ := (stageClass_bijective hp hp' h).2 u
  obtain ⟨c, rfl⟩ := exists_eq_smul_topMap ht f
  exact ⟨c, stageClass_smul hp hp' h c _⟩

/-- It has no torsion. -/
theorem eq_zero_of_smul_topClass (ht : IsTopPair (planarObj k hp q) (planarObj k hp' q')) {c : k}
    (hc : c • topClass h ht = 0) : c = 0 := by
  refine eq_zero_of_smul_topMap ht ((stageClass_bijective hp hp' h).1 ?_)
  rw [stageClass_smul]
  refine hc.trans (Eq.symm ?_)
  simpa using stageClass_smul hp hp' h (0 : k) (topMap _ _ ht)

/-- It is not zero. -/
theorem topClass_ne_zero [Nontrivial k]
    (ht : IsTopPair (planarObj k hp q) (planarObj k hp' q')) : topClass h ht ≠ 0 := fun e =>
  one_ne_zero (eq_zero_of_smul_topClass h ht (c := (1 : k)) (by rw [e, smul_zero]))

/-- Over a field every other nonzero class is a unit times it. -/
theorem eqUpToUnit_topClass {K : Type} [Field K]
    (ht : IsTopPair (planarObj K hp q) (planarObj K hp' q'))
    {u : towerArrow K n [(h, q, w)] hp.after ⟶ towerArrow K n [(h, q', w')] hp'.after}
    (hu : u ≠ 0) : EqUpToUnit K u (topClass h ht) := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_topClass h ht u
  exact ⟨Units.mk0 c fun hc => hu (by rw [hc, zero_smul]), rfl⟩

/-- Over a word without circles it is the identity. -/
theorem topClass_self [Nontrivial k] (hs : HasSmoothing k n w D 0)
    (ht : IsTopPair (planarObj k hp q) (planarObj k hp q)) : topClass h ht = 𝟙 _ := by
  have : IsEmpty (planarObj k hp q).smoothing.Loop :=
    isEmpty_loop_planarSmoothing (hp := hp) hs
  rw [topClass, topMap_self, stageClass_id]

/-! ### Composites -/

variable [Nontrivial k] (ht : IsTopPair (planarObj k hp q) (planarObj k hp' q'))
  (ht' : IsTopPair (planarObj k hp' q') (planarObj k hp'' q''))

/-- **Composites of canonical classes**, with few circles at the ends. -/
theorem topClass_comp_of_loops_le (hs : HasSmoothing k n w D l)
    (hs' : HasSmoothing k n w' D' 0) (hs'' : HasSmoothing k n w'' D'' l'')
    (hl : (l + l'' : ℤ) ≤ q - q'' + 1) :
    ∃ ht'' : IsTopPair (planarObj k hp q) (planarObj k hp'' q''),
      topClass h ht ≫ topClass h ht' = topClass h ht'' := by
  have : IsEmpty (planarObj k hp' q').smoothing.Loop :=
    isEmpty_loop_planarSmoothing (hp := hp') hs'
  rw [← card_loop_planarSmoothing (hp := hp) hs,
    ← card_loop_planarSmoothing (hp := hp'') hs''] at hl
  obtain ⟨e, he⟩ := topMap_comp_of_loops_le ht ht' hl
  exact ⟨e, (stageClass_comp hp hp' hp'' h _ _).trans (congrArg _ he)⟩

/-- **Composites of canonical classes** between different diagrams. -/
theorem topClass_comp_of_diagram_ne (hs : HasSmoothing k n w D l)
    (hs' : HasSmoothing k n w' D' 0) (hs'' : HasSmoothing k n w'' D'' l'') (hne : D ≠ D'')
    (hl : (l + l'' : ℤ) ≤ q - q'' + 2) :
    ∃ ht'' : IsTopPair (planarObj k hp q) (planarObj k hp'' q''),
      topClass h ht ≫ topClass h ht' = topClass h ht'' := by
  have : IsEmpty (planarObj k hp' q').smoothing.Loop :=
    isEmpty_loop_planarSmoothing (hp := hp') hs'
  rw [← card_loop_planarSmoothing (hp := hp) hs,
    ← card_loop_planarSmoothing (hp := hp'') hs''] at hl
  obtain ⟨e, he⟩ := topMap_comp_of_pair_ne ht ht'
    (pair_planarSmoothing_ne (hp := hp) (hp' := hp'') hs hs'' hne) hl
  exact ⟨e, (stageClass_comp hp hp' hp'' h _ _).trans (congrArg _ he)⟩

omit ht'

/-- **A saddle and the saddle back** are the dots at the two ends of an arc of the middle that
is not an arc of the outer stages. -/
theorem topClass_comp_back (hs : HasSmoothing k n w D 0) (hs' : HasSmoothing k n w' D' 0)
    (htb : IsTopPair (planarObj k hp' q') (planarObj k hp (q + 2))) (hq : q - q' = -1)
    {u : Fin n ⊕ Fin b} (hu : D'.1 u ≠ D.1 u) :
    topClass h ht ≫ topClass h htb = stageDot h q w hp.after (boundaryEquiv n b u) +
      stageDot h q w hp.after (boundaryEquiv n b (D'.1 u)) := by
  have : IsEmpty (planarObj k hp q).smoothing.Loop :=
    isEmpty_loop_planarSmoothing (hp := hp) hs
  have : IsEmpty (planarObj k hp' q').smoothing.Loop :=
    isEmpty_loop_planarSmoothing (hp := hp') hs'
  have hX := pair_boundaryEquiv (toDiagram_planarSmoothing (hp := hp) hs) u
  have hY := pair_boundaryEquiv (toDiagram_planarSmoothing (hp := hp') hs') u
  rw [topClass, topClass, stageClass_comp, stageDot_eq_stageClass hp, stageDot_eq_stageClass hp,
    ← stageClass_add]
  refine congrArg (stageClass hp hp h) (WideSubcategory.hom_ext _ (eq_of_heq ?_))
  refine (hom_topMap_comp_back ht htb rfl hq (show q' - (q + 2) = -1 by omega)
    (i := boundaryEquiv n b u) (j := boundaryEquiv n b (D'.1 u)) ?_ ?_ ?_).trans HEq.rfl
  · rw [← hY]
    exact (bareDisks _ _).rel_pair' _
  · rw [← hY]
    exact (planarSmoothing k hp').pair_ne _
  · exact fun e => hu ((boundaryEquiv n b).injective (e.trans hX))

end FoamCat

end
