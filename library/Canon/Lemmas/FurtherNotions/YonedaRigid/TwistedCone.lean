import Canon.Lemmas.InfinityCat.CoherentBottomAction
import Canon.Lemmas.InfinityCat.SpacesPointsComposition
import Canon.Lemmas.InfinityCat.TwistedArrow.Copy
import Canon.Lemmas.FurtherNotions.YonedaRigid.TwoSidedMaps

/-!
# The point attached to a twisted arrow of a coherent nerve

A twisted arrow of the coherent nerve of a simplicial category is a point of the space of maps
from its source to its target.  This is natural in the strongest sense: there is a homotopy from
the constant functor at the point to the functor that takes a twisted arrow to the space of maps
from its source to its target, and its value at an arrow is that arrow.

A simplex of twisted arrows is a simplex of the coherent nerve on two copies of its vertices.  The
homotopy is given by folding: a path that starts over `0` and ends over `1` is sent to the value
of the simplex on the two copies of the part of the path over `1`.

## Main definitions

* `FurtherNotions.YonedaRigid.foldChain`: the folded chains.
* `FurtherNotions.YonedaRigid.twistedCone`: the homotopy.

See more: Lurie, *Higher algebra*, Proposition 5.2.1.11.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve

noncomputable section

namespace FurtherNotions.YonedaRigid

section Chains

variable {m m' : SimplexCategory}

/-- The copy of a vertex in the first half of the doubled simplex. -/
def lc (a : ULift.{v} (Fin (m.len + 1))) :
    ULift.{v} (Fin ((SimplexCategory.edgewise.obj m).len + 1)) :=
  ⟨SimplexCategory.leftCopy a.down⟩

/-- The copy of a vertex in the second half of the doubled simplex. -/
def rc (a : ULift.{v} (Fin (m.len + 1))) :
    ULift.{v} (Fin ((SimplexCategory.edgewise.obj m).len + 1)) :=
  ⟨SimplexCategory.rightCopy a.down⟩

/-- The first copies of the vertices are in the opposite order. -/
theorem lc_le_lc {a b : ULift.{v} (Fin (m.len + 1))} (h : a ≤ b) : lc b ≤ lc a := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact ULift.up_le.2 (SimplexCategory.leftCopy_lt_leftCopy.2 h).le

/-- The second copies of the vertices are in the same order. -/
theorem rc_le_rc {a b : ULift.{v} (Fin (m.len + 1))} (h : a ≤ b) : rc a ≤ rc b := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact ULift.up_le.2 (SimplexCategory.rightCopy_lt_rightCopy.2 h).le

/-- The first copies come before the second copies. -/
theorem lc_le_rc (a b : ULift.{v} (Fin (m.len + 1))) : lc a ≤ rc b :=
  ULift.up_le.2 (SimplexCategory.leftCopy_lt_rightCopy a.down b.down).le

/-- The two copies of the part of a path that is marked `1`. -/
def foldPath (t : ULift.{v} (Fin (m.len + 1)) →o Fin 2) {a b : ULift.{v} (Fin (m.len + 1))}
    (hb : t b = 1) : (SimplicialThickening.mk a ⟶ SimplicialThickening.mk b) ⥤
      (SimplicialThickening.mk (lc b) ⟶ SimplicialThickening.mk (rc b)) where
  obj p :=
    { I := lc '' {x | x ∈ p.I ∧ t x = 1} ∪ rc '' {x | x ∈ p.I ∧ t x = 1}
      left := Or.inl ⟨b, ⟨p.right, hb⟩, rfl⟩
      right := Or.inr ⟨b, ⟨p.right, hb⟩, rfl⟩
      left_le := by
        rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact lc_le_lc (p.le_right x hx.1)
        · exact lc_le_rc _ _
      le_right := by
        rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact lc_le_rc _ _
        · exact rc_le_rc (p.le_right x hx.1) }
  map f := ⟨⟨⟨Set.union_subset_union (Set.image_mono fun _ hx => ⟨f.1.1.1 hx.1, hx.2⟩)
    (Set.image_mono fun _ hx => ⟨f.1.1.1 hx.1, hx.2⟩)⟩⟩⟩

variable (t : ULift.{v} (Fin (m.len + 1)) →o Fin 2) {a b c : ULift.{v} (Fin (m.len + 1))}
  {d : SimplexCategoryᵒᵖ}

/-- The two copies of the part of a chain of paths that is marked `1`. -/
def foldChain (hb : t b = 1) (s : (Chains a b).obj d) : (Chains (lc b) (rc b)).obj d :=
  (nerveMap (foldPath t hb)).app d s

/-- The sets of a folded chain. -/
theorem foldChain_obj (hb : t b = 1) (s : (Chains a b).obj d) (i : Fin (d.unop.len + 1)) :
    ((foldChain t hb s).obj i).I =
      lc '' {x | x ∈ (s.obj i).I ∧ t x = 1} ∪ rc '' {x | x ∈ (s.obj i).I ∧ t x = 1} :=
  rfl

/-- The first copy of a chain of paths. -/
def leftChain (s : (Chains a b).obj d) : (Chains (lc b) (lc a)).obj d :=
  Chains.push (AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj m) m).toOrderHom.uliftMap
    (revChain s)

/-- The second copy of a chain of paths. -/
def rightChain (s : (Chains a b).obj d) : (Chains (rc a) (rc b)).obj d :=
  Chains.push (AugmentedSimplexCategory.inr' m m).toOrderHom.uliftMap s

/-- The sets of the first copy. -/
theorem leftChain_obj (s : (Chains a b).obj d) (i : Fin (d.unop.len + 1)) :
    ((leftChain s).obj i).I = lc '' (s.obj i).I :=
  Set.image_image _ _ _

/-- The sets of the second copy. -/
theorem rightChain_obj (s : (Chains a b).obj d) (i : Fin (d.unop.len + 1)) :
    ((rightChain s).obj i).I = rc '' (s.obj i).I :=
  rfl

/-- Folding a composite at a vertex marked `0` forgets the first chain. -/
theorem foldChain_comp_of_zero (hc : t c = 0) (hb : t b = 1) (s : (Chains a c).obj d)
    (s' : (Chains c b).obj d) : foldChain t hb (Chains.comp s s') = foldChain t hb s' := by
  refine Chains.ext fun i => ?_
  have h : {x | x ∈ ((Chains.comp s s').obj i).I ∧ t x = 1} =
      {x | x ∈ (s'.obj i).I ∧ t x = 1} := by
    ext x
    refine ⟨fun hx => ⟨hx.1.resolve_left fun hs => ?_, hx.2⟩, fun hx => ⟨Or.inr hx.1, hx.2⟩⟩
    have := t.monotone ((s.obj i).le_right x hs)
    rw [hx.2, hc] at this
    exact absurd this (by decide)
  rw [foldChain_obj, foldChain_obj, h]

/-- Folding a composite at a vertex marked `1` composes with the second chain on both sides. -/
theorem foldChain_comp_of_one (hc : t c = 1) (hb : t b = 1) (s : (Chains a c).obj d)
    (s' : (Chains c b).obj d) : foldChain t hb (Chains.comp s s') =
      Chains.comp (leftChain s') (Chains.comp (foldChain t hc s) (rightChain s')) := by
  refine Chains.ext fun i => ?_
  have h : {x | x ∈ ((Chains.comp s s').obj i).I ∧ t x = 1} =
      {x | x ∈ (s.obj i).I ∧ t x = 1} ∪ (s'.obj i).I := by
    ext x
    refine ⟨fun hx => hx.1.imp (fun h => ⟨h, hx.2⟩) id, ?_⟩
    rintro (hx | hx)
    · exact ⟨Or.inl hx.1, hx.2⟩
    · refine ⟨Or.inr hx, le_antisymm (Fin.le_last _) ?_⟩
      exact hc.symm.le.trans (t.monotone ((s'.obj i).left_le x hx))
  rw [foldChain_obj, h, Chains.comp_obj, Chains.comp_obj, leftChain_obj, rightChain_obj,
    foldChain_obj, Set.image_union, Set.image_union]
  ext x
  simp only [Set.mem_union]
  tauto

/-- The first copy of an identity chain. -/
theorem leftChain_id (a : ULift.{v} (Fin (m.len + 1))) (d : SimplexCategoryᵒᵖ) :
    leftChain (Chains.id a d) = Chains.id (lc a) d :=
  Chains.ext fun i => by rw [leftChain_obj, Chains.id_obj, Chains.id_obj, Set.image_singleton]

/-- The second copy of an identity chain. -/
theorem rightChain_id (a : ULift.{v} (Fin (m.len + 1))) (d : SimplexCategoryᵒᵖ) :
    rightChain (Chains.id a d) = Chains.id (rc a) d :=
  Chains.ext fun i => by rw [rightChain_obj, Chains.id_obj, Chains.id_obj, Set.image_singleton]

/-- The first copy of a composite chain. -/
theorem leftChain_comp (s : (Chains a c).obj d) (s' : (Chains c b).obj d) :
    leftChain (Chains.comp s s') = Chains.comp (leftChain s') (leftChain s) :=
  Chains.ext fun i => by
    rw [leftChain_obj, Chains.comp_obj, Chains.comp_obj, leftChain_obj, leftChain_obj,
      Set.image_union, Set.union_comm]

/-- The second copy of a composite chain. -/
theorem rightChain_comp (s : (Chains a c).obj d) (s' : (Chains c b).obj d) :
    rightChain (Chains.comp s s') = Chains.comp (rightChain s) (rightChain s') :=
  Chains.ext fun i => by
    rw [rightChain_obj, Chains.comp_obj, Chains.comp_obj, rightChain_obj, rightChain_obj,
      Set.image_union]

end Chains

section Cone

variable {C : Type (v + 1)} [Category.{v} C] [SimplicialCategory C]

/-- A point followed by composition on both sides is the point of the composite. -/
theorem sComp_pointSimplex_twoSided (Z : SSet.{v}) {S S' T T' : C} {d : SimplexCategoryᵒᵖ}
    (x : (sHom S T).obj d) (f : (sHom S' S).obj d) (g : (sHom T T').obj d) :
    sComp (SSet.pointSimplex (Z := Z) x) (twoSided f g) =
      SSet.pointSimplex (sComp f (sComp x g)) := by
  refine Functor.functorHom_ext fun c φ => ?_
  ext z
  change sComp ((sHom S' S).map φ f) (sComp ((sHom S T).map φ x) ((sHom T T').map φ g)) =
    (sHom S' T').map φ (sComp f (sComp x g))
  rw [sComp_map, sComp_map]

variable [∀ X Y : C, KanComplex (sHom X Y)]
  (Z : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y) {m : SimplexCategory}

/-- A simplex of twisted arrows with a mark on its vertices, as a coherent diagram of spaces: the
vertices marked `0` go to `Z`, a vertex marked `1` to the space of maps between its two copies, and
a path from the first to the second part to the value of the simplex on the folded path. -/
def coneDiagram (ρ : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin ((SimplexCategory.edgewise.obj m).len + 1)))) C)
    (t : ULift.{v} (Fin (m.len + 1)) →o Fin 2) :
    Diagram fun a => BottomTransfer.bottomObj Z (t a) (homKan (ρ.obj ⟨lc a⟩) (ρ.obj ⟨rc a⟩)) where
  app a b d s := (BottomTransfer.self Z).bottomApp (t a) (t b)
    (t.monotone (SimplicialThickening.Path.le ((s : ComposableArrows _ _).obj 0)))
    (fun _ hb _ => SSet.pointSimplex (Z := Z.obj)
      ((ρ.map ⟨lc b⟩ ⟨rc b⟩).app d (foldChain t hb s)))
    (fun _ _ => twoSided ((ρ.map ⟨lc b⟩ ⟨lc a⟩).app d (leftChain s))
      ((ρ.map ⟨rc a⟩ ⟨rc b⟩).app d (rightChain s)))
  app_map a b d d' θ s := by
    refine (BottomTransfer.self Z).bottomApp_map (t a) (t b) _ θ _ _ _ _ (fun _ hb _ => ?_)
      fun _ _ => ?_
    · exact (congrArg SSet.pointSimplex (NatTrans.naturality_apply (ρ.map ⟨lc b⟩ ⟨rc b⟩) θ
        (foldChain t hb s))).trans (SSet.pointSimplex_map θ _).symm
    · exact Eq.trans (congrArg₂ twoSided
        (NatTrans.naturality_apply (ρ.map ⟨lc b⟩ ⟨lc a⟩) θ (leftChain s))
        (NatTrans.naturality_apply (ρ.map ⟨rc a⟩ ⟨rc b⟩) θ (rightChain s))) (twoSided_map θ _ _)
  app_id a d := (BottomTransfer.self Z).bottomApp_id _ _ _ fun _ _ => by
    rw [leftChain_id, rightChain_id, map_app_id, map_app_id]
    exact twoSided_id _ _ d
  app_comp a c b d s s' := by
    refine (BottomTransfer.self Z).bottomApp_comp _ _ _
      (t.monotone (SimplicialThickening.Path.le ((s : ComposableArrows _ _).obj 0)))
      (t.monotone (SimplicialThickening.Path.le ((s' : ComposableArrows _ _).obj 0)))
      _ _ _ _ _ _ (fun _ hc hb _ => ?_) (fun _ hc hb _ => ?_) fun _ _ _ => ?_
    · rw [foldChain_comp_of_zero t hc hb]
    · rw [foldChain_comp_of_one t hc hb, map_app_comp, map_app_comp]
      exact (sComp_pointSimplex_twoSided Z.obj _ _ _).symm
    · rw [leftChain_comp, rightChain_comp, map_app_comp, map_app_comp]
      exact twoSided_comp _ _ _ _

/-- The value of the diagram on a chain of paths, with its source and target: over `0`. -/
theorem coneDiagram_sigma_zero (ρ : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin ((SimplexCategory.edgewise.obj m).len + 1)))) C)
    (t : ULift.{v} (Fin (m.len + 1)) →o Fin 2) {a b : ULift.{v} (Fin (m.len + 1))}
    {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) (hb : t b = 0) :
    (⟨_, _, (coneDiagram Z ρ t).app a b d s⟩ :
      Σ A B : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y, (sHom A B).obj d) =
      ⟨Z, Z, sId Z d⟩ := by
  have hab : t a ≤ t b :=
    t.monotone (SimplicialThickening.Path.le ((s : ComposableArrows _ _).obj 0))
  exact (BottomTransfer.self Z).sigma_bottomApp_zero
    (le_antisymm (hb ▸ hab) (Fin.zero_le _)) hb hab _ _

/-- The value of the diagram on a chain of paths from `0` to `1`. -/
theorem coneDiagram_sigma_zero_one (ρ : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin ((SimplexCategory.edgewise.obj m).len + 1)))) C)
    (t : ULift.{v} (Fin (m.len + 1)) →o Fin 2) {a b : ULift.{v} (Fin (m.len + 1))}
    {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) (ha : t a = 0) (hb : t b = 1) :
    (⟨_, _, (coneDiagram Z ρ t).app a b d s⟩ :
      Σ A B : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y, (sHom A B).obj d) =
      ⟨Z, homKan (ρ.obj ⟨lc b⟩) (ρ.obj ⟨rc b⟩), SSet.pointSimplex (Z := Z.obj)
        ((ρ.map ⟨lc b⟩ ⟨rc b⟩).app d (foldChain t hb s))⟩ :=
  (BottomTransfer.self Z).sigma_bottomApp_zero_one ha hb _ _ _

/-- The value of the diagram on a chain of paths over `1`. -/
theorem coneDiagram_sigma_one (ρ : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin ((SimplexCategory.edgewise.obj m).len + 1)))) C)
    (t : ULift.{v} (Fin (m.len + 1)) →o Fin 2) {a b : ULift.{v} (Fin (m.len + 1))}
    {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) (ha : t a = 1) (hb : t b = 1) :
    (⟨_, _, (coneDiagram Z ρ t).app a b d s⟩ :
      Σ A B : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y, (sHom A B).obj d) =
      ⟨homKan (ρ.obj ⟨lc a⟩) (ρ.obj ⟨rc a⟩), homKan (ρ.obj ⟨lc b⟩) (ρ.obj ⟨rc b⟩),
        twoSided ((ρ.map ⟨lc b⟩ ⟨lc a⟩).app d (leftChain s))
          ((ρ.map ⟨rc a⟩ ⟨rc b⟩).app d (rightChain s))⟩ :=
  (BottomTransfer.self Z).sigma_bottomApp_one ha hb _ _ _

/-- The mark that the second factor gives to the vertices of a simplex. -/
abbrev mark {X : SSet.{v + 1}} {d : SimplexCategoryᵒᵖ} (x : (X ⊗ Δ[1] : SSet.{v + 1}).obj d) :
    ULift.{v} (Fin (d.unop.len + 1)) →o Fin 2 :=
  thr (CartesianMonoidalCategory.snd X Δ[1]) x

variable (C) in
/-- The homotopy from the constant functor at `Z` to the functor that takes a twisted arrow to the
space of maps from its source to its target, by constant maps at the twisted arrows. -/
def twistedCone : edgewiseSubdivision.obj (SimplicialNerve C) ⊗ Δ[1] ⟶
    infinityCategoryOfSpaces.{v} where
  app d := ↾fun x => (coneDiagram Z (m := d.unop) x.1 (mark x)).toFunctor
  naturality d d' θ := by
    ext x
    let ρ : EnrichedFunctor SSet.{v} (SimplicialThickening
      (ULift.{v} (Fin ((SimplexCategory.edgewise.obj d.unop).len + 1)))) C := x.1
    let g : ULift.{v} (Fin (d'.unop.len + 1)) →o ULift.{v} (Fin (d.unop.len + 1)) :=
      θ.unop.toOrderHom.uliftMap
    let g' : ULift.{v} (Fin ((SimplexCategory.edgewise.obj d'.unop).len + 1)) →o
        ULift.{v} (Fin ((SimplexCategory.edgewise.obj d.unop).len + 1)) :=
      (SimplexCategory.edgewise.map θ.unop).toOrderHom.uliftMap
    have hl : ∀ a, g' (lc a) = lc (g a) := fun a =>
      ULift.ext _ _ (SimplexCategory.edgewise_map_leftCopy θ.unop a.down)
    have hr : ∀ a, g' (rc a) = rc (g a) := fun a =>
      ULift.ext _ _ (SimplexCategory.edgewise_map_rightCopy θ.unop a.down)
    have hm : ∀ a, mark ((edgewiseSubdivision.obj (SimplicialNerve C) ⊗ Δ[1] :
        SSet.{v + 1}).map θ x) a = mark x (g a) := fun a =>
      DFunLike.congr_fun (thr_map.{v, v + 1, v}
        (CartesianMonoidalCategory.snd (edgewiseSubdivision.obj (SimplicialNerve C)) Δ[1]) θ x) a
    refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ e s => ?_
    rcases Fin.exists_fin_two.1 ⟨mark x (g b), rfl⟩ with hb | hb
    · exact (coneDiagram_sigma_zero Z _ _ s ((hm b).trans hb)).trans
        (coneDiagram_sigma_zero Z ρ (mark x) (Chains.push g s) hb).symm
    rcases Fin.exists_fin_two.1 ⟨mark x (g a), rfl⟩ with ha | ha
    · refine (coneDiagram_sigma_zero_one Z _ _ s ((hm a).trans ha) ((hm b).trans hb)).trans
        (Eq.trans ?_ (coneDiagram_sigma_zero_one Z ρ (mark x) (Chains.push g s) ha hb).symm)
      refine congrArg (fun w : Σ X Y : C, (sHom X Y).obj e =>
        (⟨Z, homKan w.1 w.2.1, SSet.pointSimplex (Z := Z.obj) w.2.2⟩ :
          Σ A B : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y,
            (sHom A B).obj e)) (map_app_sigma_congr ρ (foldChain (mark x) hb (Chains.push g s))
          (Chains.push g' (foldChain (mark ((edgewiseSubdivision.obj (SimplicialNerve C) ⊗ Δ[1] :
            SSet.{v + 1}).map θ x)) ((hm b).trans hb) s)) (hl b) (hr b) fun i => ?_)
      have hs : g '' {z | z ∈ (s.obj i).I ∧ mark ((edgewiseSubdivision.obj (SimplicialNerve C) ⊗
          Δ[1] : SSet.{v + 1}).map θ x) z = 1} =
          {y | y ∈ ((Chains.push g s).obj i).I ∧ mark x y = 1} := by
        ext y
        constructor
        · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
          exact ⟨⟨z, hz, rfl⟩, (hm z).symm.trans hz'⟩
        · rintro ⟨⟨z, hz, rfl⟩, hz'⟩
          exact ⟨z, ⟨hz, (hm z).trans hz'⟩, rfl⟩
      rw [Chains.push_obj, foldChain_obj, foldChain_obj, ← hs, Set.image_union, Set.image_image,
        Set.image_image, Set.image_image, Set.image_image]
      exact congrArg₂ (· ∪ ·) (Set.image_congr fun t _ => hl t) (Set.image_congr fun t _ => hr t)
    · refine (coneDiagram_sigma_one Z _ _ s ((hm a).trans ha) ((hm b).trans hb)).trans
        (Eq.trans ?_ (coneDiagram_sigma_one Z ρ (mark x) (Chains.push g s) ha hb).symm)
      have h₁ := map_app_sigma_congr ρ (leftChain (Chains.push g s)) (Chains.push g' (leftChain s))
        (hl b) (hl a) fun i => by
          rw [Chains.push_obj, leftChain_obj, leftChain_obj, Chains.push_obj, Set.image_image,
            Set.image_image]
          exact Set.image_congr fun t _ => hl t
      have h₂ := map_app_sigma_congr ρ (rightChain (Chains.push g s))
        (Chains.push g' (rightChain s)) (hr a) (hr b) fun i => by
          rw [Chains.push_obj, rightChain_obj, rightChain_obj, Chains.push_obj, Set.image_image,
            Set.image_image]
          exact Set.image_congr fun t _ => hr t
      exact congrArg₂ (fun w w' : Σ X Y : C, (sHom X Y).obj e =>
        (⟨homKan w.2.1 w'.1, homKan w.1 w'.2.1, twoSided w.2.2 w'.2.2⟩ :
          Σ A B : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y,
            (sHom A B).obj e)) h₁ h₂

/-- The homotopy starts at the constant functor. -/
theorem ι₀_twistedCone : ι₀ ≫ twistedCone C Z = SSet.const (vertexOf Z) := by
  ext d ρ
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ e s => ?_
  exact (coneDiagram_sigma_zero (m := d.unop) Z ρ (mark (ι₀.app d ρ)) s rfl).trans
    (vertexOf_sigma Z _ _
      (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap s)).symm

/-- The homotopy ends at the spaces of maps from the source to the target. -/
theorem ι₁_twistedCone :
    ι₁ ≫ twistedCone C Z = (SimplicialNerve C).twistedDiagonal ≫ homNerve C := by
  ext d ρ
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ e s => ?_
  exact coneDiagram_sigma_one (m := d.unop) Z ρ (mark (ι₁.app d ρ)) s rfl rfl

end Cone

end FurtherNotions.YonedaRigid
