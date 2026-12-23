import Canon.Lemmas.InfinityCat.CatLimits.StrictCone
import Canon.Lemmas.InfinityCat.CoherentApexNerve
import Canon.Lemmas.InfinityCat.CoherentExtension
import Canon.Lemmas.InfinityCat.FamilyValues

/-!
# Gluing a simplicial functor to a diagram along a cone

Let `J` be a finite linear order cut into a lower and an upper part, `x` a simplicial functor on
the thickening of a linear order that contains `J` and has a further element `t` above it, `q` a
simplicial functor on the thickening of `J`, and let values on the chains of paths from a new
least element to `J` give a cone from `x t` over `q`. The glued functor is `x` on the lower part and
`q` on the upper one; a path that crosses the cut goes by `x` from its lower part to `t` and by the
cone from there along its upper part.

## Main definitions and results

* `CoherentNerve.ConeJoin`: the data of a gluing; `CoherentNerve.ConeJoin.functor`: the glued
  simplicial functor.
* `CoherentNerve.ConeJoin.functor_comap`: gluing commutes with monotone maps.
* `CoherentNerve.ConeJoin.functor_of_zero`, `CoherentNerve.ConeJoin.functor_of_one`: the glued
  functor on either side of the cut.
-/

universe v u

open CategoryTheory SimplicialCategory MonoidalCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A simplex of a mapping object with its target replaced by an equal object. -/
def castTarget {A B B' : C} (h : B = B') {d : SimplexCategoryᵒᵖ} (w : (sHom A B).obj d) :
    (sHom A B').obj d :=
  h ▸ w

theorem castTarget_map {A B B' : C} (h : B = B') {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (w : (sHom A B).obj d) :
    castTarget h ((sHom A B).map θ w) = (sHom A B').map θ (castTarget h w) := by
  subst h
  rfl

theorem castTarget_sComp {A B D D' : C} (h : D = D') {d : SimplexCategoryᵒᵖ}
    (v : (sHom A B).obj d) (w : (sHom B D).obj d) :
    castTarget h (sComp v w) = sComp v (castTarget h w) := by
  subst h
  rfl

theorem sigma_castTarget {A B B' : C} (h : B = B') {d : SimplexCategoryᵒᵖ}
    (w : (sHom A B).obj d) :
    (⟨A, B', castTarget h w⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨A, B, w⟩ := by
  subst h
  rfl

variable {J J' K K' : Type v} [LinearOrder J] [LinearOrder J'] [LinearOrder K] [LinearOrder K']

/-- The data for gluing a simplicial functor on `J'` to one on `J` along a cone from the value
of the first at the element `top`, above the image of `J`. -/
structure ConeJoin (C : Type u) [Category.{v} C] [SimplicialCategory C] (J J' : Type v)
    [LinearOrder J] [LinearOrder J'] where
  /-- The functor used below the cut. -/
  src : EnrichedFunctor SSet.{v} (SimplicialThickening J') C
  /-- The functor used above the cut. -/
  tgt : EnrichedFunctor SSet.{v} (SimplicialThickening J) C
  /-- The elements of `J` in `J'`. -/
  incl : J →o J'
  /-- The element of `J'` above those of `J`. -/
  top : J'
  incl_le : ∀ j, incl j ≤ top
  /-- The cut. -/
  cut : J →o Fin 2
  /-- The apex of the cone. -/
  apex : C
  apex_eq : src.obj ⟨top⟩ = apex
  /-- The values of the cone on the chains to `j`. -/
  cone : ∀ (j : J) {d : SimplexCategoryᵒᵖ}, (Chains (⊥ : WithBot J) ↑j).obj d →
    (sHom apex (tgt.obj ⟨j⟩)).obj d
  cone_map : ∀ (j : J) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (s : (Chains (⊥ : WithBot J) ↑j).obj d),
    cone j ((Chains _ _).map θ s) = (sHom apex (tgt.obj ⟨j⟩)).map θ (cone j s)
  cone_comp : ∀ (i j : J) {d : SimplexCategoryᵒᵖ} (s : (Chains (⊥ : WithBot J) ↑i).obj d)
    (w : (Chains i j).obj d),
    cone j (Chains.comp s (Chains.push WithBot.coeOrderHom.toOrderHom w)) =
      sComp (cone i s) ((tgt.map ⟨i⟩ ⟨j⟩).app d w)

namespace ConeJoin

variable (D : ConeJoin C J J')

/-- The lower part of a path from `a`, pushed to `J'`, with the top element added. -/
def lowerFunctor {a : J} (ha : D.cut a = 0) (b : J) :
    (SimplicialThickening.mk a ⟶ SimplicialThickening.mk b) ⥤
      (SimplicialThickening.mk (D.incl a) ⟶ SimplicialThickening.mk D.top) where
  obj I :=
    { I := D.incl '' {k | k ∈ I.I ∧ D.cut k = 0} ∪ {D.top}
      left := Or.inl ⟨a, ⟨I.left, ha⟩, rfl⟩
      right := Or.inr rfl
      left_le := fun k hk => by
        rcases hk with ⟨y, hy, rfl⟩ | rfl
        · exact D.incl.monotone (I.left_le y hy.1)
        · exact D.incl_le a
      le_right := fun k hk => by
        rcases hk with ⟨y, -, rfl⟩ | rfl
        · exact D.incl_le y
        · exact le_rfl }
  map f := ⟨⟨⟨Set.union_subset_union
    (Set.image_mono fun _ hx => ⟨f.1.1.1 hx.1, hx.2⟩) subset_rfl⟩⟩⟩

/-- The lower part of a chain of paths from `a`, with the top element added. -/
def lowerPart {a b : J} (ha : D.cut a = 0) {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    (Chains (D.incl a) D.top).obj d :=
  s ⋙ D.lowerFunctor ha b

theorem lowerPart_obj {a b : J} (ha : D.cut a = 0) {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) (i : Fin (d.unop.len + 1)) :
    ((D.lowerPart ha s).obj i).I = D.incl '' {k | k ∈ (s.obj i).I ∧ D.cut k = 0} ∪ {D.top} :=
  rfl

/-- The upper part of a path to `b`, with a least element added. -/
def upperFunctor (a : J) {b : J} (hb : D.cut b = 1) :
    (SimplicialThickening.mk a ⟶ SimplicialThickening.mk b) ⥤
      (SimplicialThickening.mk (⊥ : WithBot J) ⟶ SimplicialThickening.mk (↑b : WithBot J)) where
  obj I :=
    { I := WithBot.some '' {k | k ∈ I.I ∧ D.cut k = 1} ∪ {⊥}
      left := Or.inr rfl
      right := Or.inl ⟨b, ⟨I.right, hb⟩, rfl⟩
      left_le := fun k _ => bot_le
      le_right := fun k hk => by
        rcases hk with ⟨y, hy, rfl⟩ | rfl
        · exact WithBot.coe_le_coe.2 (I.le_right y hy.1)
        · exact bot_le }
  map f := ⟨⟨⟨Set.union_subset_union
    (Set.image_mono fun _ hx => ⟨f.1.1.1 hx.1, hx.2⟩) subset_rfl⟩⟩⟩

/-- The upper part of a chain of paths to `b`, with a least element added. -/
def upperPart {a b : J} (hb : D.cut b = 1) {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    (Chains (⊥ : WithBot J) ↑b).obj d :=
  s ⋙ D.upperFunctor a hb

theorem upperPart_obj {a b : J} (hb : D.cut b = 1) {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) (i : Fin (d.unop.len + 1)) :
    ((D.upperPart hb s).obj i).I = WithBot.some '' {k | k ∈ (s.obj i).I ∧ D.cut k = 1} ∪ {⊥} :=
  rfl

/-- The lower part of a composite with middle below the cut. -/
theorem lowerPart_comp_of_zero {a c b : J} (ha : D.cut a = 0) (hc : D.cut c = 0)
    {d : SimplexCategoryᵒᵖ} (s : (Chains a c).obj d) (t : (Chains c b).obj d) :
    D.lowerPart ha (Chains.comp s t) =
      Chains.comp (Chains.push D.incl s) (D.lowerPart hc t) := by
  refine Chains.ext fun i => ?_
  rw [lowerPart_obj, Chains.comp_obj, Chains.comp_obj, Chains.push_obj, lowerPart_obj,
    ← Set.union_assoc, ← Set.image_union]
  refine congrArg (fun S => D.incl '' S ∪ {D.top}) (Set.ext fun k => ⟨?_, ?_⟩)
  · rintro ⟨hk | hk, h0⟩
    · exact Or.inl hk
    · exact Or.inr ⟨hk, h0⟩
  · rintro (hk | ⟨hk, h0⟩)
    · exact ⟨Or.inl hk,
        le_antisymm (hc ▸ D.cut.monotone ((s.obj i).le_right k hk)) (Fin.zero_le _)⟩
    · exact ⟨Or.inr hk, h0⟩

/-- The upper part of a composite with middle below the cut. -/
theorem upperPart_comp_of_zero {a c b : J} (hb : D.cut b = 1) (hc : D.cut c = 0)
    {d : SimplexCategoryᵒᵖ} (s : (Chains a c).obj d) (t : (Chains c b).obj d) :
    D.upperPart hb (Chains.comp s t) = D.upperPart hb t := by
  refine Chains.ext fun i => ?_
  rw [upperPart_obj, Chains.comp_obj, upperPart_obj]
  refine congrArg (fun S => WithBot.some '' S ∪ {⊥}) (Set.ext fun k => ⟨?_, ?_⟩)
  · rintro ⟨hk | hk, h1⟩
    · exact absurd (D.cut.monotone ((s.obj i).le_right k hk)) (by rw [h1, hc]; decide)
    · exact ⟨hk, h1⟩
  · exact fun hk => ⟨Or.inr hk.1, hk.2⟩

/-- The lower part of a composite with middle above the cut. -/
theorem lowerPart_comp_of_one {a c b : J} (ha : D.cut a = 0) (hc : D.cut c = 1)
    {d : SimplexCategoryᵒᵖ} (s : (Chains a c).obj d) (t : (Chains c b).obj d) :
    D.lowerPart ha (Chains.comp s t) = D.lowerPart ha s := by
  refine Chains.ext fun i => ?_
  rw [lowerPart_obj, Chains.comp_obj, lowerPart_obj]
  refine congrArg (fun S => D.incl '' S ∪ {D.top}) (Set.ext fun k => ⟨?_, ?_⟩)
  · rintro ⟨hk | hk, h0⟩
    · exact ⟨hk, h0⟩
    · exact absurd (D.cut.monotone ((t.obj i).left_le k hk)) (by rw [h0, hc]; decide)
  · exact fun hk => ⟨Or.inl hk.1, hk.2⟩

/-- The upper part of a composite with middle above the cut. -/
theorem upperPart_comp_of_one {a c b : J} (hb : D.cut b = 1) (hc : D.cut c = 1)
    {d : SimplexCategoryᵒᵖ} (s : (Chains a c).obj d) (t : (Chains c b).obj d) :
    D.upperPart hb (Chains.comp s t) =
      Chains.comp (D.upperPart hc s) (Chains.push WithBot.coeOrderHom.toOrderHom t) := by
  refine Chains.ext fun i => ?_
  change WithBot.some '' {k | k ∈ (s.obj i).I ∪ (t.obj i).I ∧ D.cut k = 1} ∪ {⊥} =
    (WithBot.some '' {k | k ∈ (s.obj i).I ∧ D.cut k = 1} ∪ {⊥}) ∪ WithBot.some '' (t.obj i).I
  rw [Set.union_right_comm, ← Set.image_union]
  refine congrArg (fun S => S ∪ {⊥}) ?_
  refine congrArg (WithBot.some '' ·) (Set.ext fun k => ⟨?_, ?_⟩)
  · rintro ⟨hk | hk, h1⟩
    · exact Or.inl ⟨hk, h1⟩
    · exact Or.inr hk
  · rintro (⟨hk, h1⟩ | hk)
    · exact ⟨Or.inl hk, h1⟩
    · exact ⟨Or.inr hk,
        le_antisymm (Fin.le_last _) (hc ▸ D.cut.monotone ((t.obj i).left_le k hk))⟩

/-- The objects of the glued functor. -/
def obj (ε : Fin 2) (j : J) : C :=
  match ε with
  | 0 => D.src.obj ⟨D.incl j⟩
  | 1 => D.tgt.obj ⟨j⟩

/-- The values of the glued functor. -/
noncomputable def app : ∀ (ε ε' : Fin 2), ε ≤ ε' → ∀ {a b : J}, D.cut a = ε → D.cut b = ε' →
    ∀ {d : SimplexCategoryᵒᵖ}, (Chains a b).obj d → (sHom (D.obj ε a) (D.obj ε' b)).obj d
  | 0, 0, _, _, _, _, _, _, s => (D.src.map ⟨_⟩ ⟨_⟩).app _ (Chains.push D.incl s)
  | 0, 1, _, _, _, ha, hb, _, s =>
    sComp (castTarget D.apex_eq ((D.src.map ⟨_⟩ ⟨_⟩).app _ (D.lowerPart ha s)))
      (D.cone _ (D.upperPart hb s))
  | 1, 0, h, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, _, _, _, _, _, _, s => (D.tgt.map ⟨_⟩ ⟨_⟩).app _ s

theorem app_map : ∀ (ε ε' : Fin 2) (hle : ε ≤ ε') {a b : J} (ha : D.cut a = ε)
    (hb : D.cut b = ε') {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s : (Chains a b).obj d),
    D.app ε ε' hle ha hb ((Chains a b).map θ s) =
      (sHom (D.obj ε a) (D.obj ε' b)).map θ (D.app ε ε' hle ha hb s)
  | 0, 0, _, _, _, _, _, _, _, θ, s => by
    change (D.src.map _ _).app _ (Chains.push D.incl ((Chains _ _).map θ s)) = _
    rw [show Chains.push D.incl ((Chains _ _).map θ s) =
      (Chains _ _).map θ (Chains.push D.incl s) from Chains.ext fun _ => rfl]
    exact NatTrans.naturality_apply (D.src.map _ _) θ _
  | 0, 1, _, _, _, ha, hb, _, _, θ, s => by
    change sComp (castTarget D.apex_eq ((D.src.map _ _).app _
      ((Chains _ _).map θ (D.lowerPart ha s))))
        (D.cone _ ((Chains _ _).map θ (D.upperPart hb s))) = _
    rw [D.cone_map, NatTrans.naturality_apply (D.src.map _ _) θ, castTarget_map, ← sComp_map]
    rfl
  | 1, 0, h, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, _, _, _, _, _, _, _, θ, s => NatTrans.naturality_apply (D.tgt.map _ _) θ s

theorem app_id : ∀ (ε : Fin 2) {a : J} (ha : D.cut a = ε) (d : SimplexCategoryᵒᵖ),
    D.app ε ε le_rfl ha ha (Chains.id a d) = sId (D.obj ε a) d
  | 0, a, _, d => by
    change (D.src.map _ _).app d (Chains.push D.incl (Chains.id a d)) = _
    rw [Chains.eq_id (Chains.push D.incl (Chains.id a d))]
    exact map_app_id D.src _ d
  | 1, a, _, d => map_app_id D.tgt a d

theorem app_comp : ∀ (ε₁ ε₂ ε₃ : Fin 2) (h₁₂ : ε₁ ≤ ε₂) (h₂₃ : ε₂ ≤ ε₃) {a c b : J}
    (ha : D.cut a = ε₁) (hc : D.cut c = ε₂) (hb : D.cut b = ε₃) {d : SimplexCategoryᵒᵖ}
    (s : (Chains a c).obj d) (t : (Chains c b).obj d),
    D.app ε₁ ε₃ (h₁₂.trans h₂₃) ha hb (Chains.comp s t) =
      sComp (D.app ε₁ ε₂ h₁₂ ha hc s) (D.app ε₂ ε₃ h₂₃ hc hb t)
  | 0, 0, 0, _, _, _, _, _, _, _, _, _, s, t => by
    change (D.src.map _ _).app _ (Chains.push D.incl (Chains.comp s t)) = _
    rw [show Chains.push D.incl (Chains.comp s t) =
      Chains.comp (Chains.push D.incl s) (Chains.push D.incl t) from
        Chains.ext fun i => by
          rw [Chains.push_obj, Chains.comp_obj, Chains.comp_obj, Set.image_union]
          rfl]
    exact map_app_comp D.src _ _
  | 0, 0, 1, _, _, _, _, _, ha, hc, hb, _, s, t => by
    change sComp (castTarget D.apex_eq ((D.src.map _ _).app _ (D.lowerPart ha _)))
      (D.cone _ (D.upperPart hb _)) = sComp _ (sComp _ _)
    rw [D.lowerPart_comp_of_zero ha hc, D.upperPart_comp_of_zero hb hc, map_app_comp,
      castTarget_sComp, sComp_assoc]
    rfl
  | 0, 1, 1, _, _, _, _, _, ha, hc, hb, _, s, t => by
    change sComp (castTarget D.apex_eq ((D.src.map _ _).app _ (D.lowerPart ha _)))
      (D.cone _ (D.upperPart hb _)) = sComp (sComp _ _) _
    rw [D.lowerPart_comp_of_one ha hc, D.upperPart_comp_of_one hb hc]
    exact (congrArg (sComp _) (D.cone_comp _ _ (D.upperPart hc s) t)).trans
      (sComp_assoc _ _ _).symm
  | 1, 1, 1, _, _, _, _, _, _, _, _, _, s, t => map_app_comp D.tgt s t
  | 0, 1, 0, _, h, _, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 0, _, h, _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, 0, _, h, _, _, _, _, _, _, _, _, _ => absurd h (by decide)

/-- The glued diagram. -/
noncomputable def diagram : Diagram fun j => D.obj (D.cut j) j where
  app _ _ _ s := D.app _ _ (D.cut.monotone (Chains.le_of_chain s)) rfl rfl s
  app_map _ _ _ _ θ s := D.app_map _ _ (D.cut.monotone (Chains.le_of_chain s)) rfl rfl θ s
  app_id _ d := D.app_id _ rfl d
  app_comp _ _ _ _ s t := D.app_comp _ _ _ (D.cut.monotone (Chains.le_of_chain s))
    (D.cut.monotone (Chains.le_of_chain t)) rfl rfl rfl s t

/-- The glued simplicial functor. -/
noncomputable def functor : EnrichedFunctor SSet.{v} (SimplicialThickening J) C :=
  D.diagram.toFunctor

/-- A value of the glued functor, computed at given sides of the cut. -/
theorem functor_sigma (a b : J) {ε ε' : Fin 2} (hle : ε ≤ ε') (ha : D.cut a = ε)
    (hb : D.cut b = ε') {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    (⟨D.functor.obj ⟨a⟩, D.functor.obj ⟨b⟩, (D.functor.map ⟨a⟩ ⟨b⟩).app d s⟩ :
        Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, D.app ε ε' hle ha hb s⟩ := by
  subst ha hb
  rfl

/-- Gluing commutes with monotone maps, if all the data do. -/
theorem functor_comap (D' : ConeJoin C K K') (g : K →o J) (g' : K' →o J')
    (hincl : ∀ k, g' (D'.incl k) = D.incl (g k)) (htop : g' D'.top = D.top)
    (hcut : ∀ k, D'.cut k = D.cut (g k))
    (hsrc : ∀ (a b : K') (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
      (⟨D'.src.obj ⟨a⟩, D'.src.obj ⟨b⟩, (D'.src.map ⟨a⟩ ⟨b⟩).app d s⟩ :
          Σ X Y : C, (sHom X Y).obj d) =
        ⟨D.src.obj ⟨g' a⟩, D.src.obj ⟨g' b⟩,
          (D.src.map ⟨g' a⟩ ⟨g' b⟩).app d (Chains.push g' s)⟩)
    (htgt : ∀ (a b : K) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
      (⟨D'.tgt.obj ⟨a⟩, D'.tgt.obj ⟨b⟩, (D'.tgt.map ⟨a⟩ ⟨b⟩).app d s⟩ :
          Σ X Y : C, (sHom X Y).obj d) =
        ⟨D.tgt.obj ⟨g a⟩, D.tgt.obj ⟨g b⟩, (D.tgt.map ⟨g a⟩ ⟨g b⟩).app d (Chains.push g s)⟩)
    (hcone : ∀ (b : K) (d : SimplexCategoryᵒᵖ) (s : (Chains (⊥ : WithBot K) ↑b).obj d),
      (⟨D'.apex, D'.tgt.obj ⟨b⟩, D'.cone b s⟩ : Σ X Y : C, (sHom X Y).obj d) =
        ⟨D.apex, D.tgt.obj ⟨g b⟩, D.cone (g b) (Chains.push g.withBotMap s)⟩) :
    D'.functor = (SimplicialThickening.functor g).comp SSet D.functor := by
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d s => ?_
  change (⟨D'.functor.obj ⟨a⟩, D'.functor.obj ⟨b⟩, (D'.functor.map ⟨a⟩ ⟨b⟩).app d s⟩ :
      Σ X Y : C, (sHom X Y).obj d) =
    ⟨D.functor.obj ⟨g a⟩, D.functor.obj ⟨g b⟩,
      (D.functor.map ⟨g a⟩ ⟨g b⟩).app d (Chains.push g s)⟩
  have hle : D'.cut a ≤ D'.cut b := D'.cut.monotone (Chains.le_of_chain s)
  rcases Fin.exists_fin_two.1 ⟨D'.cut a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.1 ⟨D'.cut b, rfl⟩ with hb | hb
  · rw [D'.functor_sigma a b le_rfl ha hb,
      D.functor_sigma (g a) (g b) le_rfl ((hcut a).symm.trans ha) ((hcut b).symm.trans hb)]
    refine (hsrc _ _ d (Chains.push D'.incl s)).trans ?_
    exact map_app_sigma_congr D.src _ _ (hincl a) (hincl b) fun i => by
      simp only [Chains.push_obj, Set.image_image, hincl]
  · rw [D'.functor_sigma a b (Fin.zero_le _) ha hb,
      D.functor_sigma (g a) (g b) (Fin.zero_le _) ((hcut a).symm.trans ha)
        ((hcut b).symm.trans hb)]
    refine sigma_sComp_congr ?_ ?_
    · refine (sigma_castTarget _ _).trans ((hsrc _ _ d _).trans ?_)
      refine Eq.trans ?_ (sigma_castTarget _ _).symm
      refine map_app_sigma_congr D.src _ _ (hincl a) htop fun i => ?_
      simp only [Chains.push_obj, lowerPart_obj, Set.image_union, Set.image_singleton,
        Set.image_image, htop, hincl]
      refine congrArg (· ∪ {D.top}) (Set.ext fun y => ⟨?_, ?_⟩)
      · rintro ⟨k, ⟨hk, h0⟩, rfl⟩
        exact ⟨g k, ⟨⟨k, hk, rfl⟩, (hcut k).symm.trans h0⟩, rfl⟩
      · rintro ⟨-, ⟨⟨k, hk, rfl⟩, h0⟩, rfl⟩
        exact ⟨k, ⟨hk, (hcut k).trans h0⟩, rfl⟩
    · refine (hcone _ d _).trans (congrArg (fun z => (⟨D.apex, D.tgt.obj ⟨g b⟩, z⟩ :
        Σ X Y : C, (sHom X Y).obj d)) (congrArg (D.cone (g b)) (Chains.ext fun i => ?_)))
      rw [Chains.push_obj, upperPart_obj, upperPart_obj, Set.image_union, Set.image_singleton,
        Set.image_image]
      refine congrArg₂ (· ∪ ·) (Set.ext fun y => ⟨?_, ?_⟩) rfl
      · rintro ⟨k, ⟨hk, h1⟩, rfl⟩
        exact ⟨g k, ⟨⟨k, hk, rfl⟩, (hcut k).symm.trans h1⟩, rfl⟩
      · rintro ⟨-, ⟨⟨k, hk, rfl⟩, h1⟩, rfl⟩
        exact ⟨k, ⟨hk, (hcut k).trans h1⟩, rfl⟩
  · exact absurd hle (by rw [ha, hb]; decide)
  · rw [D'.functor_sigma a b le_rfl ha hb,
      D.functor_sigma (g a) (g b) le_rfl ((hcut a).symm.trans ha) ((hcut b).symm.trans hb)]
    exact htgt a b d s

/-- Below the cut the glued functor is the lower one. -/
theorem functor_of_zero (h : ∀ j, D.cut j = 0) :
    D.functor = (SimplicialThickening.functor D.incl).comp SSet D.src := by
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d s => ?_
  exact D.functor_sigma a b le_rfl (h a) (h b) s

/-- Above the cut the glued functor is the upper one. -/
theorem functor_of_one (h : ∀ j, D.cut j = 1) : D.functor = D.tgt := by
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d s => ?_
  exact D.functor_sigma a b le_rfl (h a) (h b) s

end ConeJoin

end CoherentNerve
