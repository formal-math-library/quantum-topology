import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.InnerAnodyneHomotopy
import Canon.Lemmas.Quasicategory.MapSpace

/-!
# Fully faithful functors of quasicategories

Maps to a quasicategory that agree along an inner anodyne map `i` are homotopic relative to the
source of `i`, so they induce homotopic maps of the mapping spaces of its objects.  Hence it does
not matter in which quasicategories one takes the mapping spaces of a simplicial set, and a functor
of quasicategories is fully faithful exactly when it induces homotopy equivalences of their own
mapping spaces.

## Main results

* `InfinityCat.isFullyFaithful_iff_of_innerAnodyne`
* `InfinityCat.isFullyFaithful_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {A B C D E : SSet.{u}}

/-- The family of arrows of the image of a map into a mapping space is the image of its family
of arrows. -/
theorem arrows_comp_mapSpaceMap (F : C ⟶ D) {x y : C _⦋0⦌} {A : SSet.{u}}
    (g : A ⟶ C.mapSpace x y) :
    mapSpace.arrows (g ≫ mapSpaceMap F x y) = mapSpace.arrows g ≫ F := by
  rw [mapSpace.arrows, mapSpace.arrows, ← MonoidalClosed.uncurry_natural_right]
  congr 1
  exact (Category.assoc _ _ _).trans
    ((congrArg (g ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm)

/-- The map of mapping spaces induced by an identity is the identity. -/
theorem mapSpaceMap_id (x y : C _⦋0⦌) : mapSpaceMap (𝟙 C) x y = 𝟙 (C.mapSpace x y) :=
  mapSpace.hom_ext ((congrArg mapSpace.arrows (Category.id_comp _)).symm.trans
    ((arrows_comp_mapSpaceMap (𝟙 C) (𝟙 _)).trans (Category.comp_id _)))

/-- The map of mapping spaces induced by a composite is the composite of the induced maps. -/
theorem mapSpaceMap_comp (F : A ⟶ B) (G : B ⟶ C) (x y : A _⦋0⦌) :
    mapSpaceMap (F ≫ G) x y = mapSpaceMap F x y ≫ mapSpaceMap G (F.app _ x) (F.app _ y) := by
  refine mapSpace.hom_ext ?_
  have h : ∀ {D : SSet.{u}} (K : A ⟶ D),
      mapSpace.arrows (mapSpaceMap K x y) = mapSpace.arrows (𝟙 _) ≫ K := fun K =>
    (congrArg mapSpace.arrows (Category.id_comp _)).symm.trans (arrows_comp_mapSpaceMap K (𝟙 _))
  refine (h (F ≫ G)).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact ((arrows_comp_mapSpaceMap G (mapSpaceMap F x y)).trans (congrArg (· ≫ G) (h F))).symm

/-- The map of mapping spaces induced by `F`, for objects `p` and `q` that are the images of `x`
and `y`. -/
noncomputable def mapSpaceTo (F : C ⟶ D) {x y : C _⦋0⦌} {p q : D _⦋0⦌} (hp : F.app _ x = p)
    (hq : F.app _ y = q) : C.mapSpace x y ⟶ D.mapSpace p q :=
  mapSpaceMap F x y ≫ eqToHom (by rw [hp, hq])

theorem mapSpaceTo_rfl (F : C ⟶ D) (x y : C _⦋0⦌) :
    mapSpaceTo F (x := x) (y := y) rfl rfl = mapSpaceMap F x y :=
  Category.comp_id _

theorem arrows_comp_mapSpaceTo (F : C ⟶ D) {x y : C _⦋0⦌} {p q : D _⦋0⦌} (hp : F.app _ x = p)
    (hq : F.app _ y = q) (g : A ⟶ C.mapSpace x y) :
    mapSpace.arrows (g ≫ mapSpaceTo F hp hq) = mapSpace.arrows g ≫ F := by
  subst hp hq
  rw [mapSpaceTo_rfl, arrows_comp_mapSpaceMap]

theorem arrows_mapSpaceTo (F : C ⟶ D) {x y : C _⦋0⦌} {p q : D _⦋0⦌} (hp : F.app _ x = p)
    (hq : F.app _ y = q) :
    mapSpace.arrows (mapSpaceTo F hp hq) = mapSpace.arrows (𝟙 (C.mapSpace x y)) ≫ F := by
  rw [← arrows_comp_mapSpaceTo F hp hq, Category.id_comp]

theorem mapSpaceTo_comp (F : C ⟶ D) (G : D ⟶ E) {x y : C _⦋0⦌} {p q : D _⦋0⦌} {r s : E _⦋0⦌}
    (hp : F.app _ x = p) (hq : F.app _ y = q) (hr : G.app _ p = r) (hs : G.app _ q = s) :
    mapSpaceTo F hp hq ≫ mapSpaceTo G hr hs =
      mapSpaceTo (F ≫ G) ((congrArg _ hp).trans hr) ((congrArg _ hq).trans hs) := by
  subst hp hq hr hs
  simp only [mapSpaceTo_rfl]
  exact (mapSpaceMap_comp F G x y).symm

/-- Maps to a quasicategory that agree along an inner anodyne map induce homotopic maps of mapping
spaces. -/
theorem cls_mapSpaceTo_eq [Quasicategory B] [Quasicategory E] {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) {F G : B ⟶ E} (h : i ≫ F = i ≫ G) {x y : A _⦋0⦌}
    {p q : E _⦋0⦌} (hp : F.app _ (i.app _ x) = p) (hq : F.app _ (i.app _ y) = q)
    (hp' : G.app _ (i.app _ x) = p) (hq' : G.app _ (i.app _ y) = q) :
    MapSpace.cls (mapSpaceTo F hp hq) = MapSpace.cls (mapSpaceTo G hp' hq') := by
  obtain ⟨H, hH, hH₀, hH₁⟩ := exists_homotopy_of_innerAnodyne hi h
  let M := B.mapSpace (i.app _ x) (i.app _ y)
  -- the homotopy moves an arrow of `B` by `H`, and `H` does not move its ends
  let a : Δ[1] ⊗ M ⟶ B := mapSpace.arrows (𝟙 M)
  let K : Δ[1] ⊗ (M ⊗ Δ[1]) ⟶ E :=
    lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ a) ≫ H
  have hK : ∀ {X : SSet.{u}} (s : X ⟶ Δ[1]) (m : X ⟶ M) (t : X ⟶ Δ[1]),
      lift s (lift m t) ≫ K = lift t (lift s m ≫ a) ≫ H := fun s m t => by
    simp only [K, comp_lift_assoc, lift_snd_assoc, lift_snd, lift_fst]
  have hend : ∀ (v : Δ[1] _⦋0⦌) (z : A _⦋0⦌) (r : E _⦋0⦌), F.app _ (i.app _ z) = r →
      lift (SSet.const v) (𝟙 M) ≫ a = SSet.const (i.app _ z) →
        lift (SSet.const v) (𝟙 (M ⊗ Δ[1])) ≫ K = SSet.const r := fun v z r hr hz => by
    have e : lift (SSet.const v) (fst M Δ[1]) ≫ a = SSet.const z ≫ i := by
      rw [const_comp, ← comp_const (fst M Δ[1]) (i.app _ z), ← hz, comp_lift_assoc, comp_const,
        Category.comp_id]
    rw [← lift_fst_snd, hK, e, ← lift_whiskerLeft, Category.assoc, hH, lift_snd_assoc,
      ← Category.assoc, const_comp, const_comp, hr]
  have hside : ∀ (v : Δ[1] _⦋0⦌) (ι : M ⟶ M ⊗ Δ[1]) (f : B ⟶ E), ι = lift (𝟙 M) (SSet.const v) →
      lift (SSet.const v) (𝟙 B) ≫ H = f → Δ[1] ◁ ι ≫ K = a ≫ f := by
    rintro v _ _ rfl rfl
    have e : Δ[1] ◁ lift (𝟙 M) (SSet.const v) = lift (fst Δ[1] M) (lift (snd _ _) (SSet.const v)) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_lift])
    rw [e, hK, lift_fst_snd, Category.id_comp, comp_lift_assoc, comp_const, Category.comp_id]
  refine (MapSpace.nonempty_homotopy_iff _ _).1 ⟨{
    h := mapSpace.ofArrows K (hend _ x p hp (mapSpace.lift_const_zero_comp_arrows _))
      (hend _ y q hq (mapSpace.lift_const_one_comp_arrows _))
    h₀ := mapSpace.hom_ext ?_
    h₁ := mapSpace.hom_ext ?_
    rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }⟩
  · rw [mapSpace.arrows_comp, mapSpace.arrows_ofArrows]
    exact (hside _ ι₀ _ rfl hH₀).trans (arrows_mapSpaceTo F hp hq).symm
  · rw [mapSpace.arrows_comp, mapSpace.arrows_ofArrows]
    exact (hside _ ι₁ _ rfl hH₁).trans (arrows_mapSpaceTo G hp' hq').symm

/-- A map of quasicategories under a simplicial set `A`, both of which receive inner anodyne maps
from `A`, induces homotopy equivalences of the mapping spaces of the objects of `A`. -/
theorem isHomotopyEquivalence_mapSpaceTo [Quasicategory B] [Quasicategory E] {i : A ⟶ B} {j : A ⟶ E}
    (hi : innerAnodyneExtensions i) (hj : innerAnodyneExtensions j) {u : B ⟶ E} (hu : i ≫ u = j)
    {x y : A _⦋0⦌} {a b : B _⦋0⦌} {p q : E _⦋0⦌} (ha : i.app _ x = a) (hb : i.app _ y = b)
    (hp : u.app _ a = p) (hq : u.app _ b = q) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceTo u hp hq) := by
  have := hj _ (mem_innerFibrations (terminal.from B))
  have sq : CommSq i j (terminal.from B) (terminal.from E) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨v, hv⟩ : ∃ v : E ⟶ B, j ≫ v = i := ⟨sq.lift, sq.fac_left⟩
  have hid : ∀ {X : SSet.{u}} (x y : X _⦋0⦌), mapSpaceTo (𝟙 X) (x := x) (y := y) rfl rfl = 𝟙 _ :=
    fun x y => (mapSpaceTo_rfl _ x y).trans (mapSpaceMap_id x y)
  subst hu ha hb hp hq
  have hx : ∀ z : A _⦋0⦌, v.app _ (u.app _ (i.app _ z)) = i.app _ z := fun z =>
    congrArg (fun φ : A ⟶ B => φ.app _ z) hv
  refine (MapSpace.isHomotopyEquivalence_iff _).2 ⟨mapSpaceTo v (hx x) (hx y), ?_, ?_⟩
  · exact (congrArg MapSpace.cls (mapSpaceTo_comp u v _ _ _ _)).trans ((cls_mapSpaceTo_eq hi
      ((Category.assoc i u v).symm.trans (hv.trans (Category.comp_id i).symm)) _ _ rfl rfl).trans
        (congrArg MapSpace.cls (hid _ _)))
  · exact (congrArg MapSpace.cls (mapSpaceTo_comp v u _ _ _ _)).trans ((cls_mapSpaceTo_eq hj
      ((Category.assoc _ v u).symm.trans ((congrArg (· ≫ u) hv).trans (Category.comp_id _).symm))
        _ _ rfl rfl).trans (congrArg MapSpace.cls (hid _ _)))

/-- It does not matter in which quasicategories one takes the mapping spaces of two simplicial sets,
as long as these receive inner anodyne maps from them. -/
theorem isFullyFaithful_iff_of_innerAnodyne [Quasicategory A] [Quasicategory B] {F : C ⟶ D}
    {i : C ⟶ A} {j : D ⟶ B} (hi : innerAnodyneExtensions i) (hj : innerAnodyneExtensions j)
    {F' : A ⟶ B} (e : i ≫ F' = F ≫ j) :
    IsFullyFaithful F ↔ ∀ x y : C _⦋0⦌,
      InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F' (i.app _ x) (i.app _ y)) := by
  refine ⟨fun ⟨C', D', i', j', G, _, _, hi', hj', e', h⟩ x y => ?_,
    fun h => ⟨A, B, i, j, F', ‹_›, ‹_›, hi, hj, e, h⟩⟩
  have := hi _ (mem_innerFibrations (terminal.from C'))
  have := hj _ (mem_innerFibrations (terminal.from D'))
  have sq : CommSq i' i (terminal.from C') (terminal.from A) := ⟨terminal.hom_ext _ _⟩
  have sq' : CommSq j' j (terminal.from D') (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨u, hu⟩ : ∃ u : A ⟶ C', i ≫ u = i' := ⟨sq.lift, sq.fac_left⟩
  obtain ⟨w, hw⟩ : ∃ w : B ⟶ D', j ≫ w = j' := ⟨sq'.lift, sq'.fac_left⟩
  have hF : ∀ z : C _⦋0⦌, j.app _ (F.app _ z) = F'.app _ (i.app _ z) := fun z =>
    congrArg (fun φ : C ⟶ B => φ.app _ z) e.symm
  have hG : i ≫ F' ≫ w = i ≫ u ≫ G := by
    rw [reassoc_of% e, hw, reassoc_of% hu, e']
  have hwG : ∀ z : C _⦋0⦌, w.app _ (F'.app _ (i.app _ z)) = G.app _ (i'.app _ z) := fun z => by
    subst hu
    exact congrArg (fun φ : C ⟶ D' => φ.app _ z) hG
  have hui : ∀ z : C _⦋0⦌, u.app _ (i.app _ z) = i'.app _ z := fun z =>
    congrArg (fun φ : C ⟶ C' => φ.app _ z) hu
  obtain ⟨k, hk₁, hk₂⟩ := (MapSpace.isHomotopyEquivalence_iff _).1 (h x y)
  obtain ⟨m, hm₁, hm₂⟩ := (MapSpace.isHomotopyEquivalence_iff _).1
    (isHomotopyEquivalence_mapSpaceTo hi hi' hu rfl rfl (hui x) (hui y))
  obtain ⟨n, hn₁, hn₂⟩ := (MapSpace.isHomotopyEquivalence_iff _).1
    (isHomotopyEquivalence_mapSpaceTo hj hj' hw (hF x) (hF y) (hwG x) (hwG y))
  have key : MapSpace.cls (mapSpaceMap F' (i.app _ x) (i.app _ y) ≫ mapSpaceTo w (hwG x) (hwG y)) =
      MapSpace.cls (mapSpaceTo u (hui x) (hui y) ≫ mapSpaceMap G _ _) := by
    rw [← mapSpaceTo_rfl, ← mapSpaceTo_rfl]
    exact (congrArg MapSpace.cls (mapSpaceTo_comp F' w _ _ _ _)).trans
      ((cls_mapSpaceTo_eq hi hG _ _ _ _).trans
        (congrArg MapSpace.cls (mapSpaceTo_comp u G _ _ _ _).symm))
  refine (MapSpace.isHomotopyEquivalence_iff _).2
    ⟨mapSpaceTo w (hwG x) (hwG y) ≫ k ≫ m, ?_, ?_⟩
  · have h₁ := MapSpace.cls_comp_eq key (k ≫ m)
    have h₂ := MapSpace.comp_cls_eq (MapSpace.cls_comp_eq hk₁ m) (mapSpaceTo u (hui x) (hui y))
    simp only [Category.assoc, Category.id_comp] at h₁ h₂
    exact h₁.trans (h₂.trans hm₁)
  · let W := mapSpaceTo w (hwG x) (hwG y)
    have h₁ := MapSpace.comp_cls_eq hn₁ (W ≫ k ≫ m ≫ mapSpaceMap F' _ _)
    have h₂ := MapSpace.comp_cls_eq (MapSpace.cls_comp_eq key n) (W ≫ k ≫ m)
    have h₃ := MapSpace.comp_cls_eq (MapSpace.cls_comp_eq hm₂ (mapSpaceMap G _ _ ≫ n)) (W ≫ k)
    have h₄ := MapSpace.comp_cls_eq (MapSpace.cls_comp_eq hk₂ n) W
    simp only [Category.assoc, Category.id_comp, Category.comp_id] at h₁ h₂ h₃ h₄ ⊢
    exact h₁.symm.trans (h₂.trans (h₃.trans (h₄.trans hn₁)))

/-- A functor of quasicategories is fully faithful exactly when it induces homotopy equivalences
of mapping spaces. -/
theorem isFullyFaithful_iff [Quasicategory C] [Quasicategory D] {F : C ⟶ D} :
    IsFullyFaithful F ↔
      ∀ x y : C _⦋0⦌, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x y) :=
  isFullyFaithful_iff_of_innerAnodyne (.of_isIso (𝟙 C)) (.of_isIso (𝟙 D))
    ((Category.id_comp F).trans (Category.comp_id F).symm)

end InfinityCat
