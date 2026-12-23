import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.EmptySource
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Canon.Lemmas.InfinityCat.SupSquare

/-!
# Weak equivalences of Kan complexes detected on loops

A map of Kan complexes that is bijective on path components and a weak homotopy equivalence on
the loops at every point is a weak homotopy equivalence. The loops at all points of a space of
loops are weakly contractible as soon as they are at one point. A fibre product of two weakly
contractible Kan complexes along a fibration is the space of loops of the base.

## Main definitions and results

* `HigherCat.pathsMap`: the map of spaces of paths between two points.
* `HigherCat.isWeakEquivalence_of_bijective_mapπ₀_of_loops`: the criterion.
* `HigherCat.isWeakEquivalence_toUnit_loops_loops`: homogeneity of spaces of loops.
* `HigherCat.isWeakEquivalence_fibreProduct_iff`: fibre products of contractible spaces.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

variable {X Y Z : SSet.{u}}

/-- The map of spaces of paths between two points given by a map of simplicial sets. -/
def pathsMap (f : X ⟶ Y) (a b : Δ[0] ⟶ X) : hoPullback a b ⟶ hoPullback (a ≫ f) (b ≫ f) :=
  hoPullback.map (𝟙 _) (𝟙 _) f (Category.id_comp _).symm (Category.id_comp _).symm

/-- A map out of the point is the constant map at its vertex. -/
theorem const_yonedaEquiv (z : Δ[0] ⟶ X) : SSet.const (SSet.yonedaEquiv z) = z :=
  SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)

/-- A path between two points puts them in one path component. -/
theorem π₀_mk_eq_of_hoPullback {a b : Δ[0] ⟶ X} (v : (hoPullback a b) _⦋0⦌) :
    SSet.π₀.mk (SSet.yonedaEquiv a) = SSet.π₀.mk (SSet.yonedaEquiv b) := by
  let s : Δ[0] ⟶ hoPullback a b := SSet.yonedaEquiv.symm v
  have hs : ∀ t : Δ[0] ⟶ (Δ[0] : SSet.{u}), t = 𝟙 _ := fun t =>
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge
    (SSet.yonedaEquiv a) (SSet.yonedaEquiv b)).1
    ⟨s ≫ hoPullback.path a b,
      by rw [Category.assoc, ← hoPullback.condition₀, ← Category.assoc, hs (s ≫ _),
        Category.id_comp, const_yonedaEquiv],
      by rw [Category.assoc, ← hoPullback.condition₁, ← Category.assoc, hs (s ≫ _),
        Category.id_comp, const_yonedaEquiv]⟩
  exact SSet.π₀.sound e

variable [SSet.KanComplex X] [SSet.KanComplex Y]

omit [SSet.KanComplex X] [SSet.KanComplex Y] in
/-- A Kan fibration is a left fibration. -/
theorem leftFibrations_of_fibration (p : X ⟶ Y) [hp : Fibration p] : SSet.leftFibrations p := by
  rintro _ _ _ ⟨i, hi⟩
  rw [HomotopicalAlgebra.fibration_iff] at hp
  exact hp _ (by simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]; exact ⟨_, ⟨i⟩⟩)

omit [SSet.KanComplex X] in
/-- Whether the homotopy fibre over a point is weakly contractible depends only on the component
of the point. -/
theorem isWeakEquivalence_toUnit_hoPullback_congr [SSet.KanComplex X] (f : X ⟶ Y)
    {b b' : Δ[0] ⟶ Y}
    (h : SSet.π₀.mk (SSet.yonedaEquiv b) = SSet.π₀.mk (SSet.yonedaEquiv b'))
    (hb : IsWeakEquivalence (toUnit (hoPullback f b))) :
    IsWeakEquivalence (toUnit (hoPullback f b')) := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq Y h
  let γ : Δ[1] ⟶ Y := SSet.yonedaEquiv.symm e.edge
  have h₀ : b ≫ 𝟙 Y = intervalVertex 0 ≫ γ := by
    rw [Category.comp_id, intervalVertex_zero_comp_edge, const_yonedaEquiv]
  have h₁ : b' ≫ 𝟙 Y = intervalVertex 1 ≫ γ := by
    rw [Category.comp_id, intervalVertex_one_comp_edge, const_yonedaEquiv]
  exact (isWeakEquivalence_toUnit_iff (isWeakEquivalence_hoPullback_map_const f γ 1 h₁)).2
    ((isWeakEquivalence_toUnit_iff (isWeakEquivalence_hoPullback_map_const f γ 0 h₀)).1 hb)

/-- Whether a map is a weak equivalence of paths out of a point depends only on the component of
their end. -/
theorem isWeakEquivalence_pathsMap_iff (f : X ⟶ Y) (a : Δ[0] ⟶ X) {b b' : Δ[0] ⟶ X}
    (h : SSet.π₀.mk (SSet.yonedaEquiv b) = SSet.π₀.mk (SSet.yonedaEquiv b')) :
    IsWeakEquivalence (pathsMap f a b) ↔ IsWeakEquivalence (pathsMap f a b') := by
  have := kanComplex_stdSimplex_zero.{u}
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq X h
  let γ : Δ[1] ⟶ X := SSet.yonedaEquiv.symm e.edge
  have h₀ : b ≫ 𝟙 X = intervalVertex 0 ≫ γ := by
    rw [Category.comp_id, intervalVertex_zero_comp_edge, const_yonedaEquiv]
  have h₁ : b' ≫ 𝟙 X = intervalVertex 1 ≫ γ := by
    rw [Category.comp_id, intervalVertex_one_comp_edge, const_yonedaEquiv]
  have key (v : Fin 2) (g : Δ[0] ⟶ X) (hg : g ≫ 𝟙 X = intervalVertex v ≫ γ) :
      IsWeakEquivalence (pathsMap f a g) ↔
      IsWeakEquivalence (hoPullback.map (f := a) (g := γ) (f' := a ≫ f) (g' := γ ≫ f)
        (𝟙 _) (𝟙 _) f (Category.id_comp _).symm (Category.id_comp _).symm) := by
    have hg' : (g ≫ f) ≫ 𝟙 Y = intervalVertex v ≫ γ ≫ f := by
      rw [Category.comp_id] at hg
      rw [Category.comp_id, hg, Category.assoc]
    have hX := isWeakEquivalence_hoPullback_map_const a γ v hg
    have hY := isWeakEquivalence_hoPullback_map_const (a ≫ f) (γ ≫ f) v hg'
    have e : hoPullback.map (f := a) (g := g) (f' := a) (g' := γ) (𝟙 _) (intervalVertex v) (𝟙 X)
          (by simp) hg ≫
        hoPullback.map (f := a) (g := γ) (f' := a ≫ f) (g' := γ ≫ f) (𝟙 _) (𝟙 _) f
          (Category.id_comp _).symm (Category.id_comp _).symm =
        pathsMap f a g ≫
        hoPullback.map (f := a ≫ f) (g := g ≫ f) (f' := a ≫ f) (g' := γ ≫ f) (𝟙 _)
          (intervalVertex v) (𝟙 Y) (by simp) hg' := by
      apply hoPullback.hom_ext <;> simp [pathsMap]
    refine ⟨fun hh => hX.of_comp_left ?_, fun hh => hY.of_comp_right ?_⟩
    · rw [e]
      exact hh.comp hY
    · rw [← e]
      exact hX.comp hh
  exact (key 0 b h₀).trans (key 1 b' h₁).symm

/-- **Weak equivalences are detected on components and loops.** A map of Kan complexes that is
bijective on path components and a weak equivalence on the loops at every point is a weak
equivalence. -/
theorem isWeakEquivalence_of_bijective_mapπ₀_of_loops (f : X ⟶ Y)
    (hπ : Function.Bijective (SSet.mapπ₀ f))
    (h : ∀ x : Δ[0] ⟶ X, IsWeakEquivalence (pathsMap f x x)) : IsWeakEquivalence f := by
  have := kanComplex_stdSimplex_zero.{u}
  have hpaths : ∀ a b : Δ[0] ⟶ X, IsWeakEquivalence (pathsMap f a b) := fun a b => by
    by_cases hab : SSet.π₀.mk (SSet.yonedaEquiv a) = SSet.π₀.mk (SSet.yonedaEquiv b)
    · exact (isWeakEquivalence_pathsMap_iff f a hab).1 (h a)
    · have hempty : IsEmpty ((hoPullback (a ≫ f) (b ≫ f)) _⦋0⦌) := ⟨fun v => hab (hπ.1 (by
        rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
        exact π₀_mk_eq_of_hoPullback v))⟩
      have := @isIso_of_isEmpty_vertices _ _ (pathsMap f a b) hempty
      exact isWeakEquivalence_of_isIso _
  -- the homotopy fibres over the images are contractible
  have hfib : ∀ x : Δ[0] ⟶ X, IsWeakEquivalence (toUnit (hoPullback f (x ≫ f))) := fun x => by
    have := fibration_hoPullback_fst (𝟙 X) x
    have := fibration_hoPullback_fst f (x ≫ f)
    have := kanComplex_hoPullback (𝟙 X) x
    have := kanComplex_hoPullback f (x ≫ f)
    let Ψ : hoPullback (𝟙 X) x ⟶ hoPullback f (x ≫ f) :=
      hoPullback.map (𝟙 X) (𝟙 _) f rfl (Category.id_comp _).symm
    have hΨ : IsWeakEquivalence Ψ := by
      refine SSet.leftFibrations.isWeakEquivalence_of_fibres
        (leftFibrations_of_fibration (hoPullback.fst (𝟙 X) x))
        (leftFibrations_of_fibration (hoPullback.fst f (x ≫ f))) Ψ
        ((hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)) fun b => ?_
      let c : Δ[0] ⟶ X := SSet.const b
      let k : hoPullback c x ⟶ hoPullback (𝟙 X) x :=
        hoPullback.map c (𝟙 _) (𝟙 X) rfl (by simp)
      have sq : IsPullback k (hoPullback.fst c x) (hoPullback.fst (𝟙 X) x) c := by
        have sq₀ : ∀ (c' : Δ[0] ⟶ X) (e : c' = c ≫ 𝟙 X), IsPullback
            (hoPullback.map (f := c') (f' := 𝟙 X) (g := x) (g' := x) c (𝟙 _) (𝟙 X)
              (by rw [e, Category.comp_id]) (by simp))
            (hoPullback.fst c' x) (hoPullback.fst (𝟙 X) x) c := by
          rintro _ rfl
          exact isPullback_hoPullback_map_fst c (𝟙 X) x
        exact sq₀ c (Category.comp_id c).symm
      have sq' := isPullback_hoPullback_map_fst c f (x ≫ f)
      have e : sq.isoPullback.hom ≫ SSet.pullbackFibreMap Ψ
            ((hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)) c =
          pathsMap f c x ≫ sq'.isoPullback.hom := by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, SSet.pullbackFibreMap_fst,
            sq.isoPullback_hom_fst_assoc, sq'.isoPullback_hom_fst]
          exact hoPullback.hom_ext (by simp [pathsMap, Ψ, k]) (by simp [pathsMap, Ψ, k])
            (by simp [pathsMap, Ψ, k])
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      refine (isWeakEquivalence_of_isIso sq.isoPullback.hom).of_comp_left ?_
      rw [e]
      exact (hpaths c x).comp (isWeakEquivalence_of_isIso _)
    refine (isWeakEquivalence_toUnit_iff hΨ).1 ?_
    have := isWeakEquivalence_toUnit_hoFiber_of_isIso (𝟙 X) (SSet.yonedaEquiv x)
    rwa [hoFiber, const_yonedaEquiv] at this
  -- the path fibration of the map has contractible fibres
  have := fibration_hoPullback_snd f (𝟙 Y)
  have hj := isWeakEquivalence_hoPullback_lift_id f
  have hsnd : IsWeakEquivalence (hoPullback.snd f (𝟙 Y)) := by
    refine SSet.leftFibrations.isWeakEquivalence_of_fibres
      (leftFibrations_of_fibration (hoPullback.snd f (𝟙 Y)))
      (leftFibrations_of_fibration (𝟙 Y)) _ (Category.comp_id _) fun b => ?_
    let c : Δ[0] ⟶ Y := SSet.const b
    obtain ⟨z, hz⟩ := hπ.2 (SSet.π₀.mk b)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective z
    rw [SSet.mapπ₀_mk] at hz
    have hc : IsWeakEquivalence (hoPullback.snd f c) := by
      refine IsWeakEquivalence.of_comp_right isWeakEquivalence_toUnit_stdSimplex_zero ?_
      rw [toUnit_unique (hoPullback.snd f c ≫ toUnit _) (toUnit _)]
      refine isWeakEquivalence_toUnit_hoPullback_congr f ?_ (hfib (SSet.const x))
      rw [SSet.const_comp]
      simpa [c, SSet.yonedaEquiv_const] using hz
    have sq := isPullback_hoPullback_map_snd_of_eq c f (𝟙 Y) (g' := c) (by simp)
    refine IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_of_isIso (pullback.snd (𝟙 Y) c)) ?_
    rw [SSet.pullbackFibreMap_snd]
    refine (isWeakEquivalence_of_isIso sq.isoPullback.hom).of_comp_left ?_
    rwa [sq.isoPullback_hom_snd]
  have e : hoPullback.lift (a := 𝟙 X) (b := f) (f := f) (g := 𝟙 Y) (by simp) ≫
      hoPullback.snd f (𝟙 Y) = f := hoPullback.lift_snd _
  exact e ▸ hj.comp hsnd

/-- Whether a map is a weak equivalence of loops depends only on the component of the base
point. -/
theorem isWeakEquivalence_pathsMap_self_iff (f : X ⟶ Y) {x x' : Δ[0] ⟶ X}
    (h : SSet.π₀.mk (SSet.yonedaEquiv x) = SSet.π₀.mk (SSet.yonedaEquiv x')) :
    IsWeakEquivalence (pathsMap f x x) ↔ IsWeakEquivalence (pathsMap f x' x') := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_pathSpace X
  have := kanComplex_pathSpace Y
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq X h
  obtain ⟨η, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨e⟩
  rw [const_yonedaEquiv] at h₀ h₁
  have key : ∀ (j : Fin 2) (z : Δ[0] ⟶ X), η ≫ pathSpace.ev X j = z →
      (IsWeakEquivalence (pathsMap ((ihom Δ[1]).map f) η η) ↔
        IsWeakEquivalence (pathsMap f z z)) := fun j z hz => by
    have hz' : (η ≫ (ihom Δ[1]).map f) ≫ pathSpace.ev Y j = 𝟙 _ ≫ z ≫ f := by
      rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, hz, Category.id_comp]
    have hX := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id Δ[0])
      (isWeakEquivalence_id Δ[0]) (isWeakEquivalence_pathSpace_ev X j) (f := η) (g := η) (f' := z)
      (g' := z) (by rw [hz, Category.id_comp]) (by rw [hz, Category.id_comp])
    have hY := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id Δ[0])
      (isWeakEquivalence_id Δ[0]) (isWeakEquivalence_pathSpace_ev Y j)
      (f := η ≫ (ihom Δ[1]).map f) (g := η ≫ (ihom Δ[1]).map f) (f' := z ≫ f) (g' := z ≫ f) hz' hz'
    have e : hoPullback.map (𝟙 _) (𝟙 _) (pathSpace.ev X j) (by rw [hz, Category.id_comp])
          (by rw [hz, Category.id_comp]) ≫ pathsMap f z z =
        pathsMap ((ihom Δ[1]).map f) η η ≫
          hoPullback.map (𝟙 _) (𝟙 _) (pathSpace.ev Y j) hz' hz' := by
      apply hoPullback.hom_ext <;> simp [pathsMap, ← Functor.map_comp, pathSpace.map_ev]
    exact ⟨fun hh => hX.of_comp_left (e.symm ▸ hh.comp hY),
      fun hh => hY.of_comp_right (e ▸ hX.comp hh)⟩
  exact (key 0 x h₀).symm.trans (key 1 x' h₁)

omit [SSet.KanComplex Y] in
/-- Weak contractibility of loops depends only on the component of the base point. -/
theorem isWeakEquivalence_toUnit_loops_congr {x x' : Δ[0] ⟶ X}
    (h : SSet.π₀.mk (SSet.yonedaEquiv x) = SSet.π₀.mk (SSet.yonedaEquiv x'))
    (hx : IsWeakEquivalence (toUnit (hoPullback x x))) :
    IsWeakEquivalence (toUnit (hoPullback x' x')) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_pathSpace X
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq X h
  obtain ⟨η, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨e⟩
  rw [const_yonedaEquiv] at h₀ h₁
  have key : ∀ (j : Fin 2) (z : Δ[0] ⟶ X), η ≫ pathSpace.ev X j = z →
      (IsWeakEquivalence (toUnit (hoPullback η η)) ↔
        IsWeakEquivalence (toUnit (hoPullback z z))) := fun j z hz =>
    isWeakEquivalence_toUnit_iff (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (isWeakEquivalence_id Δ[0]) (isWeakEquivalence_id Δ[0]) (isWeakEquivalence_pathSpace_ev X j)
      (f := η) (g := η) (f' := z) (g' := z) (by rw [hz, Category.id_comp])
      (by rw [hz, Category.id_comp]))
  exact (key 1 x' h₁).1 ((key 0 x h₀).2 hx)

/-- A map of path connected Kan complexes that is a weak equivalence on the loops at one point is
a weak equivalence. -/
theorem isWeakEquivalence_of_connected_of_loops [Subsingleton (SSet.π₀ X)]
    [Subsingleton (SSet.π₀ Y)] (f : X ⟶ Y) {x : Δ[0] ⟶ X}
    (h : IsWeakEquivalence (pathsMap f x x)) : IsWeakEquivalence f :=
  isWeakEquivalence_of_bijective_mapπ₀_of_loops f
    ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨SSet.π₀.mk (SSet.yonedaEquiv x), Subsingleton.elim _ _⟩⟩
    fun _ => (isWeakEquivalence_pathsMap_self_iff f (Subsingleton.elim _ _)).1 h

/-- Weakly contractible loops at every point pass back along weak equivalences. -/
theorem isWeakEquivalence_toUnit_loops_of_isWeakEquivalence {φ : X ⟶ Y}
    (hφ : IsWeakEquivalence φ)
    (h : ∀ y : Δ[0] ⟶ Y, IsWeakEquivalence (toUnit (hoPullback y y))) (x : Δ[0] ⟶ X) :
    IsWeakEquivalence (toUnit (hoPullback x x)) := by
  have := kanComplex_stdSimplex_zero.{u}
  exact (isWeakEquivalence_toUnit_iff (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id Δ[0]) (isWeakEquivalence_id Δ[0]) hφ
    (Category.id_comp _).symm (Category.id_comp _).symm)).2 (h (x ≫ φ))

/-- Weakly contractible loops at every point pass forward along weak equivalences. -/
theorem isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' {φ : X ⟶ Y}
    (hφ : IsWeakEquivalence φ)
    (h : ∀ x : Δ[0] ⟶ X, IsWeakEquivalence (toUnit (hoPullback x x))) (y : Δ[0] ⟶ Y) :
    IsWeakEquivalence (toUnit (hoPullback y y)) := by
  obtain ⟨g, h₁, h₂⟩ := hφ.exists_homotopyInverse
  exact isWeakEquivalence_toUnit_loops_of_isWeakEquivalence
    (isWeakEquivalence_of_homotopyInverse g φ h₂ h₁) h y

omit [SSet.KanComplex Y] in
/-- A loop deforms to the constant loop through loops at moving base points: the loops at any
loop are weakly contractible exactly when those at the constant loop are. -/
theorem isWeakEquivalence_toUnit_loops_iff_const {x : Δ[0] ⟶ X}
    (ℓ : Δ[0] ⟶ hoPullback x x) :
    IsWeakEquivalence (toUnit (hoPullback ℓ ℓ)) ↔
      IsWeakEquivalence (toUnit (hoPullback (hoPullback.lift (f := x) (g := x)
        (rfl : 𝟙 _ ≫ x = 𝟙 _ ≫ x)) (hoPullback.lift (f := x) (g := x)
        (rfl : 𝟙 _ ≫ x = 𝟙 _ ≫ x)))) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_pathSpace X
  have := kanComplex_pathSpace (pathSpace X)
  have := kanComplex_hoPullback x x
  obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq (ℓ ≫ hoPullback.path x x)
  have hid : ∀ t : Δ[0] ⟶ (Δ[0] : SSet.{u}), t = 𝟙 _ := fun t =>
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hends : ∀ i : Fin 2, intervalVertex i ≫ γ = x := fun i => by
    rw [← pathSpace.ofHom_ev, hγ, Category.assoc]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; decide
    · rw [← hoPullback.condition₀, ← Category.assoc, hid (ℓ ≫ _), Category.id_comp]
    · rw [← hoPullback.condition₁, ← Category.assoc, hid (ℓ ≫ _), Category.id_comp]
  let Γ : Δ[1] ⟶ pathSpace X := curry (InfinityCat.supSquare ≫ γ)
  have hΓ : ∀ i : Fin 2, Γ ≫ pathSpace.ev X i =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ InfinityCat.supSquare ≫ γ :=
    fun i => by rw [pathSpace.comp_ev, uncurry_curry]; rfl
  have hΓ₀ : Γ ≫ pathSpace.ev X 0 = γ := by
    rw [hΓ, ← Category.assoc, InfinityCat.lift_zero_const_supSquare, Category.id_comp]
  have hΓ₁ : Γ ≫ pathSpace.ev X 1 = SSet.stdSimplex.isTerminalObj₀.from _ ≫ x := by
    rw [hΓ, ← Category.assoc, InfinityCat.lift_one_const_supSquare]
    rw [← hends 1, ← Category.assoc, SSet.comp_const]
  let η : Fin 2 → (Δ[0] ⟶ pathSpace X) := fun i => intervalVertex i ≫ Γ
  have hη : ∀ i j : Fin 2, η i ≫ pathSpace.ev X j = x := fun i j => by
    simp only [η, Category.assoc]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by revert j; decide
    · rw [hΓ₀]; exact hends i
    · rw [hΓ₁, ← Category.assoc, hid (intervalVertex i ≫ _), Category.id_comp]
  let s : Δ[0] ⟶ hoPullback (η 0) (η 1) :=
    hoPullback.mk (𝟙 _) (𝟙 _) (pathSpace.ofHom Γ)
      (by rw [Category.id_comp, pathSpace.ofHom_ev]) (by rw [Category.id_comp, pathSpace.ofHom_ev])
  have := kanComplex_hoPullback (η 0) (η 1)
  have key : ∀ (j : Fin 2) (m : Δ[0] ⟶ hoPullback x x),
      m ≫ hoPullback.path x x = pathSpace.ofHom (Γ ≫ pathSpace.ev X j) →
      (IsWeakEquivalence (toUnit (hoPullback s s)) ↔
        IsWeakEquivalence (toUnit (hoPullback m m))) := fun j m hm => by
    have hev : IsWeakEquivalence (hoPullback.map (f := η 0) (g := η 1) (f' := x) (g' := x)
        (𝟙 _) (𝟙 _) (pathSpace.ev X j) (by rw [hη, Category.id_comp])
        (by rw [hη, Category.id_comp])) :=
      isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
        (isWeakEquivalence_id _) (isWeakEquivalence_pathSpace_ev X j) _ _
    generalize hwdef : hoPullback.map (f := η 0) (g := η 1) (f' := x) (g' := x) (𝟙 _) (𝟙 _)
      (pathSpace.ev X j) (by rw [hη, Category.id_comp]) (by rw [hη, Category.id_comp]) = w at hev
    have hs : m = s ≫ w := by
      subst hwdef
      refine hoPullback.hom_ext ((hid _).trans (hid _).symm) ((hid _).trans (hid _).symm) ?_
      rw [hm, Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc]
      simp only [pathSpace.ofHom]
      rw [← curry_natural_right, Category.assoc]
    subst hs
    exact isWeakEquivalence_toUnit_iff (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (isWeakEquivalence_id Δ[0]) (isWeakEquivalence_id Δ[0]) hev
      (Category.id_comp _).symm (Category.id_comp _).symm)
  refine (key 0 ℓ (by rw [hΓ₀, hγ])).symm.trans (key 1 _ ?_)
  rw [hoPullback.lift_path, Category.id_comp, hΓ₁]
  apply uncurry_injective
  rw [uncurry_natural_left, pathSpace.const, uncurry_curry, pathSpace.ofHom, uncurry_curry]
  simp only [whiskerLeft_snd, ← Category.assoc]
  exact congrArg (· ≫ x) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

omit [SSet.KanComplex Y] in
/-- **Spaces of loops are homogeneous.** If the loops at one loop are weakly contractible, so
are those at every loop. -/
theorem isWeakEquivalence_toUnit_loops_loops {x : Δ[0] ⟶ X} {ℓ : Δ[0] ⟶ hoPullback x x}
    (h : IsWeakEquivalence (toUnit (hoPullback ℓ ℓ))) (ℓ' : Δ[0] ⟶ hoPullback x x) :
    IsWeakEquivalence (toUnit (hoPullback ℓ' ℓ')) :=
  (isWeakEquivalence_toUnit_loops_iff_const ℓ').2
    ((isWeakEquivalence_toUnit_loops_iff_const ℓ).1 h)

section FibreProduct

variable {T E₁ E₂ B : SSet.{u}} [SSet.KanComplex E₁] [SSet.KanComplex E₂] [SSet.KanComplex B]
  {a : T ⟶ E₁} {b : T ⟶ E₂} {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B} [Fibration p₁]
  (sq : IsPullback a b p₁ p₂) (h₁ : IsWeakEquivalence (toUnit E₁))
  (h₂ : IsWeakEquivalence (toUnit E₂))

omit [Fibration p₁] in
include h₁ h₂ in
/-- The loops at a point over which there are points of two contractible corners map by a weak
equivalence to their homotopy fibre product. -/
theorem isWeakEquivalence_loops_toHoPullback {x : Δ[0] ⟶ B} {e₁ : Δ[0] ⟶ E₁} {e₂ : Δ[0] ⟶ E₂}
    (w₁ : x ≫ 𝟙 B = e₁ ≫ p₁) (w₂ : x ≫ 𝟙 B = e₂ ≫ p₂) :
    IsWeakEquivalence (hoPullback.map (f := x) (g := x) (f' := p₁) (g' := p₂)
      e₁ e₂ (𝟙 B) w₁ w₂) := by
  have := kanComplex_stdSimplex_zero.{u}
  have hpt : ∀ {E : SSet.{u}} (e : Δ[0] ⟶ E), IsWeakEquivalence (toUnit E) →
      IsWeakEquivalence e := fun e hE => IsWeakEquivalence.of_comp_right hE
    ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mpr isWeakEquivalence_toUnit_stdSimplex_zero)
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hpt _ h₁) (hpt _ h₂)
    (isWeakEquivalence_id B) _ _

include sq h₁ h₂

/-- The fibre product of contractible spaces is contractible exactly when the loops of the base
are. -/
theorem isWeakEquivalence_toUnit_fibreProduct_iff (t : Δ[0] ⟶ T) :
    IsWeakEquivalence (toUnit T) ↔
      IsWeakEquivalence (toUnit (hoPullback (t ≫ a ≫ p₁) (t ≫ a ≫ p₁))) :=
  (isWeakEquivalence_toUnit_iff (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq)).trans
    (isWeakEquivalence_toUnit_iff (isWeakEquivalence_loops_toHoPullback h₁ h₂
      (e₁ := t ≫ a) (e₂ := t ≫ b) (by simp) (by simp [sq.w]))).symm

/-- If the loops at one point of a fibre product of contractible spaces are weakly contractible,
so are those at every point. -/
theorem isWeakEquivalence_toUnit_loops_fibreProduct [SSet.KanComplex T] {t : Δ[0] ⟶ T}
    (h : IsWeakEquivalence (toUnit (hoPullback t t))) (t' : Δ[0] ⟶ T) :
    IsWeakEquivalence (toUnit (hoPullback t' t')) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_hoPullback p₁ p₂
  have := kanComplex_hoPullback (t ≫ a ≫ p₁) (t ≫ a ≫ p₁)
  have hl := isWeakEquivalence_hoPullback_lift_of_fibration_fst sq
  have hm := isWeakEquivalence_loops_toHoPullback (p₁ := p₁) (p₂ := p₂) h₁ h₂
    (x := t ≫ a ≫ p₁) (e₁ := t ≫ a) (e₂ := t ≫ b) (by simp) (by simp [sq.w])
  let c : Δ[0] ⟶ hoPullback (t ≫ a ≫ p₁) (t ≫ a ≫ p₁) :=
    hoPullback.lift (rfl : 𝟙 _ ≫ t ≫ a ≫ p₁ = 𝟙 _ ≫ t ≫ a ≫ p₁)
  have e : c ≫ hoPullback.map (t ≫ a) (t ≫ b) (𝟙 B) (by simp) (by simp [sq.w]) =
      t ≫ hoPullback.lift sq.w := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (Category.id_comp _) (Category.id_comp _)
  have loops : ∀ {K L : SSet.{u}} [SSet.KanComplex K] [SSet.KanComplex L] {φ : K ⟶ L},
      IsWeakEquivalence φ → ∀ z : Δ[0] ⟶ K, IsWeakEquivalence (toUnit (hoPullback z z)) ↔
        IsWeakEquivalence (toUnit (hoPullback (z ≫ φ) (z ≫ φ))) := fun hφ z =>
    isWeakEquivalence_toUnit_iff (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (isWeakEquivalence_id Δ[0]) (isWeakEquivalence_id Δ[0]) hφ
      (Category.id_comp _).symm (Category.id_comp _).symm)
  have hc : IsWeakEquivalence (toUnit (hoPullback c c)) := by
    rw [loops hm c, e, ← loops hl t]
    exact h
  exact isWeakEquivalence_toUnit_loops_of_isWeakEquivalence hl
    (isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' hm
      (isWeakEquivalence_toUnit_loops_loops hc)) t'

omit [SSet.KanComplex E₁] [SSet.KanComplex E₂] in
/-- Over a connected base the fibre product of contractible spaces has a point. -/
theorem nonempty_fibreProduct [Subsingleton (SSet.π₀ B)] : Nonempty (Δ[0] ⟶ T) := by
  have hpt : ∀ {E : SSet.{u}}, IsWeakEquivalence (toUnit E) → Nonempty (Δ[0] ⟶ E) :=
    fun {E} hE => by
      obtain ⟨z, -⟩ := hE.bijective_mapπ₀.2
        (SSet.π₀.mk (SSet.yonedaEquiv (toUnit (Δ[0] : SSet.{u}))))
      obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective z
      exact ⟨SSet.const e⟩
  obtain ⟨e₁⟩ := hpt h₁
  obtain ⟨e₂⟩ := hpt h₂
  obtain ⟨ed⟩ := nonempty_edge_of_π₀_mk_eq B (Subsingleton.elim
    (SSet.π₀.mk (SSet.yonedaEquiv (e₁ ≫ p₁))) (SSet.π₀.mk (SSet.yonedaEquiv (e₂ ≫ p₂))))
  obtain ⟨q, hq₀, hq₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨ed⟩
  rw [const_yonedaEquiv] at hq₀ hq₁
  obtain ⟨z, -⟩ := (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).bijective_mapπ₀.2
    (SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.mk e₁ e₂ q hq₀.symm hq₁.symm)))
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective z
  exact ⟨SSet.const t⟩

variable {T' E₁' E₂' B' : SSet.{u}} [SSet.KanComplex E₁'] [SSet.KanComplex E₂']
  [SSet.KanComplex B'] {a' : T' ⟶ E₁'} {b' : T' ⟶ E₂'} {p₁' : E₁' ⟶ B'} {p₂' : E₂' ⟶ B'}
  [Fibration p₁'] (sq' : IsPullback a' b' p₁' p₂') (h₁' : IsWeakEquivalence (toUnit E₁'))
  (h₂' : IsWeakEquivalence (toUnit E₂')) {ω : T ⟶ T'} {α : E₁ ⟶ E₁'} {β : E₂ ⟶ E₂'}
  {γ : B ⟶ B'} (ha : ω ≫ a' = a ≫ α) (hb : ω ≫ b' = b ≫ β) (hp₁ : p₁ ≫ γ = α ≫ p₁')
  (hp₂ : p₂ ≫ γ = β ≫ p₂')

include sq' h₁' h₂' ha hb hp₁ hp₂

/-- A map of fibre products of contractible spaces is a weak equivalence exactly when it is one
on the loops of the bases. -/
theorem isWeakEquivalence_fibreProduct_iff (t : Δ[0] ⟶ T) :
    IsWeakEquivalence ω ↔
      IsWeakEquivalence (pathsMap γ (t ≫ a ≫ p₁) (t ≫ a ≫ p₁)) := by
  have := kanComplex_stdSimplex_zero.{u}
  have hl := isWeakEquivalence_hoPullback_lift_of_fibration_fst sq
  have hl' := isWeakEquivalence_hoPullback_lift_of_fibration_fst sq'
  have hm := isWeakEquivalence_loops_toHoPullback (p₁ := p₁) (p₂ := p₂) h₁ h₂
    (x := t ≫ a ≫ p₁) (e₁ := t ≫ a) (e₂ := t ≫ b) (by simp) (by simp [sq.w])
  have hm' := isWeakEquivalence_loops_toHoPullback (p₁ := p₁') (p₂ := p₂') h₁' h₂' (x := (t ≫ a ≫ p₁) ≫ γ)
    (e₁ := t ≫ a ≫ α) (e₂ := t ≫ b ≫ β) (by simp [hp₁]) (by simp [reassoc_of% sq.w, hp₂])
  have e₁ : ω ≫ hoPullback.lift sq'.w = hoPullback.lift sq.w ≫ hoPullback.map α β γ hp₁ hp₂ := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ ha hb
  have e₂ : hoPullback.map (f := t ≫ a ≫ p₁) (g := t ≫ a ≫ p₁) (t ≫ a) (t ≫ b) (𝟙 B) (by simp)
        (by simp [sq.w]) ≫ hoPullback.map α β γ hp₁ hp₂ =
      pathsMap γ (t ≫ a ≫ p₁) (t ≫ a ≫ p₁) ≫
        hoPullback.map (t ≫ a ≫ α) (t ≫ b ≫ β) (𝟙 B') (by simp [hp₁])
          (by simp [reassoc_of% sq.w, hp₂]) := by
    apply hoPullback.hom_ext <;> simp [pathsMap]
  have h : IsWeakEquivalence ω ↔ IsWeakEquivalence (hoPullback.map α β γ hp₁ hp₂) :=
    ⟨fun hω => hl.of_comp_left (e₁ ▸ hω.comp hl'),
      fun hR => hl'.of_comp_right (e₁.symm ▸ hl.comp hR)⟩
  exact h.trans ⟨fun hR => hm'.of_comp_right (e₂ ▸ hm.comp hR),
    fun hP => hm.of_comp_left (e₂.symm ▸ hP.comp hm')⟩

end FibreProduct

end HigherCat

end
