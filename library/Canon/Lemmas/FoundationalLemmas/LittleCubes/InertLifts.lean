import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.LittleCubesOperad

/-!
# Inert lifts and projections in the category of operators of little cubes

An inert map of pointed sets lifts to the morphism of `InfinityCat.CubeFam k` that keeps its
cubes by identities.  This lift is strictly coCartesian, the lifts of the projections `ρ^i` out of
`⟨n⟩` are jointly universal, and each morphism over `ρ^i` is joined to the lift by a path.

## Main results

* `FoundationalLemmas.LittleCubes.isStrictlyCoCartesian_inertHom`: inert lifts are strictly
  coCartesian.
* `FoundationalLemmas.LittleCubes.existsUnique_comp_single`: the projections out of `⟨n⟩` are
  jointly universal over every map of pointed sets.
* `FoundationalLemmas.LittleCubes.joined_single`: two morphisms over one projection are joined.
-/

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat

noncomputable section

namespace FoundationalLemmas.LittleCubes

variable {k : ℕ}

/-- The object `⟨n⟩` of the category of operators. -/
abbrev pointedSet (k n : ℕ) : CubeFam k := n

/-- The continuous family of morphisms of a simplex of a mapping object. -/
def familyOf {X Y : CubeFam k} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d) :
    C(stdSimplex ℝ (Fin (d.unop.len + 1)), X ⟶ Y) :=
  TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d x

/-- The simplex of a mapping object with a given continuous family of morphisms. -/
def simplexOf {X Y : CubeFam k} {d : SimplexCategoryᵒᵖ}
    (F : C(stdSimplex ℝ (Fin (d.unop.len + 1)), X ⟶ Y)) : (sHom X Y).obj d :=
  (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).symm F

/-- The family of the simplex of a family is the family. -/
theorem familyOf_simplexOf {X Y : CubeFam k} {d : SimplexCategoryᵒᵖ}
    (F : C(stdSimplex ℝ (Fin (d.unop.len + 1)), X ⟶ Y)) : familyOf (simplexOf F) = F :=
  (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).apply_symm_apply F

/-- A simplex is determined by its family of morphisms. -/
theorem familyOf_ext {X Y : CubeFam k} {d : SimplexCategoryᵒᵖ} {x y : (sHom X Y).obj d}
    (h : ∀ t, familyOf x t = familyOf y t) : x = y :=
  (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).injective (ContinuousMap.ext h)

/-- The family of a composite of simplices is the pointwise composite. -/
theorem familyOf_sComp {X Y Z : CubeFam k} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d)
    (y : (sHom Y Z).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    familyOf (CoherentNerve.sComp x y) t = familyOf x t ≫ familyOf y t := by
  have hc : sHomComp X Y Z = Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)) ≫ TopCat.toSSet.map (eComp TopCat X Y Z) := rfl
  set w := (Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z))).app d
    (x, y)
  have h1 : (TopCat.toSSet.map (CartesianMonoidalCategory.fst (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w = x :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_fst TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  have h2 : (TopCat.toSSet.map (CartesianMonoidalCategory.snd (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w = y :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_snd TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  change familyOf ((sHomComp X Y Z).app d (x, y)) t = _
  rw [hc]
  change (eComp TopCat X Y Z) (TopCat.toSSetObjEquiv _ d w t) = _
  rw [← h1, ← h2]
  rfl

/-- The family of the constant simplex at a morphism is constant. -/
theorem familyOf_constSimplex {X Y : CubeFam k} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    familyOf (CoherentNerve.constSimplex f d) t = f := by
  unfold CoherentNerve.constSimplex
  rw [CubeFam.homEquiv'_eq]
  rfl

/-- A simplex lies over a map of pointed sets exactly when each of its morphisms has this map of
pointed sets. -/
theorem over_indexFunctor_iff {X Y : CubeFam k}
    (γ : (CubeFam.indexFunctor k).obj X ⟶ (CubeFam.indexFunctor k).obj Y)
    {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d) :
    CoherentNerve.Over (CubeFam.indexFunctor k) γ x ↔
      ∀ t, CubeFam.Hom.index (familyOf x t) = γ := by
  have hv : ∀ i : Fin (d.unop.len + 1),
      (CubeFam.indexFunctor k).map ((homEquiv' X Y).symm
        ((sHom X Y).map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) =
      CubeFam.Hom.index (familyOf x
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop i) default)) := fun i => by
    rw [CubeFam.homEquiv'_symm_eq]
    rfl
  constructor
  · intro h t
    have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
      isPreconnected_iff_preconnectedSpace.1
        (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
    have hloc : IsLocallyConstant fun t => CubeFam.Hom.index (familyOf x t) := fun s =>
      (CubeFam.isLocallyConstant_hom_index (k := k) X Y s).preimage (familyOf x).continuous
    rw [hloc.apply_eq_of_preconnectedSpace t
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop 0) default), ← hv 0]
    exact h 0
  · intro h i
    rw [hv i]
    exact h _

/-- A slot without index is the base point. -/
theorem slot_eq_inl {n : ℕ} {s : CubeFam.Slot k n} (h : s.index = none) :
    s = Sum.inl PUnit.unit := by
  rcases s with u | s
  · rfl
  · exact (Option.some_ne_none _ h).elim

/-- A slot with an index is a cube with that index. -/
theorem exists_slot_eq_inr {n : ℕ} {s : CubeFam.Slot k n} {j : Fin n} (h : s.index = some j) :
    ∃ c : RectEmb k, s = Sum.inr ⟨j, c⟩ := by
  rcases s with u | ⟨j', c⟩
  · exact (Option.some_ne_none _ h.symm).elim
  · obtain rfl : j' = j := Option.some_injective _ h
    exact ⟨c, rfl⟩

/-- A cube kept by the identity composes to what the second morphism does to it. -/
theorem slot_comp_id {m n : ℕ} (g : Fin m → CubeFam.Slot k n) (j : Fin m) :
    CubeFam.Slot.comp g (Sum.inr ⟨j, RectEmb.id k⟩) = g j := by
  rcases hg : g j with u | ⟨j', c⟩
  · exact CubeFam.Slot.comp_inr_inl g j _ hg
  · rw [CubeFam.Slot.comp_inr_inr g j _ hg, RectEmb.comp_id]

section Inert

variable {m n : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of n) (hα : FinPtd.IsInert α)

/-- The lift of an inert map of pointed sets that keeps cubes by the identity. -/
def inertHom : pointedSet k m ⟶ pointedSet k n :=
  ⟨fun i => (α i).elim (Sum.inl PUnit.unit) fun j => Sum.inr ⟨j, RectEmb.id k⟩,
    fun i i' j c c' hne h h' => by
      exfalso
      have key : ∀ l (c : RectEmb k), ((α l).elim (Sum.inl PUnit.unit) fun j =>
          (Sum.inr ⟨j, RectEmb.id k⟩ : CubeFam.Slot k n)) = Sum.inr ⟨j, c⟩ → α l = some j := by
        intro l c hl
        rcases hα' : α l with _ | j'
        · rw [hα'] at hl
          exact (Sum.inl_ne_inr hl).elim
        · rw [hα'] at hl
          exact congrArg some (congrArg Sigma.fst (Sum.inr.inj hl))
      exact hne ((hα j).unique (key i c h) (key i' c' h'))⟩

/-- The map of pointed sets of the inert lift. -/
theorem index_inertHom : CubeFam.Hom.index (inertHom (k := k) α hα) = α := by
  funext i
  change ((α i).elim _ _ : CubeFam.Slot k n).index = _
  rcases α i with _ | j <;> rfl

/-- The inert lift is strictly coCartesian for the map of pointed sets. -/
theorem isStrictlyCoCartesian_inertHom :
    CoherentNerve.IsStrictlyCoCartesian (CubeFam.indexFunctor k) (inertHom α hα) := by
  intro Z β d x hx
  rw [over_indexFunctor_iff] at hx
  choose pre hpre huniq using fun j => hα j
  have hpre_inj : Function.Injective pre := fun j j' h =>
    Option.some_injective _ ((hpre j).symm.trans ((congrArg α h).trans (hpre j')))
  let y : stdSimplex ℝ (Fin (d.unop.len + 1)) → (pointedSet k n ⟶ Z) := fun t =>
    ⟨fun j => (familyOf x t).1 (pre j), fun j j' l c c' hne h h' =>
      (familyOf x t).2 (pre j) (pre j') l c c' (hpre_inj.ne hne) h h'⟩
  have hy : Continuous y := Continuous.subtype_mk (continuous_pi fun j =>
    (continuous_apply (pre j)).comp
      (continuous_subtype_val.comp (familyOf x).continuous)) _
  have hxi : ∀ t i, CubeFam.Hom.index (familyOf x t) i = (α i).bind β := fun t i =>
    (congrFun (hx t) i).trans
      (congrArg (fun γ => (γ i).bind β) (index_inertHom (k := k) α fun j => ⟨pre j, hpre j,
        huniq j⟩))
  refine ⟨simplexOf ⟨y, hy⟩, ⟨?_, familyOf_ext fun t => ?_⟩, fun y' hy' => familyOf_ext fun t => ?_⟩
  · rw [over_indexFunctor_iff]
    intro t
    rw [familyOf_simplexOf]
    funext j
    exact (hxi t (pre j)).trans (by rw [hpre j]; rfl)
  · rw [familyOf_sComp, familyOf_constSimplex, familyOf_simplexOf]
    refine Subtype.ext (funext fun i => ?_)
    change CubeFam.Slot.comp (y t).1 ((α i).elim (Sum.inl PUnit.unit) fun j =>
      Sum.inr ⟨j, RectEmb.id k⟩) = _
    rcases hi : α i with _ | j
    · exact (slot_eq_inl (show CubeFam.Hom.index (familyOf x t) i = none by
        rw [hxi t i, hi]; rfl)).symm
    · refine (slot_comp_id _ j).trans ?_
      exact congrArg _ (huniq j i hi).symm
  · rw [familyOf_simplexOf]
    refine Subtype.ext (funext fun j => ?_)
    change (familyOf y' t).1 j = (familyOf x t).1 (pre j)
    rw [← hy'.2, familyOf_sComp, familyOf_constSimplex]
    change _ = CubeFam.Slot.comp (familyOf y' t).1 ((α (pre j)).elim (Sum.inl PUnit.unit) fun j =>
      Sum.inr ⟨j, RectEmb.id k⟩)
    rw [hpre j]
    exact (slot_comp_id _ j).symm

end Inert

section Projections

variable {n : ℕ}

/-- The morphism from `⟨n⟩` to `⟨1⟩` that embeds the cube `i` by `c` and forgets the others. -/
def single (i : Fin n) (c : RectEmb k) : pointedSet k n ⟶ pointedSet k 1 :=
  ⟨fun j => if j = i then Sum.inr ⟨0, c⟩ else Sum.inl PUnit.unit, fun j j' l c' c'' hne h h' => by
    exfalso
    by_cases hj : j = i
    · by_cases hj' : j' = i
      · exact hne (hj.trans hj'.symm)
      · exact Sum.inl_ne_inr ((if_neg hj').symm.trans h')
    · exact Sum.inl_ne_inr ((if_neg hj).symm.trans h)⟩

/-- The map of pointed sets of `single i c` is the projection `ρ^i`. -/
theorem index_single (i : Fin n) (c : RectEmb k) :
    CubeFam.Hom.index (single i c) = FinPtd.rho.{0} n i := by
  funext j
  change (ite _ _ _ : CubeFam.Slot k 1).index = _
  unfold FinPtd.rho
  split_ifs <;> rfl

/-- A morphism over the projection `ρ^i` is `single i c` for some cube `c`. -/
theorem exists_eq_single {i : Fin n} {f : pointedSet k n ⟶ pointedSet k 1}
    (hf : CubeFam.Hom.index f = FinPtd.rho.{0} n i) : ∃ c, f = single i c := by
  obtain ⟨c, hc⟩ := exists_slot_eq_inr
    (show CubeFam.Hom.index f i = some 0 by rw [hf]; exact if_pos rfl)
  refine ⟨c, Subtype.ext (funext fun j => ?_)⟩
  change f.1 j = if j = i then Sum.inr ⟨0, c⟩ else Sum.inl PUnit.unit
  split_ifs with hj
  · rw [hj, hc]
  · exact slot_eq_inl (show CubeFam.Hom.index f j = none by rw [hf]; exact if_neg hj)

/-- The morphism `single i c` depends continuously on the cube `c`. -/
theorem continuous_single (i : Fin n) : Continuous fun c : RectEmb k => single i c := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  by_cases hj : j = i
  · simp only [hj, if_true]
    exact continuous_inr.comp continuous_sigmaMk
  · simp only [if_neg hj]
    exact continuous_const

/-- Every rectilinear embedding of the cube in itself is joined to the identity. -/
theorem joined_id (c : RectEmb k) : Joined (RectEmb.id k) c := by
  refine ⟨⟨⟨fun s => RectEmb.ofCoeff (fun l => (1 - (s : ℝ)) + s * c.scale l)
    (fun l => s * c.shift l) (fun l => ?_) (fun l => ?_), ?_⟩, ?_, ?_⟩⟩
  · rcases eq_or_lt_of_le s.2.2 with h | h
    · rw [h]
      linarith [c.scale_pos l]
    · nlinarith [mul_nonneg s.2.1 (c.scale_pos l).le]
  · obtain ⟨h₁, h₂⟩ := c.shift_bounds l
    constructor <;> nlinarith [s.2.1, s.2.2]
  · exact Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun l => by fun_prop)
      (continuous_pi fun l => by fun_prop)) _
  · exact RectEmb.ext (funext fun l => show (1 - (0 : ℝ)) + 0 * c.scale l = 1 by ring)
      (funext fun l => show (0 : ℝ) * c.shift l = 0 by ring)
  · exact RectEmb.ext (funext fun l => show (1 - (1 : ℝ)) + 1 * c.scale l = c.scale l by ring)
      (funext fun l => show (1 : ℝ) * c.shift l = c.shift l by ring)

/-- Two morphisms over one projection are joined by a path of morphisms. -/
theorem joined_single (i : Fin n) (c : RectEmb k) :
    Joined (single i (RectEmb.id k)) (single i c) :=
  (joined_id c).map (continuous_single i)

/-- A slot of a cube of `⟨1⟩`, read in the cube `i` of `⟨n⟩`. -/
def retarget (i : Fin n) : CubeFam.Slot k 1 → CubeFam.Slot k n :=
  Sum.map _root_.id fun s => ⟨i, s.2⟩

/-- The cubes of a retargeted slot. -/
theorem eq_of_retarget_eq_inr {i j : Fin n} {s : CubeFam.Slot k 1} {c : RectEmb k}
    (h : retarget i s = Sum.inr ⟨j, c⟩) : i = j ∧ s = Sum.inr ⟨0, c⟩ := by
  rcases s with u | ⟨l, c'⟩
  · exact (Sum.inl_ne_inr h).elim
  · obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
    have h' : (⟨i, c'⟩ : Σ _ : Fin n, RectEmb k) = ⟨j, c⟩ := Sum.inr.inj h
    obtain rfl : i = j := congrArg Sigma.fst h'
    obtain rfl : c' = c := eq_of_heq (Sigma.mk.inj h').2
    exact ⟨rfl, rfl⟩

/-- Composition with the projections out of `⟨n⟩` identifies the simplices of morphisms over `β`
with the families of simplices of morphisms over the composites of `β` with the `ρ^i`. -/
theorem existsUnique_comp_single (Z : CubeFam k)
    (β : (CubeFam.indexFunctor k).obj Z ⟶ (CubeFam.indexFunctor k).obj (pointedSet k n))
    (d : SimplexCategoryᵒᵖ) (g : Fin n → (sHom Z (pointedSet k 1)).obj d)
    (hg : ∀ i, CoherentNerve.Over (CubeFam.indexFunctor k)
      (β ≫ (CubeFam.indexFunctor k).map (single i (RectEmb.id k))) (g i)) :
    ∃! f : (sHom Z (pointedSet k n)).obj d, CoherentNerve.Over (CubeFam.indexFunctor k) β f ∧
      ∀ i, CoherentNerve.sComp f (CoherentNerve.constSimplex (single i (RectEmb.id k)) d) =
        g i := by
  simp only [over_indexFunctor_iff] at hg ⊢
  have hgi : ∀ i t a, CubeFam.Hom.index (familyOf (g i) t) a = (β a).bind (FinPtd.rho.{0} n i) :=
    fun i t a => (congrFun (hg i t) a).trans
      (congrArg (fun γ => (β a).bind γ) (index_single i (RectEmb.id k)))
  let y : stdSimplex ℝ (Fin (d.unop.len + 1)) → (Z ⟶ pointedSet k n) := fun t =>
    ⟨fun a => (β a).elim (Sum.inl PUnit.unit) fun i => retarget i ((familyOf (g i) t).1 a),
      fun a a' l c c' hne h h' => by
        have key : ∀ b (c : RectEmb k), ((β b).elim (Sum.inl PUnit.unit) fun i =>
            retarget i ((familyOf (g i) t).1 b)) = Sum.inr ⟨l, c⟩ →
              (familyOf (g l) t).1 b = Sum.inr ⟨0, c⟩ := by
          intro b c hb
          rcases hβ : β b with _ | i
          · rw [hβ] at hb
            exact (Sum.inl_ne_inr hb).elim
          · rw [hβ] at hb
            obtain ⟨rfl, hs⟩ := eq_of_retarget_eq_inr hb
            exact hs
        exact (familyOf (g l) t).2 a a' 0 c c' hne (key a c h) (key a' c' h')⟩
  have hy : Continuous y := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    rcases β a with _ | i
    · exact continuous_const
    · exact (Continuous.sumMap continuous_id (continuous_sigma fun _ =>
        (continuous_sigmaMk (σ := fun _ : Fin n => RectEmb k) (i := i)))).comp
        ((continuous_apply a).comp (continuous_subtype_val.comp (familyOf (g i)).continuous))
  refine ⟨simplexOf ⟨y, hy⟩, ⟨fun t => ?_, fun i => familyOf_ext fun t => ?_⟩, fun f hf =>
    familyOf_ext fun t => ?_⟩
  · rw [familyOf_simplexOf]
    funext a
    change ((β a).elim _ _ : CubeFam.Slot k n).index = β a
    rcases hβ : β a with _ | i
    · rfl
    · obtain ⟨c, hc⟩ := exists_slot_eq_inr (show CubeFam.Hom.index (familyOf (g i) t) a = some 0 by
        rw [hgi i t a, hβ]; exact if_pos rfl)
      simp only [Option.elim, hc]
      rfl
  · rw [familyOf_sComp, familyOf_constSimplex, familyOf_simplexOf]
    refine Subtype.ext (funext fun a => ?_)
    change CubeFam.Slot.comp (single i (RectEmb.id k)).1
      ((β a).elim (Sum.inl PUnit.unit) fun j => retarget j ((familyOf (g j) t).1 a)) = _
    rcases hβ : β a with _ | j
    · exact (slot_eq_inl (show CubeFam.Hom.index (familyOf (g i) t) a = none by
        rw [hgi i t a, hβ]; rfl)).symm
    · obtain ⟨c, hc⟩ := exists_slot_eq_inr (show CubeFam.Hom.index (familyOf (g j) t) a = some 0 by
        rw [hgi j t a, hβ]; exact if_pos rfl)
      simp only [Option.elim, hc]
      change CubeFam.Slot.comp (single i (RectEmb.id k)).1 (Sum.inr ⟨j, c⟩) = _
      by_cases hji : j = i
      · subst hji
        refine (CubeFam.Slot.comp_inr_inr _ j c
          (show (single j (RectEmb.id k)).1 j = _ from if_pos rfl)).trans ?_
        rw [RectEmb.id_comp]
        exact hc.symm
      · refine (CubeFam.Slot.comp_inr_inl _ j c
          (show (single i (RectEmb.id k)).1 j = _ from if_neg hji)).trans ?_
        exact (slot_eq_inl (show CubeFam.Hom.index (familyOf (g i) t) a = none by
          rw [hgi i t a, hβ]; exact if_neg hji)).symm
  · rw [familyOf_simplexOf]
    refine Subtype.ext (funext fun a => ?_)
    change (familyOf f t).1 a =
      (β a).elim (Sum.inl PUnit.unit) fun j => retarget j ((familyOf (g j) t).1 a)
    rcases hβ : β a with _ | j
    · exact slot_eq_inl ((congrFun (hf.1 t) a).trans hβ)
    · obtain ⟨c, hc⟩ := exists_slot_eq_inr ((congrFun (hf.1 t) a).trans hβ)
      simp only [Option.elim]
      rw [← hf.2 j, familyOf_sComp, familyOf_constSimplex]
      change _ = retarget j (CubeFam.Slot.comp (single j (RectEmb.id k)).1 ((familyOf f t).1 a))
      rw [hc]
      refine Eq.trans ?_ (congrArg (retarget j) (CubeFam.Slot.comp_inr_inr _ j c
        (show (single j (RectEmb.id k)).1 j = _ from if_pos rfl))).symm
      rw [RectEmb.id_comp]
      rfl

end Projections

end FoundationalLemmas.LittleCubes
