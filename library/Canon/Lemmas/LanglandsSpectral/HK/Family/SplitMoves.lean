import Canon.InfinityCat.CorrespondenceFamily
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitParts

/-!
# Moves lifted to the points over the parts

Let `q : C ⟶ N(parts) × B'` be a left fibration, for instance the points over the parts of a
chain. A move of parts lifts to a homotopy of the points over the parts it is defined on, constant
on `B'`. It keeps a region given by classes of levels, sets of parts closed upwards and a simplicial
subset of `B'`.

## Main definitions and results

* `LanglandsSpectral.partsBase`, `LanglandsSpectral.levelMarking`,
  `LanglandsSpectral.pointsOverParts`
* `LanglandsSpectral.splitRegion`
* `LanglandsSpectral.exists_lift_move`, `LanglandsSpectral.IsMoveLift.mem_splitRegion`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
variable {B B' C : SSet.{w}} (q : C ⟶ nerve (SubOperation π σ) ⊗ B') (ρ : B' ⟶ B)

/-- The points over the parts, over the base and over the positions at their levels. -/
def partsBase : C ⟶ B ⊗ NFin.{w} :=
  lift (q ≫ snd _ _ ≫ ρ)
    (q ≫ fst _ _ ≫ (nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}))

/-- The edges along which the level stays and whose image in `B'` is in `D`. -/
def levelMarking (D : Set (B' _⦋1⦌)) : Set (C _⦋1⦌) :=
  {e | SubOperation.IsLevelEdge (q.app _ e).1 ∧ (q.app _ e).2 ∈ D}

/-- The points over a set of parts. -/
abbrev pointsOverParts (K : Set (SubOperation π σ)) : C.Subcomplex :=
  (partsIn σ K).preimage (q ≫ fst _ _)

/-- The points over a class of levels, over a set of parts or over a part of `B'`. -/
def splitRegion (𝒮 : LowerSet (Finset (Fin (n + 1)))) (K : Set (SubOperation π σ))
    (B₀ : B'.Subcomplex) : C.Subcomplex :=
  (levelsIn σ 𝒮 ⊔ partsIn σ K).preimage (q ≫ fst _ _) ⊔ B₀.preimage (q ≫ snd _ _)

/-- The parts of the vertices of a simplex over the parts. -/
theorem obj_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (c : C.obj d)
    (i : Fin (d'.unop.len + 1)) :
    (q.app d' (C.map θ c)).1.obj i = (q.app d c).1.obj (θ.unop.toOrderHom i) :=
  congrArg (fun z : (nerve (SubOperation π σ) ⊗ B').obj d' => z.1.obj i)
    (NatTrans.naturality_apply q θ c)

variable {K : Set (SubOperation π σ)} {μ : K → SubOperation π σ}

/-- A lift of the move `μ` to the points over the parts it is defined on, constant on `B'`. -/
structure IsMoveLift (hμ : IsMove μ) (H : (pointsOverParts q K : SSet.{w}) ⊗ Δ[1] ⟶ C) : Prop where
  /-- The homotopy starts at the inclusion. -/
  start : SSet.ι₀ ≫ H = (pointsOverParts q K).ι
  /-- The homotopy lies over that of the move and is constant on `B'`. -/
  over : H ≫ q = lift
    (Subcomplex.lift (B := partsIn σ K) ((pointsOverParts q K).ι ≫ q ≫ fst _ _)
      (by rintro d _ ⟨x, rfl⟩; exact x.2) ▷ Δ[1] ≫ moveHomotopy hμ)
    (fst _ _ ≫ (pointsOverParts q K).ι ≫ q ≫ snd _ _)

/-- Moves lift to the points over the parts along a left fibration. -/
theorem exists_lift_move (hq : leftFibrations q) (hμ : IsMove μ) :
    ∃ H, IsMoveLift q hμ H := by
  let toK : (pointsOverParts q K : SSet.{w}) ⟶ (partsIn σ K : SSet.{w}) :=
    Subcomplex.lift ((pointsOverParts q K).ι ≫ q ≫ fst _ _) (by rintro d _ ⟨x, rfl⟩; exact x.2)
  obtain ⟨H, hH, -, hH₀⟩ := SSet.leftFibrations.exists_homotopy_lift hq
    (⊥ : (pointsOverParts q K : SSet.{w}).Subcomplex).ι
    (lift (toK ▷ Δ[1] ≫ moveHomotopy hμ) (fst _ _ ≫ (pointsOverParts q K).ι ≫ q ≫ snd _ _))
    (fst _ _ ≫ Subfunctor.ι _ ≫ (pointsOverParts q K).ι) (pointsOverParts q K).ι
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim))
    (by
      refine (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [Category.assoc, Category.assoc, lift_fst, ← Category.assoc SSet.ι₀, SSet.ι₀_comp,
          Category.assoc, ι₀_moveHomotopy]
        rfl
      · rw [Category.assoc, Category.assoc, lift_snd, SSet.ι₀_fst_assoc])
    (by ext d x; exact x.2.elim)
  exact ⟨H, hH₀, hH⟩

namespace IsMoveLift

variable {q} {hμ : IsMove μ} {H : (pointsOverParts q K : SSet.{w}) ⊗ Δ[1] ⟶ C}
    (hH : IsMoveLift q hμ H)
  {d : SimplexCategoryᵒᵖ} (x : ((pointsOverParts q K : SSet.{w}) ⊗ Δ[1]).obj d)

include hH

/-- The lifted homotopy over the parts and over `B'`. -/
theorem over_app : q.app d (H.app d x) =
    (((moveHomotopy hμ).app d (⟨(q.app d x.1.1).1, x.1.2⟩, x.2), (q.app d x.1.1).2) :
      (nerve (SubOperation π σ) ⊗ B').obj d) := by
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app hH.over d) x :
    q.app d (H.app d x) = _)).trans ?_
  rfl

/-- The parts of the lifted homotopy. -/
theorem obj_app (i : Fin (d.unop.len + 1)) :
    (q.app d (H.app d x)).1.obj i =
      moveObj μ ⟨(q.app d x.1.1).1.obj i, x.1.2 i⟩ (stdSimplex.asOrderHom x.2 i) :=
  (congrArg (fun z : (nerve (SubOperation π σ) ⊗ B').obj d => z.1.obj i) (hH.over_app x)).trans
    (moveHomotopy_obj hμ _ i)

/-- The component in `B'` of the lifted homotopy. -/
theorem snd_app : (q.app d (H.app d x)).2 = (q.app d x.1.1).2 := by
  rw [hH.over_app x]

/-- The start of the lifted homotopy. -/
theorem app_zero (h : ∀ i, stdSimplex.asOrderHom x.2 i = 0) : H.app d x = x.1.1 := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hH.start d) x.1)
  exact congrArg (fun t => H.app d (x.1, t)) (stdSimplex.ext _ _ fun i => (h i).trans rfl)

/-- The lifted homotopy keeps a set of parts that the move keeps. -/
theorem mem_pointsOverParts {L : Set (SubOperation π σ)} (hL : ∀ y : K, y.1 ∈ L → μ y ∈ L)
    (hx : x.1.1 ∈ (pointsOverParts q L).obj d) : H.app d x ∈ (pointsOverParts q L).obj d :=
      fun i => by
  exact (congrArg (fun z : (nerve (SubOperation π σ) ⊗ B').obj d => z.1.obj i ∈ L)
    (hH.over_app x)).mpr (moveHomotopy_mem_partsIn hμ hL (⟨(q.app d x.1.1).1, x.1.2⟩, x.2) hx i)

/-- The levels of the lifted homotopy. -/
theorem levels_app : levels σ (q.app d (H.app d x)).1 =
    levels σ ((moveHomotopy hμ).app d (⟨(q.app d x.1.1).1, x.1.2⟩, x.2)) := by
  rw [hH.over_app x]

/-- The lifted homotopy of a move that adds no level but `k` keeps a region split at `k`. -/
theorem mem_splitRegion {k : Fin (n + 1)} {𝒮 : LowerSet (Finset (Fin (n + 1)))}
    (h𝒮 : ∀ S ∈ 𝒮, insert k S ∈ 𝒮)
    (hlev : ∀ y : K, ∀ l ∈ [(μ y).first, (μ y).level, (μ y).last],
      l = k ∨ l = y.1.first ∨ l = y.1.level ∨ l = y.1.last)
    {L : Set (SubOperation π σ)} (hL : ∀ y z : SubOperation π σ, (y ⟶ z) → y ∈ L → z ∈ L)
    {B₀ : B'.Subcomplex} (hx : x.1.1 ∈ (splitRegion q 𝒮 L B₀).obj d) :
    H.app d x ∈ (splitRegion q 𝒮 L B₀).obj d := by
  rcases hx with (hx | hx) | hx
  · refine Or.inl (Or.inl ?_)
    change levels σ (q.app d (H.app d x)).1 ∈ 𝒮
    rw [hH.levels_app]
    exact moveHomotopy_mem_levelsIn hμ h𝒮 hlev _ hx
  · exact Or.inl (Or.inr (hH.mem_pointsOverParts x (fun y => hL _ _ (hμ.unit y).some) hx))
  · refine Or.inr ?_
    change (q.app d (H.app d x)).2 ∈ B₀.obj d
    rw [hH.snd_app]
    exact hx

end IsMoveLift

end LanglandsSpectral
