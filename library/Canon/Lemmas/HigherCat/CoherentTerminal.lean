import Canon.Lemmas.HigherCat.CoherentYoneda
import Mathlib.CategoryTheory.Thin

/-!
# Coherent transformations between constant diagrams over a shape with a last object

Over a thin category with an object `T` under every other one, a homotopy coherent natural
transformation from the point to a constant diagram is contracted onto its value at `T`: a chain
is continued by the arrow to `T` and the simplices are pushed onto the new last vertex.

## Main results

* `HigherCat.isWeakEquivalence_evalAt_const`: evaluation at `T` is a weak homotopy equivalence.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

/-- The function that keeps a new last element and is `θ` on the others. -/
def coneTopHom {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) : ⦋k + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i => Fin.lastCases (Fin.last (n + 1)) (fun j => (θ.toOrderHom j).castSucc) i, by
      intro i j h
      induction j using Fin.lastCases with
      | last => simp [Fin.le_last]
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd (h.trans_lt (Fin.castSucc_lt_last j)) (lt_irrefl _)
        | cast i => simpa using θ.toOrderHom.monotone (by simpa using h)⟩

/-- The contraction of `Δ[n]` onto a new last vertex: a pair is kept where the interval
coordinate is `0` and is the new vertex where it is `1`. -/
def simplexConeTop (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] where
  app m := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => if (SSet.stdSimplex.objEquiv x.2).toOrderHom i = 0
      then ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).castSucc else Fin.last _, by
      intro i j h
      have h2 := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h
      have h1 := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h
      dsimp only
      split_ifs with hi hj hj
      · exact Fin.castSucc_le_castSucc_iff.2 h1
      · exact Fin.le_last _
      · rw [hj] at h2
        exact absurd (le_antisymm h2 (Fin.zero_le _)) hi
      · exact le_rfl⟩)
  naturality m m' θ := by
    ext x
    rfl

/-- The contraction with a parameter object `K` along a map `u : K ⟶ Δ[1]`. -/
def simplexConeTopLift (n : ℕ) {K : SSet.{u}} (u : K ⟶ Δ[1]) : Δ[n] ⊗ K ⟶ Δ[n + 1] ⊗ K :=
  lift ((Δ[n] ◁ u) ≫ simplexConeTop n) (snd Δ[n] K)

/-- The contraction is natural in the simplex. -/
theorem whiskerRight_simplexConeTopLift {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) {K : SSet.{u}}
    (u : K ⟶ Δ[1]) :
    (SSet.stdSimplex.map θ ▷ K) ≫ simplexConeTopLift n u =
      simplexConeTopLift k u ≫ (SSet.stdSimplex.map (coneTopHom θ) ▷ K) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
  ext m ⟨t, a⟩
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
  funext i
  change (if (SSet.stdSimplex.objEquiv (u.app _ a)).toOrderHom i = 0
      then (θ.toOrderHom ((SSet.stdSimplex.objEquiv t).toOrderHom i)).castSucc
      else Fin.last (n + 1)) =
    Fin.lastCases (Fin.last (n + 1)) (fun j => (θ.toOrderHom j).castSucc)
      (if (SSet.stdSimplex.objEquiv (u.app _ a)).toOrderHom i = 0
        then ((SSet.stdSimplex.objEquiv t).toOrderHom i).castSucc else Fin.last (k + 1))
  split_ifs <;> simp

/-- At the end `0` of the interval the contraction is the face opposite to the new vertex. -/
theorem simplexConeTopLift_const_zero (n : ℕ) (K : SSet.{u}) :
    simplexConeTopLift n (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]) =
      SSet.stdSimplex.map (SimplexCategory.δ (Fin.last (n + 1))) ▷ K := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
  ext m ⟨t, a⟩
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
  funext i
  exact (Fin.succAbove_last_apply _).symm

/-- At the end `1` of the interval the contraction is constant at the new vertex. -/
theorem simplexConeTopLift_const_one (n : ℕ) (K : SSet.{u}) :
    simplexConeTopLift n (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (snd Δ[n] K) ≫
        (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) ▷ K) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
  ext m ⟨t, a⟩
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
  funext i
  rfl

/-- The contraction is natural in the parameter object. -/
theorem whiskerLeft_simplexConeTopLift (n : ℕ) {K K' : SSet.{u}} (κ : K' ⟶ K) (u : K ⟶ Δ[1]) :
    (Δ[n] ◁ κ) ≫ simplexConeTopLift n u =
      simplexConeTopLift n (κ ≫ u) ≫ (Δ[n + 1] ◁ κ) := by
  rw [simplexConeTopLift, simplexConeTopLift, comp_lift, lift_whiskerLeft, whiskerLeft_snd,
    ← MonoidalCategory.whiskerLeft_comp_assoc]

variable {J : Type} [SmallCategory J] [Quiver.IsThin J] {T : J} (t : ∀ j, j ⟶ T)

/-- A chain continued by the arrow to the last object. -/
def chainToTop {n : ℕ} (σ : ComposableArrows J n) : ComposableArrows J (n + 1) where
  obj i := Fin.lastCases T (fun j => σ.obj j) i
  map {i j} f := by
    induction j using Fin.lastCases with
    | last => exact t _ ≫ eqToHom (by simp)
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd ((leOfHom f).trans_lt (Fin.castSucc_lt_last j)) (lt_irrefl _)
      | cast i =>
        exact eqToHom (Fin.lastCases_castSucc (motive := fun _ => J) i) ≫
          σ.map (homOfLE (show i ≤ j from Fin.castSucc_le_castSucc_iff.1 (leOfHom f))) ≫
          eqToHom (Fin.lastCases_castSucc (motive := fun _ => J) j).symm
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Restricting a continued chain along a map that keeps the new element. -/
theorem nerve_map_coneTopHom {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (σ : ComposableArrows J n) :
    (nerve J).map (coneTopHom θ).op (chainToTop t σ) =
      chainToTop t ((nerve J).map θ.op σ) := by
  refine ComposableArrows.ext (fun i => ?_) fun _ _ => Subsingleton.elim _ _
  change Fin.lastCases (motive := fun _ => J) T (fun j => σ.obj j)
      (Fin.lastCases (motive := fun _ => Fin (n + 2)) (Fin.last (n + 1))
        (fun j => (θ.toOrderHom j).castSucc) i) =
    Fin.lastCases (motive := fun _ => J) T (fun j => σ.obj (θ.toOrderHom j)) i
  induction i using Fin.lastCases <;> simp

/-- Forgetting the new element gives back the chain. -/
theorem nerve_map_δ_last_chainToTop {n : ℕ} (σ : ComposableArrows J n) :
    (nerve J).map (SimplexCategory.δ (Fin.last (n + 1))).op (chainToTop t σ) = σ := by
  refine ComposableArrows.ext (fun i => ?_) fun _ _ => Subsingleton.elim _ _
  change Fin.lastCases T (fun j => σ.obj j) ((Fin.last (n + 1)).succAbove i) = σ.obj i
  simp

/-- The new element alone is the chain of length zero at the last object. -/
theorem nerve_map_const_last_chainToTop {n : ℕ} (σ : ComposableArrows J n) :
    (nerve J).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op (chainToTop t σ) =
      ComposableArrows.mk₀ T := by
  refine ComposableArrows.ext₀ ?_
  change Fin.lastCases T (fun j => σ.obj j) (Fin.last (n + 1)) = T
  simp

variable {W K : SSet.{u}}

omit [Quiver.IsThin J] in
/-- Between constant diagrams the coherence identity has no structure maps. -/
theorem CoherentFamily.IsCoherent.const_eq
    {φ : CoherentFamily (𝟙_ (J ⥤ SSet.{u})) ((Functor.const J).obj W) K} (h : φ.IsCoherent)
    {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (σ : ComposableArrows J n) :
    φ k ((nerve J).map θ.op σ) =
      𝟙_ SSet.{u} ◁ (SSet.stdSimplex.map θ ▷ K) ≫ φ n σ := by
  refine Eq.trans ?_ (h k n θ σ)
  exact ((congrArg (fun f => f ▷ (Δ[k] ⊗ K) ≫ φ k ((nerve J).map θ.op σ) ≫ 𝟙 W)
    ((𝟙_ (J ⥤ SSet.{u})).map_id σ.left)).trans
      ((congrArg (· ≫ φ k ((nerve J).map θ.op σ) ≫ 𝟙 W)
        (MonoidalCategory.id_whiskerRight _ _)).trans
          ((Category.id_comp _).trans (Category.comp_id _)))).symm

/-- The contraction of a family onto its value at the last object, along `u : K ⟶ Δ[1]`. -/
def CoherentFamily.contractTop (φ : CoherentFamily (𝟙_ (J ⥤ SSet.{u})) ((Functor.const J).obj W) K)
    (u : K ⟶ Δ[1]) : CoherentFamily (𝟙_ (J ⥤ SSet.{u})) ((Functor.const J).obj W) K :=
  fun n σ => 𝟙_ SSet.{u} ◁ simplexConeTopLift n u ≫ φ (n + 1) (chainToTop t σ)

/-- The contraction of a coherent family is coherent. -/
theorem CoherentFamily.IsCoherent.contractTop
    {φ : CoherentFamily (𝟙_ (J ⥤ SSet.{u})) ((Functor.const J).obj W) K} (h : φ.IsCoherent)
    (u : K ⟶ Δ[1]) : (φ.contractTop t u).IsCoherent := by
  intro k n θ σ
  refine ((congrArg (fun f => f ▷ (Δ[k] ⊗ K) ≫ φ.contractTop t u k ((nerve J).map θ.op σ) ≫ 𝟙 W)
    ((𝟙_ (J ⥤ SSet.{u})).map_id σ.left)).trans
      ((congrArg (· ≫ φ.contractTop t u k ((nerve J).map θ.op σ) ≫ 𝟙 W)
        (MonoidalCategory.id_whiskerRight _ _)).trans
          ((Category.id_comp _).trans (Category.comp_id _)))).trans ?_
  show 𝟙_ SSet.{u} ◁ simplexConeTopLift k u ≫
      φ (k + 1) (chainToTop t ((nerve J).map θ.op σ)) =
    𝟙_ SSet.{u} ◁ (SSet.stdSimplex.map θ ▷ K) ≫
      𝟙_ SSet.{u} ◁ simplexConeTopLift n u ≫ φ (n + 1) (chainToTop t σ)
  rw [← nerve_map_coneTopHom, h.const_eq]
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← whiskerRight_simplexConeTopLift,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The contraction of the coherent transformations, as a map from the cylinder. -/
def coherentNatContractionTop (W : SSet.{u}) :
    coherentNat (𝟙_ (J ⥤ SSet.{u})) ((Functor.const J).obj W) ⊗ Δ[1] ⟶
      coherentNat (𝟙_ (J ⥤ SSet.{u})) ((Functor.const J).obj W) where
  app Δ := ↾fun x =>
    ⟨x.1.1.contractTop t (SSet.yonedaEquiv.symm x.2), x.1.2.contractTop t _⟩
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    funext n σ
    change 𝟙_ SSet.{u} ◁ simplexConeTopLift n
          (SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map f x.2)) ≫
        (x.1.1.comap (SSet.stdSimplex.map f.unop)) (n + 1) (chainToTop t σ) =
      𝟙_ SSet.{u} ◁ (Δ[n] ◁ SSet.stdSimplex.map f.unop) ≫
        𝟙_ SSet.{u} ◁ simplexConeTopLift n (SSet.yonedaEquiv.symm x.2) ≫
          x.1.1 (n + 1) (chainToTop t σ)
    rw [← Category.assoc _ _ (x.1.1 (n + 1) (chainToTop t σ)),
      ← MonoidalCategory.whiskerLeft_comp, whiskerLeft_simplexConeTopLift,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Quiver.Hom.op_unop f,
      ← SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- The family with a given value on every chain. -/
def constValue (W : SSet.{u}) :
    W ⟶ coherentNat (𝟙_ (J ⥤ SSet.{u})) ((Functor.const J).obj W) where
  app Δ := ↾fun z => ⟨fun _ _ => snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm z,
    fun _ _ _ _ => rfl⟩
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_
    funext m σ
    show snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (W.map f z) = _
    rw [← Quiver.Hom.op_unop f, ← SSet.yonedaEquiv_symm_naturality_left]
    rfl

include t in
/-- Over a thin category with a last object `T`, evaluation at `T` is a weak homotopy equivalence
from the coherent transformations from the point to a constant diagram onto its value. -/
theorem isWeakEquivalence_evalAt_const (W : SSet.{u}) :
    IsWeakEquivalence (coherentNat.evalAt (F := 𝟙_ (J ⥤ SSet.{u}))
      (G := (Functor.const J).obj W) T PUnit.unit) := by
  refine isWeakEquivalence_of_homotopyInverse _ (constValue W) ?_ ?_
  · refine (HomotopyClass.mk_eq_of_homotopy ?_).symm
    exact
      { h := coherentNatContractionTop t W
        h₀ := by
          ext Δ φ
          refine Subtype.ext ?_
          funext n σ
          change 𝟙_ SSet.{u} ◁ simplexConeTopLift n (SSet.yonedaEquiv.symm
              ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)).app Δ φ)) ≫
            φ.1 (n + 1) (chainToTop t σ) = φ.1 n σ
          rw [yonedaEquiv_symm_const_app, simplexConeTopLift_const_zero, ← φ.2.const_eq,
            nerve_map_δ_last_chainToTop]
        h₁ := by
          ext Δ φ
          refine Subtype.ext ?_
          funext n σ
          change 𝟙_ SSet.{u} ◁ simplexConeTopLift n (SSet.yonedaEquiv.symm
              ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)).app Δ φ)) ≫
            φ.1 (n + 1) (chainToTop t σ) =
            snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm
              (SSet.yonedaEquiv (φ.1.evalAt T PUnit.unit))
          rw [yonedaEquiv_symm_const_app, simplexConeTopLift_const_one,
            MonoidalCategory.whiskerLeft_comp, Category.assoc, ← φ.2.const_eq,
            nerve_map_const_last_chainToTop, Equiv.symm_apply_apply]
          rfl
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }
  · refine congrArg HomotopyClass.mk ?_
    ext Δ z
    exact SSet.yonedaEquiv.apply_symm_apply z

end HigherCat
