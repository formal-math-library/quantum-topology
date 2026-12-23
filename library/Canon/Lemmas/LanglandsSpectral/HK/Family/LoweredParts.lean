import Canon.Lemmas.InfinityCat.ArrowFamily
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.LanglandsSpectral.HK.Family.DeformationFixing
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartPointsFaces
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitParts

/-!
# Lowering the levels of parts over spaces that depend only on the output

Let `g` be a monotone map of levels below the identity.  Every part receives a map from the part
with the same last level and output, first level `0` and its level lowered by `g`, and this map
keeps the output.  Where the spaces over the operations depend only on the outputs these maps lift
to a deformation of the points over the parts, so marked sections extend from the lowered parts.

## Main definitions and results

* `LanglandsSpectral.LiftsAlongOutputs`: the spaces depend only on the output.
* `LanglandsSpectral.lowerPart`: the lowered part.
* `LanglandsSpectral.extendsFixing_of_lower`: sections extend from the lowered parts.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B)

/-- The spaces over the operations depend only on the output: families of arrows of operations
that change only the inputs lift to them from their ends, constant in the base and relative to
any part where they are constant. -/
def LiftsAlongOutputs : Prop :=
  ∀ ⦃C : SSet.{w}⦄ (θ : C ⟶ nerve (Arrow (Operation π))),
    (∀ c : C _⦋0⦌, ∃ h : (nerveEquiv (θ.app _ c)).right.tgt = (nerveEquiv (θ.app _ c)).left.tgt,
      (nerveEquiv (θ.app _ c)).hom.post = eqToHom h) →
    ∀ (A : C.Subcomplex) (w : C ⟶ W), w ≫ ω = θ ≫ nerveMap Arrow.rightFunc →
      A.ι ▷ Δ[1] ≫ nerveArrowCylinder θ = fst _ _ ≫ A.ι ≫ w ≫ ω →
        ∃ l : C ⊗ Δ[1] ⟶ W, ι₁ ≫ l = w ∧ A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ w ∧
          l ≫ ω = nerveArrowCylinder θ ∧ l ≫ β = fst _ _ ≫ w ≫ β

variable {ω β} {n : ℕ} {σ : ComposableArrows O n}
  {g : Fin (n + 1) →o Fin (n + 1)} (hg : ∀ l, g l ≤ l)

/-- The part with first level `0`, the level lowered by `g`, and the same last level and
output. -/
def lowerPart (x : SubOperation π σ) : SubOperation π σ :=
  ⟨0, g x.level, x.last, Fin.zero_le _, (hg _).trans x.le_last, x.root⟩

/-- Lowering as a functor of parts. -/
def lowerFunctor : SubOperation π σ ⥤ SubOperation π σ where
  obj := lowerPart hg
  map f := ⟨le_rfl, g.monotone f.level_le, f.last_le, f.map_root⟩
  map_id _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  map_comp _ _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- A lowered part maps to the part. -/
def lowerHom (x : SubOperation π σ) : lowerPart hg x ⟶ x :=
  ⟨Fin.zero_le _, hg _, le_rfl, positionMap_map_self _ _⟩

/-- The maps from the lowered parts, naturally. -/
def lowerTrans : lowerFunctor hg ⟶ 𝟭 (SubOperation π σ) where
  app := lowerHom hg
  naturality _ _ _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- The arrows of operations under the maps from the lowered parts. -/
def lowerArrows : SubOperation π σ ⥤ Arrow (Operation π) where
  obj x := Arrow.mk ((SubOperation.toOperation σ).map (lowerHom hg x))
  map f := Arrow.homMk ((SubOperation.toOperation σ).map ((lowerFunctor hg).map f))
    ((SubOperation.toOperation σ).map f)
    (((SubOperation.toOperation σ).map_comp _ _).symm.trans ((congrArg
      (SubOperation.toOperation σ).map ((lowerTrans hg).naturality f)).trans
        ((SubOperation.toOperation σ).map_comp _ _)))
  map_id _ := Arrow.hom_ext _ _ ((congrArg _ ((lowerFunctor hg).map_id _)).trans
    ((SubOperation.toOperation σ).map_id _)) ((SubOperation.toOperation σ).map_id _)
  map_comp f f' := Arrow.hom_ext _ _ ((congrArg _ ((lowerFunctor hg).map_comp f f')).trans
    ((SubOperation.toOperation σ).map_comp _ _)) ((SubOperation.toOperation σ).map_comp f f')

/-- The arrows of the lowered parts have the cylinder of the maps from them. -/
theorem nerveArrowCylinder_lowerArrows :
    nerveArrowCylinder (nerveMap (lowerArrows (π := π) (σ := σ) hg)) =
      nerveHomotopy (lowerTrans hg) ≫ nerveMap (SubOperation.toOperation σ) :=
  (nerveMap_whiskerRight_nerveHomotopy _ _).trans
    ((nerveHomotopy_congr (β := Functor.whiskerRight (lowerTrans hg) (SubOperation.toOperation σ))
      rfl rfl fun _ => HEq.rfl).trans
      (nerveHomotopy_whiskerRight _ _).symm)

/-- The parts of a mixed chain. -/
theorem obj_nerveHomotopy_lower {d : SimplexCategoryᵒᵖ}
    (z : (nerve (SubOperation π σ)).obj d) (t : (Δ[1] : SSet.{w}).obj d)
    (i : Fin (d.unop.len + 1)) :
    ((nerveHomotopy (lowerTrans hg)).app d (z, t)).obj i =
      if stdSimplex.asOrderHom t i = 0 then lowerPart hg (z.obj i) else z.obj i := by
  change (transformationFunctor (lowerTrans hg)).obj (stdSimplex.asOrderHom t i, z.obj i) = _
  rcases Fin.exists_fin_two.1 ⟨stdSimplex.asOrderHom t i, rfl⟩ with h | h <;> rw [h] <;> rfl

/-- **The deformation of the points over the parts to the lowered ones.** -/
theorem exists_lowerHomotopy (hW : LiftsAlongOutputs ω β) :
    ∃ H : (Δ[1] : SSet.{w}) ⊗ partPoints ω σ ⟶ partPoints ω σ,
      atTime 1 (partPoints ω σ) ≫ H = 𝟙 _ ∧
      ∀ (d : SimplexCategoryᵒᵖ) (z : ((Δ[1] : SSet.{w}) ⊗ partPoints ω σ).obj d)
        (i : Fin (d.unop.len + 1)), partAt ω σ (H.app d z) i =
          if stdSimplex.asOrderHom z.1 i = 0 then lowerPart hg (partAt ω σ z.2 i)
          else partAt ω σ z.2 i := by
  let C := partPoints ω σ
  let q : C ⟶ nerve (SubOperation π σ) := pullback.fst _ ω
  obtain ⟨l, hl₁, -, hlω, -⟩ := hW (q ≫ nerveMap (lowerArrows hg))
    (fun c => by
      have e : ∀ x : SubOperation π σ, ∃ h : ((lowerArrows hg).obj x).right.tgt =
          ((lowerArrows hg).obj x).left.tgt, ((lowerArrows hg).obj x).hom.post = eqToHom h :=
        fun x => ⟨rfl, σ.map_id _⟩
      exact e ((q.app _ c).obj 0)) ⊥ (pullback.snd _ ω)
    (pullback.condition.symm.trans (Category.assoc q (nerveMap (lowerArrows hg))
      (nerveMap Arrow.rightFunc)).symm)
    (by ext d ⟨⟨_, h⟩, _⟩; exact h.elim)
  let H : C ⊗ Δ[1] ⟶ C := pullback.lift (q ▷ Δ[1] ≫ nerveHomotopy (lowerTrans hg)) l (by
    rw [Category.assoc, hlω, ← nerveArrowCylinder_lowerArrows]
    change q ▷ Δ[1] ≫ nerveMap (lowerArrows hg) ▷ Δ[1] ≫ _ = _
    rw [← comp_whiskerRight_assoc])
  have hfst : H ≫ q = q ▷ Δ[1] ≫ nerveHomotopy (lowerTrans hg) := pullback.lift_fst _ _ _
  refine ⟨lift (snd _ _) (fst _ _) ≫ H, ?_, fun d z i => ?_⟩
  · have e : atTime 1 C ≫ lift (snd _ _) (fst _ _) = ι₁ := by ext <;> rfl
    rw [← Category.assoc, e]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.id_comp, hfst, ι₁_comp_assoc, ι₁_nerveHomotopy]
      rfl
    · rw [Category.assoc, Category.id_comp, pullback.lift_snd, hl₁]
  · refine (congrArg (fun y => y.obj i)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hfst d)
        ((z.2, z.1) : (C ⊗ Δ[1]).obj d))).trans ?_
    exact obj_nerveHomotopy_lower hg (q.app d z.2) z.1 i

variable [Quasicategory (B ⊗ NFin.{w})] {p : E ⟶ B ⊗ NFin.{w}}

/-- **Sections extend from the lowered parts** when the edges from the lowered parts are marked
and lowering keeps marked edges: here marking is a relation of parts. -/
theorem extendsFixing_of_lower (hp : IsCoCartesianFibration p) (hW : LiftsAlongOutputs ω β)
    {R : SubOperation π σ → SubOperation π σ → Prop} (hR : ∀ x, R (lowerPart hg x) x)
    (hR' : ∀ x y, R x y → R (lowerPart hg x) (lowerPart hg y))
    {A : (nerve (SubOperation π σ)).Subcomplex}
    (h₀ : ∀ (d : SimplexCategoryᵒᵖ) (z : (nerve (SubOperation π σ)).obj d),
      z ⋙ lowerFunctor hg ∈ A.obj d)
    (hA : ∀ (d : SimplexCategoryᵒᵖ) (z : (nerve (SubOperation π σ)).obj d)
      (t : (Δ[1] : SSet.{w}).obj d), z ∈ A.obj d →
        (nerveHomotopy (lowerTrans hg)).app d (z, t) ∈ A.obj d)
    {P₀ : (partPoints ω σ).Subcomplex} {d : (P₀ : SSet.{w}) ⟶ E}
    (hP₀ : P₀ ≤ A.preimage (pullback.fst _ ω)) :
    ExtendsFixing p (partPoints.base ω β σ)
      {e | R (partAt ω σ e 0) (partAt ω σ e 1)} d (A.preimage (pullback.fst _ ω)) ⊤ := by
  obtain ⟨H, h₁, hobj⟩ := exists_lowerHomotopy hg hW
  refine ExtendsFixing.of_deformation hp _ hP₀ H h₁ ?_ ?_ (fun c => ?_) fun e he => ?_
  · rintro Δ _ ⟨x, rfl⟩
    refine (congrArg (· ∈ A.obj Δ) (chain_ext fun i => ?_)).mpr
      (h₀ Δ ((pullback.fst _ ω : partPoints ω σ ⟶ _).app Δ x))
    exact (hobj Δ _ i).trans (if_pos rfl)
  · rintro Δ _ ⟨⟨t, x, hx⟩, rfl⟩
    refine (congrArg (· ∈ A.obj Δ) (chain_ext fun i => ?_)).mpr (hA Δ _ t hx)
    exact (hobj Δ (t, x) i).trans (obj_nerveHomotopy_lower hg _ t i).symm
  · change R (partAt ω σ _ 0) (partAt ω σ _ 1)
    refine (congrArg₂ R (hobj _ _ 0) (hobj _ _ 1)).mpr ?_
    have e : ∀ k, partAt ω σ ((partPoints ω σ).σ 0 c) k = partAt ω σ c 0 := fun k =>
      (partAt_map ω σ (SimplexCategory.σ 0).op c k).trans
        (congrArg _ (Subsingleton.elim (α := Fin 1) _ _))
    rw [e, e]
    exact hR _
  · change R (partAt ω σ _ 0) (partAt ω σ _ 1)
    have h := hobj _ ((atTime 0 (partPoints ω σ)).app _ e)
    exact ((h 0).trans (if_pos rfl)).symm ▸ ((h 1).trans (if_pos rfl)).symm ▸ hR' _ _ he

end LanglandsSpectral
