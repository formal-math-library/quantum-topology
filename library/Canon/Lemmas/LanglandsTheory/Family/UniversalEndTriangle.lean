import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites
import Canon.Lemmas.LanglandsTheory.Family.UniversalHomotopy
import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges
import Canon.Lemmas.LanglandsSpectral.HK.Family.InitialEdgeTriangle

/-!
# Universal values move along a triangle that is constant at its end

Over the chain of an edge followed by the identity of its end a section with the given part over
`{0, 1}` and invertible components over the last step has on its part over `{0, 2}` universal
values exactly where the given part has: the moves of the levels to `1` join it to the degenerate
section by two homotopies with coCartesian components at the parts of the outputs.

## Main results

* `LanglandsTheory.isUniversalEdge_of_endTriangle`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.MarkedPair LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- The homotopy of a rule followed by a section, with the time last. -/
abbrev movedSection {σ : ComposableArrows O 1} (μ : LevelMove)
    (s : partPoints ω (endChain σ) ⟶ E) : partPoints ω (endChain σ) ⊗ Δ[1] ⟶ E :=
  lift (snd _ _) (fst _ _) ≫ μ.homotopy ω ≫ s

/-- The homotopy followed by a section lies over the base. -/
theorem movedSection_comp {σ : ComposableArrows O 1} (μ : LevelMove)
    {s : partPoints ω (endChain σ) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (endChain σ) s) :
    movedSection μ s ≫ p = fst _ _ ≫ partPoints.base ω β (endChain σ) := by
  rw [Category.assoc, Category.assoc, hs.1, μ.homotopy_base ω β, lift_snd_assoc]

variable [Quasicategory B] (hp : InnerFibration p)

include hp in
/-- **Universal values move along a triangle that is constant at its end**, when the components of
the triangle over its last step are coCartesian. -/
theorem isUniversalEdge_of_endTriangle (e : (correspondenceFamily ω β p) _⦋1⦌)
    {s : partPoints ω (endChain e.1) ⟶ E} (hs : IsCorrespondenceSection ω β p (endChain e.1) s)
    (h₂ : (correspondenceFamily ω β p).δ 2
      (⟨endChain e.1, s, hs⟩ : (correspondenceFamily ω β p).obj (op ⦋2⦌)) = e)
    (hg : ∀ z : (partPoints ω ((endChain e.1).whiskerLeft
        (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor)) _⦋1⦌,
      tripleOf (partAt ω _ z 0) = mkTriple (n := 1) 0 0 1 →
      tripleOf (partAt ω _ z 1) = mkTriple (n := 1) 1 1 1 →
      (∃ v, (pullback.snd _ ω).app _ z = W.σ 0 v) →
      IsCoCartesianEdge p ((partPoints.restrict ω (endChain e.1)
        (SimplexCategory.δ (0 : Fin 3)).toOrderHom ≫ s).app _ z))
    (he : IsUniversalEdge ω β p e) :
    IsUniversalEdge ω β p ((correspondenceFamily ω β p).δ 1
      (⟨endChain e.1, s, hs⟩ : (correspondenceFamily ω β p).obj (op ⦋2⦌))) := by
  intro (c : Fin (π.obj ((endChain e.1).obj 2)).card)
  -- the start of both homotopies
  let M : partPoints ω (endChain e.1) ⟶ E := atTime 0 _ ≫ levelMoveToId.homotopy ω ≫ s
  have hM : IsCorrespondenceSection ω β p (endChain e.1) M := by
    refine ⟨?_, fun z hz => hs.2 _ (levelMoveToId.levelEdge_atTime hz 0)⟩
    rw [Category.assoc, Category.assoc, hs.1, levelMoveToId.homotopy_base ω β,
      ← Category.assoc]
    exact (congrArg (· ≫ _) (lift_snd _ _)).trans (Category.id_comp _)
  have hflip : ∀ (ε : Fin 2) (j : partPoints ω (endChain e.1) ⟶ partPoints ω (endChain e.1) ⊗ Δ[1]),
      j ≫ lift (snd _ _) (fst _ _) = atTime ε _ → ∀ μ : LevelMove,
      j ≫ movedSection μ s = atTime ε _ ≫ μ.homotopy ω ≫ s := fun ε j h μ => by
    rw [← Category.assoc, h]
  have hι₀ : (ι₀ : partPoints ω (endChain e.1) ⟶ _) ≫ lift (snd _ _) (fst _ _) = atTime 0 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have hι₁ : (ι₁ : partPoints ω (endChain e.1) ⟶ _) ≫ lift (snd _ _) (fst _ _) = atTime 1 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  -- the moved end is the degenerate section
  have hend : atTime 1 _ ≫ levelMoveToEdge.homotopy ω ≫ s = endSection e := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_
    let y := (levelMoveToEdge.homotopy ω).app Δ
      ((atTime 1 (partPoints ω (endChain e.1))).app Δ z)
    obtain ⟨a, ha⟩ := exists_restrict_eq ω (endChain e.1)
      (τ := (SimplexCategory.δ 2).toOrderHom) Fin.succAbove_right_injective (z := y)
      fun l hl => (by decide : ∀ l ∈ ({0, 1} : Finset (Fin 3)),
          ∃ i, (SimplexCategory.δ (n := 1) 2).toOrderHom i = l) l
        ((levelMoveToEdge_end_mem z : _) hl)
    change s.app Δ y = _
    rw [← ha]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (eq_of_face_eq e
      (δ_comp_σ_succ_apply (i := (1 : Fin 2)) e) ⟨_, hs.restrict _ _ _ _⟩ h₂) Δ) a).trans ?_
    change (endSection e).app Δ ((partPoints.restrict ω (endChain e.1) _).app Δ a) = _
    rw [ha]
    exact congrArg (e.2.1.app Δ) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (levelMoveToEdge.homotopy_restrict ω) Δ) ((atTime 1 (partPoints ω (endChain e.1))).app Δ z))
  -- the part at the start and the part at the end
  let τ : Fin 2 →o Fin 3 := (SimplexCategory.δ (n := 1) 1).toOrderHom
  let f := (SubOperation.restrict (π := π) (endChain e.1) τ).map
    (pushHom (σ := (endChain e.1).whiskerLeft τ.monotone.functor) c)
  have hlevel : ∀ (x : SubOperation π (endChain e.1)) (μ : LevelMove),
      μ.level 0 x.level = μ.level 1 x.level → ∀ v : (partSpace ω x) _⦋0⦌,
      IsCoCartesianEdge p ((movedSection μ s).app _
        ((toPoints ω (endChain e.1) x).app _ ((partSpace ω x).σ 0 v),
          SSet.yonedaEquiv (𝟙 Δ[1]))) := fun x μ hx v => by
    refine hs.2 _ ?_
    have h := μ.levelEdge_component (ω := ω) (y := (toPoints ω (endChain e.1) x).app _ v)
      (by rw [show partAt ω _ _ 0 = x from fst_toPoints_obj x v 0]; exact hx)
    rw [show (partPoints ω (endChain e.1)).σ 0 ((toPoints ω (endChain e.1) x).app _ v) =
      (toPoints ω (endChain e.1) x).app _ ((partSpace ω x).σ 0 v) from
      (NatTrans.naturality_apply (toPoints ω (endChain e.1) x)
        (SimplexCategory.σ (0 : Fin 1)).op v).symm] at h
    exact h
  have hy : ∀ v : (partSpace ω (⟨2, 2, 2, le_rfl, le_rfl, c⟩ : SubOperation π (endChain e.1))) _⦋0⦌,
      IsCoCartesianEdge p ((movedSection levelMoveToId s).app _
        ((toPoints ω (endChain e.1) _).app _ ((partSpace ω _).σ 0 v),
          SSet.yonedaEquiv (𝟙 Δ[1]))) := fun v => by
    let u := (toPoints ω (endChain e.1) (⟨2, 2, 2, le_rfl, le_rfl, c⟩ :
      SubOperation π (endChain e.1))).app _ v
    let y := (levelMoveToId.homotopy ω).app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (𝟙 _), (partPoints ω (endChain e.1)).σ 0 u)
    have hy₀ : ∀ k, partAt ω (endChain e.1) y k =
        levelMoveToId.obj (k : Fin 2) ⟨2, 2, 2, le_rfl, le_rfl, c⟩ := fun k => by
      refine (levelMoveToId.partAt_homotopy ω _ k).trans (congrArg (levelMoveToId.obj k) ?_)
      exact (partAt_map ω (endChain e.1) (SimplexCategory.σ 0).op u k).trans
        (fst_toPoints_obj _ _ _)
    obtain ⟨z, hz⟩ := exists_restrict_eq ω (endChain e.1)
      (τ := (SimplexCategory.δ (n := 1) 0).toOrderHom) (Fin.succAbove_right_injective (p := 0))
      (z := y)
      ((levelsOf_subset_iff ω _ y _).2 fun k => by
        rw [hy₀]
        exact (by decide : ∀ t : Fin 2,
          levelMoveToId.first t 2 ∈ Set.range (SimplexCategory.δ (n := 1) 0).toOrderHom ∧
          levelMoveToId.level t 2 ∈ Set.range (SimplexCategory.δ (n := 1) 0).toOrderHom ∧
          levelMoveToId.last t 2 ∈ Set.range (SimplexCategory.δ (n := 1) 0).toOrderHom) k)
    have hz' : ∀ k, tripleMap (SimplexCategory.δ (0 : Fin 3)).toOrderHom
        (tripleOf (partAt ω _ z k)) =
        tripleOf (levelMoveToId.obj (k : Fin 2)
          (⟨2, 2, 2, le_rfl, le_rfl, c⟩ : SubOperation π (endChain e.1))) := fun k =>
      (congrArg tripleOf ((partAt_restrict ω (endChain e.1) _ z k).symm.trans
        ((congrArg (fun a => partAt ω (endChain e.1) a k) hz).trans (hy₀ k))) :)
    have hinj : Function.Injective
        (tripleMap (SimplexCategory.δ (0 : Fin 3)).toOrderHom) := by decide
    have key := hg z (hinj ((hz' 0).trans (Subtype.ext rfl))) (hinj ((hz' 1).trans
      (Subtype.ext rfl))) ?_
    · change IsCoCartesianEdge p (s.app _ ((partPoints.restrict ω _ _).app _ z)) at key
      rw [hz] at key
      change IsCoCartesianEdge p (s.app _ y) at key
      rw [show y = (levelMoveToId.homotopy ω).app _ (stdSimplex.objEquiv.symm (𝟙 _),
        (toPoints ω (endChain e.1) _).app _ ((partSpace ω _).σ 0 v)) from
        congrArg (fun a => (levelMoveToId.homotopy ω).app _
          (stdSimplex.objEquiv.symm (𝟙 _), a))
          (NatTrans.naturality_apply (toPoints ω (endChain e.1) _)
            (SimplexCategory.σ (0 : Fin 1)).op v).symm] at key
      exact key
    · refine ⟨(pullback.snd _ ω).app _ u, ?_⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (restrict_snd ω (σ := endChain e.1) _) _) z).symm.trans ?_
      refine ((congrArg _ hz).trans ?_)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (levelMoveToId.homotopy_snd ω) _) _).trans
        (NatTrans.naturality_apply (pullback.snd _ ω) (SimplexCategory.σ (0 : Fin 1)).op u)
  refine (isUniversalValue_restrict_iff τ hs _).2 ?_
  refine (isUniversalValue_iff_of_homotopy hM hs (movedSection levelMoveToId s)
    (movedSection_comp _ hs) (hflip 0 _ hι₀ _)
    ((hflip 1 _ hι₁ _).trans (by rw [← Category.assoc, levelMoveToId_end, Category.id_comp]))
    hp f (hlevel _ _ rfl) hy (𝟙 _)).1 ?_
  refine (isUniversalValue_iff_of_homotopy hM (isCorrespondenceSection_endSection e)
    (movedSection levelMoveToEdge s) (movedSection_comp _ hs)
    ((hflip 0 _ hι₀ _).trans (by
      rw [← Category.assoc, ← levelMove_start_eq, Category.assoc]))
    ((hflip 1 _ hι₁ _).trans hend) hp f (hlevel _ _ rfl) (hlevel _ _ rfl) (𝟙 _)).2 ?_
  exact (isUniversalValue_restrict_iff endLevel e.2.2 _).2 (he c)

end LanglandsTheory

end
