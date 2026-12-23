import Canon.Lemmas.LanglandsSpectral.HK.Family.PartLevels
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitParts

/-!
# Moves of the levels over a chain that is constant at its end

In the chain `X ⟶ Y ⟶ Y` obtained from an edge by repeating its end, the levels `1` and `2` have
the same tuple.  So a part may move its levels between them without changing its operation, and a
monotone rule for doing so gives a homotopy of the points over the parts that lies over the points
over the parts of the edge, so is constant in the base.

## Main definitions and results

* `LanglandsSpectral.endChain`: the chain.
* `LanglandsSpectral.LevelMove`: a rule, with `LevelMove.homotopy` its homotopy.
* `LanglandsSpectral.levelMoveToId`, `levelMoveToEdge`, `levelMoveToLast`: the three rules used.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (σ : ComposableArrows O 1)

/-- The map of levels that identifies the last two. -/
abbrev endLevel : Fin 3 →o Fin 2 :=
  (SimplexCategory.σ (n := 1) 1).toOrderHom

/-- The chain of an edge followed by the identity of its end. -/
abbrev endChain : ComposableArrows O 2 :=
  σ.whiskerLeft endLevel.monotone.functor

/-- A monotone rule moving the first, intermediate and last levels within the classes of the
levels with the same tuple. -/
structure LevelMove where
  /-- The first levels at the two times. -/
  first : Fin 2 → Fin 3 → Fin 3
  /-- The intermediate levels at the two times. -/
  level : Fin 2 → Fin 3 → Fin 3
  /-- The last levels at the two times. -/
  last : Fin 2 → Fin 3 → Fin 3
  /-- The rule is monotone, as maps of parts are. -/
  mono : ∀ s t a a', s ≤ t → a ≤ a' →
    first s a ≤ first t a' ∧ level s a ≤ level t a' ∧ last t a ≤ last s a'
  /-- The moved levels are ordered. -/
  ordered : ∀ t a l b, a ≤ l → l ≤ b → first t a ≤ level t l ∧ level t l ≤ last t b
  /-- The tuples are kept. -/
  collapse : ∀ t a, endLevel (first t a) = endLevel a ∧ endLevel (level t a) = endLevel a ∧
    endLevel (last t a) = endLevel a

/-- From the parts clipped at level `1` to the parts. -/
def levelMoveToId : LevelMove where
  first := ![fun a => min a 1, id]
  level := ![fun a => min a 1, id]
  last := ![id, id]
  mono := by decide
  ordered := by decide
  collapse := by decide

/-- From the parts clipped at level `1` to the parts of the edge. -/
def levelMoveToEdge : LevelMove where
  first := ![fun a => min a 1, fun a => min a 1]
  level := ![fun a => min a 1, fun a => min a 1]
  last := ![id, fun a => min a 1]
  mono := by decide
  ordered := by decide
  collapse := by decide

/-- Of parts at the last level, from the parts to those starting at the first or last level. -/
def levelMoveToLast : LevelMove where
  first := ![id, ![0, 2, 2]]
  level := ![id, ![0, 2, 2]]
  last := ![![0, 2, 2], ![0, 2, 2]]
  mono := by decide
  ordered := by decide
  collapse := by decide

namespace LevelMove

variable (μ : LevelMove) {σ}

/-- The moved part at a time. -/
def obj (t : Fin 2) (x : SubOperation π (endChain σ)) : SubOperation π (endChain σ) :=
  ⟨μ.first t x.first, μ.level t x.level, μ.last t x.last,
    (μ.ordered t _ _ _ x.first_le x.le_last).1, (μ.ordered t _ _ _ x.first_le x.le_last).2,
    Fin.cast (congrArg (fun i => (π.obj (σ.obj i)).card) (μ.collapse t x.last).2.2.symm) x.root⟩

/-- A moved part has the same part of the edge. -/
theorem restrict_obj (t : Fin 2) (x : SubOperation π (endChain σ)) :
    (SubOperation.restrict σ endLevel).obj (μ.obj t x) =
      (SubOperation.restrict σ endLevel).obj x := by
  have key : ∀ {f f' l l' b b' : Fin 2} (_ : f' = f) (_ : l' = l) (hb : b' = b) (h₁ : f ≤ l)
      (h₂ : l ≤ b) (h₁' : f' ≤ l') (h₂' : l' ≤ b') (r : Fin (π.obj (σ.obj b)).card),
      (⟨f', l', b', h₁', h₂',
        Fin.cast (congrArg (fun i => (π.obj (σ.obj i)).card) hb.symm) r⟩ : SubOperation π σ) =
        ⟨f, l, b, h₁, h₂, r⟩ := by
    rintro f _ l _ b _ rfl rfl rfl _ _ _ _ _
    rfl
  exact key (μ.collapse t x.first).1 (μ.collapse t x.level).2.1 (μ.collapse t x.last).2.2
    (endLevel.monotone x.first_le) (endLevel.monotone x.le_last) _ _ _

/-- Moved parts follow the maps of parts. -/
theorem nonempty_hom {s t : Fin 2} (h : s ≤ t) {x y : SubOperation π (endChain σ)} (f : x ⟶ y) :
    Nonempty (μ.obj s x ⟶ μ.obj t y) := by
  have g : (SubOperation.restrict σ endLevel).obj (μ.obj s x) ⟶
      (SubOperation.restrict σ endLevel).obj (μ.obj t y) :=
    eqToHom (μ.restrict_obj s x) ≫ (SubOperation.restrict σ endLevel).map f ≫
      eqToHom (μ.restrict_obj t y).symm
  exact ⟨⟨(μ.mono s t _ _ h f.first_le).1, (μ.mono s t _ _ h f.level_le).2.1,
    (μ.mono s t _ _ h f.last_le).2.2, g.map_root⟩⟩

/-- The homotopy of simplices of parts of a rule. -/
def nerveHomotopy :
    (Δ[1] : SSet.{w}) ⊗ nerve (SubOperation π (endChain σ)) ⟶
      nerve (SubOperation π (endChain σ)) where
  app _ := ↾fun z =>
    { obj i := μ.obj (stdSimplex.asOrderHom z.1 i) (z.2.obj i)
      map {_ _} h := (μ.nonempty_hom ((stdSimplex.asOrderHom z.1).monotone (leOfHom h))
        (z.2.map h)).some
      map_id _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
      map_comp _ _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _ }
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => chain_ext fun _ => rfl

/-- The homotopy of parts lies over the parts of the edge. -/
theorem nerveHomotopy_restrict :
    μ.nerveHomotopy ≫ nerveMap (SubOperation.restrict (π := π) σ endLevel) =
      snd _ _ ≫ nerveMap (SubOperation.restrict σ endLevel) := by
  ext d z
  exact chain_ext fun i => μ.restrict_obj _ _

/-- **The homotopy of points of a rule**, constant on the points. -/
def homotopy : (Δ[1] : SSet.{w}) ⊗ partPoints ω (endChain σ) ⟶ partPoints ω (endChain σ) :=
  pullback.lift ((Δ[1] : SSet.{w}) ◁ pullback.fst _ _ ≫ μ.nerveHomotopy)
    (snd _ _ ≫ pullback.snd _ _) (by
      have h : μ.nerveHomotopy ≫ nerveMap (SubOperation.toOperation (π := π) (endChain σ)) =
          snd (Δ[1] : SSet.{w}) _ ≫ nerveMap (SubOperation.toOperation (π := π) (endChain σ)) :=
        congrArg (· ≫ nerveMap (SubOperation.toOperation σ)) μ.nerveHomotopy_restrict
      rw [Category.assoc, h, whiskerLeft_snd_assoc, Category.assoc]
      exact congrArg (snd _ _ ≫ ·) pullback.condition)

/-- The homotopy lies over the points over the parts of the edge. -/
@[reassoc]
theorem homotopy_restrict : μ.homotopy ω ≫ partPoints.restrict ω σ endLevel =
    snd _ _ ≫ partPoints.restrict ω σ endLevel := by
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation σ)) (g := ω) ?_ ?_
  · simp only [Category.assoc, partPoints.restrict, pullback.lift_fst]
    rw [homotopy, pullback.lift_fst_assoc, Category.assoc, nerveHomotopy_restrict,
      whiskerLeft_snd_assoc]
  · simp only [Category.assoc, partPoints.restrict, pullback.lift_snd]
    rw [homotopy, pullback.lift_snd]

/-- The homotopy is constant in the base. -/
@[reassoc]
theorem homotopy_base : μ.homotopy ω ≫ partPoints.base ω β (endChain σ) =
    snd _ _ ≫ partPoints.base ω β (endChain σ) := by
  rw [← partPoints.restrict_base, homotopy_restrict_assoc]

/-- The part at a vertex of a moved point. -/
theorem partAt_homotopy {d : SimplexCategoryᵒᵖ}
    (z : ((Δ[1] : SSet.{w}) ⊗ partPoints ω (endChain σ)).obj d) (k : Fin (d.unop.len + 1)) :
    partAt ω (endChain σ) ((μ.homotopy ω).app d z) k =
      μ.obj (stdSimplex.asOrderHom z.1 k) (partAt ω (endChain σ) z.2 k) :=
  congrArg (fun F => F.obj k) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (show μ.homotopy ω ≫ pullback.fst (nerveMap (SubOperation.toOperation (endChain σ))) ω = _
      from pullback.lift_fst _ _ _) d) z)

/-- The underlying point of a moved point. -/
theorem homotopy_snd : μ.homotopy ω ≫ pullback.snd _ _ =
    snd _ _ ≫ pullback.snd (nerveMap (SubOperation.toOperation (endChain σ))) ω :=
  pullback.lift_snd _ _ _

variable {ω}

/-- A point whose parts the rule fixes does not move. -/
theorem homotopy_app_eq {d : SimplexCategoryᵒᵖ}
    {z : ((Δ[1] : SSet.{w}) ⊗ partPoints ω (endChain σ)).obj d}
    (h : ∀ k, μ.obj (stdSimplex.asOrderHom z.1 k) (partAt ω (endChain σ) z.2 k) =
      partAt ω (endChain σ) z.2 k) :
    (μ.homotopy ω).app d z = z.2 := by
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_
    (ConcreteCategory.congr_hom (NatTrans.congr_app (μ.homotopy_snd ω) d) z)
  exact chain_ext fun k => (μ.partAt_homotopy ω z k).trans (h k)

/-- The rule keeps the edges of constant level at a constant time. -/
theorem isLevelEdge_homotopy {z : ((Δ[1] : SSet.{w}) ⊗ partPoints ω (endChain σ)) _⦋1⦌}
    (ht : μ.level (stdSimplex.asOrderHom z.1 0) (partAt ω (endChain σ) z.2 0).level =
      μ.level (stdSimplex.asOrderHom z.1 1) (partAt ω (endChain σ) z.2 1).level) :
    (μ.homotopy ω).app _ z ∈ levelEdges ω (endChain σ) :=
  (congrArg SubOperation.level (μ.partAt_homotopy ω z 0)).trans
    (ht.trans (congrArg SubOperation.level (μ.partAt_homotopy ω z 1)).symm)

/-- A part whose levels the rule fixes is fixed. -/
theorem obj_eq_self {t : Fin 2} {x : SubOperation π (endChain σ)} (h₁ : μ.first t x.first = x.first)
    (h₂ : μ.level t x.level = x.level) (h₃ : μ.last t x.last = x.last) : μ.obj t x = x := by
  obtain ⟨f, l, b, _, _, r⟩ := x
  have key : ∀ {f' l' b' : Fin 3} (_ : f' = f) (_ : l' = l) (hb : b' = b) (h₁' : f' ≤ l')
      (h₂' : l' ≤ b') (he : (π.obj ((endChain σ).obj b)).card = (π.obj ((endChain σ).obj b')).card),
      (⟨f', l', b', h₁', h₂', Fin.cast he r⟩ : SubOperation π (endChain σ)) =
        ⟨f, l, b, ‹f ≤ l›, ‹l ≤ b›, r⟩ := by
    rintro _ _ _ rfl rfl rfl _ _ _
    rfl
  exact key h₁ h₂ h₃ _ _ _

end LevelMove

end LanglandsSpectral
