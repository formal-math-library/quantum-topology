import Canon.Lemmas.InfinityCat.PrLDuality.CocontinuousTerminalArrows
import Canon.Lemmas.InfinityCat.SpanDiagram.ForwardAdmissible
import Canon.Lemmas.InfinityCat.SpanDiagram.Functor
import Canon.Lemmas.InfinityCat.SpanDiagram.Values

/-!
# Diagrams of forward legs

A chain of `n` maps in a category gives a diagram on the intervals of an `n`-simplex that reads
it at the last ends; it is admissible (`isAdmissible_lastFunctor_comp`).  An object over the
start of the chain gives the section of its images, which is a section of evaluation at the first
point, natural in simplex operators.

## Main results

* `InfinityCat.isTerminalArrow_id_iff`.
* `InfinityCat.SpanShape.forward c`.
* `InfinityCat.SpanShape.forwardSection`, with `forwardSection_valueAt`,
  `forwardSection_evaluation`, `forwardSection_restrict`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory)
open InfinityCat.Monadicity

noncomputable section

namespace InfinityCat

section Identity

variable {C : SSet.{u}} [Quasicategory C]

/-- The terminal arrows of the identity are the invertible ones. -/
theorem isTerminalArrow_id_iff {c d : C _⦋0⦌} (α : Edge c d) :
    IsTerminalArrow (𝟙 C) c α.edge ↔ IsIso (HomotopyCategory.homMk α.toTruncated) := by
  let α' : Edge ((𝟙 C : C ⟶ C).app _ c) d := α
  have key : ∀ x, (fun m : HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶
      HomotopyCategory.mk c => (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (𝟙 C))).map m
        ≫ HomotopyCategory.homMk α'.toTruncated) =
      fun m => m ≫ HomotopyCategory.homMk α.toTruncated := fun x => funext fun m => by
    obtain ⟨p, rfl⟩ := TwoCells.exists_homMk_eq m
    rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hu := IsTerminalArrow.isHomUniversal (hasTerminalArrows_id C) α' h
    have hb := fun x => key x ▸ hu x
    obtain ⟨g, hg⟩ := (hb d).2 (𝟙 _)
    exact ⟨g, (hb c).1 ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))), hg⟩
  · refine IsHomUniversal.isTerminalArrow_of_hasTerminalArrows (α := α') (hasTerminalArrows_id C)
      fun x => ?_
    refine Eq.mpr (congrArg Function.Bijective (key x)) ?_
    exact (asIso (HomotopyCategory.homMk α.toTruncated)).homToEquiv.bijective

end Identity

namespace SpanShape

open Export (relativeNerve)

variable {O : Type (u + 1)} [Category.{u} O] {F : O ⥤ SSet.{u}} {n : ℕ}

/-- The diagram that reads a chain at the last ends. -/
abbrev forward (c : ComposableArrows O n) : SpanShape.{u} n ⥤ O :=
  lastFunctor n ⋙ c

variable (hF : ∀ X, Quasicategory (F.obj X)) (c : ComposableArrows O n)
include hF

omit hF in
/-- Successive images along a chain. -/
theorem map_map_chain {k : SimplexCategoryᵒᵖ} {a b d : Fin (n + 1)} (u : a ⟶ b) (v : b ⟶ d)
    (w : a ⟶ d) (z : (F.obj (c.obj a)).obj k) :
    (F.map (c.map v)).app k ((F.map (c.map u)).app k z) = (F.map (c.map w)).app k z := by
  rw [Subsingleton.elim w (u ≫ v), c.map_comp, F.map_comp]
  rfl

variable (F) in
omit hF in
/-- The images of an object over the start of a chain, as a family over the intervals. -/
def forwardFamily : Family (fst (nerve (SpanShape.{u} n)) (F.obj (c.obj 0)))
    (forward c ⋙ F) where
  val k a := (F.map (c.map (homOfLE (Fin.zero_le
    (lastObj (fst (nerve (SpanShape.{u} n)) (F.obj (c.obj 0))) a).last)))).app (op k) a.2
  compat {k l} ψ a := by
    change (F.map (c.map _)).app (op l) ((F.map (c.map _)).app (op l) ((F.obj _).map ψ.op a.2)) = _
    refine Eq.trans ?_ (NatTrans.naturality_apply (F.map (c.map _)) ψ.op a.2)
    exact map_map_chain c _ _ _ _

variable (F) in
omit hF in
/-- The images as a map to the values. -/
abbrev forwardMap : nerve (SpanShape.{u} n) ⊗ F.obj (c.obj 0) ⟶
    relativeNerve (forward c ⋙ F) :=
  (forwardFamily F c).toHom

omit hF in
/-- The value that the family gives to an edge is degenerate. -/
theorem lastValue_forwardMap {x y : SpanShape.{u} n} (h : x ≤ y)
    (z : (F.obj (c.obj 0)) _⦋0⦌)
    (hy : (show Export.RelativeNerveSimplex (forward c ⋙ F) ⦋1⦌ from (forwardMap F c).app _
      (homEdge (homOfLE h), (F.obj (c.obj 0)).σ 0 z)).chain.obj (Fin.last 1) = y) :
    lastValue (show Export.RelativeNerveSimplex (forward c ⋙ F) ⦋1⦌ from (forwardMap F c).app _
      (homEdge (homOfLE h), (F.obj (c.obj 0)).σ 0 z)) hy =
      (F.obj (c.obj y.last)).σ 0 ((F.map (c.map (homOfLE (Fin.zero_le y.last)))).app _ z) := by
  refine Eq.trans ?_ (σ_naturality_apply (F.map (c.map _)) 0 z)
  exact congrArg (fun φ : Family _ _ => φ.val ⦋1⦌
    ((homEdge (homOfLE h), (F.obj (c.obj 0)).σ 0 z) :
      (nerve (SpanShape.{u} n) ⊗ F.obj (c.obj 0) : SSet.{u}) _⦋1⦌))
    (Family.ofHom_toHom (forwardFamily F c))

/-- The family of images is marked. -/
theorem isMarked_forwardMap (z : (F.obj (c.obj 0)) _⦋0⦌) :
    IsMarked F (forward c) (lift (𝟙 _) (SSet.const z) ≫ forwardMap F c) := by
  intro x y h
  have : InnerFibration (valueProj F (forward c)) := innerFibration_proj _ fun i => hF _
  let σ := (forwardMap F c).app _ (homEdge (homOfLE h), (F.obj (c.obj 0)).σ 0 z)
  have hσ : (lift (𝟙 _) (SSet.const z) ≫ forwardMap F c).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (homOfLE h)) = σ :=
    congrArg ((forwardMap F c).app (op ⦋1⦌)) (lift_id_const_app_one z (homEdge (homOfLE h)))
  have he : (valueProj F (forward c)).app _ σ = homEdge (homOfLE h) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Family.toHom_proj (forwardFamily F c)) _) _
  have hy : (show Export.RelativeNerveSimplex (forward c ⋙ F) ⦋1⦌ from σ).chain.obj (Fin.last 1) =
      y := congrArg (fun b : ComposableArrows _ 1 => b.obj (Fin.last 1)) he
  have hpush : pushedEdge (F := forward c ⋙ F) (homOfLE h) σ he =
      (F.obj (c.obj y.last)).σ 0 ((F.map (c.map (homOfLE (Fin.zero_le y.last)))).app _ z) :=
    (pushedEdge_eq_lastValue _ σ he hy).trans (lastValue_forwardMap c h z hy)
  rw [hσ]
  refine ⟨fun e => ?_, fun _ => isCoCartesianEdge_of_pushedEdge (F := forward c ⋙ F)
    (fun i => hF _) (homOfLE h) σ he hpush⟩
  let v := (F.map (c.map (homOfLE (Fin.zero_le x.last)))).app _ z
  refine isCartesianEdge_proj (F := forward c ⋙ F) (fun i => hF _) (homOfLE h) v σ he ?_ ?_
  · refine ((δ_naturality_apply (forwardMap F c) 1 _).symm.trans ?_)
    refine eq_valueIncl (i := x) ?_ |>.trans (congrArg ((valueIncl _ x).app _) ?_)
    · exact congrArg (fun b : ComposableArrows _ 0 => b.obj 0)
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (Family.toHom_proj (forwardFamily F c)) (op ⦋0⦌)) _)
    · exact (congrArg (fun φ : Family _ _ => φ.val ⦋0⦌
        (((nerve (SpanShape.{u} n)).δ 1 (homEdge (homOfLE h)),
          (F.obj (c.obj 0)).δ 1 ((F.obj (c.obj 0)).σ 0 z)) :
            (nerve (SpanShape.{u} n) ⊗ F.obj (c.obj 0) : SSet.{u}) _⦋0⦌))
        (Family.ofHom_toHom (forwardFamily F c))).trans
        (congrArg ((F.map (c.map _)).app _) (δ_comp_σ_succ_apply 0 z))
  · rw [hpush]
    have key : ∀ {a b : Fin (n + 1)} (p : a ≤ b) (_ : a = b),
        IsTerminalArrow (F.map (c.map (homOfLE p)))
          ((F.map (c.map (homOfLE (Fin.zero_le a)))).app _ z)
          ((F.obj (c.obj b)).σ 0 ((F.map (c.map (homOfLE (Fin.zero_le b)))).app _ z)) := by
      rintro a _ p rfl
      have := hF (c.obj a)
      rw [show homOfLE p = 𝟙 a from Subsingleton.elim _ _, c.map_id, F.map_id]
      exact (isTerminalArrow_id_iff (Edge.id _)).2
        ((HomotopyCategory.homMk_id (V := (truncation 2).obj (F.obj (c.obj a))) _).symm ▸
          (inferInstance : IsIso (𝟙 _)))
    exact key h.2 e

/-- **The section of the images of an object over the start of a chain.** -/
def forwardSection : F.obj (c.obj 0) ⟶ (sections F (forward c) : SSet.{u}) :=
  (exists_hom_sections (forwardMap F c) (Family.toHom_proj _)
    (isMarked_forwardMap hF c)).choose

/-- The family of the section. -/
theorem uncurry_forwardSection :
    MonoidalClosed.uncurry (forwardSection hF c ≫ (sections F (forward c)).ι) =
      forwardMap F c :=
  (exists_hom_sections (forwardMap F c) (Family.toHom_proj _)
    (isMarked_forwardMap hF c)).choose_spec

/-- The values of the section are the images. -/
theorem forwardSection_valueAt (x : SpanShape.{u} n) :
    forwardSection hF c ≫ valueAt F (forward c) x =
      F.map (c.map (homOfLE (Fin.zero_le x.last))) := by
  have : Mono (valueIncl (forward c ⋙ F) x) := by
    obtain ⟨Φ, hΦ⟩ := RelativeNerve.exists_fibreIso (forward c ⋙ F) x
    rw [← hΦ]
    infer_instance
  refine (cancel_mono (valueIncl (forward c ⋙ F) x)).1 ?_
  refine (Category.assoc _ _ _).trans
    ((congrArg (forwardSection hF c ≫ ·) (valueAt_valueIncl F (forward c) x)).trans ?_)
  rw [comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left, uncurry_forwardSection]
  let g := lift (SSet.const (objVertex x)) (𝟙 (F.obj (c.obj 0)))
  have hb : g ≫ fst (nerve (SpanShape.{u} n)) _ = SSet.const (objVertex x) := lift_fst _ _
  refine Monadicity.hom_ext (b := SSet.const (objVertex x))
    (by rw [Category.assoc, Family.toHom_proj]; exact hb)
    ((Category.assoc _ _ _).trans
      ((congrArg (F.map (c.map (homOfLE (Fin.zero_le x.last))) ≫ ·) (valueIncl_proj _)).trans
        (comp_const _ _))) fun k a => ?_
  refine (Family.ofHom_congr (g ≫ forwardMap F c) (b := g ≫ fst _ _)
    (by rw [Category.assoc, Family.toHom_proj])
    (by rw [Category.assoc, Family.toHom_proj]; exact hb) k a).trans ?_
  refine (congrArg (((forward c ⋙ F).map _).app (op k))
    (congrArg (fun φ : Family _ _ => φ.val k (g.app (op k) a))
      (Family.ofHom_toHom (forwardFamily F c)))).trans ?_
  refine Eq.trans ?_ (congrArg (fun φ : Family _ (forward c ⋙ F) =>
    φ.val k ((F.map (c.map (homOfLE (Fin.zero_le x.last)))).app (op k) a))
      (constFamily (forward c ⋙ F) x).ofHom_toHom).symm
  exact map_map_chain c _ _ _ _

/-- The section is a section of evaluation. -/
theorem forwardSection_evaluation :
    forwardSection hF c ≫ evaluation F (forward c) = 𝟙 _ := by
  rw [← valueAt_firstPoint, forwardSection_valueAt]
  exact (congrArg (fun g => F.map (c.map g)) (Subsingleton.elim _ (𝟙 _))).trans
    ((congrArg F.map (c.map_id _)).trans (F.map_id _))

end SpanShape

namespace SpanShape

variable {O : Type (u + 1)} [Category.{u} O] {F : O ⥤ SSet.{u}} (hF : ∀ X, Quasicategory (F.obj X))
include hF

/-- **The sections of images are natural in simplex operators.** -/
theorem forwardSection_restrict {m n : SimplexCategory} (θ : m ⟶ n)
    (c : ComposableArrows O n.len) {c' : ComposableArrows O m.len}
    (hc : θ.toOrderHom.monotone.functor ⋙ c = c') (h : map θ ⋙ forward c = forward c') :
    forwardSection hF c ≫ restrictSections F θ h =
      F.map (c.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
        eqToHom (congrArg (fun b : ComposableArrows O m.len => b.obj 0) hc)) ≫
        forwardSection hF c' := by
  subst hc
  refine Eq.trans ?_ (congrArg (fun g => F.map g ≫ forwardSection hF _) (Category.comp_id _)).symm
  refine sections_hom_ext (map θ) h ?_
  rw [Category.assoc, MonoidalClosed.uncurry_natural_left, Category.assoc,
    uncurry_restrictSections, whisker_exchange_assoc, ← MonoidalClosed.uncurry_natural_left,
    uncurry_forwardSection, Category.assoc, MonoidalClosed.uncurry_natural_left, Category.assoc,
    uncurry_forwardSection]
  let P := F.map (c.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))
  let N := nerve (SpanShape.{u} m.len)
  have hr : reindexTo (F := F) (map θ) (forward c) h =
      RelativeNerve.reindex (map θ) (forward c ⋙ F) := Category.id_comp _
  rw [hr]
  let b := fst N (F.obj (c.obj 0)) ≫ nerveMap (map θ)
  have hl : (nerveMap (map θ) ▷ F.obj (c.obj 0) ≫ forwardMap F c) ≫ valueProj F (forward c) =
      b := by
    rw [Category.assoc, Family.toHom_proj, whiskerRight_fst]
  have hs : (N ◁ P ≫ forwardMap F (θ.toOrderHom.monotone.functor ⋙ c)) ≫
      Export.relativeNerve.proj (map θ ⋙ forward c ⋙ F) = fst N _ :=
    (Category.assoc _ _ _).trans ((congrArg (N ◁ P ≫ ·) (Family.toHom_proj _)).trans
      (whiskerLeft_fst _ _))
  refine Monadicity.hom_ext (b := b) hl ?_ fun k a => ?_
  · refine (Category.assoc _ _ _).trans
      ((congrArg ((N ◁ P ≫ forwardMap F (θ.toOrderHom.monotone.functor ⋙ c)) ≫ ·)
        (RelativeNerve.reindex_proj (map θ) (forward c ⋙ F))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap (map θ)) hs)
  refine Eq.trans ?_ (RelativeNerve.ofHom_comp_reindex (map θ) (forward c ⋙ F)
    (N ◁ P ≫ forwardMap F (θ.toOrderHom.monotone.functor ⋙ c)) hs _ k a).symm
  let g := nerveMap (map θ) ▷ F.obj (c.obj 0)
  refine (Family.ofHom_congr (g ≫ forwardMap F c) (b := g ≫ fst _ _)
    (by rw [Category.assoc, Family.toHom_proj]) hl k a).trans ?_
  refine (congrArg (((forward c ⋙ F).map _).app (op k))
    (congrArg (fun φ : Family _ _ => φ.val k (g.app (op k) a))
      (Family.ofHom_toHom (forwardFamily F c)))).trans ?_
  refine Eq.trans ?_ (congrArg (fun φ : Family _ _ => φ.val k ((N ◁ P).app (op k) a))
      (Family.ofHom_toHom (forwardFamily F (θ.toOrderHom.monotone.functor ⋙ c)))).symm
  exact (map_map_chain c _ _ (homOfLE (Fin.zero_le _)) _).trans (map_map_chain c _ _ _ _).symm

end SpanShape

end InfinityCat
