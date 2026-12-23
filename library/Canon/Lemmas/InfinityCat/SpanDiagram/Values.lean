import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeFamily
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FinalUnique
import Canon.Lemmas.InfinityCat.SpanDiagram.Sections

/-!
# The values of sections over a diagram of correspondences

A section over an admissible diagram has a value at every interval.  Along a forward leg the
value at the larger interval is, naturally, the image of that at the smaller one, and along a
backward leg the value at the smaller interval comes with an arrow from its image to the value at
the larger one whose components are terminal.  So on one correspondence the value at the last
point is the push forward followed by any right adjoint of the backward leg.

## Main results

* `InfinityCat.Monadicity.isTerminalArrow_pushedEdge`: Cartesian edges of a relative nerve over a
  thin category push to terminal arrows.
* `InfinityCat.areNaturallyEquivalent_of_terminal`: arrows with terminal components factor
  through a right adjoint.
* `InfinityCat.Adjunction.isTerminalArrow_counit`: counits qualify.
* `InfinityCat.SpanShape.valueAt`: the value of sections at an interval.
* `InfinityCat.SpanShape.areNaturallyEquivalent_valueAt_forward`: values along forward legs.
* `InfinityCat.SpanShape.areNaturallyEquivalent_valueAt_backward`: values along backward legs.
* `InfinityCat.SpanShape.areNaturallyEquivalent_pushPull`: the value of one correspondence.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

namespace Monadicity

open Export (RelativeNerveSimplex relativeNerve)

variable {I : Type u} [SmallCategory I] [Quiver.IsThin I] {F : I ⥤ SSet.{u}}

/-- In a thin index category a Cartesian edge pushes to a terminal arrow. -/
theorem isTerminalArrow_pushedEdge (hF : ∀ i, Quasicategory (F.obj i)) {X Y : I} (f : X ⟶ Y)
    (hex : HasTerminalArrows (F.map f)) {x : (F.obj X) _⦋0⦌} {t : (F.obj Y) _⦋0⦌}
    (e : Edge ((valueIncl F X).app _ x) ((valueIncl F Y).app _ t))
    (he : (Export.relativeNerve.proj F).app _ e.edge = homEdge f)
    (hc : SSet.IsCartesianEdge (Export.relativeNerve.proj F) e.edge) :
    IsTerminalArrow (F.map f) x (pushedEdge f e.edge he) := by
  have := hF X
  have := hF Y
  have : InnerFibration (Export.relativeNerve.proj F) := innerFibration_proj F hF
  have : Quasicategory (relativeNerve F) :=
    quasicategory_of_innerFibration (Export.relativeNerve.proj F)
  have hp : ∀ {Z : I} (z : (F.obj Z) _⦋0⦌),
      (Export.relativeNerve.proj F).app _ ((valueIncl F Z).app _ z) = objVertex Z := fun {Z} z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (valueIncl_proj (F := F) Z) _) z
  obtain ⟨c, α, h₁, h₀, ht⟩ := hex t
  obtain ⟨e₀, he₀, hα⟩ := exists_edge_of_pushed f c t α h₁ h₀
  have hc₀ := isCartesianEdge_proj hF f c e₀.edge he₀ e₀.src_eq (hα.symm ▸ ht)
  obtain ⟨r, hr, hri⟩ := IsCartesianEdge.exists_over hc₀ e ((hp x).trans (hp c).symm)
  obtain ⟨T⟩ := (TwoCells.nonempty_compStruct_iff r e₀ e).2 hr
  have hrX : (Export.relativeNerve.proj F).app _ r.edge = homEdge (𝟙 X) := by
    refine (app_edge_of_thin r ((hp x).trans (hp c).symm)).trans ?_
    rw [hp x]
    exact nerve_ext_of_thin fun i => by fin_cases i <;> rfl
  have hobj : ∀ {m : ℕ} {s : (relativeNerve F) _⦋m⦌} {b : ComposableArrows I m}
      (_ : (Export.relativeNerve.proj F).app _ s = b) (i : Fin (m + 1)),
      (show RelativeNerveSimplex F ⦋m⦌ from s).chain.obj i = b.obj i := fun h i =>
    congrArg (fun c : ComposableArrows I _ => c.obj i) h
  let R : RelativeNerveSimplex F ⦋1⦌ := r.edge
  have hR₁ : R.chain.obj (Fin.last 1) = X := hobj hrX _
  let ρ : (F.obj X) _⦋1⦌ := lastValue R hR₁
  have hρ₁ : (F.obj X).δ 1 ρ = x := by
    have h' : R.chain.obj ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (Fin.last 0)) = X :=
      hobj hrX _
    rw [δ_lastValue R 1 (𝟙 X) hR₁ h' (Subsingleton.elim _ _), F.map_id]
    exact (lastValue_congr r.src_eq h' rfl).trans (lastValue_valueIncl X x)
  have hρ₀ : (F.obj X).δ 0 ρ = c := by
    have h' : R.chain.obj ((SimplexCategory.δ (0 : Fin 2)).toOrderHom (Fin.last 0)) = X :=
      hobj hrX _
    rw [δ_lastValue R 0 (𝟙 X) hR₁ h' (Subsingleton.elim _ _), F.map_id]
    exact (lastValue_congr r.tgt_eq h' rfl).trans (lastValue_valueIncl X c)
  let p : Edge x c := Edge.mk ρ hρ₁ hρ₀
  have hpi : IsIso (HomotopyCategory.homMk p.toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk p).1 (isInvertibleEdge_lastValue hF
      (isCoCartesianEdge_of_isInvertibleEdge inferInstance r
        (hri hc)) hR₁)
  let S : RelativeNerveSimplex F ⦋2⦌ := T.simplex
  have hS₂ : S.chain.obj (Fin.last 2) = Y := by
    have h := hobj he₀ (Fin.last 1)
    refine Eq.trans ?_ h
    exact (congrArg (fun s : RelativeNerveSimplex F ⦋1⦌ => s.chain.obj (Fin.last 1)) T.d₀ :)
  let V : (F.obj Y) _⦋2⦌ := lastValue S hS₂
  have hV : ∀ (i : Fin 3) {a : I} (g : a ⟶ Y) (s : RelativeNerveSimplex F ⦋1⦌)
      (_ : (relativeNerve F).δ i S = s) (hs : s.chain.obj (Fin.last 1) = a),
      (F.obj Y).δ i V = (F.map g).app _ (lastValue s hs) := by
    rintro i a g s rfl hs
    exact δ_lastValue S i g hS₂ hs (Subsingleton.elim _ _)
  let α' : Edge ((F.map f).app _ c) t := Edge.mk α h₁ h₀
  let β : Edge ((F.map f).app _ x) t := Edge.mk (pushedEdge f e.edge he) (by
    rw [pushedEdge_eq_lastValue f e.edge he (hobj he _)]
    have h' : (show RelativeNerveSimplex F ⦋1⦌ from e.edge).chain.obj
        ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (Fin.last 0)) = X := hobj he _
    refine (δ_lastValue _ 1 f _ h' (Subsingleton.elim _ _)).trans ?_
    exact congrArg _ ((lastValue_congr e.src_eq h' rfl).trans (lastValue_valueIncl X x))) (by
    rw [pushedEdge_eq_lastValue f e.edge he (hobj he _)]
    have h' : (show RelativeNerveSimplex F ⦋1⦌ from e.edge).chain.obj
        ((SimplexCategory.δ (0 : Fin 2)).toOrderHom (Fin.last 0)) = Y := hobj he _
    refine (δ_lastValue _ 0 (𝟙 Y) _ h' (Subsingleton.elim _ _)).trans ?_
    rw [F.map_id]
    exact (lastValue_congr e.tgt_eq h' rfl).trans (lastValue_valueIncl Y t))
  have key : HomotopyCategory.homMk (p.map (F.map f)).toTruncated ≫
      HomotopyCategory.homMk α'.toTruncated = HomotopyCategory.homMk β.toTruncated := by
    refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk V ?_ ?_ ?_).toTruncated
    · exact hV 2 f R T.d₂ hR₁
    · refine (hV 0 (𝟙 Y) _ T.d₀ (hobj he₀ _)).trans ?_
      rw [F.map_id]
      exact ((pushedEdge_eq_lastValue f e₀.edge he₀ _).symm.trans hα :)
    · refine (hV 1 (𝟙 Y) _ T.d₁ (hobj he _)).trans ?_
      rw [F.map_id]
      exact (pushedEdge_eq_lastValue f e.edge he _).symm
  have hu : IsHomUniversal (F.map f) β := fun z => by
    have h := IsTerminalArrow.isHomUniversal hex α' ht z
    refine Eq.mpr (congrArg Function.Bijective (funext fun k => ?_))
      (h.comp (asIso (HomotopyCategory.homMk p.toTruncated)).homToEquiv.bijective)
    let M := SSet.Truncated.mapHomotopyCategory ((truncation 2).map (F.map f))
    refine ((congrArg (M.map k ≫ ·) key.symm).trans ?_)
    exact ((congrArg (· ≫ HomotopyCategory.homMk α'.toTruncated)
      (M.map_comp k (HomotopyCategory.homMk p.toTruncated))).trans (Category.assoc _ _ _)).symm
  exact hu.isTerminalArrow_of_hasTerminalArrows hex

end Monadicity

/-- A transformation with terminal components to a map is a natural equivalence with the
composite of that map with a right adjoint, given by a counit with terminal components. -/
theorem areNaturallyEquivalent_of_terminal {C D X : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {f : C ⟶ D} {G : D ⟶ C} {ε : D ⊗ Δ[1] ⟶ D} (h₀ : ι₀ ≫ ε = G ≫ f) (h₁ : ι₁ ≫ ε = 𝟙 D)
    (hε : ∀ d, IsTerminalArrow f (G.app _ d) (homotopyTrace ε d))
    {V : X ⟶ C} {Φ : X ⟶ D} {τ : X ⊗ Δ[1] ⟶ D} (hτ₀ : ι₀ ≫ τ = V ≫ f) (hτ₁ : ι₁ ≫ τ = Φ)
    (hτ : ∀ x, IsTerminalArrow f (V.app _ x) (homotopyTrace τ x)) :
    AreNaturallyEquivalent V (Φ ≫ G) := by
  have hfin : ∀ {B : SSet.{u}} (g : B ⟶ C) (H : B ⊗ Δ[1] ⟶ D) (w : ι₀ ≫ H = g ≫ f)
      (_ : ∀ b, IsTerminalArrow f (g.app _ b) (homotopyTrace H b)) (b : B _⦋0⦌),
      IsFinalOver (arrowsFrom.π f) ((arrowsFrom.mk g H w).app _ b) := fun g H w hH b => by
    refine isFinalOver_π_of_isTerminalArrow ?_
    rw [show (arrowsFrom.base f).app _ ((arrowsFrom.mk g H w).app _ b) = g.app _ b from
      ConcreteCategory.congr_hom (NatTrans.congr_app (arrowsFrom.mk_base g H w) (op ⦋0⦌)) b,
      vertexArrow_app_eq_homotopyTrace, arrowsFrom.homotopy_mk]
    exact hH b
  let s : D ⟶ arrowsFrom f := arrowsFrom.mk G ε h₀
  let Z : X ⟶ arrowsFrom f := arrowsFrom.mk V τ hτ₀
  have hs : s ≫ arrowsFrom.π f = 𝟙 D := by
    rw [← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk, h₁]
  have hZ : Z ≫ arrowsFrom.π f = Φ := by
    rw [← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk, hτ₁]
  obtain ⟨W, hW₀, hW₁, hWp⟩ :=
    arrowsFrom.exists_prism_to_section hs (hfin G ε h₀ hε) Z
  rw [hZ] at hW₁ hWp
  refine ⟨W ≫ arrowsFrom.base f, ?_, ?_, fun x => ?_⟩
  · rw [← Category.assoc, hW₀, arrowsFrom.mk_base]
  · rw [← Category.assoc, hW₁, Category.assoc, arrowsFrom.mk_base]
  let w := MapEdge.component W hW₀ hW₁ x
  have hw : IsInvertibleEdge w := by
    refine IsFinalOver.isInvertibleEdge (hfin V τ hτ₀ hτ x) (hfin G ε h₀ hε (Φ.app _ x)) w ?_
    have hz : (arrowsFrom.π f).app _ (Z.app _ x) = Φ.app _ x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hZ (op ⦋0⦌)) x
    refine Eq.trans ?_ ((component_fst_comp Φ x).trans (congrArg (D.σ 0) hz.symm))
    rw [← hWp, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  exact isInvertibleEdge_of_edge_eq (f := w.map (arrowsFrom.base f))
    ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _))
    (hw.map _)

/-- The counit of an adjunction has terminal arrows as components. -/
theorem Adjunction.isTerminalArrow_counit {C D : SSet.QCat.{u}} {f : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction f G) (hex : HasTerminalArrows f.hom) (d : D.obj _⦋0⦌) :
    IsTerminalArrow f.hom (G.hom.app _ d) (homotopyTrace adj.counit d) :=
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  (adj.isHomUniversal_counit d).isTerminalArrow_of_hasTerminalArrows hex

namespace SpanShape

open Export (relativeNerve)
open Monadicity

variable {O : Type (u + 1)} [Category.{u} O] (F : O ⥤ SSet.{u}) {n : ℕ}
  (D : SpanShape.{u} n ⥤ O)

theorem valueAux_proj (x : SpanShape.{u} n) :
    (lift (SSet.const (objVertex x)) (𝟙 _) ≫ MonoidalClosed.uncurry (sections F D).ι) ≫
      valueProj F D = SSet.const (objVertex x) := by
  have h := uncurry_proj (𝟙 (sections F D : SSet.{u}))
  rw [Category.id_comp] at h
  rw [Category.assoc, h, lift_fst]

/-- The value of a section at an interval. -/
def valueAt (x : SpanShape.{u} n) : (sections F D : SSet.{u}) ⟶ F.obj (D.obj x) :=
  (exists_eq_comp_valueIncl _ (valueAux_proj F D x)).choose

/-- The value at an interval, in the relative nerve. -/
theorem valueAt_valueIncl (x : SpanShape.{u} n) :
    valueAt F D x ≫ valueIncl (D ⋙ F) x =
      lift (SSet.const (objVertex x)) (𝟙 _) ≫ MonoidalClosed.uncurry (sections F D).ι :=
  (exists_eq_comp_valueIncl _ (valueAux_proj F D x)).choose_spec

/-- The value at the first point is the evaluation. -/
theorem valueAt_firstPoint : valueAt F D firstPoint = evaluation F D := by
  have : Mono (valueIncl (D ⋙ F) (firstPoint : SpanShape.{u} n)) := by
    obtain ⟨Φ, hΦ⟩ := RelativeNerve.exists_fibreIso (D ⋙ F) (firstPoint : SpanShape.{u} n)
    rw [← hΦ]
    infer_instance
  rw [← cancel_mono (valueIncl (D ⋙ F) firstPoint), valueAt_valueIncl, evaluation_valueIncl]

variable {F D}
variable {x y : SpanShape.{u} n} (h : x ≤ y)

/-- The sections over a leg, as a family over its edge. -/
def legFamily : (sections F D : SSet.{u}) ⊗ Δ[1] ⟶ relativeNerve (D ⋙ F) :=
  lift (snd _ _ ≫ SSet.yonedaEquiv.symm (homEdge (homOfLE h))) (fst _ _) ≫
    MonoidalClosed.uncurry (sections F D).ι

theorem legFamily_proj :
    legFamily (F := F) (D := D) h ≫ valueProj F D =
      snd _ _ ≫ SSet.yonedaEquiv.symm (homEdge (homOfLE h)) := by
  have h' := uncurry_proj (𝟙 (sections F D : SSet.{u}))
  rw [Category.id_comp] at h'
  rw [legFamily, Category.assoc, h', lift_fst]

/-- The arrows of the sections along a leg, pushed to the larger interval. -/
def legTransformation : (sections F D : SSet.{u}) ⊗ Δ[1] ⟶ F.obj (D.obj y) :=
  pushEdge (F := D ⋙ F) (homOfLE h) (snd _ _) (legFamily h) (legFamily_proj h)

theorem legFamily_end (i : Fin 2) (z : SpanShape.{u} n)
    (hz : (SSet.yonedaEquiv.symm (homEdge (homOfLE h))).app _ (stdSimplex.obj₀Equiv.symm i) =
      objVertex z) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ legFamily (F := F) (D := D) h =
      valueAt F D z ≫ valueIncl (D ⋙ F) z := by
  rw [valueAt_valueIncl, legFamily, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc,
    const_comp, hz]

/-- The arrows along a leg start at the image of the value at the smaller interval. -/
theorem ι₀_legTransformation :
    ι₀ ≫ legTransformation (F := F) (D := D) h = valueAt F D x ≫ F.map (D.map (homOfLE h)) := by
  refine (comp_pushLast' _ _ _ (lift_snd _ _)
    (legFamily_end h 0 x (ComposableArrows.ext₀ rfl)) ?_).trans
    (pushEdge_zero (F := D ⋙ F) (homOfLE h) (valueAt F D x) _)
  rw [Category.assoc, valueIncl_proj, comp_const, const_comp]
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl).symm

/-- The arrows along a leg end at the value at the larger interval. -/
theorem ι₁_legTransformation :
    ι₁ ≫ legTransformation (F := F) (D := D) h = valueAt F D y := by
  refine (comp_pushLast' _ _ _ (lift_snd _ _)
    (legFamily_end h 1 y (ComposableArrows.ext₀ rfl)) ?_).trans
    (pushEdge_one (F := D ⋙ F) (homOfLE h) (valueAt F D y) _)
  rw [Category.assoc, valueIncl_proj, comp_const, const_comp]
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl).symm

/-- A component of the arrows along a leg is the pushed edge of a section. -/
theorem exists_legEdge (a : (sections F D : SSet.{u}) _⦋0⦌) :
    ∃ (e : Edge ((valueIncl (D ⋙ F) x).app _ ((valueAt F D x).app _ a))
        ((valueIncl (D ⋙ F) y).app _ ((valueAt F D y).app _ a)))
      (he : (valueProj F D).app _ e.edge = homEdge (homOfLE h)),
      e.edge = (lift (𝟙 _) (SSet.const a) ≫ MonoidalClosed.uncurry (sections F D).ι).app _
          (homEdge (homOfLE h)) ∧
        pushedEdge (F := D ⋙ F) (homOfLE h) e.edge he =
          homotopyTrace (legTransformation h) a := by
  let β : (Δ[1] : SSet.{u}) ⟶ nerve (SpanShape.{u} n) :=
    SSet.yonedaEquiv.symm (homEdge (homOfLE h))
  let G := lift (𝟙 (nerve (SpanShape.{u} n))) (SSet.const a) ≫
    MonoidalClosed.uncurry (sections F D).ι
  have hG : ∀ z : SpanShape.{u} n, G.app _ (objVertex z) =
      (valueIncl (D ⋙ F) z).app _ ((valueAt F D z).app _ a) := fun z => by
    refine Eq.trans ?_
      (ConcreteCategory.congr_hom (NatTrans.congr_app (valueAt_valueIncl F D z) _) a).symm
    change (MonoidalClosed.uncurry (sections F D).ι).app _ (_, _) =
      (MonoidalClosed.uncurry (sections F D).ι).app _ (_, _)
    exact congrArg ((MonoidalClosed.uncurry (sections F D).ι).app (op ⦋0⦌))
      (Prod.ext (const_app_zero (X := (sections F D : SSet.{u})) (objVertex z) a).symm
        (const_app_zero (X := nerve (SpanShape.{u} n)) a (objVertex z)))
  have hfam : lift (SSet.const a) (𝟙 Δ[1]) ≫ legFamily h = β ≫ G := by
    rw [legFamily, ← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, ← Category.assoc β,
      comp_lift, Category.comp_id, comp_const, Category.id_comp]
  have he : (valueProj F D).app _ (G.app _ (homEdge (homOfLE h))) = homEdge (homOfLE h) := by
    have hp := uncurry_proj (𝟙 (sections F D : SSet.{u}))
    rw [Category.id_comp] at hp
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (((Category.assoc _ _ _).trans (congrArg _ hp)).trans (lift_fst _ _)) (op ⦋1⦌)) _
  refine ⟨((nerve.edgeMk (homOfLE h)).map G).ofEq (hG x) (hG y), he, rfl, ?_⟩
  refine congrArg SSet.yonedaEquiv (Eq.symm ?_)
  refine comp_pushLast' _ _ _ (lift_snd _ _) ?_ _
  rw [hfam]
  exact SSet.yonedaEquiv_symm_comp _ G

variable (hF : ∀ X, Quasicategory (F.obj X))
include hF

/-- Along a forward leg the value at the larger interval is naturally the image of the value at
the smaller one. -/
theorem areNaturallyEquivalent_valueAt_forward (hfirst : x.first = y.first) :
    AreNaturallyEquivalent (valueAt F D x ≫ F.map (D.map (homOfLE h))) (valueAt F D y) := by
  refine ⟨legTransformation h, ι₀_legTransformation h, ι₁_legTransformation h, fun a => ?_⟩
  obtain ⟨e, he, heq, htr⟩ := exists_legEdge h a
  have hm := (isMarked_uncurry (𝟙 (sections F D : SSet.{u})) a h).2 hfirst
  rw [Category.id_comp] at hm
  have hY : (show Export.RelativeNerveSimplex (D ⋙ F) ⦋1⦌ from e.edge).chain.obj (Fin.last 1) = y :=
    congrArg (fun c : ComposableArrows _ 1 => c.obj (Fin.last 1)) he
  have hi := isInvertibleEdge_lastValue (fun i => hF _) (heq.symm ▸ hm) hY
  rw [← pushedEdge_eq_lastValue (F := D ⋙ F) (homOfLE h) e.edge he hY, htr] at hi
  have := hF (D.obj y)
  exact (isInvertibleEdge_iff_edge _).2 hi

variable (hD : IsAdmissible F D)
include hD

/-- The arrows along a backward leg are terminal. -/
theorem isTerminalArrow_legTransformation (hlast : x.last = y.last)
    (a : (sections F D : SSet.{u}) _⦋0⦌) :
    IsTerminalArrow (F.map (D.map (homOfLE h))) ((valueAt F D x).app _ a)
      (homotopyTrace (legTransformation h) a) := by
  obtain ⟨e, he, heq, htr⟩ := exists_legEdge h a
  have hm := (isMarked_uncurry (𝟙 (sections F D : SSet.{u})) a h).1 hlast
  rw [Category.id_comp] at hm
  rw [← htr]
  exact isTerminalArrow_pushedEdge (F := D ⋙ F) (fun i => hF _) (homOfLE h)
    (hD.terminal h hlast) e he (heq.symm ▸ hm)

/-- Along a backward leg the value at the smaller interval is that at the larger one followed by
a right adjoint of the leg. -/
theorem areNaturallyEquivalent_valueAt_backward (hlast : x.last = y.last)
    {G : F.obj (D.obj y) ⟶ F.obj (D.obj x)} {ε : F.obj (D.obj y) ⊗ Δ[1] ⟶ F.obj (D.obj y)}
    (h₀ : ι₀ ≫ ε = G ≫ F.map (D.map (homOfLE h))) (h₁ : ι₁ ≫ ε = 𝟙 _)
    (hε : ∀ d, IsTerminalArrow (F.map (D.map (homOfLE h))) (G.app _ d) (homotopyTrace ε d)) :
    AreNaturallyEquivalent (valueAt F D x) (valueAt F D y ≫ G) :=
  have := hF (D.obj x)
  have := hF (D.obj y)
  areNaturallyEquivalent_of_terminal h₀ h₁ hε (ι₀_legTransformation h) (ι₁_legTransformation h)
    (isTerminalArrow_legTransformation h hF hD hlast)

omit h in
/-- **One correspondence pushes forward and then pulls back by the right adjoint.** -/
theorem areNaturallyEquivalent_pushPull {t p : SpanShape.{u} n}
    (hf : (firstPoint : SpanShape n) ≤ t)
    (hb : p ≤ t) (hfirst : t.first = 0) (hlast : p.last = t.last)
    {G : F.obj (D.obj t) ⟶ F.obj (D.obj p)} {ε : F.obj (D.obj t) ⊗ Δ[1] ⟶ F.obj (D.obj t)}
    (h₀ : ι₀ ≫ ε = G ≫ F.map (D.map (homOfLE hb))) (h₁ : ι₁ ≫ ε = 𝟙 _)
    (hε : ∀ d, IsTerminalArrow (F.map (D.map (homOfLE hb))) (G.app _ d) (homotopyTrace ε d)) :
    AreNaturallyEquivalent (valueAt F D p)
      (evaluation F D ≫ F.map (D.map (homOfLE hf)) ≫ G) := by
  have := hF (D.obj p)
  have := hF (D.obj t)
  have hb' := areNaturallyEquivalent_valueAt_backward hb hF hD hlast h₀ h₁ hε
  have hf' := (areNaturallyEquivalent_valueAt_forward (F := F) (D := D) hf hF hfirst.symm).symm
  rw [valueAt_firstPoint] at hf'
  rw [← Category.assoc]
  exact hb'.trans (hf'.comp_right G)

end SpanShape

end InfinityCat
