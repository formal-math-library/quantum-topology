import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.RelativeLocalization.CoherentIso
import Canon.Lemmas.InfinityCat.RelativeLocalization.FamilySegal

/-!
# Invariants of the fibres of a relative localization

When transport is stable, a functor out of the fibre of an opfibration over an object that
inverts the vertical class tells apart the objects of that fibre in the relative localization:
objects joined by an invertible edge of the fibre there have isomorphic values.

## Main results

* `InfinityCat.exists_coherentIso_of_isInvertibleEdge`: an invertible edge of a quasicategory
  extends to a coherent isomorphism.
* `InfinityCat.RelativeLocalization.exists_extension_fibre`: such functors extend to the fibre.
* `InfinityCat.RelativeLocalization.nonempty_iso_of_isInvertibleEdge_fibre`,
  `InfinityCat.RelativeLocalization.isIso_map_of_isInvertibleEdge_fibre`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits

namespace InfinityCat

/-- An invertible edge of a quasicategory is the forward edge of a coherent isomorphism. -/
theorem exists_coherentIso_of_isInvertibleEdge {E : SSet.{u}} [Quasicategory E] {x : E _⦋1⦌}
    (hx : E.IsInvertibleEdge x) :
    ∃ g : coherentIso.{u} ⟶ E, forwardEdge ≫ g = SSet.yonedaEquiv.symm x := by
  have hbot : ∀ d, IsEmpty ((((⊥ : (Δ[0] : SSet.{u}).Subcomplex)) : SSet.{u}).obj d) :=
    fun d => ⟨fun z => z.2.elim⟩
  let U : coherentIso.{u} ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E :=
    { app := fun d => ↾fun z => (hbot d).elim z.2
      naturality := fun d _ _ => by ext z; exact (hbot d).elim z.2 }
  obtain ⟨G, -, hG⟩ := exists_extension_coherentIso (⊥ : (Δ[0] : SSet.{u}).Subcomplex) U
    (fst _ _ ≫ SSet.yonedaEquiv.symm x) (SSet.hom_ext fun d => by ext z; exact (hbot d).elim z.2)
    fun k => by
      rw [lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]
      exact hx
  refine ⟨lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ G, ?_⟩
  have h : forwardEdge ≫ lift (𝟙 coherentIso.{u}) (stdSimplex.isTerminalObj₀.from _) =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ forwardEdge ▷ (Δ[0] : SSet.{u}) := by
    rw [comp_lift, lift_whiskerRight, Category.id_comp, Category.comp_id]
    exact congrArg (lift _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [← Category.assoc, h, Category.assoc, hG, lift_fst_assoc, Category.id_comp]

namespace RelativeLocalization

open Monadicity

variable {D I : Type (u + 1)} [Category.{u} D] [Category.{u} I] {p : D ⥤ I}

/-- **Functors on a fibre extend.**  A functor out of the fibre over `i` that inverts the vertical
class extends, up to isomorphism, to the fibre of the relative localization over `i`. -/
theorem exists_extension_fibre
    (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    {W : MorphismProperty D} (hW : IsStableVertical p W) {S : SSet.{u + 1}} (e : nerve I ⟶ S)
    [IsIso e] (q : nerve D ⟶ S) (hq : nerveMap p ≫ e = q) (W' : Set ((nerve D) _⦋1⦌))
    (hW' : ∀ x, nerveEdges W x ↔ verticalClass q W' x) (i : I)
    {C : Type (u + 1)} [Category.{u + 1} C] (G : p.Fiber i ⥤ C)
    (hG : (W.inverseImage Functor.Fiber.fiberInclusion).IsInvertedBy G)
    {l' : nerve (p.Fiber i) ⟶ (fibre (relativeLocalization.toBase q W')
      (e.app (op ⦋0⦌) (ComposableArrows.mk₀ i)) : SSet.{u + 1})}
    (hl' : l' ≫ (fibre _ _).ι =
      nerveMap (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ≫ relativeLocalization.unit q W') :
    ∃ F : (fibre (relativeLocalization.toBase q W')
      (e.app (op ⦋0⦌) (ComposableArrows.mk₀ i)) : SSet.{u + 1}) ⟶ nerve C,
      Nonempty (functorOfMap (l' ≫ F) ≅ G) := by
  obtain ⟨E, L, q₀, hE, hq₀, hLq, hL, -, hfib⟩ :=
    exists_localization_over_large_fibres hp hW e
  have : Quasicategory S := quasicategory_of_iso (asIso e)
  have := hq₀.1
  rw [hq] at hLq
  have key : ∀ v : VerticalEdge q W', ∃ b : coherentIso.{u + 1} ⟶ E,
      forwardEdge ≫ b = SSet.yonedaEquiv.symm v.1 ≫ L ∧
        b ≫ q₀ = SSet.const (q.app _ ((nerve D).δ 1 v.1)) := fun v => by
    set s := q.app _ ((nerve D).δ 1 v.1)
    have hs : q₀.app _ (L.app _ v.1) = S.σ 0 s :=
      ((congrArg (fun t => t.app (op ⦋1⦌) v.1) hLq).trans v.2.2 :)
    have hmem : L.app _ v.1 ∈ (fibre q₀ s).obj (op ⦋1⦌) :=
      (congrArg (· ∈ (Subcomplex.ofSimplex s).obj (op ⦋1⦌)) hs).mpr
        ((Subcomplex.ofSimplex s).map _ (Subcomplex.mem_ofSimplex_obj s))
    let w : (fibre q₀ s : SSet.{u + 1}) _⦋1⦌ := ⟨L.app _ v.1, hmem⟩
    obtain ⟨J⟩ := IsCoCartesianEdge.invStruct_fibre (p := q₀) (Edge.mk' w)
      (isCoCartesianEdge_of_isInvertibleEdge hq₀.1 (Edge.mk' (L.app _ v.1))
        (hL.1 _ ((hW' v.1).2 v.2)))
    obtain ⟨b, hb⟩ := exists_coherentIso_of_isInvertibleEdge (E := (fibre q₀ s : SSet.{u + 1}))
      (x := w) ⟨J⟩
    refine ⟨b ≫ (fibre q₀ s).ι, ?_, ?_⟩
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb).trans ?_)
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans
        (congrArg (L.app (op ⦋1⦌)) (Equiv.apply_symm_apply _ v.1)).symm
    · rw [Category.assoc, fibre_ι_comp, comp_const]
  choose b hb hbq using key
  let H₀ : withInverses q W' ⟶ E := pushout.desc L (Sigma.desc b) (Sigma.hom_ext _ _ fun v => by
    rw [verticalEdges, intervalsToIsos, Sigma.ι_desc_assoc, Limits.Sigma.ι_map_assoc,
      Sigma.ι_desc]
    exact (hb v).symm)
  have sq : CommSq H₀ (relativeLocalizationData q W').i q₀
      (relativeLocalization.toBase q W') := ⟨by
    refine Eq.trans ?_ (relativeLocalizationData q W').fac.symm
    refine pushout.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).symm.trans ?_
      rw [pushout.inl_desc, hLq]
      exact (pushout.inl_desc _ _ _).symm
    · simp only [H₀, withInverses.toBase, pushout.inr_desc, pushout.inr_desc_assoc]
      refine Sigma.hom_ext _ _ fun v => ?_
      rw [isosToBase, Sigma.ι_desc_assoc, Sigma.ι_desc, hbq]⟩
  have : HasLiftingProperty (relativeLocalizationData q W').i q₀ :=
    (relativeLocalizationData q W').hi q₀ hq₀.1.mem
  obtain ⟨⟨H, hH, hHq⟩⟩ := HasLiftingProperty.sq_hasLift sq
  have hLH : relativeLocalization.unit q W' ≫ H = L :=
    (Category.assoc _ _ _).trans
      ((congrArg (pushout.inl _ _ ≫ ·) hH).trans (pushout.inl_desc _ _ _))
  obtain ⟨l, hl, hloc⟩ := hfib i
  obtain ⟨F, ⟨θ⟩⟩ := exists_extension_of_isLocalizationAt hloc G hG
  let Φ : (fibre (relativeLocalization.toBase q W')
      (e.app (op ⦋0⦌) (ComposableArrows.mk₀ i)) : SSet.{u + 1}) ⟶
      (fibre q₀ (e.app (op ⦋0⦌) (ComposableArrows.mk₀ i)) : SSet.{u + 1}) :=
    Subcomplex.lift ((fibre (relativeLocalization.toBase q W') _).ι ≫ H)
      (range_le_fibre _ _ _
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hHq).trans (fibre_ι_comp _ _))))
  refine ⟨Φ ≫ F, ⟨eqToIso ?_ ≪≫ θ⟩⟩
  rw [← Category.assoc]
  refine congrArg (fun t => functorOfMap (t ≫ F)) ?_
  refine (cancel_mono (fibre q₀ _).ι).1 ?_
  exact (Category.assoc _ _ _).trans (((congrArg (l' ≫ ·) (Subcomplex.lift_ι _ _)).trans
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ H) hl')).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hLH)))).trans hl.symm)

variable (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
  {W : MorphismProperty D} (hW : IsStableVertical p W) {S : SSet.{u + 1}} (e : nerve I ⟶ S)
  [IsIso e] (q : nerve D ⟶ S) (hq : nerveMap p ≫ e = q) (W' : Set ((nerve D) _⦋1⦌))
  (hW' : ∀ x, nerveEdges W x ↔ verticalClass q W' x) (i : I)
  {C : Type (u + 1)} [Category.{u + 1} C] (G : p.Fiber i ⥤ C)
  (hG : (W.inverseImage Functor.Fiber.fiberInclusion).IsInvertedBy G)

omit [IsIso e] in
include hq in
/-- The fibre over `i`, as part of that of the relative localization. -/
theorem exists_fibreMap :
    ∃ l : nerve (p.Fiber i) ⟶ (fibre (relativeLocalization.toBase q W')
      (e.app (op ⦋0⦌) (ComposableArrows.mk₀ i)) : SSet.{u + 1}),
      l ≫ (fibre _ _).ι =
        nerveMap (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ≫
          relativeLocalization.unit q W' := by
  refine ⟨Subcomplex.lift _ (range_le_fibre _ _ _ ?_), Subcomplex.lift_ι _ _⟩
  have hu : relativeLocalization.unit q W' ≫ relativeLocalization.toBase q W' = q :=
    (Category.assoc _ _ _).trans
      ((congrArg _ (relativeLocalizationData q W').fac).trans (pushout.inl_desc _ _ _))
  rw [Category.assoc, hu, ← hq, ← Category.assoc]
  refine (congrArg (· ≫ e) (?_ : _ = nerveMap ((Functor.const (p.Fiber i)).obj i))).trans ?_
  · exact congrArg nerveMap Functor.Fiber.fiberInclusion_comp_eq_const
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    change _ = S.map _ (e.app (op ⦋0⦌) (ComposableArrows.mk₀ i))
    refine Eq.trans ?_ (NatTrans.naturality_apply e
      (SimplexCategory.const (unop d) ⦋0⦌ 0).op (ComposableArrows.mk₀ i))
    rfl

include hp hW hq hW' hG in
/-- **Invariants of the fibres.**  Objects that an invertible edge joins in the fibre of the
relative localization have isomorphic values. -/
theorem nonempty_iso_of_isInvertibleEdge_fibre (X Y : p.Fiber i)
    {x y : (fibre (relativeLocalization.toBase q W')
      (e.app (op ⦋0⦌) (ComposableArrows.mk₀ i)) : SSet.{u + 1}) _⦋0⦌}
    (hx : x.1 = (relativeLocalization.unit q W').app (op ⦋0⦌) (nerveEquiv.symm X.1))
    (hy : y.1 = (relativeLocalization.unit q W').app (op ⦋0⦌) (nerveEquiv.symm Y.1))
    (g : Edge x y) (hg : IsInvertibleEdge g) : Nonempty (G.obj X ≅ G.obj Y) := by
  obtain ⟨l, hl⟩ := exists_fibreMap e q hq W' i
  obtain ⟨F, ⟨θ⟩⟩ := exists_extension_fibre hp hW e q hq W' hW' i G hG hl
  have key : ∀ (Z : p.Fiber i) (z : (fibre (relativeLocalization.toBase q W')
      (e.app (op ⦋0⦌) (ComposableArrows.mk₀ i)) : SSet.{u + 1}) _⦋0⦌),
      z.1 = (relativeLocalization.unit q W').app (op ⦋0⦌) (nerveEquiv.symm Z.1) →
        z = l.app (op ⦋0⦌) (nerveEquiv.symm Z) := fun Z z hz => by
    refine Subtype.ext (hz.trans ?_)
    refine Eq.trans ?_ (congrArg (fun t => t.app (op ⦋0⦌) (nerveEquiv.symm Z)) hl).symm
    exact congrArg ((relativeLocalization.unit q W').app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hi : IsIso (nerve.homEquiv (g.map F)) :=
    (isInvertibleEdge_iff_isIso_homEquiv _).1 (hg.map F)
  exact ⟨(θ.app X).symm ≪≫
    eqToIso (congrArg (fun z => nerveEquiv (F.app _ z)) (key X x hx)).symm ≪≫
    @asIso _ _ _ _ (nerve.homEquiv (g.map F)) hi ≪≫
    eqToIso (congrArg (fun z => nerveEquiv (F.app _ z)) (key Y y hy)) ≪≫ θ.app Y⟩

include hp hW hq hW' hG in
/-- A morphism of the fibre whose image is invertible in the fibre of the relative localization
is sent to an isomorphism. -/
theorem isIso_map_of_isInvertibleEdge_fibre {X Y : p.Fiber i} (f : X ⟶ Y)
    {g : (fibre (relativeLocalization.toBase q W')
      (e.app (op ⦋0⦌) (ComposableArrows.mk₀ i)) : SSet.{u + 1}) _⦋1⦌}
    (hgf : g.1 = (relativeLocalization.unit q W').app (op ⦋1⦌) (ComposableArrows.mk₁ f.1))
    (hg : IsInvertibleEdge (Edge.mk' g)) : IsIso (G.map f) := by
  obtain ⟨l, hl⟩ := exists_fibreMap e q hq W' i
  obtain ⟨F, ⟨θ⟩⟩ := exists_extension_fibre hp hW e q hq W' hW' i G hG hl
  have h : g = ((nerve.edgeMk f).map l).edge := by
    refine Subtype.ext (hgf.trans ?_)
    refine Eq.trans ?_ (congrArg (fun t => t.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) hl).symm
    exact congrArg ((relativeLocalization.unit q W').app (op ⦋1⦌))
      (nerveMap_app_mk₁ (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) f).symm
  have : IsIso ((functorOfMap (l ≫ F)).map f) :=
    (isInvertibleEdge_iff_isIso_homEquiv _).1
      (isInvertibleEdge_of_edge_eq (f := (Edge.mk' g).map F)
        (f' := (nerve.edgeMk f).map (l ≫ F)) (congrArg (F.app _) h) (hg.map F))
  exact (NatIso.isIso_map_iff θ f).1 this

end RelativeLocalization

end InfinityCat
