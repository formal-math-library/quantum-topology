import Canon.Lemmas.InfinityCat.EquivalencePreimage
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.LanglandsTheory.Family.GlobalFromLifts
import Canon.Lemmas.LanglandsTheory.Family.LocallyCoCartesianOfFills
import Canon.Lemmas.LanglandsTheory.Family.PositionFibres

/-!
# The fibre of a full subfamily over a tuple as the product over its positions

In a full subfamily that is a coCartesian fibration let an operator retract onto its start, let
the edges of sections that are coCartesian on all edges fill horns over their images among all
objects, and let membership over the start be membership at the kept colours and at the end.
Then the fibre of the subfamily over the start is, by colours and transport, the product of the
fibre of the kept colours and the fibre over the end.

See more: Lurie, *Higher algebra*, 2.1.1.

## Main results

* `LanglandsTheory.isEquivalence_of_range_eq_fullSubcomplex`: restriction of an equivalence.
* `LanglandsTheory.toFullFibre`, `LanglandsTheory.isEquivalence_toFullFibre`: sections with values in
  a set of objects give the fibre of its full subfamily.
* `LanglandsTheory.areNaturallyEquivalent_toFullFibre_transport`: transport in the subfamily.
* `LanglandsTheory.isEquivalence_lift_keep_transport`: the fibre of the subfamily.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair
open LanglandsSpectral (constantChain operationPoints vertexBase vertexSections vertexFamily
  tupleFibre toFamily toFibre)

noncomputable section

namespace LanglandsTheory

section Range

variable {X Y Z : SSet.{w}}

/-- An equivalence restricts to a full simplicial subset given by a monomorphism. -/
theorem isEquivalence_of_range_eq_fullSubcomplex {F : X ⟶ Y} (hF : IsEquivalence F)
    {Q : Set (Y _⦋0⦌)} (hQ : ∀ a b (g : Edge a b), InfinityCat.IsInvertibleEdge g → b ∈ Q → a ∈ Q)
    (j : Z ⟶ Y) [Mono j] (hj : Subcomplex.range j = InfinityCat.fullSubcomplex Y Q) {P : Set (X _⦋0⦌)}
    (hP : P = F.app _ ⁻¹' Q) {F' : (InfinityCat.fullSubcomplex X P : SSet.{w}) ⟶ Z}
    (h : F' ≫ j = (InfinityCat.fullSubcomplex X P).ι ≫ F) : IsEquivalence F' := by
  have hmap := hF.fullMap hP hQ
  obtain ⟨_, _, -⟩ := id hmap
  let θ : Z ⟶ (InfinityCat.fullSubcomplex Y Q : SSet.{w}) := Subcomplex.lift j hj.le
  have hθι : θ ≫ (InfinityCat.fullSubcomplex Y Q).ι = j := Subcomplex.lift_ι _ _
  have hθ : IsIso θ := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun d => (isIso_iff_bijective _).2 ⟨fun a b hab => ?_, fun z => ?_⟩
    · exact ((mono_iff_injective (j.app d)).1 inferInstance) (congrArg Subtype.val hab)
    · obtain ⟨a, ha⟩ := (hj.ge d z.2 : z.1 ∈ (Subcomplex.range j).obj d)
      exact ⟨a, Subtype.ext ha⟩
  have := quasicategory_of_iso (asIso θ).symm
  have e : F' ≫ θ = InfinityCat.fullMap F fun _ hx => hP.subset hx := by
    rw [← cancel_mono (InfinityCat.fullSubcomplex Y Q).ι, Category.assoc, hθι, h]
    rfl
  exact IsEquivalence.of_comp_right (isEquivalence_of_isIso θ) (e ▸ hmap)

/-- The fibre of a full subfamily has as range the full subset of the fibre. -/
theorem range_fibreMap_fullSubcomplex (q : X ⟶ Y) (P : Set (X _⦋0⦌)) (s : Y _⦋0⦌) :
    Subcomplex.range (fibreMap (p := (InfinityCat.fullSubcomplex X P).ι ≫ q) (q := q) (InfinityCat.fullSubcomplex X P).ι
      rfl s) = InfinityCat.fullSubcomplex (fibre q s : SSet.{w}) {x | x.1 ∈ P} := by
  refine le_antisymm (range_le_fullSubcomplex _ fun y =>
    (vertex_mem_fullSubcomplex_iff _).1 y.1.2) ?_
  rintro d ⟨x, hx⟩ hv
  have hP : x ∈ (InfinityCat.fullSubcomplex X P).obj d := fun v => hv v
  exact ⟨⟨⟨x, hP⟩, hx⟩, rfl⟩

/-- A homotopy on the objects of a set with both ends in a set takes values there. -/
theorem range_whiskerRight_le_fullSubcomplex (M : X ⊗ Δ[1] ⟶ Y) {Q : Set (X _⦋0⦌)}
    {P : Set (Y _⦋0⦌)} (h : ∀ i v, v ∈ Q →
      (lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ M).app _ v ∈ P) :
    Subcomplex.range ((InfinityCat.fullSubcomplex X Q).ι ▷ Δ[1] ≫ M) ≤
      InfinityCat.fullSubcomplex Y P :=
  range_le_fullSubcomplex _ fun ⟨v, t⟩ => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    refine Set.mem_of_eq_of_mem ?_ (h i v.1 ((vertex_mem_fullSubcomplex_iff _).1 v.2))
    exact congrArg (M.app (op ⦋0⦌))
      (Prod.ext rfl (InfinityCat.const_app_zero (stdSimplex.obj₀Equiv.symm i) v.1).symm)

/-- Two equal composites agree on vertices. -/
theorem vertex_eq_of_comp_eq {V : SSet.{w}} {g : X ⟶ Y} {k : Y ⟶ Z} {g' : X ⟶ V} {k' : V ⟶ Z}
    (h : g ≫ k = g' ≫ k') (x : X _⦋0⦌) : k.app _ (g.app _ x) = k'.app _ (g'.app _ x) := by
  rw [← NatTrans.comp_app_apply, h, NatTrans.comp_app_apply]

end Range

section Fibre

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- The fibre of a full subfamily lies in the fibre. -/
theorem mono_fibreMap_fullSubcomplex {X Y : SSet.{w}} (q : X ⟶ Y) (P : Set (X _⦋0⦌))
    (s : Y _⦋0⦌) :
    Mono (fibreMap (p := (InfinityCat.fullSubcomplex X P).ι ≫ q) (q := q)
      (InfinityCat.fullSubcomplex X P).ι rfl s) :=
  ⟨fun b c h => by
    rw [← cancel_mono (fibre ((InfinityCat.fullSubcomplex X P).ι ≫ q) s).ι,
      ← cancel_mono (InfinityCat.fullSubcomplex X P).ι]
    simpa only [fibreMap, Category.assoc, Subcomplex.lift_ι] using congrArg (· ≫ (fibre q s).ι) h⟩

/-- A set of objects is closed under equivalences of sections over tuples. -/
def IsClosedUnderEquivalences (P : Set ((correspondenceFamily ω β p) _⦋0⦌)) : Prop :=
  ∀ (σ₀ : ComposableArrows O 0) (v v' : (vertexSections ω β p σ₀) _⦋0⦌) (γ : Edge v v'),
    Nonempty γ.InvStruct → (toFamily ω β p σ₀).app _ v ∈ P → (toFamily ω β p σ₀).app _ v' ∈ P

/-- Among the sections over a tuple such a set is closed under invertible edges. -/
theorem IsClosedUnderEquivalences.mem_of_sectionEdge
    {P : Set ((correspondenceFamily ω β p) _⦋0⦌)} (hP : IsClosedUnderEquivalences P)
    [Quasicategory (B ⊗ NFin.{w})] (hp : InnerFibration p) (σ₀ : ComposableArrows O 0)
    (u u' : (vertexSections ω β p σ₀) _⦋0⦌) (g : Edge u u') (hg : InfinityCat.IsInvertibleEdge g)
    (hu' : (toFamily ω β p σ₀).app _ u' ∈ P) : (toFamily ω β p σ₀).app _ u ∈ P := by
  have := quasicategory_sectionsOver hp (vertexBase ω β σ₀)
  obtain ⟨l, r, ⟨c₁⟩, ⟨c₂⟩⟩ := hg
  obtain ⟨J⟩ := nonempty_invStruct_of_isIso_homMk g ((isInvertibleEdge_iff_isIso_homMk g).1
    (isInvertibleEdge_of_left_right g c₁ c₂))
  exact hP σ₀ u' u J.inv ⟨⟨g, J.invHomId, J.homInvId⟩⟩ hu'

/-- In a fibre over a tuple such a set is closed under invertible edges. -/
theorem IsClosedUnderEquivalences.mem_of_edge {P : Set ((correspondenceFamily ω β p) _⦋0⦌)}
    (hP : IsClosedUnderEquivalences P) {σ₀ : ComposableArrows O 0}
    [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p] [Quasicategory (tupleFibre ω β p σ₀)]
    {a b : (tupleFibre ω β p σ₀) _⦋0⦌} (g : Edge a b) (hg : InfinityCat.IsInvertibleEdge g)
    (hb : b.1 ∈ P) : a.1 ∈ P := by
  obtain ⟨g', g'', ⟨h₁⟩, ⟨h₂⟩⟩ := hg
  obtain ⟨v, hv⟩ := LanglandsSpectral.exists_toFibre_eq a
  obtain ⟨v', hv'⟩ := LanglandsSpectral.exists_toFibre_eq b
  subst hv hv'
  obtain ⟨γ, ⟨J⟩, -⟩ := LanglandsSpectral.exists_toFibre_homMk_eq g
    (nonempty_invStruct_of_isIso_homMk g ((isInvertibleEdge_iff_isIso_homMk g).1
      (isInvertibleEdge_of_left_right g h₁ h₂)))
  exact hP σ₀ v' v J.inv ⟨⟨γ, J.invHomId, J.homInvId⟩⟩ hb

/-- The sections over a tuple with values in a set of objects. -/
abbrev sectionsInto (P : Set ((correspondenceFamily ω β p) _⦋0⦌)) (σ₀ : ComposableArrows O 0) :
    (vertexSections ω β p σ₀).Subcomplex :=
  InfinityCat.fullSubcomplex _ {v | (toFamily ω β p σ₀).app _ v ∈ P}

/-- They give objects of the fibre of the full subfamily. -/
def toFullFibre (P : Set ((correspondenceFamily ω β p) _⦋0⦌)) (σ₀ : ComposableArrows O 0) :
    (sectionsInto P σ₀ : SSet.{w}) ⟶
      fibre ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p) σ₀ :=
  Subcomplex.lift (Subcomplex.lift ((sectionsInto P σ₀).ι ≫ toFamily ω β p σ₀)
    (range_le_fullSubcomplex _ fun v =>
      show (toFamily ω β p σ₀).app _ v.1 ∈ P from (vertex_mem_fullSubcomplex_iff v.1).1 v.2))
    (range_le_fibre _ _ _ (by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ correspondenceFamily.proj ω β p)
        (Subcomplex.lift_ι _ _)).trans ?_)
      refine ((Category.assoc _ _ _).trans (congrArg ((sectionsInto P σ₀).ι ≫ ·)
        (?_ : toFamily ω β p σ₀ ≫ _ = SSet.const σ₀))).trans (SSet.comp_const _ _)
      have h := congrArg (toFibre ω β p σ₀ ≫ ·)
        (fibre_ι_comp (correspondenceFamily.proj ω β p) σ₀)
      exact h.trans (SSet.comp_const _ _)))

/-- Their values are those among all objects. -/
theorem toFullFibre_fibreMap (P : Set ((correspondenceFamily ω β p) _⦋0⦌))
    (σ₀ : ComposableArrows O 0) :
    toFullFibre P σ₀ ≫ fibreMap (p := (InfinityCat.fullSubcomplex _ P).ι ≫
        correspondenceFamily.proj ω β p) (q := correspondenceFamily.proj ω β p)
        (InfinityCat.fullSubcomplex _ P).ι rfl σ₀ =
      (sectionsInto P σ₀).ι ≫ toFibre ω β p σ₀ := by
  rw [← cancel_mono (fibre (correspondenceFamily.proj ω β p) σ₀).ι]
  simp only [fibreMap, toFullFibre, toFibre, Category.assoc, Subcomplex.lift_ι,
    Subcomplex.lift_ι_assoc]

/-- They are equivalent to it. -/
theorem isEquivalence_toFullFibre {P : Set ((correspondenceFamily ω β p) _⦋0⦌)}
    (hP : IsClosedUnderEquivalences P) (σ₀ : ComposableArrows O 0)
    [Quasicategory (B ⊗ NFin.{w})] [InnerFibration (correspondenceFamily.proj ω β p)]
    (hp : IsCoCartesianFibration p) : IsEquivalence (toFullFibre P σ₀) := by
  have := hp.1
  have := InfinityCat.quasicategory_fibre (correspondenceFamily.proj ω β p) σ₀
  have := mono_fibreMap_fullSubcomplex (correspondenceFamily.proj ω β p) P σ₀
  exact isEquivalence_of_range_eq_fullSubcomplex (LevelFibre.isEquivalence_toFibre ω β p σ₀ hp)
    (fun _ _ g hg hb => hP.mem_of_edge g hg hb)
    (fibreMap (p := (InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p)
      (q := correspondenceFamily.proj ω β p) (InfinityCat.fullSubcomplex _ P).ι rfl σ₀)
    (range_fibreMap_fullSubcomplex (correspondenceFamily.proj ω β p) P σ₀) rfl
    (toFullFibre_fibreMap P σ₀)

section Operator

variable {σ : ComposableArrows O 1}
  {ret : partPoints ω σ ⟶ partPoints ω (constantChain (levelTuple σ 0) 0)}
  (hret : ret ≫ vertexBase ω β (levelTuple σ 0) = partPoints.base ω β σ)
  (hsect : levelPoints ω σ 0 ≫ ret = 𝟙 _)
  (hu₀ : (levelPoints ω σ 1 ≫ ret) ≫ vertexBase ω β (levelTuple σ 0) =
    vertexBase ω β (levelTuple σ 1))

variable {P : Set ((correspondenceFamily ω β p) _⦋0⦌)}

include hret hsect in
/-- **Transport in a full subfamily is restriction along the retraction at the end.** -/
theorem areNaturallyEquivalent_toFullFibre_transport
    (hq : IsCoCartesianFibration
      ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p))
    (hfill : ∀ e : (correspondenceFamily ω β p) _⦋1⦌, e.1 = σ →
      (∀ x, IsCoCartesianEdge p (e.2.1.app (op ⦋1⦌) x)) →
        FillsHornsOverEdge (correspondenceFamily.proj ω β p) e)
    (hG : ∀ v ∈ {v | (toFamily ω β p (levelTuple σ 0)).app _ v ∈ P},
      (restriction p (levelPoints ω σ 1 ≫ ret) hu₀).app _ v ∈
        {v | (toFamily ω β p (levelTuple σ 1)).app _ v ∈ P})
    {f : Edge (X := nerve O) (levelTuple σ 0) (levelTuple σ 1)} (hf : f.edge = σ)
    {T : (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p)
        (levelTuple σ 0) : SSet.{w}) ⟶
      fibre ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p) (levelTuple σ 1)}
    (hT : IsAssociatedFunctor
      ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p) f T) :
    AreNaturallyEquivalent (toFullFibre P (levelTuple σ 0) ≫ T)
      (InfinityCat.fullMap _ hG ≫ toFullFibre P (levelTuple σ 1)) := by
  let F := InfinityCat.fullSubcomplex (correspondenceFamily ω β p) P
  let S : SSet.{w} := sectionsInto P (levelTuple σ 0)
  obtain ⟨h, ⟨hhp, hc⟩, h₀, h₁⟩ := hT
  have h0 : partPoints ω (constantChain (levelTuple σ 0) 0) ◁
        𝟙 (vertexSections ω β p (levelTuple σ 0)) ≫ vertexFamily ω β p (levelTuple σ 0) =
      (levelPoints ω σ 0 ≫ ret) ▷ _ ≫ vertexFamily ω β p (levelTuple σ 0) := by
    rw [hsect, MonoidalCategory.whiskerLeft_id]
    exact congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _).symm
  have hend₀ := (retractedFamily_end ω β ret hret 0 h0).trans (Category.id_comp _)
  have hend₁ := retractedFamily_end ω β ret hret 1
    (restriction_family (q := p) (levelPoints ω σ 1 ≫ ret) hu₀)
  let R : S ⊗ Δ[1] ⟶ correspondenceFamily ω β p :=
    (sectionsInto P (levelTuple σ 0)).ι ▷ _ ≫ retractedFamily ω β p ret hret
  have hR : Subcomplex.range R ≤ F := range_whiskerRight_le_fullSubcomplex
    (retractedFamily ω β p ret hret) fun i v hv => by
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · rw [hend₀]
        exact hv
      · rw [hend₁, NatTrans.comp_app_apply]
        exact hG v hv
  refine hq.areNaturallyEquivalent_transport f
    (h := toFullFibre P (levelTuple σ 0) ▷ Δ[1] ≫ h) (h' := Subcomplex.lift R hR)
    ⟨by rw [Category.assoc, hhp, whiskerRight_snd_assoc], fun v => ?_⟩
    ⟨?_, fun v => ?_⟩ ?_ ?_ ?_
  · rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact hc _
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ correspondenceFamily.proj ω β p)
      (Subcomplex.lift_ι R hR)).trans ?_)
    rw [Category.assoc, retractedFamily_proj, whiskerRight_snd_assoc, hf]
  · refine (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).2
      (isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_fullSubcomplex
        (hfill _ ?_ fun x => ?_)))
    · exact congrArg (fun t : Fin 2 →o Fin 2 => σ.whiskerLeft t.monotone.functor)
        (show SSet.stdSimplex.asOrderHom.{w} (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = OrderHom.id
          from rfl)
    · exact isCoCartesianEdge_retractedFamily ω β ret hret _ x
  · rw [← cancel_mono F.ι]
    simp only [Category.assoc, ι₀_comp_assoc, reassoc_of% h₀, toFullFibre, R,
      Subcomplex.lift_ι_assoc]
    exact (congrArg ((sectionsInto P (levelTuple σ 0)).ι ≫ ·) hend₀).symm
  · rw [ι₁_comp_assoc, h₁, Category.assoc]
  · rw [← cancel_mono F.ι]
    simp only [Category.assoc, Subcomplex.lift_ι, toFullFibre, R]
    refine (congrArg ((sectionsInto P (levelTuple σ 0)).ι ≫ ·) hend₁).trans ?_
    rw [← reassoc_of% (InfinityCat.fullMap_ι (restriction p (levelPoints ω σ 1 ≫ ret) hu₀) hG)]
    exact congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _).symm

end Operator

variable {O₁ : Type w} [Category.{0} O₁] {π₁ : O₁ ⥤ FinPtd.{w}} {Φ₁ : O ⥤ O₁}
  {ι₁ : PositionEmbedding Φ₁ π π₁} {W₁ : SSet.{w}} {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B}
  {α₁ : pullback (nerveMap (KeptOperation.toKept ι₁)) ω₁ ⟶ W}
  {hω₁ : α₁ ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι₁)}
  {hβ₁ : α₁ ≫ β = pullback.snd _ _ ≫ β₁}

include hβ₁ in
/-- Sections over a tuple of kept positions and one more are pairs. -/
theorem isEquivalence_lift_restriction_keep (hp : InnerFibration p) [Quasicategory (B ⊗ NFin.{w})]
    {σ₀ : ComposableArrows O 0} {r₀ : Fin (π.obj (σ₀.obj 0)).card}
    (he : Function.Bijective (Sum.elim (keptPosition ι₁ σ₀) fun _ : PUnit.{1} => r₀))
    (hκ₁ : ∀ a, IsEquivalenceOver (operationPoints.base ω₁ β₁ _) (operationPoints.base ω β _)
      (keptPointsAt ι₁ α₁ hω₁ (keptOperationAt ι₁ σ₀ a)))
    {C : SSet.{w}} {g₀ : C ⟶ (positionRegion ω σ₀ fun _ : PUnit.{1} => r₀ : SSet.{w})}
    (hd₀ : Descends p ((positionRegion ω σ₀ fun _ : PUnit.{1} => r₀).ι ≫ vertexBase ω β σ₀) g₀)
    {k : C ⟶ partPoints ω (constantChain σ₀ 0)}
    (hk : g₀ ≫ (positionRegion ω σ₀ fun _ : PUnit.{1} => r₀).ι = k)
    {u : C ⟶ B ⊗ NFin.{w}} (hu : k ≫ vertexBase ω β σ₀ = u)
    (hu₁ : partPoints.keep ι₁ α₁ hω₁ (constantChain σ₀ 0) ≫ vertexBase ω β σ₀ =
      vertexBase ω₁ β₁ (σ₀ ⋙ Φ₁)) :
    IsEquivalence (lift (restriction p (partPoints.keep ι₁ α₁ hω₁ (constantChain σ₀ 0)) hu₁)
      (restriction p k hu)) := by
  obtain ⟨g₁, hg₁, hd₁⟩ := descends_keep ι₁ α₁ hω₁ hβ₁ p σ₀ hp hκ₁
  have hbij : ∀ d, Function.Bijective (Sum.elim
      (fun x => (positionRegion ω σ₀ (keptPosition ι₁ σ₀)).ι.app d x)
      fun x => (positionRegion ω σ₀ fun _ : PUnit.{1} => r₀).ι.app d x) := fun d => by
    let R := positionRegion ω σ₀ (Sum.elim (keptPosition ι₁ σ₀) fun _ : PUnit.{1} => r₀)
    have hR : R = ⊤ := positionRegion_eq_top ω σ₀ he.2
    have hι : Function.Bijective fun x => R.ι.app d x :=
      ⟨fun _ _ h => Subtype.ext h, fun z => ⟨⟨z, hR ▸ Set.mem_univ _⟩, rfl⟩⟩
    have := hι.comp (sumElim_bijective_region (ω := ω) (e₁ := keptPosition ι₁ σ₀)
      (e₂ := fun _ : PUnit.{1} => r₀)
      (fun i j h => Sum.inl_ne_inr (he.1 (a₁ := .inl i) (a₂ := .inr j) h)) d)
    convert this using 1
    funext x
    rcases x with x | x <;> rfl
  have h := isEquivalence_lift_restriction hp hbij hd₁ hd₀
    (u₀ := vertexBase ω₁ β₁ (σ₀ ⋙ Φ₁)) (u₁ := u) (by rw [hg₁]; exact hu₁) (by rw [hk]; exact hu)
  simp only [hg₁, hk] at h
  exact h

/-- Pairs of sections restrict to the sections with values in sets of objects. -/
theorem isEquivalence_lift_fullMap {V V₁ V₂ : SSet.{w}} {K : V ⟶ V₁} {G : V ⟶ V₂}
    (h : IsEquivalence (lift K G)) {Q : Set (V _⦋0⦌)} {Q₁ : Set (V₁ _⦋0⦌)} {Q₂ : Set (V₂ _⦋0⦌)}
    (h₁ : ∀ a b (g : Edge a b), InfinityCat.IsInvertibleEdge g → b ∈ Q₁ → a ∈ Q₁)
    (h₂ : ∀ a b (g : Edge a b), InfinityCat.IsInvertibleEdge g → b ∈ Q₂ → a ∈ Q₂)
    (hQ : ∀ v, v ∈ Q ↔ K.app _ v ∈ Q₁ ∧ G.app _ v ∈ Q₂) :
    IsEquivalence (lift (InfinityCat.fullMap K fun v hv => ((hQ v).1 hv).1)
      (InfinityCat.fullMap G fun v hv => ((hQ v).1 hv).2)) := by
  let i₁ := (InfinityCat.fullSubcomplex V₁ Q₁).ι
  let i₂ := (InfinityCat.fullSubcomplex V₂ Q₂).ι
  have : Mono (i₁ ⊗ₘ i₂) := ⟨fun b c e => CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono i₁).1 (by simpa using e =≫ fst _ _))
    ((cancel_mono i₂).1 (by simpa using e =≫ snd _ _))⟩
  refine isEquivalence_of_range_eq_fullSubcomplex h (Q := {y | y.1 ∈ Q₁ ∧ y.2 ∈ Q₂})
    (fun a b g hg hb => ⟨h₁ _ _ _ (hg.map (fst _ _)) hb.1, h₂ _ _ _ (hg.map (snd _ _)) hb.2⟩)
    (i₁ ⊗ₘ i₂) ?_ (Set.ext hQ) ?_
  · refine le_antisymm (range_le_fullSubcomplex _ fun y =>
      ⟨(vertex_mem_fullSubcomplex_iff _).1 y.1.2, (vertex_mem_fullSubcomplex_iff _).1 y.2.2⟩) ?_
    rintro d ⟨x, y⟩ hxy
    exact ⟨(⟨x, fun v => (hxy v).1⟩, ⟨y, fun v => (hxy v).2⟩), rfl⟩
  · rw [lift_map, comp_lift]
    rfl

variable {P : Set ((correspondenceFamily ω β p) _⦋0⦌)} {P₁ : Set ((correspondenceFamily ω₁ β₁ p) _⦋0⦌)}

/-- Restriction to kept colours on sections with values in the sets of objects. -/
theorem toFullFibre_comp_keep {σ₀ : ComposableArrows O 0}
    (hu₁ : partPoints.keep ι₁ α₁ hω₁ (constantChain σ₀ 0) ≫ vertexBase ω β σ₀ =
      vertexBase ω₁ β₁ (σ₀ ⋙ Φ₁))
    {a : (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p) σ₀ :
        SSet.{w}) ⟶
      fibre ((InfinityCat.fullSubcomplex _ P₁).ι ≫ correspondenceFamily.proj ω₁ β₁ p) (σ₀ ⋙ Φ₁)}
    (ha : a ≫ (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ P₁).ι =
      (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ P).ι ≫
        correspondenceFamily.keep ι₁ p α₁ hω₁ hβ₁)
    (hK : ∀ v ∈ {v | (toFamily ω β p σ₀).app _ v ∈ P},
      (restriction p (partPoints.keep ι₁ α₁ hω₁ (constantChain σ₀ 0)) hu₁).app _ v ∈
        {v | (toFamily ω₁ β₁ p (σ₀ ⋙ Φ₁)).app _ v ∈ P₁}) :
    toFullFibre P σ₀ ≫ a = InfinityCat.fullMap _ hK ≫ toFullFibre P₁ (σ₀ ⋙ Φ₁) := by
  refine (cancel_mono (fibre _ _).ι).1 ((cancel_mono (InfinityCat.fullSubcomplex _ P₁).ι).1 ?_)
  simp only [Category.assoc, ha, toFullFibre, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  exact (congrArg ((sectionsInto P σ₀).ι ≫ ·)
      (toFamily_keep ι₁ p α₁ hω₁ hβ₁ σ₀ (restriction_family (q := p) _ hu₁))).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toFamily ω₁ β₁ p (σ₀ ⋙ Φ₁))
      (InfinityCat.fullMap_ι _ hK).symm).trans (Category.assoc _ _ _)))

/-- **The fibre of a full subfamily over the start of an operator is, by kept colours and
transport, the product of the kept colours and the end.** -/
theorem isEquivalence_lift_keep_transport {σ : ComposableArrows O 1}
    (hp : IsCoCartesianFibration p) [Quasicategory (B ⊗ NFin.{w})]
    (hq : IsCoCartesianFibration
      ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p))
    [InnerFibration (correspondenceFamily.proj ω β p)]
    [InnerFibration (correspondenceFamily.proj ω₁ β₁ p)]
    (hrep : IsClosedUnderEquivalences P) (hrep₁ : IsClosedUnderEquivalences P₁)
    {ret : partPoints ω σ ⟶ partPoints ω (constantChain (levelTuple σ 0) 0)}
    (hret : ret ≫ vertexBase ω β (levelTuple σ 0) = partPoints.base ω β σ)
    (hsect : levelPoints ω σ 0 ≫ ret = 𝟙 _)
    (hfill : ∀ e : (correspondenceFamily ω β p) _⦋1⦌, e.1 = σ →
      (∀ x, IsCoCartesianEdge p (e.2.1.app (op ⦋1⦌) x)) →
        FillsHornsOverEdge (correspondenceFamily.proj ω β p) e)
    {r₀ : Fin (π.obj ((levelTuple σ 0).obj 0)).card}
    (he : Function.Bijective (Sum.elim (keptPosition ι₁ (levelTuple σ 0))
      fun _ : PUnit.{1} => r₀))
    (h₀ : ∃ g : partPoints ω (constantChain (levelTuple σ 1) 0) ⟶
        (positionRegion ω (levelTuple σ 0) (fun _ : PUnit.{1} => r₀) : SSet.{w}),
      g ≫ (positionRegion ω (levelTuple σ 0) (fun _ : PUnit.{1} => r₀)).ι =
          levelPoints ω σ 1 ≫ ret ∧
        MarkedPair.Descends p ((positionRegion ω (levelTuple σ 0) (fun _ : PUnit.{1} => r₀)).ι ≫
          vertexBase ω β (levelTuple σ 0)) g)
    (hκ₁ : ∀ a, IsEquivalenceOver (operationPoints.base ω₁ β₁ _) (operationPoints.base ω β _)
      (keptPointsAt ι₁ α₁ hω₁ (keptOperationAt ι₁ (levelTuple σ 0) a)))
    (hu₀ : (levelPoints ω σ 1 ≫ ret) ≫ vertexBase ω β (levelTuple σ 0) =
      vertexBase ω β (levelTuple σ 1))
    (hmem : ∀ v, (toFamily ω β p (levelTuple σ 0)).app _ v ∈ P ↔
      (correspondenceFamily.keep ι₁ p α₁ hω₁ hβ₁).app _
          ((toFamily ω β p (levelTuple σ 0)).app _ v) ∈ P₁ ∧
        (toFamily ω β p (levelTuple σ 1)).app _
          ((restriction p (levelPoints ω σ 1 ≫ ret) hu₀).app _ v) ∈ P)
    {f : Edge (X := nerve O) (levelTuple σ 0) (levelTuple σ 1)} (hf : f.edge = σ)
    {T : (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p)
        (levelTuple σ 0) : SSet.{w}) ⟶
      fibre ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p) (levelTuple σ 1)}
    (hT : IsAssociatedFunctor
      ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p) f T)
    {a : (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p)
        (levelTuple σ 0) : SSet.{w}) ⟶
      fibre ((InfinityCat.fullSubcomplex _ P₁).ι ≫ correspondenceFamily.proj ω₁ β₁ p)
        (levelTuple σ 0 ⋙ Φ₁)}
    (ha : a ≫ (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ P₁).ι =
      (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ P).ι ≫
        correspondenceFamily.keep ι₁ p α₁ hω₁ hβ₁) :
    IsEquivalence (lift a T) := by
  obtain ⟨g₀, hg₀, hd₀⟩ := h₀
  have hu₁ : partPoints.keep ι₁ α₁ hω₁ (constantChain (levelTuple σ 0) 0) ≫
      vertexBase ω β (levelTuple σ 0) = vertexBase ω₁ β₁ (levelTuple σ 0 ⋙ Φ₁) :=
    partPoints.keep_base ι₁ α₁ hω₁ hβ₁ _
  have := hp.1
  let G := restriction p (levelPoints ω σ 1 ≫ ret) hu₀
  let K₁ := restriction p (partPoints.keep ι₁ α₁ hω₁ (constantChain (levelTuple σ 0) 0)) hu₁
  have hkeep := toFamily_keep ι₁ p α₁ hω₁ hβ₁ (levelTuple σ 0) (restriction_family (q := p) _ hu₁)
  have hQ : ∀ v, v ∈ {v | (toFamily ω β p (levelTuple σ 0)).app _ v ∈ P} ↔
      K₁.app _ v ∈ {v | (toFamily ω₁ β₁ p (levelTuple σ 0 ⋙ Φ₁)).app _ v ∈ P₁} ∧
        G.app _ v ∈ {v | (toFamily ω β p (levelTuple σ 1)).app _ v ∈ P} := fun v =>
    (hmem v).trans (and_congr_left' (iff_of_eq (congrArg (· ∈ P₁) (vertex_eq_of_comp_eq hkeep v))))
  have hKG : IsEquivalence (lift K₁ G) :=
    isEquivalence_lift_restriction_keep (ι₁ := ι₁) (α₁ := α₁) (hω₁ := hω₁) (hβ₁ := hβ₁)
      (σ₀ := levelTuple σ 0) (r₀ := r₀) hp.1 he hκ₁ hd₀ hg₀ hu₀ hu₁
  have hclosed₁ : ∀ u u' (g : Edge u u'), InfinityCat.IsInvertibleEdge g →
      u' ∈ {v | (toFamily ω₁ β₁ p (levelTuple σ 0 ⋙ Φ₁)).app _ v ∈ P₁} →
      u ∈ {v | (toFamily ω₁ β₁ p (levelTuple σ 0 ⋙ Φ₁)).app _ v ∈ P₁} :=
    hrep₁.mem_of_sectionEdge hp.1 (levelTuple σ 0 ⋙ Φ₁)
  have hclosed₂ : ∀ u u' (g : Edge u u'), InfinityCat.IsInvertibleEdge g →
      u' ∈ {v | (toFamily ω β p (levelTuple σ 1)).app _ v ∈ P} →
      u ∈ {v | (toFamily ω β p (levelTuple σ 1)).app _ v ∈ P} :=
    hrep.mem_of_sectionEdge hp.1 (levelTuple σ 1)
  have hfull := isEquivalence_lift_fullMap hKG hclosed₁ hclosed₂ hQ
  have hcomp := hfull.comp (isEquivalence_tensorHom
    (isEquivalence_toFullFibre hrep₁ (levelTuple σ 0 ⋙ Φ₁) hp)
    (isEquivalence_toFullFibre hrep (levelTuple σ 1) hp))
  have hnat := areNaturallyEquivalent_toFullFibre_transport hret hsect hu₀ hq hfill
    (fun v hv => ((hQ v).1 hv).2) hf hT
  have hcomp' : IsEquivalence (lift (toFullFibre P (levelTuple σ 0) ≫ a)
      (InfinityCat.fullMap G (fun v hv => ((hQ v).1 hv).2) ≫ toFullFibre P (levelTuple σ 1))) := by
    refine (congrArg IsEquivalence ?_).mp hcomp
    exact (lift_map _ _ _ _).trans (congrArg (lift · _)
      (toFullFibre_comp_keep hu₁ ha fun v hv => ((hQ v).1 hv).1).symm)
  refine IsEquivalence.of_comp_left (isEquivalence_toFullFibre hrep (levelTuple σ 0) hp) ?_
  obtain ⟨_, _, -⟩ := id hcomp'
  have hlast := hcomp'.of_areNaturallyEquivalent
    (hnat.lift (toFullFibre P (levelTuple σ 0) ≫ a)).symm
  exact (congrArg IsEquivalence (comp_lift (toFullFibre P (levelTuple σ 0)) a T)).mpr hlast

end Fibre

end LanglandsTheory

end
