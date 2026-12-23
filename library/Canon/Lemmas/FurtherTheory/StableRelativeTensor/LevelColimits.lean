import Canon.Lemmas.FurtherTheory.StableRelativeTensor.LevelComponents
import Canon.Lemmas.InfinityCat.CoCartesianFibreProduct
import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows

/-!
# Colimits in each variable over every level of the bar construction

Over `[n]` the two-sided bar construction `M ×_A N` is made of an entry of `M`, `n` scalars and an
entry of `N`.  A functor out of it preserves colimits separately in each variable over `[n]` if
it sends every diagram that varies in one entry only, and there by a colimit-preserving functor,
to a colimit-preserving functor.  For a functor that inverts the coCartesian edges this follows
from the case of `[0]` as soon as the left action preserves colimits in each variable: by the
coCartesian edge at the first vertex its value at a family is its value at the pair of the entry
of `M` and the entry of `N` acted on by all scalars.

See more: Lurie, *Higher Algebra*, Lemma 4.8.4.3.

## Main definitions and results

* `FurtherTheory.StableRelativeTensor.PreservesColimitsAtLevel`
* `FurtherTheory.StableRelativeTensor.preservesColimitsAtLevel`
* `FurtherTheory.StableRelativeTensor.isBalancedCocontinuous_iff_forall_level`: balanced functors
  are those with the two properties of the lemma, the second over every `[n]`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace FurtherTheory.StableRelativeTensor

open InfinityCat

variable {A M N : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (l : N ⟶ A)

/-- The second projection of the bar construction lies over `N(Δᵒᵖ)`. -/
theorem snd_comp_eq_barToBase : pullback.snd r l ≫ l ≫ p = barToBase p r l := by
  rw [barToBase, ← Category.assoc, ← Category.assoc, pullback.condition]

/-- The entry of `M` of a family over `[n]`, as an object over `[n]`. -/
noncomputable abbrev rightPart (n : ℕ) :
    (fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶
      fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) :=
  fibreMap (pullback.fst r l) rfl _

/-- The entry of `N` of a family over `[n]`, as an object over `[n]`. -/
noncomputable abbrev leftPart (n : ℕ) :
    (fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶
      fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) :=
  fibreMap (pullback.snd r l) (snd_comp_eq_barToBase p r l) _

/-- The scalars of a family over `[n]`. -/
noncomputable abbrev middlePart (n : ℕ) :
    (fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶
      fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) :=
  fibreMap (pullback.fst r l ≫ r) (Category.assoc _ _ _) _

/-- The scalars of a family are those of its entry in `N`. -/
theorem leftPart_scalarsMap (n : ℕ) :
    leftPart p r l n ≫ scalarsMap p l n = middlePart p r l n := by
  refine (cancel_mono (fibre p _).ι).1 ?_
  simp only [fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  exact congrArg ((fibre (barToBase p r l) _).ι ≫ ·) pullback.condition.symm

/-- A functor out of the bar construction *preserves colimits separately in each variable over
`[n]`* if, for every diagram of families over `[n]` whose entry in `M` (at the first vertex),
scalars (at the cells) and entry in `N` (at the last vertex) are all essentially constant but
one, which is a colimit-preserving functor, its composite with the functor preserves colimits. -/
def PreservesColimitsAtLevel (n : ℕ) {E : SSet.{u}} (G : pullback r l ⟶ E) : Prop :=
  ∀ (K : SSet.{u}) (j : K ⟶ fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
    (R : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r)
    (c : Fin n → ((fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p))
    (L : (fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p l),
    IsAssociatedFunctor (r ≫ p) (vertexEdge n 0) R →
    (∀ i, IsAssociatedFunctor p (cellEdgeAt n i) (c i)) →
    IsAssociatedFunctor (l ≫ p) (vertexEdge n (Fin.last n)) L →
    (SSet.PreservesSmallColimits.{w} (j ≫ rightPart p r l n ≫ R) ∧
        (∀ i, IsEssentiallyConstant (j ≫ middlePart p r l n ≫ c i)) ∧
          IsEssentiallyConstant (j ≫ leftPart p r l n ≫ L) ∨
      IsEssentiallyConstant (j ≫ rightPart p r l n ≫ R) ∧
        ((∃ i, SSet.PreservesSmallColimits.{w} (j ≫ middlePart p r l n ≫ c i) ∧
            (∀ k, k ≠ i → IsEssentiallyConstant (j ≫ middlePart p r l n ≫ c k)) ∧
              IsEssentiallyConstant (j ≫ leftPart p r l n ≫ L)) ∨
          (∀ i, IsEssentiallyConstant (j ≫ middlePart p r l n ≫ c i)) ∧
            SSet.PreservesSmallColimits.{w} (j ≫ leftPart p r l n ≫ L))) →
    SSet.PreservesSmallColimits.{w}
      (j ≫ (fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌)).ι ≫ G)

variable {p r l}

/-- **Over every `[n]`.**  A balanced functor preserves colimits separately in each variable over
every `[n]` when the bar construction is a coCartesian fibration whose projections preserve
coCartesian edges and the left action preserves colimits in each variable. -/
theorem preservesColimitsAtLevel (hp : IsCoCartesianFibration p)
    (hr : IsCoCartesianFibration (r ≫ p)) (hl : IsCoCartesianFibration (l ≫ p))
    (hlc : ∀ e : N _⦋1⦌, IsCoCartesianEdge (l ≫ p) e → IsCoCartesianEdge p (l.app _ e))
    (hbar : IsCoCartesianFibration (barToBase p r l))
    (hproj : ∀ e, IsCoCartesianEdge (barToBase p r l) e →
      IsCoCartesianEdge (r ≫ p) ((pullback.fst r l).app _ e) ∧
        IsCoCartesianEdge (l ≫ p) ((pullback.snd r l).app _ e))
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p l : SSet.{u}) ⟶
      (tensoredUnderlying p l : SSet.{u})}
    (hT : IsActionFunctor p l T) (hTc : PreservesColimitsInEachVariable.{w} T)
    {E : SSet.{u}} [Quasicategory E] {G : pullback r l ⟶ E}
    (hG : IsBalancedCocontinuous.{w} p r l G) (n : ℕ) :
    PreservesColimitsAtLevel.{w} p r l n G := by
  intro K j R c L hR hc hL h
  obtain ⟨hinv, H, hH, hGH⟩ := hG
  have := hr.1
  have := hl.1
  obtain ⟨D, hD⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hbar
    (vertexEdge.{u} n 0)
  obtain ⟨D', hD'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hl
    (vertexEdge.{u} n 0)
  obtain ⟨h₀, hh, hh₀, hh₁⟩ := hD
  have e₀ : AreNaturallyEquivalent
      ((fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌)).ι ≫ G)
      (D ≫ (fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)).ι ≫ G) := by
    refine ⟨h₀ ≫ G, by rw [← Category.assoc, hh₀], by rw [← Category.assoc, hh₁, Category.assoc],
      fun k => ?_⟩
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hinv _ (hh.2 k)
  have hD : IsAssociatedFunctor (barToBase p r l) (vertexEdge n 0) D := ⟨h₀, hh, hh₀, hh₁⟩
  have eM := IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hr (pullback.fst r l) rfl
    (fun e he => (hproj e he).1) hD hR
  have eN := IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hl (pullback.snd r l)
    (snd_comp_eq_barToBase p r l) (fun e he => (hproj e he).2) hD hD'
  have hqr : Quasicategory (tensoredUnderlying p r : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (r ≫ p) _
  have hql : Quasicategory (tensoredUnderlying p l : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (l ≫ p) _
  have e₁ : AreNaturallyEquivalent (D ≫ barEnds p r l)
      (lift (rightPart p r l n ≫ R) (leftPart p r l n ≫ D')) := by
    rw [barEnds]
    refine (congrArg (fun φ => AreNaturallyEquivalent φ _) (comp_lift _ _ _)).mpr ?_
    exact InfinityCat.Operators.areNaturallyEquivalent_lift
      (@AreNaturallyEquivalent.symm _ _ hqr _ _ eM) (@AreNaturallyEquivalent.symm _ _ hql _ _ eN)
  have e₂ := ((e₀.trans (hGH.comp_left D)).trans
    ((congrArg (fun φ => AreNaturallyEquivalent φ _) (Category.assoc _ _ _)).mp
      (e₁.comp_right H))).comp_left j
  rw [FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent e₂]
  refine (congrArg SSet.PreservesSmallColimits.{w}
    ((Category.assoc _ _ _).symm.trans (congrArg (fun φ => φ ≫ H) (comp_lift _ _ _)))).mpr ?_
  have hA : ∀ i, (j ≫ leftPart p r l n) ≫ scalarsMap p l n ≫ c i =
      j ≫ middlePart p r l n ≫ c i := fun i => by
    rw [← leftPart_scalarsMap]
    exact (Category.assoc _ _ _).trans (congrArg (j ≫ ·) (Category.assoc _ _ _).symm)
  obtain ⟨hM, ha, hN⟩ | ⟨hM, h⟩ := h
  · refine preservesSmallColimits_lift_comp_left hH hM ?_
    rw [← Category.assoc]
    exact isEssentiallyConstant_firstVertex hp hl hlc hT n (j ≫ leftPart p r l n) hD' hc hL
      (fun i => (hA i).symm ▸ ha i) (by rw [Category.assoc]; exact hN)
  · refine preservesSmallColimits_lift_comp_right hH hM ?_
    rw [← Category.assoc]
    refine preservesSmallColimits_firstVertex hp hl hlc hT hTc n (j ≫ leftPart p r l n) hD' hc hL ?_
    simpa only [hA, Category.assoc] using h

/-- A coCartesian edge of the bar construction of two tensored infinity-categories, that on the
right an isofibration, has coCartesian components, and the bar construction is a coCartesian
fibration. -/
theorem isCoCartesianFibration_and_components (hp : IsCoCartesianFibration p)
    (hr : IsCoCartesianFibration (r ≫ p)) (hl : IsCoCartesianFibration (l ≫ p))
    (hrc : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hlc : ∀ e, IsCoCartesianEdge (l ≫ p) e → IsCoCartesianEdge p (l.app _ e))
    (hiso : InfinityCat.IsIsofibration l) :
    IsCoCartesianFibration (barToBase p r l) ∧
      ∀ e, IsCoCartesianEdge (barToBase p r l) e →
        IsCoCartesianEdge (r ≫ p) ((pullback.fst r l).app _ e) ∧
          IsCoCartesianEdge (l ≫ p) ((pullback.snd r l).app _ e) := by
  have := InfinityCat.quasicategory_nDelta_one.{u}
  have := hp.1
  have := hr.1
  have := hl.1
  have : InnerFibration l := hiso.2.2.1
  let sq := (IsPullback.of_hasPullback r l).flip
  have hs := fun s => InfinityCat.isIsofibration_fibreMap (p := p) (r := l) hiso s
  have hbar : IsCoCartesianFibration (barToBase p r l) :=
    isCoCartesianFibration_fibreProduct sq rfl rfl hr hl hp hrc hlc hs
  refine ⟨hbar, fun e he => ?_⟩
  have := hbar.1
  have : Quasicategory M := quasicategory_of_innerFibration (r ≫ p)
  have : Quasicategory N := quasicategory_of_innerFibration (l ≫ p)
  have : Quasicategory (pullback r l) := quasicategory_of_innerFibration (barToBase p r l)
  obtain ⟨d, hd₁, hda, hY, hX⟩ := exists_isCoCartesianEdge_fibreProduct sq rfl rfl hr hl hp hrc hlc
    hs _ ((barToBase p r l).app _ e) (δ_naturality_apply (barToBase p r l) 1 e).symm
  have hd := isCoCartesianEdge_fibreProduct sq rfl hp.1 hlc hY hX
  obtain ⟨-, s, -, hcs, hsi⟩ := IsCoCartesianEdge.exists_comparison (p := barToBase p r l)
    (e := Edge.mk d hd₁ rfl) hd (e₁ := Edge.mk' e) he hda
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hcs
  have hs' := (SSet.isInvertibleEdge_iff_isIso_homMk s).2 hsi
  refine ⟨?_, ?_⟩
  · rw [show (pullback.fst r l).app _ e = M.δ 1 (c.map (pullback.fst r l)).simplex from
      (c.map (pullback.fst r l)).d₁.symm]
    refine IsCoCartesianEdge.long_of_triangle hr.1 _ ?_ ?_
    · rw [(c.map (pullback.fst r l)).d₂]
      exact hX
    · rw [(c.map (pullback.fst r l)).d₀]
      exact isCoCartesianEdge_of_isInvertibleEdge hr.1 _
        (LocalizationExistence.isInvertibleEdge_app (pullback.fst r l) hs')
  · rw [show (pullback.snd r l).app _ e = N.δ 1 (c.map (pullback.snd r l)).simplex from
      (c.map (pullback.snd r l)).d₁.symm]
    refine IsCoCartesianEdge.long_of_triangle hl.1 _ ?_ ?_
    · rw [(c.map (pullback.snd r l)).d₂]
      exact hY
    · rw [(c.map (pullback.snd r l)).d₀]
      exact isCoCartesianEdge_of_isInvertibleEdge hl.1 _
        (LocalizationExistence.isInvertibleEdge_app (pullback.snd r l) hs')

/-- A functor associated to the inclusion of the only vertex of `[0]` is naturally equivalent to
the identity. -/
theorem areNaturallyEquivalent_id_of_vertexEdge_zero {X : SSet.{u}} {π : X ⟶ NDelta.{u} 1}
    (hπ : IsCoCartesianFibration π)
    {F : (fibre π (NDelta.pt fun _ : Fin 1 => ⦋0⦌) : SSet.{u}) ⟶
      fibre π (NDelta.pt fun _ : Fin 1 => ⦋0⦌)}
    (hF : IsAssociatedFunctor π (vertexEdge 0 0) F) : AreNaturallyEquivalent F (𝟙 _) := by
  refine IsAssociatedFunctor.areNaturallyEquivalent hπ ?_ hF (isAssociatedFunctor_id hπ _)
  refine (congrArg (fun e => (NDelta.edgeOf.{u} e).edge) (?_ : _ = 𝟙 ⦋0⦌)).trans
    (congrArg Edge.edge (nerve.edgeMk_id _))
  ext x : 3
  fin_cases x
  rfl

/-- Colimits in each variable over `[0]` alone give a functor of the two underlying
infinity-categories, where the ends over `[0]` form an equivalence, as in the source. -/
theorem exists_underlying_of_level_zero (hr : IsCoCartesianFibration (r ≫ p))
    (hl : IsCoCartesianFibration (l ≫ p)) (hends : IsEquivalence (barEnds p r l)) {E : SSet.{u}}
    {G : pullback r l ⟶ E} (h : PreservesColimitsAtLevel.{w} p r l 0 G) :
    ∃ H : (tensoredUnderlying p r : SSet.{u}) ⊗ (tensoredUnderlying p l : SSet.{u}) ⟶ E,
      PreservesColimitsInEachVariable.{w} H ∧ AreNaturallyEquivalent
        ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ G) (barEnds p r l ≫ H) := by
  obtain ⟨hq, hq', I, hI₁, hI₂⟩ := hends
  have := hr.1
  have := hl.1
  have hqr : Quasicategory (tensoredUnderlying p r : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (r ≫ p) _
  have hql : Quasicategory (tensoredUnderlying p l : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (l ≫ p) _
  obtain ⟨R, hR⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hr (vertexEdge.{u} 0 0)
  obtain ⟨L, hL⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hl
    (vertexEdge.{u} 0 (Fin.last 0))
  let c : Fin 0 → ((fibre p (NDelta.pt fun _ : Fin 1 => ⦋0⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p) :=
    fun i => i.elim0
  refine ⟨I ≫ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ G, ?_, ?_⟩
  · have hfst : AreNaturallyEquivalent (rightPart p r l 0 ≫ R) (barEnds p r l ≫ fst _ _) :=
      (congrArg (AreNaturallyEquivalent (rightPart p r l 0 ≫ R))
        ((Category.comp_id _).trans (lift_fst _ _).symm)).mp
        ((areNaturallyEquivalent_id_of_vertexEdge_zero hr hR).comp_left _)
    have hsnd : AreNaturallyEquivalent (leftPart p r l 0 ≫ L) (barEnds p r l ≫ snd _ _) :=
      (congrArg (AreNaturallyEquivalent (leftPart p r l 0 ≫ L))
        ((Category.comp_id _).trans (lift_snd _ _).symm)).mp
        ((areNaturallyEquivalent_id_of_vertexEdge_zero hl hL).comp_left _)
    have key : ∀ {K : SSet.{u}} (a : K ⟶ (tensoredUnderlying p r : SSet.{u}))
        (b : K ⟶ (tensoredUnderlying p l : SSet.{u})),
        AreNaturallyEquivalent ((lift a b ≫ I) ≫ rightPart p r l 0 ≫ R) a ∧
          AreNaturallyEquivalent ((lift a b ≫ I) ≫ leftPart p r l 0 ≫ L) b := fun {K} a b => by
      constructor
      · refine (hfst.comp_left _).trans ?_
        have := (hI₂.comp_left (lift a b)).comp_right (fst _ _)
        simpa only [Category.assoc, Category.id_comp, Category.comp_id, lift_fst] using this
      · refine (hsnd.comp_left _).trans ?_
        have := (hI₂.comp_left (lift a b)).comp_right (snd _ _)
        simpa only [Category.assoc, Category.id_comp, Category.comp_id, lift_snd] using this
    refine ⟨fun y => ?_, fun x => ?_⟩ <;> simp only [← Category.assoc] <;> rw [Category.assoc]
    · refine h _ _ R c L hR (fun i => i.elim0) hL (Or.inl ⟨?_, fun i => i.elim0, ?_⟩)
      · exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
          (key _ _).1).2 (PresentableObj.preservesSmallColimits_id _)
      · exact IsEssentiallyConstant.congr (key _ _).2 (isEssentiallyConstant_const y)
    · refine h _ _ R c L hR (fun i => i.elim0) hL
        (Or.inr ⟨?_, Or.inr ⟨fun i => i.elim0, ?_⟩⟩)
      · exact IsEssentiallyConstant.congr (key _ _).1 (isEssentiallyConstant_const x)
      · exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
          (key _ _).2).2 (PresentableObj.preservesSmallColimits_id _)
  · have := hI₁.comp_right ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ G)
    simpa only [Category.assoc, Category.id_comp] using this

/-- **Balanced functors are those of Lurie's lemma.**  In the source's setting, two tensored
infinity-categories over a monoidal one with a left action that preserves colimits in each
variable, a functor is balanced and cocontinuous in each variable exactly when it inverts the
coCartesian edges and preserves colimits separately in each variable over every `[n]`. -/
theorem isBalancedCocontinuous_iff_forall_level (hp : IsCoCartesianFibration p)
    (hr : IsCoCartesianFibration (r ≫ p)) (hl : IsCoCartesianFibration (l ≫ p))
    (hrc : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hlc : ∀ e, IsCoCartesianEdge (l ≫ p) e → IsCoCartesianEdge p (l.app _ e))
    (hiso : InfinityCat.IsIsofibration l) (hends : IsEquivalence (barEnds p r l))
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p l : SSet.{u}) ⟶
      (tensoredUnderlying p l : SSet.{u})}
    (hT : IsActionFunctor p l T) (hTc : PreservesColimitsInEachVariable.{w} T)
    {E : SSet.{u}} [Quasicategory E] (G : pullback r l ⟶ E) :
    IsBalancedCocontinuous.{w} p r l G ↔
      (∀ e : (pullback r l) _⦋1⦌, IsCoCartesianEdge (barToBase p r l) e →
          IsInvertibleEdge (Edge.mk' (G.app _ e))) ∧
        ∀ n, PreservesColimitsAtLevel.{w} p r l n G := by
  obtain ⟨hbar, hproj⟩ := isCoCartesianFibration_and_components hp hr hl hrc hlc hiso
  exact ⟨fun hG => ⟨hG.1, preservesColimitsAtLevel hp hr hl hlc hbar hproj hT hTc hG⟩,
    fun h => ⟨h.1, exists_underlying_of_level_zero hr hl hends (h.2 0)⟩⟩

end FurtherTheory.StableRelativeTensor
