import Canon.Lemmas.DerivedGeometry.MappingPrestack.TriplesEnd
import Canon.Lemmas.InfinityCat.Filtered.DiagramPointsColimit
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Pushforward

/-!
# Values of a pushforward at families of initial arrows

Let `z : Z ⟶ K`, let `β : Q ⟶ K` and let `g : β ⟶ θ ≫ z` be a family of arrows such that at every
vertex `b` of `Q` the triple `(g b, θ b)` is initial among those out of `β b`.  Reading sections on
the triples at these initial ones compares the pushforward of a left fibration `p` along `z`,
pulled back along `β`, with `p` pulled back along `θ`: it is a weak equivalence on fibres.  So the
pushforward takes a cocone to a colimit along `β` as soon as `p` does along `θ` (Lurie, *Higher
topos theory*, Lemma 4.3.2.13).

## Main results

* `LanglandsSpectral.isWeakEquivalence_start_endsPushforward`: goodness from the initial values.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.ArrowRetraction SSet.Eventual InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {Q K Z W L T T' : SSet.{u}} {z : Z ⟶ K} {p : W ⟶ Z} {β : Q ⟶ K}
  {g : Q ⟶ (ihom (Δ[1] : SSet.{u})).obj K} {θ : Q ⟶ Z}
  (hg₀ : g ≫ source K = β) (hg₁ : g ≫ target K = θ ≫ z)

/-- The triples given by the family of arrows at a point of `T` over `Q`. -/
def valueTriple (q : T ⟶ Q) (r : T ⟶ K) (hr : q ≫ β = r) : T ⟶ arrowTriples r z :=
  triplesLift r z (𝟙 T) (q ≫ g) (q ≫ θ) (by rw [Category.id_comp, Category.assoc, hg₀, hr])
    (by rw [Category.assoc, hg₁, Category.assoc])

/-- The triples of the family are natural in the point. -/
theorem comp_valueTriple (k : T' ⟶ T) (q : T ⟶ Q) (r : T ⟶ K) (hr : q ≫ β = r) :
    k ≫ valueTriple hg₀ hg₁ q r hr =
      valueTriple hg₀ hg₁ (k ≫ q) (k ≫ r) (by rw [Category.assoc, hr]) ≫
        arrowTriplesMap k rfl z := by
  refine triples_ext ?_ ?_ ?_ <;>
    simp only [valueTriple, arrowTriplesMap, Category.assoc, triplesLift_point, triplesLift_arrow,
      triplesLift_end, triplesLift_point_assoc, Category.id_comp, Category.comp_id]

/-- A point of the pushforward read at the triple of the family. -/
def pushValue (q : T ⟶ Q) (r : T ⟶ K) (hr : q ≫ β = r) (e : Over.mk r ⟶ endsPushforward z p) :
    T ⟶ W :=
  valueTriple hg₀ hg₁ q r hr ≫ endsPushforward.adjunctMap e

/-- The value lies over the end of the family. -/
theorem pushValue_comp (q : T ⟶ Q) (r : T ⟶ K) (hr : q ≫ β = r)
    (e : Over.mk r ⟶ endsPushforward z p) : pushValue hg₀ hg₁ q r hr e ≫ p = q ≫ θ := by
  rw [pushValue, Category.assoc, endsPushforward.adjunctMap_comp]
  exact triplesLift_end _ _ _ _ _ _ _

/-- Values are natural in the point. -/
theorem comp_pushValue (k : T' ⟶ T) (q : T ⟶ Q) (r : T ⟶ K) (hr : q ≫ β = r)
    (e : Over.mk r ⟶ endsPushforward z p) {q' : T' ⟶ Q} (hq : k ≫ q = q') {r' : T' ⟶ K}
    (hr' : q' ≫ β = r') (e' : Over.mk r' ⟶ endsPushforward z p) (he : e'.left = k ≫ e.left) :
    k ≫ pushValue hg₀ hg₁ q r hr e = pushValue hg₀ hg₁ q' r' hr' e' := by
  subst hq
  obtain rfl : r' = k ≫ r := by rw [← hr', Category.assoc, hr]
  let k' : Over.mk (k ≫ r) ⟶ Over.mk r := Over.homMk k rfl
  obtain rfl : e' = k' ≫ e := Over.OverMorphism.ext he
  rw [pushValue, pushValue, endsPushforward.adjunctMap_naturality, ← Category.assoc,
    comp_valueTriple, Category.assoc]
  rfl

/-- Merging is natural in the second factor. -/
theorem whiskerLeft_mergeTriples (q : T ⟶ K) {L L' : SSet.{u}} (a : L' ⟶ L) :
    (arrowTriples q z ◁ a) ≫ mergeTriples q z L = mergeTriples q z L' ≫
      arrowTriplesMap (T ◁ a) (q := fst T L ≫ q) (q' := fst T L' ≫ q)
        (whiskerLeft_fst_assoc _ _ _) z := by
  calc (arrowTriples q z ◁ a) ≫ mergeTriples q z L
      = ((mergeTriples q z L' ≫ splitTriples q z L') ≫ (arrowTriples q z ◁ a)) ≫
          mergeTriples q z L := by rw [mergeTriples_splitTriples, Category.id_comp]
    _ = _ := by
      rw [Category.assoc (mergeTriples q z L') (splitTriples q z L'),
        ← arrowTriplesMap_whiskerLeft_splitTriples, Category.assoc, Category.assoc,
        splitTriples_mergeTriples, Category.comp_id]

/-- On a cylinder over a vertex the triple of the family is the one at the vertex. -/
theorem valueTriple_fst (b : (Δ[0] : SSet.{u}) ⟶ Q) :
    valueTriple hg₀ hg₁ (fst Δ[0] L ≫ b) (fst Δ[0] L ≫ b ≫ β) (Category.assoc _ _ _) ≫
        splitTriples (b ≫ β) z L = valueTriple hg₀ hg₁ b (b ≫ β) rfl ▷ L := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, splitTriples_fst, whiskerRight_fst]
    exact (comp_valueTriple hg₀ hg₁ _ b _ rfl).symm
  · rw [Category.assoc, splitTriples_snd, whiskerRight_snd]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd _ _) (triplesLift_point _ _ _ _ _ _ _)).trans (Category.id_comp _))

/-- A boundary of points over a vertex with a filler of its values has a filler. -/
theorem exists_lift_of_value (hp : leftFibrations p) (b : (Δ[0] : SSet.{u}) ⟶ Q)
    (hc : leftAnodyne (valueTriple hg₀ hg₁ b (b ≫ β) rfl)) {L' : SSet.{u}} (j : L' ⟶ L) [Mono j]
    (eu : Over.mk (fst (Δ[0] : SSet.{u}) L' ≫ b ≫ β) ⟶ endsPushforward z p)
    (v : Δ[0] ⊗ L ⟶ W) (hv : v ≫ p = fst _ _ ≫ b ≫ θ)
    (huv : (Δ[0] ◁ j) ≫ v =
      pushValue hg₀ hg₁ (fst (Δ[0] : SSet.{u}) L' ≫ b) _ (Category.assoc _ _ _) eu) :
    ∃ w : Over.mk (fst (Δ[0] : SSet.{u}) L ≫ b ≫ β) ⟶ endsPushforward z p,
      (Δ[0] ◁ j) ≫ w.left = eu.left ∧
        pushValue hg₀ hg₁ (fst (Δ[0] : SSet.{u}) L ≫ b) _ (Category.assoc _ _ _) w = v := by
  let c := valueTriple hg₀ hg₁ b (b ≫ β) rfl
  have : Mono c := mono_of_mono_fac (show c ≫ triplePoint _ z = 𝟙 _ from
    stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨G, hG, hGv, hGu⟩ := hp.exists_lift_pushoutProduct c j
    (leftAnodyne_pushoutObjObjι' _ hc)
    (mergeTriples (b ≫ β) z L ≫ tripleEnd _ _) v
    (mergeTriples (b ≫ β) z L' ≫ endsPushforward.adjunctMap eu)
    (by
      rw [hv, mergeTriples_end, whiskerRight_fst_assoc]
      exact congrArg (fst _ _ ≫ ·) (triplesLift_end _ _ _ _ _ _ _).symm)
    (by
      rw [Category.assoc, endsPushforward.adjunctMap_comp, ← Category.assoc (_ ◁ j),
        whiskerLeft_mergeTriples, Category.assoc, arrowTriplesMap_end]
      rfl)
    (by
      rw [huv, pushValue, ← valueTriple_fst hg₀ hg₁ b (L := L')]
      simp only [Category.assoc]
      rw [← Category.assoc (splitTriples (b ≫ β) z L'), splitTriples_mergeTriples]
      exact congrArg (_ ≫ ·) (Category.id_comp _).symm)
  let T₀ : Over K := Over.mk (fst (Δ[0] : SSet.{u}) L ≫ b ≫ β)
  have hG' : (splitTriples (b ≫ β) z L ≫ G) ≫ p = tripleEnd T₀.hom z := by
    refine (Category.assoc _ _ _).trans ((congrArg (splitTriples _ _ _ ≫ ·) hG).trans
      ((Category.assoc _ _ _).symm.trans ?_))
    exact (congrArg (· ≫ tripleEnd _ z) (splitTriples_mergeTriples _ _ _)).trans
      (Category.id_comp _)
  refine ⟨endsPushforward.lift T₀ (splitTriples (b ≫ β) z L ≫ G) hG', ?_, ?_⟩
  · let k : Over.mk (fst (Δ[0] : SSet.{u}) L' ≫ b ≫ β) ⟶ T₀ :=
      Over.homMk ((Δ[0] : SSet.{u}) ◁ j) (whiskerLeft_fst_assoc _ _ _)
    refine congrArg CommaMorphism.left
      (show k ≫ endsPushforward.lift T₀ _ hG' = eu from endsPushforward.hom_ext ?_)
    rw [endsPushforward.adjunctMap_naturality, endsPushforward.adjunctMap_lift]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G)
      (arrowTriplesMap_whiskerLeft_splitTriples (b ≫ β) z j)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (splitTriples _ _ _ ≫ ·) hGu).trans
      ((Category.assoc _ _ _).symm.trans ?_))
    exact (congrArg (· ≫ endsPushforward.adjunctMap eu) (splitTriples_mergeTriples _ _ _)).trans
      (Category.id_comp _)
  · rw [pushValue, endsPushforward.adjunctMap_lift]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ G) (valueTriple_fst hg₀ hg₁ b)).trans hGv)

/-- **Pushforwards are computed at initial triples**: a cocone is taken to a colimit when the
values at the triples of the family take it to one. -/
theorem isWeakEquivalence_start_endsPushforward [Quasicategory K] (hp : leftFibrations p)
    (hc : ∀ b : Q _⦋0⦌, leftAnodyne (valueTriple hg₀ hg₁
      (SSet.const (X := (Δ[0] : SSet.{u})) b) (SSet.const b ≫ β) rfl))
    (h : L ⊗ Δ[1] ⟶ Q)
    (hw : HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p (snd (Δ[0] : SSet.{u}) L ▷ Δ[1] ≫ h ≫ θ)) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (endsPushforward z p).hom
      (snd (Δ[0] : SSet.{u}) L ▷ Δ[1] ≫ h ≫ β)) ι₀) := by
  have hl := endsPushforward.leftFibrations_hom (z := z) hp
  refine (isWeakEquivalence_start_comp_iff
    (IsPullback.of_hasPullback (endsPushforward z p).hom β) h).1 ?_
  let e : Over.mk (pullback.snd (endsPushforward z p).hom β ≫ β) ⟶ endsPushforward z p :=
    Over.homMk (pullback.fst _ _) pullback.condition
  let V : pullback (endsPushforward z p).hom β ⟶ pullback p θ :=
    pullback.lift (pushValue hg₀ hg₁ (pullback.snd _ _) _ rfl e)
      (pullback.snd _ _) (pushValue_comp _ _ _ _ _ _)
  refine isWeakEquivalence_start_of_fibrewise
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback (endsPushforward z p).hom β) hl)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback p θ) hp) V (pullback.lift_snd _ _ _) (fun b => ?_)
    ((isWeakEquivalence_start_comp_iff (IsPullback.of_hasPullback p θ) h).2 hw)
  refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms ?_
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {u v} sq => ?_⟩
  let bm : (Δ[0] : SSet.{u}) ⟶ Q := SSet.const b
  let u₁ := u ≫ pullback.fst _ _
  let v₁ := v ≫ pullback.fst _ _
  have hu₁ : u₁ ≫ pullback.snd (endsPushforward z p).hom β = SSet.const b := by
    simp only [u₁, Category.assoc, pullback.condition, comp_const]
  have hv₁ : v₁ ≫ pullback.snd p θ = SSet.const b := by
    simp only [v₁, Category.assoc, pullback.condition, comp_const]
  have hj : u₁ ≫ V = ∂Δ[m].ι ≫ v₁ := by
    simp only [u₁, v₁, ← Category.assoc, ← sq.w]
    rw [Category.assoc, Category.assoc]
    exact congrArg (u ≫ ·) (pullbackFibreMap_fst V (pullback.lift_snd _ _ _) _).symm
  have hbm : ∀ {Y : SSet.{u}}, fst (Δ[0] : SSet.{u}) Y ≫ bm = SSet.const b := fun {Y} =>
    comp_const _ _
  let eu : Over.mk (fst (Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u}) ≫ bm ≫ β) ⟶ endsPushforward z p :=
    Over.homMk (snd _ _ ≫ u₁ ≫ pullback.fst _ _) (by
      simp only [Category.assoc, pullback.condition, reassoc_of% hu₁]
      change snd _ _ ≫ SSet.const b ≫ β = fst _ _ ≫ bm ≫ β
      rw [← Category.assoc, comp_const, ← Category.assoc, hbm])
  obtain ⟨w, hwu, hwv⟩ := exists_lift_of_value hg₀ hg₁ hp bm (hc b) ∂Δ[m].ι eu
    (snd _ _ ≫ v₁ ≫ pullback.fst p θ)
    (by
      simp only [Category.assoc, pullback.condition, reassoc_of% hv₁]
      rw [← Category.assoc, comp_const, ← Category.assoc, hbm])
    (by
      rw [whiskerLeft_snd_assoc, ← reassoc_of% hj, pullback.lift_fst,
        ← Category.assoc (snd (Δ[0] : SSet.{u}) _)]
      refine comp_pushValue hg₀ hg₁ _ _ _ _ _ ?_ (Category.assoc _ _ _) eu
        (Category.assoc _ _ _).symm
      rw [Category.assoc, hu₁, comp_const, hbm])
  let ins : (Δ[m] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[m] := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  let wB : (Δ[0] : SSet.{u}) ⊗ Δ[m] ⟶ pullback (endsPushforward z p).hom β :=
    pullback.lift w.left (fst _ _ ≫ bm) ((Over.w w).trans (Category.assoc _ _ _).symm)
  refine ⟨⟨pullback.lift (ins ≫ wB) (stdSimplex.isTerminalObj₀.from _) (by
    rw [Category.assoc, pullback.lift_snd, hbm, comp_const, comp_const]), ?_, ?_⟩⟩
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst]
    refine pullback.hom_ext ?_ ?_
    · have e₁ : ∂Δ[m].ι ≫ ins = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
          ((Δ[0] : SSet.{u}) ◁ ∂Δ[m].ι) := CartesianMonoidalCategory.hom_ext _ _
        (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [ins])
      simp only [Category.assoc, wB, pullback.lift_fst, reassoc_of% e₁, hwu]
      simp [eu, u₁]
    · simp only [Category.assoc, wB, pullback.lift_snd, hbm, comp_const]
      exact ((Category.assoc _ _ _).symm.trans hu₁).symm
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullbackFibreMap_fst, pullback.lift_fst_assoc]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.assoc,
        comp_pushValue hg₀ hg₁ wB _ _ _ e (pullback.lift_snd _ _ _) (Category.assoc _ _ _) w
          (pullback.lift_fst _ _ _).symm, hwv]
      simp [ins, v₁]
    · simp only [Category.assoc, V, wB, pullback.lift_snd, hbm, comp_const]
      exact ((Category.assoc _ _ _).symm.trans hv₁).symm

end LanglandsSpectral
