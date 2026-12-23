import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.Monoidal
import Canon.Lemmas.ComplementaryLemmas.TensorFunctor.FibreProduct
import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Point
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.BaseIso
import Canon.Lemmas.InfinityCat.LMInert
import Canon.Lemmas.InfinityCat.LinearFunctors.Gamma

/-!
# Left-tensored ∞-categories over the operad of left modules

`LM^⊗` is an ∞-operad, over which a left-tensored ∞-category is monoidal.  So its fibre over an
object of `LM^⊗` is the product of the fibres over the points of the object.

## Main results

* `InfinityCat.LeftModuleApproximation.isInfinityOperad`, `.isOMonoidal`.
* `InfinityCat.LeftModuleApproximation.exists_isEquivalence_pi_lift`, `.isEquivalence_pi_lift`: the
  Segal condition.
-/

universe u

open CategoryTheory Simplicial SSet Opposite
open ComplementaryLemmas.OperatorNerve

attribute [local instance] uliftCategory

noncomputable section

namespace InfinityCat.LeftModuleApproximation

/-- The functor from `LM^⊗` to maps with linearly ordered fibres. -/
abbrev orders : ULift.{u} LM ⥤ Assoc := ULift.downFunctor ⋙ LM.toAss

/-- A map over an inert map of finite pointed sets is coCartesian. -/
theorem isCocartesianOver_of_inert {x y : ULift.{u} LM} (f : x ⟶ y)
    (hf : FinPointed.inert ((orders ⋙ Ass.toFinPointed).map f)) :
    IsCocartesianOver (orders ⋙ Ass.toFinPointed) f := fun _ g w hw =>
  LM.isCoCartesian_of_inert (ULift.downFunctor.map f) hf (ULift.downFunctor.map g) w hw

/-- The map from an object of `LM^⊗` to one of its points. -/
def component (x : ULift.{u} LM) (i : Fin x.down.n) :
    x ⟶ ULift.up (LM.ofColor (x.down.col i)) :=
  show x.down ⟶ LM.ofColor (x.down.col i) from
    ⟨assocProj _ i, fun _ => LM.IsColoring.singleton x.down.col i⟩

/-- An object of `LM^⊗` is the product of its points over maps with linearly ordered fibres. -/
theorem isProductOver_component (x : ULift.{u} LM) : IsProductOver orders (component x) := by
  intro z α g hg
  let g' (i) : z.down ⟶ LM.ofColor (x.down.col i) := g i
  have h (i) : Ass.Hom.fibre α i = (g' i).toAss.fibre (0 : Fin 1) :=
    (List.flatMap_singleton (Ass.Hom.fibre α) i).symm.trans
      (congrArg (fun k : Ass.Hom _ 1 => k.fibre 0) (hg i))
  exact ⟨show z.down ⟶ x.down from ⟨α, fun i => h i ▸ (g' i).coloring (0 : Fin 1)⟩,
    ⟨rfl, fun i => LM.Hom.ext (hg i)⟩, fun k hk => LM.Hom.ext hk.1⟩

/-- Inert maps of finite pointed sets lift to `LM^⊗`. -/
theorem exists_lift_of_inert (x : ULift.{u} LM) {b : FinPointed}
    (α : (orders ⋙ Ass.toFinPointed).obj x ⟶ b) (hα : FinPointed.inert α) :
    ∃ (y : ULift.{u} LM) (hy : (orders ⋙ Ass.toFinPointed).obj y = b) (f : x ⟶ y),
      (orders ⋙ Ass.toFinPointed).map f = α ≫ eqToHom hy.symm := by
  have h (j : Fin b) : ∃ i : Fin x.down.n, ∀ i', α.hom.toFun (some i') = some j ↔ i' = i := by
    obtain ⟨i, hi, hu⟩ := hα j
    cases i with
    | none => exact absurd (α.hom.map_point.symm.trans hi) (by simp)
    | some i => exact ⟨i, fun i' => ⟨fun h => Option.some_injective _ (hu _ h), fun h => h ▸ hi⟩⟩
  choose s hs using h
  exact ⟨ULift.up ⟨b, fun j => x.down.col (s j)⟩, rfl, show x.down ⟶ ⟨b, _⟩ from
    ⟨⟨α, fun j => [s j], fun _ => List.nodup_singleton _, fun i j =>
      List.mem_singleton.trans (hs j i).symm⟩, fun j => LM.IsColoring.singleton x.down.col (s j)⟩,
    (Category.comp_id _).symm⟩

/-- An object of `LM^⊗` with one point is given by the colour of this point. -/
theorem exists_eq_ofColor {x : LM} (h : x.n = 1) : ∃ c, x = LM.ofColor c := by
  obtain ⟨n, c⟩ := x
  obtain rfl : n = 1 := h
  exact ⟨c 0, congrArg (LM.mk 1) (funext fun i => congrArg c (Subsingleton.elim i 0))⟩

/-- **`LM^⊗` is an ∞-operad.** -/
theorem isInfinityOperad : SSet.IsInfinityOperad (projection (orders.{u} ⋙ Ass.toFinPointed)) := by
  have hc (x : ULift.{u} LM) (i) : IsCocartesianOver (orders ⋙ Ass.toFinPointed) (component x i) :=
    isCocartesianOver_of_inert _ (FinPointed.inert_proj x.down.n i)
  refine isInfinityOperad_projection (fun x b α hα => ?_) (fun x => ⟨_, fun _ => rfl, component x,
    (isProductOver_component x).over_comp (isProductOver_assocProj _),
      fun i => ⟨hc x i, (Category.comp_id _).symm⟩⟩) fun n y hy => ?_
  · obtain ⟨y, rfl, f, hf⟩ := exists_lift_of_inert x α hα
    refine ⟨y, rfl, f, hf, isCocartesianOver_of_inert f ?_⟩
    rw [hf]
    exact (Category.comp_id α).symm ▸ hα
  · choose c hc' using fun i => exists_eq_ofColor (x := (y i).down) (hy i)
    obtain rfl : y = fun i => ULift.up (LM.ofColor (c i)) := funext fun i => ULift.ext _ _ (hc' i)
    let x : ULift.{u} LM := ULift.up ⟨n, c⟩
    exact ⟨x, rfl, component x, fun i =>
      ⟨hc x i, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩⟩

/-- Every edge over an inert map is inert. -/
theorem isInertOver_of_inert {e : (nerve (ULift.{u} LM)) _⦋1⦌}
    (he : FinPointed.inert ((projection (orders ⋙ Ass.toFinPointed)).app _ e).down.hom) :
    IsInertOver (projection (orders ⋙ Ass.toFinPointed)) e := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact ⟨he, (isCocartesianEdge_projection_iff _ f).2 (isCocartesianOver_of_inert f he)⟩

variable {N : SSet.{u}} {p : N ⟶ lmNerve.{u}} (hp : SSet.IsLeftTensored p)

include hp

/-- A left-tensored ∞-category is monoidal over `LM^⊗`. -/
theorem isOMonoidal :
    IsOMonoidal (projection (orders.{u} ⋙ Ass.toFinPointed)) (p ≫ lmNerveIso.hom) where
  operad := isInfinityOperad
  cocartesian := (ComplementaryLemmas.isCocartesianFibration_iff _).2
    (BaseIso.isCoCartesianFibration p lmNerveIso
      ((ComplementaryLemmas.isCocartesianFibration_iff p).1 hp.1))
  totalOperad := hp.2.1
  inert e he := isInertOver_of_inert (hp.2.2 e he).1

omit hp in
/-- The map of finite pointed sets of a map that selects a point. -/
theorem toFinPointed_eq_proj {n : ℕ} {f : Ass.Hom n 1} {i : Fin n} (h : f.fibre 0 = [i]) :
    f.toFinPointed = FinPointed.proj n i := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun k => ?_))
  cases k with
  | none => exact f.toFinPointed.hom.map_point.trans (FinPointed.proj n i).hom.map_point.symm
  | some k =>
    refine Option.ext fun j => ?_
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (f.mem_fibre k 0).symm.trans (h ▸ (assocProj n i).mem_fibre k 0)

/-- **The Segal condition**: the fibre over an object of `LM^⊗` is the product of the fibres over
its points. -/
theorem exists_isEquivalence_pi_lift {y : ULift.{u} LM} {z : Fin y.down.n → ULift.{u} LM}
    (a : ∀ i, y ⟶ z i) (hz : ∀ i, (z i).down.n = 1)
    (ha : ∀ i j, (ULift.downFunctor.map (a i)).toAss.fibre j = [i]) :
    ∃ F : ∀ i, (fibre (p ≫ lmNerveIso.hom) (nerveEquiv.symm y) : SSet.{u}) ⟶
        fibre (p ≫ lmNerveIso.hom) (nerveEquiv.symm (z i)),
      (∀ i, IsAssociatedFunctor (p ≫ lmNerveIso.hom) (nerve.edgeMk (a i)) (F i)) ∧
        IsEquivalence (Limits.Pi.lift F) := by
  choose c hc using fun i => exists_eq_ofColor (hz i)
  obtain rfl : z = fun i => ULift.up (LM.ofColor (c i)) := funext fun i => ULift.ext _ _ (hc i)
  have hρ (i) : (projection (orders ⋙ Ass.toFinPointed)).app (op ⦋1⦌) (ComposableArrows.mk₁ (a i)) =
      finStarEdge (FinPointed.proj y.down.n i) := by
    rw [projection_app_mk₁]
    exact congrArg (fun f => ULift.up (ComposableArrows.mk₁ f))
      (toFinPointed_eq_proj (ha i (0 : Fin 1)))
  exact ComplementaryLemmas.TensorFunctor.exists_isEquivalence_pi_lift (isOMonoidal hp)
    (ρ := fun i => ComposableArrows.mk₁ (a i)) ((projection_app_mk₀_eq_iff _).2 rfl) fun i =>
      ⟨isInertOver_of_inert (by rw [hρ]; exact FinPointed.inert_proj _ i), δ_one_mk₁ _,
        δ_zero_mk₁ _, hρ i⟩

/-- The Segal condition, for any functors associated to the maps to the points. -/
theorem isEquivalence_pi_lift {ι : Type} {y : ULift.{u} LM} (e : ι ≃ Fin y.down.n)
    {z : ι → ULift.{u} LM} (a : ∀ i, y ⟶ z i) (hz : ∀ i, (z i).down.n = 1)
    (ha : ∀ i j, (ULift.downFunctor.map (a i)).toAss.fibre j = [e i])
    {F : ∀ i, (fibre (p ≫ lmNerveIso.hom) (nerveEquiv.symm y) : SSet.{u}) ⟶
      fibre (p ≫ lmNerveIso.hom) (nerveEquiv.symm (z i))}
    (hF : ∀ i, IsAssociatedFunctor (p ≫ lmNerveIso.hom) (nerve.edgeMk (a i)) (F i)) :
    IsEquivalence (Limits.Pi.lift F) := by
  obtain ⟨F', hF', hE⟩ := exists_isEquivalence_pi_lift hp (fun i => a (e.symm i)) (fun _ => hz _)
    fun i j => (ha _ j).trans (by rw [e.apply_symm_apply])
  let r := Limits.Pi.reindex e.symm fun i =>
    (fibre (p ≫ lmNerveIso.hom) (nerveEquiv.symm (z i)) : SSet.{u})
  have key : (Limits.Pi.lift fun i => F (e.symm i)) ≫ r.hom = Limits.Pi.lift F := by
    rw [← Iso.eq_comp_inv]
    refine Limits.Pi.hom_ext _ _ fun i => (Limits.Pi.lift_π _ i).trans ?_
    rw [Category.assoc]
    exact (Limits.Pi.lift_π F (e.symm i)).symm.trans
      (congrArg (Limits.Pi.lift F ≫ ·) (Limits.Pi.reindex_inv_π e.symm _ i).symm)
  have h := (hE.of_areNaturallyEquivalent (AreNaturallyEquivalent.pi_lift fun i =>
    (hF' i).areNaturallyEquivalent (ComplementaryLemmas.TensorFunctor.isCoCartesianFibration
      (isOMonoidal hp)) rfl (hF (e.symm i)))).iso_comp_iso (Iso.refl _) r
  rwa [Iso.refl_hom, Category.id_comp, key] at h

end InfinityCat.LeftModuleApproximation
