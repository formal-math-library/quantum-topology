/-
Points of the Zariski sheaf of a functor on algebras.
-/
import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem.Algebraic

/-!
# The Zariski sheaf of a functor on algebras

## Main statements

* `ComplementaryLemmas.ZariskiSection.injective_app`, `ComplementaryLemmas.ZariskiSection.surjective_app`: over a
  local ring the points of the Zariski sheaf of a functor are the points of the functor.
* `ComplementaryLemmas.ZariskiSection.exists_map_toAway_eq`: near a prime every point comes from the
  functor.
* `ComplementaryLemmas.ZariskiSection.eq_of_forall_map_toAway_eq`: points that agree locally are equal.
-/

open CategoryTheory

universe u

noncomputable section

namespace ComplementaryLemmas.ZariskiSection

variable {k : Type u} [CommRing k] {R : CommAlgCat.{u} k} {F : CommAlgCat.{u} k ⥤ Type u}

variable (F) in
/-- Over a local ring different points of `F` give different points of its Zariski sheaf. -/
theorem injective_app [IsLocalRing R] : Function.Injective ((toZariskiSheaf F).app R) := by
  intro x y h
  let p : PrimeSpectrum R := IsLocalRing.closedPoint R
  have hp (f : R) (hf : f ∉ p.asIdeal) : IsUnit ((𝟙 R : R ⟶ R).hom f) :=
    not_not.1 fun h => hf ((IsLocalRing.mem_maximalIdeal f).2 h)
  have h1 := congrArg (F.map (atPrimeLift (𝟙 R) hp)) (congrFun (congrArg germ h) p)
  change F.map _ (F.map (toAtPrime p) x) = F.map _ (F.map (toAtPrime p) y) at h1
  rwa [← Functor.map_comp_apply, ← Functor.map_comp_apply, toAtPrime_atPrimeLift,
    Functor.map_id_apply, Functor.map_id_apply] at h1

variable (F) in
/-- Over a local ring every point of the Zariski sheaf comes from a point of `F`. -/
theorem surjective_app [IsLocalRing R] : Function.Surjective ((toZariskiSheaf F).app R) := by
  intro x
  obtain ⟨f, hf, y, hy⟩ := x.exists_away (IsLocalRing.closedPoint R)
  have hu : IsUnit ((𝟙 R : R ⟶ R).hom f) := IsLocalRing.notMem_maximalIdeal.1 hf
  refine ⟨F.map (awayLift (𝟙 R) hu) y, ZariskiSection.ext (funext fun p => ?_)⟩
  change F.map (toAtPrime p) (F.map _ y) = _
  rw [← Functor.map_comp_apply]
  exact hy p _ (by rw [toAway_awayLift_assoc, Category.id_comp])

/-- Near a prime every point of the Zariski sheaf comes from a point of `F`. -/
theorem exists_map_toAway_eq (x : (zariskiSheaf F).obj R) (p : PrimeSpectrum R) :
    ∃ f ∉ p.asIdeal, ∃ y : F.obj (.of k (Localization.Away f)),
      (zariskiSheaf F).map (toAway f) x = (toZariskiSheaf F).app _ y ∧
        ∀ a, toAway f ≫ a = toAtPrime p → F.map a y = x.germ p := by
  obtain ⟨f, hf, y, hy⟩ := x.exists_away p
  refine ⟨f, hf, y, ZariskiSection.ext (funext fun q => ?_), hy p⟩
  have hq : f ∉ (PrimeSpectrum.comap (toAway f).hom.toRingHom q).asIdeal := fun h =>
    q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h (isUnit_toAway f))
  change F.map (atPrimeMap (toAway f) q) (x.germ _) = F.map (toAtPrime q) y
  rw [← hy _ (awayLift (toAtPrime _) (isUnit_toAtPrime hq)) (toAway_awayLift _ _),
    ← Functor.map_comp_apply]
  refine congrArg (fun a => F.map a y) ((cancel_epi (toAway f)).1 ?_)
  rw [toAway_awayLift_assoc, toAtPrime_atPrimeMap]

/-- Points of the Zariski sheaf that agree on the members of a cover are equal. -/
theorem eq_of_forall_map_toAway_eq {s : Set R} (hs : Ideal.span s = ⊤)
    {x y : (zariskiSheaf F).obj R}
    (h : ∀ f ∈ s, (zariskiSheaf F).map (toAway f) x = (zariskiSheaf F).map (toAway f) y) :
    x = y := by
  refine ZariskiSection.ext (funext fun p => ?_)
  have key (x : (zariskiSheaf F).obj R) :
      (zariskiSheaf F).map (toAtPrime p) x = (toZariskiSheaf F).app _ (x.germ p) := by
    obtain ⟨f, hf, y, hx, hy⟩ := exists_map_toAway_eq x p
    rw [← hy _ (toAway_awayLift _ (isUnit_toAtPrime hf)), NatTrans.naturality_apply, ← hx,
      ← Functor.map_comp_apply, toAway_awayLift]
  obtain ⟨f, hfs, hfp⟩ : ∃ f ∈ s, f ∉ p.asIdeal := by
    by_contra! h
    exact p.2.ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 h))
  have : IsLocalRing (CommAlgCat.of k (Localization.AtPrime p.asIdeal)) :=
    inferInstanceAs (IsLocalRing (Localization.AtPrime p.asIdeal))
  refine injective_app F ?_
  rw [← key, ← key, ← toAway_awayLift (toAtPrime p) (isUnit_toAtPrime hfp),
    Functor.map_comp_apply, h f hfs, Functor.map_comp_apply]

end ComplementaryLemmas.ZariskiSection
