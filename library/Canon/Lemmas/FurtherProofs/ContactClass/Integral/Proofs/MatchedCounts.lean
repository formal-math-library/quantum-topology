/-
Matched generators with the same signed counts have an isomorphism over the integers.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.AgreeingSystems
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.StabilisationClasses

/-!
# Generators with the same signed counts

Let a map of surfaces match the generators of two diagrams, and let the signed counts of the hat
complexes over the integers agree at matched generators.  Then the matching is an isomorphism over
the integers, which restricts to the subcomplexes on matched sets of generators.

## Main definition

* `FurtherProofs.ContactClass.HaveSameHatCounts`: the signed counts agree.

## Main result

* `FurtherProofs.ContactClass.HaveSameHatCounts.exists_equiv`: the isomorphism.
-/

open Set HeegaardFloer FloerAnalysis FarFloer.ContactIndependence
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {D D' : AnalyticDiagram X.orientation}
  {J : D.StructurePath} {J' : D'.StructurePath} {o : D.Orientations} {o' : D'.Orientations}

/-- The signed number of discs from `x` to `y` that the hat complex counts. -/
abbrev hatCount (o : D.Orientations) (J : D.StructurePath) (x y : D.Generator) : ℤ :=
  CoherentOrientation.signedCount o J x y
    (IsHatClass (range ∘ D.lower) (range ∘ D.upper) D.basepoint x y)

/-- The signed counts of the hat complexes of `o` and `o'` agree at the generators of the structure
`s` that the map `h` of the surfaces matches. -/
def HaveSameHatCounts (s : X.SpinClass) (h : D.Surface → D'.Surface) (J : D.StructurePath)
    (J' : D'.StructurePath) (o : D.Orientations) (o' : D'.Orientations) : Prop :=
  ∀ x ∈ D.spinGenerators s, ∀ y ∈ D.spinGenerators s, ∀ x' y' : D'.Generator, Carries h x.1 x'.1 →
    Carries h y.1 y'.1 → hatCount o' J' x' y' = hatCount o J x y

/-- **The isomorphism.**  If the signed counts agree, then the matching of the generators is an
isomorphism over the integers, and it restricts to the subcomplexes on matched sets. -/
theorem HaveSameHatCounts.exists_equiv {h : D.Surface → D'.Surface}
    (H : HaveSameHatCounts s h J J' o o') (e : D.spinGenerators s ≃ D'.spinGenerators s)
    (he : ∀ x y, Carries h x.1.1 y.1.1 ↔ y = e x) :
    ∃ F : D.integralHomology o J Flavour.hat (D.spinGenerators s) ≃ₗ[ℤ[X]]
        D'.integralHomology o' J' Flavour.hat (D'.spinGenerators s),
      IsInducedBySignedRelation (Carries h) 1 o o' Flavour.hat J J' (D.spinGenerators s)
        (D'.spinGenerators s) F.toLinearMap ∧
      ∀ {ι : Type*} [Preorder ι] {T : ι → Set (D.spinGenerators s)}
        {T' : ι → Set (D'.spinGenerators s)}, Monotone T → Monotone T' →
          (∀ i x y, Carries h x.1.1 y.1.1 → (x ∈ T i ↔ y ∈ T' i)) → RestrictsTo T T' F := by
  have := AnalyticBridge.finite_generator D'
  obtain ⟨F, hF, hb⟩ := exists_bijective_inducesOnHomology_of_levels (L := Flavour.hat.levels) e
    (cG := orientedCount o J) (cG' := orientedCount o' J') fun x y i hi j hj => by
      rw [show i = 0 from hi, show j = 0 from hj, sub_zero]
      exact (if_neg (lt_irrefl 0)).trans ((H x.1 x.2 y.1 y.2 _ _ ((he x _).2 rfl)
        ((he y _).2 rfl)).trans (if_neg (lt_irrefl 0)).symm)
  set c := signedPointCoefficient
    (fun (x : D.spinGenerators s) (y : D'.spinGenerators s) => Carries h x.1.1 y.1.1) fun _ _ => 1
  have h1 : ∀ x y, Carries h x.1.1 y.1.1 → c x y 0 = 1 := fun x y hxy => by
    simp [c, signedPointCoefficient, hxy]
  have h0 : ∀ x y n, ¬(n = 0 ∧ Carries h x.1.1 y.1.1) → c x y n = 0 := fun x y n hxy => if_neg hxy
  rw [← levelMap_ite_eq_lmapDomain e he h1 h0] at hF
  refine ⟨.ofBijective F hb, hF, fun hT hT' hTT => ?_⟩
  have hne : ∀ x y, c x y 0 ≠ 0 → y = e x := fun x y hxy =>
    by_contra fun hn => hxy (h0 x y 0 fun h' => hn ((he x y).1 h'.2))
  exact restrictsTo_of_triangular (F := .ofBijective F hb) hF
    (fun x y n hn => h0 x y n fun h' => hn.ne h'.1)
    (fun x => (h1 x _ ((he x _).2 rfl)).symm ▸ isUnit_one) (wt := fun _ => (0 : ℕ))
    (fun x y hxy => .inl (hne x y hxy)) hT hT'
    (fun i x hx y hy => by_contra fun hxy => hy ((hTT i x y ((he x y).2 (hne x y hxy))).1 hx))
    fun i x hx => (hTT i x _ ((he x _).2 rfl)).2 hx

end FurtherProofs.ContactClass

end
