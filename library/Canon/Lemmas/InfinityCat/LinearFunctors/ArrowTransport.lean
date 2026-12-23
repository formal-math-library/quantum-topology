import Canon.InfinityCat.CommutativeModules
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.CoreflectiveAnodyne
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare

/-!
# Transport along all arrows

A coCartesian fibration `q : M ⟶ N(O)` has a map that takes an object `m` with an arrow out of
`q(m)` to the end of a coCartesian arrow over it.  It can be chosen to do nothing along identities,
and it keeps coCartesian edges of `M`.

## Main results

* `InfinityCat.DetectedFunctors.exists_arrowTransport`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.DetectedFunctors

variable {O : Type u} [Category.{0} O] {M : SSet.{u}} {q : M ⟶ nerve O}

variable (O) in
/-- The identity arrows of a category. -/
abbrev identityArrows : O ⥤ Arrow O where
  obj x := Arrow.mk (𝟙 x)
  map f := Arrow.homMk f f

/-- **Transport along all arrows**, which does nothing along identities and keeps coCartesian
edges. -/
theorem exists_arrowTransport (hq : IsCoCartesianFibration q) :
    ∃ L : (matchedPairs q (nerveMap Arrow.leftFunc) : SSet.{u}) ⟶ M,
      L ≫ q = ((matchedPairs _ _).ι ≫ snd _ _) ≫ nerveMap Arrow.rightFunc ∧
      (∀ {K : SSet.{u}} (r : K ⟶ matchedPairs q (nerveMap Arrow.leftFunc)) (m : K ⟶ M),
        r ≫ (matchedPairs _ _).ι ≫ fst _ _ = m → r ≫ (matchedPairs _ _).ι ≫ snd _ _ =
          (m ≫ q) ≫ nerveMap (identityArrows O) → r ≫ L = m) ∧
      ∀ z, IsCoCartesianEdge q z.1.1 → IsCoCartesianEdge q (L.app _ z) := by
  let P := matchedPairs q (nerveMap (Arrow.leftFunc (C := O)))
  have hT : nerveMap (identityArrows O) ≫ nerveMap Arrow.leftFunc = 𝟙 (nerve O) := rfl
  let i : M ⟶ P := Subcomplex.lift
    (CartesianMonoidalCategory.lift (𝟙 M) (q ≫ nerveMap (identityArrows O))) (by
      rintro n _ ⟨z, rfl⟩
      rfl)
  have hi : i ≫ P.ι ≫ fst _ _ = 𝟙 M := rfl
  have : Mono i := mono_of_mono_fac hi
  have hP : (P.ι ≫ snd _ _) ≫ nerveMap Arrow.leftFunc = (P.ι ≫ fst _ _) ≫ q :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.symm
  have hH : (nerveMap (identityArrows O) ▷ Δ[1]) ≫ nerveHomotopy Arrow.leftToRight =
      fst (nerve O) Δ[1] :=
    (nerveMap_whiskerRight_nerveHomotopy (identityArrows O) Arrow.leftToRight).trans
      (nerveHomotopy_eqToHom (F := 𝟭 O) rfl)
  have hiH : i ▷ Δ[1] ≫ (P.ι ≫ snd _ _) ▷ Δ[1] ≫ nerveHomotopy Arrow.leftToRight =
      q ▷ Δ[1] ≫ fst _ _ := by
    rw [← hH, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    rfl
  obtain ⟨G, hGp, hGi, hG₀, hGe⟩ := hq.exists_coCartesian_homotopy_of_mono i (P.ι ≫ fst _ _)
    ((P.ι ≫ snd _ _) ▷ Δ[1] ≫ nerveHomotopy Arrow.leftToRight) (fst _ _ ≫ 𝟙 M)
    (by rw [ι₀_comp_assoc, ι₀_nerveHomotopy, hP])
    (by rw [hiH, Category.comp_id, whiskerRight_fst])
    (by rw [ι₀_fst_assoc, hi]) fun k => by
      rw [component_fst_comp]
      exact isCoCartesianEdge_σ hq.1 _
  refine ⟨ι₁ ≫ G, ?_, fun r m h₁ h₂ => ?_, fun z hz => isCoCartesianEdge_app_end hq.1 G _ ?_ hGe⟩
  · rw [Category.assoc, hGp, ι₁_comp_assoc, ι₁_nerveHomotopy]
  · have hr : r = m ≫ i := by
      refine (cancel_mono P.ι).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · exact (Category.assoc _ _ _).trans h₁
      · exact (Category.assoc _ _ _).trans h₂
    rw [hr, Category.assoc, ← ι₁_comp_assoc, hGi, ι₁_fst_assoc, Category.comp_id]
  · rw [hG₀]
    exact hz

end InfinityCat.DetectedFunctors
