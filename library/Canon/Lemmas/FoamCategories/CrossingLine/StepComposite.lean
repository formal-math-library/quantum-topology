import Canon.Lemmas.FurtherTheory.FoamCategories.MarkedWebHomotopy
import Canon.Lemmas.FoamCategories.ColouredKR.CrossingDifferential
import Canon.Lemmas.FoamCategories.CrossingLine.Independence

/-!
# Two steps of a crossing compose to a null-homotopic map

The morphisms of degree `1` of a step of a coloured crossing are determined up to homotopy and
scalars, so the composite of any two of them at two steps in a row is null-homotopic.  Hence the
last condition on the differentials of a crossing follows from the others.

## Main results

* `FoamCat.isNullHomotopic_comp_of_isMorphism`: the composite of two morphisms.
* `FoamCat.isCrossingDifferential_iff_forall_step`: **the steps suffice**.
-/

namespace FoamCat

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} {W W' W'' : MarkedWeb B col} {k : Type} [CommRing k] {N : ℕ}
  {f f' : W.Space k →ₗ[k] W'.Space k} {g g' : W'.Space k →ₗ[k] W''.Space k}

/-- A null-homotopic map of degree `1` and a morphism after it compose to a null-homotopic map of
degree `2`. -/
theorem IsNullHomotopic.postcomp (hf : IsNullHomotopic N f 1) (hg : IsMorphism N g 1) :
    IsNullHomotopic N (g ∘ₗ f) 2 :=
  FurtherTheory.isNullHomotopic_comp_left hg hf

/-- A null-homotopic map of degree `1` and a morphism before it compose to a null-homotopic map of
degree `2`. -/
theorem IsNullHomotopic.precomp (hg : IsNullHomotopic N g 1) (hf : IsMorphism N f 1) :
    IsNullHomotopic N (g ∘ₗ f) 2 :=
  FurtherTheory.isNullHomotopic_comp_right hf hg

/-- Whether a composite of morphisms of degree `1` is null-homotopic depends on the morphisms up to
homotopy and scalars only. -/
theorem IsNullHomotopic.comp_of_sub_smul (h : IsNullHomotopic N (g' ∘ₗ f') 2)
    (hf' : IsMorphism N f' 1) (hg : IsMorphism N g 1) {c d : k}
    (hc : IsNullHomotopic N (f - c • f') 1) (hd : IsNullHomotopic N (g - d • g') 1) :
    IsNullHomotopic N (g ∘ₗ f) 2 := by
  have e := FurtherTheory.isNullHomotopic_add (hc.postcomp hg)
    ((FurtherTheory.isNullHomotopic_add (hd.precomp hf') (h.smul d)).smul c)
  convert e using 1
  exact LinearMap.ext fun x => by simp [smul_sub]

end MarkedWeb

variable {k : Type} [Field k] [CharZero k] {N a b : ℕ} {positive : Bool}

/-- **Morphisms of degree `1` at two steps in a row compose to a null-homotopic map.** -/
theorem isNullHomotopic_comp_of_isMorphism {t t' t'' : CrossingState a b}
    (h : CrossingStep positive t t') (h' : CrossingStep positive t' t'')
    {f : (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    {g : (crossingWeb a b t').Space k →ₗ[k] (crossingWeb a b t'').Space k}
    (hf : MarkedWeb.IsMorphism N f 1) (hg : MarkedWeb.IsMorphism N g 1) :
    MarkedWeb.IsNullHomotopic N (g ∘ₗ f) 2 := by
  by_cases hf0 : MarkedWeb.IsNullHomotopic N f 1
  · exact hf0.postcomp hg
  by_cases hg0 : MarkedWeb.IsNullHomotopic N g 1
  · exact hg0.precomp hf
  obtain ⟨χ, hχ⟩ := exists_isCrossingDifferential k N a b positive
  obtain ⟨c, hc⟩ := exists_unit_sub_smul_isNullHomotopic_of_isMorphism h hf (hχ.1 t t' h).1
    (fun _ _ => hf0) (hχ.1 t t' h).2
  obtain ⟨d, hd⟩ := exists_unit_sub_smul_isNullHomotopic_of_isMorphism h' hg (hχ.1 t' t'' h').1
    (fun _ _ => hg0) (hχ.1 t' t'' h').2
  exact (hχ.2 t t' t'' h h').comp_of_sub_smul (hχ.1 t t' h).1 hg hc hd

/-- **The steps suffice**: a family of morphisms of degree `1` at the steps of a crossing that are
not null-homotopic, where the colours allow it, is a differential of the crossing. -/
theorem isCrossingDifferential_iff_forall_step
    (χ : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k) :
    IsCrossingDifferential k N a b positive χ ↔
      ∀ t t', CrossingStep positive t t' → MarkedWeb.IsMorphism N (χ t t') 1 ∧
        (a + t.1 ≤ N → a + t'.1 ≤ N → ¬ MarkedWeb.IsNullHomotopic N (χ t t') 1) :=
  ⟨And.left, fun H => ⟨H, fun t t' t'' h h' =>
    isNullHomotopic_comp_of_isMorphism h h' (H t t' h).1 (H t' t'' h').1⟩⟩

end FoamCat
