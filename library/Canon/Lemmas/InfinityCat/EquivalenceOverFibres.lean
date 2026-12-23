import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.Straightening.ConsequenceFibres

/-!
# Equivalences over a base on fibres

A natural equivalence over a base of maps over the base restricts to the fibres, so an equivalence
over the base is an equivalence on each fibre.

## Main results

* `InfinityCat.AreNaturallyEquivalentOver.fibreMap`: natural equivalences restrict to fibres.
* `InfinityCat.IsEquivalenceOver.isEquivalence`: they are equivalences.
* `InfinityCat.IsEquivalenceOver.isEquivalence_fibreMap`: equivalences over the base are fibrewise.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {F G : X ⟶ Y}

/-- A natural equivalence over the base restricts to each fibre. -/
theorem AreNaturallyEquivalentOver.fibreMap {hF : F ≫ q = p} {hG : G ≫ q = p}
    (h : AreNaturallyEquivalentOver q F G) (s : S _⦋0⦌) :
    AreNaturallyEquivalent (fibreMap F hF s) (fibreMap G hG s) := by
  obtain ⟨-, H, h₀, h₁, hq, hk⟩ := h
  have hr : Subcomplex.range ((fibre p s).ι ▷ Δ[1] ≫ H) ≤ fibre q s :=
    range_le_fibre q s _ (by
      rw [Category.assoc, hq, whiskerRight_fst_assoc, hF, fibre_ι_comp, comp_const])
  refine ⟨Subcomplex.lift _ hr, ?_, ?_, fun x => ?_⟩
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, Subcomplex.lift_ι,
      Straightening.fibreMap_ι, ι₀_comp_assoc, h₀]
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, Subcomplex.lift_ι,
      Straightening.fibreMap_ι, ι₁_comp_assoc, h₁]
  · obtain ⟨e, he, hinv⟩ := hk x.1
    have hs : (F ≫ q).app _ x.1 = s := by
      rw [hF]
      refine (congrArg (fun φ : (fibre p s : SSet.{u}) ⟶ S => φ.app _ x)
        (fibre_ι_comp p s)).trans ?_
      exact (congrArg (fun φ => S.map φ s) (congrArg Opposite.op
        (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)))).trans (Functor.map_id_apply S _ s)
    have key : ∀ {t : S _⦋0⦌} (e : (fibre q t : SSet.{u}) _⦋1⦌)
        (e' : (fibre q s : SSet.{u}) _⦋1⦌), t = s → e.1 = e'.1 →
          IsInvertibleEdge (Edge.mk' e) → IsInvertibleEdge (Edge.mk' e') := by
      intro t a a' ht ha hi
      subst ht
      obtain rfl : a = a' := Subtype.ext ha
      exact hi
    refine key e _ hs (he.trans ?_) hinv
    have hv : ∀ z : (Δ[1] : SSet.{u}) ⟶ (fibre q s : SSet.{u}),
        (yonedaEquiv z).1 = yonedaEquiv (z ≫ (fibre q s).ι) := fun z =>
      (yonedaEquiv_comp z (fibre q s).ι).symm
    rw [hv]
    apply congrArg SSet.yonedaEquiv
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, lift_whiskerRight, const_comp]
    rfl

/-- A natural equivalence over the base is a natural equivalence. -/
theorem AreNaturallyEquivalentOver.areNaturallyEquivalent
    (h : AreNaturallyEquivalentOver q F G) : AreNaturallyEquivalent F G := by
  obtain ⟨H, h₀, h₁, -, hH⟩ := h.exists_invertibleTransformation
  exact ⟨H, h₀, h₁, hH⟩

/-- An equivalence over the base of quasicategories is an equivalence. -/
theorem IsEquivalenceOver.isEquivalence [Quasicategory X] [Quasicategory Y]
    (h : IsEquivalenceOver p q F) : IsEquivalence F :=
  have ⟨_, G, _, h₁, h₂⟩ := h
  ⟨inferInstance, inferInstance, G, h₁.areNaturallyEquivalent, h₂.areNaturallyEquivalent⟩

/-- An equivalence over the base is an equivalence on each fibre. -/
theorem IsEquivalenceOver.isEquivalence_fibreMap [InnerFibration p] [InnerFibration q]
    (h : IsEquivalenceOver p q F) (s : S _⦋0⦌) : IsEquivalence (InfinityCat.fibreMap F h.1 s) := by
  obtain ⟨hF, G, hG, h₁, h₂⟩ := h
  refine ⟨quasicategory_fibre p s, quasicategory_fibre q s, InfinityCat.fibreMap G hG s, ?_, ?_⟩
  · have h₁' := AreNaturallyEquivalentOver.fibreMap (p := p) (hF := Category.id_comp p)
      (hG := show (F ≫ G) ≫ p = p by rw [Category.assoc, hG, hF]) h₁ s
    convert h₁' using 1 <;>
      simp [← cancel_mono (fibre p s).ι]
  · have h₂' := AreNaturallyEquivalentOver.fibreMap (p := q)
      (hF := show (G ≫ F) ≫ q = q by rw [Category.assoc, hF, hG]) (hG := Category.id_comp q) h₂ s
    convert h₂' using 1 <;>
      simp [← cancel_mono (fibre q s).ι]

/-- Maps into one fibre that are naturally equivalent over the base are naturally equivalent
there. -/
theorem AreNaturallyEquivalentOver.lift_fibre (h : AreNaturallyEquivalentOver q F G)
    {s : S _⦋0⦌} (hF : F ≫ q = SSet.const s) (hG : G ≫ q = SSet.const s) :
    AreNaturallyEquivalent (Subcomplex.lift F (range_le_fibre q s F hF))
      (Subcomplex.lift G (range_le_fibre q s G hG)) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h.fibreMap (p := SSet.const s) (hF := hF) (hG := hG) s
  let j : X ⟶ (fibre (SSet.const s : X ⟶ S) s : SSet.{u}) :=
    Subcomplex.lift (𝟙 X) (range_le_fibre _ s (𝟙 X) (Category.id_comp _))
  refine ⟨j ▷ Δ[1] ≫ H, ?_, ?_, fun x => ?_⟩
  · refine (ι₀_comp_assoc j H).trans ?_
    rw [h₀, ← cancel_mono (fibre q s).ι, Category.assoc,
      Straightening.fibreMap_ι, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.id_comp]
  · refine (ι₁_comp_assoc j H).trans ?_
    rw [h₁, ← cancel_mono (fibre q s).ι, Category.assoc,
      Straightening.fibreMap_ι, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.id_comp]
  · rw [← Category.assoc, lift_whiskerRight, const_comp]
    exact hH (j.app _ x)

end InfinityCat
