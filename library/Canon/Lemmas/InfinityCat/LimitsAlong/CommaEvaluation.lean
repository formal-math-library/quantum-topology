import Canon.Lemmas.InfinityCat.LimitsAlong.CommaDescent
import Canon.Lemmas.InfinityCat.LimitsAlong.Evaluation
import Canon.Lemmas.InfinityCat.LimitsAlong.PointValue

/-!
# Right Kan extension of a diagram and its restriction

Let `G : K ⥤ S` be a functor and `P` a coCartesian fibration over the nerve of `K`.  The limits of
`P` over the arrows out of the objects of `S` form the right Kan extension of `P` along `G`.  Its
restriction to `K` is `P` if coCartesian sections over the arrows out of each `G k` are determined
by their value at the identity.

See more: Lurie, *Higher topos theory*, 4.3.3.

## Main results

* `InfinityCat.commaSource.exists_isEquivalenceOver_pullback`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat.commaSource

variable {S K : Type u} [SmallCategory S] [SmallCategory K] {G : K ⥤ S} {X : SSet.{u}}
  {P : X ⟶ nerve K}

variable (G) in
/-- The identities of the values of `G`. -/
def identities : K ⥤ Comma (𝟭 S) G where
  obj k := { left := G.obj k, right := k, hom := 𝟙 (G.obj k) }
  map f := { left := G.map f, right := f }

/-- The value at the identity of `G k` is an equivalence if sections descend to it. -/
theorem isEquivalence_valueAt_identity (hP : IsCoCartesianFibration P) {k : K}
    (h : MarkedPair.Descends P (nerveMap (StructuredArrow.proj (G.obj k) G))
      (SSet.const (nerveEquiv.symm (StructuredArrow.mk (𝟙 (G.obj k)))) : Δ[0] ⟶ _))
    {s : (nerve S) _⦋0⦌} (hs : s = nerveEquiv.symm (G.obj k))
    {a : (fibre (commaSource G) s : SSet.{u}) _⦋0⦌}
    (ha : a.1 = nerveEquiv.symm ((identities G).obj k)) : IsEquivalence
      (limitsAlong.valueAt (pullback.snd P (nerveMap (Comma.snd (𝟭 S) G))) a) := by
  subst hs
  have e : (fibreIso G (G.obj k)).hom.app (op ⦋0⦌)
      (nerveEquiv.symm (StructuredArrow.mk (𝟙 (G.obj k)))) = a := Subtype.ext (by
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (fibreIso_hom_ι G (G.obj k)) _) _).trans ?_
    exact (ComposableArrows.ext₀ rfl).trans ha.symm)
  have hc : (SSet.const (nerveEquiv.symm (StructuredArrow.mk (𝟙 (G.obj k)))) : Δ[0] ⟶ _) ≫
      (fibreIso G (G.obj k)).hom = SSet.const a := (const_comp _ _).trans (congrArg SSet.const e)
  have h' := descends_fibre hP h
  rw [hc] at h'
  exact limitsAlong.isEquivalence_valueAt (hP.of_isPullback (IsPullback.of_hasPullback _ _)) h'

/-- **Evaluation at the identities** is an equivalence from the limits over the arrows out of the
values of `G` to `P`, if sections over these arrows descend to the identities. -/
theorem exists_isEquivalenceOver_pullback (hP : IsCoCartesianFibration P)
    (h : ∀ k : K, MarkedPair.Descends P (nerveMap (StructuredArrow.proj (G.obj k) G))
      (SSet.const (nerveEquiv.symm (StructuredArrow.mk (𝟙 (G.obj k)))) : Δ[0] ⟶ _)) :
    ∃ ε : pullback (limitsAlong.proj (commaSource G)
        (pullback.snd P (nerveMap (Comma.snd (𝟭 S) G)))) (nerveMap G) ⟶ X,
      IsEquivalenceOver (pullback.snd _ _) P ε := by
  have hv (k : (nerve K) _⦋0⦌) : IsEquivalence (limitsAlong.valueAt (t := commaSource G)
      (s := (nerveMap (identities G) ≫ commaSource G).app _ k)
      (pullback.snd P (nerveMap (Comma.snd (𝟭 S) G)))
      ⟨(nerveMap (identities G)).app _ k, (vertex_mem_fibre_iff _ _ _).2 rfl⟩) := by
    obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
    have h₁ : (nerveMap (identities G) ≫ commaSource G).app (op ⦋0⦌) (nerveEquiv.symm k) =
      nerveEquiv.symm (G.obj k) := ComposableArrows.ext₀ rfl
    have h₂ : (nerveMap (identities G)).app (op ⦋0⦌) (nerveEquiv.symm k) =
      nerveEquiv.symm ((identities G).obj k) := ComposableArrows.ext₀ rfl
    exact isEquivalence_valueAt_identity hP (h k) h₁ h₂
  exact ⟨limitsAlong.evaluation (commaSource G) P (nerveMap (Comma.snd (𝟭 S) G))
    (nerveMap (identities G)), limitsAlong.isEquivalenceOver_evaluation (isCartesianFibration G) hP
      rfl hv⟩

end InfinityCat.commaSource
