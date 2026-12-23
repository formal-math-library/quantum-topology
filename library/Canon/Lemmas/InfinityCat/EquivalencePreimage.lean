import Canon.Lemmas.InfinityCat.AdjunctionRestriction
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Preimages of full simplicial subsets

An equivalence of quasicategories restricts to an equivalence from the preimage of a set of
vertices that is closed under invertible edges to that set.  Full simplicial subsets on preimages
of vertices form pullback squares.

## Main results

* `InfinityCat.fullMap`: the map between full simplicial subsets.
* `InfinityCat.IsEquivalence.fullMap`: restrictions of equivalences to preimages.
* `InfinityCat.isPullback_fullMap`, `InfinityCat.isPullback_fullMap_inter`: pullback squares.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace InfinityCat

variable {X Y : SSet.{u}} (F : X ⟶ Y) {P : Set (X _⦋0⦌)} {Q : Set (Y _⦋0⦌)}

/-- The map between full simplicial subsets on sets of vertices carried into each other. -/
def fullMap (h : ∀ x ∈ P, F.app _ x ∈ Q) :
    (InfinityCat.fullSubcomplex X P : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex Y Q : SSet.{u}) :=
  Subcomplex.lift ((InfinityCat.fullSubcomplex X P).ι ≫ F)
    (range_le_fullSubcomplex _ fun x => h _ ((vertex_mem_fullSubcomplex_iff _).1 x.2))

theorem fullMap_ι (h : ∀ x ∈ P, F.app _ x ∈ Q) :
    fullMap F h ≫ (InfinityCat.fullSubcomplex Y Q).ι =
      (InfinityCat.fullSubcomplex X P).ι ≫ F :=
  rfl

/-- An equivalence restricts to the preimage of a set of vertices closed under invertible
edges. -/
theorem IsEquivalence.fullMap {F : X ⟶ Y} (h : IsEquivalence F) (hP : P = F.app _ ⁻¹' Q)
    (hQ : ∀ a b (g : Edge a b), IsInvertibleEdge g → b ∈ Q → a ∈ Q) :
    IsEquivalence (InfinityCat.fullMap (P := P) (Q := Q) F fun _ hx => hP.subset hx) := by
  subst hP
  obtain ⟨hX, hY, G, ⟨η, η₀, η₁, hη⟩, ⟨ε, ε₀, ε₁, hε⟩⟩ := h
  have hG : ∀ y ∈ Q, G.app _ y ∈ F.app _ ⁻¹' Q := fun y hy => by
    have e₁ : Y.δ 0 (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ ε)) = y :=
      (δ_zero_component ε y).trans (congrArg (fun m : Y ⟶ Y => m.app _ y) ε₁)
    have e₀ : Y.δ 1 (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ ε)) =
        F.app _ (G.app _ y) :=
      (δ_one_component ε y).trans (congrArg (fun m : Y ⟶ Y => m.app _ y) ε₀)
    exact show F.app _ (G.app _ y) ∈ Q from e₀ ▸ hQ _ _ _ (hε y) (e₁.symm ▸ hy)
  obtain ⟨F', hF', he⟩ := exists_isEquivalence_restrict_fullSubcomplex η ε η₀ η₁ ε₀ ε₁
    (fun x hx => hx) hG (fun x _ => hη x) (fun y _ => hε y)
  obtain rfl : F' = InfinityCat.fullMap F fun x hx => hx :=
    (cancel_mono (InfinityCat.fullSubcomplex Y Q).ι).1 hF'
  exact he

/-- The square of a preimage of a set of vertices is a pullback. -/
theorem isPullback_fullMap (hP : P = F.app _ ⁻¹' Q) :
    IsPullback (InfinityCat.fullMap F fun _ hx => hP.subset hx)
      (InfinityCat.fullSubcomplex X P).ι (InfinityCat.fullSubcomplex Y Q).ι F := by
  subst hP
  refine IsPullback.mk' (fullMap_ι F _) (fun C a b _ h => (cancel_mono _).1 h)
    fun C a b w => ?_
  have hb : ∀ c : C _⦋0⦌, b.app _ c ∈ F.app _ ⁻¹' Q := fun c => by
    have hc : F.app _ (b.app _ c) = (a.app _ c).1 :=
      (congrArg (fun m : C ⟶ Y => m.app _ c) w).symm
    show F.app _ (b.app _ c) ∈ Q
    rw [hc]
    exact (vertex_mem_fullSubcomplex_iff _).1 (a.app _ c).2
  refine ⟨Subcomplex.lift b (range_le_fullSubcomplex _ hb),
    (cancel_mono (InfinityCat.fullSubcomplex Y Q).ι).1 ?_, Subcomplex.lift_ι _ _⟩
  exact w.symm

/-- The inclusion of the part of a full simplicial subset inside another one is the pullback of
the inclusion of that one. -/
theorem isPullback_fullMap_inter (P' : Set (X _⦋0⦌)) :
    IsPullback
      (InfinityCat.fullMap (P := P ∩ P') (Q := P) (𝟙 X) fun _ hx => hx.1)
      (InfinityCat.fullMap (P := P ∩ P') (Q := P') (𝟙 X) fun _ hx => hx.2)
      (InfinityCat.fullSubcomplex X P).ι (InfinityCat.fullSubcomplex X P').ι := by
  refine IsPullback.mk' rfl (fun C a b h _ => ?_) fun C a b w => ?_
  · exact (cancel_mono (InfinityCat.fullSubcomplex X (P ∩ P')).ι).1
      (congrArg (· ≫ (InfinityCat.fullSubcomplex X P).ι) h)
  · have hab : ∀ c : C _⦋0⦌, (a ≫ (InfinityCat.fullSubcomplex X P).ι).app _ c ∈ P ∩ P' :=
      fun c => ⟨(vertex_mem_fullSubcomplex_iff _).1 (a.app _ c).2, by
        rw [w]
        exact (vertex_mem_fullSubcomplex_iff _).1 (b.app _ c).2⟩
    exact ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ hab),
      (cancel_mono (InfinityCat.fullSubcomplex X P).ι).1 rfl,
      (cancel_mono (InfinityCat.fullSubcomplex X P').ι).1 w⟩

/-- A square that becomes a pullback after composition with a monomorphism of bases is one. -/
theorem isPullback_of_comp_mono {C : Type*} [Category C] {A B S S' T : C} {t : A ⟶ B}
    {l : A ⟶ T} {p : B ⟶ S} {r : T ⟶ S} {m : S ⟶ S'} [Mono m]
    (h : IsPullback t l (p ≫ m) (r ≫ m)) : IsPullback t l p r :=
  IsPullback.mk' ((cancel_mono m).1 (by simpa only [Category.assoc] using h.w))
    (fun _ _ _ h₁ h₂ => h.hom_ext h₁ h₂)
    fun _ a b w => ⟨h.lift a b (by rw [reassoc_of% w]), h.lift_fst _ _ _, h.lift_snd _ _ _⟩

end InfinityCat

end
