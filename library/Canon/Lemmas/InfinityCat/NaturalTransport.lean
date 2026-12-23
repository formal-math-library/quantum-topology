import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCone
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RestrictedActions

/-!
# Transports along natural transformations

Let `q : V ⟶ N(I)` be a coCartesian fibration over the nerve of a category and `α` a natural
transformation between functors from `D` to `I`.  A family of objects of `V` over the values of the
source of `α` has a transport, a family of objects over the values of its target.  Transports exist,
are unique up to natural equivalence over the base, and compose.

## Main definitions

* `InfinityCat.IsNaturalTransport`: transports of families of objects.

## Main results

* `InfinityCat.exists_isNaturalTransport`: transports exist.
* `InfinityCat.IsNaturalTransport.equivalent`: transports of equivalent families are equivalent.
* `InfinityCat.IsNaturalTransport.trans`: transports compose.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {D D' I : Type u} [Category.{0} D] [Category.{0} D'] [Category.{0} I]
  {K K' V V' : SSet.{u}} {q : V ⟶ nerve I} {g : K ⟶ nerve D} {F G H : D ⥤ I} {α : F ⟶ G} {β : G ⟶ H}
  {a b c a' b' : K ⟶ V}

variable (q g α a b) in
/-- The objects `b` are the ends of coCartesian edges over the components of `α` that begin at the
objects `a`, naturally in the parameters. -/
def IsNaturalTransport : Prop :=
  ∃ d : K ⊗ Δ[1] ⟶ V, d ≫ q = g ▷ Δ[1] ≫ nerveHomotopy α ∧ ι₀ ≫ d = a ∧ ι₁ ≫ d = b ∧
    ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ d))

/-- Objects over the values of a functor have a transport. -/
theorem exists_isNaturalTransport (hq : IsCoCartesianFibration q) (α : F ⟶ G)
    (ha : a ≫ q = g ≫ nerveMap F) : ∃ b, IsNaturalTransport q g α a b := by
  obtain ⟨d, hd, hd₀, hdc⟩ := hq.exists_coCartesian_homotopy a (g ▷ Δ[1] ≫ nerveHomotopy α)
    (by rw [ι₀_comp_assoc, ι₀_nerveHomotopy, ha])
  exact ⟨_, d, hd, hd₀, rfl, hdc⟩

namespace IsNaturalTransport

/-- The start lies over the values of the first functor. -/
theorem start_comp (h : IsNaturalTransport q g α a b) : a ≫ q = g ≫ nerveMap F := by
  obtain ⟨d, hd, rfl, -, -⟩ := h
  rw [Category.assoc, hd, ι₀_comp_assoc, ι₀_nerveHomotopy]

/-- The end lies over the values of the second functor. -/
theorem finish_comp (h : IsNaturalTransport q g α a b) : b ≫ q = g ≫ nerveMap G := by
  obtain ⟨d, hd, -, rfl, -⟩ := h
  rw [Category.assoc, hd, ι₁_comp_assoc, ι₁_nerveHomotopy]

/-- Transports restrict along maps of the parameters. -/
theorem precomp (h : IsNaturalTransport q g α a b) (f : K' ⟶ K) :
    IsNaturalTransport q (f ≫ g) α (f ≫ a) (f ≫ b) := by
  obtain ⟨d, hd, rfl, rfl, hdc⟩ := h
  refine ⟨f ▷ Δ[1] ≫ d, ?_, ι₀_comp_assoc _ _, ι₁_comp_assoc _ _, fun k => ?_⟩
  · rw [Category.assoc, hd, comp_whiskerRight_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hdc _

/-- Transports along the components of `α` at the values of a functor. -/
theorem of_whiskerLeft {E : D' ⥤ D} {g : K ⟶ nerve D'}
    (h : IsNaturalTransport q g (E.whiskerLeft α) a b) :
    IsNaturalTransport q (g ≫ nerveMap E) α a b := by
  obtain ⟨d, hd, rfl, rfl, hdc⟩ := h
  exact ⟨d, hd.trans (by rw [comp_whiskerRight_assoc, whiskerRight_nerveMap_comp_nerveHomotopy]),
    rfl, rfl, hdc⟩

/-- Transports along the components of `α` at the values of a functor. -/
theorem whiskerLeft {E : D' ⥤ D} {g : K ⟶ nerve D'}
    (h : IsNaturalTransport q (g ≫ nerveMap E) α a b) :
    IsNaturalTransport q g (E.whiskerLeft α) a b := by
  obtain ⟨d, hd, rfl, rfl, hdc⟩ := h
  exact ⟨d, hd.trans (by rw [comp_whiskerRight_assoc, whiskerRight_nerveMap_comp_nerveHomotopy]),
    rfl, rfl, hdc⟩

/-- Maps over the base that preserve coCartesian edges preserve transports. -/
theorem comp_right {q' : V' ⟶ nerve I} (h : IsNaturalTransport q g α a b) {φ : V ⟶ V'}
    (hφ : φ ≫ q' = q) (hφ' : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (φ.app _ e)) :
    IsNaturalTransport q' g α (a ≫ φ) (b ≫ φ) := by
  obtain ⟨d, hd, rfl, rfl, hdc⟩ := h
  refine ⟨d ≫ φ, by rw [Category.assoc, hφ, hd], by rw [Category.assoc], by rw [Category.assoc],
    fun k => ?_⟩
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  exact hφ' _ (hdc k)

/-- The end of a transport carries an edge to a coCartesian edge if the start does. -/
theorem isCoCartesianEdge_app (hq : IsCoCartesianFibration q) (h : IsNaturalTransport q g α a b)
    {e : K _⦋1⦌} (he : IsCoCartesianEdge q (a.app _ e)) : IsCoCartesianEdge q (b.app _ e) := by
  obtain ⟨d, -, rfl, rfl, hdc⟩ := h
  exact isCoCartesianEdge_app_end hq.1 d e he hdc

/-- **Transports of equivalent objects are equivalent.** -/
theorem equivalent (hq : IsCoCartesianFibration q) (h : IsNaturalTransport q g α a b)
    (h' : IsNaturalTransport q g α a' b') (ha : AreNaturallyEquivalentOver q a a') :
    AreNaturallyEquivalentOver q b b' := by
  obtain ⟨d, hd, rfl, rfl, hdc⟩ := h
  obtain ⟨d', hd', rfl, rfl, hdc'⟩ := h'
  exact hq.areNaturallyEquivalentOver_ends d d' (hd.trans hd'.symm) hdc hdc' ha

/-- **A transport of a transport** is a transport along the composite. -/
theorem trans (hq : IsCoCartesianFibration q) (h : IsNaturalTransport q g α a b)
    (h' : IsNaturalTransport q g β b c) : IsNaturalTransport q g (α ≫ β) a c := by
  obtain ⟨d, hd, rfl, rfl, hdc⟩ := h
  obtain ⟨d', hd', hdd, rfl, hdc'⟩ := h'
  have face {A B : D ⥤ I} (γ : A ⟶ B) (i : Fin 3)
      (hi : nerve D ◁ stdSimplex.δ i ≫ nervePrism α β = nerveHomotopy γ) :
      K ◁ stdSimplex.δ i ≫ g ▷ Δ[2] ≫ nervePrism α β = g ▷ Δ[1] ≫ nerveHomotopy γ := by
    rw [← hi, whisker_exchange_assoc]
  obtain ⟨e, he, he₀, he₁, hec⟩ := exists_composite_over hq.1 d d' hdd.symm
    (g ▷ Δ[2] ≫ nervePrism α β) ((face α 2 (δ_two_nervePrism α β)).trans hd.symm)
    ((face β 0 (δ_zero_nervePrism α β)).trans hd'.symm) hdc hdc'
  exact ⟨e, he.trans (face (α ≫ β) 1 (δ_one_nervePrism α β)), he₀, he₁, hec⟩

/-- Natural equivalences are transports along an identity. -/
theorem of_equivalent (hq : IsCoCartesianFibration q) (ha : a ≫ q = g ≫ nerveMap F)
    (h : AreNaturallyEquivalentOver q a b) : IsNaturalTransport q g (𝟙 F) a b := by
  obtain ⟨d, hd, rfl, rfl⟩ := (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 h
  refine ⟨d, ?_, rfl, rfl, hd.component⟩
  rw [hd.comp_eq, ha, nerveHomotopy_id, whiskerRight_fst_assoc]

/-- Transports along an identity are natural equivalences. -/
theorem equivalent_of_id (hq : IsCoCartesianFibration q) (h : IsNaturalTransport q g (𝟙 F) a b) :
    AreNaturallyEquivalentOver q a b := by
  have e := h.start_comp
  obtain ⟨d, hd, rfl, rfl, hdc⟩ := h
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).2
    ⟨d, ⟨?_, hdc⟩, rfl, rfl⟩
  rw [hd, e, nerveHomotopy_id, whiskerRight_fst_assoc]

/-- The end of a transport can be replaced by equivalent objects. -/
theorem trans_equivalent (hq : IsCoCartesianFibration q) (h : IsNaturalTransport q g α a b)
    (hb : AreNaturallyEquivalentOver q b b') : IsNaturalTransport q g α a b' :=
  Category.comp_id α ▸ h.trans hq (of_equivalent hq h.finish_comp hb)

/-- The start of a transport can be replaced by equivalent objects. -/
theorem equivalent_trans (hq : IsCoCartesianFibration q) (h : IsNaturalTransport q g α a b)
    (ha : AreNaturallyEquivalentOver q a' a) : IsNaturalTransport q g α a' b :=
  Category.id_comp α ▸ (of_equivalent hq
    ((CatTransfer.comp_eq_of_areNaturallyEquivalentOver ha).symm.trans h.start_comp) ha).trans hq h

end IsNaturalTransport

/-- Transports with parameters restrict along functors. -/
theorem IsNaturalTransport.restrict {a b : nerve D ⊗ K ⟶ V}
    (h : IsNaturalTransport q (fst (nerve D) K) α a b) (E : D' ⥤ D) :
    IsNaturalTransport q (fst (nerve D') K) (E.whiskerLeft α) (nerveMap E ▷ K ≫ a)
      (nerveMap E ▷ K ≫ b) := by
  have := h.precomp (nerveMap E ▷ K)
  rw [whiskerRight_fst] at this
  exact this.whiskerLeft

/-- A family of functors that sends the components of a natural transformation to coCartesian edges
has transports between its values. -/
theorem isNaturalTransport_of_isCoCartesianEdge {A : nerve D ⊗ K ⟶ V} {E : D ⥤ I}
    (hA : A ≫ q = fst (nerve D) K ≫ nerveMap E) {P Q : D' ⥤ D} (θ : P ⟶ Q)
    (h : ∀ x k, IsCoCartesianEdge q (A.app (op ⦋1⦌) (ComposableArrows.mk₁ (θ.app x), K.σ 0 k))) :
    IsNaturalTransport q (fst (nerve D') K) (Functor.whiskerRight θ E) (nerveMap P ▷ K ≫ A)
      (nerveMap Q ▷ K ≫ A) := by
  let H : (nerve D' ⊗ K) ⊗ Δ[1] ⟶ nerve D ⊗ K :=
    lift (fst (nerve D') K ▷ Δ[1] ≫ nerveHomotopy θ) (fst _ Δ[1] ≫ snd (nerve D') K)
  refine ⟨H ≫ A, ?_, ?_, ?_, fun k => ?_⟩
  · rw [Category.assoc, hA, lift_fst_assoc, Category.assoc,
      nerveHomotopy_comp_nerveMap_eq_whiskerRight]
  · rw [← Category.assoc]
    refine congrArg (· ≫ A) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, lift_fst, ι₀_comp_assoc, ι₀_nerveHomotopy, whiskerRight_fst]
    · rw [Category.assoc, lift_snd, ι₀_fst_assoc, whiskerRight_snd]
  · rw [← Category.assoc]
    refine congrArg (· ≫ A) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, lift_fst, ι₁_comp_assoc, ι₁_nerveHomotopy, whiskerRight_fst]
    · rw [Category.assoc, lift_snd, ι₁_fst_assoc, whiskerRight_snd]
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    refine cast (congrArg (fun e => IsCoCartesianEdge q (A.app _ e)) (Prod.ext ?_ ?_))
      (h (nerveEquiv k.1) k.2)
    · exact (FieldTheoryResults.DefectTriple.nerveHomotopy_component θ k.1).symm
    · exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => K.map f.op k.2) (Subsingleton.elim _ _)

end InfinityCat
