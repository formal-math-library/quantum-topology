import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.SectionsEquivalence
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# The calculus of transports

For a coCartesian fibration over an arbitrary quasicategory every edge has an associated functor,
it is unique up to natural equivalence, the identity is associated to a degenerate edge, and the
functors associated to two sides of a triangle compose to one associated to the third.  So
associated functors turn equalities of composite edges into natural equivalences.

## Main results

* `InfinityCat.IsAssociatedFunctor.exists_of_isCoCartesianFibration`: existence.
* `InfinityCat.IsAssociatedFunctor.areNaturallyEquivalent`: uniqueness.
* `InfinityCat.isAssociatedFunctor_id`: degenerate edges.
* `InfinityCat.IsAssociatedFunctor.areNaturallyEquivalent_triangle`: composition.
* `InfinityCat.IsAssociatedFunctor.areNaturallyEquivalent_comp`: composition over a category.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- Every edge of the base of a coCartesian fibration has an associated functor. -/
theorem IsAssociatedFunctor.exists_of_isCoCartesianFibration (hp : IsCoCartesianFibration p)
    {s t : S _⦋0⦌} (f : Edge s t) :
    ∃ F : (fibre p s : SSet.{u}) ⟶ fibre p t, IsAssociatedFunctor p f F := by
  have hs : (fibre p s).ι ≫ p = SSet.const s := fibre_ι_comp p s
  obtain ⟨h, hhp, hh₀, hhc⟩ := hp.exists_transport_cylinder (fibre p s).ι
    (snd _ _ ≫ SSet.yonedaEquiv.symm f.edge) (by
      rw [hs, ← Category.assoc, ι₀_snd, const_comp, yonedaEquiv_symm_app_zero, f.src_eq])
  have ht : (ι₁ ≫ h) ≫ p = SSet.const t := by
    rw [Category.assoc, hhp, ← Category.assoc, ι₁_snd, const_comp, yonedaEquiv_symm_app_one,
      f.tgt_eq]
  exact ⟨Subcomplex.lift (ι₁ ≫ h) (range_le_fibre p t _ ht), h, ⟨hhp, hhc⟩, hh₀,
    (Subcomplex.lift_ι _ _).symm⟩

/-- Functors associated to one edge are naturally equivalent. -/
theorem IsAssociatedFunctor.areNaturallyEquivalent (hp : IsCoCartesianFibration p)
    {s t : S _⦋0⦌} {f f' : Edge s t} (e : f.edge = f'.edge)
    {F F' : (fibre p s : SSet.{u}) ⟶ fibre p t} (hF : IsAssociatedFunctor p f F)
    (hF' : IsAssociatedFunctor p f' F') : AreNaturallyEquivalent F F' := by
  obtain ⟨h, hh, h₀, h₁⟩ := hF
  obtain ⟨h', hh', h₀', h₁'⟩ := hF'
  exact Straightening.areNaturallyEquivalent_of_transformations hp f.tgt_eq hh
    (e ▸ hh') (h₀.trans h₀'.symm) h₁ h₁'

/-- The constant map of the interval at a vertex is the degenerate edge. -/
private theorem yonedaEquiv_const_eq {Y : SSet.{u}} (z : Y _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const z : Δ[1] ⟶ Y) = Y.σ 0 z :=
  congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => Y.map φ.op z) (Subsingleton.elim _ _)

/-- The identity of a fibre is associated to the degenerate edge. -/
theorem isAssociatedFunctor_id (hp : IsCoCartesianFibration p) (s : S _⦋0⦌) :
    IsAssociatedFunctor p (Edge.id s) (𝟙 (fibre p s : SSet.{u})) := by
  refine ⟨fst _ _ ≫ (fibre p s).ι, ⟨?_, fun k => ?_⟩, ι₀_fst_assoc _ _, ?_⟩
  · rw [Category.assoc, fibre_ι_comp, comp_const]
    have e : SSet.yonedaEquiv.symm (S.σ 0 s) = (SSet.const s : Δ[1] ⟶ S) :=
      (Equiv.symm_apply_eq _).2 (yonedaEquiv_const_eq s).symm
    rw [Edge.id_edge, e, comp_const]
  · rw [← Category.assoc, lift_fst, const_comp, yonedaEquiv_const_eq]
    exact Straightening.isCoCartesianEdge_degenerateEdge hp _
  · exact (ι₁_fst_assoc _ _).trans (Category.id_comp _).symm

/-- The functors associated to two sides of a triangle compose to one associated to the third. -/
theorem IsAssociatedFunctor.areNaturallyEquivalent_triangle [Quasicategory S]
    (hp : IsCoCartesianFibration p) {a b c : S _⦋0⦌} {f : Edge a b} {g : Edge b c}
    {h : Edge a c} (x : S _⦋2⦌) (x₂ : S.δ 2 x = f.edge) (x₀ : S.δ 0 x = g.edge)
    (x₁ : S.δ 1 x = h.edge) {F : (fibre p a : SSet.{u}) ⟶ fibre p b}
    {G : (fibre p b : SSet.{u}) ⟶ fibre p c} {H : (fibre p a : SSet.{u}) ⟶ fibre p c}
    (hF : IsAssociatedFunctor p f F) (hG : IsAssociatedFunctor p g G)
    (hH : IsAssociatedFunctor p h H) : AreNaturallyEquivalent (F ≫ G) H := by
  obtain ⟨kF, ⟨kFp, kFc⟩, kF₀, kF₁⟩ := hF
  obtain ⟨kG, ⟨kGp, kGc⟩, kG₀, kG₁⟩ := hG
  obtain ⟨kH, hkH, kH₀, kH₁⟩ := hH
  have := hp.1
  let K : SSet.{u} := fibre p a
  have hb : ι₁ ≫ kF = ι₀ ≫ F ▷ Δ[1] ≫ kG := by rw [kF₁, ι₀_comp_assoc, kG₀]
  have hface : ∀ i, K ◁ SSet.stdSimplex.δ i ≫ snd K Δ[2] ≫ SSet.yonedaEquiv.symm x =
      snd K Δ[1] ≫ SSet.yonedaEquiv.symm (S.δ i x) := fun i => by
    rw [whiskerLeft_snd_assoc]
    refine congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain ⟨σ, hσ₂, hσ₀, hσp⟩ := exists_prism_over (q := p) kF (F ▷ Δ[1] ≫ kG) hb
    (snd K Δ[2] ≫ SSet.yonedaEquiv.symm x)
    ((hface 2).trans ((congrArg (fun e => snd K Δ[1] ≫ SSet.yonedaEquiv.symm e) x₂).trans
      kFp.symm))
    ((hface 0).trans ((congrArg (fun e => snd K Δ[1] ≫ SSet.yonedaEquiv.symm e) x₀).trans
      (by rw [Category.assoc, kGp, whiskerRight_snd_assoc])))
  refine Straightening.areNaturallyEquivalent_of_transformations hp h.tgt_eq
    (G := K ◁ SSet.stdSimplex.δ 1 ≫ σ) (G' := kH) ⟨?_, fun k => ?_⟩ hkH ?_ ?_ kH₁
  · rw [Category.assoc, hσp]
    exact (hface 1).trans (congrArg (fun e => snd K Δ[1] ≫ SSet.yonedaEquiv.symm e) x₁)
  · let t : X _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3,
        X.δ i t = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ SSet.stdSimplex.δ i ≫ σ) :=
      fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), SSet.stdSimplex.yonedaEquiv_δ_comp]
    have hlong := IsCoCartesianEdge.long_of_triangle hp.1 t
      (by rw [face, hσ₂]; exact kFc k)
      (by rw [face, hσ₀, lift_whiskerRight_assoc, const_comp]; exact kGc _)
    rwa [face] at hlong
  · refine Eq.trans ?_ (kF₀.trans kH₀.symm)
    rw [← hσ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp [K]) ?_)
    ext d y
    exact SSet.stdSimplex.ext _ _ fun l => rfl
  · rw [Category.assoc, ← kG₁, ← ι₁_comp_assoc, ← hσ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp [K]) ?_)
    ext d y
    exact SSet.stdSimplex.ext _ _ fun l => rfl

section Category

variable {C : Type max u v} [Category.{v} C] {E : SSet.{max u v}} {p : E ⟶ nerve C}

/-- Transport along two morphisms in succession is transport along their composite. -/
theorem IsAssociatedFunctor.areNaturallyEquivalent_comp (hp : IsCoCartesianFibration p)
    {x y z : C} {φ : x ⟶ y} {ψ : y ⟶ z} {χ : x ⟶ z} (hχ : φ ≫ ψ = χ)
    {F : (fibre p (nerveEquiv.symm x) : SSet.{max u v}) ⟶ fibre p (nerveEquiv.symm y)}
    {G : (fibre p (nerveEquiv.symm y) : SSet.{max u v}) ⟶ fibre p (nerveEquiv.symm z)}
    {H : (fibre p (nerveEquiv.symm x) : SSet.{max u v}) ⟶ fibre p (nerveEquiv.symm z)}
    (hF : IsAssociatedFunctor p (nerve.edgeMk φ) F)
    (hG : IsAssociatedFunctor p (nerve.edgeMk ψ) G)
    (hH : IsAssociatedFunctor p (nerve.edgeMk χ) H) : AreNaturallyEquivalent (F ≫ G) H := by
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff φ ψ χ).2 hχ
  exact hF.areNaturallyEquivalent_triangle hp c.simplex c.d₂ c.d₀ c.d₁ hG hH

end Category

end InfinityCat
