import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Generation.ClosedClasses
import Canon.Lemmas.InfinityCat.Generation.ClosureImage
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.Stable.FibreSuspension
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure

/-!
# Full subcategories closed under colimits and desuspension are stable

A set of objects of a stable ∞-category that is closed under small colimits and desuspension
spans a stable full subcategory: it contains a zero object and cofibres as colimits, and a fibre
is the desuspension of a cofibre.  The small colimit closure of a set of objects is closed under
desuspension as soon as it contains the desuspensions of the set, as suspension is an equivalence.

See more: Lurie, *Higher algebra*, Lemma 1.1.3.3.

## Main results

* `InfinityCat.isStableCategory_of_desuspension`: the criterion.
* `InfinityCat.Generation.isStableCategory_fullSubcomplex`: the case of a closure.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- **A full subcategory closed under colimits and desuspension is stable.** -/
theorem isStableCategory_of_desuspension (hC : IsStableCategory C) {Q : Set (C _⦋0⦌)}
    (hQ : IsClosedUnderSmallColimits.{w} C Q)
    (hdes : ∀ x ∈ Q, ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      diagramVertex s ∈ (suspensionDiagrams C).obj (op ⦋0⦌) ∧
      s.app _ (unitSquareVertex 0 0) ∈ Q ∧
      Nonempty (hoObj (s.app _ (unitSquareVertex 1 1)) ≅ hoObj x)) :
    IsStableCategory (fullSubcomplex C Q : SSet.{u}) := by
  have := hC.quasicategory
  have hP : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌),
      IsColimitCocone h x → (∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ Q) → x ∈ Q := fun K hK h x hh hk => by
    obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
    rw [← hc, ← hx] at hh
    exact hx ▸ hQ K hK _ c hk hh.sset
  have hiso : ∀ {x y : C _⦋0⦌}, (hoObj x ≅ hoObj y) → x ∈ Q → y ∈ Q := fun i hx =>
    StableGeneration.prop_of_iso hP i hx
  have hcof : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ Q → z.app _ (unitSquareVertex 1 0) ∈ Q →
      z.app _ (unitSquareVertex 0 1) ∈ Q → z.app _ (unitSquareVertex 1 1) ∈ Q :=
    fun z hz h₁ h₂ h₃ => StableGeneration.prop_of_isPushoutSquare hP hz h₁ h₂ h₃
  obtain ⟨v, hv⟩ := hC.exists_zero
  have hv₀ : v ∈ Q := by
    let K : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
    have : IsEmpty (K _⦋0⦌) := ⟨fun k => k.2⟩
    have hK : ∀ n, Small.{w} (K.obj n) := fun n =>
      have : IsEmpty (K.obj n) := ⟨fun k => k.2⟩
      small_subsingleton _
    exact hP K hK (SSet.const v) v ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ v).2
      (isStronglyInitial_of_isHomInitial hv.1)) fun k => (IsEmpty.false k).elim
  have hzero : ∀ z, IsZeroVertex C z → z ∈ Q := fun z hz => by
    obtain ⟨i⟩ := nonempty_iso_of_isZeroVertex hv hz
    exact hiso i hv₀
  refine isStableCategory_fullSubcomplex hC ⟨v, hv₀, hv⟩ hiso
    (fun z hz hzp h₁ h₂ => hcof z hzp h₁ h₂ (hzero _ hz)) fun z hz hzp h₁ h₂ => ?_
  obtain ⟨r, s, hr₀, hr, hr₁, hr₂, hs, hs₀, hs₁⟩ := exists_suspensionSquare_of_nullPushout hC z hz
    ((isPullbackSquare_iff_isPushoutSquare hC z hz).1 hzp)
  have hW : r.app _ (unitSquareVertex 1 1) ∈ Q :=
    hcof r hr (hr₁ ▸ h₁) (hr₂ ▸ h₂) (hzero _ hr₀)
  obtain ⟨s', hs', hs'Q, ⟨e⟩⟩ := hdes _ hW
  obtain ⟨i⟩ := nonempty_iso_of_suspension hC hs' hs (e ≪≫ eqToIso (congrArg hoObj hs₁.symm))
  exact hs₀ ▸ hiso i hs'Q

namespace Generation

/-- **A small colimit closure that contains the desuspensions of the generators is stable.** -/
theorem isStableCategory_fullSubcomplex (hC : IsStableCategory C) {G : Set (C _⦋0⦌)}
    (hG : ∀ g ∈ G, ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      diagramVertex s ∈ (suspensionDiagrams C).obj (op ⦋0⦌) ∧
      s.app _ (unitSquareVertex 0 0) ∈ smallColimitClosure.{w} C G ∧
      Nonempty (hoObj (s.app _ (unitSquareVertex 1 1)) ≅ hoObj g)) :
    IsStableCategory (fullSubcomplex C (smallColimitClosure.{w} C G) : SSet.{u}) := by
  have := hC.quasicategory
  have hS₁ := isEquivalence_suspensionLastCorner hC
  have hS₀ := isEquivalence_suspensionFirstCorner_of_stable hC
  obtain ⟨hX, -, L, h₁, h₂⟩ := id hS₁
  obtain ⟨η⟩ := h₂.nonempty_iso_hoFunctor
  have hL : IsEquivalence L := ⟨inferInstance, hX, _, h₂.symm, h₁.symm⟩
  have := hX
  let Ω : C ⟶ C := L ≫ (suspensionDiagrams C).ι ≫ SSet.evalAt C (unitSquareVertex.{u} 0 0)
  have hΩ : SSet.PreservesSmallColimits.{w} Ω := (hL.comp hS₀).preservesSmallColimits
  -- the square of `Ω x` is a suspension square that ends at `x`
  have hsq : ∀ x : C _⦋0⦌, ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      diagramVertex s ∈ (suspensionDiagrams C).obj (op ⦋0⦌) ∧
      s.app _ (unitSquareVertex 0 0) = Ω.app _ x ∧
      Nonempty (hoObj (s.app _ (unitSquareVertex 1 1)) ≅ hoObj x) := fun x => by
    have hv : diagramVertex (homOfVertex (L.app _ x).1) = (L.app _ x).1 :=
      (homVertexEquiv _ C).apply_symm_apply _
    refine ⟨homOfVertex (L.app _ x).1, Set.mem_of_eq_of_mem hv (L.app _ x).2, ?_,
      ⟨eqToIso (congrArg hoObj ?_) ≪≫ η.app (hoObj x)⟩⟩ <;>
    exact (evalAt_app_diagramVertex _ _).symm.trans (congrArg _ hv)
  refine isStableCategory_of_desuspension hC isClosedUnderSmallColimits_smallColimitClosure
    fun x hx => ?_
  obtain ⟨s, hs, hs₀, hs₁⟩ := hsq x
  refine ⟨s, hs, hs₀ ▸ app_mem_smallColimitClosure hΩ (fun g hg => ?_) hx, hs₁⟩
  obtain ⟨t, ht, htG, ⟨e⟩⟩ := hG g hg
  obtain ⟨t', ht', ht₀, ⟨e'⟩⟩ := hsq g
  obtain ⟨i⟩ := nonempty_iso_of_suspension hC ht ht' (e ≪≫ e'.symm)
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq i.hom
  exact ht₀ ▸ isReplete_smallColimitClosure f
    ((isInvertibleEdge_iff_isIso_class f).2 (hf ▸ i.isIso_hom)) htG

end Generation

end InfinityCat
