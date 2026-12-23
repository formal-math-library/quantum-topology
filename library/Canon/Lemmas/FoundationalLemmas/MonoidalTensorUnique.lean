import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.InfinityCat.CechNerveEquivalence

/-!
# Uniqueness of the tensor product and of the unit object

In a monoidal infinity-category `p : C ⟶ N(Δᵒᵖ)` the tensor product is one functor up to natural
equivalence and the unit is one object up to equivalence, whichever associated functors and
whichever inverse of the Segal equivalence are chosen; both predicates are closed under
equivalence, and the tensor product with a unit object is the identity on either side.

## Main results

* `FoundationalLemmas.MonoidalTensor.isMonoidalProduct_iff_areNaturallyEquivalent`
* `FoundationalLemmas.MonoidalTensor.isMonoidalUnit_iff_exists_isInvertibleEdge`
* `FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_unit_left`
* `FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_unit_right`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  Limits InfinityCat

namespace FoundationalLemmas.MonoidalTensor

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- Any two maps into the fibre over `[0]` of a monoidal infinity-category are naturally
equivalent: the Segal condition makes that fibre equivalent to an empty product. -/
theorem areNaturallyEquivalent_to_pt_zero (hp : IsDeltaMonoidal 1 p)
    {K : SSet.{u}} (a b : K ⟶ (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})) :
    AreNaturallyEquivalent a b := by
  have := hp.isCoCartesianFibration.1
  obtain ⟨F, -, -, -, G, h₁, -⟩ := hp.segal fun _ => ⦋0⦌
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  have ha := h₁.comp_left a
  have hb := h₁.comp_left b
  rw [Category.comp_id] at ha hb
  rw [show a ≫ Pi.lift F ≫ G = b ≫ Pi.lift F ≫ G by
    rw [← Category.assoc, ← Category.assoc,
      show a ≫ Pi.lift F = b ≫ Pi.lift F from Pi.hom_ext _ _ isEmptyElim]] at ha
  exact ha.trans hb.symm

section Product

variable {T T' : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
    (deltaUnderlying 1 p : SSet.{u})}

/-- Any two tensor products of a monoidal infinity-category are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isMonoidalProduct (h : IsMonoidalProduct p T)
    (h' : IsMonoidalProduct p T') :
    AreNaturallyEquivalent T T' := by
  obtain ⟨hp, F₀, F₁, D, G, h₀, h₁, hD, -, hε, hT⟩ := h
  obtain ⟨-, F₀', F₁', D', G', h₀', h₁', hD', hη', -, hT'⟩ := h'
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have hF := (h₀.areNaturallyEquivalent hc rfl h₀').prod_lift
    (h₁.areNaturallyEquivalent hc rfl h₁')
  have hG : AreNaturallyEquivalent G G' := by
    have e₁ := hη'.comp_left G
    rw [Category.comp_id] at e₁
    have e₂ := (hF.comp_left G).comp_right G'
    have e₃ := hε.comp_right G'
    rw [Category.assoc, Category.assoc] at e₂
    rw [Category.assoc, Category.id_comp] at e₃
    exact e₁.trans (e₂.symm.trans e₃)
  exact hT.symm.trans (((hG.comp_right D).trans
    ((hD.areNaturallyEquivalent hc rfl hD').comp_left G')).trans hT')

/-- A functor naturally equivalent to a tensor product is a tensor product. -/
theorem isMonoidalProduct_of_areNaturallyEquivalent (h : IsMonoidalProduct p T)
    (e : AreNaturallyEquivalent T T') :
    IsMonoidalProduct p T' := by
  obtain ⟨hp, F₀, F₁, D, G, h₀, h₁, hD, hη, hε, hT⟩ := h
  have := hp.isCoCartesianFibration.1
  exact ⟨hp, F₀, F₁, D, G, h₀, h₁, hD, hη, hε, hT.trans e⟩

end Product

/-- Given one tensor product, the tensor products are exactly the functors naturally equivalent
to it. -/
theorem isMonoidalProduct_iff_areNaturallyEquivalent
    {T T' : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u})} (h : IsMonoidalProduct p T) :
    IsMonoidalProduct p T' ↔ AreNaturallyEquivalent T T' :=
  ⟨areNaturallyEquivalent_of_isMonoidalProduct h, isMonoidalProduct_of_areNaturallyEquivalent h⟩

section Unit

variable {x x' : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌}

/-- The constant maps at the values of two associated functors of `[1] → [0]` are naturally
equivalent. -/
theorem areNaturallyEquivalent_unitValues (hp : IsDeltaMonoidal 1 p)
    {U U' : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u})}
    (hU : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (hU' : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.σ 0)) U') {K : SSet.{u}}
    (y y' : K ⟶ (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})) :
    AreNaturallyEquivalent (y ≫ U) (y' ≫ U') := by
  have := hp.isCoCartesianFibration.1
  exact ((hU.areNaturallyEquivalent hp.isCoCartesianFibration rfl hU').comp_left y).trans
    ((areNaturallyEquivalent_to_pt_zero hp y y').comp_right U')

/-- Any two unit objects of a monoidal infinity-category are joined by an invertible edge. -/
theorem exists_isInvertibleEdge_of_isMonoidalUnit (h : IsMonoidalUnit p x)
    (h' : IsMonoidalUnit p x') :
    ∃ e : Edge x x', IsInvertibleEdge e := by
  obtain ⟨hp, U, y, f, hU, hf⟩ := h
  obtain ⟨-, U', y', f', hU', hf'⟩ := h'
  have := hp.isCoCartesianFibration.1
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_unitValues hp hU hU'
    (SSet.const (X := Δ[0]) y) (SSet.const y')).exists_edge (stdSimplex.obj₀Equiv.symm 0)
  rw [isInvertibleEdge_iff_isIso_class] at hf
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk f hf
  have hinv : IsInvertibleEdge I.inv := ⟨f, f, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  have key : ∀ (z : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌)
      (V : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u})),
      (SSet.const (X := (Δ[0] : SSet.{u})) z ≫ V).app _ (stdSimplex.obj₀Equiv.symm 0) =
        V.app _ z := fun z V => congrArg (V.app _) (const_app_zero _ _)
  obtain ⟨e', he'⟩ : ∃ e' : Edge (U.app _ y) (U'.app _ y'), IsInvertibleEdge e' := by
    rw [← key y U, ← key y' U']
    exact ⟨e, he⟩
  obtain ⟨g, hg⟩ := exists_isInvertibleEdge_composite hinv he'
  exact exists_isInvertibleEdge_composite hg hf'

/-- An object joined to a unit object by an invertible edge is a unit object. -/
theorem isMonoidalUnit_of_isInvertibleEdge (h : IsMonoidalUnit p x)
    {e : Edge x x'} (he : IsInvertibleEdge e) :
    IsMonoidalUnit p x' := by
  obtain ⟨hp, U, y, f, hU, hf⟩ := h
  have := hp.isCoCartesianFibration.1
  obtain ⟨g, hg⟩ := exists_isInvertibleEdge_composite hf he
  exact ⟨hp, U, y, g, hU, hg⟩

end Unit

/-- Given one unit object, the unit objects are exactly the objects joined to it by an
invertible edge. -/
theorem isMonoidalUnit_iff_exists_isInvertibleEdge
    {x x' : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (h : IsMonoidalUnit p x) :
    IsMonoidalUnit p x' ↔ ∃ e : Edge x x', IsInvertibleEdge e :=
  ⟨exists_isInvertibleEdge_of_isMonoidalUnit h,
    fun ⟨_, he⟩ => isMonoidalUnit_of_isInvertibleEdge h he⟩

/-- A natural equivalence with the constant map at the source of an invertible edge extends to
one with the constant map at its target. -/
theorem areNaturallyEquivalent_const_of_isInvertibleEdge {X K : SSet.{u}} {a b : X _⦋0⦌}
    {e : Edge a b} (he : IsInvertibleEdge e) :
    AreNaturallyEquivalent (SSet.const a : K ⟶ X) (SSet.const b) := by
  refine ⟨snd _ _ ≫ SSet.yonedaEquiv.symm e.edge, ?_, ?_, fun k => ?_⟩
  · rw [ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero, e.src_eq]
  · rw [ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one, e.tgt_eq]
  · refine isInvertibleEdge_of_edge_eq (f := e) ?_ he
    rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    rfl

/-- Functors associated to the edges of two maps of `Δ` in succession compose to one associated to
the edge of their composite. -/
theorem areNaturallyEquivalent_edgeOf_comp (hp : IsCoCartesianFibration p)
    {a b c : SimplexCategory} {φ : b ⟶ a} {ψ : c ⟶ b}
    {F : (fibre p (NDelta.pt fun _ => a) : SSet.{u}) ⟶ fibre p (NDelta.pt fun _ => b)}
    {G : (fibre p (NDelta.pt fun _ => b) : SSet.{u}) ⟶ fibre p (NDelta.pt fun _ => c)}
    {H : (fibre p (NDelta.pt fun _ => a) : SSet.{u}) ⟶ fibre p (NDelta.pt fun _ => c)}
    (hF : IsAssociatedFunctor p (NDelta.edgeOf φ) F)
    (hG : IsAssociatedFunctor p (NDelta.edgeOf ψ) G)
    {χ : c ⟶ a} (hχ : ψ ≫ φ = χ) (hH : IsAssociatedFunctor p (NDelta.edgeOf χ) H) :
    AreNaturallyEquivalent (F ≫ G) H := by
  subst hχ
  exact IsAssociatedFunctor.areNaturallyEquivalent_comp hp rfl hF hG hH

/-- A functor associated to a map followed by one associated to a retraction of it is naturally
equivalent to the identity. -/
theorem areNaturallyEquivalent_id_of_retraction
    (hp : IsCoCartesianFibration p) {a b : SimplexCategory} {φ : b ⟶ a} {ψ : a ⟶ b}
    {F : (fibre p (NDelta.pt fun _ => a) : SSet.{u}) ⟶ fibre p (NDelta.pt fun _ => b)}
    {G : (fibre p (NDelta.pt fun _ => b) : SSet.{u}) ⟶ fibre p (NDelta.pt fun _ => a)}
    (hF : IsAssociatedFunctor p (NDelta.edgeOf φ) F)
    (hG : IsAssociatedFunctor p (NDelta.edgeOf ψ) G)
    (h : ψ ≫ φ = 𝟙 a) : AreNaturallyEquivalent (F ≫ G) (𝟙 _) := by
  refine areNaturallyEquivalent_edgeOf_comp hp hF hG h ?_
  rw [show NDelta.edgeOf.{u} (𝟙 a) = Edge.id (NDelta.pt fun _ : Fin 1 => a) from nerve.edgeMk_id _]
  exact isAssociatedFunctor_id hp _

section UnitLaws

variable {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
    (deltaUnderlying 1 p : SSet.{u})} {x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌}

/-- Tensoring with a unit object on the left is naturally equivalent to the identity. -/
theorem areNaturallyEquivalent_unit_left (hT : IsMonoidalProduct p T) (hx : IsMonoidalUnit p x) :
    AreNaturallyEquivalent (lift (SSet.const x) (𝟙 _) ≫ T) (𝟙 _) := by
  obtain ⟨-, U, y, f, hU, hf⟩ := hx
  obtain ⟨hp, F₀, F₁, D, G, hF₀, hF₁, hD, hη, -, hGD⟩ := hT
  have hc := hp.isCoCartesianFibration
  have := hc.1
  replace hF₀ : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.mkOfSucc (0 : Fin 2))) F₀ :=
    hF₀
  replace hF₁ : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.mkOfSucc (1 : Fin 2))) F₁ :=
    hF₁
  obtain ⟨W, hW⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} (SimplexCategory.σ (0 : Fin 2) : ⦋2⦌ ⟶ ⦋1⦌))
  obtain ⟨R, hR⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌))
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} ((SimplexCategory.σ (0 : Fin 1) : ⦋1⦌ ⟶ ⦋0⦌) ≫
      (SimplexCategory.δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)))
  have h₀ : AreNaturallyEquivalent (W ≫ F₀) (SSet.const x) :=
    ((areNaturallyEquivalent_edgeOf_comp hc hW hF₀
      (by ext i : 3; fin_cases i <;> rfl) hH).trans
      ((areNaturallyEquivalent_edgeOf_comp hc hR hU rfl hH).symm.trans
        ((areNaturallyEquivalent_to_pt_zero hp R (SSet.const y)).comp_right U))).trans
      (by rw [const_comp]; exact areNaturallyEquivalent_const_of_isInvertibleEdge hf)
  have h₁ : AreNaturallyEquivalent (W ≫ F₁) (𝟙 _) :=
    areNaturallyEquivalent_id_of_retraction hc hW hF₁
      (by ext i : 3; fin_cases i <;> rfl)
  have h₂ : AreNaturallyEquivalent (W ≫ D) (𝟙 _) :=
    areNaturallyEquivalent_id_of_retraction hc hW hD
      (by ext i : 3; fin_cases i <;> rfl)
  have k₁ := (h₀.prod_lift h₁).comp_right T
  have k₂ := (hη.comp_left W).comp_right D
  have k₃ := hGD.comp_left (W ≫ lift F₀ F₁)
  simp only [Category.assoc, comp_lift, comp_lift_assoc, Category.comp_id]
    at k₁ k₂ k₃
  exact k₁.symm.trans (k₃.symm.trans (k₂.symm.trans h₂))

/-- Tensoring with a unit object on the right is naturally equivalent to the identity. -/
theorem areNaturallyEquivalent_unit_right (hT : IsMonoidalProduct p T) (hx : IsMonoidalUnit p x) :
    AreNaturallyEquivalent (lift (𝟙 _) (SSet.const x) ≫ T) (𝟙 _) := by
  obtain ⟨-, U, y, f, hU, hf⟩ := hx
  obtain ⟨hp, F₀, F₁, D, G, hF₀, hF₁, hD, hη, -, hGD⟩ := hT
  have hc := hp.isCoCartesianFibration
  have := hc.1
  replace hF₀ : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.mkOfSucc (0 : Fin 2))) F₀ :=
    hF₀
  replace hF₁ : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.mkOfSucc (1 : Fin 2))) F₁ :=
    hF₁
  obtain ⟨W, hW⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} (SimplexCategory.σ (1 : Fin 2) : ⦋2⦌ ⟶ ⦋1⦌))
  obtain ⟨R, hR⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌))
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} ((SimplexCategory.σ (0 : Fin 1) : ⦋1⦌ ⟶ ⦋0⦌) ≫
      (SimplexCategory.δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)))
  have h₁ : AreNaturallyEquivalent (W ≫ F₁) (SSet.const x) :=
    ((areNaturallyEquivalent_edgeOf_comp hc hW hF₁
      (by ext i : 3; fin_cases i <;> rfl) hH).trans
      ((areNaturallyEquivalent_edgeOf_comp hc hR hU rfl hH).symm.trans
        ((areNaturallyEquivalent_to_pt_zero hp R (SSet.const y)).comp_right U))).trans
      (by rw [const_comp]; exact areNaturallyEquivalent_const_of_isInvertibleEdge hf)
  have h₀ : AreNaturallyEquivalent (W ≫ F₀) (𝟙 _) :=
    areNaturallyEquivalent_id_of_retraction hc hW hF₀
      (by ext i : 3; fin_cases i <;> rfl)
  have h₂ : AreNaturallyEquivalent (W ≫ D) (𝟙 _) :=
    areNaturallyEquivalent_id_of_retraction hc hW hD
      (by ext i : 3; fin_cases i <;> rfl)
  have k₁ := (h₀.prod_lift h₁).comp_right T
  have k₂ := (hη.comp_left W).comp_right D
  have k₃ := hGD.comp_left (W ≫ lift F₀ F₁)
  simp only [Category.assoc, comp_lift, comp_lift_assoc, Category.comp_id]
    at k₁ k₂ k₃
  exact k₁.symm.trans (k₃.symm.trans (k₂.symm.trans h₂))

end UnitLaws

end FoundationalLemmas.MonoidalTensor
