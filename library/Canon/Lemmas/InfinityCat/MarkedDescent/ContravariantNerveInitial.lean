import Canon.Lemmas.InfinityCat.LeftAnodyneDescent
import Canon.Lemmas.InfinityCat.InitialSectionAnodyne
import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerve
import Canon.Lemmas.InfinityCat.MarkedFamiliesLocal

/-!
# Sections of contravariant relative nerves through initial vertices

A vertex of the contravariant relative nerve of `P` whose value is strongly initial in `P i` is
initial over the projection to the index category.  So a choice of initial vertices gives a left
anodyne section of the projection.

## Main results

* `InfinityCat.relativeContravariantNerve.exists_extension_of_first`: extensions at the first
  vertex.
* `InfinityCat.relativeContravariantNerve.isInitialOver_proj`.
* `InfinityCat.relativeContravariantNerve.exists_section_descends`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.relativeContravariantNerve

variable {I : Type u} [SmallCategory I] {P : Iᵒᵖ ⥤ SSet.{u}}

/-- The value of a simplex at the whole of it, moved along an equality of first objects. -/
noncomputable def firstValue {k : SimplexCategory} (s : ContravariantNerveSimplex P k) {j : I}
    (h : s.chain.obj 0 = j) : (P.obj (op j)).obj (op k) :=
  (P.map (eqToHom h.symm).op).app (op k) (s.family k (𝟙 k))

/-- The value is the whole family's, moved. -/
theorem firstValue_heq {k : SimplexCategory} (s : ContravariantNerveSimplex P k) {j : I}
    (h : s.chain.obj 0 = j) : firstValue s h ≍ s.family k (𝟙 k) :=
  map_eqToHom_heq P h _

/-- A component is the value of a face. -/
theorem family_eq_firstValue {n k : SimplexCategory} (s : ContravariantNerveSimplex P n)
    (θ : k ⟶ n) (t : ContravariantNerveSimplex P k)
    (ht : t = (relativeContravariantNerve P).map θ.op s)
    (h : t.chain.obj 0 = s.chain.obj (θ.toOrderHom 0)) : s.family k θ = firstValue t h := by
  subst ht
  refine eq_of_heq (HEq.trans ?_ (map_eqToHom_heq P h _).symm)
  exact congr_arg_heq (s.family k) (Category.id_comp θ).symm

/-- Transitions compose. -/
theorem map_transition {m : ℕ} (c : ComposableArrows I m) {i j l : Fin (m + 1)} (hij : i ≤ j)
    (hjl : j ≤ l) {k : SimplexCategoryᵒᵖ} (y : (P.obj (op (c.obj l))).obj k) :
    (P.map (c.map (homOfLE (hij.trans hjl))).op).app k y =
      (P.map (c.map (homOfLE hij)).op).app k ((P.map (c.map (homOfLE hjl)).op).app k y) := by
  rw [← homOfLE_comp hij hjl, c.map_comp, op_comp, P.map_comp]
  rfl

/-- The transition from the first object to itself changes nothing. -/
theorem map_transition_zero_heq {m : ℕ} (c : ComposableArrows I m) {j : Fin (m + 1)} (hj : j = 0)
    {k : SimplexCategoryᵒᵖ} (y : (P.obj (op (c.obj j))).obj k) :
    (P.map (c.map (homOfLE (Fin.zero_le j))).op).app k y ≍ y := by
  subst hj
  rw [show homOfLE _ = 𝟙 (0 : Fin (m + 1)) from Subsingleton.elim _ _, c.map_id, op_id, P.map_id]
  rfl

/-- An operator outside the boundary takes the first vertex to the first. -/
theorem apply_zero_of_notMem_boundary {m : ℕ} {k : SimplexCategory} {θ : k ⟶ ⦋m⦌}
    (h : stdSimplex.objEquiv.symm θ ∉ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj (op k)) :
    θ.toOrderHom 0 = 0 := by
  obtain ⟨k⟩ := k
  rw [mem_boundary_iff_notMem_range] at h
  push Not at h
  obtain ⟨a, ha⟩ := h 0
  exact le_antisymm ((θ.toOrderHom.monotone (Fin.zero_le a)).trans ha.le) (Fin.zero_le _)

/-- Moving the value of a face back to the first object. -/
theorem map_firstValue {n : SimplexCategory} (c : ComposableArrows I n.len) {k l : SimplexCategory}
    (θ : k ⟶ n) (ψ : l ⟶ k) (s : ContravariantNerveSimplex P k)
    (t : ContravariantNerveSimplex P l) (hs : s.chain = c.whiskerLeft θ.toOrderHom.monotone.functor)
    (ht : t = (relativeContravariantNerve P).map ψ.op s)
    (h : t.chain.obj 0 = c.obj (θ.toOrderHom (ψ.toOrderHom 0))) :
    (P.map (c.map (homOfLE (θ.toOrderHom.monotone (Fin.zero_le (ψ.toOrderHom 0))))).op).app (op l)
        (firstValue t h) =
      (P.obj (op (c.obj (θ.toOrderHom 0)))).map ψ.op
        (firstValue s (Functor.congr_obj hs 0)) := by
  subst ht
  obtain ⟨d, fam, hfam⟩ := s
  dsimp only at hs
  subst hs
  have hc := hfam k l ψ (𝟙 k)
  refine Eq.trans ?_ (hc.trans ?_)
  · refine congrArg _ ?_
    refine eq_of_heq ((map_eqToHom_heq P h _).trans ?_)
    exact congr_arg_heq (fam l) ((Category.id_comp ψ).trans (Category.comp_id ψ).symm)
  · refine congrArg ((P.obj _).map ψ.op) ?_
    exact (eq_of_heq (map_eqToHom_heq P rfl (fam k (𝟙 k)))).symm

/-- **Extensions at the first vertex.** A lifting problem for the projection against a subcomplex
of a simplex that contains all the simplices missing the first vertex has a solution as soon as
the values pushed to the first object extend. -/
theorem exists_extension_of_first {n : ℕ} {A : (Δ[n] : SSet.{u}).Subcomplex}
    (hA : ∀ {k : SimplexCategory} {θ : k ⟶ ⦋n⦌},
      stdSimplex.objEquiv.symm θ ∉ A.obj (op k) → θ.toOrderHom 0 = 0)
    (σ : (A : SSet.{u}) ⟶ relativeContravariantNerve P) (τ : Δ[n] ⟶ nerve I)
    (hστ : σ ≫ proj P = A.ι ≫ τ)
    (hfill : ∀ β : (A : SSet.{u}) ⟶
        P.obj (op ((show ComposableArrows I n from SSet.yonedaEquiv τ).obj 0)),
      (∀ (k : SimplexCategory) (a : (A : SSet.{u}).obj (op k)),
        (stdSimplex.objEquiv a.1).toOrderHom 0 = 0 →
          β.app (op k) a ≍ (show ContravariantNerveSimplex P k from σ.app (op k) a).family k (𝟙 k)) →
      ∃ x, A.ι ≫ x = β) :
    ∃ L : Δ[n] ⟶ relativeContravariantNerve P, A.ι ≫ L = σ ∧ L ≫ proj P = τ := by
  classical
  let c : ComposableArrows I n := SSet.yonedaEquiv τ
  let S : ∀ {k : SimplexCategory} (a : (A : SSet.{u}).obj (op k)), ContravariantNerveSimplex P k :=
    fun {k} a => σ.app (op k) a
  have hS : ∀ {k : SimplexCategory} (a : (A : SSet.{u}).obj (op k)),
      (S a).chain = c.whiskerLeft (stdSimplex.objEquiv a.1).toOrderHom.monotone.functor := by
    intro k a
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hστ (op k)) a).trans ?_
    refine (congrArg (τ.app (op k)) ?_).trans (NatTrans.naturality_apply τ
      (stdSimplex.objEquiv a.1).op (stdSimplex.objEquiv.symm (𝟙 _)))
    exact stdSimplex.objEquiv.injective (Category.comp_id _).symm
  let W : ∀ {k : SimplexCategory} (θ : k ⟶ ⦋n⦌)
      (_ : stdSimplex.objEquiv.symm θ ∈ A.obj (op k)),
      (P.obj (op (c.obj (θ.toOrderHom 0)))).obj (op k) := fun θ h =>
    firstValue (S ⟨_, h⟩) ((Functor.congr_obj (hS ⟨_, h⟩) 0).trans rfl)
  have hmem : ∀ {k l : SimplexCategory} {θ : k ⟶ ⦋n⦌} (ψ : l ⟶ k),
      stdSimplex.objEquiv.symm θ ∈ A.obj (op k) →
        stdSimplex.objEquiv.symm (ψ ≫ θ) ∈ A.obj (op l) := fun ψ h => A.map ψ.op h
  have hnat : ∀ {k l : SimplexCategory} (θ : k ⟶ ⦋n⦌) (ψ : l ⟶ k)
      (h : stdSimplex.objEquiv.symm θ ∈ A.obj (op k)),
      S ⟨_, hmem ψ h⟩ = (relativeContravariantNerve P).map ψ.op (S ⟨_, h⟩) := fun θ ψ h =>
    NatTrans.naturality_apply σ ψ.op ⟨_, h⟩
  have hW : ∀ {k l : SimplexCategory} (θ : k ⟶ ⦋n⦌) (ψ : l ⟶ k)
      (h : stdSimplex.objEquiv.symm θ ∈ A.obj (op k)),
      (P.map (c.map (homOfLE (θ.toOrderHom.monotone (Fin.zero_le (ψ.toOrderHom 0))))).op).app
          (op l) (W (ψ ≫ θ) (hmem ψ h)) =
        (P.obj (op (c.obj (θ.toOrderHom 0)))).map ψ.op (W θ h) := fun θ ψ h =>
    map_firstValue c θ ψ _ _ (hS ⟨_, h⟩) (hnat θ ψ h) _
  let P₀ : SSet.{u} := P.obj (op (c.obj 0))
  let push : ∀ {k : SimplexCategory} (θ : k ⟶ ⦋n⦌),
      (P.obj (op (c.obj (θ.toOrderHom 0)))).obj (op k) → P₀.obj (op k) := fun {k} θ =>
    (P.map (c.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))).op).app (op k)
  have hpush : ∀ {k l : SimplexCategory} (θ : k ⟶ ⦋n⦌) (ψ : l ⟶ k)
      (y : (P.obj (op (c.obj (θ.toOrderHom 0)))).obj (op k))
      (y' : (P.obj (op (c.obj ((ψ ≫ θ).toOrderHom 0)))).obj (op l)),
      (P.map (c.map (homOfLE (θ.toOrderHom.monotone (Fin.zero_le (ψ.toOrderHom 0))))).op).app
          (op l) y' = (P.obj (op (c.obj (θ.toOrderHom 0)))).map ψ.op y →
        push (ψ ≫ θ) y' = P₀.map ψ.op (push θ y) := by
    intro k l θ ψ y y' hy
    refine Eq.trans ?_ ((congrArg _ hy).trans (NatTrans.naturality_apply
      (P.map (c.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))).op) ψ.op y))
    exact map_transition c (Fin.zero_le (θ.toOrderHom 0))
      (θ.toOrderHom.monotone (Fin.zero_le (ψ.toOrderHom 0))) y'
  let β : (A : SSet.{u}) ⟶ P₀ :=
    { app := fun k => ↾fun a => push (stdSimplex.objEquiv a.1)
        (W (stdSimplex.objEquiv a.1) (by rw [Equiv.symm_apply_apply]; exact a.2))
      naturality := fun k l ψ => by
        refine ConcreteCategory.hom_ext _ _ fun a => ?_
        exact hpush _ ψ.unop _ _ (hW (stdSimplex.objEquiv a.1) ψ.unop _) }
  obtain ⟨x, hx⟩ := hfill β fun k a ha =>
    (map_transition_zero_heq c ha _).trans (firstValue_heq (S a) _)
  let V : ∀ {k : SimplexCategory} (θ : k ⟶ ⦋n⦌),
      (P.obj (op (c.obj (θ.toOrderHom 0)))).obj (op k) := fun {k} θ =>
    if h : stdSimplex.objEquiv.symm θ ∈ A.obj (op k) then W θ h
    else (P.map (eqToHom (congrArg c.obj (hA h))).op).app (op k)
      (x.app (op k) (stdSimplex.objEquiv.symm θ))
  have hVW : ∀ {k : SimplexCategory} (θ : k ⟶ ⦋n⦌)
      (h : stdSimplex.objEquiv.symm θ ∈ A.obj (op k)), V θ = W θ h := fun θ h => dif_pos h
  have hV : ∀ {k : SimplexCategory} (θ : k ⟶ ⦋n⦌),
      push θ (V θ) = x.app (op k) (stdSimplex.objEquiv.symm θ) := by
    intro k θ
    by_cases h : stdSimplex.objEquiv.symm θ ∈ A.obj (op k)
    · rw [hVW θ h]
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hx (op k)) ⟨_, h⟩).symm
      rfl
    · rw [show V θ = _ from dif_neg h]
      exact eq_of_heq ((map_transition_zero_heq c (hA h) _).trans
        (map_eqToHom_heq P (hA h ▸ rfl) _))
  have hcompat : ∀ (k l : SimplexCategory) (ψ : l ⟶ k) (θ : k ⟶ ⦋n⦌),
      (P.map (c.map (homOfLE (θ.toOrderHom.monotone (Fin.zero_le (ψ.toOrderHom 0))))).op).app
          (op l) (V (ψ ≫ θ)) =
        (P.obj (op (c.obj (θ.toOrderHom 0)))).map ψ.op (V θ) := by
    intro k l ψ θ
    by_cases h : stdSimplex.objEquiv.symm θ ∈ A.obj (op k)
    · rw [hVW θ h, hVW _ (hmem ψ h)]
      exact hW θ ψ h
    · have h₀ : θ.toOrderHom 0 = 0 := hA h
      refine eq_of_heq ((map_transition_zero_heq c h₀ _).symm.trans ((heq_of_eq ?_).trans
        (map_transition_zero_heq c h₀ _)))
      refine (map_transition c _ _ _).symm.trans ?_
      refine Eq.trans ?_ ((congrArg (P₀.map ψ.op) (hV θ).symm).trans
        (NatTrans.naturality_apply (P.map (c.map (homOfLE (Fin.zero_le _))).op) ψ.op _).symm)
      exact (hV (ψ ≫ θ)).trans (NatTrans.naturality_apply x ψ.op (stdSimplex.objEquiv.symm θ))
  let s : (relativeContravariantNerve P) _⦋n⦌ :=
    ({ chain := c, family := fun k θ => V θ, compat := hcompat } :
      ContravariantNerveSimplex P ⦋n⦌)
  refine ⟨SSet.yonedaEquiv.symm s, ?_, SSet.yonedaEquiv.injective ?_⟩
  · ext k a
    refine simplex_ext (hS a).symm fun l φ => ?_
    have hm : stdSimplex.objEquiv.symm (φ ≫ stdSimplex.objEquiv a.1) ∈ A.obj (op l) :=
      hmem φ (by rw [Equiv.symm_apply_apply]; exact a.2)
    refine (congrArg ((P.map (eqToHom _).op).app (op l)) (hVW _ hm)).trans ?_
    refine Eq.trans ?_ (family_eq_firstValue (S a) φ (S ⟨_, hm⟩)
      ((congrArg (fun b => σ.app (op l) b) (Subtype.ext rfl)).trans
        (NatTrans.naturality_apply σ φ.op a))
      ((Functor.congr_obj (hS ⟨_, hm⟩) 0).trans
        (Functor.congr_obj (hS a) (φ.toOrderHom 0)).symm)).symm
    exact eq_of_heq ((map_eqToHom_heq P (Functor.congr_obj (hS a).symm _) _).trans
      ((firstValue_heq _ _).trans (firstValue_heq _ _).symm))
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

/-- **A vertex with a strongly initial value is initial over the projection.** -/
theorem isInitialOver_proj (b : (relativeContravariantNerve P) _⦋0⦌)
    (hb : ∀ {j : I} (h : (show ContravariantNerveSimplex P ⦋0⦌ from b).chain.obj 0 = j),
      IsStronglyInitial (firstValue (show ContravariantNerveSimplex P ⦋0⦌ from b) h)) :
    IsInitialOver (proj P) b := by
  classical
  intro n σ τ hστ hσb
  refine exists_extension_of_first (fun h => apply_zero_of_notMem_boundary h) σ τ hστ
    fun β hβ => ?_
  have hS : (show ContravariantNerveSimplex P ⦋0⦌ from
      σ.app (op ⦋0⦌) (boundaryVertex.{u} n 0)).chain.obj 0 =
        (show ComposableArrows I (n + 1) from SSet.yonedaEquiv τ).obj 0 := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hστ (op ⦋0⦌)) (boundaryVertex.{u} n 0)
    refine (congrArg (fun z : ComposableArrows I 0 => z.obj 0) h₁).trans ?_
    refine congrArg (fun z : ComposableArrows I 0 => z.obj 0) ((congrArg (τ.app (op ⦋0⦌)) ?_).trans
      (NatTrans.naturality_apply τ (stdSimplex.objEquiv (boundaryVertex.{u} n 0).1).op
        (stdSimplex.objEquiv.symm (𝟙 _))))
    exact stdSimplex.objEquiv.injective (Category.comp_id _).symm
  subst hσb
  refine hb hS n β ?_
  exact eq_of_heq ((hβ _ (boundaryVertex.{u} n 0) rfl).trans (firstValue_heq _ _).symm)

/-- The value of an included vertex. -/
theorem firstValue_inclusion (i : I) (x : (P.obj (op i)) _⦋0⦌) {j : I} (h : i = j) :
    firstValue (show ContravariantNerveSimplex P ⦋0⦌ from (inclusion P i).app _ x) (j := j) h =
      (P.map (eqToHom h.symm).op).app _ x :=
  congrArg ((P.map (eqToHom h.symm).op).app _) (Functor.map_id_apply (P.obj (op i)) _ x)

variable {X S : SSet.{u}} {q : X ⟶ S} [Quasicategory S]

/-- **A choice of initial vertices gives a section along which coCartesian sections descend.** -/
theorem exists_section_descends (hq : IsCoCartesianFibration q)
    (v : relativeContravariantNerve P ⟶ S) (x : ∀ i, (P.obj (op i)) _⦋0⦌)
    (hx : ∀ i, IsStronglyInitial (x i)) :
    ∃ φ : nerve I ⟶ relativeContravariantNerve P, φ ≫ proj P = 𝟙 _ ∧
      (∀ i, φ.app (op ⦋0⦌) (nerveEquiv.symm i) = (inclusion P i).app _ (x i)) ∧
      leftAnodyne φ ∧ MarkedPair.Descends q v φ := by
  let m : (nerve I) _⦋0⦌ → (relativeContravariantNerve P) _⦋0⦌ := fun a =>
    (inclusion P (nerveEquiv a)).app _ (x (nerveEquiv a))
  have hm : ∀ a, (proj P).app _ (m a) = a := fun a => by
    refine nerveEquiv.injective ?_
    rfl
  have hinit : ∀ a, IsInitialOver (proj P) (m a) := fun a => isInitialOver_proj _ fun {j} h => by
    obtain rfl : nerveEquiv a = j := h
    rw [firstValue_inclusion _ _ rfl, eqToHom_refl, op_id, P.map_id]
    exact hx _
  obtain ⟨φ, hφ, hφm⟩ := IsInitialOver.exists_section m hm hinit
  have : Mono φ := mono_of_mono_fac hφ
  have hl : leftAnodyne φ := IsInitialOver.leftAnodyne_section hφ fun a => by
    rw [hφm]
    exact hinit a
  refine ⟨φ, hφ, fun i => ?_, hl, MarkedPair.descends_of_leftAnodyne hq hl _⟩
  exact (hφm _).trans rfl

end InfinityCat.relativeContravariantNerve
