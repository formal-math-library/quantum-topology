/-
Composites of surgeries, there and back.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.AnticommutingMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.LoopAction

/-!
# Composites of surgeries

Surgeries on one handlebody after another and all of them back give the product of the actions of
the new circles.

## Main definitions

* `FurtherProofs.FloerNaturality.SurgeryTheory.IsComposite`: composites of surgeries.
* `FurtherProofs.FloerNaturality.LoopAction.IsNeckComposite`: composites that take necks away.

## Main results

* `FurtherProofs.FloerNaturality.LoopAction.IsNeckComposite.exists_comp_eq_id`: surgeries on a
  connected sum with `S¹ × S²` that kill its circles.
-/

noncomputable section

open CategoryTheory Set Canon Bruschlinsky FloerAnalysis FloerAnalysis.BDC
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

/-- The windings after an exchange of one circle. -/
theorem IsCircleExchange.windings_le {X X' : Body F} {γ : SimpleClosedCurve (𝓡 2) F}
    (h : IsCircleExchange X X' γ) :
    X'.windings ≤ X.windings ⊔ Submodule.span ℤ {degree (curveMap γ)} := by
  obtain ⟨g, b, b', j, rfl, hb, hj, -, -⟩ := h
  rw [hb.right.isOfSystem.windings_eq, hb.left.isOfSystem.windings_eq]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, hγ, ⟨i, hi⟩, rfl⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨ε, hε⟩ := exists_degree_eq_smul hγ (isEmbedding_curveMap (b' i))
      (hi.symm.trans (range_curveMap _).symm)
    exact hε ▸ Submodule.mem_sup_right
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup_left (degree_mem_windingSpan hγ ⟨i, (hj i hij).trans hi⟩)

variable {C : Type u} [Category.{v} C]

/-- The endomorphisms `κ` commute up to `τ` with the maps of surgeries in `r`, there and back. -/
def SurgeryTheory.IsNaturalForSteps (T : SurgeryTheory C) (r : T.Pair F → T.Pair F → Prop)
    (τ κ : ∀ P : T.Pair F, End (T.obj P)) : Prop :=
  ∀ {P Q : T.Pair F} {γ : SimpleClosedCurve (𝓡 2) F} (h : T.IsStep P Q γ), r P Q →
    κ P ≫ T.upperHom h.forth ≫ τ Q = T.upperHom h.forth ≫ κ Q ∧
      κ Q ≫ T.upperHom h.back ≫ τ P = T.upperHom h.back ≫ κ P

/-- Powers of endomorphisms that commute with surgeries. -/
theorem SurgeryTheory.IsNaturalForSteps.pow {T : SurgeryTheory C} {r : T.Pair F → T.Pair F → Prop}
    {τ : ∀ P : T.Pair F, End (T.obj P)} (hτ : T.IsNaturalForSteps r 1 τ) (n : ℕ) :
    T.IsNaturalForSteps r 1 (τ ^ n) := by
  intro P Q γ h hr
  obtain ⟨h₁, h₂⟩ := hτ h hr
  simp only [Pi.one_apply, End.one_def, Category.comp_id] at h₁ h₂ ⊢
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    simp only [Pi.mul_apply, End.mul_def, Category.assoc]
    rw [ih.1, ih.2, reassoc_of% h₁, reassoc_of% h₂]
    simp

variable (T : SurgeryTheory C) (r : T.Pair F → T.Pair F → Prop) {P Q R : T.Pair F}
  {γ : SimpleClosedCurve (𝓡 2) F} {l l' : List (H1 F →ₗ[ℤ] ℤ)} {φ : T.obj P ⟶ T.obj Q}
  {ψ : T.obj Q ⟶ T.obj P}

namespace SurgeryTheory

/-- Composites of surgeries in `r` there and back, with the new circles in the classes of a list. -/
inductive IsComposite : ∀ {P : T.Pair F}, List (H1 F →ₗ[ℤ] ℤ) → (T.obj P ⟶ T.obj R) →
    (T.obj R ⟶ T.obj P) → Prop
  /-- No surgeries. -/
  | nil : IsComposite [] (𝟙 (T.obj R)) (𝟙 (T.obj R))
  /-- One more surgery. -/
  | cons {P Q : T.Pair F} {γ : SimpleClosedCurve (𝓡 2) F} (hP : T.IsStep P Q γ) (hr : r P Q)
      {l : List (H1 F →ₗ[ℤ] ℤ)} {φ : T.obj Q ⟶ T.obj R} {ψ : T.obj R ⟶ T.obj Q}
      (h : IsComposite l φ ψ) :
      IsComposite (degree (curveMap γ) :: l) (T.upperHom hP.forth ≫ φ) (ψ ≫ T.upperHom hP.back)

variable {T r}

namespace IsComposite

/-- The first handlebody does not change. -/
theorem lower_eq (h : T.IsComposite r l φ ψ) : T.lower Q = T.lower P := by
  induction h with
  | nil => rfl
  | cons hP _ _ ih => exact ih.trans hP.lower_eq

/-- The windings after the surgeries. -/
theorem windings_le (h : T.IsComposite r l φ ψ) :
    (T.upper Q).windings ≤ (T.upper P).windings ⊔ Submodule.span ℤ {L | L ∈ l} := by
  induction h with
  | nil => exact le_sup_left
  | cons hP _ _ ih =>
    refine ih.trans (sup_le (hP.exchange.windings_le.trans (sup_le_sup_left ?_ _))
      (le_sup_of_le_right (Submodule.span_mono fun L hL => List.mem_cons_of_mem _ hL)))
    exact Submodule.span_mono (singleton_subset_iff.2 List.mem_cons_self)

/-- Endomorphisms that commute with surgeries commute with their composites. -/
theorem natural_one (h : T.IsComposite r l φ ψ) {κ : ∀ P : T.Pair F, End (T.obj P)}
    (hκ : T.IsNaturalForSteps r 1 κ) : κ P ≫ φ = φ ≫ κ Q ∧ κ Q ≫ ψ = ψ ≫ κ P := by
  induction h with
  | nil => simp
  | cons hP hr _ ih =>
    obtain ⟨h₁, h₂⟩ := hκ hP hr
    simp only [Pi.one_apply, End.one_def, Category.comp_id] at h₁ h₂
    exact ⟨by rw [reassoc_of% h₁, ih.1, Category.assoc],
      by rw [reassoc_of% ih.2, h₂, Category.assoc]⟩

/-- Endomorphisms that commute with surgeries up to other ones. -/
theorem natural (h : T.IsComposite r l φ ψ) {τ κ : ∀ P : T.Pair F, End (T.obj P)}
    (hτ : T.IsNaturalForSteps r 1 τ) (hκ : T.IsNaturalForSteps r τ κ) :
    κ P ≫ φ ≫ (τ ^ l.length) Q = φ ≫ κ Q ∧ κ Q ≫ ψ ≫ (τ ^ l.length) P = ψ ≫ κ P := by
  induction h with
  | nil => simp
  | @cons P Q γ hP hr l φ ψ h ih =>
    obtain ⟨h₁, h₂⟩ := ih
    obtain ⟨h₃, h₄⟩ := hκ hP hr
    have h₅ := (h.natural_one hτ).1
    have h₆ := (hτ.pow l.length hP hr).2
    simp only [Pi.one_apply, End.one_def, Category.comp_id] at h₆
    constructor
    · rw [List.length_cons, pow_succ]
      simp only [Pi.mul_apply, End.mul_def, Category.assoc]
      rw [← reassoc_of% h₅, reassoc_of% h₃, h₁]
    · rw [List.length_cons, pow_succ']
      simp only [Pi.mul_apply, End.mul_def, Category.assoc]
      rw [← reassoc_of% h₆, reassoc_of% h₂, h₄]

variable [Preadditive C] (A : LoopAction T)

/-- The actions of closed curves commute with composites of surgeries. -/
theorem act (h : T.IsComposite r l φ ψ) (L : H1 F →ₗ[ℤ] ℤ) :
    A.act P L ≫ φ = φ ≫ A.act Q L ∧ A.act Q L ≫ ψ = ψ ≫ A.act P L :=
  h.natural_one (κ := fun P => A.act P L) fun _ _ => by simp [A.act_comp_upperHom]

/-- Surgeries there and back give the product of the actions of the new circles. -/
theorem comp_eq (h : T.IsComposite r l φ ψ) : φ ≫ ψ = (l.map (A.act P)).prod := by
  induction h with
  | nil => simp
  | @cons P Q γ hP hr l φ ψ h ih =>
    have h₁ : ∀ l : List (H1 F →ₗ[ℤ] ℤ), T.upperHom hP.forth ≫
        ((l.map (A.act Q)).prod : End (T.obj Q)) =
          ((l.map (A.act P)).prod : End (T.obj P)) ≫ T.upperHom hP.forth := fun l => by
      induction l with
      | nil => exact (Category.comp_id _).trans (Category.id_comp _).symm
      | cons L l ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, End.mul_def, End.mul_def,
          ← Category.assoc, ih, Category.assoc, Category.assoc, A.act_comp_upperHom]
    rw [Category.assoc, ← Category.assoc φ, ih, ← Category.assoc, h₁, Category.assoc,
      A.forth_comp_back hP, List.map_cons, List.prod_cons, End.mul_def]

end IsComposite

end SurgeryTheory

namespace LoopAction

variable {T r} [Preadditive C] (A : LoopAction T)

variable (r) in
/-- Composites of surgeries there and back that take necks away and put them back. -/
structure IsNeckComposite {P Q : T.Pair F} (l : List (H1 F →ₗ[ℤ] ℤ)) (φ : T.obj P ⟶ T.obj Q)
    (ψ : T.obj Q ⟶ T.obj P) : Prop where
  isComposite : T.IsComposite r l φ ψ
  exists_section : ∃ e, e ≫ φ = 𝟙 (T.obj Q)
  exists_retraction : ∃ p, ψ ≫ p = 𝟙 (T.obj Q)
  exists_comp_eq {Z : C} (χ : T.obj P ⟶ Z) (h : ∀ L ∈ l, A.act P L ≫ χ = 0) : ∃ χ', φ ≫ χ' = χ
  exists_eq_comp {Z : C} (χ : Z ⟶ T.obj P) (h : ∀ L ∈ l, χ ≫ A.act P L = 0) : ∃ χ', χ' ≫ ψ = χ

/-- No necks. -/
theorem isNeckComposite_nil (P : T.Pair F) : A.IsNeckComposite r [] (𝟙 (T.obj P)) (𝟙 (T.obj P)) :=
  ⟨.nil, ⟨𝟙 _, by simp⟩, ⟨𝟙 _, by simp⟩, fun χ _ => ⟨χ, by simp⟩, fun χ _ => ⟨χ, by simp⟩⟩

variable {A}

/-- One more neck. -/
theorem IsNeckComposite.cons (h : A.IsNeckComposite r l φ ψ) (hP : T.IsStep R P γ) (hr : r R P)
    (hn : IsNeck (T.upperHom hP.forth) (T.upperHom hP.back)) :
    A.IsNeckComposite r (degree (curveMap γ) :: l) (T.upperHom hP.forth ≫ φ)
      (ψ ≫ T.upperHom hP.back) where
  isComposite := h.isComposite.cons hP hr
  exists_section := by
    obtain ⟨e, he⟩ := h.exists_section
    obtain ⟨e', -, he', -⟩ := hn.exists_section
    exact ⟨e ≫ e', by rw [Category.assoc, reassoc_of% he', he]⟩
  exists_retraction := by
    obtain ⟨p, hp⟩ := h.exists_retraction
    obtain ⟨p', -, hp', -⟩ := hn.exists_retraction
    exact ⟨p' ≫ p, by rw [Category.assoc, reassoc_of% hp', hp]⟩
  exists_comp_eq χ hχ := by
    have hg := A.forth_comp_back hP
    obtain ⟨χ₁, rfl⟩ := hn.exists_comp_eq (φ := χ) (hg ▸ hχ _ List.mem_cons_self)
    obtain ⟨e, -, he, -⟩ := hn.exists_section
    obtain ⟨χ₂, rfl⟩ := h.exists_comp_eq χ₁ fun L hL => by
      have h₁ := hχ L (List.mem_cons_of_mem _ hL)
      rw [← Category.assoc, A.act_comp_upperHom, Category.assoc] at h₁
      simpa [reassoc_of% he] using congrArg (e ≫ ·) h₁
    exact ⟨χ₂, Category.assoc _ _ _⟩
  exists_eq_comp χ hχ := by
    have hg := A.forth_comp_back hP
    obtain ⟨χ₁, rfl⟩ := hn.exists_eq_comp (φ := χ) (hg ▸ hχ _ List.mem_cons_self)
    obtain ⟨p, -, hp, -⟩ := hn.exists_retraction
    obtain ⟨χ₂, rfl⟩ := h.exists_eq_comp χ₁ fun L hL => by
      have h₁ := hχ L (List.mem_cons_of_mem _ hL)
      rw [Category.assoc, ← A.act_comp_upperHom] at h₁
      simpa [hp] using congrArg (· ≫ p) h₁
    exact ⟨χ₂, (Category.assoc _ _ _).symm⟩

/-- **Surgeries that kill the circles of necks.** After `n` necks are put in, `n` surgeries lead to
a pair on which closed curves act by zero. Then the two composites factor through morphisms from and
to the pair without the necks, and these are inverse to each other on one side. -/
theorem IsNeckComposite.exists_comp_eq_id {M : T.Pair F} {Φ : T.obj P ⟶ T.obj M}
    {Ψ : T.obj M ⟶ T.obj P} (h : A.IsNeckComposite r l φ ψ) (h' : T.IsComposite r l' Φ Ψ)
    (hl : l.length = l'.length) (h2 : ∀ {X Y : C} (χ : X ⟶ Y), χ + χ = 0)
    (hM : ∀ L, ∃ L₁ ∈ (T.lower M).windings, ∃ L₂ ∈ (T.upper M).windings, ∃ N,
      L₁ + L₂ + (N + N) = L) :
    ∃ G G', φ ≫ G = Φ ∧ G' ≫ ψ = Ψ ∧ G ≫ G' = 𝟙 (T.obj Q) := by
  have hN : ∀ (P : T.Pair F) (N : H1 F →ₗ[ℤ] ℤ), A.act P (N + N) = 0 := fun P N =>
    (map_add _ _ _).trans (h2 _)
  have h0 : ∀ L, A.act M L = 0 := fun L => by
    obtain ⟨L₁, h₁, L₂, h₂, N, rfl⟩ := hM L
    rw [map_add, map_add, A.act_lower M h₁, A.act_upper M h₂, hN, add_zero, add_zero]
  obtain ⟨G, hG⟩ := h.exists_comp_eq Φ fun L _ => by
    rw [(h'.act A L).1, h0]
    exact Limits.comp_zero
  obtain ⟨G', hG'⟩ := h.exists_eq_comp Ψ fun L _ => by
    rw [← (h'.act A L).2, h0]
    exact Limits.zero_comp
  refine ⟨G, G', hG, hG', ?_⟩
  -- the classes of the necks are combinations of those of the surgeries
  have hc : ∀ L, ∃ c : Fin l.length → ℤ,
      A.act P L = ∑ i, c i • A.act P (l'.get (Fin.cast hl i)) := fun L => by
    obtain ⟨L₁, h₁, L₂, h₂, N, rfl⟩ := hM L
    obtain ⟨L₃, h₃, L₄, h₄, rfl⟩ := Submodule.mem_sup.1 (h'.windings_le h₂)
    have h₅ : {L | L ∈ l'} = range fun i : Fin l.length => l'.get (Fin.cast hl i) := by
      ext L
      rw [mem_ofPred_eq, List.mem_iff_get]
      exact ⟨fun ⟨i, hi⟩ => ⟨Fin.cast hl.symm i, hi⟩, fun ⟨i, hi⟩ => ⟨_, hi⟩⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (h₅ ▸ h₄)
    refine ⟨c, ?_⟩
    rw [map_add, map_add, map_add, A.act_lower P (h'.lower_eq ▸ h₁), A.act_upper P h₃, hN, add_zero,
      zero_add, zero_add, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _
  choose c hc using hc
  have hprod : φ ≫ ψ = Matrix.det (fun i => c (l.get i)) • (Φ ≫ Ψ) := by
    have h₁ := prod_ofFn_sum_smul (x := fun i => A.act P (l'.get (Fin.cast hl i)))
      (fun i => A.act_mul_self P _) (fun i j => by
        have h₁ := A.act_mul_self P (l'.get (Fin.cast hl j) + l'.get (Fin.cast hl i))
        simpa [add_mul, mul_add, A.act_mul_self] using h₁) fun i => c (l.get i)
    have h₂ : (List.ofFn fun i : Fin l.length => A.act P (l'.get (Fin.cast hl i))) =
        l'.map (A.act P) := List.ext_getElem (by simp [hl]) fun i _ _ => by simp
    have h₃ : (List.ofFn fun j => ∑ i, c (l.get j) i • A.act P (l'.get (Fin.cast hl i))) =
        l.map (A.act P) := List.ext_getElem (by simp) fun i _ _ => by
      rw [List.getElem_ofFn, List.getElem_map, ← hc]
      rfl
    rwa [h₂, h₃, ← h.isComposite.comp_eq, ← h'.comp_eq] at h₁
  obtain ⟨e, he⟩ := h.exists_section
  obtain ⟨p, hp⟩ := h.exists_retraction
  have key : Matrix.det (fun i => c (l.get i)) • (G ≫ G') = 𝟙 (T.obj Q) := by
    have h₁ := congrArg (fun χ => e ≫ χ ≫ p) hprod
    rw [← hG, ← hG'] at h₁
    simpa [he, reassoc_of% he, hp] using h₁.symm
  obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Int.even_or_odd (Matrix.det fun i => c (l.get i))
  · rw [hk, add_smul, h2] at key
    rw [← Category.comp_id (G ≫ G'), ← key, Limits.comp_zero]
  · rwa [hk, two_mul, add_smul, add_smul, h2, zero_add, one_smul] at key

end LoopAction

end FurtherProofs.FloerNaturality

end
