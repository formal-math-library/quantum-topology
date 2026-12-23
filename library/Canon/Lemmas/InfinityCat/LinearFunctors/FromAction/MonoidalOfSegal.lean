import Canon.Lemmas.ComplementaryLemmas.TensorFunctor.FibreProduct
import Canon.Lemmas.InfinityCat.CoCartesianSameSource
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.KanExtension.SplitLegs

/-!
# Families over an ∞-operad with the Segal condition

Let `p : C ⟶ O` be a coCartesian fibration over an ∞-operad `O` whose fibre over an object is the
product of the fibres over its points.  Then `C` is an ∞-operad and `p` keeps inert edges (Lurie,
*Higher algebra*, Proposition 2.1.2.12).

## Main results

* `InfinityCat.isRelativeProduct_of_isEquivalence_pi_lift`: coCartesian edges whose functors are
  jointly an equivalence exhibit a relative product.
* `InfinityCat.isOMonoidal_of_segal`: families with the Segal condition are monoidal.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open FurtherTheory.InertLifts (isCocartesianEdge_iff)
open InfinityCat.KanExtension (isEquivalence_pi_lift_equiv)
open InfinityCat.SegalFiller

namespace InfinityCat

/-- Relative products for two maps form relative products for their composite. -/
theorem IsRelativeProduct.comp {C O S : SSet.{u}} {p : C ⟶ O} {q : O ⟶ S} {n : ℕ} {x : C _⦋0⦌}
    {e : Fin n → C _⦋1⦌} (hp : IsRelativeProduct p x e)
    (hq : IsRelativeProduct q (p.app _ x) fun i => p.app _ (e i)) :
    IsRelativeProduct (p ≫ q) x e := by
  intro k ω₀ σ τ₀ τ hlast hedge hσ h₀ h hτ
  obtain ⟨ω, hω, hωq, hΘ⟩ := hq k (ω₀ ≫ p) (fun i => σ i ≫ p) τ₀ τ
    (fun v hv => congrArg (p.app _) (hlast v hv)) (fun i => congrArg (p.app _) (hedge i))
    (fun i m s t hst => congrArg (p.app _) (hσ i m s t hst)) (h₀.trans (Category.assoc _ _ _).symm)
    (fun i => (h i).trans (Category.assoc _ _ _).symm) hτ
  choose Θ hΘ hΘq hΘω using hΘ
  obtain ⟨ω', hω', hωp, hΘ'⟩ := hp k ω₀ σ ω Θ hlast hedge hσ hω hΘ hΘω
  refine ⟨ω', hω', by rw [reassoc_of% hωp, hωq], fun i => ?_⟩
  obtain ⟨σ', h₁, h₂, h₃⟩ := hΘ' i
  exact ⟨σ', h₁, by rw [reassoc_of% h₂, hΘq], h₃⟩

/-- CoCartesian edges over edges whose functors are jointly an equivalence exhibit their source as
a relative product. -/
theorem isRelativeProduct_of_isEquivalence_pi_lift {C O : SSet.{u}} [SSet.Quasicategory O]
    {p : C ⟶ O} (hp : IsCoCartesianFibration p) {n : ℕ} {x : O _⦋0⦌} {X : Fin n → O _⦋0⦌}
    {ρ : ∀ i, Edge x (X i)} {F : ∀ i, (fibre p x : SSet.{u}) ⟶ fibre p (X i)}
    (hF : ∀ i, IsAssociatedFunctor p (ρ i) (F i)) (hE : IsEquivalence (Pi.lift F)) {z : C _⦋0⦌}
    {e : Fin n → C _⦋1⦌} (hz : p.app _ z = x)
    (he : ∀ i, p.app _ (e i) = (ρ i).edge ∧ IsCoCartesianEdge p (e i)) :
    IsRelativeProduct p z e := by
  intro k ω₀ σ τ₀ τ hlast hedge hσ h₀ h hτ
  have h₁ (i : Fin n) : faceToHorn k ≫ σ i = ω₀ := by
    ext d s
    exact hσ i d s _ rfl
  have h₂ (i : Fin n) : (σ i).app _ (lastEdge k) = e i := hedge i
  have h₃ (i : Fin n) : (τ i).app _ (lastEdge k).1 = (ρ i).edge := by
    rw [← (he i).1, ← h₂ i]
    exact congrArg (fun φ => φ.app (op ⦋1⦌) (lastEdge k)) (h i)
  have h₄ : τ₀.app _ (SSet.stdSimplex.obj₀Equiv.symm (Fin.last (k + 1))) = x := by
    rw [← hz, ← hlast (boundaryVertex k (Fin.last (k + 1))) rfl]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) (boundaryVertex k (Fin.last (k + 1)))) h₀
  obtain ⟨ω, Θ, hω, hω', hΘ⟩ := exists_filler_of_isEquivalence_pi_lift hp _ _
    (fun i : ULift.{u} (Fin n) => hF i.down) (isEquivalence_pi_lift_equiv (F := F) Equiv.ulift hE)
    ω₀ τ₀ (fun i => σ i.down) (fun i => τ i.down) h₀.symm (fun i => (h i.down).symm)
    (fun i => hτ i.down) (fun i => h₁ i.down) (fun i => (h₂ i.down).symm ▸ (he i.down).2)
    (fun i => h₃ i.down) h₄
  exact ⟨ω, hω, hω', fun i => ⟨Θ ⟨i⟩, (hΘ ⟨i⟩).1, (hΘ ⟨i⟩).2.2, (hΘ ⟨i⟩).2.1⟩⟩

variable {C O : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}} (hO : SSet.IsInfinityOperad pO) {p : C ⟶ O}
  (hp : IsCoCartesianFibration p)

include hO hp

/-- A coCartesian fibration over an ∞-operad keeps inert edges. -/
theorem isInertOver_app_of_comp {e : C _⦋1⦌} (he : IsInertOver (p ≫ pO) e) :
    IsInertOver pO (p.app _ e) := by
  have := quasicategory_of_innerFibrations_finPointedNerve pO hO.1
  have : SSet.Quasicategory finPointedNerve.{u} :=
    quasicategory_of_innerFibrations_finPointedNerve (𝟙 _) (MorphismProperty.id_mem _ _)
  have hpO : InnerFibration pO := ⟨hO.1⟩
  have := hp.1
  obtain ⟨f, hf₁, hf, hfc⟩ := hO.2.1 (p.app _ (C.δ 1 e)) ((p ≫ pO).app _ e) he.1
    (δ_naturality_apply (p ≫ pO) 1 e).symm
  obtain ⟨w, hw₁, hw, hwc⟩ := hp.2 (C.δ 1 e) f hf₁
  rw [isCocartesianEdge_iff] at hfc
  have hpq : InnerFibration (p ≫ pO) := ⟨innerFibrations.comp_mem _ _ hp.1.mem hO.1⟩
  refine ⟨he.1, (isCocartesianEdge_iff _ _).2 ?_⟩
  exact .app_of_same_source (w := w) hpq hpO p ((isCocartesianEdge_iff _ _).1 he.2)
    (hwc.comp_of_app (hw.symm ▸ hfc)) hw₁.symm ((congrArg (pO.app _) hw).trans hf) (hw.symm ▸ hfc)

/-- **A family over an ∞-operad with the Segal condition is monoidal over it.** -/
theorem isOMonoidal_of_segal (h : ∀ (n : ℕ) (x : O _⦋0⦌) (X : Fin n → O _⦋0⦌)
    (ρ : ∀ i, Edge x (X i)), pO.app _ x = finStarVertex n →
      (∀ i, IsInertOver pO (ρ i).edge ∧ pO.app _ (ρ i).edge = finStarEdge (FinPointed.proj n i)) →
        ∃ F : ∀ i, (fibre p x : SSet.{u}) ⟶ fibre p (X i),
          (∀ i, IsAssociatedFunctor p (ρ i) (F i)) ∧ IsEquivalence (Pi.lift F)) :
    IsOMonoidal pO p := by
  have := quasicategory_of_innerFibrations_finPointedNerve pO hO.1
  have := hp.1
  have hi (e) (he : IsInertOver (p ≫ pO) e) : IsInertOver pO (p.app _ e) :=
    isInertOver_app_of_comp hO hp he
  refine ⟨hO, ⟨hp.1.mem, fun x f hf => ?_⟩, ⟨innerFibrations.comp_mem _ _ hp.1.mem hO.1,
    fun x g hg hx => ?_, fun n x e hx he => ?_, fun n c hc => ?_⟩, hi⟩
  · obtain ⟨e, h₁, h₂, he⟩ := hp.2 x f hf
    exact ⟨e, h₁, h₂, (isCocartesianEdge_iff _ _).2 he⟩
  · obtain ⟨f, hf₁, hf, hfc⟩ := hO.2.1 (p.app _ x) g hg hx
    obtain ⟨e, h₁, rfl, he⟩ := hp.2 x f hf₁
    exact ⟨e, h₁, hf, (isCocartesianEdge_iff _ _).2
      (he.comp_of_app ((isCocartesianEdge_iff _ _).1 hfc))⟩
  · have hi' (i) : IsInertOver pO (p.app _ (e i)) := hi _ ⟨by
      rw [(he i).2.1]
      exact FinPointed.inert_proj n i, (he i).2.2⟩
    obtain ⟨F, hF, hE⟩ := h n (p.app _ x) (fun i => p.app _ (C.δ 0 (e i)))
      (fun i => (Edge.mk (e i) (he i).1 rfl).map p) hx fun i => ⟨hi' i, (he i).2.1⟩
    refine IsRelativeProduct.comp (isRelativeProduct_of_isEquivalence_pi_lift hp hF hE rfl
      fun i => ⟨rfl, ((isCocartesianEdge_iff _ _).1 (he i).2.2).of_comp hp.1
        ((isCocartesianEdge_iff _ _).1 (hi' i).2)⟩) ?_
    exact hO.2.2.1 n (p.app _ x) (fun i => p.app _ (e i)) hx fun i =>
      ⟨by rw [← δ_naturality_apply, (he i).1], (he i).2.1, (hi' i).2⟩
  · obtain ⟨x, f, hx, hf⟩ := hO.2.2.2 n (fun i => p.app _ (c i)) hc
    obtain ⟨F, hF, hE⟩ := h n x (fun i => p.app _ (c i))
      (fun i => Edge.mk (f i) (hf i).1 (hf i).2.1) hx fun i => ⟨⟨by
        change FinPointed.inert (pO.app _ (f i)).down.hom
        rw [(hf i).2.2.1]
        exact FinPointed.inert_proj n i, (hf i).2.2.2⟩, (hf i).2.2.1⟩
    obtain ⟨z, rfl, hz⟩ := exists_coCartesian_edges_of_isEquivalence_pi_lift hp _ _
      (fun i : ULift.{u} (Fin n) => hF i.down)
      (isEquivalence_pi_lift_equiv (F := F) Equiv.ulift hE) (fun i => c i.down) fun _ => rfl
    choose e he hef using hz
    exact ⟨z, fun i => (e ⟨i⟩).edge, hx, fun i => ⟨(e ⟨i⟩).src_eq, (e ⟨i⟩).tgt_eq,
      (congrArg (pO.app _) (hef ⟨i⟩)).trans (hf i).2.2.1, (isCocartesianEdge_iff _ _).2
        ((he ⟨i⟩).comp_of_app (hef ⟨i⟩ ▸ (isCocartesianEdge_iff _ _).1 (hf i).2.2.2))⟩⟩

end InfinityCat
