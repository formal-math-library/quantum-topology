/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutGauge
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutSheets
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutStrips
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutSum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FreeEnds
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Strips

/-!
# The entries of a composite

If the strips of a composite are those of both parts, then its entries are the sums over the states
of the frame between the parts of the products of the entries of the parts.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.IsCut.exists_entry_eq`
-/

open Set Function CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum
  RibbonGraphB
open FurtherTheorems.GraphHQFT (Region)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- A sum over families of numbers that vanishes outside a box. -/
theorem finsum_eq_sum_fin {ι K : Type*} [AddCommMonoid K] (N : ι → ℕ) [Fintype (∀ i, Fin (N i))]
    {f : (ι → ℕ) → K} (h : ∀ m i, N i ≤ m i → f m = 0) :
    ∑ᶠ m, f m = ∑ n : ∀ i, Fin (N i), f fun i => n i := by
  have hi : Function.Injective fun (n : ∀ i, Fin (N i)) i => (n i : ℕ) := fun n n' h =>
    funext fun i => Fin.ext (congrFun h i)
  rw [← finsum_eq_sum_of_fintype, ← finsum_mem_range hi, ← finsum_mem_univ]
  exact finsum_mem_inter_support_eq' _ _ _ fun m hm =>
    ⟨fun _ => ⟨fun i => ⟨m i, lt_of_not_ge fun h' => hm (h m i h')⟩, rfl⟩, fun _ => trivial⟩

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {L M N : ColouredSurface S T.fundamentalGroupEquiv}

namespace ColouredCobordism

variable {P : ColouredCobordism L M} {P' : ColouredCobordism M N} {Q : ColouredCobordism L N}

namespace Composite

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre] in
theorem isTied (D : P.Composite P' Q) (hP : P.graph.IsTied) (hP' : P'.graph.IsTied) :
    Q.graph.IsTied := fun c => by
  obtain ⟨a | c | c, rfl⟩ := D.bijective_coupon.2 c
  · exact ⟨false, by simp [(D.junction a).legs_bottom]⟩
  · obtain ⟨top, h⟩ := hP c
    exact ⟨top, by simpa [D.part₀.isPart.legs_eq] using h⟩
  · obtain ⟨top, h⟩ := hP' c
    exact ⟨top, by simpa [D.part₁.isPart.legs_eq] using h⟩

variable {D : P.Composite P' Q} {a : Frame L} {b : Frame M} {c : Frame N}
  {hS : IsGCentreConstruction γ S} {R : Reps k γ} [Nonempty R.Label] (hR : IsStandard hS R)

variable (D) in
include hR in
/-- **The entries of a composite** whose strips are those of both parts are the sums over the states
of the frame between the parts of the products of the entries, for some choices. -/
theorem IsCut.exists_entry_eq {A A' B} (h : D.IsCut A A' B) (hP : P.graph.IsTied)
    (hP' : P'.graph.IsTied) (ha : P.source.Fits a) (hb : P.target.Fits b) (hb' : P'.source.Fits b)
    (hc : P'.target.Fits c) (ha' : Q.source.Fits a) (hc' : Q.target.Fits c)
    (hA : ∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, A.map (P.tip m) (1, ζ) = (1, ζ))
    (hA' : ∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, A'.map (P'.tip m) (1, ζ) = (1, ζ))
    (hB : ∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, B.map (Q.tip m) (1, ζ) = (1, ζ)) :
    ∃ (d : P.Choice a b) (d' : P'.Choice b c) (e : Q.Choice a c), ∀ i l,
      e.entry hS R l i = ∑ j, d'.entry hS R l j * d.entry hS R j i := by
  obtain ⟨d, rfl, rfl, rfl, h₀, h₁, h₂⟩ := D.exists_choice a b c hA hA' hB
  have hQ := D.isTied hP hP'
  obtain ⟨s⟩ := D.nonempty_sheetShift ha hb hb' hc ha' hc' hP hP' hQ h.left h.right
  obtain ⟨e, he⟩ := d.exists_entry_gauge hQ ha' hc' hR
  refine ⟨d.left, d.right, e, fun i l => ?_⟩
  have := M.finite_marks.to_subtype
  have key := Choice.sum_eq s h₀ h₁ h₂ ha hb hb' hc (d.left.isRegular_region hP ha hb)
    (d.right.isRegular_region hP' hb' hc) (d.whole.isRegular_region hQ ha' hc') h.left h.right
    (R := R) hR.isGFusion hR.categoryDim_ne_zero (ι := fun e => ∀ m, Fin (b.rank e m))
    (Ψ := fun χ s =>
        d.whole.region.frozen (.inr ∘ .inr) l.1 χ s * d.whole.region.frozen (.inr ∘ .inl) i.1 χ s *
          ((d.whole.gdress.gauge fun s => (d.turn s)⁻¹).toDress hS).weight d.whole.rises
            (Sum.elim (fun _ => false) fun _ => true) (Sum.elim (fun m => i.2 m) fun n => l.2 n) R
              d.whole.sheet χ s)
    (fι := fun _ => .ofFinite _)
    (Φ₀ := fun e n χ s => d.left.region.frozen (.inr ∘ .inl) i.1 χ s *
      (d.left.dress hS).weight d.left.rises (Sum.elim (fun _ => false) fun _ => true)
        (Sum.elim (fun m => i.2 m) fun m => n m) R d.left.sheet χ s)
    (Φ₁ := fun e n χ s => d.right.region.frozen (.inr ∘ .inr) l.1 χ s *
      (d.right.dress hS).weight d.right.rises (Sum.elim (fun _ => false) fun _ => true)
        (Sum.elim (fun m => n m) fun m => l.2 m) R d.right.sheet χ s)
    ?_ (fun e n => ?_) (fun e n => ?_) fun e χ r hχ => ?_
  · refine (he _ _).trans ((congrArg (_ * ·) key).trans ?_)
    let := Fintype.ofFinite a.Tri
    let := Fintype.ofFinite b.Tri
    let : ∀ e, Fintype (∀ m, Fin (b.rank (R := R) e m)) := fun _ => .ofFinite _
    have hs : ∀ f : b.State R → k, ∑ j, f j = ∑ e, ∑ n, f ⟨e, n⟩ := fun f => by
      rw [← Fintype.sum_sigma]
      exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have e₀ : d.left.entry hS R ⟨e, n⟩ i = i.1.norm * _ :=
      congrArg (_ * ·) (congrArg (Region.sum _ _ R) (funext₂ fun _ _ => mul_assoc ..))
    have e₁ : d.right.entry hS R l ⟨e, n⟩ = e.norm * _ := congrArg (_ * ·)
      (congrArg (Region.sum _ _ R) (funext₂ fun _ _ => (mul_assoc ..).trans (mul_left_comm ..)))
    rw [e₀, e₁]
    ring
  · exact fun _ _ _ _ hχ hs => congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (Region.frozen_congr _ (fun t => hχ (.inr (.inr t))) fun t => hs (.inr (.inr t)))
      (Region.frozen_congr _ (fun t => hχ (.inr (.inl t))) fun t => hs (.inr (.inl t))))
      (Dress.weight_congr _ _ _ _ R (fun c => hχ (.inl c)) fun c => hs (.inl c))
  · exact (d.left.isWeight_weight hS _).frozen_mul _ _
  · exact (d.right.isWeight_weight hS _).frozen_mul _ _
  · have hf₀ := Choice.face_index₀ s h₀ h₂
    have hf₁ := Choice.face_index₁ s h₁ h₂
    have hw := d.weight_eq ha hb hb' hc ha' hc' h.left h.right hS hR.isGFusion (R := R)
      (fun a => by rw [h₀, h₂]) (fun a => by rw [h₁, h₂]) (χ := χ) (s := r)
      (χ₀ := χ ∘ s.follow D.j₀) (s₀ := r ∘ s.follow D.j₀) (χ₁ := χ ∘ s.follow D.j₁)
      (s₁ := r ∘ s.follow D.j₁)
      (fun a near q => ⟨congrArg χ (hf₀ (.inl (a, near)) q), congrArg r (hf₀ (.inl (a, near)) q)⟩)
      (fun a near q => ⟨congrArg χ (hf₁ (.inl (a, near)) q), congrArg r (hf₁ (.inl (a, near)) q)⟩)
      (Sum.elim (fun m => i.2 m) fun n => l.2 n)
    let : Fintype (∀ m, Fin (b.rank e m)) := .ofFinite _
    rw [hw, finsum_eq_sum_fin (b.rank e) fun m i hm => mul_eq_zero_of_right _
      (d.right.weight_eq_zero hS hb' (c := e) (n := Sum.elim m _) (m := i) (fun t i => (congrArg χ
        (s.follow_congr (D.isSplit.apply_eq _)).symm).trans (hχ t i)) hm _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine Eq.trans (congrArg (· * _) ((congrArg₂ (· * ·) ?_ ?_).trans (mul_comm _ _)))
      (mul_mul_mul_comm ..)
    · exact Region.frozen_congr _ (fun t m => congrArg χ (hf₁ (.inr t) _)) fun t =>
        congrArg r (hf₁ (.inr t) _)
    · exact Region.frozen_congr _ (fun t m => congrArg χ (hf₀ (.inr t) _)) fun t =>
        congrArg r (hf₀ (.inr t) _)

end Composite

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
