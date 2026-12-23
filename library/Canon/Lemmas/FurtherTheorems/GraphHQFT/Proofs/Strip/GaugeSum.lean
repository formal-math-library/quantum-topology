/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Maps
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CouponGauge
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressSum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeStepArc

/-!
# The gauge invariance of the entries

When loops are added to the paths in front of the strata of a coloured cobordism, the colours of the
arcs and coupons change by the elements of the group, and the state sum stays.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.dressSum_gauge`: for any colours and paths.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.sum_gauge`: for an entry of the matrix.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum RibbonGraphB
open FurtherTheorems.GraphHQFT (Region SeesOnly)
open scoped Manifold

universe w w' v' v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism.Choice

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}
  {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} {R : Reps k γ}
  [Nonempty R.Label] {hS : IsGCentreConstruction γ S} (hR : IsStandard hS R) (hP : P.graph.IsTied)
  (ha : P.source.Fits a) (hb : P.target.Fits b) (n : M.marks ⊕ N.marks → ℕ)
  {Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k} (hΦ : SeesOnly (P.frameTri a b) Φ)
  {D : GDress S P.graph P.tip} (hD : ∀ r, ∃ m, γ.component m (D.mid r).1)

omit [IsAdditiveSpherical k C] [PivotalCategoryB γ.GCentre] in
/-- The colours of the arcs are homogeneous. -/
theorem exists_component_mid (hS : IsGCentreConstruction γ S) (d : P.Choice a b)
    (r : Fin P.graph.arcs) : ∃ m, γ.component m (d.gdress.mid r).1 :=
  ⟨_, (hS.2.1 _ _).1 (P.colouring.colour_mem (d.track (.inl r)))⟩

include hR hP ha hb hΦ hD

/-- **A loop in front of one stratum**, with the colours that it changes. -/
theorem dressSum_step {d : P.Choice a b} (hd : d.strips = .refl P.graph) {e : P.graph.Stratum}
    (he : d.IsClear e true) (η : ∀ q, Path (d.map.1.1 q) x) {ℓ : P.space.W → Path x x}
    (hℓ : ∀ q : P.space.W, q ≠ P.graph.copy e → ℓ q = .refl x) {u u' : P.graph.Stratum → G}
    (hu : ∀ e', e' ≠ e → u' e' = u e')
    (hφ : T.fundamentalGroupEquiv (.mk (ℓ (P.graph.copy e))) * u' e = u e) :
    d.dressSum ((D.gauge u').toDress hS) (fun q => (η q).trans (ℓ q)) n Φ =
      d.dressSum ((D.gauge u).toDress hS) η n Φ := by
  rcases e with r | c
  · obtain ⟨m, hm⟩ := hD r
    exact sum_gauge_arc hR (d.isRegular_region hP ha hb) hd he η hℓ hm hu hφ _ n hΦ
  · exact sum_gauge_coupon hR hP ha hb d hd he η hℓ D hu hφ n hΦ

open scoped Classical in
/-- **The state sum does not change** when loops are added in front of the strata and the colours
change with them. -/
theorem dressSum_gauge (d : P.Choice a b) (η : ∀ q, Path (d.map.1.1 q) x)
    {u : P.graph.Stratum → G} {l : P.space.W → Path x x}
    (hl : ∀ e, T.fundamentalGroupEquiv (.mk (l (P.graph.copy e))) = (u e)⁻¹)
    (hl' : ∀ q : ↥P.graph.supportᶜ, (∀ e, q ≠ P.graph.copy e) → l q = .refl x) :
    d.dressSum ((D.gauge u).toDress hS) (fun q => (η q).trans (l q)) n Φ =
      d.dressSum (D.toDress hS) η n Φ := by
  let u' (t : Finset P.graph.Stratum) (e : P.graph.Stratum) : G := if e ∈ t then u e else 1
  let l' (t : Finset P.graph.Stratum) (q : P.space.W) : Path x x :=
    if ∃ e ∈ t, q = P.graph.copy e then l q else .refl x
  have key : ∀ t, d.dressSum ((D.gauge (u' t)).toDress hS) (fun q => (η q).trans (l' t q)) n Φ =
      d.dressSum (D.toDress hS) η n Φ := fun t => by
    induction t using Finset.induction_on with
    | empty =>
      have := M.finite_marks.to_subtype
      have := N.finite_marks.to_subtype
      refine (d.dressSum_congr _ η n hΦ hR hP ha hb fun q => ?_).trans
        (congrArg (Region.sum _ _ R) (funext₂ fun χ s => congrArg (Φ χ s * ·)
          ((D.isoGauge hS (u := u' ∅) fun _ => if_neg (Finset.notMem_empty _)).weight_eq
            P.bijective_endOf hR.isGFusion R _ _ (fun _ => rfl) (fun _ _ => rfl)
              fun _ => rfl).symm))
      rw [show l' ∅ q = .refl x from if_neg (by simp)]
      exact (Path.Homotopic.trans_refl _).symm
    | insert e t het ih =>
      refine Eq.trans ?_ ih
      let d' : P.Choice a b := { d.straight with rises := fun _ => e.isRight }
      have hd' : ∀ E η, d'.dressSum E η n Φ = d.dressSum E η n Φ := fun E η =>
        (dressSum_rises d.straight E η n hΦ hR hP ha hb _).trans
          (d.dressSum_straight E η n hΦ hR hP ha hb)
      have hs := dressSum_step hR hP ha hb n hΦ hD (d := d') (e := e) rfl
        (fun _ _ _ => by cases e <;> rfl) (fun q => (η q).trans (l' t q))
        (ℓ := fun q => if q = P.graph.copy e then l q else .refl x)
        (fun _ hq => if_neg hq) (u := u' t) (u' := u' (insert e t)) ?_ ?_
      · refine (hd' _ _).symm.trans (Eq.trans ?_ (hs.trans (hd' _ _)))
        refine d'.dressSum_congr _ _ n hΦ hR hP ha hb fun q => ?_
        by_cases hq : (q : P.space.W) = P.graph.copy e
        · have h₁ : l' t q = .refl x := if_neg fun ⟨e', he', h⟩ => het <| by
            rwa [P.graph.copy_injective (Subtype.ext (hq.symm.trans h))]
          have h₂ : l' (insert e t) q = l q := if_pos ⟨e, Finset.mem_insert_self _ _, hq⟩
          rw [h₁, h₂, if_pos hq]
          exact .hcomp (Path.Homotopic.trans_refl _) (.refl _)
        · have h₁ : l' (insert e t) q = l' t q := if_congr (by simp [hq]) rfl rfl
          rw [h₁, if_neg hq]
          exact Path.Homotopic.trans_refl _
      · exact fun e' he' => if_congr (by simp [he']) rfl rfl
      · have h₁ : u' t e = 1 := if_neg het
        have h₂ : u' (insert e t) e = u e := if_pos (Finset.mem_insert_self _ _)
        rw [h₁, h₂, if_pos rfl, hl, inv_mul_cancel]
  have h := key Finset.univ
  have h₁ : u' Finset.univ = u := funext fun e => if_pos (Finset.mem_univ e)
  have h₂ : ∀ q : ↥P.graph.supportᶜ, l' Finset.univ q = l q := fun q => by
    by_cases hq : ∃ e, q = P.graph.copy e
    · exact if_pos (hq.imp fun e he => ⟨Finset.mem_univ _, congrArg Subtype.val he⟩)
    · exact (if_neg fun ⟨e, _, he⟩ => hq ⟨e, Subtype.ext he⟩).trans
        (hl' q fun e he => hq ⟨e, he⟩).symm
  refine Eq.trans ?_ h
  rw [h₁]
  exact congrArg (fun η => d.dressSum _ η n Φ) (funext fun q => by rw [h₂])

omit hΦ in
/-- **Gauge invariance** of the state sum in an entry of the matrix. -/
theorem sum_gauge (d : P.Choice a b) {u : P.graph.Stratum → G} {l : ↥P.graph.supportᶜ → Path x x}
    (hl : ∀ e, T.fundamentalGroupEquiv (.mk (l (P.graph.copy e))) = (u e)⁻¹)
    (hl' : ∀ q, (∀ e, q ≠ P.graph.copy e) → l q = .refl x) (j : b.State R) (i : a.State R) :
    ((d.region.withMap P.graph.support d.map.1.1 fun q => (d.path q).trans (l q)).sum
      T.fundamentalGroupEquiv R fun χ s =>
        d.region.frozen (.inr ∘ .inr) j.1 χ s * d.region.frozen (.inr ∘ .inl) i.1 χ s *
          ((D.gauge u).toDress hS).weight d.rises (Sum.elim (fun _ => false) fun _ => true)
            (Sum.elim (fun m => i.2 m) fun n => j.2 n) R d.sheet χ s) =
      d.region.sum T.fundamentalGroupEquiv R fun χ s =>
        d.region.frozen (.inr ∘ .inr) j.1 χ s * d.region.frozen (.inr ∘ .inl) i.1 χ s *
          (D.toDress hS).weight d.rises (Sum.elim (fun _ => false) fun _ => true)
            (Sum.elim (fun m => i.2 m) fun n => j.2 n) R d.sheet χ s := by
  classical
  let l' (w : P.space.W) : Path x x := if h : w ∈ P.graph.supportᶜ then l ⟨w, h⟩ else .refl x
  have hl₁ : ∀ q : ↥P.graph.supportᶜ, l' q = l q := fun q => dif_pos q.2
  have h := dressSum_gauge hR hP ha hb (Sum.elim (fun m => i.2 m) fun n => j.2 n) (Φ := fun χ s =>
    d.region.frozen (.inr ∘ .inr) j.1 χ s * d.region.frozen (.inr ∘ .inl) i.1 χ s)
    (fun _ _ _ _ hχ hs => congrArg₂ (· * ·)
      (Region.frozen_congr _ (fun t => hχ (.inr t)) fun t => hs (.inr t))
      (Region.frozen_congr _ (fun t => hχ (.inl t)) fun t => hs (.inl t))) hD d d.path (u := u)
      (l := l') (fun e => by rw [hl₁, hl]) fun q hq => (hl₁ q).trans (hl' q hq)
  simp only [hl₁] at h
  exact h

end FurtherTheory.GraphHQFT.ColouredCobordism.Choice

end
