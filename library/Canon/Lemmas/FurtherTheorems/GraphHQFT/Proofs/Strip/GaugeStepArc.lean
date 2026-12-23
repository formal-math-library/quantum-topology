/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Sum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Value
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FrontSigns
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeArc
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Move
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.RegularRegion

/-!
# The state sum when an arc passes behind a face

A loop is added to the path in front of an arc of a coloured cobordism, and the element of the group
at the arc changes by the class of the loop.  The state sum stays.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.sum_gauge_arc`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum Function
open _root_.FurtherTheorems.GraphHQFT (Region SeesOnly coneSum)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism.Choice

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}
  {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} {hS : IsGCentreConstruction γ S}
  {R : Reps k γ} [Nonempty R.Label]

/-- **The state sum does not change** when an arc passes behind a face and the path in front of it
changes. -/
theorem sum_gauge_arc (hR : IsStandard hS R) {d : P.Choice a b} (hP : d.region.IsRegular)
    (hd : d.strips = .refl P.graph) {r₀ : Fin P.graph.arcs} (hr : d.IsClear (.inl r₀) true)
    (η : ∀ q, Path (d.map.1.1 q) x) {ℓ : P.space.W → Path x x}
    (hℓ : ∀ q : P.space.W, q ≠ P.graph.copy (.inl r₀) → ℓ q = .refl x)
    {D : GDress S P.graph P.tip} {m : G} (hD : γ.component m (D.mid r₀).1)
    {u u' : P.graph.Stratum → G} (hu : ∀ e ≠ .inl r₀, u' e = u e)
    (hφ : T.fundamentalGroupEquiv (.mk (ℓ (P.graph.copy (.inl r₀)))) * u' (.inl r₀) = u (.inl r₀))
    (out : M.marks ⊕ N.marks → Bool) (n : M.marks ⊕ N.marks → ℕ)
    {Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k} (hΦ : SeesOnly (P.frameTri a b) Φ) :
    (d.region.withMap P.graph.support d.map.1.1 fun q => (η q).trans (ℓ q.1)).sum
        T.fundamentalGroupEquiv R (fun χ s =>
          Φ χ s * ((D.gauge u').toDress hS).weight d.rises out n R d.sheet χ s) =
      (d.region.withMap P.graph.support d.map.1.1 η).sum T.fundamentalGroupEquiv R fun χ s =>
        Φ χ s * ((D.gauge u).toDress hS).weight d.rises out n R d.sheet χ s := by
  have := M.finite_marks.to_subtype
  have := N.finite_marks.to_subtype
  let Q : Region X x := d.region.withMap P.graph.support d.map.1.1 η
  have hQ : Q.IsRegular := hP.withMap hP.graph_inter_subset hP.vertex_notMem
  let K : Q.Star (P.graph.copy (.inl r₀) : P.space.W) 1 (Bool × Bool) Bool Bool :=
    (frontStar (RibbonGraph.isAround_arc r₀) hr).withMap P.graph.support d.map.1.1 η
  obtain ⟨f, v, rfl⟩ : ∃ f v, Sum.elim f v = u := ⟨_, _, Sum.elim_comp_inl_inr u⟩
  obtain ⟨f', rfl⟩ : ∃ f', Sum.elim f' v = u' := by
    refine ⟨u' ∘ .inl, funext fun e => ?_⟩
    rcases e with r | c
    exacts [rfl, (hu _ Sum.inr_ne_inl).symm]
  refine (K.sum_loop hQ hR.isGFusion hR.categoryDim_ne_zero
    (hasSigns_frontStar hd (RibbonGraph.isAround_arc r₀) hr η) false hℓ ?_).trans
      (congrArg (Q.sum _ R) (funext₂ fun χ s => ?_))
  · exact fun χ χ' s s' hχ hs => congrArg₂ (· * ·) (hΦ (fun t => hχ (.inr t)) fun t => hs (.inr t))
      (Dress.weight_congr _ _ _ _ R (fun c => hχ (.inl c)) fun c => hs (.inl c))
  · have h := D.coneSum_gauge_arc v hR P.bijective_endOf out n hQ d.strips d.rises (tri := Sum.inl)
      (fun _ => rfl) Sum.inl_injective K (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun e o => hr (r₀, e) rfl o) (a := f) (a' := f')
      (fun r hr => hu (.inl r) fun h => hr (Sum.inl_injective h)) hD Φ χ s ?_
    · refine Eq.trans ?_ h
      have hg : (fun i : Bool × Bool => (!i.2) == (false == ((1 : Fin 3) == 1))) = Prod.snd :=
        funext fun i => by cases i.2 <;> rfl
      exact congrArg₂ (fun ε g => coneSum R 1 false ε K.fst K.snd g _ _ _ _ _) hg
        (eq_mul_inv_of_mul_eq hφ)
    · exact fun μ r => hΦ
        (fun t i => K.extend_mid_of_notMem hQ μ χ (t := .inr t) (fun ⟨_, h⟩ => nomatch h) i)
        fun t => K.extend_centre_of_notMem hQ r s (t := .inr t) fun ⟨_, h⟩ => nomatch h

end FurtherTheory.GraphHQFT.ColouredCobordism.Choice

end
