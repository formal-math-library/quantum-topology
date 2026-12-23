/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.DualSymm
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Carried
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Choices
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Degrees
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Fit
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Sum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ChoiceSign
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Matrix

/-!
# The matrix of a graph with an inserted coupon

A coupon that is inserted in an arc of a coloured cobordism does not change the matrix.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_entry_stabilise`: the entries.
* `FurtherTheory.GraphHQFT.ColouredCobordism.mat_stabilise`: the matrices.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT HQFT.StateSum
open FurtherTheory.GraphHQFT.RibbonGraph (ringSheet ringLeft)
open FurtherTheorems.GraphHQFT (Region backwards map_rev_barycenter map_rev_sideMiddlePoint)
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open FieldTheoryResults.Orbifold (faceMapping)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}
  {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} {hS : IsGCentreConstruction γ S}
  {R : Reps k γ} [Nonempty R.Label] (hR : IsStandard hS R) {Γ : RibbonGraph P.space}
  (J : P.graph.Insertion Γ) (h : Disjoint P.points Γ.support) (s t)
  (hst : P.CarriesEnds ⟨P.toColouredXGraph.stabilise J h, s, t⟩ id
    fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) (hP : P.graph.IsTied)

include hR hst hP

/-- **An inserted coupon does not change the entries** for some choices, if the boxes with and
without it end in the same tiles and the divided arc has the same middle as a piece. -/
theorem exists_entry_stabilise (ha : P.source.Fits a) (hb : P.target.Fits b) (ha' : s.Fits a)
    (hb' : t.Fits b) (hm : ∀ z ∈ Icc (-1 : ℝ) 1,
      Γ.arc (J.piece true) (1 / 2, 1 / 2, z) = P.graph.arc J.whole (1 / 2, 1 / 2, z)) :
    ∃ (d : P.Choice a b) (d' : Choice (P := ⟨P.toColouredXGraph.stabilise J h, s, t⟩) a b),
      d'.entry hS R = d.entry hS R := by
  have hm₀ := hm 0 (by norm_num)
  obtain ⟨d₀, d₀', D, I, v, g, g', V, U, θ, κ, -, hpath, hI, hB, hV, hκ, h₁, h₂, h₃⟩ :=
    exists_choices_stabilise hS J h s t hst ha hb hm
  obtain ⟨σ, B, hB₁, hσ₁, hσ₂, hσ₃⟩ := P.exists_shift_stabilise J h s t hst hP ha hb ha' hb' hm₀
  let d : P.Choice a b :=
    { d₀ with
      strips := B
      strips_eq := fun m => hB₁ _
      rises := fun a => a.2 != a.1.2 }
  let d' : Choice (P := ⟨P.toColouredXGraph.stabilise J h, s, t⟩) a b :=
    { d₀' with
      strips := .refl _
      strips_eq := fun _ _ _ => rfl
      rises := fun a => a.2 != a.1.2 }
  refine ⟨d, d', ?_⟩
  obtain ⟨f₀, hf₀, hf₁, hr₀, he⟩ :=
    exists_carried J h hst hP ha hb ha' hb' hm₀ σ d d' hpath rfl rfl (D := D) I hI hR
  have hr := d.isRegular_region hP ha hb
  -- the triangles read backwards, with the dual representatives
  obtain ⟨R₁, ⟨Δ⟩⟩ := R.exists_dual
  have : Nonempty R₁.Label := ⟨Δ.label.symm (Classical.arbitrary _)⟩
  let tri : (P.graph.Flank × Bool) ⊕ (a.Tri ⊕ b.Tri) → C(stdSimplex ℝ (Fin 3), P.space.W) :=
    fun i => backwards (d.region.face i)
  let f : (Γ.Flank × Bool) ⊕ (a.Tri ⊕ b.Tri) → C(stdSimplex ℝ (Fin 3), P.space.W) :=
    fun i => backwards (f₀ i)
  have hr₁ : (P.graph.region d.map.1.1 d.path tri).IsRegular := hr.backwards
  have hr₂ : ((P.graph.region d.map.1.1 d.path tri).withTriangles f).IsRegular := hr₀.backwards
  have ht₂ : ∀ t q, tri (.inr t) q ∈ (𝓡∂ (2 + 1)).boundary P.space.W := by
    rintro (t | t) q
    exacts [P.source.mem_boundary _, P.target.mem_boundary _]
  obtain ⟨A, hA₁, hA₂, hA₃, hA₄⟩ := J.exists_attachment (hB₁ _) hσ₁ hσ₂ hσ₃ (tri := tri) (f := f)
    (fun _ => rfl) ht₂ (fun c _ => hf₀ c _) (fun t => congrArg backwards (hf₁ t)) hr₁
      T.fundamentalGroupEquiv
  obtain ⟨δ, hδ, hδ₁, hδ₂, hδ₃⟩ := J.exists_degrees (fun n z _ hr => J.follow_outward hm₀ _ z hr σ)
    (fun _ => rfl) (fun c _ => hf₀ c _) hA₁ hA₂ hA₃ hA₄ (fun z => @h₁ z) (fun n hn z => @h₂ n hn z)
      @h₃ hr₁ hr₂
  have hs : ∀ (U : (P.graph.region d.map.1.1 d.path tri).System T.fundamentalGroupEquiv) m b,
      U.system.mate b = none → (∀ q, U.place (faceMapping U.system b q) =
        tri (.inl (ringSheet (J.whole, true) m)) q) → U.system.outgoing b = ringLeft m :=
    fun U m e he h => (d.outgoing_backwards_sheet hP ha hb _ U he h).trans (by simp [ringSheet])
  ext j i
  let := Fintype.ofFinite a.Tri
  have := M.finite_marks.to_subtype
  have := N.finite_marks.to_subtype
  refine congrArg (i.1.norm * ·) ((he j i).trans ?_)
  refine (Region.sum_backwards Δ hr₀ hR.isGFusion hR.categoryDim_ne_zero ?_).symm.trans (.trans ?_
    (Region.sum_backwards Δ hr hR.isGFusion hR.categoryDim_ne_zero ?_))
  · simp only [mul_assoc]
    exact Region.IsWeight.frozen_mul _ _ (Region.IsWeight.frozen_mul _ _ fun _ _ _ _ hχ hs =>
      D.weight_congr _ _ _ R (fun c => hχ (.inl c)) fun c => hs (.inl c))
  · refine Eq.trans ?_ (hB.sum_eq hR Δ.symm hκ hV (bijective_endOf P) (t := d.sheet)
      (t' := fun c => f₀ (.inl c)) (f := f) (tri := tri) (fun _ => rfl) (fun _ => rfl)
      (fun i => congrArg backwards (hf₁ i)) ?_ hA₁ hA₂ hA₃ hA₄ hδ hδ₁ hδ₂ hδ₃ hs
      (Ω := fun χ s => d.region.frozen (.inr ∘ .inr) j.1 (Δ.label ∘ χ) s *
        d.region.frozen (.inr ∘ .inl) i.1 (Δ.label ∘ χ) s) ?_ (Sum.elim (fun _ => false)
          fun _ => true) (Sum.elim (fun m => i.2 m) fun n => j.2 n) hr₁ hr₂)
    · have e : ∀ i q, (P.graph.region d.map.1.1 d.path f₀).face (.inr i) q =
          d.region.face (.inr i) q := fun i => DFunLike.congr_fun (hf₁ i)
      exact congrArg (Region.sum _ _ R₁) (funext₂ fun χ s => congrArg (· * _) (congrArg₂ (· * ·)
        (Region.frozen_congr _ (fun i m => congrArg (Δ.label ∘ χ) (e (.inr i) _)) fun i =>
          congrArg s (e (.inr i) _))
        (Region.frozen_congr _ (fun i m => congrArg (Δ.label ∘ χ) (e (.inl i) _)) fun i =>
          congrArg s (e (.inl i) _))))
    · exact fun h hh o near => ContinuousMap.ext fun q => (hf₀ _ q).trans (hσ₁ (h, o) hh _
        (((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem (fun i _ => q.2.1 i) q.2.2
          fun i _ => RibbonGraph.corner_mem _ _ i))
    · intro χ χ' s s' hχ hs
      have e₁ : ∀ i m, tri (.inr i) (sideMiddlePoint m.rev) =
          d.region.face (.inr i) (sideMiddlePoint m) := fun i m => congrArg (d.region.face (.inr i))
        ((map_rev_sideMiddlePoint m.rev).trans (congrArg sideMiddlePoint m.rev_rev))
      have e₂ : ∀ i, tri (.inr i) stdSimplex.barycenter =
          d.region.face (.inr i) stdSimplex.barycenter := fun i =>
        congrArg (d.region.face (.inr i)) map_rev_barycenter
      simp only [e₂] at hs
      replace hχ := fun i m => (congrArg (Δ.label ∘ χ) (e₁ i m)).symm.trans
        ((congrArg Δ.label (hχ i m.rev)).trans (congrArg (Δ.label ∘ χ') (e₁ i m)))
      exact congrArg₂ (· * ·)
        (Region.frozen_congr _ (fun i => hχ (.inr i)) fun i => hs (.inr i))
        (Region.frozen_congr _ (fun i => hχ (.inl i)) fun i => hs (.inl i))
  · simp only [mul_assoc]
    exact Region.IsWeight.frozen_mul _ _ (Region.IsWeight.frozen_mul _ _ (d.isWeight_weight hS _))

/-- **An inserted coupon does not change the matrix.** -/
theorem mat_stabilise :
    mat (P := ⟨P.toColouredXGraph.stabilise J h, s, t⟩) hS R a b = P.mat hS R a b := by
  obtain ⟨P', Γ', J', h', s', t', hs, hs', hst', ha, hb, ha', hb', hm⟩ :=
    P.exists_fits_stabilise J h s t hst a b
  obtain ⟨d, d', e⟩ := exists_entry_stabilise hR J' h' s' t' hst' (hs.isTied hP) ha hb ha' hb' hm
  ext j i
  rw [mat_eq hR (J.isTied hP) ⟨_, hs', ha', hb', d'⟩, mat_eq hR hP ⟨_, hs, ha, hb, d⟩, e]

end FurtherTheory.GraphHQFT.ColouredCobordism

end
