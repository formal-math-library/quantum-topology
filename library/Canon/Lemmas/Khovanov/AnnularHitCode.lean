/-
The weighted cube of an annular diagram and of its weighted Gauss code.
-/
import Canon.Lemmas.Diagram.AnnularWeight
import Canon.Lemmas.Khovanov.IsoInvariance
import Canon.Lemmas.Khovanov.WeightedCodeCube
import Canon.Lemmas.Reidemeister.ReadOffIso
import Canon.Lemmas.Reidemeister.Weighted.AnnularHits

/-!
# Annular diagrams and their weighted Gauss codes

An annular code `(A, o)` read off the projection of a link has a weighted Gauss code, the code of
the link with the alternating sums of the meetings with the ray.  Its circles have the weights of
the circles of `A`, so it is bounded, and its weighted cube is the cube of `A` after a relabelling.

## Main results

* `Diagram.AnnularPD.Presents.exists_hitCode`.
-/

open scoped Manifold

namespace Diagram.AnnularPD

open Reidemeister KhovanovB KhovanovB.CircleWeight KhovanovB.WeightedCube

variable {k : ℕ} {A : AnnularPD} {o : A.toPD.Orientation} {P : PlaneDiagram k}

/-- A weighted code whose code is the Gauss code of `(A.toPD, o)` and whose weights are those of
the arcs of `A` is bounded, and its cube is equivalent to the weighted cube of `A`. -/
theorem bounded_and_planarEquiv (A : AnnularPD) (o : A.toPD.Orientation)
    [(gaussOfPD A.toPD o).Planar] (L : Multiset ℤ) (hL : L.card = (gaussOfPD A.toPD o).loops)
    (ω : A.toPD.Crossing × Bool → ℤ)
    (hω : ∀ q, ω q = A.arcSign (A.toPD.edgeOf (pdOutDart A.toPD o q)))
    (hloop : L = Finset.univ.val.map fun l : Fin A.toPD.loops => A.arcSign (Sum.inr l)) :
    let W : WeightedCode ℤ := ⟨_, gaussOfPD A.toPD o, inferInstance, ω, L, hL⟩
    W.IsBounded ∧ ∀ (R : Type*) [CommRing R] (w : W.code.toPD.Edge → ℤ), W.IsEdgeWeight w →
      PlanarEquiv R A.toPD A.arcSign
        (-((Finset.univ.filter fun c => A.toPD.sign o c = -1).card : ℤ))
        (((Finset.univ.filter fun c => A.toPD.sign o c = 1).card : ℤ) -
          2 * ((Finset.univ.filter fun c => A.toPD.sign o c = -1).card : ℤ))
        W.code.toPD w (-W.negCount) (W.posCount - 2 * W.negCount) := by
  intro W
  obtain ⟨hl, e, r, he, ho, -⟩ := isoCarrying_toPD_gaussOfPD A.toPD o
  -- the relabelling is the rotation of the labels
  have h : A.toPD.IsIsoVia (gaussOfPD A.toPD o).toPD (Equiv.refl _) (slotShift A.toPD o) :=
    ⟨rfl, fun c i => edge_shiftDart A.toPD o (c, i), fun c i =>
      ((gaussOfPD A.toPD o).toPD_isOver (shiftDart A.toPD o (c, i))).trans
        (congrArg Prod.snd (dartPassage_shiftDart A.toPD o (c, i)))⟩
  clear hl he ho e r
  have key : ∀ w : W.code.toPD.Edge → ℤ, W.IsEdgeWeight w →
      ∃ ξ : A.toPD.Edge ≃ W.code.toPD.Edge,
        (∀ s z₁ z₂, A.toPD.circleOf s z₁ = A.toPD.circleOf s z₂ ↔
          W.code.toPD.circleOf (CubeRelabel.relabelState (Equiv.refl _) s) (ξ z₁) =
            W.code.toPD.circleOf (CubeRelabel.relabelState (Equiv.refl _) s) (ξ z₂)) ∧
        (∀ d, ξ (A.toPD.edgeOf d) = h.edgeMap (A.toPD.edgeOf d)) ∧
        (∀ s z, circleWeight (W.code.toPD.circleOf (CubeRelabel.relabelState (Equiv.refl _) s)) w
            (W.code.toPD.circleOf (CubeRelabel.relabelState (Equiv.refl _) s) (ξ z)) =
          circleWeight (A.toPD.circleOf s) A.arcSign (A.toPD.circleOf s z)) := by
    intro w hw
    obtain ⟨σ, hσ⟩ := WeightedCode.exists_perm_of_map_eq
      (f := fun l : Fin A.toPD.loops => A.arcSign (Sum.inr l))
      (g := fun l : Fin A.toPD.loops => w (Sum.inr l)) (hloop.symm.trans hw.2.symm)
    let ξ₀ : A.toPD.Edge → W.code.toPD.Edge := fun z => Sum.map id σ (h.edgeMap z)
    have hker : ∀ s z₁ z₂, A.toPD.circleOf s z₁ = A.toPD.circleOf s z₂ ↔
        W.code.toPD.circleOf (CubeRelabel.relabelState (Equiv.refl _) s) (ξ₀ z₁) =
          W.code.toPD.circleOf (CubeRelabel.relabelState (Equiv.refl _) s) (ξ₀ z₂) := fun s z₁ z₂ =>
      (h.circleOf_edgeMap_eq_iff s z₁ z₂).trans
        (WeightedCode.circleOf_permLoops W.code.toPD σ _ _ _)
    have hsurj : Function.Surjective ξ₀ := by
      intro z
      obtain ⟨z', hz'⟩ := h.edgeMap_surjective (Sum.map id σ.symm z)
      refine ⟨z', ?_⟩
      change Sum.map id σ (h.edgeMap z') = z
      rw [hz']
      rcases z with a | l
      · rfl
      · exact congrArg Sum.inr (σ.apply_symm_apply l)
    have hinj : Function.Injective ξ₀ := by
      intro z₁ z₂ hz
      have hz' : h.edgeMap z₁ = h.edgeMap z₂ :=
        (Sum.map_injective.2 ⟨Function.injective_id, σ.injective⟩) hz
      rcases z₁ with a | l <;> rcases z₂ with b | l'
      · induction a using Quotient.inductionOn with | h d => ?_
        induction b using Quotient.inductionOn with | h d' => ?_
        refine congrArg Sum.inl (Quotient.sound ?_)
        rcases (PD.edgeSetoid_iff _ _ _).1 (Quotient.exact (Sum.inl_injective hz')) with e | e
        · exact (A.toPD.edgeSetoid_iff _ _).2 (Or.inl (h.dartEquiv.injective e))
        · rw [h.edge_dartEquiv] at e
          exact (A.toPD.edgeSetoid_iff _ _).2 (Or.inr (h.dartEquiv.injective e))
      · exact absurd hz' Sum.inl_ne_inr
      · exact absurd hz' Sum.inr_ne_inl
      · exact congrArg Sum.inr (Fin.cast_injective _ (Sum.inr_injective hz'))
    refine ⟨Equiv.ofBijective ξ₀ ⟨hinj, hsurj⟩, hker, fun d => rfl, fun s z => ?_⟩
    rw [WeightedCode.circleWeight_equiv (Equiv.ofBijective ξ₀ ⟨hinj, hsurj⟩) (A.toPD.circleOf s)
      (W.code.toPD.circleOf (CubeRelabel.relabelState (Equiv.refl _) s)) w (hker s) z]
    congr 1
    funext x
    change w (ξ₀ x) = A.arcSign x
    induction x using A.toPD.edge_cases with
    | dart d =>
      have hout : ∀ d, o.out d = true →
          w (W.code.toPD.edgeOf (h.dartEquiv d)) = A.arcSign (A.toPD.edgeOf d) := by
        intro d hd
        have e := shiftDart_eq A.toPD o d
        rw [if_pos hd] at e
        change w (W.code.toPD.edgeOf (shiftDart A.toPD o d)) = _
        rw [e, hw.1]
        exact (hω _).trans (by rw [pdOutDart_pdPassage A.toPD o d hd])
      change w (W.code.toPD.edgeOf (h.dartEquiv d)) = _
      cases hd : o.out d
      · have e1 : A.toPD.edgeOf d = A.toPD.edgeOf (A.toPD.edge d) :=
          congrArg Sum.inl (Quotient.sound ((A.toPD.edgeSetoid_iff _ _).2 (Or.inr rfl)))
        have e2 : W.code.toPD.edgeOf (h.dartEquiv d) =
            W.code.toPD.edgeOf (h.dartEquiv (A.toPD.edge d)) :=
          congrArg Sum.inl (Quotient.sound ((PD.edgeSetoid_iff _ _ _).2
            (Or.inr (h.edge_dartEquiv d).symm)))
        rw [e1, e2]
        exact hout _ (by rw [o.out_edge, hd]; rfl)
      · exact hout d hd
    | loop l => exact hσ l
  have hb : W.IsBounded := by
    intro w hw s C
    obtain ⟨ξ, -, -, hcw⟩ := key w hw
    obtain ⟨z, rfl⟩ := W.code.toPD.circleOf_surjective s C
    obtain ⟨z', rfl⟩ := ξ.surjective z
    obtain ⟨s', rfl⟩ :=
      (CubeRelabel.relabelState (Equiv.refl (Fin A.toPD.numCrossings))).surjective s
    rw [hcw]
    exact A.abs_circleWeight_arcSign_le_one _ _
  refine ⟨hb, fun R _ w hw => ?_⟩
  obtain ⟨ξ, hker, hξd, hcw⟩ := key w hw
  have hn : W.negCount = ((Finset.univ.filter fun c => A.toPD.sign o c = -1).card : ℤ) := by
    unfold WeightedCode.negCount
    congr 2
    ext c
    simp [W, PD.sign]
  have hp : W.posCount = ((Finset.univ.filter fun c => A.toPD.sign o c = 1).card : ℤ) := by
    unfold WeightedCode.posCount
    congr 2
    ext c
    simp [W, PD.sign]
  rw [hn, hp]
  refine (planarEquiv_of_relabel (R := R) A.abs_circleWeight_arcSign_le_one (hb w hw)
    (Equiv.refl _) ξ ξ.surjective hker (fun s c => ?_) hcw _ _).symm
    (respectsHomology_weightOps R (hb.isLeeCube hw))
    (respectsHomology_weightOps R (isLeeCube_planar _ _ A.abs_circleWeight_arcSign_le_one))
  simp only [hξd]
  exact h.circleOf_marked_cases s c

/-- **The weighted Gauss code of an annular diagram.**  If `(A, o)` is read off the projection `P`
of a link `K`, then for the list of the meetings of `P` with the ray and Gauss data read off `K`
the hit code is bounded and its cube is equivalent to that of `A`. -/
theorem Presents.exists_hitCode (hA : A.Presents o P)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hP : P.IsProjectionOf K) :
    ∃ (α : ℝ) (N : ℕ) (x : Fin N → Fin k × ℝ) (pt : A.toPD.Crossing → Bool → Fin k × ℝ)
      (h : GaussReadOff (fun _ : Fin k => 2 * Real.pi) (fun i => K i) pt
        (gaussOfPD A.toPD o).sgn (gaussOfPD A.toPD o).nxt (gaussOfPD A.toPD o).loops)
      (_ : h.toGaussCode.Planar),
      IsRayHits P α x ∧ (h.hitCode x).IsBounded ∧
        ∀ (R : Type*) [CommRing R] (w : (h.hitCode x).code.toPD.Edge → ℤ),
          (h.hitCode x).IsEdgeWeight w →
          PlanarEquiv R A.toPD A.arcSign
            (-((Finset.univ.filter fun c => A.toPD.sign o c = -1).card : ℤ))
            (((Finset.univ.filter fun c => A.toPD.sign o c = 1).card : ℤ) -
              2 * ((Finset.univ.filter fun c => A.toPD.sign o c = -1).card : ℤ))
            (h.hitCode x).code.toPD w (-(h.hitCode x).negCount)
            ((h.hitCode x).posCount - 2 * (h.hitCode x).negCount) := by
  obtain ⟨α, x, pt, hx, h, hweight, hloops⟩ := hA.exists_hitWeights hP
  have : (gaussOfPD A.toPD o).Planar := planar_gaussOfPD A.toPD o
  have hG := GaussReadOff.toGaussCode_eq (gaussOfPD A.toPD o) h
  have hpl : h.toGaussCode.Planar := by rw [hG]; exact this
  refine ⟨α, _, x, pt, h, hpl, hx, ?_⟩
  have hL := h.card_loopHitWeights x
  rw [hG] at hL
  have hW : h.hitCode x = ⟨_, gaussOfPD A.toPD o, this, _, _, hL⟩ :=
    WeightedCode.mk_congr hG rfl rfl
  rw [hW]
  exact bounded_and_planarEquiv A o _ hL _ hweight hloops

end Diagram.AnnularPD
