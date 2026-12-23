/-
Induction along the hierarchy of a taut piece with pairs of sheets of opposite classes.
-/
import Canon.KnotFloer.Proofs.Fibred.OppositeClasses

/-!
# The hierarchy in pairs

In a taut piece of the three-sphere with connected edge, a suture and nothing to fill, the recursion
of the hierarchy falls back on product sheets only where a class dies off the discs of index zero of
a frame.  Cycles of bands run through filled sutures, so there the product sheet is a disc, and the
conjugate of a product disc is one as well.  So a property of pieces holds of such a piece as soon
as it holds of balls with one suture and passes back from the children of two good sheets of
opposite classes.

## Main results

* `FurtherProofs.PropertyP.property_of_hierarchy_pairs`
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured FarFloer.FibredDetection
open scoped Manifold ContDiff
open private exists_rim_cover subset_or_disjoint_of_isRimPart from
  Canon.Bridge.Proofs.Sutured.Hierarchy.ProductRim

namespace FurtherProofs.PropertyP

variable {O : Set SphereThree} {P : Piece SphereThree} {φ ψ : SphereThree → ℂ}

/-- A product sheet that is a disc. -/
private def IsProductDisc (P : Piece SphereThree) (φ : SphereThree → ℂ) : Prop :=
  IsProductSheet P φ ∧ Nonempty (P.sheet φ ≃ₜ closedBall (0 : ℂ) 1) ∧
    (P.rim φ ∩ P.sutures).Nonempty

/-- The rim of a product disc reaches the sutures. -/
private theorem IsProductDisc.hasReachingRim (h : IsProductDisc P φ) : P.HasReachingRim φ := by
  obtain ⟨hp, ⟨eD⟩, x, hx⟩ := h
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  have hφ : P.IsSheet φ := hp.2.elim (fun h => h.1) fun h => h.1
  have hc : IsConnected (P.sheet φ) := hp.2.elim (fun h => h.2.1) fun h => h.2.1
  intro a _ W hW ⟨w, hw⟩ hpos
  have hT := DiscSurface.isSurfaceOfType_of_homeomorph_closedDisc
    (eD.trans (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun w => by simp))
  obtain ⟨C, hC, hU⟩ := exists_rim_cover hN hφ hc ⟨x, hx.1⟩ hT
  have hone : ⋃ i, C i = C 0 := by
    ext
    simp [Fin.exists_fin_one]
  rcases subset_or_disjoint_of_isRimPart hW (hC 0).isPreconnected
    (hone ▸ hU.symm.subset) with hCW | hCW
  · have hxW : x ∈ W := hCW (hone ▸ hU ▸ hx.1)
    exact absurd (hpos x hxW) (by rw [show P.sign x = 0 from hx.2.2, mul_zero]; exact lt_irrefl _)
  · exact absurd hw (disjoint_left.1 hCW (hone ▸ hU ▸ hW.1 hw))

/-- With nothing to fill the conjugate of a product disc is one. -/
private theorem IsProductDisc.conj (h : IsProductDisc P φ) (hf : P.filled = ∅) :
    IsProductDisc P (starRingEnd ℂ ∘ φ) :=
  ⟨h.1.conj hf, by rw [Piece.sheet_conj_comp]; exact h.2.1,
    by rw [Piece.rim_conj_comp]; exact h.2.2⟩

/-- With nothing to fill, a class that is not zero and dies off the discs of index zero leaves a
product disc. -/
private theorem exists_isProductDisc {F : Frame O P} (hnull : F.IsNullOffBands φ)
    (hφ : P.IsSheet φ) (hne : ¬ IsNullSheet P φ) (ht : P.IsTaut) (hf : P.filled = ∅) :
    ∃ ψ, IsProductDisc P ψ := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  obtain ⟨θ, hθ, hθe⟩ := hnull
  rcases F.zeroDisc_cases (g := sheetClass φ) hφ.continuousOn_sheetClass
      (fun h => hne (hφ.isNullSheet_iff.2 h))
      ⟨θ, hθ, fun x hx => Circle.ext (by
        rw [Circle.coe_exp, hθe x hx, coe_sheetClass (hφ.norm_eq_one x hx.1)])⟩ with
    ⟨P', hc, -⟩ | ⟨D, hD, -, ψ, hψ, hsheet, hrim, -, -, hbψ, hneψ⟩ | ⟨B, ψ, hB, -, hψ, hm, hind⟩
  · exact absurd hc (not_isCancellation_of_filled_eq_empty hf)
  · obtain ⟨x, hx, rfl⟩ := hD.1.1
    have hdisc : Nonempty (P.sheet ψ ≃ₜ closedBall (0 : ℂ) 1) := hsheet ▸ F.isDisc x hx
    have htwo : (P.rim ψ ∩ P.sutures).ncard = 2 := by
      have he : P.rim ψ ∩ P.sutures =
          connectedComponentIn (discSet P F.core F.disc) x ∩ P.sutures := by
        rw [hrim]
        exact Set.ext fun z => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩⟩
      rw [he]
      exact le_antisymm (not_lt.1 fun h => hD.2 ⟨hD.1, h⟩) (F.two_le_crossings x hx fun i =>
        disjoint_left.2 fun y hy h0 => hD.1.2 ⟨mem_image_of_mem _ hx, i, y, hy, h0⟩)
    have hconn : IsConnected (P.sheet ψ) := hsheet ▸ isConnected_connectedComponentIn_iff.2 hx
    exact ⟨ψ, ⟨hψ.hasNormalRim_disc hN ht hdisc htwo hneψ,
      .inr ⟨hψ, hconn, hneψ, hdisc, htwo⟩⟩, hdisc,
      nonempty_of_ncard_ne_zero (htwo.trans_ne two_ne_zero)⟩
  · obtain ⟨k, D, a, b, n, hcyc⟩ := F.exists_bandCycle (g := sheetClass φ)
      ⟨fun _ => 0, continuousOn_const, by simp [hf]⟩
      (fun h => hne (hφ.isNullSheet_iff.2 h)) hB hψ hm hind
    have h := connectedComponentIn_subset _ _ (hcyc.corner 0)
    rw [hf] at h
    exact h.elim

/-- Some good sheet of the class of `φ` with reaching rim has children with the property. -/
private def HasLowSheet (C : Piece SphereThree → Prop) (P : Piece SphereThree)
    (φ : SphereThree → ℂ) : Prop :=
  ∃ χ ε, IsGoodSheet P χ ∧ P.HasReachingRim χ ∧ ¬ IsNullSheet P χ ∧
    (∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
      ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = χ x) ∧
    P.IsAdmissibleWidth χ ε ∧ ∀ P', P.IsChildOfWidth χ ε P' → C P'

variable {P₀ : Piece SphereThree} {C : Piece SphereThree → Prop}

/-- **The recursion for one class.** From a sheet in a set `G` of good sheets of one class with
reaching rims either the property holds already, or the class has a sheet with low children, or the
class of some sheet in `G` dies off the discs of index zero and its children are no higher. -/
private theorem exists_low_or_null {G : (SphereThree → ℂ) → Prop} (hP : IsStage P₀ P)
    (ht : P.IsTaut) (hE : IsConnected P.edge) (hs : P.sutures.Nonempty) (F : Frame O P)
    (hlow : ∀ P', IsStage P₀ P' → P'.IsTaut →
      (∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) → C P')
    (hswap : IsSwapClosed P G) (hG : ∀ χ, G χ → IsGoodSheet P χ ∧ P.HasReachingRim χ ∧
      ∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = χ x)
    (hφ : G φ) (hne : ¬ IsNullSheet P φ) :
    C P ∨ HasLowSheet C P φ ∨ ∃ χ ε, G χ ∧ P.IsAdmissibleWidth χ ε ∧ ¬ IsNullSheet P χ ∧
      (∀ P', P.IsChildOfWidth χ ε P' → ∃ F' : Frame O P',
        Relation.ReflGen (Frame.LeadingLT O) F'.leading F.leading) ∧
      ∃ F' : Frame O P, F'.measure = F.measure ∧ F'.IsNullOffBands χ := by
  rcases F.exists_lower_or_null hswap (fun χ hχ => (hG χ hχ).1.isCutting ht hE hs) ht hE hs hφ hne
    with hdown | ⟨χ, ε, hχ, hε, h⟩
  · exact .inl (hlow P hP ht hdown)
  obtain ⟨hg, hr, hclass⟩ := hG χ hχ
  have hc := hg.isCutting ht hE hs
  rcases h with h | h
  · exact .inr (.inl ⟨χ, ε, hg, hr, fun h => hne (h.of_class hclass), hclass, hε, fun P' hP' =>
      hlow P' (hP.child hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 ⟨ε, hP'⟩)
        (hc.2.2.2.1 P' ⟨ε, hP'⟩) (h P' hP')⟩)
  · exact .inr (.inr ⟨χ, ε, hχ, hε, h⟩)

/-- Being of one class is transitive. -/
private theorem class_trans {χ χ' : SphereThree → ℂ}
    (h : ∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
      ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = χ x)
    (h' : ∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
      ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * χ x = χ' x) :
    ∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
      ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = χ' x := by
  obtain ⟨α, hα, hαe⟩ := h
  obtain ⟨β, hβ, hβe⟩ := h'
  refine ⟨fun x => β x + α x, hβ.add hα, fun x hx => ?_⟩
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc, hαe x hx, hβe x hx]

/-- The recursion for the class of a good sheet, where there is no product disc. -/
private theorem property_or_hasLowSheet (hP : IsStage P₀ P) (ht : P.IsTaut)
    (hE : IsConnected P.edge) (hs : P.sutures.Nonempty) (hf : P.filled = ∅) (F : Frame O P)
    (hlow : ∀ P', IsStage P₀ P' → P'.IsTaut →
      (∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) → C P')
    (hno : ¬ ∃ ψ, IsProductDisc P ψ) (hφ : IsGoodSheet P φ) (hr : P.HasReachingRim φ)
    (hne : ¬ IsNullSheet P φ) : C P ∨ HasLowSheet C P φ := by
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  rcases exists_low_or_null (G := fun χ => IsGoodSheet P χ ∧ P.HasReachingRim χ ∧
      ∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = χ x) hP ht hE hs F hlow
      (fun χ χ' h h1 h2 h3 h4 h5 h6 => ⟨h.1.swap hN hE.isPreconnected h1 h2 h3 h4 h5 h6,
        h.2.1.congr h3, class_trans h.2.2 h4⟩)
      (fun _ h => h) ⟨hφ, hr, fun _ => 0, continuousOn_const, fun x _ => by simp⟩ hne with
    h | h | ⟨χ, -, hχ, -, hneχ, -, F', -, hnull⟩
  exacts [.inl h, .inr h, absurd (exists_isProductDisc hnull hχ.1.1 hneχ ht hf) hno]

/-- The recursion for the class of a product disc. -/
private theorem IsProductDisc.property_or_hasLowSheet (hP : IsStage P₀ P) (ht : P.IsTaut)
    (hE : IsConnected P.edge) (hs : P.sutures.Nonempty) (hf : P.filled = ∅) (F : Frame O P)
    (hlow : ∀ P', IsStage P₀ P' → P'.IsTaut →
      (∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) → C P')
    (hφ : IsProductDisc P φ) : C P ∨ HasLowSheet C P φ := by
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  have hsφ : P.IsSheet φ := hφ.1.2.elim (fun h => h.1) fun h => h.1
  have hne : ¬ IsNullSheet P φ := hφ.1.2.elim (fun h => h.2.2.1) fun h => h.2.2.1
  rcases exists_low_or_null (G := fun χ => (IsGoodSheet P χ ∧ IsProductSheet P χ) ∧
      P.HasReachingRim χ ∧ ∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = χ x) hP ht hE hs F hlow
      (fun χ χ' h h1 h2 h3 h4 h5 h6 => ⟨⟨h.1.1.swap hN hE.isPreconnected h1 h2 h3 h4 h5 h6,
        h.1.2.swap hN h1 h2 h3 h4 h6⟩, h.2.1.congr h3, class_trans h.2.2 h4⟩)
      (fun _ h => ⟨h.1.1, h.2⟩) ⟨⟨⟨hsφ, hφ.1.meetsEdge, hφ.1.1,
        Piece.hasBandRim_of_filled_eq_empty hf φ, .inr hφ.1⟩, hφ.1⟩, hφ.hasReachingRim,
        fun _ => 0, continuousOn_const, fun x _ => by simp⟩ hne with
    h | h | ⟨χ, ε, ⟨⟨hg, hp⟩, hr, hclass⟩, hε, hneχ, hle, -⟩
  · exact .inl h
  · exact .inr h
  have hc := hg.isCutting ht hE hs
  refine .inr ⟨χ, ε, hg, hr, hneχ, hclass, hε, fun P' hP' => ?_⟩
  obtain ⟨F', hF'⟩ := hle P' hP'
  exact hlow P' (hP.child hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 ⟨ε, hP'⟩)
    (hc.2.2.2.1 P' ⟨ε, hP'⟩) ⟨F', Frame.measureLT_of_classRank hF' (hp.classRank_child hP')⟩

/-- **The hierarchy in pairs.** Let `P₀` be a taut piece in the three-sphere with connected edge, a
suture and nothing to fill.  A property of pieces holds of `P₀` if it holds of the balls with one
suture and passes to a piece of this kind from all children of two good sheets with reaching rims
and opposite classes that are not zero. -/
theorem property_of_hierarchy_pairs (h₀ : P₀.IsTaut) (hE₀ : IsConnected P₀.edge)
    (hs₀ : P₀.sutures.Nonempty) (hf₀ : P₀.filled = ∅)
    (hpair : ∀ P φ ψ ε η, P.IsTaut → IsConnected P.edge → P.sutures.Nonempty → P.filled = ∅ →
      IsGoodSheet P φ → IsGoodSheet P ψ → P.HasReachingRim φ → P.HasReachingRim ψ →
      ¬ IsNullSheet P φ → ¬ IsNullSheet P ψ → IsNullSheet P (φ * ψ) →
      P.IsAdmissibleWidth φ ε → P.IsAdmissibleWidth ψ η →
      (∀ P', P.IsChildOfWidth φ ε P' → C P') → (∀ P', P.IsChildOfWidth ψ η P' → C P') → C P)
    (hball : ∀ P : Piece SphereThree, P.IsTaut → P.filled = ∅ →
      Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → IsConnected P.sutures →
        C P) :
    C P₀ := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  obtain ⟨O, hchain, ⟨F₀⟩⟩ := exists_frame h₀ hE₀ hs₀
  have hwf := Frame.wellFounded_measureLT hchain
  suffices h : ∀ m, ∀ P, IsStage P₀ P → P.IsTaut → ∀ F : Frame O P, F.measure = m → C P from
    h _ P₀ .refl h₀ F₀ rfl
  intro m
  induction m using hwf.induction with
  | _ m ih =>
    rintro P hP ht F rfl
    have hlow : ∀ P', IsStage P₀ P' → P'.IsTaut →
        (∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) → C P' :=
      fun P' hP' ht' ⟨F', hF'⟩ => ih _ hF' P' hP' ht' F' rfl
    have hf := hP.filled_eq_empty hf₀
    have hE := hP.isConnected_edge hE₀
    have hs := hP.sutures_nonempty hs₀
    -- two classes with low sheets whose product is zero
    have hjoin : ∀ φ ψ, HasLowSheet C P φ → HasLowSheet C P ψ → IsNullSheet P (φ * ψ) → C P := by
      rintro φ ψ ⟨χ, ε, hg, hr, hne, hclass, hε, hC⟩ ⟨χ', η, hg', hr', hne', hclass', hη, hC'⟩ h
      refine hpair P χ χ' ε η ht hE hs hf hg hg' hr hr' hne hne' ?_ hε hη hC hC'
      rw [mul_comm] at h
      have h1 := isNullSheet_mul_of_class h hclass
      rw [mul_comm] at h1
      exact isNullSheet_mul_of_class h1 hclass'
    by_cases hdisc : ∃ ψ, IsProductDisc P ψ
    · obtain ⟨ψ, hψ⟩ := hdisc
      have hsψ : P.IsSheet ψ := hψ.1.2.elim (fun h => h.1) fun h => h.1
      rcases hψ.property_or_hasLowSheet hP ht hE hs hf F hlow with h | h
      · exact h
      rcases (hψ.conj hf).property_or_hasLowSheet hP ht hE hs hf F hlow with h' | h'
      · exact h'
      refine hjoin _ _ h h' ⟨fun _ => 0, continuousOn_const, fun x hx => ?_⟩
      rw [Pi.mul_apply, comp_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hsψ.norm_eq_one x hx]
      simp
    by_cases hc : HasClassOffFilled P
    swap
    · obtain ⟨he, hconn⟩ :=
        Piece.IsTaut.sphere_of_not_hasClassOffFilled (ManifoldOrientation.sphere 3) ht hs hf hc
      exact hball P ht hf he hconn
    obtain ⟨φ, hφ, hr, hne⟩ := Piece.exists_isGoodSheet_of_filled_eq_empty hN ht hE hs hf hc
    obtain ⟨ψ, hψ, hrψ, hneψ, hopp⟩ := exists_isGoodSheet_oppositeClass ht hE hs hf hφ hne
    rcases property_or_hasLowSheet hP ht hE hs hf F hlow hdisc hφ hr hne with h | h
    · exact h
    rcases property_or_hasLowSheet hP ht hE hs hf F hlow hdisc hψ hrψ hneψ with h' | h'
    · exact h'
    exact hjoin _ _ h h' hopp

end FurtherProofs.PropertyP
