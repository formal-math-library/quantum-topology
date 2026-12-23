/-
Diagrams of a three-manifold with a given code, and the official codes that present it.
-/
import Canon.Bridge.Proofs.Kuperberg.NodeOfCircles
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Links3.Proofs.Kuperberg.CodeDiagram
import Canon.Lemmas.Links3.Proofs.Kuperberg.NodeCopies
import Canon.Lemmas.Links3.Proofs.Kuperberg.SmoothSurface
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Node
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.OfDiscSystem
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.DiagramSystems

/-!
# Diagrams with a given code and codes that present a manifold

Let a crossing code present a three-manifold in the official sense.  Its circles are smooth curves
on a smooth copy of the Heegaard surface.  The copy is the middle surface of a split manifold which
is homeomorphic to the given one, and it is oriented so that the homeomorphism keeps orientation.
This is a diagram of the proofs with the same code, so that both notions agree.

## Main results

* `Published3.Links.CodeDiagram.exists_codeDiagram`: the diagram of the proofs.
* `Published3.Links.CodeDiagram.nonempty_codeDiagram_iff`: the two notions agree.
-/

open Set Function Topology Canon
open scoped Manifold ContDiff Real

namespace Published3.Links.CodeDiagram

variable {M : ClosedOrientedManifold 3} {F : ClosedOrientedManifold 2} {g₁ g' n g : ℕ}
  {c : Canon.CrossingCode g₁ g' n} {H₁ H₂ : Set M.carrier} {incl : F.carrier → M.carrier}
  {a : Fin g' → SimpleClosedCurve (𝓡 2) F.carrier} {b : Fin g₁ → SimpleClosedCurve (𝓡 2) F.carrier}
  {s t : Fin n → ℝ}

/-- Two curves are transverse when every crossing is straightened at some time. -/
theorem isTransverse_of_straight {a b : SimpleClosedCurve (𝓡 2) F.carrier}
    (h : ∀ u v, a u = b v → ∃ (s t : ℝ) (ε : ℤˣ), a s = a u ∧
      Nonempty (StraightCrossing H₁ H₂ incl a b s t ε)) : a.IsTransverse b := by
  intro u v huv
  obtain ⟨s, t, ε, hs, ⟨K⟩⟩ := h u v huv
  obtain ⟨k, rfl⟩ := a.injective_mod _ _ hs
  obtain ⟨l, rfl⟩ := b.injective_mod t v (by rw [← K.eq_point, hs, huv])
  rw [SimpleClosedCurve.velocity_add_int, SimpleClosedCurve.velocity_add_int]
  exact K.span_velocity

/-- The crossings of the straightened families are the given code. -/
theorem isCrossingCode_of_straight (h : c.IsSimple)
    (hst : ∀ x, s x ∈ Ico (0 : ℝ) 1 ∧ t x ∈ Ico (0 : ℝ) 1)
    (hl : ∀ i, (c.lower i).Pairwise fun x y => s x < s y)
    (hu : ∀ j, (c.upper j).Pairwise fun x y => t x < t y)
    (K : ∀ i j, ∀ x ∈ c.lower i, x ∈ c.upper j → StraightCrossing H₁ H₂ incl (a i) (b j) (s x) (t x)
      (bif c.isPositive x then 1 else -1))
    (hK : ∀ i j x (hi : x ∈ c.lower i) (hj : x ∈ c.upper j), PreservesOrientation
      (differential (𝓡 2) (𝓡 2) (K i j x hi hj).chart (a i (s x))).toLinearMap
      (F.orientation.orient (a i (s x))) (euclideanOrientation 2))
    (hall : ∀ i j u v, a i u = b j v → ∃ x ∈ c.lower i, x ∈ c.upper j ∧ a i (s x) = a i u) :
    Kuperberg.IsCrossingCode F.orientation a b c.upper c.lower c.isPositive s t where
  mem_Ico := hst
  existsUnique_upper := h.existsUnique_upper
  existsUnique_lower := h.existsUnique_lower
  pairwise_upper := hu
  pairwise_lower := hl
  eq_point i j p hi hj := (K j i p hj hi).eq_point.symm
  existsUnique_crossing i j u hu' v hv e := by
    obtain ⟨x, hj, hi, hx⟩ := hall j i v u e.symm
    have hs' : s x = v := (a j).injOn_Ico 0 (by simpa using (hst x).1) (by simpa using hv) hx
    have ht' : t x = u := (b i).injOn_Ico 0 (by simpa using (hst x).2) (by simpa using hu')
      (((K j i x hj hi).eq_point.symm.trans hx).trans e.symm)
    refine ⟨x, ⟨hi, hj, ht', hs'⟩, fun y ⟨_, hyj, _, hys⟩ => ?_⟩
    by_contra hne
    have : Std.Symm fun x y => s x ≠ s y := ⟨fun _ _ h => h.symm⟩
    exact List.Pairwise.forall (R := fun x y => s x ≠ s y) ((hl j).imp fun h => h.ne) hyj hj hne
      (hys.trans hs'.symm)
  isPositive_iff i j p hi hj := by
    rw [(K j i p hj hi).isPositiveFrame_iff (hK j i p hj hi)]
    cases c.isPositive p <;> simp

/-- The curves of an embedded family are disjoint. -/
theorem pairwise_disjoint_of_image {k : ℕ} {a : Fin k → SimpleClosedCurve (𝓡 2) F.carrier}
    {α : Fin k → Circle → M.carrier} (ha : ∀ i, incl '' (a i).range = range (α i))
    (hα : IsEmbedding (uncurry α)) : Pairwise fun i j => Disjoint (a i).range (a j).range := by
  refine fun i j hij => disjoint_left.2 fun x hxi hxj => hij ?_
  obtain ⟨u, hu⟩ := (ha i).le (mem_image_of_mem incl hxi)
  obtain ⟨v, hv⟩ := (ha j).le (mem_image_of_mem incl hxj)
  exact (Prod.ext_iff.1 (hα.injective (a₁ := (i, u)) (a₂ := (j, v)) (hu.trans hv.symm))).1

/-- Circles of a family that leave the Heegaard surface connected are a cut system. -/
theorem isCutSystem_of_image {k : ℕ} {a : Fin k → SimpleClosedCurve (𝓡 2) F.carrier}
    {α : Fin k → Circle → M.carrier} (hi : IsEmbedding incl) (hr : range incl = H₁ ∩ H₂)
    (ha : ∀ i, incl '' (a i).range = range (α i))
    (hd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hc : IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (α i))) : IsCutSystem a := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · have h : Disjoint (range (α i)) (range (α j)) := hd hij
    rw [← ha, ← ha] at h
    exact (disjoint_image_iff hi.injective).1 h
  · simp only [← ha, ← image_iUnion, ← hr] at hc
    rw [← image_univ, ← image_sdiff hi.injective, ← compl_eq_univ_sdiff] at hc
    exact ⟨hc.nonempty.of_image, hi.isInducing.isPreconnected_image.1 hc.isPreconnected⟩

/-- A manifold that a simple code presents has a diagram of the proofs with this code. -/
theorem exists_codeDiagram (h : c.IsSimple)
    (hP : (CrossingCodes.ofSimple c h).Presents (Manifold.Orientation.ofOther M.orientation) g) :
    Nonempty (CodeDiagram M c g) := by
  obtain ⟨H₁, H₂, α, β, ⟨hα, hβ, hαs, hβs, ⟨p, q, hd⟩, -⟩, s, t, hst, hl, hu, hx, hall⟩ := hP
  have hs := Bridge.isHeegaardSplitting_toOther hd.isHeegaardSplitting
  obtain ⟨F, incl, a, b, hF, hS, hi, hr, ha, hb, hcross⟩ :=
    exists_smoothSurface hd.isHeegaardSplitting hα hβ hαs hβs hst hl hx hall
  have : ConnectedSpace M.carrier := hs.connectedSpace hi.continuous hr
  have hmeet : ∀ i j u v, a i u = b j v → ∃ x ∈ c.lower i, x ∈ c.upper j ∧
      a i (s x / (2 * π)) = a i u := fun i j u v huv => by
    obtain ⟨z, hz⟩ := (ha i).le (mem_image_of_mem incl (mem_range_self u))
    obtain ⟨w, hw⟩ := (hb j).le (mem_image_of_mem incl (mem_range_self v))
    obtain ⟨x, hxi, hxj, hx⟩ := hall i j z w (hz.trans ((congrArg incl huv).trans hw.symm))
    refine ⟨x, hxi, hxj, hi.injective ((hcross i j x hxi hxj).1.trans ?_)⟩
    rw [hx, hz]
  have hA : IsCutSystem fun i => a (p i) :=
    isCutSystem_of_image hi hr (fun i => ha (p i)) hd.lower_disjoint hd.lower_connected
  have hB : IsCutSystem fun i => b (q i) :=
    isCutSystem_of_image hi hr (fun i => hb (q i)) hd.upper_disjoint hd.upper_connected
  let X : CutVertex g F.carrier :=
    ⟨fun i => a (p i), hA, fun γ hγ => hA.maximal_of_isSurfaceOfType hS γ hγ⟩
  let Y : CutVertex g F.carrier :=
    ⟨fun i => b (q i), hB, fun γ hγ => hB.maximal_of_isSurfaceOfType hS γ hγ⟩
  have hdisc : ∀ {U : Set M.carrier} {γ : Circle → M.carrier},
      (∃ D : Metric.closedBall (0 : ℂ) 1 → M.carrier, IsEmbedding D ∧ range D ⊆ U ∧
        ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = γ u) →
      ∃ D : C(Metric.closedBall (0 : ℂ) 1, U),
        ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : M.carrier) = γ u :=
    fun ⟨D, hD, hDU, hDγ⟩ => ⟨⟨fun z => ⟨D z, hDU (mem_range_self z)⟩,
      hD.continuous.subtype_mk _⟩, hDγ⟩
  obtain ⟨M₀, N, φ, Ψ, hφ, -, hU, hV, hι, hlow, hhigh⟩ :=
    X.exists_node_of_boundingCircles Y hi hs hr
      (fun i => by
        obtain ⟨D, hD, hDU, -, hDα⟩ := hd.lower_bounds i
        obtain ⟨D', hD'⟩ := hdisc ⟨D, hD, hDU, hDα⟩
        exact ⟨α (p i), D', hd.lower_isEmbedding i, ha (p i), hD'⟩)
      (fun i => by
        obtain ⟨D, hD, hDU, -, hDβ⟩ := hd.upper_bounds i
        obtain ⟨D', hD'⟩ := hdisc ⟨D, hD, hDU, hDβ⟩
        exact ⟨β (q i), D', hd.upper_isEmbedding i, hb (q i), hD'⟩)
  have hΨi : ∀ R : Set F.carrier, Ψ '' ((fun p => N.middle.collar (φ p, 0)) '' R) = incl '' R :=
    fun R => by
      rw [image_image]
      exact image_congr fun p _ => hι p
  have hU' := hU.imageHomeomorph Ψ
  have hV' := hV.imageHomeomorph Ψ
  rw [image_inter Ψ.injective, hlow, hhigh] at hU' hV'
  simp only [hΨi] at hU' hV'
  suffices key : ∀ (o : ManifoldOrientation (𝓡 2) F.carrier) (M₀ : ClosedOrientedManifold 3)
      (N : SplittingNode M₀) (φ : F.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier)
      (Ψ : M₀.carrier ≃ₜ M.carrier), IsOrientationPreserving o N.middle.surface.orientation φ →
      (∀ q, Ψ (N.middle.collar (φ q, 0)) = incl q) → Ψ '' closure N.middle.lowSide = H₁ →
      Ψ '' N.middle.lowSideᶜ = H₂ →
      IsTopologicallyOrientationPreserving M₀.orientation M.orientation Ψ →
      Nonempty (CodeDiagram M c g) by
    have : ConnectedSpace M₀.carrier := Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
    rcases isTopologicallyOrientationPreserving_or_neg_of_homeomorph Ψ with hΨ | hΨ
    · exact key F.orientation M₀ N φ Ψ hφ hι hlow hhigh hΨ
    · let D : M₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M₀.reverse.carrier := Diffeomorph.refl (𝓡 3) M₀.carrier ∞
      have hD : IsOrientationPreserving M₀.orientation (-M₀.reverse.orientation) D := by
        rw [show -M₀.reverse.orientation = M₀.orientation from neg_neg M₀.orientation]
        exact isOrientationPreserving_id _
      let N' : SplittingNode M₀.reverse := ⟨N.flow.map D, N.middle.mapReversing D hD⟩
      have hl : N'.middle.lowSide = N.middle.lowSide := by
        change (N.flow.toLinearZeroFlow.map D).lowGraph ∪ (D ∘ N.middle.collar) '' _ = _
        rw [LinearZeroFlow.lowGraph_map, HeegaardFlow.MiddleSurface.lowSide]
        exact congrArg₂ (· ∪ ·) (image_id _) rfl
      refine key (-F.orientation) M₀.reverse N' φ Ψ (isOrientationPreserving_neg_neg_iff.2 hφ) hι
        (by rw [hl]; exact hlow) (by rw [hl]; exact hhigh) ?_
      have h := hΨ.neg_neg_orientations
      rwa [neg_neg] at h
  intro o M₀ N φ Ψ hφ hι hlow hhigh hΨ
  let F' : ClosedOrientedManifold 2 := { carrier := F.carrier, orientation := o }
  have hF' : ConnectedSpace F'.carrier := hF
  have K : ∀ i j, ∀ x ∈ c.lower i, x ∈ c.upper j → StraightCrossing H₁ H₂ incl (a i) (b j)
      (s x / (2 * π)) (t x / (2 * π)) (bif c.isPositive x then 1 else -1) :=
    fun i j x hi hj => (hcross i j x hi hj).2.some
  have hpos := Real.two_pi_pos
  exact ⟨
    { surface := F'
      connectedSpace := hF'
      lowerCurve := a
      upperCurve := b
      pairwise_disjoint_lower := pairwise_disjoint_of_image ha hα
      pairwise_disjoint_upper := pairwise_disjoint_of_image hb hβ
      isTransverse := fun i j => isTransverse_of_straight (H₁ := H₁) (H₂ := H₂) (incl := incl)
        fun u v huv => by
          obtain ⟨x, hj, hi, hx⟩ := hmeet j i u v huv
          exact ⟨_, _, _, hx, ⟨K j i x hj hi⟩⟩
      lowerTime := fun x => s x / (2 * π)
      upperTime := fun x => t x / (2 * π)
      isCrossingCode := isCrossingCode_of_straight (F := F') h
        (fun x => ⟨⟨(div_pos (hst x).1.1 hpos).le, (div_lt_one hpos).2 (hst x).1.2⟩,
          (div_pos (hst x).2.1 hpos).le, (div_lt_one hpos).2 (hst x).2.2⟩)
        (fun i => (hl i).imp fun h => div_lt_div_of_pos_right h hpos)
        (fun j => (hu j).imp fun h => div_lt_div_of_pos_right h hpos) K
        (fun i j x hi hj => (K i j x hi hj).chart_positive (F := F') hφ hι hlow hhigh hΨ) hmeet
      lowerSystem := X
      upperSystem := Y
      lowerIndex := p
      upperIndex := q
      lowerCurve_lowerIndex := fun _ => rfl
      upperCurve_upperIndex := fun _ => rfl
      incl := incl
      low := H₁
      high := H₂
      isEmbedding_incl := hi
      isClosed_low := hs.isClosed_left
      isClosed_high := hs.isClosed_right
      union_eq_univ := hs.union_eq_univ
      range_incl := hr
      cuttingMap_low := hs.nonempty_cuttingMap_left hU' (by
        rw [show (fun i => incl '' (X.curve i).range) = fun i => range (α (p i)) from
          funext fun i => ha (p i)]
        exact hd.lower_connected.isPreconnected)
      cuttingMap_high := hs.nonempty_cuttingMap_right hV' (by
        rw [show (fun i => incl '' (Y.curve i).range) = fun i => range (β (q i)) from
          funext fun i => hb (q i)]
        exact hd.upper_connected.isPreconnected)
      boundsDiscSystem_low := hU'
      boundsDiscSystem_high := hV'
      areOrientedHomeomorphic := fun M' N' φ' Ψ' hφ' hι' hlow' hhigh' =>
        areOrientedHomeomorphic_of_node (F := F') hφ hφ' hι hι' hlow hlow' hhigh hhigh' hΨ }⟩

/-- **Diagrams of a manifold and the codes that present it.**  A manifold has a diagram of the
proofs with a given simple code if and only if the official code presents the manifold. -/
theorem nonempty_codeDiagram_iff (h : c.IsSimple) : Nonempty (CodeDiagram M c g) ↔
    (CrossingCodes.ofSimple c h).Presents (Manifold.Orientation.ofOther M.orientation) g :=
  ⟨fun ⟨D⟩ => presents_of_codeDiagram h D, exists_codeDiagram h⟩

end Published3.Links.CodeDiagram
