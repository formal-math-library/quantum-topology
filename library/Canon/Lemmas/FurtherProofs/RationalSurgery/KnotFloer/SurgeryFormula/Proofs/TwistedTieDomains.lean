/-
The domains of multiplicity zero of the twisted surgery triangle and their levels.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLevels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.ArcDegrees
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTiePlaces
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTriangle

/-!
# Domains of counted curves

A counted curve of multiplicity zero at the basepoint has a non-negative domain with edges, whose
sum over the far points is the fall of the levels between its vertices.  When this sum is zero
the domain is zero at the far points, so its lower edge stays at one place and the horizontal
segment and the top of the zone of the turns carry the value zero.

## Main definitions

* `KnotFloer.SurgeryFormula.IsCountedDomain`: a non-negative domain of the four families.

## Main results

* `KnotFloer.SurgeryFormula.IsCountedDomain.exists_top`, `places_eq`: the domains of weight zero.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_countedDomain_first`,
  `exists_countedDomain_second`, `exists_countedDomain_middle`, `exists_countedDomain_null`: the
  domains of the four counts.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen Disc)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

open FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsTwistedSystem (families)

/-- *A counted domain*: constant on the regions of the four families and non-negative there. -/
structure IsCountedDomain (F : WindingFrame S (t + 1)) (φ : ℝ) (γ δ : Circle → S) (f : S → ℤ) :
    Prop where
  const : ∀ u ∈ (⋃ i, circleSet (families F φ γ δ i))ᶜ,
    ∀ v ∈ connectedComponentIn (⋃ i, circleSet (families F φ γ δ i))ᶜ u, f v = f u
  nonneg : ∀ u, (∀ i, u ∉ circleSet (families F φ γ δ i)) → 0 ≤ f u

omit [RiemannSurface S] [Nonempty S] in
/-- A function on the regions of some of the four families is one on those of all four. -/
theorem const_of_subset {C : Set S} {f : S → ℤ}
    (hC : C ⊆ ⋃ i, circleSet (families F φ γ δ i))
    (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) :
    ∀ u ∈ (⋃ i, circleSet (families F φ γ δ i))ᶜ,
      ∀ v ∈ connectedComponentIn (⋃ i, circleSet (families F φ γ δ i))ᶜ u, f v = f u :=
  fun u hu v hv => hf u (fun h => hu (hC h)) v
    (connectedComponentIn_mono u (compl_subset_compl.2 hC) hv)

omit [RiemannSurface S] [Nonempty S] in
/-- The members of the four families. -/
theorem subset_families : circleSet F.lower ⊆ ⋃ i, circleSet (families F φ γ δ i) ∧
    circleSet (shiftedFamily F φ γ) ⊆ ⋃ i, circleSet (families F φ γ δ i) ∧
    circleSet (fractionalFamily F δ) ⊆ ⋃ i, circleSet (families F φ γ δ i) ∧
    circleSet F.core ⊆ ⋃ i, circleSet (families F φ γ δ i) :=
  ⟨subset_iUnion (fun i => circleSet (families F φ γ δ i)) 0,
    subset_iUnion (fun i => circleSet (families F φ γ δ i)) 1,
    subset_iUnion (fun i => circleSet (families F φ γ δ i)) 2,
    subset_iUnion (fun i => circleSet (families F φ γ δ i)) 3⟩

namespace IsCountedDomain

variable {f : S → ℤ} (hd : IsCountedDomain F φ γ δ f)
  (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  {e : ℕ} {cs : Fin e → Circle → S} {Q K' C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {R : Set ℝ} (Pf : IsFarPicture F cs Q K' C circ lo hi ch qf z p R)
  (G : IsFarGap T φT ι F σ (K' ∪ C) R η)

include hd D Pf G

omit [RiemannSurface S] [Nonempty S] in
/-- The domain is non-negative at the far points. -/
theorem sum_nonneg : 0 ≤ ∑ u ∈ z, f u :=
  Finset.sum_nonneg fun u hu => hd.nonneg u fun i => D.far_notMem Pf G (Pf.subset hu) i

omit [RiemannSurface S] [Nonempty S] in
/-- **Weight zero**: one value at the ends of the horizontal segment, zero above the turns and no
negative value below them. -/
theorem exists_top (hw : ∑ u ∈ z, f u = 0) :
    ∃ top, b + ε * q < top ∧ top < F.s₀ + η ∧ top < F.s₀ + π ∧
      f (F.band F.μ (F.s₀, -(3 / 5))) = f (F.band F.μ (top, -(3 / 5))) ∧
      f (F.band F.μ (top, 3 / 4)) = 0 ∧ 0 ≤ f (F.band F.μ (top, 5 / 8)) := by
  have hfar : ∀ u ∈ Q, f u = 0 := fun u hu =>
    D.eq_zero_on_far Pf G hd.const
      (fun v hv => hd.nonneg v fun i => D.far_notMem Pf G (Pf.subset hv) i) hw hu
  set top := (b + ε * q + min (F.s₀ + η) (F.s₀ + π)) / 2 with htop
  have hlt : b + ε * q < min (F.s₀ + η) (F.s₀ + π) := lt_min D.lt_gap D.lt_half
  have h1 : b + ε * q < top := by rw [htop]; linarith
  have h2 : top < F.s₀ + η := by
    rw [htop]; linarith [min_le_left (F.s₀ + η) (F.s₀ + π), D.lt_gap]
  have h3 : top < F.s₀ + π := by
    rw [htop]; linarith [min_le_right (F.s₀ + η) (F.s₀ + π), D.lt_half]
  have hθ : (-(3 / 5) : ℝ) ∈ Icc (-(3 / 4) : ℝ) (-(1 / 2)) ∨ (-(3 / 5) : ℝ) = 3 / 4 :=
    Or.inl ⟨by norm_num, by norm_num⟩
  refine ⟨top, h1, h2, h3, ?_, D.band_top_eq_zero Pf G hd.const hfar (Or.inr rfl) h1 h2 h3,
    hd.nonneg _ (D.band_notMem_families (by norm_num) (Or.inr (Or.inl ⟨by norm_num, le_rfl⟩))
      (fun i h => ?_) fun j => D.top_ne_slot h1 (by linarith [Real.pi_pos]) j)⟩
  · rw [D.band_radius_eq_zero Pf G hd.const hfar hθ,
      D.band_top_eq_zero Pf G hd.const hfar hθ h1 h2 h3]
  · have hs : F.s₀ < top := by
      linarith [D.radius_lt, D.neg, mul_nonneg D.width_pos.le (Nat.cast_nonneg (α := ℝ) q)]
    have := G.level i top h 0
    rw [Int.cast_zero, zero_mul, add_zero, abs_of_pos (by linarith)] at this
    linarith

omit [Nonempty S] in
/-- **Weight zero**: the two ends of the lower edge are at one place. -/
theorem places_eq (hw : ∑ u ∈ z, f u = 0) (hι : Topology.IsEmbedding ι) {P : Type*}
    {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ} (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X)
    {C' : Set S} (hC' : C' ⊆ ⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (families F φ γ δ i))
    {x x' : SymmetricProductSpace S (t + 1)} {sA sB : Fin (t + 1) → ℝ}
    (hedge : HasEdgeEnds f F.lower C' x x' sA sB) {A B : Fin (t + 1) → S}
    {πA πB : Fin (t + 1) → Circle ⊕ P} (hA : SymmetricProductSpace.mk A = x)
    (hB : SymmetricProductSpace.mk B = x')
    (hpA : ∀ j, IsAtPlace T ι F a₀ δ₀ σ η X j (A j) (πA j))
    (hpB : ∀ j, IsAtPlace T ι F a₀ δ₀ σ η X j (B j) (πB j)) : πA = πB :=
  have hfar : ∀ u ∈ Q, f u = 0 := fun _ hu =>
    D.eq_zero_on_far Pf G hd.const
      (fun v hv => hd.nonneg v fun i => D.far_notMem Pf G (Pf.subset hv) i) hw hu
  Pf.places_eq hX D.first.frame G hι (hedge.start.trans hA.symm) (hedge.finish.trans hB.symm)
    hpA hpB (D.sameWindows Pf G hd.const hfar fun k θ h _ => hedge.jump k θ fun hm => h (hC' hm))

end IsCountedDomain

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) {p : S}
  (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) (Δ : MultiAnalyticData (D.quadruple p hp))
  {z : Finset S} (hz : ∀ u ∈ z, ∀ i, u ∉ circleSet (families F φ γ δ i))
  {A : ∀ i j, (D.quadruple p hp).Generator i j → ℚ}
  (hA : (D.quadruple p hp).IsLevelSystem z A)

include D

omit [RiemannSurface S] [Nonempty S] in
/-- The two points beside the meridian and the basepoint are off the families. -/
theorem twistedPoints_notMem (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) (r : Fin 3)
    (i : Fin 4) :
    twistedPoints F p r ∉ circleSet (families F φ γ δ i) := by
  have key : ∀ x : ℝ, |x| = 1 / 4 → F.band F.μ (F.s₀, x) ∉ circleSet (families F φ γ δ i) := by
    intro x hx
    rcases eq_or_ne i 3 with rfl | hi
    · exact band_radius_notMem_core (fun e => by norm_num [e] at hx)
        (hx.trans_lt (by norm_num))
    · intro h
      refine D.segment_notMem hx.le ?_
      fin_cases i
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h, absurd rfl hi]
  fin_cases r
  exacts [hp i, key _ (by norm_num), key _ (by norm_num)]

omit [Nonempty S] in
/-- A member of the four families is closed. -/
theorem isClosed_member (i : Fin 4) : IsClosed (circleSet (families F φ γ δ i)) :=
  isClosed_iUnion_of_finite fun k =>
    (isCompact_range ((D.isCurveFamily i).continuous k)).isClosed

include hz hA Δ

variable {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x} {τ : ℝ}

/-- **The domain of a triangle of the first map.** -/
theorem exists_countedDomain_first
    (hL : IsTriangleFamily (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 1) (range ∘ (D.quadruple p hp).curve 2) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac τ L)
    {x : Gen F.lower (shiftedFamily F φ γ)}
    {θ : Gen (shiftedFamily F φ γ) (fractionalFamily F δ)}
    {v : Gen F.lower (fractionalFamily F δ)}
    (u : Weighted.Triangle F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) L x θ v)
    (h0 : IsTriangleMultiplicity (twistedPoints F p 0) u.1.1 0) :
    ∃ (f : S → ℤ) (sa ea sb eb sc ec : Fin (t + 1) → ℝ), IsCountedDomain F φ γ δ f ∧
      A 0 1 x + A 1 2 θ - A 0 2 v = ((∑ w ∈ z, f w : ℤ) : ℚ) ∧
      HasEdgeEnds f F.lower (circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ))
        x.1 v.1 sa ea ∧
      HasEdgeEnds f (fractionalFamily F δ) (circleSet F.lower ∪ circleSet (shiftedFamily F φ γ))
        v.1 θ.1 sc ec ∧
      HasEdgeEnds f (shiftedFamily F φ γ) (circleSet F.lower ∪ circleSet (fractionalFamily F δ))
        θ.1 x.1 sb eb ∧
      (∀ Hγ Hδ : Fin (t + 1) → ℝ → ℝ,
        (∀ k, IsCircleLift F.map (shiftedFamily F φ γ k) (Hγ k)) →
        (∀ k, IsCircleLift F.map (fractionalFamily F δ k) (Hδ k)) →
        ∑ k, (Hγ k (eb k) - Hγ k (sb k)) + ∑ k, (Hδ k (ec k) - Hδ k (sc k)) = 0) ∧
      HasArcs F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) p x.1 θ.1 v.1 (ea - sa)
        (eb - sb) (ec - sc) 0 := by
  obtain ⟨f, sa, ea, sb, eb, sc, ec, hconst, hmult, he₁, he₂, he₃, hsum⟩ :=
    exists_triangle_edges (D.isCurveFamily 0) (D.isCurveFamily 1) (D.isCurveFamily 2) u.1.1
  obtain ⟨f', -, hnn, hmult'⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hL u.2.2
  obtain ⟨s₀, s₁, s₂, -⟩ := subset_families (F := F) (φ := φ) (γ := γ) (δ := δ)
  have hpos : ∀ w, (∀ i, w ∉ circleSet (families F φ γ δ i)) → 0 ≤ f w := fun w hw => by
    rw [(hmult' w (hw 0) (hw 1) (hw 2) (f w)).1 ((hmult w (hw 0) (hw 1) (hw 2) _).2 rfl)]
    exact hnn w ⟨⟨trivial, fun h => h.elim (hw 0) (hw 1)⟩, hw 2⟩
  have hfp : f p = 0 := ((hmult p (hp 0) (hp 1) (hp 2) 0).1 h0).symm
  refine ⟨f, sa, ea, sb, eb, sc, ec,
    ⟨const_of_subset (union_subset (union_subset s₀ s₁) s₂) hconst, hpos⟩, ?_, he₁, he₂, he₃,
    fun Hγ Hδ hγ hδ => ?_, u.1.1, 0, f, sa, ea, sb, eb, sc, ec, u.1.2,
    fun w h₁ h₂ h₃ => (hmult w (fun h => (mem_iUnion.1 h).elim h₁)
      (fun h => (mem_iUnion.1 h).elim h₂) (fun h => (mem_iUnion.1 h).elim h₃) _).2 rfl,
    hconst, he₁, he₃, he₂, hsum, rfl, rfl, rfl, by simp [hfp]⟩
  · have := hA.2 0 1 2 (by decide) (by decide) x θ v u.1.1 (fun _ k => by
      rw [show (D.quadruple p hp).w = fun _ => p from rfl]
      exact (hmult p (hp 0) (hp 1) (hp 2) k).trans (by rw [hfp])) f
      fun w hw => (hmult w (hz w hw 0) (hz w hw 1) (hz w hw 2) _).2 rfl
    rw [Int.cast_sum]
    exact this
  · have := hsum F.map 0 Hγ Hδ (fun k => isCircleLift_zero fun w => F.map_lower k w) hγ hδ
    simpa using this

/-- **The domain of a triangle of the second map.** -/
theorem exists_countedDomain_second
    (hL : IsTriangleFamily (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac τ L)
    {x : Gen F.lower (fractionalFamily F δ)} {θ : Gen (fractionalFamily F δ) F.core}
    {v : Gen F.lower F.core} {ℓ : ZMod m}
    (u : Weighted.Triangle F.lower (fractionalFamily F δ) F.core L x θ v)
    (h0 : IsTriangleMultiplicity (twistedPoints F p 0) u.1.1 0)
    (hℓ : ∃ i j, IsTriangleMultiplicity (twistedPoints F p 1) u.1.1 i ∧
      IsTriangleMultiplicity (twistedPoints F p 2) u.1.1 j ∧ (j : ZMod m) - (i : ZMod m) = ℓ) :
    ∃ (f : S → ℤ) (sa ea sb eb sc ec : Fin (t + 1) → ℝ), IsCountedDomain F φ γ δ f ∧
      A 0 2 x + A 2 3 θ - A 0 3 v = ((∑ w ∈ z, f w : ℤ) : ℚ) ∧
      ((f (F.band F.μ (F.s₀, 1 / 4)) - f (F.band F.μ (F.s₀, -(1 / 4))) : ℤ) : ZMod m) = ℓ ∧
      HasEdgeEnds f F.lower (circleSet (fractionalFamily F δ) ∪ circleSet F.core)
        x.1 v.1 sa ea ∧
      HasEdgeEnds f F.core (circleSet F.lower ∪ circleSet (fractionalFamily F δ))
        v.1 θ.1 sc ec ∧
      HasEdgeEnds f (fractionalFamily F δ) (circleSet F.lower ∪ circleSet F.core)
        θ.1 x.1 sb eb ∧
      (∀ w, γ (Circle.exp w) ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core → HasJump f γ w 0) ∧
      ∀ Hδ Hβ : Fin (t + 1) → ℝ → ℝ,
        (∀ k, IsCircleLift F.map (fractionalFamily F δ k) (Hδ k)) →
        (∀ k, IsCircleLift F.map (F.core k) (Hβ k)) →
        ∑ k, (Hδ k (eb k) - Hδ k (sb k)) + ∑ k, (Hβ k (ec k) - Hβ k (sc k)) = 0 := by
  obtain ⟨f, sa, ea, sb, eb, sc, ec, hconst, hmult, he₁, he₂, he₃, hsum⟩ :=
    exists_triangle_edges (D.isCurveFamily 0) (D.isCurveFamily 2) (D.isCurveFamily 3) u.1.1
  obtain ⟨f', -, hnn, hmult'⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hL u.2.2
  obtain ⟨s₀, -, s₂, s₃⟩ := subset_families (F := F) (φ := φ) (γ := γ) (δ := δ)
  have hpos : ∀ w, (∀ i, w ∉ circleSet (families F φ γ δ i)) → 0 ≤ f w := fun w hw => by
    rw [(hmult' w (hw 0) (hw 2) (hw 3) (f w)).1 ((hmult w (hw 0) (hw 2) (hw 3) _).2 rfl)]
    exact hnn w ⟨⟨trivial, fun h => h.elim (hw 0) (hw 2)⟩, hw 3⟩
  have hfp : f p = 0 := ((hmult p (hp 0) (hp 2) (hp 3) 0).1 h0).symm
  refine ⟨f, sa, ea, sb, eb, sc, ec,
    ⟨const_of_subset (union_subset (union_subset s₀ s₂) s₃) hconst, hpos⟩, ?_, ?_, he₁, he₂, he₃,
    fun w hw => hasJump_zero
      (((D.isClosed_member 0).union (D.isClosed_member 2)).union (D.isClosed_member 3)) hconst hw,
    fun Hδ Hβ hδ hβ => ?_⟩
  · have := hA.2 0 2 3 (by decide) (by decide) x θ v u.1.1 (fun _ k => by
      rw [show (D.quadruple p hp).w = fun _ => p from rfl]
      exact (hmult p (hp 0) (hp 2) (hp 3) k).trans (by rw [hfp])) f
      fun w hw => (hmult w (hz w hw 0) (hz w hw 2) (hz w hw 3) _).2 rfl
    rw [Int.cast_sum]
    exact this
  · obtain ⟨i, j, hi, hj, rfl⟩ := hℓ
    rw [(hmult _ (D.twistedPoints_notMem hp 1 0) (D.twistedPoints_notMem hp 1 2)
        (D.twistedPoints_notMem hp 1 3) i).1 hi,
      (hmult _ (D.twistedPoints_notMem hp 2 0) (D.twistedPoints_notMem hp 2 2)
        (D.twistedPoints_notMem hp 2 3) j).1 hj, ← Int.cast_sub]
    rfl
  · have := hsum F.map 0 Hδ Hβ (fun k => isCircleLift_zero fun w => F.map_lower k w) hδ hβ
    simpa using this

/-- **The domain of a disc of the middle differential.** -/
theorem exists_countedDomain_middle (hJ : (Δ.pairData 0 2 (by decide)).IsPath J)
    {x y : Gen F.lower (fractionalFamily F δ)}
    (u : Disc F.lower (fractionalFamily F δ) J x y)
    (h0 : IsClassMultiplicity (range ∘ F.lower) (range ∘ fractionalFamily F δ)
      (twistedPoints F p 0) u.1.1 0) :
    ∃ (f : S → ℤ) (sa ea sb eb : Fin (t + 1) → ℝ), IsCountedDomain F φ γ δ f ∧
      A 0 2 x - A 0 2 y = ((∑ w ∈ z, f w : ℤ) : ℚ) ∧
      HasEdgeEnds f F.lower (circleSet (fractionalFamily F δ)) x.1 y.1 sa ea ∧
      HasEdgeEnds f (fractionalFamily F δ) (circleSet F.lower) y.1 x.1 sb eb ∧
      (∀ w, γ (Circle.exp w) ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core → HasJump f γ w 0) ∧
      ∀ Hδ : Fin (t + 1) → ℝ → ℝ, (∀ k, IsCircleLift F.map (fractionalFamily F δ k) (Hδ k)) →
        ∑ k, (Hδ k (eb k) - Hδ k (sb k)) = 0 := by
  obtain ⟨f, sa, ea, sb, eb, hconst, hmult, he₁, he₂, hsum⟩ :=
    exists_disc_edges (D.isCurveFamily 0) (D.isCurveFamily 2) u.1.1
  obtain ⟨s₀, -, s₂, -⟩ := subset_families (F := F) (φ := φ) (γ := γ) (δ := δ)
  have hoff : ∀ {w}, (∀ i, w ∉ circleSet (families F φ γ δ i)) →
      w ∈ offCurves (range ∘ families F φ γ δ 0) (range ∘ families F φ γ δ 2) := fun hw h =>
    h.elim (hw 0) (hw 2)
  have hpos : ∀ w, (∀ i, w ∉ circleSet (families F φ γ δ i)) → 0 ≤ f w := fun w hw => by
    obtain ⟨v', hv', -⟩ := u.2.2
    exact GLUA.isClassMultiplicity_nonneg (Δ.pairData 0 2 (by decide)).toNearlySymmetricData hJ
      hv' (hoff hw) ((hmult w (hw 0) (hw 2) _).2 rfl)
  have hfp : f p = 0 := ((hmult p (hp 0) (hp 2) 0).1 h0).symm
  refine ⟨f, sa, ea, sb, eb, ⟨const_of_subset (union_subset s₀ s₂) hconst, hpos⟩, ?_, he₁, he₂,
    fun w hw => hasJump_zero ((D.isClosed_member 0).union (D.isClosed_member 2)) hconst
      fun h => hw (Or.inl h),
    fun Hδ hδ => ?_⟩
  · have := hA.1 0 2 (by decide) x y u.1.1 (fun r k => by
      rw [show (D.quadruple p hp).w r = p from rfl]
      exact (hmult p (hp 0) (hp 2) k).trans (by rw [hfp])) f
      fun w hw => (hmult w (hz w hw 0) (hz w hw 2) _).2 rfl
    rw [Int.cast_sum]
    exact this
  · have := hsum F.map 0 Hδ (fun k => isCircleLift_zero fun w => F.map_lower k w) hδ
    simpa using this

omit hA Δ

variable (hrel : ∀ r N, (D.quadruple p hp).IsDomainRelation r N →
    Finsupp.linearCombination ℤ (fun g => A g.1.1 g.1.2 g.2) r = ((∑ w ∈ z, N w : ℤ) : ℚ))
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  (hnn : ∀ x y u v
    (r : Weighted.Rectangle F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core Jr x y u v),
    ∀ w : S, w ∉ ⋃ i, ⋃ k, range (families F φ γ δ i k) →
      ∀ k, HasRectangleWinding w r.1.1 k → 0 ≤ k)

include hrel hnn

/-- **The domain of a rectangle of the homotopy.** -/
theorem exists_countedDomain_null {x : Gen F.lower (shiftedFamily F φ γ)}
    {θ : Gen (shiftedFamily F φ γ) (fractionalFamily F δ)}
    {θ' : Gen (fractionalFamily F δ) F.core} {v : Gen F.lower F.core}
    (u : Weighted.Rectangle F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core Jr x θ θ' v)
    (h0 : HasRectangleWinding (twistedPoints F p 0) u.1.1 0) :
    ∃ (f : S → ℤ) (sa ea sb eb sc ec : Fin (t + 1) → ℝ), IsCountedDomain F φ γ δ f ∧
      A 0 1 x + A 1 2 θ + A 2 3 θ' - A 0 3 v = ((∑ w ∈ z, f w : ℤ) : ℚ) ∧
      HasEdgeEnds f F.lower (circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core) x.1 v.1 sa ea ∧
      HasEdgeEnds f (fractionalFamily F δ) (circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪
        circleSet F.core) θ'.1 θ.1 sc ec ∧
      HasEdgeEnds f (shiftedFamily F φ γ) (circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core) θ.1 x.1 sb eb := by
  obtain ⟨f, sa, ea, sb, eb, sc, ec, se, ee, hconst, hmult, he₁, -, he₃, he₄⟩ :=
    exists_rectangle_edges (D.isCurveFamily 0) (D.isCurveFamily 1) (D.isCurveFamily 2)
      (D.isCurveFamily 3) u.1.1
  obtain ⟨s₀, s₁, s₂, s₃⟩ := subset_families (F := F) (φ := φ) (γ := γ) (δ := δ)
  have hout : ∀ {w}, (∀ i, w ∉ circleSet (families F φ γ δ i)) →
      w ∉ ⋃ i, ⋃ k, range (families F φ γ δ i k) := fun hw h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hw i hi
  have hpos : ∀ w, (∀ i, w ∉ circleSet (families F φ γ δ i)) → 0 ≤ f w := fun w hw =>
    hnn x θ θ' v u w (hout hw) _ ((hmult w (hw 0) (hw 1) (hw 2) (hw 3) _).2 rfl)
  have hfp : f p = 0 := ((hmult p (hp 0) (hp 1) (hp 2) (hp 3) 0).1 h0).symm
  refine ⟨f, sa, ea, sb, eb, sc, ec,
    ⟨const_of_subset (union_subset (union_subset (union_subset s₀ s₁) s₂) s₃) hconst, hpos⟩, ?_,
    he₁, he₃, he₄⟩
  obtain ⟨N, hN, hiff⟩ := (D.quadruple p hp).exists_rectangleDomain (a := 0) (b := 1) (e := 2)
    (o := 3) (by decide) (by decide) (by decide) (by decide) (x := x) (y := θ) (z := θ') (v := v)
    u.1.1 (fun r => by
      rw [show (D.quadruple p hp).w r = p from rfl]
      exact (hmult p (hp 0) (hp 1) (hp 2) (hp 3) 0).2 hfp.symm)
  have h := hrel _ N hN
  simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul] at h
  rw [h, Finset.sum_congr rfl fun w hw => (hmult w (hz w hw 0) (hz w hw 1) (hz w hw 2) (hz w hw 3)
    (N w)).1 ((hiff w (hout (hz w hw)) (N w)).2 rfl)]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
