/-
Diagrams with wound circles on which a class of fields has torsion generators.
-/
import Canon.Lemmas.Checks.HeegaardFloer.DomainSupport
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Steps
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.TorsionParts
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.ChernVector
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.FrameOfVector
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Overlay
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.ValuePoint
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Windings

/-!
# Wound diagrams for a class of fields

On the surface of a diagram of positive genus wind the upper circles many times, in directions of
which one at most pairs with the first Chern class of a given class of fields.  Then the pairing is
the value of periodic domains at a point of a wound band.  With this point as basepoint the wound
diagram is strongly admissible for the class, and some generator of the class has torsion at the
basepoint of the frame.

## Main results

* `FloerTheory.TwistedInfinity.holdsForWindings_of_values`: windings at a basepoint of given values.
* `FloerTheory.TwistedInfinity.exists_woundOverlay`: the wound diagrams.
-/

open scoped Manifold ContDiff Matrix
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerTheory.TorsionNonvanishing
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FloerAnalysis.MOV (BoundsDiscIn)

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- A circle of a winding bounds a disc where its core does. -/
theorem boundsDiscIn_family {X M : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [TopologicalSpace M] [T2Space M] {d k : ℕ} {F : WindFrame X d k} {n : ℤ} {h : Fin d → ℝ → ℝ}
    (hw : F.IsWinding n h) {A : Finset (Fin k)} {j : Fin d} (hj : ∀ i ∉ A, F.idx i ≠ j) {ι : X → M}
    (hι : Continuous ι) {T : Set M} (hT : ∀ x, ι x ∈ T) (hbd : BoundsDiscIn T (ι ∘ F.core j)) :
    BoundsDiscIn T (ι ∘ F.family A n h j) := by
  have hh := hw.isSmallTranslate
  obtain ⟨H, hH, h0, h1⟩ := F.exists_homotopy_family A n (fun j => (hh.contDiff j).continuous)
    hh.periodic j
  obtain ⟨f, hf, hfu⟩ := MOV.exists_disc_of_homotopy (A := T) (G := fun p => ι (H p))
    (hι.comp hH) (fun t _ u => hT (H (t, u))) (by
      simp only [h0, F.family_zero_eq_core hj]
      exact hbd)
  exact ⟨f, hf, fun ζ u hζ => (hfu ζ u hζ).trans (congrArg ι (h1 u))⟩

omit [CompactSpace Y] in
/-- A diagram is admissible if its circles and its basepoint are those of an admissible pointed
diagram. -/
theorem isAdmissible_of_homeomorph {P : PointedDiagram} (hP : P.IsAdmissible)
    {E : AnalyticDiagram o} (e : P.Surface ≃ₜ E.Surface)
    (hl : range (fun i => range (e ∘ P.lower i)) = range (range ∘ E.lower))
    (hu : range (fun i => range (e ∘ P.upper i)) = range (range ∘ E.upper))
    (hw : e '' range P.w = {E.basepoint}) : E.IsAdmissible := by
  have hι := E.isDiagram.complexStructure
  have h := IsAdmissibleDiagram.image (hι.isEmbedding.comp e.isEmbedding) hP
  rw [IsAdmissibleDiagram, circleSet_comp, circleSet_comp, image_comp, image_comp, image_comp,
    image_comp, ← Transport.circleSet_eq_image hl, ← Transport.circleSet_eq_image hu, hw,
    image_singleton, image_univ, e.surjective.range_eq, image_univ, hι.range_eq] at h
  rw [AnalyticDiagram.IsAdmissible, IsAdmissibleDiagram, circleSet_comp, circleSet_comp]
  exact h

section Admissible

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {n : ℤ} {h : Fin d → ℝ → ℝ}

/-- **A winding is strongly admissible** at any basepoint for the classes of fields whose first
Chern class pairs with periodic domains to twice their value at the basepoint of the frame. -/
theorem isAdmissibleFor_of_pairing (hw : F.IsWinding n h) (hn : n ≠ 0) {A : Finset (Fin k)}
    {E : AnalyticDiagram o} (e : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface)
    (hl : range (fun i => range (e ∘ F.lower i)) = range (range ∘ E.lower))
    (hu : range (fun i => range (e ∘ F.family A n h i)) = range (range ∘ E.upper))
    {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (hs : ∀ P : E.Surface → ℤ,
      IsPeriodicDomain univ (circleSet E.lower) (circleSet E.upper) {E.basepoint} P →
      HasChernPairing o E.lowerBody E.upperBody (fun i => E.inclusion ∘ E.lower i)
        (fun i => E.inclusion ∘ E.upper i) (extend E.inclusion P 0) s (2 * P (e F.z))) :
    E.IsAdmissibleFor .infinity s := by
  refine ⟨fun _ φ hφ ⟨y, hy, hy0⟩ m hm => ?_, fun h => absurd (mem_univ (-1 : ℤ)) h⟩
  have hP := Orientation.isPeriodicDomain_comp_inclusion E hφ
  have hinj := E.isDiagram.complexStructure.isEmbedding.injective
  have hval : (m : ℤ) = φ (E.inclusion (e F.z)) := by
    have := SpinAdmissible.hasChernPairing_unique E.isDiagram.isPointed hm
      (Checks.DomainSupport.hasChernPairing_congr (fun y hy => ?_) (hs _ hP))
    · simp only [comp_apply] at this
      omega
    · obtain ⟨p, rfl⟩ := E.isDiagram.complexStructure.range_eq.ge hy.1
      exact hinj.extend_apply _ _ _
  -- off the circles
  have hoff (p : X) : E.inclusion (e p) ∈ (E.lowerBody ∩ E.upperBody) \
      (circleSet (fun i => E.inclusion ∘ E.lower i) ∪ circleSet fun i => E.inclusion ∘ E.upper i) ↔
      p ∉ circleSet F.lower ∪ circleSet (F.family A n h) := by
    rw [Orientation.offCircles_eq_image, hinj.mem_set_image]
    show e p ∉ circleSet E.lower ∪ circleSet E.upper ↔ _
    rw [Transport.circleSet_eq_image hl, Transport.circleSet_eq_image hu, ← image_union]
    exact not_congr (e.injective.mem_set_image (a := p))
  have hsurj {y : Y} (hy : y ∈ E.lowerBody ∩ E.upperBody) : ∃ p, E.inclusion (e p) = y := by
    obtain ⟨q, rfl⟩ := E.isDiagram.complexStructure.range_eq.ge hy
    exact ⟨e.symm q, congrArg _ (e.apply_symm_apply q)⟩
  have hPe : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h))
      {e.symm E.basepoint} (φ ∘ E.inclusion ∘ e) := by
    refine IsPeriodicDomain.comp (f := e) (φ := φ ∘ E.inclusion) e.toHomeomorph.isEmbedding ?_
    rwa [image_univ_of_surjective (EquivLike.surjective e), image_singleton, e.apply_symm_apply,
      ← Transport.circleSet_eq_image hl, ← Transport.circleSet_eq_image hu]
  by_contra! hle
  have h0 := hw.eq_zero_of_nonneg hn (isPeriodicDomain_mul
    (InfinityLarge.isPeriodicDomain_sub_const hPe (p := F.z)) (-1)) fun p hp => by
      have := hle _ ((hoff p).2 hp)
      rw [comp_apply, comp_apply, comp_apply, comp_apply, ← hval]
      omega
  have hconst {p : X} (hp : p ∉ circleSet F.lower ∪ circleSet (F.family A n h)) :
      φ (E.inclusion (e p)) = m := by
    have := h0 p hp
    rw [comp_apply, comp_apply, comp_apply, comp_apply, ← hval] at this
    omega
  obtain ⟨p, rfl⟩ := hsurj hy.1
  obtain ⟨q, hq⟩ := hsurj (E.isDiagram.isPointed.basepoint_mem 0).1
  have hb := hφ.2.1 _ (mem_singleton (E.inclusion E.basepoint))
  rw [← hq, hconst ((hoff q).1 (hq ▸ E.isDiagram.isPointed.basepoint_mem 0))] at hb
  exact hy0 ((hconst ((hoff p).1 hy)).trans hb)

end Admissible

/-- **Windings at a basepoint with given values**: let `v` give the pairings of `s` with the jumps
of periodic domains across the lower circles.  If the values at `w` of the periodic domains of a
winding by many turns are the opposites of these pairings, then the diagrams with basepoint `w` are
strongly admissible for `s`, and `s` has a generator there, with torsion at the basepoint of the
frame. -/
theorem holdsForWindings_of_values (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {v : Fin (D.genus + 1 - 1) → ℤ}
    (hv : IsChernVector D s v) {k : ℕ} {F : WindFrame D.Surface (D.genus + 1 - 1) k}
    (hFl : F.lower = D.lower) (A : Finset (Fin k)) :
    HoldsForWindings F fun N h hw => ∀ w ∉ circleSet F.lower ∪ circleSet (F.family A (-(N : ℤ)) h),
      (∀ (f : D.Surface → ℤ) (x : Fin (D.genus + 1 - 1) → ℤ),
        IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A (-(N : ℤ)) h)) {F.z} f →
        (∀ i θ, F.lower i (Circle.exp θ) ∉ circleSet (F.family A (-(N : ℤ)) h) →
          HasJump f (F.lower i) θ (x i)) → f w = -(x ⬝ᵥ v)) →
      ∀ E e, ∀ hE : IsOverlay D (F.family A (-(N : ℤ)) h) w E e, E.IsAdmissibleFor .infinity s ∧
        ∃ x : (windDiagram hd A hw).Generator, IsTorsionAt _ x ∧
          ∃ r, x.1 = SymmetricProductSpace.mk r ∧ ∃ y ∈ E.spinGenerators s,
            y.1 = SymmetricProductSpace.mk fun i =>
              e (r (Fin.cast (congrArg (· + 1 - 1) hE.genus_eq) i)) := by
  obtain ⟨N₁, h₁⟩ := F.exists_mem_spinGenerators_of_steps hd (F.exists_steps hd) A o
  refine ⟨N₁ + 1, fun N hN => ?_⟩
  obtain ⟨δ, hδ, h₁⟩ := h₁ N (by omega)
  refine ⟨δ, hδ, fun h hflat hw w hwo hwv E e hE => ?_⟩
  have hla : IsAttachingFamily F.lower w := F.isAttachingFamily_lower fun h => hwo (Or.inl h)
  have hbz := hw.isAttachingFamily A
  have hub : IsAttachingFamily (F.family A (-(N : ℤ)) h) w :=
    ⟨hbz.1, hbz.2.1, hbz.2.2.1, fun h => hwo (Or.inr h)⟩
  have hab := isTransversePair_of_crosses (hw.isSmallTranslate.crosses_lower_family A)
  have hel : range (fun i => range (e ∘ F.lower i)) = range (range ∘ E.lower) := by
    rw [hFl]
    exact hE.range_lower
  -- the pairing is read at the basepoint of the frame
  have hpair (P : E.Surface → ℤ)
      (hP : IsPeriodicDomain univ (circleSet E.lower) (circleSet E.upper) {E.basepoint} P) :
      HasChernPairing o E.lowerBody E.upperBody (fun i => E.inclusion ∘ E.lower i)
        (fun i => E.inclusion ∘ E.upper i) (extend E.inclusion P 0) s (2 * P (e F.z)) := by
    have hPe : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A (-(N : ℤ)) h)) {w}
        (P ∘ e) := by
      refine IsPeriodicDomain.comp (f := e) e.toHomeomorph.isEmbedding ?_
      rwa [image_univ_of_surjective (EquivLike.surjective e), image_singleton, hE.apply_basepoint,
        ← Transport.circleSet_eq_image hel, ← Transport.circleSet_eq_image hE.range_upper]
    have := F.isOfType.compactSpace
    obtain ⟨x, y, -, hx, -, -⟩ := exists_null_jumps F.isOfType hla hub hab hPe
    have hQ : P (e w) - P (e F.z) = -(x ⬝ᵥ v) := hwv (fun p => P (e p) - P (e F.z)) x
      (InfinityLarge.isPeriodicDomain_sub_const hPe) fun i θ hθ => by
        have := (hx i θ hθ).sub (hasJump_const (P (e F.z)))
        rwa [sub_zero] at this
    rw [hE.apply_basepoint, hP.2.1 _ (mem_singleton _), zero_sub, neg_inj] at hQ
    refine Checks.DomainSupport.hasChernPairing_congr (fun y hy => ?_)
      (hQ ▸ hv _ w E e hE _ x (hFl ▸ hPe) (hFl ▸ hx))
    obtain ⟨q, rfl⟩ := E.isDiagram.complexStructure.range_eq.ge hy.1
    rw [E.isDiagram.complexStructure.isEmbedding.injective.extend_apply,
      ← e.apply_symm_apply q, hE.inclusion_apply,
      D.isDiagram.complexStructure.isEmbedding.injective.extend_apply, comp_apply]
  exact ⟨isAdmissibleFor_of_pairing hw (by omega) e hel hE.range_upper hpair,
    h₁ h hflat hw E s e _ hE.isOrientationPreservingOn hel hE.range_upper hpair⟩

/-- **Wound diagrams for a class of fields**: all windings of some even frame, by many turns and
along flat translates, are on diagrams of the manifold.  These are admissible, strongly so for the
class, and the class has a generator there, with torsion at the basepoint of the frame. -/
theorem exists_woundOverlay (D : AnalyticDiagram o) (hD : 0 < D.genus)
    (hM : intersectionMatrix D.lower D.upper ≠ 0)
    (hDe : ∀ (ha : ∀ i, Continuous (D.lower i)) (hb : ∀ i, Continuous (D.upper i)) x y,
      IsNullCombination ha hb x y → Even (∑ i, x i))
    (hd : 0 < D.genus + 1 - 1) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ (k : ℕ) (F : WindFrame D.Surface (D.genus + 1 - 1) k), F.lower = D.lower ∧
      IsEvenPair F.lower F.core ∧
      ∀ A : Finset (Fin k), A = Finset.univ → HoldsForWindings F fun N h hw =>
        ∃ w : D.Surface, (∃ E e, IsOverlay D (F.family A (-(N : ℤ)) h) w E e) ∧
          ∀ E e, ∀ hE : IsOverlay D (F.family A (-(N : ℤ)) h) w E e, E.IsAdmissible ∧
            E.IsAdmissibleFor .infinity s ∧
            ∃ x : (windDiagram hd A hw).Generator, IsTorsionAt _ x ∧
              ∃ r, x.1 = SymmetricProductSpace.mk r ∧ ∃ y ∈ E.spinGenerators s,
                y.1 = SymmetricProductSpace.mk fun i =>
                  e (r (Fin.cast (congrArg (· + 1 - 1) hE.genus_eq) i)) := by
  obtain ⟨v, hv⟩ := exists_chernVector D s
  obtain ⟨k, F, c, hFl, hFe, hbd, hc, hcv⟩ := exists_evenFrame_of_vector D hM hDe v
  refine ⟨k, F, hFl, hFe, fun A hA => ?_⟩
  obtain ⟨N₁, h₁⟩ := holdsForWindings_of_values D hd hv hFl A
  refine ⟨N₁ + ∑ i, (c i).natAbs + 1, fun N hN => ?_⟩
  have hcn (i : Fin k) : |c i| < |-(N : ℤ)| := by
    have := Finset.single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    rw [abs_neg, Int.abs_eq_natAbs, Nat.abs_cast]
    omega
  obtain ⟨δ, hδ, h₁⟩ := h₁ N (by omega)
  refine ⟨δ, hδ, fun h hflat hw => ?_⟩
  obtain ⟨w, hwo, hadm, hwv⟩ := exists_point_of_vector hw hd (by omega) hA hc hcn (hFl ▸ hcv)
  have hbz := hw.isAttachingFamily A
  refine ⟨w, exists_isOverlay D hD (hFl ▸ F.isAttachingFamily_lower fun h => hwo (Or.inl h))
    ⟨hbz.1, hbz.2.1, hbz.2.2.1, fun h => hwo (Or.inr h)⟩
    (hFl ▸ isTransversePair_of_crosses (hw.isSmallTranslate.crosses_lower_family A))
    (fun j => boundsDiscIn_family hw (fun i hi => (hi (hA ▸ Finset.mem_univ i)).elim)
      D.isDiagram.complexStructure.isEmbedding.continuous
      (fun x => (D.isDiagram.complexStructure.range_eq.le (mem_range_self x)).2) (hbd j)),
    fun E e hE =>
      ⟨isAdmissible_of_homeomorph hadm e.toHomeomorph ?_ hE.range_upper
        ((congrArg (e '' ·) (range_const (ι := Fin 1))).trans
          (image_singleton.trans (congrArg _ hE.apply_basepoint))),
      h₁ h hflat hw w hwo hwv E e hE⟩⟩
  rw [← hE.range_lower, ← hFl]
  rfl

end FloerTheory.TwistedInfinity

end
