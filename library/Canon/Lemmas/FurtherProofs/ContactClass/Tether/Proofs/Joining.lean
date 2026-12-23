/-
Lemmas only: partners of fixed circles are joined by small moves off a set that shrinks.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.FrameExists
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.PushIsotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.FramePush
import Canon.Lemmas.FloerTheory.Invariance.Slide.Proofs.StageSlide
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.IsotopyOff
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.Shrink

/-!
# Partners joined off a set

Let a closed set shrink to the basepoint, and let one finite set guard all the partners of fixed
circles that miss a moved neighbourhood of the closed set.  Then a relation between partners which
follows diffeotopies, small fingers and thin slides off the closed set holds between any two
partners that are joined by isotopies and handleslides off the basepoint.  The partners on the way
miss the closed set (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Proposition 2.2, Sections 5 and 9).

## Main definitions

* `FurtherProofs.ContactClass.HasGuards W K a P G`: systems `P` off `W` and their guards `G`.
* `FurtherProofs.ContactClass.IsPartner K a P G c`: a partner off `K`.
* `FurtherProofs.ContactClass.FollowsMoves K a P G R`: the relation `R` follows small moves.

## Main results

* `FurtherProofs.ContactClass.FollowsMoves.of_isotopy`: isotopic partners.
* `FurtherProofs.ContactClass.FollowsMoves.of_systemsJoined`: joined partners.
-/

open Set Function Filter Topology HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Isotopy FloerTheory
open FloerTheory.BorderedUniqueness.Glue
open HeegaardFloer.CurveFamily
open FarFloer.Signs (IsTangencyAt SlideFrame IsThinParam thinFamily thinCorners thinFamilyAt_spec)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {W K : Set S} {a b b' : Fin d → Circle → S} {P : (Fin d → Circle → S) → Prop}
  {G : (Fin d → Circle → S) → Set S → Prop}
  {R : (Fin d → Circle → S) → (Fin d → Circle → S) → Prop}

/-- The systems with the property `P` off the set `W` have *guards*: `G c Q` means that the set `Q`
guards the system `c` beside the circles `a`.  One finite set guards all of them that cross `a` and
miss a moved neighbourhood of `K`. -/
structure HasGuards (W K : Set S) (a : Fin d → Circle → S) (P : (Fin d → Circle → S) → Prop)
    (G : (Fin d → Circle → S) → Set S → Prop) : Prop where
  isSystem : ∀ {c}, P c → IsSystem W c
  step : ∀ {c c'}, P c → IsSystemStep W c c' → P c'
  disjoint : ∀ {c Q}, G c Q → Disjoint Q (circleSet a ∪ circleSet c)
  move : ∀ {c c' Q}, Q.Finite → G c Q → IsSmoothCircleIsotopy (W ∪ Q) c c' → G c' Q
  exists_guard : ∀ {U}, IsOpen U → K ⊆ U → ∀ {F}, F.Finite → Disjoint F (circleSet a) →
    ∃ (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (K ∪ F)) (Q : Set S), Q.Finite ∧ Q ⊆ Φ.map 1 '' U ∧
      ∀ c, P c → Crosses a c → Disjoint (Φ.map 1 '' U) (circleSet c) → G c Q

/-- The system `c` is a *partner* of the circles `a` off `K`: it crosses them and has a finite
guard. -/
structure IsPartner (K : Set S) (a : Fin d → Circle → S) (P : (Fin d → Circle → S) → Prop)
    (G : (Fin d → Circle → S) → Set S → Prop) (c : Fin d → Circle → S) : Prop where
  prop : P c
  crosses : Crosses a c
  disjoint : Disjoint K (circleSet c)
  exists_guard : ∃ Q, Q.Finite ∧ G c Q

/-- The relation `R` between partners of the circles `a` off `K` *follows small moves*: it is
transitive and holds for diffeotopies that keep the circles `a`, for small fingers of guarded
circles, and from guarded circles to one thin family of a slide. -/
structure FollowsMoves (K : Set S) (a : Fin d → Circle → S) (P : (Fin d → Circle → S) → Prop)
    (G : (Fin d → Circle → S) → Set S → Prop)
    (R : (Fin d → Circle → S) → (Fin d → Circle → S) → Prop) : Prop where
  trans : ∀ {c₁ c₂ c₃}, IsPartner K a P G c₁ → IsPartner K a P G c₂ → IsPartner K a P G c₃ →
    R c₁ c₂ → R c₂ c₃ → R c₁ c₃
  diffeotopy : ∀ {c c'} (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) K), IsPartner K a P G c →
    IsPartner K a P G c' → (∀ t i, Φ.map t '' range (a i) = range (a i)) →
    range (fun i => Φ.map 1 '' range (c i)) = range (range ∘ c') → R c c'
  finger : ∀ {F : Fin d → ℝ × ℝ → S} {r i u q ρ} {Q : Set S}, Q.Finite → G (bandCurve F 0) Q →
    IsBandFamily (K ∪ Q) F →
    IsTangencyAt F (fun _ u => r * Real.sin u) (fun i => a i ∘ Circle.exp) i u q ρ →
    ∀ᶠ c in 𝓝[>] (0 : ℝ), IsPartner K a P G (bandCurve F (-(c * r), 0)) →
      IsPartner K a P G (bandCurve F (c * r, 0)) →
      R (bandCurve F (-(c * r), 0)) (bandCurve F (c * r, 0)) ∧
        R (bandCurve F (c * r, 0)) (bandCurve F (-(c * r), 0))
  slide : ∀ {L : Set S} (B : SlideFrame S d L) {Q : Set S}, IsClosed L → K ⊆ L → Q.Finite → Q ⊆ L →
    P B.coreCurve → Crosses a B.coreCurve → G B.coreCurve Q →
    Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) →
    Disjoint (thinCorners B) (circleSet a) →
    (∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      P (thinFamily B' ν η) ∧ G (thinFamily B' ν η) Q) →
    ∃ (B' : SlideFrame S d L) (_ : HasSamePants B B') (ν η : ℝ), IsThinParam B' ν η ∧
      Crosses a (thinFamily B' ν η) ∧ R B.coreCurve (thinFamily B' ν η)

/-- Isotopic circles off a closed set are a system when the first ones are. -/
theorem isSystem_of_isotopy {L : Set S} (hL : IsClosed L) (hW : W ⊆ L) (hb : IsSystem W b)
    (hemb : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i))
    (hdis : Pairwise fun i j => Disjoint (range (b' i)) (range (b' j)))
    (hi : IsSmoothCircleIsotopy L b b') : IsSystem W b' := by
  obtain ⟨e, -, -, -, hr⟩ := exists_homeomorphs_of_isotopy hL hi
  refine ⟨hemb, hdis, fun i => ((disjoint_of_isotopy hi).mono hW
    (subset_iUnion (fun i => range (b' i)) i)).symm, ?_⟩
  have hset : (⋃ i, range (b' i)) = e 1 ⁻¹' ⋃ i, range (b i) := by
    rw [preimage_iUnion, ← sUnion_range, ← sUnion_range]
    exact congrArg sUnion hr.symm
  rw [hset, ← preimage_compl, Homeomorph.isPreconnected_preimage]
  exact hb.isPreconnected_compl

/-- **Isotopic partners** off a closed set with a guard are related, both ways. -/
theorem FollowsMoves.of_isotopy (hR : FollowsMoves K a P G R) (hG : HasGuards W K a P G)
    (hWK : W ⊆ K) (ha : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j))) {L Q : Set S}
    (hL : IsClosed L) (hKL : K ⊆ L) (hQ : Q.Finite) (hQL : Q ⊆ L) (hb : P b) (hx : Crosses a b)
    (hbL : Disjoint L (circleSet b)) (hbQ : G b Q) (hb' : P b') (hx' : Crosses a b')
    (hi : IsSmoothCircleIsotopy L b b') : R b b' ∧ R b' b := by
  have hWL : W ∪ Q ⊆ L := union_subset (hWK.trans hKL) hQL
  have hKQ : K ∪ Q ⊆ L := union_subset hKL hQL
  let N : (Fin d → Circle → S) → Prop := fun c =>
    P c ∧ Crosses a c ∧ Disjoint L (circleSet c) ∧ G c Q
  have hN : ∀ {c}, N c → IsPartner K a P G c := fun h =>
    ⟨h.1, h.2.1, h.2.2.1.mono_left hKL, Q, hQ, h.2.2.2⟩
  have hmove : ∀ {c c'}, G c Q → IsSmoothCircleIsotopy L c c' → G c' Q := fun h hi =>
    hG.move hQ h (isSmoothCircleIsotopy_mono hi hWL)
  refine ContactClass.rel_of_isotopy (K := L) (N := N) (R := fun c c' => R c c' ∧ R c' c) hL ha had
    (fun c h => ?_) (fun c c' h hi he hd hx => ?_) (fun c c' h => h.symm)
    (fun c₁ c₂ c₃ h₁ h₂ h₃ h h' => ⟨hR.trans (hN h₁) (hN h₂) (hN h₃) h.1 h'.1,
      hR.trans (hN h₃) (hN h₂) (hN h₁) h'.2 h.2⟩)
    (fun c c' Φ h h' hΦ hΦ' h0 hfix hkeep hc => ?_) (fun F r i₀ u₀ q ρ hF ht => ?_)
    ⟨hb, hx, hbL, hbQ⟩ ⟨hb', hx', disjoint_of_isotopy hi, hmove hbQ hi⟩ hi
  · have hs := hG.isSystem h.1
    exact ⟨hs.isSmoothEmbedding, hs.disjoint, fun i => (h.2.2.1.mono_right
      (subset_iUnion (fun i => range (c i)) i)).symm, h.2.1⟩
  · have hs := hG.isSystem h.1
    exact ⟨hG.step h.1 ⟨hs, isSystem_of_isotopy hL (hWK.trans hKL) hs he hd hi,
      .inl (isSmoothCircleIsotopy_mono hi (hWK.trans hKL))⟩, hx, disjoint_of_isotopy hi,
      hmove h.2.2.2 hi⟩
  · let Ψ : AmbientIsotopy 𝓘(ℝ, ℂ) K := ⟨Φ, hΦ, hΦ', h0, fun t x hx => hfix t x (hKL hx)⟩
    have hback : ∀ t (X : Set S), Ψ.inv.map t '' (Φ t '' X) = X := fun t X =>
      (Φ t).toEquiv.symm_image_image X
    refine ⟨hR.diffeotopy Ψ (hN h) (hN h') hkeep hc, hR.diffeotopy Ψ.inv (hN h') (hN h)
      (fun t i => ?_) ?_⟩
    · exact (congrArg _ (hkeep t i).symm).trans (hback t _)
    · have h := congrArg (image (image (Ψ.inv.map 1))) hc
      rw [← range_comp, ← range_comp] at h
      exact h.symm.trans (congrArg range (funext fun i => hback 1 _))
  · have hF' : IsBandFamily (K ∪ Q) F :=
      ⟨hF.isBand, hF.eq_of_apply_eq, fun i p hp h => hF.notMem i p hp (hKQ h)⟩
    have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * r| < 1 := by
      have h : Tendsto (fun c : ℝ => |c * r|) (𝓝 0) (𝓝 0) := by
        simpa using ((continuous_id.mul continuous_const).abs).tendsto (0 : ℝ)
      exact nhdsWithin_le_nhds (h.eventually_lt_const one_pos)
    by_cases hcore : G (bandCurve F 0) Q
    · exact (hR.finger hQ hcore hF' ht).mono fun c hc h h' => hc (hN h) (hN h')
    · filter_upwards [hsmall] with c hc h
      exact absurd (hmove h.2.2.2 (hF.isSmoothCircleIsotopy_bandCurve (v := (-(c * r), 0)) (v' := 0)
        (by simpa using hc) (by simp))) hcore

/-- **Joined partners** of the circles `a` are related, when the set `K` that they miss shrinks to
the set off which they are joined. -/
theorem FollowsMoves.of_systemsJoined (hR : FollowsMoves K a P G R) (hG : HasGuards W K a P G)
    (hWK : W ⊆ K) (hK : IsClosed K) (hs : ShrinksTo K W)
    (ha : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hb : IsPartner K a P G b) (hb' : IsPartner K a P G b') (hj : SystemsJoined W b b') :
    R b b' := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hoff : ∀ {c} {L : Set S}, P c → Disjoint L (circleSet c) → IsSystem L c := fun {c} L h hd =>
    ⟨(hG.isSystem h).isSmoothEmbedding, (hG.isSystem h).disjoint, fun i =>
      (hd.mono_right (subset_iUnion (fun i => range (c i)) i)).symm,
      (hG.isSystem h).isPreconnected_compl⟩
  have hcl : ∀ {c}, P c → IsClosed (circleSet c) := fun h => isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((hG.isSystem h).isSmoothEmbedding i).contMDiff.continuous).isClosed
  obtain ⟨Q₀, hQ₀, h₀⟩ := hb.exists_guard
  obtain ⟨Q₁, hQ₁, h₁⟩ := hb'.exists_guard
  -- the systems are joined off a neighbourhood of the set
  obtain ⟨O, hO, hKO, hj⟩ := exists_isOpen_systemsJoined (hs.systemsJoined
    (hoff hb.prop hb.disjoint) (hoff hb'.prop hb'.disjoint) hj)
  obtain ⟨U, hU, hKU, hUO⟩ := normal_exists_closure_subset hK
    (hO.sdiff ((hcl hb.prop).union (hcl hb'.prop))) fun x hx => ⟨hKO hx, fun h =>
      h.elim (disjoint_left.1 hb.disjoint hx) (disjoint_left.1 hb'.disjoint hx)⟩
  -- one guard for all partners off the moved neighbourhood
  obtain ⟨Φ, Q, hQ, hQU, hguard⟩ := hG.exists_guard hU hKU (hQ₀.union hQ₁) (disjoint_union_left.2
    ⟨(disjoint_union_right.1 (hG.disjoint h₀)).1, (disjoint_union_right.1 (hG.disjoint h₁)).1⟩)
  set L := Φ.map 1 '' closure U
  have hL : IsClosed L := (Φ.map 1).toHomeomorph.isClosedMap _ isClosed_closure
  have hKL : K ⊆ L := fun x hx => ⟨x, subset_closure (hKU hx), Φ.map_eq_self 1 x (.inl hx)⟩
  have hQL : Q ⊆ L := hQU.trans (image_mono subset_closure)
  have hWL : W ⊆ L := hWK.trans hKL
  have hGQ : ∀ {c}, P c → Crosses a c → Disjoint L (circleSet c) → G c Q := fun h hx hd =>
    hguard _ h hx (hd.mono_left (image_mono subset_closure))
  have hN : ∀ {c}, P c → Crosses a c → Disjoint L (circleSet c) → IsPartner K a P G c :=
    fun h hx hd => ⟨h, hx, hd.mono_left hKL, Q, hQ, hGQ h hx hd⟩
  have hiso : ∀ {c c'}, P c → Crosses a c → Disjoint L (circleSet c) → P c' → Crosses a c' →
      IsSmoothCircleIsotopy L c c' → R c c' := fun h hx hd h' hx' hi =>
    (hR.of_isotopy hG hWK ha had hL hKL hQ hQL h hx hd (hGQ h hx hd) h' hx' hi).1
  have hmove : ∀ {c c'} {L' : Set S}, P c → IsClosed L' → W ⊆ L' → IsSmoothCircleIsotopy L' c c' →
      (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i)) →
      (Pairwise fun i j => Disjoint (range (c' i)) (range (c' j))) → P c' :=
    fun h hL' hW hi he hd => hG.step h ⟨hG.isSystem h,
      isSystem_of_isotopy hL' hW (hG.isSystem h) he hd hi, .inl (isSmoothCircleIsotopy_mono hi hW)⟩
  -- both ends follow the isotopy and cross the fixed circles
  have hend : ∀ {c} {F : Set S}, F.Finite → F ⊆ Q₀ ∪ Q₁ → P c → Crosses a c → G c F →
      Disjoint (closure U) (circleSet c) → ∃ c', P (fun i => Φ.map 1 ∘ c i) ∧
        IsSmoothCircleIsotopy L (fun i => Φ.map 1 ∘ c i) c' ∧ P c' ∧ Crosses a c' ∧
        R c c' ∧ R c' c := by
    intro c F hF hFQ h hx hc hUc
    have hs := hG.isSystem h
    have hKc : Disjoint (K ∪ F) (circleSet c) := disjoint_union_left.2
      ⟨hUc.mono_left (hKU.trans subset_closure), (disjoint_union_right.1 (hG.disjoint hc)).2⟩
    have hi₀ := isSmoothCircleIsotopy_of_ambient (Φ.restrict (union_subset_union_right K hFQ))
      hs.isSmoothEmbedding hs.disjoint hKc
    have hLc : Disjoint L (circleSet fun i => Φ.map 1 ∘ c i) := by
      rw [Manifold3.circleSet_comp]
      exact disjoint_image_of_injective (Φ.map 1).injective hUc
    obtain ⟨c', -, he, hd, -, hi₁, hcr, -, -, -, -⟩ := MOV.exists_transverse_translate
      (fun i => (hs.isSmoothEmbedding i).diffeomorph_comp (Φ.map 1))
      (fun i j hij => by
        simp only [range_comp]
        exact disjoint_image_of_injective (Φ.map 1).injective (hs.disjoint hij))
      (hL.union hF.isClosed) (fun i => ((disjoint_union_left.2 ⟨hLc,
        (disjoint_of_isotopy hi₀).mono_left subset_union_right⟩).mono_right
          (subset_iUnion (fun i => range (Φ.map 1 ∘ c i)) i)).symm) (b := a)
      fun j => (ha j).contMDiff
    have hKF : IsClosed (K ∪ F) := hK.union hF.isClosed
    have hWF : W ⊆ K ∪ F := hWK.trans subset_union_left
    have hi := isSmoothCircleIsotopy_trans hi₀
      (isSmoothCircleIsotopy_mono hi₁ (union_subset_union_left F hKL))
    have hc' := hmove h hKF hWF hi he hd
    refine ⟨c', hmove h hKF hWF hi₀ (fun i => (hs.isSmoothEmbedding i).diffeomorph_comp (Φ.map 1))
      (fun i j hij => ?_), isSmoothCircleIsotopy_mono hi₁ subset_union_left, hc',
      MOV.crosses_symm hcr, hR.of_isotopy hG hWK ha had hKF subset_union_left hF subset_union_right
        h hx hKc hc hc' (MOV.crosses_symm hcr) hi⟩
    simp only [range_comp]
    exact disjoint_image_of_injective (Φ.map 1).injective (hs.disjoint hij)
  obtain ⟨e₀, hP₀, hi₀, he₀, hx₀, hbe, -⟩ := hend hQ₀ subset_union_left hb.prop hb.crosses h₀
    (disjoint_left.2 fun x hx h => (hUO hx).2 (.inl h))
  obtain ⟨e₁, -, hi₁, he₁, hx₁, -, heb⟩ := hend hQ₁ subset_union_right hb'.prop hb'.crosses h₁
    (disjoint_left.2 fun x hx h => (hUO hx).2 (.inr h))
  have hd₀ := disjoint_of_isotopy hi₀
  have hd₁ := disjoint_of_isotopy hi₁
  -- along the chain the circles stay off the moved neighbourhood
  have hchain : ∀ {c}, SystemsJoined L (fun i => Φ.map 1 ∘ b i) c →
      P c ∧ ∀ c', P c' → Crosses a c' → IsSmoothCircleIsotopy L c c' → R e₀ c' := by
    intro c h
    induction h with
    | refl => exact ⟨hP₀, fun c' h hx hi => hiso he₀ hx₀ hd₀ h hx
        (isSmoothCircleIsotopy_trans (isSmoothCircleIsotopy_symm hi₀) hi)⟩
    | @tail c e _ hs₀ ih =>
      obtain ⟨hc, ih⟩ := ih
      refine ⟨hG.step hc (hs₀.mono hWL), fun c' h hx hi => ?_⟩
      obtain ⟨hs₁, hs₂, hs | hs⟩ := id hs₀
      · exact ih c' h hx (isSmoothCircleIsotopy_trans hs hi)
      obtain ⟨B, σ, hB, hslid, hupper⟩ := FarFloer.Signs.exists_slideFrame hL hs₁.isSmoothEmbedding
        hs₁.disjoint hs₁.disjoint_avoid hs
      obtain ⟨A, harc, hcor, hcross⟩ := exists_frame_position B hL ha had
      have hBs : IsSystem L B.coreCurve := hB ▸ hs₁.reindex σ
      have hi₁ : IsSmoothCircleIsotopy L c (B.map A).coreCurve := isSmoothCircleIsotopy_trans
        (hs₁.isSmoothCircleIsotopy (by rw [hB, ← comp_assoc, σ.surjective.range_comp]))
        (isSmoothCircleIsotopy_of_ambient A hBs.isSmoothEmbedding hBs.disjoint
          (disjoint_iUnion_right.2 fun i => (hBs.disjoint_avoid i).symm))
      have hP : P (B.map A).coreCurve := hmove hc hL hWL hi₁ (B.map A).isSmoothEmbedding_coreCurve
        fun i j hij => by
          show Disjoint (range (A.map 1 ∘ B.coreCurve i)) (range (A.map 1 ∘ B.coreCurve j))
          simp only [range_comp]
          exact disjoint_image_of_injective (A.map 1).injective (hBs.disjoint hij)
      have hd := disjoint_of_isotopy hi₁
      -- the thin families are isotopic to the circles after the slide
      have hthin : ∀ B', HasSamePants (B.map A) B' → ∀ ν η, IsThinParam B' ν η →
          IsSmoothCircleIsotopy L e (thinFamily B' ν η) ∧ P (thinFamily B' ν η) :=
        fun B' hB' ν η H => by
          have hi := isSmoothCircleIsotopy_trans (isSmoothCircleIsotopy_of_ambient A
            hs₂.isSmoothEmbedding hs₂.disjoint
            (disjoint_iUnion_right.2 fun i => (hs₂.disjoint_avoid i).symm))
            (FarFloer.Signs.isSmoothCircleIsotopy_thinFamily H (upper := fun j => A.map 1 ∘ e j)
              (by
                rw [hB'.slid, hB'.shape, hB'.chart]
                show range (A.map 1 ∘ e B.slid) = (A.map 1 ∘ B.chart) '' _
                rw [range_comp, hslid, image_comp]
                rfl)
              fun l hl => by
                rw [← B'.range_coreCurve, hB'.coreCurve]
                show range (A.map 1 ∘ e l) = range (A.map 1 ∘ B.coreCurve l)
                rw [range_comp, hupper l (hB'.slid ▸ hl), ← B.range_coreCurve, ← range_comp])
          have ht := thinFamilyAt_spec H (right_mem_Icc.2 zero_le_one)
          exact ⟨hi, hmove (hG.step hc (hs₀.mono hWL)) hL hWL hi (fun k => (ht.1 k).1) ht.2⟩
      obtain ⟨B', hB', ν, η, H, hx', hr⟩ := hR.slide (B.map A) hL hKL hQ hQL hP hcross
        (hGQ hP hcross hd) harc hcor fun B' hB' ν η H => ⟨(hthin B' hB' ν η H).2,
          hG.move hQ (hGQ h hx (disjoint_of_isotopy hi)) (isSmoothCircleIsotopy_mono
            (isSmoothCircleIsotopy_trans (isSmoothCircleIsotopy_symm hi) (hthin B' hB' ν η H).1)
            (union_subset hWL hQL))⟩
      obtain ⟨hi₂, hP'⟩ := hthin B' hB' ν η H
      have hd' := disjoint_of_isotopy hi₂
      exact hR.trans (hN he₀ hx₀ hd₀) (hN hP' hx' hd') (hN h hx (disjoint_of_isotopy hi))
        (hR.trans (hN he₀ hx₀ hd₀) (hN hP hcross hd) (hN hP' hx' hd') (ih _ hP hcross hi₁) hr)
        (hiso hP' hx' hd' h hx (isSmoothCircleIsotopy_trans (isSmoothCircleIsotopy_symm hi₂) hi))
  exact hR.trans hb (hN he₁ hx₁ hd₁) hb' (hR.trans hb (hN he₀ hx₀ hd₀) (hN he₁ hx₁ hd₁) hbe
    ((hchain ((hj.map (Φ.map 1)).mono (image_mono (hUO.trans sdiff_subset)))).2 e₁ he₁ hx₁ hi₁)) heb

end FurtherProofs.ContactClass

end
