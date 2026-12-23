/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PluggedIsotopy
import Canon.Lemmas.FurtherTheorems.SLnInjective.PluggedReplace
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsCircle
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsCrossing
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsPlaced
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsTwist
import Canon.Lemmas.FurtherTheorems.SLnInjective.SkeinFunctional
import Canon.Lemmas.Skein.SLnCut.WallRelations

/-!
# The class of a web as a function of a plugged framed tangle

In a web with a framed tangle plugged into a coordinate ball the tangle is replaced by members of
other classes with the same ends.  The class of the web is a function of the class of the tangle,
which satisfies the interior relations between webs.

## Main definitions

* `FurtherTheorems.SLnInjective.IsReplaced`: the web with a member of another class.
* `FurtherTheorems.SLnInjective.IsWebFunctional`: functions on framed tangles that satisfy the interior
  relations between `n`-webs.

## Main results

* `FurtherTheorems.SLnInjective.IsPlugged.exists_isWebFunctional`: the function.
-/

open scoped Manifold ContDiff
open Set Skein CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a c : ℕ} {ι : Type*} {N M N' M' : ι → ℕ}

/-- Framed tangles with the same oriented points and the same framings show the same pictures. -/
theorem ShowsPictures.congr {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {T : ∀ i, FramedTangleB (N i) (M i)} {T' : ∀ i, FramedTangleB (N' i) (M' i)} {P : ι → Picture}
    (h : ShowsPictures ψ T P) (hw : ∀ i, (T' i).width = (T i).width)
    (hh : ∀ i, (T' i).height = (T i).height)
    (hc : ∀ i, (T' i).orientedCarrier = (T i).orientedCarrier)
    (hf : ∀ i, (T' i).framing = (T i).framing) : ShowsPictures ψ T' P where
  contDiff := h.contDiff
  preserves := h.preserves
  injOn := h.injOn
  mem_box i p hp := by
    rw [hw, hh]
    exact h.mem_box i p hp
  inside i := by
    rw [← h.inside i]
    unfold tanglePicture
    rw [hc, hf]
  carrier_iff i j q hq := by
    rw [hc, hc]
    exact h.carrier_iff i j q hq
  framing_iff i j q hq := by
    rw [hf, hf]
    exact h.framing_iff i j q hq

/-- Having the same ends is symmetric. -/
theorem SameEnds.symm {a' c' : ℕ} {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    (h : SameEnds T T') : SameEnds T' T :=
  ⟨h.width.symm, h.height.symm, fun x v => (h.bot x v).symm, fun x v => (h.top x v).symm⟩

/-- Having the same ends is transitive. -/
theorem SameEnds.trans {a' c' a'' c'' : ℕ} {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    {T'' : FramedTangleB a'' c''} (h : SameEnds T T') (h' : SameEnds T' T'') : SameEnds T T'' :=
  ⟨h.width.trans h'.width, h.height.trans h'.height, fun x v => (h.bot x v).trans (h'.bot x v),
    fun x v => (h.top x v).trans (h'.top x v)⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {Q : Set (EuclideanSpace ℝ (Fin 3))}

/-- Webs with the same framed tangle plugged in which agree outside its box are equal. -/
theorem IsPlugged.eq_of_agreeOutside {T : FramedTangleB a c} {W W' : FramedWeb (𝓡∂ 2) S n}
    (h : IsPlugged φ T W) (h' : IsPlugged φ T W')
    (ha : FramedWeb.AgreeOutside (φ '' tangleBox T.width T.height) W W') : W = W' := by
  have key {X : Type _} {A B D : Set X} (h1 : A ∩ D = B ∩ D) (h2 : A \ D = B \ D) : A = B := by
    rw [← inter_union_sdiff A D, h1, h2, inter_union_sdiff]
  exact FramedWeb.ext (key (h.1.trans h'.1.symm) ha.1) (key (h.2.1.trans h'.2.1.symm) ha.2.1)
    (funext fun k => key ((h.2.2 k).trans (h'.2.2 k).symm) (ha.2.2 k))

/-- In the web `W'` a member of the class `t` with the ends of the framed tangle `T₀` is in the
place of `T₀` in the web `W`. -/
def IsReplaced (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (T₀ : FramedTangleB a c)
    (W : FramedWeb (𝓡∂ 2) S n) {v w : FT} (t : v ⟶ w) (W' : FramedWeb (𝓡∂ 2) S n) : Prop :=
  ∃ (a' c' : ℕ) (T : FramedTangleB a' c'), IsPlain T ∧ SameEnds T₀ T ∧ FT.IsMember t T ∧
    IsPlugged φ T W' ∧ FramedWeb.AgreeOutside (φ '' tangleBox T₀.width T₀.height) W W'

variable {R : Type*} [CommRing R] {q : Rˣ} {T₀ : FramedTangleB a c}
  {W W₁ W₂ : FramedWeb (𝓡∂ 2) S n} {v w : FT} {t : v ⟶ w}

/-- The class of the web depends only on the class of the framed tangle. -/
theorem IsReplaced.mk_eq [T2Space S] (hφ : IsOrientedChart o φ Q)
    (hQ : tangleBox T₀.width T₀.height ⊆ Q) (h₁ : IsReplaced φ T₀ W t W₁)
    (h₂ : IsReplaced φ T₀ W t W₂) : StatedSLnSkein.mk o R q W₁ = StatedSLnSkein.mk o R q W₂ := by
  obtain ⟨a₁, c₁, T₁, hT₁, he₁, hm₁, hp₁, ha₁⟩ := h₁
  obtain ⟨a₂, c₂, T₂, hT₂, he₂, hm₂, hp₂, ha₂⟩ := h₂
  rw [he₁.width, he₁.height] at hQ ha₁ ha₂
  have he := he₁.symm.trans he₂
  obtain ⟨W₃, h1, h2, h3, -⟩ := hp₁.exists_isotopic_of_isMember hφ hQ hT₁ hT₂ he hm₁ hm₂
  have h4 : W₃ = W₂ := by
    refine h2.eq_of_agreeOutside hp₂ ?_
    rw [← he.width, ← he.height]
    exact ⟨h3.1.symm.trans (ha₁.1.symm.trans ha₂.1), h3.2.1.symm.trans (ha₁.2.1.symm.trans ha₂.2.1),
      fun k => (h3.2.2 k).symm.trans ((ha₁.2.2 k).symm.trans (ha₂.2.2 k))⟩
  exact h4 ▸ RingQuot.mkAlgHom_rel R (.inl ⟨_, _, h1, rfl, rfl⟩)

/-- **Pictures in place of a framed tangle.**  Framed tangles that show pictures in the middle of a
box are placed in a larger framed tangle, and this is put in the place of the framed tangle `T₀` of
a web.  The webs are related by a move in a ball with these pictures. -/
theorem ShowsPictures.exists_isReplaced [T2Space S] [Nonempty ι]
    {T : ∀ i, FramedTangleB (N i) (M i)} {P : ι → Picture} (h : ShowsPictures middleBall T P)
    (hT : ∀ i, (T i).width = 1 ∧ (T i).height = 1 ∧ IsPlain (T i)) {x y p v w : List Bool}
    {t : ι → (FT.of x ⟶ FT.of y)} (ht : ∀ i, FT.IsMember (t i) (T i))
    (f : FT.of v ⟶ FT.of p ⊗ FT.of x) (g : FT.of p ⊗ FT.of y ⟶ FT.of w)
    (hφ : IsOrientedBall (thickenedOrientation o) φ) (hφ' : IsOrientedChart o φ Q)
    (hQ : tangleBox T₀.width T₀.height ⊆ Q) (hT₀ : IsPlain T₀) (he₀ : T₀.HasEnds v w)
    (hW : IsPlugged φ T₀ W) :
    ∃ W' : ι → FramedWeb (𝓡∂ 2) S n,
      (∀ i, IsReplaced φ T₀ W (f ≫ (FT.of p ◁ t i) ≫ g) (W' i)) ∧
        FramedWeb.IsBallMove o W' P fun _ => ∅ := by
  obtain ⟨ψ', N', M', U, hU, hUm, hUe, hUv, hUb⟩ := h.exists_placed (fun i => (hT i).2.1)
    (fun i => (hT i).2.2) (h.sameEnds (fun i => (hT i).1) fun i => (hT i).2.1) ht f g
    hT₀.vertical he₀
  choose V hV hVs hVv hVb _ using fun i => (U i).exists_isReparam_hasStraightEnds (hUv i) (hUb i)
  have hw i : (V i).width = (U i).width := (hV i).toTangleB.width_eq.symm
  have hh i : (V i).height = (U i).height := (hV i).toTangleB.height_eq.symm
  have hc i : (V i).orientedCarrier = (U i).orientedCarrier := (hV i).toTangleB.orientedCarrier_eq
  have hVp i : IsPlain (V i) := ⟨hVs i, hVv i, hVb i⟩
  have hVe i : SameEnds T₀ (V i) := (hUe i).trans
    ⟨(hw i).symm, (hh i).symm, fun x v => by rw [hc], fun x v => by rw [hc, hh]⟩
  choose W' hW' _ _ ha using fun i => hW.exists_replace hφ' hQ hT₀ (hVp i) (hVe i)
  refine ⟨W', fun i => ⟨_, _, V i, hVp i, hVe i, FramedHom.IsClassOf.of_freeEndIsotopic (hUm i)
    (FramedTangleB.FixedEndIsotopic.isotopic (hV i).fixedEndIsotopic).freeEndIsotopic, hW' i, ha i⟩,
    (hU.congr hw hh hc fun i => (hV i).framing_eq.symm).isBallMove hφ.1 hφ.2.1
      (fun i => by rw [(hVe i).width, (hVe i).height]) (hφ'.injOn.mono hQ) hW' fun i j =>
        ⟨(ha i).1.symm.trans (ha j).1, (ha i).2.1.symm.trans (ha j).2.1,
          fun k => ((ha i).2.2 k).symm.trans ((ha j).2.2 k)⟩⟩

/-- Every class of framed tangles has a member that can be put in the place of `T₀`. -/
theorem IsPlugged.exists_isReplaced [T2Space S]
    (hφ : IsOrientedBall (thickenedOrientation o) φ) (hφ' : IsOrientedChart o φ Q)
    (hQ : tangleBox T₀.width T₀.height ⊆ Q) (hT₀ : IsPlain T₀) {v w : List Bool}
    (he₀ : T₀.HasEnds v w) (hW : IsPlugged φ T₀ W) (t : FT.of v ⟶ FT.of w) :
    ∃ W', IsReplaced φ T₀ W t W' := by
  obtain ⟨M, T, h1, h2, h3⟩ := exists_circle_pictures
  obtain ⟨W', h4, -⟩ := h1.exists_isReplaced h2 (p := w) (x := []) (y := []) h3
    (t ≫ (ρ_ (FT.of w)).inv) (ρ_ (FT.of w)).hom hφ hφ' hQ hT₀ he₀ hW
  have e : (t ≫ (ρ_ (FT.of w)).inv) ≫ (FT.of w ◁ 𝟙 (𝟙_ FT)) ≫ (ρ_ (FT.of w)).hom = t := by simp
  exact ⟨W' 1, e ▸ h4 1⟩

section Functional

attribute [local instance] FT.strandPairing FT.strandPairing'

/-- The function `l` on framed tangles satisfies the relations between `n`-webs inside the surface,
at `p = q^(1/n)`, for strands of either sign and in every place. -/
def IsWebFunctional (n : ℕ) (p : Rˣ) {X : Type*} [AddCommGroup X] [Module R X] {v w : FT}
    (l : (v ⟶ w) → X) : Prop :=
  ∀ s : Bool, IsSkeinFunctional (FT.of [s]) (FT.of [!s]) p
    (((p ^ n : Rˣ) : R) - (((p ^ n)⁻¹ : Rˣ) : R)) ((-1) ^ (n - 1) * ((p ^ (n ^ 2 - 1) : Rˣ) : R))
    ((-1) ^ (n - 1) * ∑ k ∈ Finset.range n, (((p ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R)) l

/-- The function zero satisfies the relations. -/
theorem isWebFunctional_zero (n : ℕ) (p : Rˣ) {X : Type*} [AddCommGroup X] [Module R X] {v w : FT} :
    IsWebFunctional n p fun _ : v ⟶ w => (0 : X) := fun s =>
  { crossing := fun _ _ => by simp
    kink := fun _ _ => by simp
    circle := fun _ _ => by simp }

/-- The composite with a linear map satisfies the relations too. -/
theorem IsWebFunctional.map {p : Rˣ} {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] {v w : FT} {l : (v ⟶ w) → X} (h : IsWebFunctional n p l) (L : X →ₗ[R] Y) :
    IsWebFunctional n p fun t => L (l t) := fun s =>
  { crossing := fun f g => by
      rw [← map_smul, ← map_smul, ← map_sub, (h s).crossing f g, map_smul]
    kink := fun f g => by rw [(h s).kink f g, map_smul]
    circle := fun f g => by rw [(h s).circle f g, map_smul] }

/-- **The class of a web is a function of the class of a plugged framed tangle**, and this function
satisfies the relations between webs. -/
theorem IsPlugged.exists_isWebFunctional [T2Space S]
    (hφ : IsOrientedBall (thickenedOrientation o) φ) (hφ' : IsOrientedChart o φ Q)
    (hQ : tangleBox T₀.width T₀.height ⊆ Q) (hT₀ : IsPlain T₀) {v w : List Bool}
    (he₀ : T₀.HasEnds v w) (hW : IsPlugged φ T₀ W) (q : Rˣ) :
    ∃ l : (FT.of v ⟶ FT.of w) → StatedSLnSkein n o R q, IsWebFunctional n (q ^ 2) l ∧
      ∀ t W', IsReplaced φ T₀ W t W' → l t = StatedSLnSkein.mk o R q W' := by
  classical
  let l (t : FT.of v ⟶ FT.of w) : StatedSLnSkein n o R q :=
    if h : ∃ W', IsReplaced φ T₀ W t W' then StatedSLnSkein.mk o R q h.choose else 0
  have hl t W' (h : IsReplaced φ T₀ W t W') : l t = StatedSLnSkein.mk o R q W' := by
    have h' : ∃ W', IsReplaced φ T₀ W t W' := ⟨W', h⟩
    exact (dif_pos h').trans (h'.choose_spec.mk_eq hφ' hQ h)
  have he {a x v w : FT} (f : v ⟶ a ⊗ x) (g : a ⊗ x ⟶ w) : f ≫ (a ◁ 𝟙 x) ≫ g = f ≫ g := by simp
  refine ⟨l, isSkeinFunctional_tangle (fun a f g => ?_) (fun a f g => ?_) (fun a f g => ?_), hl⟩
  · obtain ⟨T, h1, h2, h3⟩ := exists_crossing_pictures
    obtain ⟨W', h4, h5⟩ := h1.exists_isReplaced h2 (p := a) (x := [false, false])
      (y := [false, false]) h3 f g hφ hφ' hQ hT₀ he₀ hW
    have h6 := StatedSLnSkein.linearCombination_mk_eq_zero (o := o) (v := q)
      (.inl (.inl (.inl (.inl ⟨W', h5, rfl⟩))))
    rw [← Finsupp.linearCombination_apply] at h6
    simp only [map_sub, Finsupp.linearCombination_single] at h6
    rw [← he f g]
    exact (congrArg₂ (_ • · - _ • ·) (hl _ _ (h4 0)) (hl _ _ (h4 1))).trans
      ((sub_eq_zero.1 h6).trans (congrArg (_ • ·) (hl _ _ (h4 2)).symm))
  · obtain ⟨T, h1, h2, h3⟩ := exists_twist_pictures
    obtain ⟨W', h4, h5⟩ := h1.exists_isReplaced h2 (p := a) (x := [false])
      (y := [false]) h3 f g hφ hφ' hQ hT₀ he₀ hW
    rw [← he f g]
    exact (hl _ _ (h4 0)).trans ((StatedSLnSkein.mk_twist h5).trans
      (congrArg (_ • ·) (hl _ _ (h4 1)).symm))
  · obtain ⟨M, T, h1, h2, h3⟩ := exists_circle_pictures
    obtain ⟨W', h4, h5⟩ := h1.exists_isReplaced h2 (p := a) (x := []) (y := []) h3 f g hφ hφ' hQ
      hT₀ he₀ hW
    have h6 := StatedSLnSkein.linearCombination_mk_eq_zero (o := o) (v := q)
      (.inl (.inl (.inr ⟨W', h5, rfl⟩)))
    rw [← Finsupp.linearCombination_apply] at h6
    simp only [map_sub, Finsupp.linearCombination_single, one_smul] at h6
    rw [← he f g]
    exact (hl _ _ (h4 0)).trans ((sub_eq_zero.1 h6).trans (congrArg (_ • ·) (hl _ _ (h4 1)).symm))

end Functional

end FurtherTheorems.SLnInjective
