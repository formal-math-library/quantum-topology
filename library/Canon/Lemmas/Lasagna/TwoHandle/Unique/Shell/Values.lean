/-
The values of isotopic and moved diagrams and of diagrams inserted into diagrams with one ball.
-/
import Canon.Lasagna.Transport
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.TwoHandle.ValueClass
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Values of diagrams with one ball outside

The class of the value of a diagram with a cable as output is unchanged by isotopies rel boundary
and by supported families of the open ball.  If a diagram is made by inserting one into a diagram
with one ball, its value is that of the outer diagram at the value of the inner one.

## Main results

* `Lasagna.cabledValue_eq_of_isIsotopicRel`, `Lasagna.cabledValue_eq_of_isImageUnder`.
* `Lasagna.cabledValue_of_oneBall`.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {A : Theory.{v} R N} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {ι : Type} [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink}

/-- Isotopic diagrams have the same class of value. -/
theorem cabledValue_eq_of_isIsotopicRel {D D' : Diagram Ls (cable T k)} (h : D.IsIsotopicRel D')
    (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)) :
    cabledValue A D' d v = cabledValue A D d v := by
  rw [cabledValue_eq, cabledValue_eq, A.evaluate_isotopic' D D' h d v]

/-- The identity of the sphere maps every link to itself. -/
theorem isMappedTo_refl (K : SphereLink) :
    K.IsMappedTo (Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞) K := by
  simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]

/-- A family supported in the open ball keeps the class of the value. -/
theorem cabledValue_eq_of_isImageUnder {Θ : ℝ → E4 → E4}
    (hΘ : Manifold.IsSupportedFamily (ball 0 1) Θ) {D D' : Diagram Ls (cable T k)}
    (h : IsImageUnder (Θ 1) D.ball D.surface D'.ball D'.surface) (d : ι → ℤ × ℤ)
    (v : ∀ j, A.space (Ls j) (d j)) :
    cabledValue A D' d v = cabledValue A D d v := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toFun := Θ 1
      invFun := Θ' 1
      left_inv := fun x => (hinv 1 x).1
      right_inv := fun x => (hinv 1 x).2
      contMDiff_toFun := (hΘ.contDiff 1).contMDiff
      contMDiff_invFun := (hΘ'.contDiff 1).contMDiff }
  have hfix : ∀ x ∉ ball (0 : E4) 1, f x = x := fun x hx => hΘ.eq_of_notMem 1 hx
  obtain ⟨hb, hc, hf, hn⟩ := h
  have hG : IsCarriedTo f (Equiv.refl ι) (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞)
      D.ball Ls D.surface D'.ball Ls D'.surface :=
    ⟨hc, hf, hn, fun i => by
      rw [Ball.image, Ball.image, image_image]
      exact image_congr fun p hp => (hb i p hp).symm,
      fun i p => (hb i p (sphere_subset_closedBall p.2)).symm,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun i => isMappedTo_refl _⟩
  have hx₀ : (EuclideanSpace.single 0 2 : E4) ∉ closedBall (0 : E4) 1 := by
    simp
  have hpres : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f :=
    Manifold.Orientation.preserves_diffeomorph_of_eq_off (by simp) _ f isPreconnected_univ
      isClosed_closedBall (subset_univ _)
      (fun x hx => hfix x fun hb => hx (ball_subset_closedBall hb)) (mem_univ _) hx₀
  have hball : f '' closedBall 0 1 = closedBall 0 1 := by
    refine Subset.antisymm ?_ fun y hy => ⟨Θ' 1 y, ?_, (hinv 1 y).2⟩
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hb : x ∈ ball (0 : E4) 1
      · exact ball_subset_closedBall (hΘ.mapsTo 1 hb)
      · rwa [hfix x hb]
    · by_cases hb : y ∈ ball (0 : E4) 1
      · exact ball_subset_closedBall (hΘ'.mapsTo 1 hb)
      · rwa [hΘ'.eq_of_notMem 1 hb]
  rw [cabledValue_natural D D' f (Equiv.refl ι) _ hG hpres hball
    (fun p => hfix _ fun h => (mem_ball_zero_iff.1 h).ne (norm_eq_of_mem_sphere p)) d d v v
    fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm]
  simp [koszulSign_refl]

/-- **The value of a diagram inserted into one with one ball.** -/
theorem cabledValue_of_oneBall {K : SphereLink} (D₁ : Diagram Ls K)
    (E : Diagram (fun _ : Unit => K) (cable T k)) (D : Diagram Ls (cable T k))
    (hb : ∀ j, ∀ p ∈ closedBall (0 : E4) 1,
      (D.ball j).toFun p = (E.ball ()).toFun ((D₁.ball j).toFun p))
    (hu : Surface.IsUnionAlong (E.ball ()) E.surface D₁.surface D.surface)
    (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)) :
    cabledValue A D d v =
      cabledValue A E (fun _ => D₁.surface.degree N d) (fun _ => A.evaluate D₁ d v) := by
  let _ := sumOrder ι Empty
  let _ := optionOrder Empty
  let L₀ : Empty → SphereLink := fun e => e.elim
  let D₀ : Diagram (Sum.elim Ls L₀) (cable T k) :=
    { ball := Sum.elim D.ball fun e => e.elim
      surface := D.surface
      disjoint' := fun i j h => match i, j with
        | .inl i, .inl j => D.disjoint' fun e => h (congrArg _ e)
      inter_image' := fun i => match i with
        | .inl i => D.inter_image' i
      crosses' := fun i => match i with
        | .inl i => D.crosses' i
      image_subset' := fun i => match i with
        | .inl i => D.image_subset' i
      carrier_subset' := D.carrier_subset'
      crosses_standard' := D.crosses_standard'
      boundary_eq' := by
        rw [D.boundary_eq', iUnion_sum]
        simp }
  let E₂ : Diagram (fun i : Option Empty => i.elim K L₀) (cable T k) :=
    { ball := fun _ => E.ball ()
      surface := E.surface
      disjoint' := fun i j h => match i, j with
        | none, none => absurd rfl h
      inter_image' := fun i => match i with
        | none => E.inter_image' ()
      crosses' := fun i => match i with
        | none => E.crosses' ()
      image_subset' := fun _ => E.image_subset' ()
      carrier_subset' := E.carrier_subset'
      crosses_standard' := E.crosses_standard'
      boundary_eq' := by
        rw [E.boundary_eq']
        simp only [iUnion_option, iUnion_of_empty, union_empty, Option.elim_none]
        refine congrArg (fun x => _ ∪ x) (Subset.antisymm ?_ fun x hx => mem_iUnion.2 ⟨(), hx⟩)
        exact iUnion_subset fun _ => Subset.rfl }
  have hins : IsInsertion D₁ E₂.ball E₂.surface D₀.ball D₀.surface :=
    ⟨fun j p hp => hb j p hp, fun e => e.elim, hu⟩
  let v₂ : ∀ e : Empty, A.space (L₀ e) (0, 0) := fun e => e.elim
  have hcomp := cabledValue_comp (A := A) D₁ E₂ D₀ hins d (fun _ => (0, 0)) v v₂
  -- forgetting the empty families
  have h₀ : cabledValue A D d v = cabledValue A D₀ (Sum.elim d fun _ => (0, 0)) fun i => match i with
      | .inl j => v j
      | .inr e => v₂ e := by
    rw [cabledValue_natural D₀ D (Diffeomorph.refl (𝓡 4) E4 ∞) (Equiv.sumEmpty ι Empty)
      (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞) ?_
      (Manifold.Orientation.preserves_diffeomorph_refl _) (image_id _) (fun _ => rfl)
      (Sum.elim d fun _ => (0, 0)) d
      (fun i => match i with
        | .inl j => v j
        | .inr e => v₂ e) v
      fun i => match i with | .inl j => congrArg _ (A.transport_refl' _ _ _ _ _).symm,
      koszulSign_of_strictMono, Units.val_one, one_smul]
    · rintro (i | e) (j | e') h
      · exact Sum.Lex.inl_lt_inl_iff.1 h
      all_goals exact Empty.elim ‹_›
    · refine ⟨image_id _, by simp [Diffeomorph.coe_refl, tangentMap_id, D₀],
        by simp [Diffeomorph.coe_refl, tangentMap_id, D₀], ?_, ?_,
        fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, ?_⟩
      · rintro (i | e)
        exacts [image_id _, e.elim]
      · rintro (i | e) p
        exacts [rfl, e.elim]
      · rintro (i | e)
        exacts [isMappedTo_refl _, e.elim]
  have hE : cabledValue A E (fun _ => D₁.surface.degree N d) (fun _ => A.evaluate D₁ d v) =
      cabledValue A E₂ (fun i : Option Empty => i.elim (D₁.surface.degree N d) fun _ => (0, 0))
        fun i => match i with
          | none => A.evaluate D₁ d v
          | some e => v₂ e := by
    rw [cabledValue_natural E₂ E (Diffeomorph.refl (𝓡 4) E4 ∞)
      ⟨fun _ => (), fun _ => none, fun i => match i with | none => rfl, fun _ => rfl⟩
      (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞) ?_
      (Manifold.Orientation.preserves_diffeomorph_refl _) (image_id _) (fun _ => rfl)
      (fun i : Option Empty => i.elim (D₁.surface.degree N d) fun _ => (0, 0))
      (fun _ => D₁.surface.degree N d)
      (fun i => match i with
        | none => A.evaluate D₁ d v
        | some e => v₂ e)
      (fun _ => A.evaluate D₁ d v)
      fun i => match i with | none => congrArg _ (A.transport_refl' _ _ _ _ _).symm,
      koszulSign_of_strictMono, Units.val_one, one_smul]
    · rintro (_ | e) (_ | e') h
      · exact absurd h (lt_irrefl _)
      all_goals exact Empty.elim ‹_›
    · refine ⟨image_id _, by simp [Diffeomorph.coe_refl, tangentMap_id, E₂],
        by simp [Diffeomorph.coe_refl, tangentMap_id, E₂], fun i => image_id _, fun i p => rfl,
        fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, ?_⟩
      rintro (_ | e)
      exacts [isMappedTo_refl _, e.elim]
  rw [h₀, hE]
  convert hcomp using 2 <;> funext i <;> rcases i with _ | e <;> rfl

end Lasagna

end
