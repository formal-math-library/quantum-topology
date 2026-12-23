import Canon.Lemmas.FloerApplications.Signs.Dual.Parity
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignSystemNormal
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MirrorSigns.Reflection.Borders

/-!
# The mirrored system of orientations

A coherent system for `Tα`, `Tβ` gives one for `Tβ`, `Tα` and the paths `-J_{1-s}`, with the same
ends of every class: the sign of a framing is that of the reflected framing times the sign of its
index, which makes up for the conjugation of spheres, and the sign of the levels of the two ends,
which makes the sign of the index multiplicative under gluing.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.mirroredOrientation`: the mirrored system.
-/

open scoped Manifold ContDiff

open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

open HeegaardFloer.Conjugation (reflectStrip reflectStrip_mem_strip_iff)
open FurtherProofs.DInvariant.HeegaardFloer.Conjugation (mirrorPath)

open FarFloer.Signs (levelSum swapPoint turnSign turnSign_eq_one_or turnSign_mul
  even_index_add_levels)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.MirrorSigns

/-- The signs of mirrored glued framings. -/
theorem mirrored_glue_sign {m n m' n' : ℕ} {a b c : ℤ}
    (hi : Even (((m + n : ℕ) : ℤ) + a + b)) (hj : Even (((m' + n' : ℕ) : ℤ) + b + c)) :
    indexSign (((n + n' : ℕ) : ℤ) - ((m + m' : ℕ) : ℤ)) * turnSign a c =
      indexSign ((n : ℤ) - m) * turnSign a b * (indexSign ((n' : ℤ) - m') * turnSign b c) := by
  have h := indexSign_add (i := (n : ℤ) - m) (j := (n' : ℤ) - m') (a := m + n) (b := m' + n')
    ⟨(n : ℤ), by push_cast; ring⟩ ⟨(n' : ℤ), by push_cast; ring⟩
  rw [show ((n + n' : ℕ) : ℤ) - ((m + m' : ℕ) : ℤ) = ((n : ℤ) - m) + ((n' : ℤ) - m') by
    push_cast; ring, h]
  linear_combination (indexSign ((n : ℤ) - m) * indexSign ((n' : ℤ) - m')) * turnSign_mul hi hj

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The levels of a reflected border. -/
theorem mirrorBorder_level (b : StripBorder d) :
    (mirrorBorder b).m = b.m ∧ (mirrorBorder b).n = b.n :=
  (mirrorChange d).transport_level b

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ}
  {x y : X} {φ : WhitneyClass Tβ Tα x y}

/-- The reflection intertwines the operators over the subsets in the other order. -/
theorem intertwines_mirrorRep_swap (hF : F.ExtendsLocally)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsTamedPath Tα Tβ (mirrorPath J))
    {r : StripRep d X} (hr : r.IsOver φ) :
    (mirrorChange d).Intertwines (r.operator J) ((mirrorRep r).operator (mirrorPath J)) := by
  refine intertwines_mirrorRep r J ?_
  have := mapsTo_mirrorRep (r := mirrorRep r) (J := mirrorPath J) fun ξ hξ =>
    (hJ.realises two_lt_four four_ne_top hF (isOver_mirrorRep hr)).mapsTo ⟨ξ, hξ⟩
  rwa [mirrorRep_mirrorRep, mirrorPath_mirrorPath] at this

variable {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- The sign of a framing in the mirrored system. -/
def mirroredSign (o : CoherentOrientation 𝒥 Tα Tβ) (F : FramedTori (d := d) Tα Tβ)
    ⦃x y : ↥(Tβ ∩ Tα)⦄ (φ : WhitneyClass Tβ Tα (x : X) y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b : StripBorder d) : ℤ :=
  indexSign ((b.n : ℤ) - b.m) * turnSign (levelSum F x) (levelSum F y) *
    o.sign (x := swapPoint Tβ Tα x) (y := swapPoint Tβ Tα y) (mirrorClass φ) (mirrorPath J)
      (mirrorRep r) (mirrorBorder b)

/-- **The mirrored system of orientations.** -/
def mirroredOrientation (o : CoherentOrientation 𝒥 Tα Tβ) (hF : F.ExtendsLocally)
    (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J) (h' : MapsTo mirrorPath 𝒥' 𝒥) :
    CoherentOrientation 𝒥' Tβ Tα where
  sign := mirroredSign o F
  sign_eq_one_or x y φ J r b hJ hr hb := by
    have h := o.sign_eq_one_or (x := swapPoint Tβ Tα x) (y := swapPoint Tβ Tα y) _ _ _ _ (h' hJ)
      (isOver_mirrorRep hr)
      ((mirrorChange d).isFraming (intertwines_mirrorRep_swap hF (h𝒥 _ (h' hJ)) hr) hb)
    exact Int.isUnit_iff.1 (((Int.isUnit_iff.2 (indexSign_eq_one_or _)).mul
      (Int.isUnit_iff.2 (turnSign_eq_one_or _ _))).mul (Int.isUnit_iff.2 h))
  sign_mul_relSign x y φ J r b b' hJ hr hb hb' := by
    have hi := intertwines_mirrorRep_swap hF (h𝒥 _ (h' hJ)) hr
    have h := o.sign_mul_relSign (x := swapPoint Tβ Tα x) (y := swapPoint Tβ Tα y) _ _ _ _ _
      (h' hJ) (isOver_mirrorRep hr) ((mirrorChange d).isFraming hi hb)
      ((mirrorChange d).isFraming hi hb')
    have he : (b'.n : ℤ) - b'.m = (b.n : ℤ) - b.m := by
      have := hb.index_eq (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
        (isLinearMap_operator r J) hb'
      omega
    unfold mirroredSign
    rw [he]
    exact ((congrArg (_ * ·) h).trans (mul_assoc _ _ _).symm).trans
      (congrArg (_ * ·) ((mirrorChange d).relSign_transport hi hb hb'))
  sign_transport x y φ J r b b' σ hJr hJc hc hb hb' hσ := by
    have hi := fun τ hτ => intertwines_mirrorRep_swap hF (h𝒥 _ (h' (hJr τ hτ).1)) (hJr τ hτ).2
    have h0 := (mirrorChange d).isFraming (hi 0 (left_mem_Icc.2 zero_le_one)) hb
    have h1 := (mirrorChange d).isFraming (hi 1 (right_mem_Icc.2 zero_le_one)) hb'
    have h := o.sign_transport (x := swapPoint Tβ Tα x) (y := swapPoint Tβ Tα y) _
      (fun τ => mirrorPath (J τ)) (fun τ => mirrorRep (r τ)) _ _ σ
      (fun τ hτ => ⟨h' (hJr τ hτ).1, isOver_mirrorRep (hJr τ hτ).2⟩)
      (continuous_mirrorPath.comp_continuousOn hJc) (isContinuousFamily_mirrorRep hc)
      h0 h1 ((mirrorChange d).transportSign hi hb hb' hσ)
    have hne : σ ≠ 0 := fun e => by
      rcases o.sign_eq_one_or (x := swapPoint Tβ Tα x) (y := swapPoint Tβ Tα y) _ _ _ _
        (h' (hJr 1 (right_mem_Icc.2 zero_le_one)).1)
        (isOver_mirrorRep (hJr 1 (right_mem_Icc.2 zero_le_one)).2) h1 with e' | e' <;>
        exact absurd (e'.symm.trans (h.trans (by rw [e, zero_mul]))) (by decide)
    have he : (b'.n : ℤ) - b'.m = (b.n : ℤ) - b.m := by
      have := hσ.index_eq hne
      omega
    unfold mirroredSign
    rw [he]
    exact (congrArg (_ * ·) h).trans (mul_left_comm _ _ _)
  sign_reframe x y φ J r q b hJ hr hq hmap hop hb := by
    have hi := intertwines_mirrorRep_swap hF (h𝒥 _ (h' hJ)) hr
    unfold mirroredSign
    rw [mirrorBorder_transport_reframe, (transport_level _ _ b).1, (transport_level _ _ b).2]
    refine congrArg (_ * ·) (o.sign_reframe (x := swapPoint Tβ Tα x) (y := swapPoint Tβ Tα y) _ _
      (mirrorRep r) (mirrorRep q.1, q.2) _ (h' hJ) (isOver_mirrorRep hr) (isOver_mirrorRep hq)
      (fun p hp => ?_) (fun ξ hξ p hp => ?_) ((mirrorChange d).isFraming hi hb))
    · simp only [map_mirrorRep]
      rw [hmap _ (reflectStrip_mem_strip_iff.2 hp)]
      rfl
    · have h := congrArg Neg.neg (hop _ (show mirrorBack d ξ ∈ stripSections d from
        Conjugation.reflectSection_mem_stripSections _ hξ) _ (reflectStrip_mem_strip_iff.2 hp))
      rw [operator_mirrorRep, mirrorBack_reframe (mirrorRep r), mirrorRep_mirrorRep,
        mirrorRep_mirrorRep, mirrorOut_apply, operator_mirrorRep]
      refine h.trans ?_
      simp [StripRep.reframe, Conjugation.reflectStrip]
  sign_glue x y z φ φ' J r r' b b' R hJ hr hr' hst hst' hseam hb hb' := by
    have ht := h𝒥 _ (h' hJ)
    have hR := isOver_mirrorRep hr
    have hR' := isOver_mirrorRep hr'
    have hB : (mirrorBorder b).IsFraming ((mirrorRep r).operator (mirrorPath J)) (stripSections d)
        (stripTargets d) (stripForms d) :=
      (mirrorChange d).isFraming (intertwines_mirrorRep_swap hF ht hr) hb
    have hB' : (mirrorBorder b').IsFraming ((mirrorRep r').operator (mirrorPath J))
        (stripSections d) (stripTargets d) (stripForms d) :=
      (mirrorChange d).isFraming (intertwines_mirrorRep_swap hF ht hr') hb'
    obtain ⟨T₀, hT₀⟩ := o.sign_glue (x := swapPoint Tβ Tα x) (y := swapPoint Tβ Tα y)
      (z := swapPoint Tβ Tα z) _ _ _ _ _ _ _ R (h' hJ) hR hR' (isStaticBeyond_mirrorRep hst)
      (isStaticBeyond_mirrorRep hst') (fun s hs => by
        simp only [frame_mirrorRep, Conjugation.reflectStrip]
        exact hseam _ ⟨by linarith [hs.2], by linarith [hs.1]⟩) hB hB'
    have i1 := even_index_add_levels hF ht hR hB
    have i2 := even_index_add_levels hF ht hR' hB'
    rw [(mirrorBorder_level b).1, (mirrorBorder_level b).2] at i1
    rw [(mirrorBorder_level b').1, (mirrorBorder_level b').2] at i2
    refine ⟨T₀, fun T hT ψ hψ => ?_⟩
    have hover : ((mirrorRep r).glue (mirrorRep r') T).IsOver (mirrorClass ψ) := by
      rw [← mirrorRep_glue]
      exact isOver_mirrorRep hψ
    have hold : o.sign (x := swapPoint Tβ Tα x) (y := swapPoint Tβ Tα z) (mirrorClass ψ)
        (mirrorPath J) ((mirrorRep r).glue (mirrorRep r') T)
          (gluedBorder (mirrorBorder b) (mirrorBorder b') T) = _ :=
      hT₀ T hT (mirrorClass ψ) hover
    show indexSign (((gluedBorder b b' T).n : ℤ) - ((gluedBorder b b' T).m : ℤ)) * turnSign _ _ *
      o.sign _ _ (mirrorRep (r.glue r' T)) (mirrorBorder (gluedBorder b b' T)) = _
    rw [mirrorRep_glue, mirrorBorder_gluedBorder]
    refine (congrArg (_ * ·) hold).trans ?_
    obtain ⟨m, n, ψ₀, Q, M⟩ := b
    obtain ⟨m', n', ψ₀', Q', M'⟩ := b'
    have key := mirrored_glue_sign i1 i2
    simp only [StripRep.gluingSign, mirroredSign]
    change indexSign (((n + n' : ℕ) : ℤ) - ((m + m' : ℕ) : ℤ)) * _ * (if d = 0 then _ else
      (-1 : ℤ) ^ (m * (m' + n')) * _) = if d = 0 then _ else (-1 : ℤ) ^ (m * (m' + n')) * _
    rw [key]
    split_ifs <;> ring_nf <;> rfl
  sign_sphereSum x y φ φ' J r r' b n M p v Q hJ hr hr' hsum hQ hb hb' := by
    have ht := h𝒥 _ (h' hJ)
    obtain ⟨m, k, ψ, Q₀, A⟩ := b
    have hQ' : ∀ ξ ∈ stripSections d,
        (fun u => Q (mirrorBack d u)) (fun q => M (reflectStrip q) (ξ q)) =
          (mirrorBorder (⟨m, k, ψ, Q₀, A⟩ : StripBorder d)).Q ξ := fun ξ hξ => by
      show Q _ = Q₀ (mirrorBack d ξ)
      refine Eq.trans ?_ (hQ _ (Conjugation.reflectSection_mem_stripSections _ hξ))
      congr 1
      funext q
      simp
    have hB : (mirrorBorder (⟨m, k, ψ, Q₀, A⟩ : StripBorder d)).IsFraming
        ((mirrorRep r).operator (mirrorPath J)) (stripSections d) (stripTargets d) (stripForms d) :=
      (mirrorChange d).isFraming (intertwines_mirrorRep_swap hF ht hr) hb
    have hB' : (mirrorBorder (StripRep.sphereSumBorder (⟨m, k, ψ, Q₀, A⟩ : StripBorder d) M Q p v)
        ).IsFraming ((mirrorRep r').operator (mirrorPath J)) (stripSections d) (stripTargets d)
        (stripForms d) :=
      (mirrorChange d).isFraming (intertwines_mirrorRep_swap hF ht hr') hb'
    obtain ⟨hfr, hrel⟩ := relSign_mirror_sphereSumBorder v p M m k ψ Q₀ A Q
      (isLinearMap_operator _ _) hB'
    have hmul := o.sign_mul_relSign (x := swapPoint Tβ Tα x) (y := swapPoint Tβ Tα y) _ _ _ _ _
      (h' hJ) (isOver_mirrorRep hr') hfr hB'
    have hss := o.sign_sphereSum (x := swapPoint Tβ Tα x) (y := swapPoint Tβ Tα y) _ _ _ _ _ _ _
      _ _ _ _ (h' hJ) (isOver_mirrorRep hr) (isOver_mirrorRep hr') (isSphereSum_mirrorRep hsum)
      hQ' hB hfr
    show indexSign (((k + n * 2 : ℕ) : ℤ) - ((m + 0 * 2 : ℕ) : ℤ)) * turnSign _ _ * _ =
      indexSign ((k : ℤ) - (m : ℤ)) * _ * _
    rw [show ((k + n * 2 : ℕ) : ℤ) - ((m + 0 * 2 : ℕ) : ℤ) = ((k : ℤ) - m) + 2 * (n : ℤ) by
      push_cast; ring, indexSign_add_two_mul]
    refine (congrArg (_ * ·) (hmul.trans ((congrArg (_ * ·) hrel).trans
      (congrArg (· * _) hss)))).trans ?_
    have e : (-1 : ℤ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (indexSign ((k : ℤ) - m) * turnSign (levelSum F x) (levelSum F y) *
      o.sign (x := swapPoint Tβ Tα x) (y := swapPoint Tβ Tα y) (mirrorClass φ) (mirrorPath J)
        (mirrorRep r) (mirrorBorder (⟨m, k, ψ, Q₀, A⟩ : StripBorder d))) * e

end FurtherProofs.DInvariant.FloerTheory.MirrorSigns

end
