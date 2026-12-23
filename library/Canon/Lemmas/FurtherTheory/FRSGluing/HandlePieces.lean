/-
The caps and the gluing map of a cut world sheet as pieces of the doubles.
-/
import Canon.Lemmas.FurtherTheory.DefectTQFT.FRS.GluingLagrangian
import Canon.Lemmas.FurtherTheory.FRSGluing.CutCaps

/-!
# Handle data as pieces of the doubles

The double of a cut world sheet is the double of the sheet cut along circles and closed with
hemispheres.  The handle data of the cut are these hemispheres, with the morphisms dual to the given
ones, and the inverse of the map that embeds what is left of the old double.

## Main results

* `FurtherTheory.FRSGluing.IsIntervalPieces.isFoldedData_iff`: the case of an interval.
* `FurtherTheory.FRSGluing.IsCirclePieces.isFoldedData_iff`: the case of a circle.
-/

open CategoryTheory MonoidalCategory BordismB Set TensorCat
open DefectTQFT DefectTQFT.FRS
open DefectTQFT.RoundSphere (S2 ofSpace sqLength)
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- What is left of a cut surface avoids the open hemispheres. -/
theorem rest_notMem_openCaps {E S : DGGPR.DecoratedSurface C} {ι : Type} {ε : ℝ}
    {F : ι → S2 → E.surface.carrier} {K : CutPieces (M := E.surface) F ε S.surface}
    {P : ArcPairs S} (σ : Fin P.num → ι)
    (h : ∀ n b, ∀ p ∈ hemisphere b, P.cap n b p = K.cap (σ n) b (ofSpace p))
    {x : E.surface.carrier} (hx : x ∉ equators F) : K.rest x ∉ P.openCaps := fun hm => by
  obtain ⟨n, hn⟩ := mem_iUnion.1 hm
  obtain ⟨b, p, ⟨hp, -⟩, e⟩ := mem_iUnion.1 hn
  rw [h n b p hp] at e
  refine K.rest_ne_cap hx ?_ e.symm
  rw [height, spacePoint_ofSpace_of_sqLength hp.1]
  exact hp.2

variable {k : Type v} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] {A : C} [MonObj A] {X : WorldSheet k A} {ε : ℝ}
  {θ : 𝟭 C ≅ 𝟭 C} {D : Double X}

section Interval

variable {f : ℝ × ℝ → X.carrier} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'} {Y : IntervalCut X f ε M N U U' ψ ψ'} {e : U ≅ U'ᘁ}
  {D' : Double Y.sheet} {F : Unit → S2 → D.surface.surface.carrier}
  {K : CutPieces (M := D.surface.surface) F ε D'.surface.surface} {P : ArcPairs D'.surface}
  {glue : D'.surface.surface.carrier → D.surface.surface.carrier}

omit [RightRigidCategory C] in
/-- The circle in the double lies over the cut interval. -/
theorem IsIntervalPieces.mem_chord (hK : IsIntervalPieces Y D D' K)
    {s : D.surface.surface.carrier} (hs : s ∈ equators F) : (D.incl s).1 ∈ f '' chord := by
  obtain ⟨n, u, hu, rfl⟩ := mem_equators_iff.1 hs
  have hc := hK.collar n u (by rw [hu, abs_zero]; exact Y.collar.width.1)
  refine ⟨((spacePoint u).1, (spacePoint u).2.2), ⟨?_, hu⟩, (congrArg Prod.fst hc).symm⟩
  have hq : (spacePoint u).1 ^ 2 + (spacePoint u).2.1 ^ 2 + (spacePoint u).2.2 ^ 2 = 1 :=
    DefectTQFT.RoundSheets.sqLength_spacePoint u
  show (spacePoint u).1 ^ 2 + (spacePoint u).2.2 ^ 2 ≤ 1
  linarith [sq_nonneg (spacePoint u).2.1]

/-- **Handle data of a cut interval**: the hemispheres of the pieces of the double, with the dual
morphism, and the continuous inverse of the map that embeds what is left. -/
theorem IsIntervalPieces.isFoldedData_iff (hK : IsIntervalPieces Y D D' K) :
    Y.IsFoldedData θ e D D' P glue ↔ ∃ h : P.num = 1,
      (∀ b, ∀ p ∈ hemisphere b, P.cap (Fin.cast h.symm 0) b p = K.cap () b (ofSpace p)) ∧
      Arrow.mk (P.coupon (Fin.cast h.symm 0)) = Arrow.mk ((ribbonScalarDim k θ U)⁻¹ • e.inv) ∧
      ContinuousOn glue P.openCapsᶜ ∧ ∀ x ∉ equators F, glue (K.rest x) = x := by
  have hD := isDoubling_double D
  have hD' := isDoubling_double D'
  have hcapK : ∀ b, ∀ p ∈ hemisphere b, D'.incl (K.cap () b (ofSpace p)) =
      (Y.cap b (p.1, p.2.2), Real.sign p.2.1 * √(D'.height (Y.cap b (p.1, p.2.2)))) := by
    intro b p hp
    have h := hK.cap () b _ (ofSpace_mem_polarCap K.width.1 hp)
    simp only [spacePoint_ofSpace_of_sqLength hp.1] at h
    exact h
  have hrest : ∀ x ∉ equators F, (D'.incl (K.rest x)).1 = Y.rest (D.incl x).1 ∧
      SignType.sign (D'.incl (K.rest x)).2 = SignType.sign (D.incl x).2 := fun x hx =>
    ⟨congrArg Prod.fst (hK.rest x hx), (congrArg (SignType.sign ·.2) (hK.rest x hx)).trans
      (sign_snd_sheetPoint_incl (Y.rest_smooth _ (hK.notMem hx)).2.2)⟩
  constructor
  · rintro ⟨hn, hcap, hc, hcont, hglue⟩
    have h : ∀ b, ∀ p ∈ hemisphere b, P.cap (Fin.cast hn.symm 0) b p = K.cap () b (ofSpace p) :=
      fun b p hp => D'.injective_incl ((hcap b p hp).trans (hcapK b p hp).symm)
    refine ⟨hn, h, hc, hcont, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := hrest x hx
    obtain ⟨h3, h4⟩ := hglue _ (rest_notMem_openCaps (E := D.surface) (K := K) (fun _ => ())
      (fun n b p hp => by
        obtain rfl : n = Fin.cast hn.symm 0 := Fin.ext (by have := n.2; simp; omega)
        exact h b p hp) hx) _ (hK.notMem hx) h1
    exact hD.eq_of h3 (h4.trans h2)
  · rintro ⟨hn, h, hc, hcont, hglue⟩
    refine ⟨hn, fun b p hp => by rw [h b p hp, hcapK b p hp], hc, hcont, fun s _ x hx hs => ?_⟩
    obtain ⟨t, ht, hts⟩ := hD.exists_over (y := x) (σ := SignType.sign (D'.incl s).2) (by
      rw [sign_eq_zero_iff, hD'.snd_eq_zero_iff, hs]
      exact (Y.rest_smooth x hx).2.2)
    have htF : t ∉ equators F := fun h => hx (ht ▸ hK.mem_chord h)
    obtain ⟨h1, h2⟩ := hrest t htF
    obtain rfl : K.rest t = s := hD'.eq_of (by rw [h1, ht, hs]) (h2.trans hts)
    rw [hglue t htF]
    exact ⟨ht, h2.symm⟩

end Interval

section Circle

variable {f : ℝ × ℝ × ℝ → X.carrier} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {Y : CircleCut X f ε i j i' j' φ φ'} {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ}
  {D' : Double Y.sheet} {F : Fin 2 → S2 → D.surface.surface.carrier}
  {K : CutPieces (M := D.surface.surface) F ε D'.surface.surface} {P : ArcPairs D'.surface}
  {glue : D'.surface.surface.carrier → D.surface.surface.carrier}

omit [RightRigidCategory C] in
/-- The two circles in the double lie over the cut circle. -/
theorem IsCirclePieces.mem_equator (hK : IsCirclePieces Y D D' K)
    {s : D.surface.surface.carrier} (hs : s ∈ equators F) : (D.incl s).1 ∈ f '' equator := by
  obtain ⟨n, u, hu, rfl⟩ := mem_equators_iff.1 hs
  have hc := hK.collar u (by rw [hu, abs_zero]; exact Y.collar.width.1)
  have hq := DefectTQFT.RoundSheets.sqLength_spacePoint u
  fin_cases n
  · exact ⟨_, ⟨hq, hu⟩, (congrArg Prod.fst hc.1).symm⟩
  · exact ⟨((spacePoint u).1, -(spacePoint u).2.1, (spacePoint u).2.2),
      ⟨by simpa [roundSphere, sqLength] using hq, hu⟩, (congrArg Prod.fst hc.2).symm⟩

/-- **Handle data of a cut circle**: the hemispheres of the pieces of the double, with the dual
morphisms, and the continuous inverse of the map that embeds what is left. -/
theorem IsCirclePieces.isFoldedData_iff (hK : IsCirclePieces Y D D' K) :
    Y.IsFoldedData θ e e' D D' P glue ↔ ∃ h : P.num = 2,
      (∀ n b, ∀ p ∈ hemisphere b, P.cap (Fin.cast h.symm n) b p = K.cap n b (ofSpace p)) ∧
      (∀ n, Arrow.mk (P.coupon (Fin.cast h.symm n)) = Arrow.mk (circleCoupon (k := k) θ e e' n)) ∧
      ContinuousOn glue P.openCapsᶜ ∧ ∀ x ∉ equators F, glue (K.rest x) = x := by
  have hD := isDoubling_double D
  have hD' := isDoubling_double D'
  have hcapK : ∀ b, ∀ p ∈ hemisphere b,
      D'.incl (K.cap 0 b (ofSpace p)) = (Y.cap b p, √(D'.height (Y.cap b p))) ∧
      D'.incl (K.cap 1 b (ofSpace p)) =
        (Y.cap b (p.1, -p.2.1, p.2.2), -√(D'.height (Y.cap b (p.1, -p.2.1, p.2.2)))) := by
    intro b p hp
    have h := hK.cap b _ (ofSpace_mem_polarCap K.width.1 hp)
    simp only [spacePoint_ofSpace_of_sqLength hp.1, sheetPoint, Real.sign_one, Real.sign_neg,
      one_mul, neg_mul] at h
    exact h
  have hrest : ∀ x ∉ equators F, (D'.incl (K.rest x)).1 = Y.rest (D.incl x).1 ∧
      SignType.sign (D'.incl (K.rest x)).2 = SignType.sign (D.incl x).2 := fun x hx =>
    ⟨congrArg Prod.fst (hK.rest x hx), (congrArg (SignType.sign ·.2) (hK.rest x hx)).trans
      (sign_snd_sheetPoint_incl (Y.rest_smooth _ (hK.notMem hx)).2.2)⟩
  constructor
  · rintro ⟨hn, hcap, hc, hc', hcont, hglue⟩
    have h : ∀ n b, ∀ p ∈ hemisphere b,
        P.cap (Fin.cast hn.symm n) b p = K.cap n b (ofSpace p) := fun n b p hp => by
      refine D'.injective_incl ?_
      fin_cases n
      exacts [(hcap b p hp).1.trans (hcapK b p hp).1.symm,
        (hcap b p hp).2.trans (hcapK b p hp).2.symm]
    refine ⟨hn, h, Fin.forall_fin_two.2 ⟨hc, hc'⟩, hcont, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := hrest x hx
    obtain ⟨h3, h4⟩ := hglue _ (rest_notMem_openCaps (E := D.surface) (K := K) (Fin.cast hn)
      (fun n => h (Fin.cast hn n)) hx) _ (hK.notMem hx) h1
    exact hD.eq_of h3 (h4.trans h2)
  · rintro ⟨hn, h, hc, hcont, hglue⟩
    refine ⟨hn, fun b p hp => by rw [h 0 b p hp, h 1 b p hp]; exact hcapK b p hp, hc 0, hc 1,
      hcont, fun s _ x hx hs => ?_⟩
    obtain ⟨t, ht, hts⟩ := hD.exists_over (y := x) (σ := SignType.sign (D'.incl s).2) (by
      rw [sign_eq_zero_iff, hD'.snd_eq_zero_iff, hs]
      exact (Y.rest_smooth x hx).2.2)
    have htF : t ∉ equators F := fun h => hx (ht ▸ hK.mem_equator h)
    obtain ⟨h1, h2⟩ := hrest t htF
    obtain rfl : K.rest t = s := hD'.eq_of (by rw [h1, ht, hs]) (h2.trans hts)
    rw [hglue t htF]
    exact ⟨ht, h2.symm⟩

end Circle

end FurtherTheory.FRSGluing

end
