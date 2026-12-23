/-
The values of Kirby tangles without dotted unknots.
-/
import Canon.Lemmas.Kirby.DiskValue.TangleRibbons
import Canon.Lemmas.Kirby.EmbeddedTangle.PartMoves

/-!
# The value of an undotted tangle

A Kirby tangle in the cube without dotted unknots is a ribbon diagram of strands.  Its value is the
class of the undotted tangle that it draws.

## Main results

* `Kirby.CubeTangle.IsPlain.arrow_mk_presentedVal`, `Kirby.CubeTangle.IsPlain.hasVal`: this value.
-/

open CategoryTheory Set RibbonGraphB TangleB Kirby.KirbyTangleCat Kirby.DiskValue
open FurtherNotions FurtherNotions.KirbyHandles FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.KirbyValue

universe w

noncomputable section

namespace Kirby

/-- The depth of a tangle with the blackboard framing may be halved. -/
theorem exists_freeEndIsotopic_half {a c : ℕ} {T : FramedTangleB a c} (hT : T.IsBlackboard) :
    ∃ S : FramedTangleB a c, T.FreeEndIsotopic S ∧ S.width = T.width ∧ S.height = T.height ∧
      S.carrier = (fun p => toBox (toCube p)) '' T.carrier ∧ S.IsBlackboard := by
  have hd : ∀ (k : ℝ) (p v : ℝ × ℝ × ℝ),
      fderiv ℝ (fun p : ℝ × ℝ × ℝ => (p.1, k * p.2.1, p.2.2)) p v =
        (v.1, k * v.2.1, v.2.2) := fun k p v => by
    have h := hasFDerivAt_id (𝕜 := ℝ) p
    exact DFunLike.congr_fun (h.fst.prodMk ((h.snd.fst.const_mul k).prodMk h.snd.snd)).fderiv v
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, T.IsCarriedBy (fun p => (p.1, (1 - u / 2) * p.2.1, p.2.2))
      fun q => q.2 := by
    intro u hu
    have hk : 0 < 1 - u / 2 := by linarith [hu.2]
    have hf {p : ℝ × ℝ × ℝ} (hp : p ∈ endLines T.width T.height) :
        ((p.1, (1 - u / 2) * p.2.1, p.2.2) : ℝ × ℝ × ℝ) = p := by
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      simp [hp.2.2.1]
    refine ⟨⟨by fun_prop, fun p _ q _ e => ?_, fun q hq e => ?_, fun p _ h => ?_,
      fun i => hf (T.arc_zero_mem i), fun i => hf (T.arc_one_mem i)⟩, contDiff_snd,
        fun p ν v hν hv r e => ?_, fun _ => rfl, fun _ => rfl⟩
    · simp only [Prod.mk.injEq, mul_right_inj' hk.ne'] at e
      exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
    · rw [hd] at e
      refine T.snd_ne_zero_of_mem_orientedCarrier hq ?_
      simp only [Prod.mk_eq_zero, mul_eq_zero, hk.ne', false_or] at e
      exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
    · obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨h1, h2, by simp only; nlinarith [hu.1], by simp only; nlinarith [hu.1], h5⟩
    · obtain rfl : ν = (0, -1, 0) := FramedTangleB.isBlackboard_iff_forall_mem_framing.1 hT _ hν
      simp only [hd, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul] at e
      refine T.ne_smul_of_mem_framing hν hv (r * (1 - u / 2)) ?_
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · rw [mul_right_comm, ← e.1, zero_mul]
      · rw [e.2.1, mul_assoc]
      · rw [mul_right_comm, ← e.2.2, zero_mul]
  have hS := FramedTangleB.fixedEndIsotopic_image T
    (H := fun u p => (p.1, (1 - u / 2) * p.2.1, p.2.2)) (G := fun _ q => q.2) (by fun_prop)
    (by fun_prop) (by simp) (by simp) hc
  have hfr := (hc 1 ⟨zero_le_one, le_rfl⟩).framing_image
  refine ⟨_, hS.isotopic.freeEndIsotopic, rfl, rfl, ?_, ?_⟩
  · rw [← FramedTangleB.image_fst_pairs, ← FramedTangleB.image_fst_pairs]
    refine (congrArg (Prod.fst '' ·) hfr).trans ?_
    rw [image_image, image_image]
    refine image_congr fun q _ => Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [toCube, toBox]
    ring
  · refine FramedTangleB.isBlackboard_iff_forall_mem_framing.2 fun q hq => ?_
    rw [hfr] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    exact FramedTangleB.isBlackboard_iff_forall_mem_framing.1 hT q hq

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

namespace CubeTangle.IsPlain

variable {X Y : Finset ℝ} {K : CubeTangle X Y} {A B : Undotted} {T : A ⟶ B}

/-- **A ribbon diagram of an undotted tangle** has the class of the tangle as its value. -/
theorem arrow_mk_presentedVal (h : K.IsPlain T) {E : Enlargement.{w} kirbyRings}
    {P Q : Boundary E.Obj} {D : Diagram P Q} (h0 : D.graph.coupons = 0) (hX : IsColoured ⟨strand⟩ D)
    (hP : P.IsCentred) (hQ : Q.IsCentred)
    (hD : framedPoints D.figure = pushPair toCube '' halfPlanes K.toKirbyTangle.toFramedTangleB) :
    Arrow.mk (D.presentedVal (E.isRibbon_twistIso isRibbon_twist) hP hQ) =
      Arrow.mk (incl (Undotted.toKirby.map T) : (⟨_⟩ : E.Obj) ⟶ ⟨_⟩) := by
  have hb := K.toKirbyTangle.isBlackboard
  obtain ⟨S, hS, hw, hh, hc, hb'⟩ := exists_freeEndIsotopic_half hb
  have h1 : S.carrier = (fun z => toBox z.1) '' D.figure.1 := by
    have h2 : (fun z => toBox z.1) '' D.figure.1 =
        (fun q => toBox q.1) '' framedPoints D.figure := by
      rw [framedPoints, image_image]
    rw [h2, hD, hc, ← CubeTangle.image_fst_halfPlanes, image_image, image_image]
    rfl
  obtain ⟨σ, ρ, hR⟩ := exists_isTangle_reverse h0 hP hQ (hw.trans K.width_eq)
    (hh.trans K.height_eq) h1 fun q hq => by
      obtain ⟨p, hp, e⟩ := hc.subset (S.fst_mem_carrier_of_mem_framing hq)
      obtain ⟨ν, v, hν, hv, s, r, hs, h3⟩ := mem_halfPlanes_of_isBlackboard hb hp
      obtain ⟨z, hz, e'⟩ := hD.ge (mem_image_of_mem _ (x := (p, (2 : ℝ) • (0, -1, 0)))
        ⟨ν, v, hν, hv, 2 * s, 2 * r, by positivity, by
          rw [mul_smul, mul_smul, ← smul_add]
          exact congrArg ((2 : ℝ) • ·) h3⟩)
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e'
      refine ⟨z, hz, Prod.ext (e.symm.trans (congrArg toBox e₁.symm)) ?_⟩
      rw [FramedTangleB.isBlackboard_iff_forall_mem_framing.1 hb' q hq, e₂, fderiv_toCube]
      simp
  exact RelativeHandlebody.arrow_mk_presentedVal h0 hX hP hQ hR
    ((h.2.of_freeEndIsotopic hS).reverse σ ρ).isReadAs

/-- **The value of an undotted tangle** is its class. -/
theorem hasVal (h : K.IsPlain T) (E : Enlargement.{w} kirbyRings) :
    HasVal E K.toKirbyTangle.toFramedTangleB K.disks (Undotted.toKirby.map T) := by
  obtain ⟨P, Q, D, hP, hQ, h0, hX, -, hD⟩ := exists_diagram (X := (⟨strand⟩ : E.Obj)) rfl K.width_eq
    K.height_eq fun z hz => ⟨K.hasVerticalEnds.isVerticalAt (K.height_eq ▸ hz), 1, one_pos,
      fun q hq _ => FramedTangleB.isBlackboard_iff_forall_mem_framing.1 K.toKirbyTangle.isBlackboard
        q hq⟩
  refine ⟨fun _ p => p, P, Q, hP, hQ, D, D, .refl _, hD, ⟨h0, hX, 0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0, rfl,
      fun i => i.elim0⟩, h.arrow_mk_presentedVal h0 hX hP hQ hD⟩
  rw [h.1, image_empty, range_eq_empty]

end CubeTangle.IsPlain

end Kirby

end
