/-
The value of two turns beside a vertical strand.
-/
import Canon.Lemmas.Kirby.DiskValue.PlainValue
import Canon.Lemmas.Kirby.EmbeddedTangle.ShownClass
import Canon.Lemmas.Kirby.EmbeddedTangle.Turns

/-!
# Two turns beside a vertical strand

A maximum with a minimum above it, beside a vertical strand, is a ribbon diagram between two equal
rows of ends.

## Main results

* `Kirby.DiskValue.exists_turned_content`: this diagram and its value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Kirby.KirbyTangleCat
open FurtherNotions FurtherNotions.KirbyHandles FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.KirbyValue
open FurtherNotions.KirbyHandles.Undotted (undot drawsClass_undot)
open TangleB hiding cap cup

universe w

noncomputable section

/-- **The ends of a tangle** on the bottom or the top of the cube are determined by their places and
the word of their signs. -/
theorem TangleB.exists_arc_iff_of_faceWord_eq {a c : ℕ} {T : TangleB a c} (hh : T.height = 1)
    {top : Bool} {L : List (ℝ × Bool)} (hL : (L.map Prod.fst).Pairwise (· < ·))
    (hT : ∀ x, (x, 0, level top) ∈ T.carrier ↔ x ∈ L.map Prod.fst)
    (hw : T.faceWord top = L.map Prod.snd) (x : ℝ) (e : Bool) :
    (∃ i, T.arc i (level e) = (x, 0, level top)) ↔ (x, xor e top) ∈ L := by
  obtain ⟨M, hM, hm, hw'⟩ := T.exists_list_faceWord_eq_map_snd top
  have ht : (if top = true then T.height else 0) = level top := by
    rw [hh]
    rfl
  rw [ht] at hm
  have h : M.map Prod.fst = L.map Prod.fst := by
    refine (List.pairwise_map.2 hM).eq_of_mem_iff hL fun x => ?_
    rw [← hT, Kirby.CubeTangle.mem_carrier_iff_exists_arc (by cases top <;> simp [hh, level]) top]
    simp [hm]
  rw [← (List.zip_of_prod h (hw'.symm.trans hw)).trans (List.zip_of_prod rfl rfl).symm, hm]
  cases e <;> cases top <;> rfl

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

namespace Kirby.DiskValue

/-- **A maximum with a minimum above it** beside a vertical strand is a ribbon diagram between two
equal rows of ends, whose value is that of the turning points. -/
theorem exists_turned_content (E : Enlargement.{w} kirbyRings) {y₀ y₁ y₂ : ℝ} (h₀ : 0 < y₀)
    (h₁ : y₀ < y₁) (h₂ : y₁ < y₂) (h₃ : y₂ < 1) :
    ∃ (X : Finset ℝ) (K : CubeTangle X X) (P : Boundary E.Obj) (hP : P.IsCentred) (F : Diagram P P),
      K.undotted = {p | p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1 ∧ (p.1 = y₀ ∨
        1 / 3 ≤ |p.2.2 - 1 / 2| ∧ (p.1 = y₁ ∨ p.1 = y₂) ∨
          ((p.1 - (y₁ + y₂) / 2) / ((y₂ - y₁) / 2), 6 * (p.2.2 - 1 / 2)) ∈ CubeTangle.turns)} ∧
      P.pts = {((1 / 2, y₀), (1, 0), ⟨strand⟩, false), ((1 / 2, y₁), (1, 0), ⟨strand⟩, true),
        ((1 / 2, y₂), (1, 0), ⟨strand⟩, false)} ∧
      F.graph.coupons = 0 ∧ IsColoured ⟨strand⟩ F ∧
      framedPoints F.figure = pushPair toCube '' halfPlanes K.toKirbyTangle.toFramedTangleB ∧
      Arrow.mk (F.presentedVal (E.isRibbon_twistIso isRibbon_twist) hP hP) =
        Arrow.mk (incl (strand ◁ (KirbyTangleCat.capOne ≫ KirbyTangleCat.cupOne)) :
          (⟨strand ⊗ (strand ⊗ strand)⟩ : E.Obj) ⟶ ⟨strand ⊗ (strand ⊗ strand)⟩) := by
  have e₁ : (y₁ + y₂) / 2 - (y₂ - y₁) / 2 = y₁ := by ring
  have e₂ : (y₁ + y₂) / 2 + (y₂ - y₁) / 2 = y₂ := by ring
  obtain ⟨K, hK, hu⟩ := CubeTangle.exists_turns (X := {y₀, y₁, y₂}) (c := (y₁ + y₂) / 2)
    (r := (y₂ - y₁) / 2) (d := 1 / 2) (h := 1 / 6) (by linarith) h₀ (by rwa [e₁]) (by rwa [e₂])
    (by norm_num) (by norm_num) (by norm_num) (by simp [e₁, e₂])
  -- the directions of the strands
  have hD := StatementNotions.DrawsClass.tensor (.id [true])
    ((StatementNotions.DrawsClass.cap true).comp (.cup false))
  obtain ⟨a, c, S, hS⟩ := FramedHom.exists_isClassOf (𝟙 (FT.of [true]) ⊗ₘ
    (FramedHom.cap true : FT.of [false, true] ⟶ FT.of []) ≫
      (FramedHom.cup false : FT.of [] ⟶ FT.of [false, true]))
  have hS' := (drawsClass_undot hD).draws hS
  obtain ⟨rfl, rfl⟩ := hK.2.components hS'
  obtain ⟨s, r, hr⟩ := hK.2.exists_reverse hS'
  set T := K.toKirbyTangle.toFramedTangleB.reverse s r
  have hw (top : Bool) : T.faceWord top = [true, false, true] := by
    cases top
    exacts [hr.botWord_eq.trans hS.1.1, hr.topWord_eq.trans hS.1.2]
  have hb : T.IsBlackboard := K.toKirbyTangle.isBlackboard.reverse s r
  have hc : T.carrier = K.undotted := TangleB.carrier_reverse _ s r
  -- the diagram
  obtain ⟨P, F, hP, h0, hX, -, hf⟩ := exists_diagram_between (T := T) (X := (⟨strand⟩ : E.Obj)) rfl
    K.width_eq K.height_eq fun z hz => ⟨(K.hasVerticalEnds.reverse s r).isVerticalAt
      (hz.imp id (·.trans K.height_eq.symm)), 1, one_pos, fun q hq _ =>
        FramedTangleB.isBlackboard_iff_forall_mem_framing.1 hb q hq⟩
  have hL (top : Bool) : (P top).pts = {((1 / 2, y₀), (1, 0), ⟨strand⟩, false),
      ((1 / 2, y₁), (1, 0), ⟨strand⟩, true), ((1 / 2, y₂), (1, 0), ⟨strand⟩, false)} := by
    have h := exists_arc_iff_of_faceWord_eq (T := T.toTangleB) (top := top)
      (L := [(y₀, true), (y₁, false), (y₂, true)]) K.height_eq (by simp [h₁, h₂, h₁.trans h₂])
      (fun x => by
        rw [hc]
        refine Iff.trans (b := x ∈ ({y₀, y₁, y₂} : Finset ℝ)) ?_ (by simp)
        cases top
        exacts [(K.mem_source_iff x).symm, (K.mem_target_iff x).symm]) (hw top)
    ext b
    simp only [(hP top).2, mem_ofPred_eq, exists_and_right, exists_comm (α := Fin _), h]
    constructor
    · rintro ⟨e, he, h⟩
      rw [h, show (e == top) = !(e ^^ top) by cases e <;> cases top <;> rfl]
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
      rcases he with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
    · rintro (rfl | rfl | rfl)
      exacts [⟨!top, by simp⟩, ⟨top, by simp⟩, ⟨!top, by simp⟩]
  obtain ⟨A, rfl⟩ : ∃ A, P = fun _ => A :=
    ⟨P false, funext fun top => Boundary.eq_of_pts_eq ((hL top).trans (hL false).symm)⟩
  rw [halfPlanes_eq_of_isBlackboard hb K.toKirbyTangle.isBlackboard rfl rfl hc] at hf
  refine ⟨_, K, A, (hP true).1, F, ?_, hL true, h0, hX, hf, hK.arrow_mk_presentedVal h0 hX _ _ hf⟩
  rw [hu, e₁, e₂]
  norm_num [div_eq_inv_mul]

end Kirby.DiskValue

end
