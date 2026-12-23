/-
Twists of glued codes and two twists of opposite signs at one place.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Twist
import Canon.Lemmas.Diagram.InsertBigon

/-!
# Twists and gluing

Gluing commutes with a twist: the inside twisted and glued to an outside is the glued code twisted
at the same marks.  So the value of a twisted inside is that of one code with a crossing inserted,
two twists of opposite signs at one place are a second Reidemeister move and change no value, and
two positive twists satisfy the quadratic relation.

## Main statements

* `LinkPoly.Mutation.MarkedCode.relabels_twist_glue`: gluing commutes with a twist.
* `LinkPoly.Mutation.MarkedCode.value_twist`: the value of a twisted inside.
* `LinkPoly.Mutation.MarkedCode.value_twist_twist`: opposite twists cancel.
* `LinkPoly.Mutation.MarkedCode.value_twist_twist_pos`: the quadratic relation.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

namespace MarkedCode

variable {N : ℕ} [NeZero N] {T U : MarkedCode N} {p : ZMod N}

section Lift

variable {A B : MarkedCode N} {e : A.code.Crossing ≃ B.code.Crossing}

/-- Marks that can be twisted in one of two relabelled codes can be twisted in the other. -/
theorem Relabels.canTwist (he : Relabels A B e) (hA : A.CanTwist p) : B.CanTwist p :=
  ⟨hA.ne, by rw [he.dir, he.dir, hA.dir_eq]⟩

/-- The crossings of twisted relabelled codes. -/
def Relabels.twistEquiv (_ : Relabels A B e) :
    Fin (A.code.numCrossings + 1) ≃ Fin (B.code.numCrossings + 1) :=
  finSuccEquivLast.trans ((Equiv.optionCongr e).trans finSuccEquivLast.symm)

/-- The relabelling at the twist. -/
theorem Relabels.twistEquiv_last (he : Relabels A B e) :
    he.twistEquiv (Fin.last _) = Fin.last _ := by
  simp [Relabels.twistEquiv]

/-- The relabelling at the other crossings. -/
theorem Relabels.twistEquiv_castSucc (he : Relabels A B e) (c : A.code.Crossing) :
    he.twistEquiv c.castSucc = (e c).castSucc := by
  simp [Relabels.twistEquiv]

/-- **Relabelled codes have relabelled twists.** -/
theorem Relabels.twist (he : Relabels A B e) (ov : Bool) (hA : A.CanTwist p) :
    Relabels (A.twist p ov hA) (B.twist p ov (he.canTwist hA)) he.twistEquiv := by
  have hB := he.canTwist hA
  have hl : ∀ d : A.code.Dart,
      Prod.map he.twistEquiv id (liftDart d) = liftDart (Prod.map e id d) := fun d =>
    Prod.ext (he.twistEquiv_castSucc d.1) rfl
  have hla : ∀ i : ZMod 4,
      Prod.map he.twistEquiv id (Fin.last A.code.numCrossings, i) = (Fin.last _, i) := fun i =>
    Prod.ext he.twistEquiv_last rfl
  have hm : ∀ q, Prod.map e id (A.mark q, (0 : ZMod 4)) = (B.mark q, 0) := fun q =>
    Prod.ext (he.mark q) rfl
  have hiff : ∀ (d : A.code.Dart) q, d = (A.mark q, 0) ↔ Prod.map e id d = (B.mark q, 0) :=
    fun d q => ⟨fun h => h ▸ hm q, fun h =>
      (e.injective.prodMap Function.injective_id) (h.trans (hm q).symm)⟩
  refine ⟨he.loops, fun d => ?_, fun d => ?_, fun d => ?_, fun q => ?_, fun c => ?_⟩
  · show (B.twistCode p ov hB).edge _ = Prod.map he.twistEquiv id ((A.twistCode p ov hA).edge d)
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [hl]
      by_cases h1 : d = (A.mark p, 0)
      · subst h1
        rw [hm, twistCode_edge_left, twistCode_edge_left, hla]
      by_cases h2 : d = (A.mark (p + 1), 0)
      · subst h2
        rw [hm, twistCode_edge_right, twistCode_edge_right, hla]
      rw [twistCode_edge_liftDart ov hB (mt (hiff d p).2 h1) (mt (hiff d (p + 1)).2 h2),
        twistCode_edge_liftDart ov hA h1 h2, he.edge]
      by_cases g1 : A.code.edge d = (A.mark p, 0)
      · rw [g1, hm, twistDart, twistDart, if_pos rfl, if_pos rfl, hla]
      by_cases g2 : A.code.edge d = (A.mark (p + 1), 0)
      · rw [g2, hm, twistDart, twistDart, if_neg hA.dart_ne.symm, if_pos rfl,
          if_neg hB.dart_ne.symm, if_pos rfl, hla]
      rw [twistDart, twistDart, if_neg g1, if_neg g2, if_neg (mt (hiff _ p).2 g1),
        if_neg (mt (hiff _ (p + 1)).2 g2), hl]
    · rw [hla]
      have key : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      rcases key i with rfl | rfl | rfl | rfl
      · rw [twistCode_edge_zero, twistCode_edge_zero, hl, hm]
      · rw [twistCode_edge_one, twistCode_edge_one, hl, hm]
      · rw [twistCode_edge_two, twistCode_edge_two, hl, ← he.edge, hm]
      · rw [twistCode_edge_three, twistCode_edge_three, hl, ← he.edge, hm]
  · show (B.twistCode p ov hB).isOver _ = (A.twistCode p ov hA).isOver d
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [hl, twistCode_isOver_liftDart, twistCode_isOver_liftDart, he.isOver]
    · rw [hla, twistCode_isOver_last, twistCode_isOver_last]
  · show B.twistOut p _ = A.twistOut p d
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [hl, twistOut_liftDart, twistOut_liftDart, he.out]
    · rw [hla, twistOut_last, twistOut_last, he.dir]
  · show he.twistEquiv (A.mark q).castSucc = (B.mark q).castSucc
    rw [he.twistEquiv_castSucc, he.mark]
  · induction c using Fin.lastCases with
    | last =>
      show B.twistInner (he.twistEquiv (Fin.last _)) = A.twistInner (Fin.last _)
      rw [he.twistEquiv_last]
      simp [twistInner]
    | cast c =>
      show B.twistInner (he.twistEquiv c.castSucc) = A.twistInner c.castSucc
      rw [he.twistEquiv_castSucc]
      simp [twistInner, he.inner]

/-- Relabelled codes are one code up to the names of the crossings. -/
theorem Relabels.isoCarrying (he : Relabels A B e) :
    PD.IsoCarrying A.code B.code A.ori.out B.ori.out :=
  ⟨he.loops, e, fun _ => 0, fun c i => by simp only [add_zero]; exact he.edge (c, i),
    fun c i => by simp only [add_zero]; exact he.isOver (c, i),
    fun c i => by simp only [add_zero]; exact he.out (c, i)⟩

end Lift

/-- The directions at the marks of a glued code. -/
theorem dir_glue (h : T.Matches U) (q : ZMod N) : (T.glue U h).dir q = T.dir q := by
  show glueOut T U (glueEquiv T U ((glueNumber T U).symm (.inr (.inl q)), 0)) = T.dir q
  simp +decide [glueEquiv, glueSplit, glueOut, dir]

/-- Marks that can be twisted in the inside can be twisted in the glued code. -/
theorem CanTwist.glue (hT : T.CanTwist p) (h : T.Matches U) : (T.glue U h).CanTwist p :=
  ⟨hT.ne, by rw [dir_glue, dir_glue, hT.dir_eq]⟩

variable (ov : Bool) (hT : T.CanTwist p) (h : T.Matches U)

/-- The crossings inside, on the marks and outside, after a twist. -/
def liftCrossing : GlueCrossing T U → GlueCrossing (T.twist p ov hT) U :=
  Sum.map (fun c => ⟨c.1.castSucc, (onSide_twist_castSucc ov hT true c.1).2 c.2⟩) id

/-- The crossings of the twisted glued code in the code glued from the twisted inside. -/
noncomputable def twistGlue (w : Fin (Fintype.card (GlueCrossing T U) + 1)) :
    GlueCrossing (T.twist p ov hT) U :=
  Fin.lastCases (motive := fun _ => GlueCrossing (T.twist p ov hT) U)
    (.inl ⟨twistCrossing ov hT, onSide_twistCrossing ov hT⟩)
    (fun w => liftCrossing ov hT (glueNumber T U w)) w

/-- These crossings are all the crossings. -/
theorem twistGlue_bijective : Function.Bijective (twistGlue (U := U) ov hT) := by
  have hinj : Function.Injective (liftCrossing (U := U) ov hT) :=
    Function.Injective.sumMap (fun a b e => Subtype.ext
      (Fin.castSucc_injective _ (congrArg Subtype.val e))) Function.injective_id
  constructor
  · intro v w e
    induction v using Fin.lastCases with
    | last =>
      induction w using Fin.lastCases with
      | last => rfl
      | cast w =>
        simp only [twistGlue, Fin.lastCases_last, Fin.lastCases_castSucc] at e
        rcases hw : glueNumber T U w with c | c <;> rw [hw] at e
        · simp only [liftCrossing, Sum.map_inl, Sum.inl.injEq, Subtype.mk.injEq] at e
          exact absurd e.symm c.1.castSucc_ne_last
        · simp [liftCrossing] at e
    | cast v =>
      induction w using Fin.lastCases with
      | last =>
        simp only [twistGlue, Fin.lastCases_last, Fin.lastCases_castSucc] at e
        rcases hv : glueNumber T U v with c | c <;> rw [hv] at e
        · simp only [liftCrossing, Sum.map_inl, Sum.inl.injEq, Subtype.mk.injEq] at e
          exact absurd e c.1.castSucc_ne_last
        · simp [liftCrossing] at e
      | cast w =>
        simp only [twistGlue, Fin.lastCases_castSucc] at e
        rw [(glueNumber T U).injective (hinj e)]
  · rintro (⟨c, hc⟩ | c)
    · induction c using Fin.lastCases with
      | last => exact ⟨Fin.last _, by simp [twistGlue]⟩
      | cast c =>
        refine ⟨((glueNumber T U).symm
          (.inl ⟨c, (onSide_twist_castSucc ov hT true c).1 hc⟩)).castSucc, ?_⟩
        simp [twistGlue, liftCrossing]
    · exact ⟨((glueNumber T U).symm (.inr c)).castSucc, by simp [twistGlue, liftCrossing]⟩

/-- The names of the crossings of the twisted glued code. -/
noncomputable def twistGlueEquiv :
    Fin (Fintype.card (GlueCrossing T U) + 1) ≃
      Fin (Fintype.card (GlueCrossing (T.twist p ov hT) U)) :=
  (Equiv.ofBijective _ (twistGlue_bijective ov hT)).trans (glueNumber (T.twist p ov hT) U).symm

/-- **Gluing commutes with a twist.** -/
theorem relabels_twist_glue :
    Relabels ((T.glue U h).twist p ov (hT.glue h))
      ((T.twist p ov hT).glue U ((matches_twist_iff ov hT).2 h)) (twistGlueEquiv ov hT) := by
  let T' := T.twist p ov hT
  let G := T.glue U h
  have hG : G.CanTwist p := hT.glue h
  let E := twistGlueEquiv (U := U) ov hT
  let φ : GlueDart T U → GlueDart T' U :=
    Sum.map (fun z => ⟨liftDart z.1, by rw [region_twist_liftDart]; exact z.2⟩) id
  have hl : ∀ x : G.code.Dart,
      glueEquiv T' U (Prod.map E id (liftDart x)) = φ (glueEquiv T U x) := by
    intro x
    refine Eq.trans ?_ (glueEquiv_relabel (T := T') (U := U) (T' := T) (U' := U)
      (ψ := liftCrossing ov hT) (φ := φ) (fun y i => ?_) x)
    · refine congrArg (fun w => glueEquiv T' U (w, x.2)) ?_
      simp [E, twistGlueEquiv, twistGlue, relabel, T']
    · rcases y with c | q | c
      · rfl
      · by_cases hi : i = 2
        · subst hi
          simp [liftCrossing, φ, glueSplit]
        · simp [liftCrossing, φ, glueSplit, hi, liftDart, T']
      · rfl
  have hla : ∀ i : ZMod 4, glueEquiv T' U (Prod.map E id (Fin.last _, i)) =
      .inl ⟨(twistCrossing ov hT, i), by rw [region_twist_last]; simp⟩ := by
    intro i
    simp [E, twistGlueEquiv, twistGlue, glueEquiv, glueSplit, T']
  have r0 : ∀ q, T.region (T.mark q, 0) ≠ some false := fun q => by
    rw [T.region_mark]; decide
  have hm : ∀ q, glueEquiv T U (G.mark q, 0) = .inl ⟨(T.mark q, 0), r0 q⟩ := fun q => by
    simp +decide [G, glue, glueEquiv, glueSplit]
  have hiff : ∀ (x : G.code.Dart) q, x = (G.mark q, 0) ↔
      glueEquiv T U x = .inl ⟨(T.mark q, 0), r0 q⟩ := fun x q =>
    ⟨fun e => (congrArg (glueEquiv T U) e).trans (hm q),
      fun e => (glueEquiv T U).injective (e.trans (hm q).symm)⟩
  -- where an arc of the glued code ends after the twist
  have hj : ∀ x : G.code.Dart, glueEquiv T' U (Prod.map E id (G.twistDart p x)) =
      Sum.map (fun z => ⟨T.twistDart p z.1, by
        unfold twistDart
        split_ifs
        · rw [region_twist_last]; simp
        · rw [region_twist_last]; simp
        · rw [region_twist_liftDart]; exact z.2⟩) id (glueEquiv T U x) := by
    intro x
    by_cases h1 : x = (G.mark p, 0)
    · subst h1
      refine Eq.trans ?_ (congrArg _ (hm p)).symm
      refine (congrArg (fun w => glueEquiv T' U (Prod.map E id w)) (if_pos rfl)).trans
        ((hla 3).trans ?_)
      exact congrArg Sum.inl (Subtype.ext (if_pos rfl).symm)
    by_cases h2 : x = (G.mark (p + 1), 0)
    · subst h2
      refine Eq.trans ?_ (congrArg _ (hm (p + 1))).symm
      refine (congrArg (fun w => glueEquiv T' U (Prod.map E id w))
        ((if_neg h1).trans (if_pos rfl))).trans ((hla 2).trans ?_)
      exact congrArg Sum.inl (Subtype.ext ((if_neg hT.dart_ne.symm).trans (if_pos rfl)).symm)
    refine (congrArg (fun w => glueEquiv T' U (Prod.map E id w))
      ((if_neg h1).trans (if_neg h2))).trans ((hl x).trans ?_)
    rw [hiff] at h1 h2
    rcases hw : glueEquiv T U x with z | z
    · simp only [φ, Sum.map_inl, Sum.inl.injEq]
      refine Subtype.ext ?_
      show liftDart z.1 = T.twistDart p z.1
      rw [twistDart, if_neg (fun e => h1 (hw.trans (congrArg Sum.inl (Subtype.ext e)))),
        if_neg (fun e => h2 (hw.trans (congrArg Sum.inl (Subtype.ext e))))]
    · rfl
  refine ⟨rfl, fun d => ?_, fun d => ?_, fun d => ?_, fun q => ?_, fun c => ?_⟩
  · refine (glueEquiv T' U).injective ((glueEquiv_glueEdge _).trans ?_)
    show glueArc T' U (glueEquiv T' U (Prod.map E id d)) =
      glueEquiv T' U (Prod.map E id ((G.twistCode p ov hG).edge d))
    rcases exists_liftDart_or_last d with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · refine (congrArg (glueArc T' U) (hl x)).trans ?_
      by_cases h1 : x = (G.mark p, 0)
      · subst h1
        refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T' U (Prod.map E id w))
          (twistCode_edge_left ov hG)).trans (hla 0)).symm
        refine (congrArg (fun w => glueArc T' U (φ w)) (hm p)).trans ?_
        exact congrArg Sum.inl (Subtype.ext (twistCode_edge_left ov hT))
      by_cases h2 : x = (G.mark (p + 1), 0)
      · subst h2
        refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T' U (Prod.map E id w))
          (twistCode_edge_right ov hG)).trans (hla 1)).symm
        refine (congrArg (fun w => glueArc T' U (φ w)) (hm (p + 1))).trans ?_
        exact congrArg Sum.inl (Subtype.ext (twistCode_edge_right ov hT))
      refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T' U (Prod.map E id w))
        (twistCode_edge_liftDart ov hG h1 h2)).trans
          ((hj _).trans (congrArg _ (glueEquiv_glueEdge x)))).symm
      rw [hiff] at h1 h2
      rcases hw : glueEquiv T U x with z | z
      · exact congrArg Sum.inl (Subtype.ext (twistCode_edge_liftDart ov hT
          (fun e => h1 (hw.trans (congrArg Sum.inl (Subtype.ext e))))
          (fun e => h2 (hw.trans (congrArg Sum.inl (Subtype.ext e))))))
      · rfl
    · refine (congrArg (glueArc T' U) (hla i)).trans ?_
      have key : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      rcases key i with rfl | rfl | rfl | rfl
      · refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T' U (Prod.map E id w))
          (twistCode_edge_zero ov hG)).trans ((hl _).trans (congrArg φ (hm p)))).symm
        exact congrArg Sum.inl (Subtype.ext (twistCode_edge_zero ov hT))
      · refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T' U (Prod.map E id w))
          (twistCode_edge_one ov hG)).trans ((hl _).trans (congrArg φ (hm (p + 1))))).symm
        exact congrArg Sum.inl (Subtype.ext (twistCode_edge_one ov hT))
      · refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T' U (Prod.map E id w))
          (twistCode_edge_two ov hG)).trans ((hl _).trans (congrArg φ
            ((glueEquiv_glueEdge _).trans (congrArg _ (hm (p + 1))))))).symm
        exact congrArg Sum.inl (Subtype.ext (twistCode_edge_two ov hT))
      · refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T' U (Prod.map E id w))
          (twistCode_edge_three ov hG)).trans ((hl _).trans (congrArg φ
            ((glueEquiv_glueEdge _).trans (congrArg _ (hm p)))))).symm
        exact congrArg Sum.inl (Subtype.ext (twistCode_edge_three ov hT))
  · show glueOver T' U (glueEquiv T' U (Prod.map E id d)) = (G.twistCode p ov hG).isOver d
    rcases exists_liftDart_or_last d with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · refine ((congrArg (glueOver T' U) (hl x)).trans ?_).trans
        (twistCode_isOver_liftDart ov hG x).symm
      show _ = glueOver T U (glueEquiv T U x)
      rcases glueEquiv T U x with z | z
      · exact twistCode_isOver_liftDart ov hT z.1
      · rfl
    · exact ((congrArg (glueOver T' U) (hla i)).trans (twistCode_isOver_last ov hT i)).trans
        (twistCode_isOver_last ov hG i).symm
  · show glueOut T' U (glueEquiv T' U (Prod.map E id d)) = G.twistOut p d
    rcases exists_liftDart_or_last d with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · refine ((congrArg (glueOut T' U) (hl x)).trans ?_).trans (twistOut_liftDart x).symm
      show _ = glueOut T U (glueEquiv T U x)
      rcases glueEquiv T U x with z | z
      · exact twistOut_liftDart z.1
      · rfl
    · refine ((congrArg (glueOut T' U) (hla i)).trans ?_).trans (twistOut_last i).symm
      rw [dir_glue]
      exact twistOut_last i
  · show E ((glueNumber T U).symm (.inr (.inl q))).castSucc = _
    simp [E, twistGlueEquiv, twistGlue, liftCrossing, glue]
  · induction c using Fin.lastCases with
    | last =>
      show glueSide T' U (glueNumber T' U (E (Fin.last _))) = G.twistInner (Fin.last _)
      simp [E, twistGlueEquiv, twistGlue, twistInner, glueSide, T']
    | cast c =>
      show glueSide T' U (glueNumber T' U (E c.castSucc)) = G.twistInner c.castSucc
      have hc : ∀ w : Fin (Fintype.card (GlueCrossing T U)),
          glueNumber T' U (E w.castSucc) = liftCrossing ov hT (glueNumber T U w) := fun w => by
        simp [E, twistGlueEquiv, twistGlue, T']
      refine (congrArg (glueSide T' U) (hc c)).trans ?_
      rw [show G.twistInner c.castSucc = G.inner c by simp [twistInner]]
      show _ = glueSide T U (glueNumber T U c)
      rcases glueNumber T U c with x | x | x <;> rfl

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- **The value of a twisted inside.** -/
theorem value_twist (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) :
    value a z δ (T.twist p ov hT) U =
      homflyValue a z δ ((T.glue U h).twist p ov (hT.glue h)).diagram := by
  rw [value_eq ((matches_twist_iff ov hT).2 h)]
  exact (homflyValue_congr hδ (relabels_twist_glue ov hT h).isoCarrying).symm

omit h in
/-- **Opposite twists at one place cancel.** -/
theorem value_twist_twist (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (U : MarkedCode N) :
    value a z δ ((T.twist p ov hT).twist p (!ov) (hT.twist ov hT)) U = value a z δ T U := by
  by_cases h : T.Matches U
  swap
  · have h0 : ∀ X : MarkedCode N, ¬ X.Matches U → value a z δ X U = 0 := fun X hX => dif_neg hX
    rw [h0 T h, h0 _ fun h' => h ((matches_twist_iff ov hT).1
      ((matches_twist_iff (!ov) (hT.twist ov hT)).1 h'))]
  rw [value_twist (!ov) (hT.twist ov hT) ((matches_twist_iff ov hT).2 h) hδ,
    ← homflyValue_congr hδ
      (X := (((T.glue U h).twist p ov (hT.glue h)).twist p (!ov)
        ((hT.glue h).twist ov (hT.glue h))).diagram)
      ((relabels_twist_glue ov hT h).twist (!ov)
        ((hT.glue h).twist ov (hT.glue h))).isoCarrying, value_eq h]
  let G := T.glue U h
  have hG : G.CanTwist p := hT.glue h
  obtain ⟨_, _, u, v, hne, e1, e2, ou, ov', -, -, he⟩ :=
    PD.exists_addsOrientedBigon_insertBigon (D := G.code) (x := (G.mark p, 0))
      (y := (G.mark (p + 1), 0)) (ov := ov) (hxy := hG.dart_ne) (hface := G.face_mark p) G.ori
  let Y : Σ D : PD, D.Orientation :=
    ⟨G.code.insertBigon (G.mark p, 0) (G.mark (p + 1), 0) ov hG.dart_ne (G.face_mark p),
      G.code.insertBigonOrientation (G.mark p, 0) (G.mark (p + 1), 0) ov hG.dart_ne (G.face_mark p)
        G.ori⟩
  have hiso : PD.IsoCarrying ((G.twist p ov hG).twist p (!ov) (hG.twist ov hG)).code Y.1
      ((G.twist p ov hG).twist p (!ov) (hG.twist ov hG)).ori.out Y.2.out := by
    refine ⟨rfl, Equiv.refl _, fun _ => 0, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩ <;>
      simp only [add_zero, Equiv.refl_apply]
    · rfl
    · rfl
    · show PD.insertBigonOut G.code _ _ G.ori.out (c, i) =
        (G.twist p ov hG).twistOut p (c, i)
      rcases exists_liftDart_or_last ((c, i) : Fin (G.code.numCrossings + 1 + 1) × ZMod 4) with
        ⟨x, hx⟩ | ⟨j, hx⟩ <;> rw [hx]
      · rcases exists_liftDart_or_last x with ⟨y, rfl⟩ | ⟨j, rfl⟩
        · rw [PD.insertBigonOut_liftDart]
          exact ((twistOut_liftDart _).trans (twistOut_liftDart y)).symm
        · rw [PD.insertBigonOut_inner]
          refine Eq.trans ?_ ((twistOut_liftDart _).trans (twistOut_last j)).symm
          show PD.bigonOut (G.dir (p + 1)) (G.dir p) j = _
          rw [hG.dir_eq]
          generalize G.dir p = b
          clear hx
          revert j b
          decide
      · rw [PD.insertBigonOut_last]
        refine Eq.trans ?_ (twistOut_last j).symm
        show PD.bigonOut (G.dir p) (G.dir (p + 1)) j = _
        rw [dir_twist, hG.dir_eq]
        generalize G.dir p = b
        clear hx
        revert j b
        decide
  rw [homflyValue_congr hδ hiso]
  exact ((invariantUpTo hδ _).bigon G.diagram Y G.code.isPlanar Y.1.isPlanar le_rfl u v hne e1 e2
    (by rw [ou, ov']; simp) he).symm

omit h in
/-- **The quadratic relation of two positive twists at one place.** -/
theorem value_twist_twist_pos (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (U : MarkedCode N) :
    value a z δ ((T.twist p false hT).twist p false (hT.twist false hT)) U =
      (((a ^ 2)⁻¹ : Rˣ) : R) * value a z δ T U +
        ((a⁻¹ : Rˣ) : R) * z * value a z δ (T.twist p false hT) U := by
  have h1 : value a z δ ((T.twist p false hT).twist p (!false) (hT.twist false hT)) U =
      value a z δ T U := value_twist_twist false hT hδ U
  rw [value_twist_skein false (hT.twist false hT) hδ U, h1]
  simp [coeffSwitch, coeffSmooth]

end MarkedCode

end Mutation

end LinkPoly
