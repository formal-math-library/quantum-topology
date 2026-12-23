/-
Glued codes whose halves correspond dart by dart.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Value

/-!
# Glued codes with corresponding halves

A bijection of darts that commutes with the turns at the crossings is a relabelling.  So two
glued codes have one value if the darts of the two inner halves and those of the two outer halves
correspond, and the value of a code glued to itself is its own.

## Main statements

* `Diagram.PD.isoCarrying_of_dartEquiv`: relabellings from bijections of darts.
* `LinkPoly.Mutation.MarkedCode.isoCarrying_glue_of_equiv`: glued codes with corresponding halves.
* `LinkPoly.Mutation.MarkedCode.value_congr_left`, `value_congr_right`: corresponding insides, or
  outsides, have one value.
* `LinkPoly.Mutation.MarkedCode.value_self`: a code glued to itself.
-/

namespace Diagram

namespace PD

/-- A bijection of darts that commutes with turns and arcs and keeps over strands and directions
relabels a code. -/
theorem isoCarrying_of_dartEquiv {P Q : PD} {dir : P.Dart → Bool} {dir' : Q.Dart → Bool}
    (Φ : P.Dart ≃ Q.Dart) (hl : P.loops = Q.loops)
    (hrot : ∀ d, Φ (P.rot d) = Q.rot (Φ d)) (hedge : ∀ d, Φ (P.edge d) = Q.edge (Φ d))
    (hover : ∀ d, Q.isOver (Φ d) = P.isOver d) (hdir : ∀ d, dir' (Φ d) = dir d) :
    IsoCarrying P Q dir dir' := by
  have hplace : ∀ c i, Φ (c, i) = ((Φ (c, 0)).1, i + (Φ (c, 0)).2) := by
    intro c i
    have step : ∀ j, Φ (c, j) = ((Φ (c, 0)).1, j + (Φ (c, 0)).2) →
        Φ (c, j + 1) = ((Φ (c, 0)).1, j + 1 + (Φ (c, 0)).2) := fun j e => by
      refine (hrot (c, j)).trans ?_
      rw [e]
      exact Prod.ext rfl (add_right_comm _ _ _)
    have h0 : Φ (c, 0) = ((Φ (c, 0)).1, 0 + (Φ (c, 0)).2) := by rw [zero_add]
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 0 + 1 ∨ i = 0 + 1 + 1 ∨ i = 0 + 1 + 1 + 1 := by decide
    rcases key i with rfl | rfl | rfl | rfl
    exacts [h0, step _ h0, step _ (step _ h0), step _ (step _ (step _ h0))]
  have hbij : Function.Bijective fun c => (Φ (c, 0)).1 := by
    constructor
    · intro c c' e
      have h : Φ (c, (Φ (c', 0)).2 - (Φ (c, 0)).2) = Φ (c', 0) := by
        rw [hplace c, sub_add_cancel]
        exact Prod.ext e rfl
      exact congrArg Prod.fst (Φ.injective h)
    · intro c'
      obtain ⟨⟨c, i⟩, e⟩ := Φ.surjective (c', 0)
      rw [hplace] at e
      exact ⟨c, congrArg Prod.fst e⟩
  refine ⟨hl, Equiv.ofBijective _ hbij, fun c => (Φ (c, 0)).2, fun c i => ?_, fun c i => ?_,
    fun c i => ?_⟩ <;>
    simp only [Equiv.ofBijective_apply]
  · rw [← hplace, ← hedge]
    exact hplace _ _
  · rw [← hplace, hover]
  · rw [← hplace, hdir]

end PD

end Diagram

namespace LinkPoly

namespace Mutation

open Diagram Descent

namespace MarkedCode

variable {N : ℕ} [NeZero N] {T U T' U' : MarkedCode N}

/-- An inner dart that is the image of no mark is at a crossing inside. -/
theorem onSide_of_image {φ : {d : T.code.Dart // T.region d ≠ some false} ≃
      {d : T'.code.Dart // T'.region d ≠ some false}}
    (hmark : ∀ p i h, (φ ⟨(T.mark p, i), h⟩).1 = (T'.mark p, i))
    (x : {d : T.code.Dart // T.region d ≠ some false}) (hx : ¬ T.IsMarked x.1.1) :
    T'.OnSide true (φ x).1.1 := by
  rcases T'.inner_cases (φ x).2 with hs | ⟨p, hi, hp⟩
  · exact hs
  · have h : T.region (T.mark p, (φ x).1.2) ≠ some false := by
      rw [T.region_mark]
      split_ifs <;> simp
    have e : φ ⟨_, h⟩ = φ x := Subtype.ext ((hmark p _ h).trans hp.symm)
    exact absurd ⟨p, congrArg (fun z => z.1.1) (φ.injective e)⟩ hx

/-- An outer dart that is the image of no mark is at a crossing outside. -/
theorem onSide_of_image' {φ : {d : U.code.Dart // U.region d = some false} ≃
      {d : U'.code.Dart // U'.region d = some false}}
    (hmark : ∀ p h, (φ ⟨(U.mark p, 2), h⟩).1 = (U'.mark p, 2))
    (x : {d : U.code.Dart // U.region d = some false}) (hx : ¬ U.IsMarked x.1.1) :
    U'.OnSide false (φ x).1.1 := by
  rcases U'.outer_cases (φ x).2 with hs | ⟨p, hp⟩
  · exact hs
  · have h : U.region (U.mark p, 2) = some false := by
      rw [U.region_mark]
      rfl
    have e : φ ⟨_, h⟩ = φ x := Subtype.ext ((hmark p h).trans hp.symm)
    exact absurd ⟨p, congrArg (fun z => z.1.1) (φ.injective e)⟩ hx

/-- **Glued codes whose halves correspond are relabelled codes.** -/
theorem isoCarrying_glue_of_equiv (h : T.Matches U) (h' : T'.Matches U')
    (φ : {d : T.code.Dart // T.region d ≠ some false} ≃
      {d : T'.code.Dart // T'.region d ≠ some false})
    (ψ : {d : U.code.Dart // U.region d = some false} ≃
      {d : U'.code.Dart // U'.region d = some false})
    (hl : T.code.loops + U.code.loops = T'.code.loops + U'.code.loops)
    (hmark : ∀ p i h, (φ ⟨(T.mark p, i), h⟩).1 = (T'.mark p, i))
    (hmark' : ∀ p h, (ψ ⟨(U.mark p, 2), h⟩).1 = (U'.mark p, 2))
    (hrot : ∀ x y, T.OnSide true x.1.1 → y.1 = T.code.rot x.1 → (φ y).1 = T'.code.rot (φ x).1)
    (hrot' : ∀ x y, U.OnSide false x.1.1 → y.1 = U.code.rot x.1 → (ψ y).1 = U'.code.rot (ψ x).1)
    (hedge : ∀ x y, y.1 = T.code.edge x.1 → (φ y).1 = T'.code.edge (φ x).1)
    (hedge' : ∀ x y, y.1 = U.code.edge x.1 → (ψ y).1 = U'.code.edge (ψ x).1)
    (hover : ∀ x, T'.code.isOver (φ x).1 = T.code.isOver x.1)
    (hover' : ∀ x, U'.code.isOver (ψ x).1 = U.code.isOver x.1)
    (hout : ∀ x, T'.ori.out (φ x).1 = T.ori.out x.1)
    (hout' : ∀ x, U'.ori.out (ψ x).1 = U.ori.out x.1) :
    PD.IsoCarrying (T.glue U h).code (T'.glue U' h').code (T.glue U h).ori.out
      (T'.glue U' h').ori.out := by
  show PD.IsoCarrying (gluePD T U) (gluePD T' U') (glueOri T U h).out (glueOri T' U' h').out
  let χ : GlueDart T U ≃ GlueDart T' U' := Equiv.sumCongr φ ψ
  let Φ := ((glueEquiv T U).trans χ).trans (glueEquiv T' U').symm
  have hΦ : ∀ x, glueEquiv T' U' (Φ x) = χ (glueEquiv T U x) := fun x =>
    (glueEquiv T' U').apply_symm_apply _
  refine PD.isoCarrying_of_dartEquiv Φ hl (fun x => ?_) (fun x => ?_) (fun x => ?_) fun x => ?_
  · obtain ⟨y, i⟩ := x
    obtain ⟨w, rfl⟩ := (glueNumber T U).symm.surjective y
    have hsp : ∀ j, glueEquiv T U ((glueNumber T U).symm w, j) = glueSplit T U (w, j) := fun j => by
      simp [glueEquiv]
    rcases w with c | p | c
    · let u : ∀ j, {d : T.code.Dart // T.region d ≠ some false} := fun j =>
        ⟨(c.1, j), by rw [T.region_of_onSide (d := (c.1, j)) c.2]; simp⟩
      have hu : ∀ j, Φ ((glueNumber T U).symm (.inl c), j) =
          ((glueNumber T' U').symm (.inl ⟨(φ (u j)).1.1, onSide_of_image hmark _ c.2.1⟩),
            (φ (u j)).1.2) := fun j => by
        refine Eq.trans ?_ (glueInner_of_onSide T' U' (onSide_of_image hmark _ c.2.1) (φ (u j)).2)
        refine (glueEquiv T' U').injective ((hΦ _).trans ?_)
        rw [hsp, glueInner, Equiv.apply_symm_apply]
        rfl
      show Φ ((glueNumber T U).symm (.inl c), i + 1) = _
      refine (hu (i + 1)).trans (Eq.trans ?_ (congrArg (gluePD T' U').rot (hu i)).symm)
      have e := hrot (u i) (u (i + 1)) c.2 rfl
      have e1 : (φ (u (i + 1))).1.1 = (φ (u i)).1.1 := (Prod.ext_iff.1 e).1
      have e2 : (φ (u (i + 1))).1.2 = (φ (u i)).1.2 + 1 := (Prod.ext_iff.1 e).2
      exact Prod.ext (congrArg (glueNumber T' U').symm (congrArg Sum.inl (Subtype.ext e1))) e2
    · have hu : ∀ j, Φ ((glueNumber T U).symm (.inr (.inl p)), j) =
          ((glueNumber T' U').symm (.inr (.inl p)), j) := fun j => by
        refine (glueEquiv T' U').injective ((hΦ _).trans ?_)
        rw [hsp]
        by_cases hj : j = 2
        · subst hj
          rw [← glueOuter_mark T' U' (by rw [U'.region_mark]; rfl), glueOuter,
            Equiv.apply_symm_apply]
          simp only [glueSplit, dite_true, χ, Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq]
          exact Subtype.ext (hmark' p _)
        · rw [← glueInner_mark T' U' (by rw [T'.region_mark, if_neg hj]; split_ifs <;> simp),
            glueInner, Equiv.apply_symm_apply]
          simp only [glueSplit, dif_neg hj, χ, Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq]
          exact Subtype.ext (hmark p j _)
      show Φ ((glueNumber T U).symm (.inr (.inl p)), i + 1) = _
      exact (hu (i + 1)).trans (congrArg (gluePD T' U').rot (hu i)).symm
    · let u : ∀ j, {d : U.code.Dart // U.region d = some false} := fun j =>
        ⟨(c.1, j), U.region_of_onSide (d := (c.1, j)) c.2⟩
      have hu : ∀ j, Φ ((glueNumber T U).symm (.inr (.inr c)), j) =
          ((glueNumber T' U').symm
              (.inr (.inr ⟨(ψ (u j)).1.1, onSide_of_image' hmark' _ c.2.1⟩)),
            (ψ (u j)).1.2) := fun j => by
        refine Eq.trans ?_ (glueOuter_of_onSide T' U' (onSide_of_image' hmark' _ c.2.1) (ψ (u j)).2)
        refine (glueEquiv T' U').injective ((hΦ _).trans ?_)
        rw [hsp, glueOuter, Equiv.apply_symm_apply]
        rfl
      show Φ ((glueNumber T U).symm (.inr (.inr c)), i + 1) = _
      refine (hu (i + 1)).trans (Eq.trans ?_ (congrArg (gluePD T' U').rot (hu i)).symm)
      have e := hrot' (u i) (u (i + 1)) c.2 rfl
      have e1 : (ψ (u (i + 1))).1.1 = (ψ (u i)).1.1 := (Prod.ext_iff.1 e).1
      have e2 : (ψ (u (i + 1))).1.2 = (ψ (u i)).1.2 + 1 := (Prod.ext_iff.1 e).2
      exact Prod.ext (congrArg (glueNumber T' U').symm
        (congrArg (fun z => Sum.inr (Sum.inr z)) (Subtype.ext e1))) e2
  · refine (glueEquiv T' U').injective ?_
    refine ((hΦ _).trans ?_).trans
      ((glueEquiv_glueEdge (T := T') (U := U') (Φ x)).trans (congrArg _ (hΦ x))).symm
    refine (congrArg χ (glueEquiv_glueEdge (T := T) (U := U) x)).trans ?_
    rcases glueEquiv T U x with d | d
    · exact congrArg Sum.inl (Subtype.ext (hedge d _ rfl))
    · exact congrArg Sum.inr (Subtype.ext (hedge' d _ rfl))
  · show glueOver T' U' (glueEquiv T' U' (Φ x)) = glueOver T U (glueEquiv T U x)
    rw [hΦ]
    rcases glueEquiv T U x with d | d
    · exact hover d
    · exact hover' d
  · show glueOut T' U' (glueEquiv T' U' (Φ x)) = glueOut T U (glueEquiv T U x)
    rw [hΦ]
    rcases glueEquiv T U x with d | d
    · exact hout d
    · exact hout' d

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- **Corresponding insides have one value against every outside.** -/
theorem value_congr_left (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (φ : {d : T.code.Dart // T.region d ≠ some false} ≃
      {d : T'.code.Dart // T'.region d ≠ some false})
    (hl : T.code.loops = T'.code.loops)
    (hmark : ∀ p i h, (φ ⟨(T.mark p, i), h⟩).1 = (T'.mark p, i))
    (hrot : ∀ x y, T.OnSide true x.1.1 → y.1 = T.code.rot x.1 → (φ y).1 = T'.code.rot (φ x).1)
    (hedge : ∀ x y, y.1 = T.code.edge x.1 → (φ y).1 = T'.code.edge (φ x).1)
    (hover : ∀ x, T'.code.isOver (φ x).1 = T.code.isOver x.1)
    (hout : ∀ x, T'.ori.out (φ x).1 = T.ori.out x.1) (U : MarkedCode N) :
    value a z δ T' U = value a z δ T U := by
  have hd : ∀ p, T'.dir p = T.dir p := fun p => by
    have h0 : T.region (T.mark p, 0) ≠ some false := by rw [T.region_mark]; decide
    have e := hout ⟨_, h0⟩
    rwa [hmark p 0 h0] at e
  by_cases h : T.Matches U
  · have h' : T'.Matches U := fun p => (hd p).trans (h p)
    rw [value_eq h, value_eq h']
    refine (homflyValue_congr hδ (isoCarrying_glue_of_equiv h h' φ (Equiv.refl _) (by rw [hl])
      hmark (fun _ _ => rfl) hrot (fun _ _ _ e => e) hedge (fun _ _ e => e) hover (fun _ => rfl)
      hout fun _ => rfl)).symm
  · have h' : ¬ T'.Matches U := fun h' => h fun p => (hd p).symm.trans (h' p)
    simp only [Matches] at h h'
    rw [value, value, dif_neg h, dif_neg h']

/-- **Corresponding outsides have one value against every inside.** -/
theorem value_congr_right (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (ψ : {d : U.code.Dart // U.region d = some false} ≃
      {d : U'.code.Dart // U'.region d = some false})
    (hl : U.code.loops = U'.code.loops)
    (hmark : ∀ p h, (ψ ⟨(U.mark p, 2), h⟩).1 = (U'.mark p, 2))
    (hrot : ∀ x y, U.OnSide false x.1.1 → y.1 = U.code.rot x.1 → (ψ y).1 = U'.code.rot (ψ x).1)
    (hedge : ∀ x y, y.1 = U.code.edge x.1 → (ψ y).1 = U'.code.edge (ψ x).1)
    (hover : ∀ x, U'.code.isOver (ψ x).1 = U.code.isOver x.1)
    (hout : ∀ x, U'.ori.out (ψ x).1 = U.ori.out x.1) (T : MarkedCode N) :
    value a z δ T U' = value a z δ T U := by
  have hd : ∀ p, U'.dir p = U.dir p := fun p => by
    have h2 : U.region (U.mark p, 2) = some false := by rw [U.region_mark]; rfl
    have e := hout ⟨_, h2⟩
    rw [hmark p h2, U'.out_mark, U.out_mark] at e
    simpa +decide using e
  by_cases h : T.Matches U
  · have h' : T.Matches U' := fun p => (h p).trans (hd p).symm
    rw [value_eq h, value_eq h']
    refine (homflyValue_congr hδ (isoCarrying_glue_of_equiv h h' (Equiv.refl _) ψ (by rw [hl])
      (fun _ _ _ => rfl) hmark (fun _ _ _ e => e) hrot (fun _ _ e => e) hedge (fun _ => rfl)
      hover (fun _ => rfl) hout)).symm
  · have h' : ¬ T.Matches U' := fun h' => h fun p => (h' p).trans (hd p)
    simp only [Matches] at h h'
    rw [value, value, dif_neg h, dif_neg h']

/-- **A code glued to itself has its own value.** -/
theorem value_self (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (T : MarkedCode N)
    (hl : T.code.loops = 0) : value a z δ T T = homflyValue a z δ T.diagram := by
  have h : T.Matches T := fun _ => rfl
  rw [value_eq h]
  let join : GlueDart T T → T.code.Dart := Sum.elim Subtype.val Subtype.val
  have hjoin : Function.Bijective join := by
    constructor
    · rintro (⟨d, hd⟩ | ⟨d, hd⟩) (⟨e, he⟩ | ⟨e, he⟩) (hde : d = e)
      · exact congrArg Sum.inl (Subtype.ext hde)
      · exact absurd (hde ▸ he) hd
      · exact absurd (hde ▸ hd) he
      · exact congrArg Sum.inr (Subtype.ext hde)
    · intro d
      by_cases hd : T.region d = some false
      · exact ⟨.inr ⟨d, hd⟩, rfl⟩
      · exact ⟨.inl ⟨d, hd⟩, rfl⟩
  refine homflyValue_congr hδ (?_ : PD.IsoCarrying (gluePD T T) T.code (glueOri T T h).out
    T.ori.out)
  refine (PD.isoCarrying_of_dartEquiv
    ((glueEquiv T T).trans (Equiv.ofBijective join hjoin)) ?_ (fun x => ?_) (fun x => ?_)
    (fun x => ?_) fun x => ?_)
  · show T.code.loops + T.code.loops = T.code.loops
    omega
  · obtain ⟨y, i⟩ := x
    obtain ⟨w, rfl⟩ := (glueNumber T T).symm.surjective y
    have hsp : ∀ j, glueEquiv T T ((glueNumber T T).symm w, j) = glueSplit T T (w, j) := fun j => by
      simp [glueEquiv]
    show join (glueEquiv T T ((glueNumber T T).symm w, i + 1)) =
      T.code.rot (join (glueEquiv T T ((glueNumber T T).symm w, i)))
    rw [hsp, hsp]
    rcases w with c | p | c
    · rfl
    · have hp : ∀ j, join (glueSplit T T (.inr (.inl p), j)) = (T.mark p, j) := fun j => by
        by_cases hj : j = 2 <;> simp [glueSplit, hj, join]
      rw [hp, hp]
      rfl
    · rfl
  · show join (glueEquiv T T (glueEdge T T x)) = T.code.edge (join (glueEquiv T T x))
    rw [glueEquiv_glueEdge]
    rcases glueEquiv T T x with d | d <;> rfl
  · show T.code.isOver (join (glueEquiv T T x)) = glueOver T T (glueEquiv T T x)
    rcases glueEquiv T T x with d | d <;> rfl
  · show T.ori.out (join (glueEquiv T T x)) = glueOut T T (glueEquiv T T x)
    rcases glueEquiv T T x with d | d <;> rfl

end MarkedCode

end Mutation

end LinkPoly
