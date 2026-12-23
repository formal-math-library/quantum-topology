/-
The colouring of the other middle web of a square and the two pairs of contexts it gives.
-/
import Canon.Lemmas.FloerLinks.Interchange.Square

/-!
# The middle of the other order

A coloured foam of one order gives its pigments on the first, the middle and the last web.  The
middle web of the other order takes outside the second disc those of the first web and outside the
first disc those of the last, which is a colouring, and the only possible one.  So each of the two
pieces sits in two contexts.

## Main results

* `FloerLinks.Interchange.IsSquare.exists_contexts`: **the contexts**.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat Set
open FloerLinks.OneLine FloerLinks.Locality FloerLinks.RootValue

namespace FloerLinks.Interchange

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ₁ Γ₂ Γ' A B : PlaneWeb} {U U' D : Set (ℝ × ℝ)}

/-- A segment outside the disc keeps its thickness through a realised piece. -/
theorem thickness_eq_of_leaves (hD : StrictConvex ℝ D) (hDc : IsClosed D) {P : LocalTerm N}
    {X : FoamBetween A B} (hX : P.IsRealizedBy D X) {e : Fin A.numEdges} {e' : Fin B.numEdges}
    (ht : B.tail e' = A.tail e) (hh : B.head e' = A.head e) (he : LeavesDisc D A e) :
    B.thickness e' = A.thickness e := by
  obtain ⟨s, hs, hout⟩ := exists_lineMap_notMem hDc he
  rw [← (X.topSide_spec e').2.2, ← (X.bottomSide_spec e).2.2,
    facet_bottomSide_eq_topSide hD hDc hX ht hh hs hout]

/-- A realised piece keeps the segments inside a disc apart from its own. -/
theorem innerSegments_eq_of_disjoint (hdisj : Disjoint U D) (hD : StrictConvex ℝ D)
    (hDc : IsClosed D) {P : LocalTerm N} {X : FoamBetween A B} (hX : P.IsRealizedBy D X)
    (hout : outerSegments D A = outerSegments D B) : innerSegments U A = innerSegments U B := by
  ext s
  constructor
  · rintro ⟨e, ht, hh, rfl⟩
    have hl : LeavesDisc D A e := Or.inl (disjoint_left.1 hdisj ht)
    obtain ⟨e', q₁, q₂⟩ := exists_sameSegment hout hl
    refine ⟨e', q₁ ▸ ht, q₂ ▸ hh, ?_⟩
    rw [q₁, q₂, thickness_eq_of_leaves hD hDc hX q₁ q₂ hl]
  · rintro ⟨e, ht, hh, rfl⟩
    obtain ⟨e', q₁, q₂⟩ := exists_sameSegment hout.symm
      (show LeavesDisc D B e from Or.inl (disjoint_left.1 hdisj ht))
    refine ⟨e', q₁ ▸ ht, q₂ ▸ hh, ?_⟩
    rw [q₁, q₂, thickness_eq_of_leaves hD hDc hX q₁.symm q₂.symm
      (show LeavesDisc D A e' from Or.inl (q₁ ▸ disjoint_left.1 hdisj ht))]

/-- Pigments that are at each point those of some coloured web make a colouring. -/
theorem isColouring_of_stars {γ : Fin A.numEdges → Finset (Fin N)}
    (h : ∀ p, ∃ (B : PlaneWeb) (β : Fin B.numEdges → Finset (Fin N)), B.IsColouring β ∧
      (∀ e, A.tail e = p ∨ A.head e = p → ∃ e', B.tail e' = A.tail e ∧ B.head e' = A.head e ∧
        B.thickness e' = A.thickness e ∧ β e' = γ e) ∧
      ∀ e', B.tail e' = p ∨ B.head e' = p → ∃ e, A.tail e = B.tail e' ∧ A.head e = B.head e' ∧
        γ e = β e') :
    A.IsColouring γ := by
  refine ⟨fun e => ?_, fun e e' hne heq => ?_, fun e e' hne heq => ?_, fun p i => ?_⟩
  · obtain ⟨B, β, hβ, hto, -⟩ := h (A.tail e)
    obtain ⟨f, -, -, hth, hf⟩ := hto e (Or.inl rfl)
    rw [← hf, hβ.1 f, hth]
  · obtain ⟨B, β, hβ, hto, -⟩ := h (A.head e)
    obtain ⟨f, t₁, h₁, -, hf⟩ := hto e (Or.inr rfl)
    obtain ⟨f', t₂, h₂, -, hf'⟩ := hto e' (Or.inr heq.symm)
    rw [← hf, ← hf']
    exact hβ.2.1 f f' (fun q => hne (A.eq_of_ends (by rw [← t₁, ← h₁, ← t₂, ← h₂, q])))
      (by rw [h₁, h₂, heq])
  · obtain ⟨B, β, hβ, hto, -⟩ := h (A.tail e)
    obtain ⟨f, t₁, h₁, -, hf⟩ := hto e (Or.inl rfl)
    obtain ⟨f', t₂, h₂, -, hf'⟩ := hto e' (Or.inl heq.symm)
    rw [← hf, ← hf']
    exact hβ.2.2.1 f f' (fun q => hne (A.eq_of_ends (by rw [← t₁, ← h₁, ← t₂, ← h₂, q])))
      (by rw [t₁, t₂, heq])
  · obtain ⟨B, β, hβ, hto, hfrom⟩ := h p
    constructor
    · rintro ⟨e, rfl, hi⟩
      obtain ⟨f, -, hh, -, hf⟩ := hto e (Or.inr rfl)
      obtain ⟨g, hg, hgi⟩ := (hβ.2.2.2 _ i).1 ⟨f, hh, hf ▸ hi⟩
      obtain ⟨e', ht', -, he'⟩ := hfrom g (Or.inl hg)
      exact ⟨e', ht'.trans hg, he' ▸ hgi⟩
    · rintro ⟨e, rfl, hi⟩
      obtain ⟨f, ht, -, -, hf⟩ := hto e (Or.inl rfl)
      obtain ⟨g, hg, hgi⟩ := (hβ.2.2.2 _ i).2 ⟨f, ht, hf ▸ hi⟩
      obtain ⟨e', -, hh', he'⟩ := hfrom g (Or.inr hg)
      exact ⟨e', hh'.trans hg, he' ▸ hgi⟩

open Classical in
/-- **The contexts.**  A coloured foam of one order puts each piece in two contexts, and the
middle colouring of the other order is the only possible one. -/
theorem IsSquare.exists_contexts (h : IsSquare N U U' Γ Γ₁ Γ₂ Γ') {T S : LocalTerm N}
    {W : FoamBetween Γ Γ₁} {W' : FoamBetween Γ₁ Γ'} {V' : FoamBetween Γ Γ₂}
    {V : FoamBetween Γ₂ Γ'} (hW : T.IsRealizedBy U W) (hV : T.IsRealizedBy U V)
    (hW' : S.IsRealizedBy U' W') (hV' : S.IsRealizedBy U' V') (y : Colouring N W.toFoam)
    (y' : Colouring N W'.toFoam) (hy : W.topPigments y = W'.bottomPigments y') :
    ∃ γ₂, IsContext U (W.bottomPigments y) (W.topPigments y) γ₂ (W'.topPigments y') ∧
      IsContext U' (W'.bottomPigments y') (W'.topPigments y') (W.bottomPigments y) γ₂ ∧
      ∀ (z' : Colouring N V'.toFoam) (z : Colouring N V.toFoam),
        V'.bottomPigments z' = W.bottomPigments y → V'.topPigments z' = V.bottomPigments z →
        V.topPigments z = W'.topPigments y' → V.bottomPigments z = γ₂ := by
  have off : ∀ {p}, p ∈ U → p ∉ U' := fun hp => disjoint_left.1 h.disjoint hp
  have off' : ∀ {p}, p ∈ U' → p ∉ U := fun hp => disjoint_right.1 h.disjoint hp
  have cγ := W.isColouring_bottomPigments y
  have cγ' := W'.isColouring_topPigments y'
  -- twins of the segments of the other middle web
  have up : ∀ e, LeavesDisc U Γ₂ e → ∃ g, Γ'.tail g = Γ₂.tail e ∧ Γ'.head g = Γ₂.head e :=
    fun e he => exists_sameSegment h.outerTop he
  have down : ∀ e, LeavesDisc U' Γ₂ e → ∃ g, Γ.tail g = Γ₂.tail e ∧ Γ.head g = Γ₂.head e :=
    fun e he => exists_sameSegment h.outer'.symm he
  have other : ∀ e, ¬ LeavesDisc U Γ₂ e → LeavesDisc U' Γ₂ e := fun e he =>
    Or.inl (off (not_not.1 (not_or.1 he).1))
  obtain ⟨γ₂, γU, γU'⟩ : ∃ γ₂ : Fin Γ₂.numEdges → Finset (Fin N),
      (∀ e g, LeavesDisc U Γ₂ e → Γ'.tail g = Γ₂.tail e → Γ'.head g = Γ₂.head e →
        γ₂ e = W'.topPigments y' g) ∧
      ∀ e g, LeavesDisc U' Γ₂ e → Γ.tail g = Γ₂.tail e → Γ.head g = Γ₂.head e →
        γ₂ e = W.bottomPigments y g := by
    refine ⟨fun e => if he : LeavesDisc U Γ₂ e then W'.topPigments y' (up e he).choose
      else W.bottomPigments y (down e (other e he)).choose, fun e g he q₁ q₂ => ?_,
      fun e g he q₁ q₂ => ?_⟩
    · obtain ⟨r₁, r₂⟩ := (up e he).choose_spec
      simp only [dif_pos he]
      exact congrArg _ (Γ'.eq_of_ends (by rw [r₁, r₂, q₁, q₂]))
    by_cases heU : LeavesDisc U Γ₂ e
    · -- the segment is outside both discs and lies in all four webs
      obtain ⟨r₁, r₂⟩ := (up e heU).choose_spec
      simp only [dif_pos heU]
      obtain ⟨f, f₁, f₂⟩ := exists_sameSegment (e := (up e heU).choose) h.outerTop'.symm
        (show LeavesDisc U' Γ' _ by rw [LeavesDisc, r₁, r₂]; exact he)
      rw [← bottomPigments_eq_topPigments h.strict' h.closed' hW' y' f₁.symm f₂.symm
        (show LeavesDisc U' Γ₁ f by rw [LeavesDisc, f₁, f₂, r₁, r₂]; exact he),
        bottomPigments_eq_topPigments h.strict h.closed hW y (e := g) (e₁ := f)
          (by rw [f₁, r₁, q₁]) (by rw [f₂, r₂, q₂])
          (show LeavesDisc U Γ g by rw [LeavesDisc, q₁, q₂]; exact heU), hy]
    · obtain ⟨r₁, r₂⟩ := (down e (other e heU)).choose_spec
      simp only [dif_neg heU]
      exact congrArg _ (Γ.eq_of_ends (by rw [r₁, r₂, q₁, q₂]))
  have hcol : Γ₂.IsColouring γ₂ := by
    refine isColouring_of_stars fun p => ?_
    by_cases hp : p ∈ U'
    · refine ⟨Γ', W'.topPigments y', cγ', fun e he => ?_, fun g hg => ?_⟩
      · have hl : Γ₂.tail e ∉ U ∨ Γ₂.head e ∉ U :=
          he.imp (fun (q : Γ₂.tail e = p) => q.symm ▸ off' hp)
            fun (q : Γ₂.head e = p) => q.symm ▸ off' hp
        obtain ⟨g, q₁, q₂⟩ := up e hl
        exact ⟨g, q₁, q₂, thickness_eq_of_leaves h.strict h.closed hV q₁ q₂ hl,
          (γU e g hl q₁ q₂).symm⟩
      · have hl : Γ'.tail g ∉ U ∨ Γ'.head g ∉ U :=
          hg.imp (fun (q : Γ'.tail g = p) => q.symm ▸ off' hp)
            fun (q : Γ'.head g = p) => q.symm ▸ off' hp
        obtain ⟨e, q₁, q₂⟩ := exists_sameSegment h.outerTop.symm hl
        exact ⟨e, q₁, q₂, γU e g (by rw [LeavesDisc, q₁, q₂]; exact hl) q₁.symm q₂.symm⟩
    · refine ⟨Γ, W.bottomPigments y, cγ, fun e he => ?_, fun g hg => ?_⟩
      · have hl : Γ₂.tail e ∉ U' ∨ Γ₂.head e ∉ U' := 
          he.imp (fun (q : Γ₂.tail e = p) => q.symm ▸ hp) fun (q : Γ₂.head e = p) => q.symm ▸ hp
        obtain ⟨g, q₁, q₂⟩ := down e hl
        exact ⟨g, q₁, q₂, (thickness_eq_of_leaves h.strict' h.closed' hV' q₁.symm q₂.symm
          (show LeavesDisc U' Γ g by rw [LeavesDisc, q₁, q₂]; exact hl)).symm,
          (γU' e g hl q₁ q₂).symm⟩
      · have hl : Γ.tail g ∉ U' ∨ Γ.head g ∉ U' := 
          hg.imp (fun (q : Γ.tail g = p) => q.symm ▸ hp) fun (q : Γ.head g = p) => q.symm ▸ hp
        obtain ⟨e, q₁, q₂⟩ := exists_sameSegment h.outer' hl
        exact ⟨e, q₁, q₂, γU' e g (by rw [LeavesDisc, q₁, q₂]; exact hl) q₁.symm q₂.symm⟩
  have fill₁ : IsFillable (W.topPigments y) :=
    h.fillable Γ₁ (by simp) _ (W.isColouring_topPigments y)
  have fill : IsFillable (W.bottomPigments y) := h.fillable Γ (by simp) _ cγ
  have fill' : IsFillable (W'.topPigments y') := h.fillable Γ' (by simp) _ cγ'
  have fill₂ : IsFillable γ₂ := h.fillable Γ₂ (by simp) _ hcol
  refine ⟨γ₂, ?_, ?_, fun z' z e₁ e₂ e₃ => funext fun e => ?_⟩
  · exact {
      strict := h.strict
      closed := h.closed
      arcs := h.arcs Γ (by simp)
      arcsTop := h.arcs Γ₁ (by simp)
      arcs' := h.arcs Γ₂ (by simp)
      arcsTop' := h.arcs Γ' (by simp)
      inner := innerSegments_eq_of_disjoint h.disjoint h.strict' h.closed' hV' h.outer'
      innerTop := innerSegments_eq_of_disjoint h.disjoint h.strict' h.closed' hW' h.outerTop'
      outer := h.outer
      outer' := h.outerTop
      fillable := fill
      fillableTop := fill₁
      fillable' := fill₂
      fillableTop' := fill'
      colours := fun e e' ht _ q₁ q₂ =>
        (γU' e' e (Or.inl (q₁.symm ▸ off ht)) q₁.symm q₂.symm).symm
      coloursTop := fun e e' ht _ q₁ q₂ => by
        rw [hy]
        exact bottomPigments_eq_topPigments h.strict' h.closed' hW' y' q₁ q₂ (Or.inl (off ht))
      coloursOuter := fun e e' he q₁ q₂ =>
        bottomPigments_eq_topPigments h.strict h.closed hW y q₁ q₂ he
      coloursOuter' := fun e e' he q₁ q₂ => γU e e' he q₁ q₂ }
  · exact {
      strict := h.strict'
      closed := h.closed'
      arcs := h.arcs' Γ₁ (by simp)
      arcsTop := h.arcs' Γ' (by simp)
      arcs' := h.arcs' Γ (by simp)
      arcsTop' := h.arcs' Γ₂ (by simp)
      inner := (innerSegments_eq_of_disjoint h.disjoint.symm h.strict h.closed hW h.outer).symm
      innerTop :=
        (innerSegments_eq_of_disjoint h.disjoint.symm h.strict h.closed hV h.outerTop).symm
      outer := h.outerTop'
      outer' := h.outer'
      fillable := hy ▸ fill₁
      fillableTop := fill'
      fillable' := fill
      fillableTop' := fill₂
      colours := fun e e' ht _ q₁ q₂ => by
        rw [← hy]
        exact (bottomPigments_eq_topPigments h.strict h.closed hW y q₁.symm q₂.symm
          (Or.inl (q₁.symm ▸ off' ht))).symm
      coloursTop := fun e e' ht _ q₁ q₂ =>
        (γU e' e (Or.inl (q₁.symm ▸ off' ht)) q₁.symm q₂.symm).symm
      coloursOuter := fun e e' he q₁ q₂ =>
        bottomPigments_eq_topPigments h.strict' h.closed' hW' y' q₁ q₂ he
      coloursOuter' := fun e e' he q₁ q₂ =>
        (γU' e' e (show LeavesDisc U' Γ₂ e' by rw [LeavesDisc, q₁, q₂]; exact he)
          q₁.symm q₂.symm).symm }
  · by_cases he : LeavesDisc U Γ₂ e
    · obtain ⟨g, q₁, q₂⟩ := up e he
      rw [γU e g he q₁ q₂, bottomPigments_eq_topPigments h.strict h.closed hV z q₁ q₂ he, e₃]
    · obtain ⟨g, q₁, q₂⟩ := down e (other e he)
      rw [γU' e g (other e he) q₁ q₂, ← e₁, bottomPigments_eq_topPigments h.strict' h.closed' hV'
        z' q₁.symm q₂.symm (show LeavesDisc U' Γ g by rw [LeavesDisc, q₁, q₂]; exact other e he),
        e₂]

end FloerLinks.Interchange
