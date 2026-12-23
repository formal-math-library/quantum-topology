/-
Existence of the Khovanov functor of a planar diagram code made with the left pair.
-/
import Canon.Khovanov.LadybugLeft
import Canon.Lemmas.Khovanov.BurnsideExists
import Canon.Lemmas.Khovanov.LadybugLeft

/-!
# The Khovanov functor made with the left pair

The quiver of labellings of `Canon.Lemmas.CubeChains.LabelQuiver` matches the two paths around a
ladybug face of a cube of resolutions by the marked points of the crossings.  For a planar code
marked at the under darts of its crossings the matching is the ladybug matching, and the functor
on the cube that the quiver determines is a Khovanov functor
(`KhovanovB.exists_cubeFunctor_of_isPlanar`).  Marked at the over darts, the same construction
gives the functor of the left pair.

* `KhovanovB.BurnsideBridge.swapRel_of_isOver_eq`: labellings matched around a ladybug face
  agree at the darts of the strand of the first crossing that carries the marks.
* `KhovanovB.BurnsideBridge.label_eq_of_swapRel_left`: with marks at over darts, matched
  labellings agree on the circles that the left pair matches.
* `KhovanovB.exists_cubeFunctorLeft_of_isPlanar`: the existence of the functor, with its three
  properties stated without further definitions.
-/

open CategoryTheory

namespace KhovanovB

open Diagram CubeChains

variable {D : PD}

namespace BurnsideBridge

/-- **The matching of a ladybug face, on the marked strand.**  Let the crossings `a` and `b` of
a planar code form a ladybug configuration in the state `s`, let the crossings be marked at the
darts `(a, i)`, `(a, i + 2)` and `(b, j)`, `(b, j + 2)`, and let two labellings `M` of the state
changed at `a` and `M'` of the state changed at `b` be matched around the face.  Then `M` and
`M'` agree at both darts of the strand of `a` through `(a, i)`. -/
theorem swapRel_of_isOver_eq (h : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    (hl : IsLadybug D s a b) {i j : ZMod 4}
    {A11 : Type*} {f11 : D.Edge → A11} {L₀ M M' L₂ : D.Edge → Bool}
    (hsw : SwapRel (D.circleOf s) (D.circleOf (Function.update s a true))
      (D.circleOf (Function.update s b true)) f11 (D.edgeOf (a, i)) (D.edgeOf (a, i + 2))
      (D.edgeOf (b, j)) (D.edgeOf (b, j + 2)) L₀ M M' L₂)
    {k : ZMod 4} (hk : D.isOver (a, k) = D.isOver (a, i)) :
    M (D.edgeOf (a, k)) = M' (D.edgeOf (a, k)) := by
  obtain ⟨lb1, lb2⟩ := ladybug_of_isLadybug h hl i j
  obtain ⟨e, g, e', -, hlb⟩ := hsw
  have hp1 := (hlb lb1 lb2).1
  have hk' : k = i ∨ k = i + 2 := by
    have key : ∀ i k : ZMod 4, k = i ∨ k = i + 2 ∨ k = i + 1 ∨ k = i + 2 + 1 := by decide
    rcases key i k with e0 | e0 | e0 | e0
    · exact Or.inl e0
    · exact Or.inr e0
    · rw [e0, D.isOver_rot] at hk
      exact absurd hk (by cases D.isOver (a, i) <;> simp)
    · rw [e0, D.isOver_rot, LadybugFace.isOver_add_two] at hk
      exact absurd hk (by cases D.isOver (a, i) <;> simp)
  rcases hk' with rfl | rfl
  · exact hp1
  · obtain ⟨hab, hsa, hsb, hall, hne⟩ := hl
    have R1 := (h.mergeOrSplit_dart s a hsa i).split lb1.1
    have R2 := (h.mergeOrSplit_dart s b hsb j).split lb2.1
    have hZ : D.circleOf s (D.edgeOf (a, i)) = D.circleOf s (D.edgeOf (b, j)) := hall i j
    have hZq : D.circleOf s (D.edgeOf (b, j + 2)) = D.circleOf s (D.edgeOf (a, i)) :=
      (hall i (j + 2)).symm
    -- the circle that the two surgeries cut carries the label `1`
    have hL1 : L₀ (D.edgeOf (a, i)) = false := by
      by_contra hL
      have hL' : L₀ (D.edgeOf (a, i)) = true := by simpa using hL
      obtain ⟨x1, x2⟩ := (e.2.2.2.1 lb1.1).1 hL'
      have hall' : ∀ u, D.circleOf s u = D.circleOf s (D.edgeOf (a, i)) → M u = true := by
        intro u hu
        rcases Refines.fine_of_coarse R1 hu with h' | h'
        · rw [e.resp_right u _ h']; exact x1
        · rw [e.resp_right u _ h']; exact x2
      exact (g.2.2.2.2 lb2.2).1 ⟨hall' _ hZ.symm, hall' _ hZq⟩
    have hL2 : L₀ (D.edgeOf (b, j)) = false := by
      rw [← e.resp_left _ _ hZ]; exact hL1
    have hM : M (D.edgeOf (a, i)) ≠ M (D.edgeOf (a, i + 2)) := (e.2.2.2.1 lb1.1).2 hL1
    have hM' : M' (D.edgeOf (b, j)) ≠ M' (D.edgeOf (b, j + 2)) := (e'.2.2.2.1 lb2.1).2 hL2
    have hM'a : M' (D.edgeOf (a, i)) ≠ M' (D.edgeOf (a, i + 2)) := by
      rcases Refines.fine_of_coarse R2 hZ with x | x <;>
        rcases Refines.fine_of_coarse R2 (lb1.1.symm.trans hZ) with y | y
      · exact absurd (x.trans y.symm) lb1.2
      · rw [e'.resp_right _ _ x, e'.resp_right _ _ y]; exact hM'
      · rw [e'.resp_right _ _ x, e'.resp_right _ _ y]; exact hM'.symm
      · exact absurd (x.trans y.symm) lb1.2
    revert hM hM'a hp1
    cases M (D.edgeOf (a, i)) <;> cases M (D.edgeOf (a, i + 2)) <;>
      cases M' (D.edgeOf (a, i)) <;> cases M' (D.edgeOf (a, i + 2)) <;> simp

/-- **With marks at over darts, the matching of a ladybug face is that of the left pair.**  Let
the crossings `a` and `b` of a planar code form a ladybug configuration in the state `s`, the
crossings being marked at darts of their overcrossing strands, and let labellings `m` of the
circles of the state changed at `a` and `m'` of the circles of the state changed at `b` be
matched around the face.  Then `m` and `m'` agree on circles that the left pair matches. -/
theorem label_eq_of_swapRel_left (h : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    (hl : IsLadybug D s a b) {i j : ZMod 4} (hi : D.isOver (a, i) = true)
    {A11 : Type*} {f11 : D.Edge → A11} {L₀ L₂ : D.Edge → Bool}
    {m : D.Circle (Function.update s a true) → Bool}
    {m' : D.Circle (Function.update s b true) → Bool}
    (hsw : SwapRel (D.circleOf s) (D.circleOf (Function.update s a true))
      (D.circleOf (Function.update s b true)) f11 (D.edgeOf (a, i)) (D.edgeOf (a, i + 2))
      (D.edgeOf (b, j)) (D.edgeOf (b, j + 2)) L₀ (m ∘ D.circleOf (Function.update s a true))
      (m' ∘ D.circleOf (Function.update s b true)) L₂)
    {Z₁ : D.Circle (Function.update s a true)} {Z₂ : D.Circle (Function.update s b true)}
    (hZ : LadybugMatchedLeft D s a b Z₁ Z₂) : m Z₁ = m' Z₂ := by
  obtain ⟨k, hk, rfl, rfl⟩ := hZ
  have hk' : D.isOver (a, k) = D.isOver (a, i) := by
    have hk0 := (LadybugFace.smooth_eq_pred_iff s a k).1 hk
    rw [hl.2.1] at hk0
    rw [hi]
    revert hk0
    cases D.isOver (a, k) <;> simp
  exact swapRel_of_isOver_eq h hl hsw hk'

end BurnsideBridge

/-- A condition on labellings that is inherited along the Khovanov differential is inherited
along the edge relation of the cube of labellings, the crossings being marked at the arcs through
the two darts of their overcrossing strands. -/
theorem closed_over_of_incidence_ne_zero (hD : D.IsPlanar)
    (P : ∀ s : D.State, (D.Circle s → Bool) → Prop)
    (hP : ∀ (s : D.State) (c : D.Crossing) (l : D.Circle s → Bool)
      (l' : D.Circle (Function.update s c true) → Bool), s c = false → P s l →
      incidence D ⟨s, l⟩ ⟨Function.update s c true, l'⟩ ≠ 0 → P (Function.update s c true) l') :
    Closed D.circleOf
      (fun c => D.edgeOf (c, if D.isOver (c, 0) then (0 : ZMod 4) else 1))
      (fun c => D.edgeOf (c, (if D.isOver (c, 0) then (0 : ZMod 4) else 1) + 2)) P :=
  fun s c l l' hs hl he =>
    hP s c l l' hs hl ((BurnsideBridge.incidence_ne_zero_iff_edge hD s c hs _ l l').2 he)

/-- **Existence of the Khovanov functor made with the left pair.**  Let `D` be a planar diagram
code and `P` a condition on the labellings of the circles of the states of `D` that is inherited
along the Khovanov differential.  There is a lax functor on the cube of `D`, strictly unitary
and with values in the Burnside category, together with bijections from its values at the
vertices to the sets of labellings that satisfy `P`, such that the correspondence of an edge has
exactly one element between two labellings if one occurs in the Khovanov differential of the
other and none otherwise, and such that on a ladybug face the two composition bijections
identify pairs whose middle labellings agree on circles matched by the left pair. -/
theorem exists_cubeFunctorLeft_of_isPlanar (hD : D.IsPlanar)
    (P : ∀ s : D.State, (D.Circle s → Bool) → Prop)
    (hP : ∀ (s : D.State) (c : D.Crossing) (l : D.Circle s → Bool)
      (l' : D.Circle (Function.update s c true) → Bool), s c = false → P s l →
      incidence D ⟨s, l⟩ ⟨Function.update s c true, l'⟩ ≠ 0 → P (Function.update s c true) l') :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
        Burnside.FiniteSet.{0})
      (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // P s l}),
      (∀ (s : D.State) (c : D.Crossing), s c = false →
        ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
            ⟨⟨s⟩⟩)
          (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
          Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
            if incidence D ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩ = 0 then 0
            else 1) ∧
      ∀ (s : D.State) (a b : D.Crossing), IsLadybug D s a b →
        ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
          (f₂ : (⟨⟨Function.update s a true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
          (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
          (g₂ : (⟨⟨Function.update s b true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
          (p : (F.map f₁ ≫ F.map f₂).carrier) (q : (F.map g₁ ≫ F.map g₂).carrier),
          (F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q →
          ∀ Z₁ Z₂, LadybugMatchedLeft D s a b Z₁ Z₂ →
            (e _ ((F.map f₁).target p.1.2)).1 Z₁ = (e _ ((F.map g₁).target q.1.2)).1 Z₂ := by
  have h := isLadybugCube_over hD
  have hC := closed_over_of_incidence_ne_zero hD P hP
  have coh := labelQuiver_isCoherent h hC
  refine ⟨cubeFunctor coh (labelQuiver_supp h hC), fun s => Equiv.refl _, ?_, ?_⟩
  · intro s c hc f x y
    refine (card_fibre_cubeFunctor_map_update coh (labelQuiver_supp h hC) hc f x y).trans ?_
    have key : ∀ (x : {l : D.Circle (Function.update s c true) → Bool //
          P (Function.update s c true) l}) (y : {l : D.Circle s → Bool // P s l}),
        Nat.card ((labelQuiver D.circleOf _ _ P h hC).Hom ⟨Function.update s c true, x⟩ ⟨s, y⟩) =
          if incidence D ⟨s, y.1⟩ ⟨Function.update s c true, x.1⟩ = 0 then 0 else 1 := by
      intro x y
      by_cases h0 : incidence D ⟨s, y.1⟩ ⟨Function.update s c true, x.1⟩ = 0
      · rw [if_pos h0]
        exact labelQuiver_card_hom_of_not_edge h hC hc x y
          (fun he => (BurnsideBridge.incidence_ne_zero_iff_edge hD s c hc _ y.1 x.1).2 he h0)
      · rw [if_neg h0]
        exact labelQuiver_card_hom_of_edge h hC hc x y
          ((BurnsideBridge.incidence_ne_zero_iff_edge hD s c hc _ y.1 x.1).1 h0)
    exact key x y
  · intro s a b hl f₁ f₂ g₁ g₂ p q hpq Z₁ Z₂ hZ
    obtain ⟨α, β, hαβ⟩ := swap_of_cubeFunctor_mapComp_eq_update coh (labelQuiver_supp h hC)
      hl.1 hl.2.1 hl.2.2.1 f₁ f₂ g₁ g₂ p q hpq
    have hβ : β.1 = a := labelQuiver_letter_eq h hC hl.2.1 β
    have hα : α.1 = b := labelQuiver_letter_eq h hC
      (by rw [Function.update_of_ne (Ne.symm hl.1)]; exact hl.2.2.1) α
    have S := (labelQuiver_swapRel h hC α β).2
    rw [hα, hβ] at S
    revert S
    rw [hαβ]
    intro S
    exact BurnsideBridge.label_eq_of_swapRel_left hD hl (isOver_over D a) S hZ

section Clauses

variable {P : ∀ s : D.State, (D.Circle s → Bool) → Prop}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
    Burnside.FiniteSet.{0}}
  {e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // P s l}}

/-- **The composition bijections of a Khovanov functor made with the left pair.**  Let `F` be a
lax functor on the cube of a planar code, with bijections `e` to sets of labellings, that
satisfies the clause on edges of a Khovanov functor and the clause on ladybug faces for the
matching of the left pair, and let `a ≠ b` be crossings with the `0`-smoothing in the state `s`.
A composable pair `p` through the state changed at `a` and a composable pair `q` through the
state changed at `b` are sent to the same element by the two composition bijections of `F`
exactly when they have the same source and the same target and, in case the crossings form a
ladybug configuration, their middle labellings agree on the circles matched by the left pair. -/
theorem mapComp_eq_iff_of_clauses_left (hD : D.IsPlanar)
    (hedge : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if incidence D ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩ = 0 then 0
          else 1)
    (hface : ∀ (s : D.State) (a b : D.Crossing), IsLadybug D s a b →
      ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
        (f₂ : (⟨⟨Function.update s a true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
        (g₂ : (⟨⟨Function.update s b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (p : (F.map f₁ ≫ F.map f₂).carrier) (q : (F.map g₁ ≫ F.map g₂).carrier),
        (F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q →
        ∀ Z₁ Z₂, LadybugMatchedLeft D s a b Z₁ Z₂ →
          (e _ ((F.map f₁).target p.1.2)).1 Z₁ = (e _ ((F.map g₁).target q.1.2)).1 Z₂)
    {s : D.State} {a b : D.Crossing} (hab : a ≠ b) (hsa : s a = false) (hsb : s b = false)
    (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
    (f₂ : (⟨⟨Function.update s a true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
    (g₂ : (⟨⟨Function.update s b true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (p : (F.map f₁ ≫ F.map f₂).carrier) (q : (F.map g₁ ≫ F.map g₂).carrier) :
    (F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q ↔
      (F.map f₁).source p.1.2 = (F.map g₁).source q.1.2 ∧
        (F.map f₂).target p.1.1 = (F.map g₂).target q.1.1 ∧
        (IsLadybug D s a b → ∀ Z₁ Z₂, LadybugMatchedLeft D s a b Z₁ Z₂ →
          (e _ ((F.map f₁).target p.1.2)).1 Z₁ = (e _ ((F.map g₁).target q.1.2)).1 Z₂) := by
  have fwd : ∀ q' : (F.map g₁ ≫ F.map g₂).carrier,
      (F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q' →
      (F.map f₁).source p.1.2 = (F.map g₁).source q'.1.2 ∧
        (F.map f₂).target p.1.1 = (F.map g₂).target q'.1.1 ∧
        (IsLadybug D s a b → ∀ Z₁ Z₂, LadybugMatchedLeft D s a b Z₁ Z₂ →
          (e _ ((F.map f₁).target p.1.2)).1 Z₁ = (e _ ((F.map g₁).target q'.1.2)).1 Z₂) := by
    intro q' hq
    have hs := (F.mapComp f₁ f₂).source_comm p
    have hs' := (F.mapComp g₁ g₂).source_comm q'
    have ht := (F.mapComp f₁ f₂).target_comm p
    have ht' := (F.mapComp g₁ g₂).target_comm q'
    rw [hq] at hs ht
    exact ⟨hs.symm.trans hs', ht.symm.trans ht', fun hl => hface s a b hl f₁ f₂ g₁ g₂ p q' hq⟩
  refine ⟨fwd q, ?_⟩
  rintro ⟨h1, h2, h3⟩
  obtain ⟨q', hq'⟩ := (F.mapComp g₁ g₂).toEquiv.surjective ((F.mapComp f₁ f₂).toEquiv p)
  obtain ⟨k1, k2, k3⟩ := fwd q' hq'.symm
  have hba : Function.update s b true a = false := by
    rw [Function.update_of_ne hab]
    exact hsa
  have htop : Function.update (Function.update s a true) b true =
      Function.update (Function.update s b true) a true := Function.update_comm hab true true s
  -- the middle generators of `q` and `q'` are equal
  have hmid : (F.map g₁).target q.1.2 = (F.map g₁).target q'.1.2 := by
    apply (e _).injective
    apply Subtype.ext
    have i1 := incidence_ne_zero_of_edges hedge hsb rfl g₂ q.1.1
    have i1' := incidence_ne_zero_of_edges hedge hsb rfl g₂ q'.1.1
    have i2 := incidence_ne_zero_of_edges hedge hba htop g₁ q.1.2
    have i2' := incidence_ne_zero_of_edges hedge hba htop g₁ q'.1.2
    rw [← q.2] at i1
    rw [← q'.2, ← k2, h2] at i1'
    rw [← k1, h1] at i2'
    refine mid_eq_of_incidence hD hab hsa hsb htop i1 i1' i2 i2' (fun hl => ?_)
    have hi : D.smooth s (a, if D.isOver (a, 0) then (0 : ZMod 4) else 1) =
        (a, (if D.isOver (a, 0) then (0 : ZMod 4) else 1) - 1) := by
      rw [LadybugFace.smooth_eq_pred_iff, isOver_over, hsa]
      exact Bool.noConfusion
    exact ⟨_, (h3 hl _ _ ⟨_, hi, rfl, rfl⟩).symm.trans (k3 hl _ _ ⟨_, hi, rfl, rfl⟩)⟩
  have e2 : q.1.2 = q'.1.2 := eq_of_edges hedge hba htop g₁ (h1.symm.trans k1) hmid
  have e1 : q.1.1 = q'.1.1 := by
    refine eq_of_edges hedge hsb rfl g₂ ?_ (h2.symm.trans k2)
    rw [← q.2, ← q'.2]
    exact hmid
  have hqq : q = q' := Subtype.ext (Prod.ext e1 e2)
  rw [hqq]
  exact hq'.symm

end Clauses

end KhovanovB
