/-
Existence of the Khovanov functor of a planar diagram code, in unfolded form.
-/
import Canon.Lemmas.Khovanov.BurnsideBridge
import Canon.Lemmas.Khovanov.LadybugPlanar
import Canon.Lemmas.CubeChains.LabelQuiver
import Canon.Lemmas.CubeChains.Functor
import Canon.Lemmas.Homology.EulerPoincare

/-!
# Existence of the Khovanov functor

For a planar diagram code `D` and a condition `P` on the labellings of the circles of the states
of `D` that is inherited along the Khovanov differential, the quiver of labellings
(`CubeChains.labelQuiver`) is a coherent swap quiver, and the functor on the cube that it
determines (`CubeChains.cubeFunctor`) has the Khovanov generators that satisfy `P` over the
vertices, the Khovanov differential along the edges and the ladybug matching on the ladybug
faces.

* `KhovanovB.closed_of_incidence_ne_zero`: the condition is inherited along the edge relation.
* `KhovanovB.exists_cubeFunctor_of_isPlanar`: the existence of the functor, with its three
  properties stated without further definitions.

The second part of the file draws consequences of these properties for an arbitrary lax functor
`F` on the cube with bijections `e` from its values at the vertices to sets of labellings; the
properties are spelled out as hypotheses.

* `KhovanovB.card_fibre_eq_natAbs_incidence`: the correspondence of an edge has as many elements
  between two generators as the absolute value of the entry of the Khovanov differential.
* `KhovanovB.mapComp_eq_iff_of_clauses`: the composition bijections on every two-dimensional
  face are determined: two composable pairs around a face are identified exactly when they have
  the same ends and, on a ladybug face, middle labellings that agree on matched circles.
* `KhovanovB.comp_eq_of_not_isLadybug`: on a face that is not a ladybug face a composable pair
  is determined by its ends.
* `KhovanovB.card_sigma_obj_eq_finrank_bracketPiece`: the values at the vertices with a given
  number of coordinates `1`, in quantum grading `j`, count the dimension of the Khovanov chain
  group of that bigrading.

The last part compares two such functors: the properties determine the data from which a
functor on the cube is recovered up to natural isomorphism (Lawson, Lipshitz and Sarkar,
Lemma 4.5).

* `KhovanovB.exists_edge_equiv_of_edges`: the correspondences of the two functors on an edge are
  isomorphic, compatibly with the bijections to the sets of labellings.
* `KhovanovB.mapComp_eq_iff_mapComp_eq`: the composition bijections of the two functors on a
  two-dimensional face identify the same composable pairs.
-/

open CategoryTheory

namespace KhovanovB

open Diagram CubeChains

variable {D : PD}

/-- A condition on labellings that is inherited along the Khovanov differential is inherited
along the edge relation of the cube of labellings, the crossings being marked at the arcs through
the two darts of their undercrossing strands. -/
theorem closed_of_incidence_ne_zero (hD : D.IsPlanar)
    (P : ∀ s : D.State, (D.Circle s → Bool) → Prop)
    (hP : ∀ (s : D.State) (c : D.Crossing) (l : D.Circle s → Bool)
      (l' : D.Circle (Function.update s c true) → Bool), s c = false → P s l →
      incidence D ⟨s, l⟩ ⟨Function.update s c true, l'⟩ ≠ 0 → P (Function.update s c true) l') :
    Closed D.circleOf
      (fun c => D.edgeOf (c, if D.isOver (c, 0) then (1 : ZMod 4) else 0))
      (fun c => D.edgeOf (c, (if D.isOver (c, 0) then (1 : ZMod 4) else 0) + 2)) P :=
  fun s c l l' hs hl he =>
    hP s c l l' hs hl ((BurnsideBridge.incidence_ne_zero_iff_edge hD s c hs _ l l').2 he)

/-- **Existence of the Khovanov functor.**  Let `D` be a planar diagram code and `P` a condition
on the labellings of the circles of the states of `D` that is inherited along the Khovanov
differential.  There is a lax functor on the cube of `D`, strictly unitary and with values in
the Burnside category, together with bijections from its values at the vertices to the sets of
labellings that satisfy `P`, such that the correspondence of an edge has exactly one element
between two labellings if one occurs in the Khovanov differential of the other and none
otherwise, and such that on a ladybug face the two composition bijections identify pairs whose
middle labellings agree on circles matched by the ladybug matching. -/
theorem exists_cubeFunctor_of_isPlanar (hD : D.IsPlanar)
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
          ∀ Z₁ Z₂, LadybugMatched D s a b Z₁ Z₂ →
            (e _ ((F.map f₁).target p.1.2)).1 Z₁ = (e _ ((F.map g₁).target q.1.2)).1 Z₂ := by
  have h := isLadybugCube hD
  have hC := closed_of_incidence_ne_zero hD P hP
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
    exact BurnsideBridge.label_eq_of_swapRel hD hl (D.isOver_under a) S hZ

/-! ### Consequences of the clauses of a Khovanov functor -/

/-- An entry of the Khovanov differential along an edge of the cube is `0`, `1` or `-1`: its
absolute value is `1` when it is not zero. -/
theorem natAbs_incidence_update (s : D.State) (c : D.Crossing) (hs : s c = false)
    (l : D.Circle s → Bool) (l' : D.Circle (Function.update s c true) → Bool) :
    (incidence D ⟨s, l⟩ ⟨Function.update s c true, l'⟩).natAbs =
      if incidence D ⟨s, l⟩ ⟨Function.update s c true, l'⟩ = 0 then 0 else 1 := by
  have hm : ∀ a b c : Bool, mulCoeff a b c = 0 ∨ mulCoeff a b c = 1 := by decide
  have hd : ∀ a b c : Bool, comulCoeff a b c = 0 ∨ comulCoeff a b c = 1 := by decide
  have key : edgeIncidence mulCoeff comulCoeff D c ⟨s, l⟩ ⟨Function.update s c true, l'⟩ = 0 ∨
      edgeIncidence mulCoeff comulCoeff D c ⟨s, l⟩ ⟨Function.update s c true, l'⟩ = 1 := by
    unfold edgeIncidence
    split_ifs
    · exact hm _ _ _
    · exact hd _ _ _
    · exact Or.inl rfl
    · exact Or.inl rfl
  rw [BurnsideBridge.incidence_update s c hs]
  rcases key with h | h
  · rw [h, mul_zero, if_pos rfl]
    rfl
  · rw [h, mul_one, if_neg (BurnsideBridge.edgeSign_ne_zero s c)]
    unfold edgeSign
    rw [Int.natAbs_pow]
    simp

/-- **Two labellings in the middle of a path around a face.**  Let `a ≠ b` be crossings of a
planar code with the `0`-smoothing in the state `s`, and let `m` and `m'` be two labellings of
the state changed at `b` that both occur in the Khovanov differential of one labelling of `s`
and have one labelling of the state changed at `a` and `b` in their differentials.  If the
crossings do not form a ladybug configuration, or if `m` and `m'` agree on the circle through
one of the darts at `a`, then `m = m'`. -/
theorem mid_eq_of_incidence (hD : D.IsPlanar) {s t : D.State} {a b : D.Crossing} (hab : a ≠ b)
    (hsa : s a = false) (hsb : s b = false)
    (ht : t = Function.update (Function.update s b true) a true)
    {lz : D.Circle s → Bool} {m m' : D.Circle (Function.update s b true) → Bool}
    {lx : D.Circle t → Bool}
    (h1 : incidence D ⟨s, lz⟩ ⟨Function.update s b true, m⟩ ≠ 0)
    (h1' : incidence D ⟨s, lz⟩ ⟨Function.update s b true, m'⟩ ≠ 0)
    (h2 : incidence D ⟨Function.update s b true, m⟩ ⟨t, lx⟩ ≠ 0)
    (h2' : incidence D ⟨Function.update s b true, m'⟩ ⟨t, lx⟩ ≠ 0)
    (hm : IsLadybug D s a b → ∃ k : ZMod 4, m (D.dartCircle (Function.update s b true) (a, k)) =
      m' (D.dartCircle (Function.update s b true) (a, k))) :
    m = m' := by
  subst ht
  have hba : Function.update s b true a = false := by
    rw [Function.update_of_ne hab]
    exact hsa
  by_contra hne
  have hne' : m ∘ D.circleOf (Function.update s b true) ≠
      m' ∘ D.circleOf (Function.update s b true) := by
    intro h
    apply hne
    funext Z
    obtain ⟨w, rfl⟩ := D.circleOf_surjective (Function.update s b true) Z
    exact congrFun h w
  obtain ⟨-, -, hdiff, -, lb⟩ := two_mid (hD.mergeOrSplit_dart s b hsb 0)
    (hD.mergeOrSplit_dart (Function.update s b true) a hba 0)
    ((BurnsideBridge.incidence_ne_zero_iff_edge hD s b hsb 0 lz m).1 h1)
    ((BurnsideBridge.incidence_ne_zero_iff_edge hD s b hsb 0 lz m').1 h1')
    ((BurnsideBridge.incidence_ne_zero_iff_edge hD _ a hba 0 m lx).1 h2)
    ((BurnsideBridge.incidence_ne_zero_iff_edge hD _ a hba 0 m' lx).1 h2') hne'
  have hl' : IsLadybug D s b a := (ladybug_circleOf_iff hD hab hsa hsb 0).1 lb
  have hl : IsLadybug D s a b :=
    ⟨hab, hsa, hsb, fun i j => (hl'.2.2.2.1 j i).symm,
      LadybugFace.ne_swap hD hl'.1 hl'.2.1 hl'.2.2.1 hl'.2.2.2.1 hl'.2.2.2.2⟩
  obtain ⟨k, hk⟩ := hm hl
  exact (hdiff (D.edgeOf (a, k))).2 (hl.2.2.2.1 k 0) hk

section Clauses

variable {P : ∀ s : D.State, (D.Circle s → Bool) → Prop}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
    Burnside.FiniteSet.{0}}
  {e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // P s l}}

/-- The clause on edges of a Khovanov functor, for an edge of the cube whose upper vertex is
only known to be equal to the lower vertex with one crossing changed. -/
theorem card_fibre_of_edges
    (hedge : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if incidence D ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩ = 0 then 0
          else 1)
    {u v : D.State} {c : D.Crossing} (hc : v c = false) (hu : u = Function.update v c true)
    (f : (⟨⟨u⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨v⟩⟩)
    (x : (F.obj ⟨⟨u⟩⟩).carrier) (y : (F.obj ⟨⟨v⟩⟩).carrier) :
    Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
      if incidence D ⟨v, (e v y).1⟩ ⟨u, (e u x).1⟩ = 0 then 0 else 1 := by
  subst hu
  exact hedge v c hc f x y

/-- An element of the correspondence of an edge witnesses a nonzero entry of the Khovanov
differential between the generators of its target and of its source. -/
theorem incidence_ne_zero_of_edges
    (hedge : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if incidence D ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩ = 0 then 0
          else 1)
    {u v : D.State} {c : D.Crossing} (hc : v c = false) (hu : u = Function.update v c true)
    (f : (⟨⟨u⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨v⟩⟩)
    (t : (F.map f).carrier) :
    incidence D ⟨v, (e v ((F.map f).target t)).1⟩ ⟨u, (e u ((F.map f).source t)).1⟩ ≠ 0 := by
  intro h0
  have hcard := card_fibre_of_edges hedge hc hu f ((F.map f).source t) ((F.map f).target t)
  rw [if_pos h0] at hcard
  have := (F.map f).finite
  rcases Nat.card_eq_zero.1 hcard with h | h
  · exact h.false ⟨t, rfl, rfl⟩
  · exact h.false

/-- Two elements of the correspondence of an edge with the same source and the same target are
equal. -/
theorem eq_of_edges
    (hedge : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if incidence D ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩ = 0 then 0
          else 1)
    {u v : D.State} {c : D.Crossing} (hc : v c = false) (hu : u = Function.update v c true)
    (f : (⟨⟨u⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨v⟩⟩)
    {t t' : (F.map f).carrier} (hs : (F.map f).source t = (F.map f).source t')
    (ht : (F.map f).target t = (F.map f).target t') : t = t' := by
  have hcard := card_fibre_of_edges hedge hc hu f ((F.map f).source t) ((F.map f).target t)
  have := (F.map f).finite
  have hle : Nat.card {r : (F.map f).carrier // (F.map f).source r = (F.map f).source t ∧
      (F.map f).target r = (F.map f).target t} ≤ 1 := by
    rw [hcard]
    split_ifs <;> omega
  have hsub := (Finite.card_le_one_iff_subsingleton).1 hle
  have key := @Subsingleton.elim _ hsub
    (⟨t, rfl, rfl⟩ : {r : (F.map f).carrier // (F.map f).source r = (F.map f).source t ∧
      (F.map f).target r = (F.map f).target t}) ⟨t', hs.symm, ht.symm⟩
  exact congrArg Subtype.val key

/-- **The composition bijections of a Khovanov functor on the two-dimensional faces.**  Let
`F` be a lax functor on the cube of a planar code, with bijections `e` to sets of labellings,
that satisfies the clauses on edges and on ladybug faces of a Khovanov functor, and let `a ≠ b`
be crossings with the `0`-smoothing in the state `s`.  A composable pair `p` through the state
changed at `a` and a composable pair `q` through the state changed at `b` are sent to the same
element by the two composition bijections of `F` exactly when they have the same source and
the same target and, in case the crossings form a ladybug configuration, their middle
labellings agree on the circles matched by the ladybug matching. -/
theorem mapComp_eq_iff_of_clauses (hD : D.IsPlanar)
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
        ∀ Z₁ Z₂, LadybugMatched D s a b Z₁ Z₂ →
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
        (IsLadybug D s a b → ∀ Z₁ Z₂, LadybugMatched D s a b Z₁ Z₂ →
          (e _ ((F.map f₁).target p.1.2)).1 Z₁ = (e _ ((F.map g₁).target q.1.2)).1 Z₂) := by
  have fwd : ∀ q' : (F.map g₁ ≫ F.map g₂).carrier,
      (F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q' →
      (F.map f₁).source p.1.2 = (F.map g₁).source q'.1.2 ∧
        (F.map f₂).target p.1.1 = (F.map g₂).target q'.1.1 ∧
        (IsLadybug D s a b → ∀ Z₁ Z₂, LadybugMatched D s a b Z₁ Z₂ →
          (e _ ((F.map f₁).target p.1.2)).1 Z₁ = (e _ ((F.map g₁).target q'.1.2)).1 Z₂) := by
    intro q' h
    have hs := (F.mapComp f₁ f₂).source_comm p
    have hs' := (F.mapComp g₁ g₂).source_comm q'
    have ht := (F.mapComp f₁ f₂).target_comm p
    have ht' := (F.mapComp g₁ g₂).target_comm q'
    rw [h] at hs ht
    exact ⟨hs.symm.trans hs', ht.symm.trans ht', fun hl => hface s a b hl f₁ f₂ g₁ g₂ p q' h⟩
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
    have hi : D.smooth s (a, if D.isOver (a, 0) then (1 : ZMod 4) else 0) =
        (a, (if D.isOver (a, 0) then (1 : ZMod 4) else 0) + 1) :=
      (LadybugFace.smooth_eq_succ_iff s a _).2 ((D.isOver_under a).trans hsa.symm)
    exact ⟨_, (h3 hl _ _ ⟨_, hi, rfl, rfl⟩).symm.trans (k3 hl _ _ ⟨_, hi, rfl, rfl⟩)⟩
  have e2 : q.1.2 = q'.1.2 := eq_of_edges hedge hba htop g₁ (h1.symm.trans k1) hmid
  have e1 : q.1.1 = q'.1.1 := by
    refine eq_of_edges hedge hsb rfl g₂ ?_ (h2.symm.trans k2)
    rw [← q.2, ← q'.2]
    exact hmid
  have hqq : q = q' := Subtype.ext (Prod.ext e1 e2)
  rw [hqq]
  exact hq'.symm

/-- **Decategorification on the edges.**  For a lax functor `F` with bijections `e` to sets of
labellings that satisfies the clause on edges of a Khovanov functor, the number of elements of
the correspondence of an edge from `x` to `y` is the absolute value of the entry of the Khovanov
differential between the generators of `y` and of `x`. -/
theorem card_fibre_eq_natAbs_incidence
    (hedge : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if incidence D ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩ = 0 then 0
          else 1)
    {s : D.State} {c : D.Crossing} (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
      ⟨⟨s⟩⟩)
    (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier) :
    Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
      (incidence D ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩).natAbs :=
  (hedge s c hc f x y).trans (natAbs_incidence_update s c hc _ _).symm

/-- **Faces that are not ladybug faces.**  For a lax functor `F` on the cube of a planar code
with bijections `e` to sets of labellings that satisfies the clause on edges of a Khovanov
functor, and crossings `a ≠ b` with the `0`-smoothing in `s` that do not form a ladybug
configuration, a composable pair through the state changed at `a` is determined by its source
and its target. -/
theorem comp_eq_of_not_isLadybug (hD : D.IsPlanar)
    (hedge : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if incidence D ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩ = 0 then 0
          else 1)
    {s : D.State} {a b : D.Crossing} (hab : a ≠ b) (hsa : s a = false) (hsb : s b = false)
    (hnl : ¬ IsLadybug D s a b)
    (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
    (f₂ : (⟨⟨Function.update s a true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    {p p' : (F.map f₁ ≫ F.map f₂).carrier}
    (hs : (F.map f₁).source p.1.2 = (F.map f₁).source p'.1.2)
    (ht : (F.map f₂).target p.1.1 = (F.map f₂).target p'.1.1) : p = p' := by
  have hab' : Function.update s a true b = false := by
    rw [Function.update_of_ne (Ne.symm hab)]
    exact hsb
  have hnl' : ¬ IsLadybug D s b a := fun hl' => hnl
    ⟨hab, hsa, hsb, fun i j => (hl'.2.2.2.1 j i).symm,
      LadybugFace.ne_swap hD hl'.1 hl'.2.1 hl'.2.2.1 hl'.2.2.2.1 hl'.2.2.2.2⟩
  have hmid : (F.map f₁).target p.1.2 = (F.map f₁).target p'.1.2 := by
    apply (e _).injective
    apply Subtype.ext
    have i1 := incidence_ne_zero_of_edges hedge hsa rfl f₂ p.1.1
    have i1' := incidence_ne_zero_of_edges hedge hsa rfl f₂ p'.1.1
    have i2 := incidence_ne_zero_of_edges hedge hab' rfl f₁ p.1.2
    have i2' := incidence_ne_zero_of_edges hedge hab' rfl f₁ p'.1.2
    rw [← p.2] at i1
    rw [← p'.2, ← ht] at i1'
    rw [← hs] at i2'
    exact mid_eq_of_incidence hD (Ne.symm hab) hsb hsa rfl i1 i1' i2 i2'
      (fun hl => absurd hl hnl')
  have e2 : p.1.2 = p'.1.2 := eq_of_edges hedge hab' rfl f₁ hs hmid
  have e1 : p.1.1 = p'.1.1 := by
    refine eq_of_edges hedge hsa rfl f₂ ?_ ht
    rw [← p.2, ← p'.2]
    exact hmid
  exact Subtype.ext (Prod.ext e1 e2)

end Clauses

/-! ### The vertices and the Khovanov chain groups -/

/-- **Vertices of a Khovanov functor and Khovanov chain groups.**  Let `F` be a functor on the
cube of an oriented diagram code whose values at the vertices are in bijection with the
labellings of quantum grading `j`.  Over a field, the values of `F` at the vertices with `h`
coordinates equal to `1` have together as many elements as the dimension of the space of
Khovanov chains of height `h` and of degree `j - n₊ + 2 n₋`, for `n₊` positive and `n₋` negative
crossings: the chain group whose homology is the Khovanov homology in quantum grading `j` and
homological grading `h - n₋`. -/
theorem card_sigma_obj_eq_finrank_bracketPiece (K : Type*) [Field K] {o : D.Orientation}
    {j : ℤ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
      {l : D.Circle s → Bool //
        (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ)})
    (h : ℤ) :
    Nat.card (Σ s : {s : D.State // ((Finset.univ.filter fun c => s c = true).card : ℤ) = h},
        (F.obj ⟨⟨s.1⟩⟩).carrier) =
      Module.finrank K (bracketPiece K D h
        (j - (Finset.univ.filter fun c => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card)) := by
  rw [EulerPoincare.finrank_of_mem_iff_supported (bracketPiece K D h _)
    (fun x => x.height = h ∧ x.qDegree = j - (Finset.univ.filter fun c => D.sign o c = 1).card +
      2 * (Finset.univ.filter fun c => D.sign o c = -1).card) fun _ => Iff.rfl]
  have eqv : (Σ s : {s : D.State // ((Finset.univ.filter fun c => s c = true).card : ℤ) = h},
      {l : D.Circle s.1 → Bool //
        (EnhancedState.mk s.1 l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ)}) ≃
      {x : EnhancedState D // x.height = h ∧
        x.qDegree = j - (Finset.univ.filter fun c => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card} :=
    { toFun := fun p => ⟨⟨p.1.1, p.2.1⟩, p.1.2, by
        have hp := Set.mem_singleton_iff.1 p.2.2
        linarith⟩
      invFun := fun x => ⟨⟨x.1.state, x.2.1⟩, ⟨x.1.label, by
        have hx := x.2.2
        rw [Set.mem_singleton_iff]
        linarith⟩⟩
      left_inv := fun p => rfl
      right_inv := fun x => rfl }
  exact Nat.card_congr ((Equiv.sigmaCongrRight fun s :
    {s : D.State // ((Finset.univ.filter fun c => s c = true).card : ℤ) = h} => e s.1).trans eqv)

/-! ### Two functors with the clauses of a Khovanov functor -/

section Unique

variable {P : ∀ s : D.State, (D.Circle s → Bool) → Prop}
  {F F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
    Burnside.FiniteSet.{0}}
  {e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // P s l}}
  {e' : ∀ s : D.State, (F'.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // P s l}}

/-- Two lax functors with the clause on edges of a Khovanov functor have the same elements on
every edge: an element of the correspondence of one functor has a counterpart for the other
functor whose source and target carry the same generators. -/
theorem exists_edge_of_edges
    (hedge : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if incidence D ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩ = 0 then 0
          else 1)
    (hedge' : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F'.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F'.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F'.map f).carrier // (F'.map f).source t = x ∧ (F'.map f).target t = y} =
          if incidence D ⟨s, (e' s y).1⟩ ⟨Function.update s c true, (e' _ x).1⟩ = 0 then 0
          else 1)
    {s : D.State} {c : D.Crossing} (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
      ⟨⟨s⟩⟩)
    (t : (F.map f).carrier) :
    ∃ t' : (F'.map f).carrier, e' _ ((F'.map f).source t') = e _ ((F.map f).source t) ∧
      e' _ ((F'.map f).target t') = e _ ((F.map f).target t) := by
  have h0 := incidence_ne_zero_of_edges hedge hc rfl f t
  have hcard := hedge' s c hc f ((e' _).symm (e _ ((F.map f).source t)))
    ((e' _).symm (e _ ((F.map f).target t)))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, if_neg h0] at hcard
  have hne : Nonempty {t' : (F'.map f).carrier //
      (F'.map f).source t' = (e' _).symm (e _ ((F.map f).source t)) ∧
        (F'.map f).target t' = (e' _).symm (e _ ((F.map f).target t))} := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [Nat.card_of_isEmpty] at hcard
    exact absurd hcard (by decide)
  obtain ⟨t', h1, h2⟩ := hne
  exact ⟨t', by rw [h1, Equiv.apply_symm_apply], by rw [h2, Equiv.apply_symm_apply]⟩

/-- **The edges of a Khovanov functor are determined.**  Two lax functors with bijections to the
same sets of labellings that satisfy the clause on edges of a Khovanov functor have isomorphic
correspondences on every edge of the cube: there is a bijection between them under which
sources and targets carry the same generators. -/
theorem exists_edge_equiv_of_edges
    (hedge : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if incidence D ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩ = 0 then 0
          else 1)
    (hedge' : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F'.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F'.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F'.map f).carrier // (F'.map f).source t = x ∧ (F'.map f).target t = y} =
          if incidence D ⟨s, (e' s y).1⟩ ⟨Function.update s c true, (e' _ x).1⟩ = 0 then 0
          else 1)
    {s : D.State} {c : D.Crossing} (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
      ⟨⟨s⟩⟩) :
    ∃ ψ : (F.map f).carrier ≃ (F'.map f).carrier, ∀ t : (F.map f).carrier,
      e' _ ((F'.map f).source (ψ t)) = e _ ((F.map f).source t) ∧
        e' _ ((F'.map f).target (ψ t)) = e _ ((F.map f).target t) := by
  choose ψ hψ using exists_edge_of_edges hedge hedge' hc f
  refine ⟨Equiv.ofBijective ψ ⟨fun t₁ t₂ h => ?_, fun t' => ?_⟩, hψ⟩
  · refine eq_of_edges hedge hc rfl f ((e _).injective ?_) ((e _).injective ?_)
    · rw [← (hψ t₁).1, ← (hψ t₂).1, h]
    · rw [← (hψ t₁).2, ← (hψ t₂).2, h]
  · obtain ⟨t, h1, h2⟩ := exists_edge_of_edges hedge' hedge hc f t'
    refine ⟨t, eq_of_edges hedge' hc rfl f ((e' _).injective ?_) ((e' _).injective ?_)⟩
    · rw [(hψ t).1, h1]
    · rw [(hψ t).2, h2]

/-- **The two-dimensional faces of a Khovanov functor are determined.**  Let two lax functors on
the cube of a planar code, with bijections to the same sets of labellings, satisfy the clauses
on edges and on ladybug faces of a Khovanov functor.  If composable pairs `p`, `q` around a
face for the first functor and `p'`, `q'` for the second carry the same generators at their
sources, middles and targets, then `p` and `q` are identified by the composition bijections of
the first functor exactly when `p'` and `q'` are identified by those of the second. -/
theorem mapComp_eq_iff_mapComp_eq (hD : D.IsPlanar)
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
        ∀ Z₁ Z₂, LadybugMatched D s a b Z₁ Z₂ →
          (e _ ((F.map f₁).target p.1.2)).1 Z₁ = (e _ ((F.map g₁).target q.1.2)).1 Z₂)
    (hedge' : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F'.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F'.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F'.map f).carrier // (F'.map f).source t = x ∧ (F'.map f).target t = y} =
          if incidence D ⟨s, (e' s y).1⟩ ⟨Function.update s c true, (e' _ x).1⟩ = 0 then 0
          else 1)
    (hface' : ∀ (s : D.State) (a b : D.Crossing), IsLadybug D s a b →
      ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
        (f₂ : (⟨⟨Function.update s a true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
        (g₂ : (⟨⟨Function.update s b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (p : (F'.map f₁ ≫ F'.map f₂).carrier) (q : (F'.map g₁ ≫ F'.map g₂).carrier),
        (F'.mapComp f₁ f₂).toEquiv p = (F'.mapComp g₁ g₂).toEquiv q →
        ∀ Z₁ Z₂, LadybugMatched D s a b Z₁ Z₂ →
          (e' _ ((F'.map f₁).target p.1.2)).1 Z₁ = (e' _ ((F'.map g₁).target q.1.2)).1 Z₂)
    {s : D.State} {a b : D.Crossing} (hab : a ≠ b) (hsa : s a = false) (hsb : s b = false)
    (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
    (f₂ : (⟨⟨Function.update s a true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
    (g₂ : (⟨⟨Function.update s b true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    {p : (F.map f₁ ≫ F.map f₂).carrier} {q : (F.map g₁ ≫ F.map g₂).carrier}
    {p' : (F'.map f₁ ≫ F'.map f₂).carrier} {q' : (F'.map g₁ ≫ F'.map g₂).carrier}
    (hp : e' _ ((F'.map f₁).source p'.1.2) = e _ ((F.map f₁).source p.1.2) ∧
      e' _ ((F'.map f₁).target p'.1.2) = e _ ((F.map f₁).target p.1.2) ∧
      e' _ ((F'.map f₂).target p'.1.1) = e _ ((F.map f₂).target p.1.1))
    (hq : e' _ ((F'.map g₁).source q'.1.2) = e _ ((F.map g₁).source q.1.2) ∧
      e' _ ((F'.map g₁).target q'.1.2) = e _ ((F.map g₁).target q.1.2) ∧
      e' _ ((F'.map g₂).target q'.1.1) = e _ ((F.map g₂).target q.1.1)) :
    (F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q ↔
      (F'.mapComp f₁ f₂).toEquiv p' = (F'.mapComp g₁ g₂).toEquiv q' := by
  rw [mapComp_eq_iff_of_clauses hD hedge hface hab hsa hsb,
    mapComp_eq_iff_of_clauses hD hedge' hface' hab hsa hsb,
    ← (e _).apply_eq_iff_eq (x := (F.map f₁).source p.1.2),
    ← (e _).apply_eq_iff_eq (x := (F.map f₂).target p.1.1),
    ← (e' _).apply_eq_iff_eq (x := (F'.map f₁).source p'.1.2),
    ← (e' _).apply_eq_iff_eq (x := (F'.map f₂).target p'.1.1),
    hp.1, hp.2.1, hp.2.2, hq.1, hq.2.1, hq.2.2]

end Unique

end KhovanovB
