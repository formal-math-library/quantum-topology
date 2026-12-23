/-
The cochains of a Khovanov functor to the Burnside category and the Khovanov complex.
-/
import Canon.Khovanov.BurnsideFunctor
import Canon.Khovanov.Homology
import Canon.Lemmas.Burnside.CubeCochain
import Canon.Lemmas.Khovanov.CubeGauge
import Canon.Lemmas.Khovanov.DegreeVanishing
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.LadybugBetween

/-!
# The cochains of a Khovanov functor are the Khovanov complex

A Khovanov functor `F` of an oriented diagram in the quantum grading `j` is a lax functor from
the cube of the crossings to the Burnside category.  Its cochains
(`Burnside.CubeCochain.Cochain`) are the functions on the sets of `F` over the vertices of the
cube, and the sets of `F` are in bijection with the Khovanov generators of one degree of the
bracket.  So the cochains of degree `m` are the chains of the bracket of height `m` and that
degree.  Under this identification the pull-back along the correspondence of an edge, with the
standard sign of the edge, is the part of the Khovanov differential along this edge, because
the correspondence has one element between two generators when the differential has a nonzero
entry there and none otherwise.  Any other signs of the edges that square to one and
anticommute around the faces differ from the standard signs by a gauge.  Hence the cohomology
of the cochains, for any such signs, is the homology of the bracket.

## Main definitions

* `KhovanovB.BurnsideCochain.toChain`, `KhovanovB.BurnsideCochain.ofChain`: the chain of a
  cochain and the cochain of a chain.

## Main results

* `KhovanovB.BurnsideCochain.differential_toChain`: the differential of the cochains with the
  standard signs is the Khovanov differential.
* `KhovanovB.BurnsideCochain.nonempty_linearEquiv_bracketHomology`: the cohomology of the
  cochains is the homology of the bracket.
-/

namespace KhovanovB

namespace BurnsideCochain

open CategoryTheory Diagram Burnside

universe u

/-- A sum over a subtype as a sum over the whole type. -/
theorem sum_subtype_eq_sum_dite {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    {M : Type*} [AddCommMonoid M] (G : {a // P a} → M) :
    ∑ a : {a // P a}, G a = ∑ a, if h : P a then G ⟨a, h⟩ else 0 := by
  rw [← Finset.sum_subset (Finset.filter_subset P Finset.univ) fun a _ ha =>
    dif_neg (by simpa using ha)]
  rw [Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun a => by simp)
    (fun a => if h : P a then G ⟨a, h⟩ else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dif_pos x.2]

variable (R : Type u) [CommRing R] {D : PD} {q : ℤ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
  (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
    {l : D.Circle s → Bool // (EnhancedState.mk s l).qDegree = q})

/-- The chain of the Khovanov bracket of a cochain of the Khovanov functor, for bijections `e`
of the sets of the functor with the generators of degree `q`: its value at the generator `x`
is the value of the cochain at the element that corresponds to `x`, and zero if the height of
`x` is not `m` or its degree is not `q`. -/
def toChain (m : ℕ) : CubeCochain.Cochain F R m →ₗ[R] (EnhancedState D → R) where
  toFun g x :=
    if h : (Cube.mk x.state).weight = m ∧ x.qDegree = q then
      g ⟨⟨x.state⟩, h.1⟩ ((e x.state).symm ⟨x.label, h.2⟩)
    else 0
  map_add' g g' := by
    funext x
    by_cases h : (Cube.mk x.state).weight = m ∧ x.qDegree = q
    · simp only [dif_pos h, Pi.add_apply]
    · simp only [dif_neg h, Pi.add_apply, add_zero]
  map_smul' r g := by
    funext x
    by_cases h : (Cube.mk x.state).weight = m ∧ x.qDegree = q
    · simp only [dif_pos h, Pi.smul_apply, RingHom.id_apply]
    · simp only [dif_neg h, Pi.smul_apply, smul_zero]

/-- The value of the chain of a cochain at a generator `x`: the value of the cochain at the element
that corresponds to `x` if `x` has height `m` and degree `q`, and zero if not. -/
theorem toChain_apply (m : ℕ) (g : CubeCochain.Cochain F R m) (x : EnhancedState D) :
    toChain R e m g x =
      if h : (Cube.mk x.state).weight = m ∧ x.qDegree = q then
        g ⟨⟨x.state⟩, h.1⟩ ((e x.state).symm ⟨x.label, h.2⟩)
      else 0 :=
  rfl

/-- The cochain of the Khovanov functor of a chain of the Khovanov bracket: its value at an
element is the value of the chain at the generator that corresponds to the element. -/
def ofChain (m : ℕ) : (EnhancedState D → R) →ₗ[R] CubeCochain.Cochain F R m where
  toFun f v a := f ⟨v.1.vertex, (e v.1.vertex a).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of the cochain of a chain at an element: the value of the chain at the generator that
corresponds to the element. -/
theorem ofChain_apply (m : ℕ) (f : EnhancedState D → R)
    (v : {v : Cube D.numCrossings // v.weight = m}) (a : (F.obj ⟨v.1⟩).carrier) :
    ofChain R e m f v a = f ⟨v.1.vertex, (e v.1.vertex a).1⟩ :=
  rfl

/-- The cochain of the chain of a cochain is that cochain. -/
theorem ofChain_toChain (m : ℕ) (g : CubeCochain.Cochain F R m) :
    ofChain R e m (toChain R e m g) = g := by
  funext v a
  rw [ofChain_apply, toChain_apply, dif_pos ⟨v.2, (e v.1.vertex a).2⟩]
  have h : (⟨(e v.1.vertex a).1, (e v.1.vertex a).2⟩ :
      {l : D.Circle v.1.vertex → Bool // (EnhancedState.mk v.1.vertex l).qDegree = q}) =
      e v.1.vertex a := rfl
  rw [h, Equiv.symm_apply_apply]

/-- The chain of a cochain lies in the piece of height `m` and degree `q` of the Khovanov
bracket. -/
theorem toChain_mem (m : ℕ) (g : CubeCochain.Cochain F R m) :
    toChain R e m g ∈ bracketPiece R D m q := by
  intro x hx
  rw [toChain_apply] at hx
  by_cases h : (Cube.mk x.state).weight = m ∧ x.qDegree = q
  · exact ⟨congrArg Nat.cast h.1, h.2⟩
  · rw [dif_neg h] at hx
    exact absurd rfl hx

/-- A chain in the piece of height `m` and degree `q` of the Khovanov bracket is the chain of its
cochain. -/
theorem toChain_ofChain (m : ℕ) {f : EnhancedState D → R} (hf : f ∈ bracketPiece R D m q) :
    toChain R e m (ofChain R e m f) = f := by
  funext x
  rw [toChain_apply]
  by_cases h : (Cube.mk x.state).weight = m ∧ x.qDegree = q
  · rw [dif_pos h, ofChain_apply]
    simp only [Equiv.apply_symm_apply]
  · rw [dif_neg h]
    by_contra hx
    have h2 := hf x (Ne.symm hx)
    exact h ⟨Nat.cast_injective h2.1, h2.2⟩

/-- The map from the cochains of the Khovanov functor to the chains of the bracket is injective. -/
theorem toChain_injective (m : ℕ) : Function.Injective (toChain R (F := F) e m) :=
  Function.LeftInverse.injective (ofChain_toChain R e m)

omit q in
/-- The bracket has no chains of height `-1`. -/
theorem bracketPiece_neg_one (D : PD) (j : ℤ) : bracketPiece R D (-1) j = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  funext x
  by_contra hx
  have h1 := (hf x hx).1
  have h2 := x.height_nonneg
  omega

omit q in
/-- **The Khovanov differential along the edges of the cube.**  The value of the differential
of a chain at a generator `X` is the sum, over the crossings `c` with the `1`-smoothing in `X`,
of the contributions of the generators over the state of `X` with `c` changed to the
`0`-smoothing. -/
theorem sum_mul_incidence (ψ : EnhancedState D → R) (X : EnhancedState D) :
    ∑ Y, ψ Y * ((incidence D Y X : ℤ) : R) =
      ∑ c : D.Crossing, if X.state c = true then
        ∑ l : D.Circle (Function.update X.state c false) → Bool,
          ψ ⟨Function.update X.state c false, l⟩ *
            ((incidence D ⟨Function.update X.state c false, l⟩ X : ℤ) : R)
      else 0 := by
  classical
  have h1 : ∑ Y, ψ Y * ((incidence D Y X : ℤ) : R) =
      ∑ t : D.State, ∑ l : D.Circle t → Bool, ψ ⟨t, l⟩ * ((incidence D ⟨t, l⟩ X : ℤ) : R) := by
    rw [← Fintype.sum_equiv (EnhancedState.equivSigma D).symm
      (fun p => ψ ⟨p.1, p.2⟩ * ((incidence D ⟨p.1, p.2⟩ X : ℤ) : R)) _ (fun p => rfl)]
    exact Fintype.sum_sigma _
  have hinj : Set.InjOn (fun c : D.Crossing => Function.update X.state c false)
      ↑(Finset.univ.filter fun c : D.Crossing => X.state c = true) := by
    intro c hc c' _ hcc'
    by_contra hne
    have h2 := congrFun hcc' c
    simp only [Function.update_self, Function.update_of_ne hne] at h2
    rw [Finset.mem_coe, Finset.mem_filter] at hc
    rw [hc.2] at h2
    exact absurd h2 (by decide)
  rw [h1, ← Finset.sum_filter,
    ← Finset.sum_image (f := fun t : D.State =>
      ∑ l : D.Circle t → Bool, ψ ⟨t, l⟩ * ((incidence D ⟨t, l⟩ X : ℤ) : R)) hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  have hinc : incidence D ⟨t, l⟩ X ≠ 0 := fun h0 => hne (by rw [h0, Int.cast_zero, mul_zero])
  obtain ⟨c, hc, hX⟩ := LadybugBetween.exists_update_of_incidence_ne_zero hinc
  refine ht (Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩)
  · rw [hX, Function.update_self]
  · change Function.update X.state c false = t
    rw [hX, Function.update_idem]
    exact Function.update_eq_self_iff.2 hc.symm

section Edges

variable (hedge : ∀ (s : D.State) (c : D.Crossing), s c = false →
  ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
    Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
      if differentialCoeff D ⟨Function.update s c true, (e _ x).1⟩ ⟨s, (e s y).1⟩ = 0 then 0
      else 1)

include hedge in
/-- The clause on edges of a Khovanov functor, for an edge of the cube whose upper vertex is
not written as a changed vertex. -/
theorem card_edge {s w : D.State} {c : D.Crossing} (hs : s c = false)
    (hw : w = Function.update s c true)
    (f : (⟨⟨w⟩⟩ : LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (x : (F.obj ⟨⟨w⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier) :
    Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
      if incidence D ⟨s, (e s y).1⟩ ⟨w, (e w x).1⟩ = 0 then 0 else 1 := by
  subst hw
  exact hedge s c hs f x y

include hedge in
/-- **The pull-back along an edge is the Khovanov differential.**  For an edge of the cube that
changes the crossing `c`, from the vertex `w` with the `1`-smoothing down to the vertex `s`
with the `0`-smoothing, the pull-back of a function along the correspondence of a Khovanov
functor, with the sign of the edge, is the sum of the values of the function at the generators
over `s` with the entries of the Khovanov differential. -/
theorem edgeSign_smul_pullback {s w : D.State} {c : D.Crossing} (hs : s c = false)
    (hw : w = Function.update s c true)
    (f : (⟨⟨w⟩⟩ : LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (φ : (F.obj ⟨⟨s⟩⟩).carrier → R) (x : (F.obj ⟨⟨w⟩⟩).carrier) :
    edgeSign s c • (F.map f).pullback R R φ x =
      ∑ l : D.Circle s → Bool,
        (if h : (EnhancedState.mk s l).qDegree = q then φ ((e s).symm ⟨l, h⟩) else 0) *
          ((incidence D ⟨s, l⟩ ⟨w, (e w x).1⟩ : ℤ) : R) := by
  classical
  have : Finite (F.obj ⟨⟨s⟩⟩).carrier := (F.obj ⟨⟨s⟩⟩).finite
  have : Fintype (F.obj ⟨⟨s⟩⟩).carrier := Fintype.ofFinite _
  have hR : (∑ l : D.Circle s → Bool,
      (if h : (EnhancedState.mk s l).qDegree = q then φ ((e s).symm ⟨l, h⟩) else 0) *
        ((incidence D ⟨s, l⟩ ⟨w, (e w x).1⟩ : ℤ) : R)) =
      ∑ l' : {l : D.Circle s → Bool // (EnhancedState.mk s l).qDegree = q},
        φ ((e s).symm l') * ((incidence D ⟨s, l'.1⟩ ⟨w, (e w x).1⟩ : ℤ) : R) := by
    rw [sum_subtype_eq_sum_dite]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : (EnhancedState.mk s l).qDegree = q
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, zero_mul]
  rw [hR, Correspondence.pullback_apply_eq_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (e s) _ _ fun y => ?_
  rw [card_edge e hedge hs hw f x y, Equiv.symm_apply_apply]
  by_cases h0 : incidence D ⟨s, (e s y).1⟩ ⟨w, (e w x).1⟩ = 0
  · rw [if_pos h0, h0, zero_smul, smul_zero, Int.cast_zero, mul_zero]
  · rw [if_neg h0, one_smul, LadybugBetween.incidence_eq_edgeSign hs hw h0, zsmul_eq_mul,
      mul_comm]

include hedge in
/-- **The cochains of a Khovanov functor are the Khovanov complex.**  With the standard signs
of the edges of the cube, the chain of the differential of a cochain of a Khovanov functor is
the Khovanov differential of the chain of the cochain. -/
theorem differential_toChain (m : ℕ) (g : CubeCochain.Cochain F R m) :
    differential R D (toChain R e m g) =
      toChain R e (m + 1)
        (CubeCochain.differential F R R (fun s c => edgeSign (D := D) s c) m g) := by
  funext X
  rw [toChain_apply]
  by_cases h : (Cube.mk X.state).weight = m + 1 ∧ X.qDegree = q
  · rw [dif_pos h, CubeCochain.differential_apply, differential_apply, sum_mul_incidence,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : X.state c = true
    · rw [if_pos hc, dif_pos hc, Pi.smul_apply]
      have hw : X.state = Function.update (Function.update X.state c false) c true := by
        rw [Function.update_idem]
        exact (Function.update_eq_self_iff.2 hc.symm).symm
      rw [edgeSign_smul_pullback R e hedge (Function.update_self c false X.state) hw
        (CubeCochain.edge ⟨X.state⟩ c)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Equiv.apply_symm_apply, toChain_apply]
      congr 1
      by_cases h' : (EnhancedState.mk (Function.update X.state c false) l).qDegree = q
      · rw [dif_pos ⟨CubeCochain.weight_update_false h.1 hc, h'⟩, dif_pos h']
      · rw [dif_neg fun hh => h' hh.2, dif_neg h']
    · rw [if_neg hc, dif_neg hc]
      rfl
  · rw [dif_neg h]
    by_contra hne
    have h2 := differential_mem_bracketPiece R D.isPlanar (toChain_mem R e m g) X hne
    exact h ⟨Nat.cast_injective (R := ℤ) (by rw [Nat.cast_succ]; exact h2.1), h2.2⟩

include hedge in
/-- The cochains of a Khovanov functor with the standard signs of the edges of the cube have
the homology of the Khovanov bracket as their cohomology. -/
theorem nonempty_linearEquiv_bracketHomology_edgeSign (m : ℕ) :
    Nonempty ((↥(LinearMap.ker
          (CubeCochain.differential F R R (fun s c => edgeSign (D := D) s c) m)) ⧸
        (FilteredCohomology.coboundaries
          (CubeCochain.differential F R R (fun s c => edgeSign (D := D) s c)) m).comap
          (LinearMap.ker
            (CubeCochain.differential F R R (fun s c => edgeSign (D := D) s c) m)).subtype)
      ≃ₗ[R] bracketHomology R D m q) := by
  have hker : ∀ g : CubeCochain.Cochain F R m,
      g ∈ LinearMap.ker (CubeCochain.differential F R R (fun s c => edgeSign (D := D) s c) m) ↔
        toChain R e m g ∈ LinearMap.ker (differential R D) := by
    intro g
    rw [LinearMap.mem_ker, LinearMap.mem_ker, differential_toChain R e hedge,
      (map_eq_zero_iff _ (toChain_injective R e (m + 1)))]
  have hcob : ∀ g : CubeCochain.Cochain F R m,
      g ∈ FilteredCohomology.coboundaries
          (CubeCochain.differential F R R (fun s c => edgeSign (D := D) s c)) m ↔
        toChain R e m g ∈ (bracketPiece R D ((m : ℤ) - 1) q).map (differential R D) := by
    intro g
    cases m with
    | zero =>
      have hbot : bracketPiece R D (((0 : ℕ) : ℤ) - 1) q = ⊥ := bracketPiece_neg_one R D q
      rw [FilteredCohomology.coboundaries_zero, Submodule.mem_bot, hbot, Submodule.map_bot,
        Submodule.mem_bot, (map_eq_zero_iff _ (toChain_injective R e 0))]
    | succ n =>
      have hcast : ((n + 1 : ℕ) : ℤ) - 1 = n := by
        push_cast
        ring
      rw [FilteredCohomology.coboundaries_succ, LinearMap.mem_range, hcast, Submodule.mem_map]
      constructor
      · rintro ⟨g', rfl⟩
        exact ⟨toChain R e n g', toChain_mem R e n g', differential_toChain R e hedge n g'⟩
      · rintro ⟨x, hx, hxg⟩
        refine ⟨ofChain R e n x, toChain_injective R e (n + 1) ?_⟩
        rw [← differential_toChain R e hedge, toChain_ofChain R e n hx, hxg]
  let f : ↥(LinearMap.ker
        (CubeCochain.differential F R R (fun s c => edgeSign (D := D) s c) m)) ≃ₗ[R]
      ↥(LinearMap.ker (differential R D) ⊓ bracketPiece R D m q) :=
    { toFun := fun g => ⟨toChain R e m g.1, ⟨(hker g.1).1 g.2, toChain_mem R e m g.1⟩⟩
      invFun := fun y => ⟨ofChain R e m y.1, (hker _).2 (by
        rw [toChain_ofChain R e m y.2.2]
        exact y.2.1)⟩
      map_add' := fun g g' => Subtype.ext (map_add (toChain R e m) g.1 g'.1)
      map_smul' := fun r g => Subtype.ext (map_smul (toChain R e m) r g.1)
      left_inv := fun g => Subtype.ext (ofChain_toChain R e m g.1)
      right_inv := fun y => Subtype.ext (toChain_ofChain R e m y.2.2) }
  refine ⟨Submodule.Quotient.equiv _ _ f ?_⟩
  ext y
  rw [Submodule.mem_map, Submodule.mem_comap]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (hcob g.1).1 hg
  · intro hy
    refine ⟨f.symm y, (hcob _).2 ?_, f.apply_symm_apply y⟩
    change toChain R e m (ofChain R e m y.1) ∈ _
    rw [toChain_ofChain R e m y.2.2]
    exact hy

include hedge in
/-- The cochains of a Khovanov functor, with any signs of the edges of the cube that square to
one and anticommute around every face, have the homology of the Khovanov bracket as their
cohomology. -/
theorem nonempty_linearEquiv_bracketHomology_of_edges
    (sg : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ) (h1 : ∀ s c, sg s c * sg s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sg s c * sg (Function.update s c true) c' = -(sg s c' * sg (Function.update s c' true) c))
    (m : ℕ) :
    Nonempty ((↥(LinearMap.ker (CubeCochain.differential F R R sg m)) ⧸
        (FilteredCohomology.coboundaries (CubeCochain.differential F R R sg) m).comap
          (LinearMap.ker (CubeCochain.differential F R R sg m)).subtype)
      ≃ₗ[R] bracketHomology R D m q) := by
  obtain ⟨η, hη, h⟩ := CubeGauge.exists_gauge sg h1 hanti
  obtain ⟨e₁⟩ := CubeCochain.nonempty_linearEquiv_homology_of_gauge F R R sg
    (fun s c => edgeSign (D := D) s c) η hη h m
  obtain ⟨e₂⟩ := nonempty_linearEquiv_bracketHomology_edgeSign R e hedge m
  exact ⟨e₁.trans e₂⟩

end Edges

section Functor

variable {o : D.Orientation} {j : ℤ}

/-- **The cohomology of the cochains of a Khovanov functor is the homology of the bracket.**
Let `F` be a Khovanov functor of the oriented diagram `(D, o)` in the quantum grading `j`, and
let `sg` be signs of the edges of the cube that square to one and anticommute around every
face.  Then the cohomology in the degree `m` of the cochains of `F` with the signs `sg`, the
kernel of the differential modulo the range of the differential before it, is isomorphic to
the homology of the Khovanov bracket of `D` in the height `m` and the degree
`j - n₊ + 2 n₋`. -/
theorem nonempty_linearEquiv_bracketHomology (hF : IsBurnsideFunctor D o {j} F)
    (sg : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ) (h1 : ∀ s c, sg s c * sg s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sg s c * sg (Function.update s c true) c' = -(sg s c' * sg (Function.update s c' true) c))
    (m : ℕ) :
    Nonempty ((↥(LinearMap.ker (CubeCochain.differential F R R sg m)) ⧸
        (FilteredCohomology.coboundaries (CubeCochain.differential F R R sg) m).comap
          (LinearMap.ker (CubeCochain.differential F R R sg m)).subtype)
      ≃ₗ[R] bracketHomology R D m
        (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)) := by
  obtain ⟨e, hedge, -⟩ := hF
  have hiff : ∀ (s : D.State) (l : D.Circle s → Bool),
      (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ) ↔
        (EnhancedState.mk s l).qDegree =
          j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
            2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card := by
    intro s l
    rw [Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  exact nonempty_linearEquiv_bracketHomology_of_edges R
    (fun s => (e s).trans (Equiv.subtypeEquivRight (hiff s)))
    (fun s c hs f x y => hedge s c hs f x y) sg h1 hanti m

/-- The homology of the bracket does not change when its height is replaced by an equal
one. -/
theorem nonempty_linearEquiv_bracketHomology_of_eq (D : PD) {i i' : ℤ} (h : i = i') (q : ℤ) :
    Nonempty (bracketHomology R D i q ≃ₗ[R] bracketHomology R D i' q) := by
  subst h
  exact ⟨LinearEquiv.refl R _⟩

/-- Khovanov homology vanishes in the homological degrees below `-n₋`. -/
theorem subsingleton_homology_of_add_neg (D : PD) (o : D.Orientation) {i : ℤ} (j : ℤ)
    (hi : i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card < 0) :
    Subsingleton (homology R D o i j) :=
  subsingleton_bracketHomology_of_neg R D _ hi

end Functor

end BurnsideCochain

end KhovanovB
