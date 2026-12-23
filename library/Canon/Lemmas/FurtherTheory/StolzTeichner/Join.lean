import Canon.Lemmas.FurtherTheory.StolzTeichner.OpenUnion
import Canon.Lemmas.FurtherTheory.StolzTeichner.Pushout

/-!
# Supermanifolds glued from two open pieces

Two supermanifolds of the same dimension with isomorphic open subsets are glued to one in which they
are open and intersect in this subset.

## Main results

* `FurtherTheory.CSManifold.exists_isUnion`
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace FurtherTheory.CSManifold

variable {A B W M N : CSManifold.{u}}

section Join

variable {X : Type u} [TopologicalSpace X] {a : C(A.space, X)} {b : C(B.space, X)}
  {k : C(W.space, X)} {i : Hom W A} {j : Hom W B} (hi : ∀ w, a (i w) = k w)
  (hj : ∀ w, b (j w) = k w)

theorem comap_le_comap (hi : ∀ w, a (i w) = k w) (U : Opens X) :
    Opens.comap k U ≤ Opens.comap i.toContinuousMap (Opens.comap a U) :=
  fun w hw => (congrArg (· ∈ U) (hi w)).mpr hw

/-- The pullback of functions to the intersection. -/
def toCommon (hi : ∀ w, a (i w) = k w) (U : Opens X) : ComplexSuperalgebra.Hom
    (A.functions (Opens.comap a U)) (W.functions (Opens.comap k U)) :=
  (W.restrict (comap_le_comap hi U)).comp (i.pullback (Opens.comap a U))

theorem toCommon_apply (hi : ∀ w, a (i w) = k w) {U : Opens X} (f : A.functions (Opens.comap a U)) :
    toCommon hi U f = W.restrict (comap_le_comap hi U) (i.pullback _ f) :=
  rfl

theorem toCommon_restrict {U V : Opens X} (h : U ≤ V) (f : A.functions (Opens.comap a V)) :
    toCommon hi U (A.restrict (OrderHomClass.mono (Opens.comap a) h) f) =
      W.restrict (OrderHomClass.mono (Opens.comap k) h) (toCommon hi V f) := by
  rw [toCommon_apply, toCommon_apply, i.restrict_pullback, W.restrict_restrict]

/-- The pairs of functions that agree on the intersection. -/
def joinAlgebra (U : Opens X) :
    Subalgebra ℂ (A.functions (Opens.comap a U) × B.functions (Opens.comap b U)) :=
  AlgHom.equalizer ((toCommon hi U).toAlgHom.comp (AlgHom.fst ℂ _ _))
    ((toCommon hj U).toAlgHom.comp (AlgHom.snd ℂ _ _))

attribute [local instance 1100] Subalgebra.algebra'

/-- The superalgebra of the pairs of functions that agree on the intersection. -/
def joinFunctions (U : Opens X) : ComplexSuperalgebra.{u} where
  carrier := joinAlgebra hi hj U
  parity := AlgEquiv.ofBijective
    { toFun := fun f => ⟨((A.functions _).parity f.1.1, (B.functions _).parity f.1.2),
        ((toCommon hi U).map_parity _).trans ((congrArg (W.functions _).parity f.2).trans
          ((toCommon hj U).map_parity _).symm)⟩
      map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
      map_mul' := fun _ _ => Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))
      map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
      map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
      commutes' := fun r => Subtype.ext (Prod.ext ((A.functions _).parity.commutes r)
        ((B.functions _).parity.commutes r)) }
    (Function.Involutive.bijective fun f => Subtype.ext
      (Prod.ext ((A.functions _).parity_parity f.1.1) ((B.functions _).parity_parity f.1.2)))
  parity_parity f := Subtype.ext
    (Prod.ext ((A.functions _).parity_parity f.1.1) ((B.functions _).parity_parity f.1.2))
  even_comm f g h := Subtype.ext (Prod.ext
    ((A.functions _).even_comm f.1.1 g.1.1 (congrArg (fun f => f.1.1) h))
    ((B.functions _).even_comm f.1.2 g.1.2 (congrArg (fun f => f.1.2) h)))
  odd_comm f g h := Subtype.ext (Prod.ext
    ((A.functions _).odd_comm f.1.1 g.1.1 (congrArg (fun f => f.1.1) h))
    ((B.functions _).odd_comm f.1.2 g.1.2 (congrArg (fun f => f.1.2) h)))
  coe_smul r f := Subtype.ext
    (Prod.ext ((A.functions _).coe_smul r f.1.1) ((B.functions _).coe_smul r f.1.2))
  parity_smul r f := Subtype.ext
    (Prod.ext ((A.functions _).parity_smul r f.1.1) ((B.functions _).parity_smul r f.1.2))

/-- The restriction of pairs of functions. -/
def joinRestrict {U V : Opens X} (h : U ≤ V) :
    ComplexSuperalgebra.Hom (joinFunctions hi hj V) (joinFunctions hi hj U) where
  toAlgHom :=
    { toFun := fun f => ⟨(A.restrict (OrderHomClass.mono (Opens.comap a) h) f.1.1,
        B.restrict (OrderHomClass.mono (Opens.comap b) h) f.1.2), (toCommon_restrict hi h _).trans
          ((congrArg (W.restrict _) f.2).trans (toCommon_restrict hj h _).symm)⟩
      map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
      map_mul' := fun _ _ => Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))
      map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
      map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
      commutes' := fun r => Subtype.ext (Prod.ext (AlgHom.commutes _ r) (AlgHom.commutes _ r)) }
  map_parity f := Subtype.ext
    (Prod.ext ((A.restrict _).map_parity f.1.1) ((B.restrict _).map_parity f.1.2))

theorem joinGlue {ι : Type u} (U : ι → Opens X) (s : ∀ n, joinFunctions hi hj (U n))
    (hs : ∀ m n, joinRestrict hi hj (inf_le_left : U m ⊓ U n ≤ U m) (s m) =
      joinRestrict hi hj (inf_le_right : U m ⊓ U n ≤ U n) (s n)) :
    ∃! f : joinFunctions hi hj (iSup U), ∀ n, joinRestrict hi hj (le_iSup U n) f = s n := by
  have key : ∀ {P : CSManifold.{u}} (p : C(P.space, X))
      (t : ∀ n, P.functions (Opens.comap p (U n))),
      (∀ m n, P.restrict (OrderHomClass.mono (Opens.comap p) inf_le_left) (t m) =
        P.restrict (OrderHomClass.mono (Opens.comap p) (inf_le_right : U m ⊓ U n ≤ U n)) (t n)) →
      ∃! f : P.functions (Opens.comap p (iSup U)),
        ∀ n, P.restrict (OrderHomClass.mono (Opens.comap p) (le_iSup U n)) f = t n :=
    fun p t ht => existsUnique_glue (fun n => OrderHomClass.mono (Opens.comap p) (le_iSup U n))
      (fun x hx => (Opens.mem_iSup.1 hx : ∃ n, p x ∈ U n)) t ht
  obtain ⟨f, hf, hf'⟩ := key a (fun n => (s n).1.1) fun m n => congrArg (fun f => f.1.1) (hs m n)
  obtain ⟨g, hg, hg'⟩ := key b (fun n => (s n).1.2) fun m n => congrArg (fun f => f.1.2) (hs m n)
  refine ⟨⟨(f, g), ?_⟩, fun n => Subtype.ext (Prod.ext (hf n) (hg n)), fun f' hf'' =>
    Subtype.ext (Prod.ext (hf' _ fun n => congrArg (fun f => f.1.1) (hf'' n))
      (hg' _ fun n => congrArg (fun f => f.1.2) (hf'' n)))⟩
  refine (key k (fun n => toCommon hi (U n) (s n).1.1) fun m n => ?_).unique (fun n => ?_)
    fun n => ?_
  · exact (toCommon_restrict hi inf_le_left _).symm.trans
      ((congrArg (toCommon hi _) (congrArg (fun f => f.1.1) (hs m n))).trans
        (toCommon_restrict hi inf_le_right _))
  · exact (toCommon_restrict hi (le_iSup U n) f).symm.trans (congrArg (toCommon hi (U n)) (hf n))
  · exact (toCommon_restrict hj (le_iSup U n) g).symm.trans
      ((congrArg (toCommon hj (U n)) (hg n)).trans (s n).2.symm)

theorem bijective_toCommon {V : Opens A.space} (h : i.IsIsoOnto V) {U : Opens X}
    (hU : Opens.comap a U ≤ V) : Function.Bijective (toCommon hi U) :=
  (W.restrictEquiv (le_antisymm (comap_le_comap hi U) fun w hw =>
    (congrArg (· ∈ U) (hi w)).mp hw)).bijective.comp (h.bijective_pullback hU)

/-- The first function of a pair. -/
def joinLeft (U : Opens X) :
    ComplexSuperalgebra.Hom (joinFunctions hi hj U) (A.functions (Opens.comap a U)) where
  toAlgHom := (AlgHom.fst ℂ _ _).comp (joinAlgebra hi hj U).val
  map_parity _ := rfl

/-- The second function of a pair. -/
def joinRight (U : Opens X) :
    ComplexSuperalgebra.Hom (joinFunctions hi hj U) (B.functions (Opens.comap b U)) where
  toAlgHom := (AlgHom.snd ℂ _ _).comp (joinAlgebra hi hj U).val
  map_parity _ := rfl

theorem bijective_joinLeft {V : Opens B.space} (h : j.IsIsoOnto V) {U : Opens X}
    (hU : Opens.comap b U ≤ V) : Function.Bijective (joinLeft hi hj U) := by
  have hb := bijective_toCommon hj h hU
  refine ⟨fun f g e => Subtype.ext (Prod.ext e (hb.1 (f.2.symm.trans
    ((congrArg (toCommon hi U) e).trans g.2)))), fun f => ?_⟩
  obtain ⟨g, hg⟩ := hb.2 (toCommon hi U f)
  exact ⟨⟨(f, g), hg.symm⟩, rfl⟩

theorem bijective_joinRight {V : Opens A.space} (h : i.IsIsoOnto V) {U : Opens X}
    (hU : Opens.comap a U ≤ V) : Function.Bijective (joinRight hi hj U) := by
  have ha := bijective_toCommon hi h hU
  refine ⟨fun f g e => Subtype.ext (Prod.ext (ha.1 (f.2.trans
    ((congrArg (toCommon hj U) e).trans g.2.symm))) e), fun g => ?_⟩
  obtain ⟨f, hf⟩ := ha.2 (toCommon hj U g)
  exact ⟨⟨(f, g), hf⟩, rfl⟩

theorem exists_joinTrivialization {P : CSManifold.{u}} {c : C(P.space, X)} (hc : IsOpenEmbedding c)
    (φ : ∀ U, ComplexSuperalgebra.Hom (joinFunctions hi hj U) (P.functions (Opens.comap c U)))
    (hφ : ∀ U : Opens X, (U : Set X) ⊆ range c → Function.Bijective (φ U))
    (hφ' : ∀ {U V : Opens X} (h : U ≤ V) f, φ U (joinRestrict hi hj h f) =
      P.restrict (OrderHomClass.mono (Opens.comap c) h) (φ V f)) {p q : ℕ}
    (t : P.Trivialization p q) {x : P.space} (hx : x ∈ t.domain) :
    ∃ t' : SuperTrivialization (joinFunctions hi hj) (joinRestrict hi hj) p q, c x ∈ t'.domain := by
  let e : (⊤ : Opens P.space) → X := fun x => c x.1
  have he : IsOpenEmbedding e := hc.comp (Opens.isOpenEmbedding' ⊤)
  have hr : range e = range c := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => ⟨x.1, hx⟩, fun ⟨x, hx⟩ => ⟨⟨x, trivial⟩, hx⟩⟩
  have hV : ∀ V : Opens X, subImage (Opens.comap ⟨e, he.continuous⟩ V) = Opens.comap c V :=
    fun V => by
      ext y
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun hy => ⟨⟨y, trivial⟩, hy, rfl⟩⟩
  exact t.exists_of_isOpenEmbedding he
    (fun V hVe => (AlgEquiv.ofBijective (φ V).toAlgHom (hφ V (hr ▸ hVe))).trans
      (P.restrictEquiv (hV V)))
    (fun V _ f => ((P.restrict (hV V).le).comp (φ V)).map_parity f)
    (fun V V' hVV _ f => (congrArg (P.restrict _) (hφ' hVV f)).trans
      ((P.restrict_restrict _ _ _).trans (P.restrict_restrict _ _ _).symm)) hx trivial

end Join

/-- Two supermanifolds of the same dimension with isomorphic open subsets lie as open subsets in a
supermanifold in which they intersect in this subset, if its points form a closed subset of the
product. -/
theorem exists_isUnion {i : Hom W A} {j : Hom W B} {U : Opens A.space} {V : Opens B.space}
    (hi : i.IsIsoOnto U) (hj : j.IsIsoOnto V) (h : IsClosed (range fun w => (i w, j w))) {p q : ℕ}
    (hA : ∀ x, ∃ t : A.Trivialization p q, x ∈ t.domain)
    (hB : ∀ x, ∃ t : B.Trivialization p q, x ∈ t.domain) :
    ∃ (M : CSManifold.{u}) (a : Hom A M) (b : Hom B M),
      (M.evenDim = p ∧ M.oddDim = q) ∧ IsUnion a b i j := by
  obtain ⟨X, _, a, b, _, _, ha, hb, hcov, hab⟩ :=
    exists_pushout hi.isOpenEmbedding.1 hj.isOpenEmbedding.1 h
  let a' : C(A.space, X) := ⟨a, ha.continuous⟩
  let b' : C(B.space, X) := ⟨b, hb.continuous⟩
  let k : C(W.space, X) := a'.comp i.toContinuousMap
  have hi' : ∀ w, a' (i w) = k w := fun w => rfl
  have hj' : ∀ w, b' (j w) = k w := fun w => ((hab _ _).2 ⟨w, rfl, rfl⟩).symm
  have hl : ∀ Q : Opens X, (Q : Set X) ⊆ range a → Function.Bijective (joinLeft hi' hj' Q) :=
    fun Q hQ => bijective_joinLeft hi' hj' hj fun y hy => by
      obtain ⟨x, hx⟩ := hQ hy
      obtain ⟨w, -, rfl⟩ := (hab x y).1 hx
      exact hj.1 w
  have hr : ∀ Q : Opens X, (Q : Set X) ⊆ range b → Function.Bijective (joinRight hi' hj' Q) :=
    fun Q hQ => bijective_joinRight hi' hj' hi fun x hx => by
      obtain ⟨y, hy⟩ := hQ hx
      obtain ⟨w, rfl, -⟩ := (hab x y).1 hy.symm
      exact hi.1 w
  let M : CSManifold.{u} :=
    { space := X
      functions := joinFunctions hi' hj'
      restrict := joinRestrict hi' hj'
      restrict_refl := fun _ f =>
        Subtype.ext (Prod.ext (A.restrict_refl _ f.1.1) (B.restrict_refl _ f.1.2))
      restrict_restrict := fun _ _ f =>
        Subtype.ext (Prod.ext (A.restrict_restrict _ _ f.1.1) (B.restrict_restrict _ _ f.1.2))
      glue := joinGlue hi' hj'
      evenDim := p
      oddDim := q
      locallyTrivial := fun x => by
        rcases hcov.ge (mem_univ x) with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · obtain ⟨t, ht⟩ := hA x
          exact exists_joinTrivialization hi' hj' (c := a') ha (joinLeft hi' hj') hl
            (fun _ _ => rfl) t ht
        · obtain ⟨t, ht⟩ := hB x
          exact exists_joinTrivialization hi' hj' (c := b') hb (joinRight hi' hj') hr
            (fun _ _ => rfl) t ht }
  let f : Hom A M := ⟨a', joinLeft hi' hj', fun _ _ => rfl⟩
  let g : Hom B M := ⟨b', joinRight hi' hj', fun _ _ => rfl⟩
  refine ⟨M, f, g, ⟨rfl, rfl⟩, ⟨Hom.ext_onGlobal fun s => ?_, ⟨_, f.isIsoOnto_of_bijective ha hl⟩,
    ⟨_, g.isIsoOnto_of_bijective hb hr⟩, ⟨U, hi⟩, hcov, ?_⟩⟩
  · have e := congrArg (W.restrict (map_top (Opens.comap k)).ge) s.2
    exact (W.restrict_restrict _ _ _).symm.trans (e.trans (W.restrict_restrict _ _ _))
  · rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨w, rfl, -⟩ := (hab x y).1 hy.symm
    exact ⟨w, rfl⟩

end FurtherTheory.CSManifold

end
