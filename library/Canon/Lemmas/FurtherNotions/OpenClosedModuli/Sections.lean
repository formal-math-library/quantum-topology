/-
Sections of the determinant lines of surfaces as multiples of orientations.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.GluedLines
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.SurfaceSystem
import Canon.FurtherNotions.OpenClosedModuli.SurfaceChains

/-!
# Sections of the determinant lines as multiples of orientations

A section of the determinant lines over a family of surfaces is an element of the line of its
cohomology relative to all outgoing boundaries, so a multiple of a power of an orientation.

## Main definitions

* `FurtherNotions.OpenClosedModuli.endEquiv`: the identification of the lines.
* `FurtherNotions.OpenClosedModuli.line`: a section as an element of the relative line.
* `FurtherNotions.OpenClosedModuli.OrientedFamily.cls`: the class of an oriented family.
-/

open AlgebraicTopology CategoryTheory ChainFactorization DetCohomology Function Module Set
  Simplicial StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L K : Type u} [CommRing K] {d e e' : ℤ} {α α' β β' γ : OpenClosedBoundary L} {m n : ℕ}

section Orientations

variable {X : OpenClosedFamily α β n}

theorem nonempty_orientation (X : OpenClosedFamily α β n) :
    Nonempty (PairOrientation (outgoingEnds X)) :=
  (Orientation.nonempty_of_res (nonempty_res_outgoingEnds X).some).map Orientation.toPair

theorem eq_or_eq_neg (o o' : PairOrientation (outgoingEnds X)) : o = o' ∨ o = -o' := by
  obtain ⟨p, rfl⟩ := o.exists_toPair_eq
  obtain ⟨p', rfl⟩ := o'.exists_toPair_eq
  rcases p.eq_or_eq_neg p' with rfl | rfl
  · exact .inl rfl
  · exact .inr (Orientation.toPair_neg p')

theorem exists_eq_smul_power (s : pairLine K d (outgoingEnds X))
    (o : PairOrientation (outgoingEnds X)) : ∃ r : K, s = r • o.power K d := by
  obtain ⟨_, _, ⟨b⟩, ⟨c⟩⟩ := exists_bases_outgoingEnds X
  exact ⟨_, o.eq_smul_power s b c⟩

end Orientations

section Lines

/-- The determinant line of a family of surfaces is the line of its cohomology relative to the
outgoing boundaries. -/
def endEquiv (X : OpenClosedFamily α β n) :
    surfaceLine K d X.outgoingPart ≃ₗ[K] pairLine K d (outgoingEnds X) :=
  (exists_endEquiv K d X).choose

theorem isEndRelative_iff {X : OpenClosedFamily α β n} {s : surfaceLine K d X.outgoingPart}
    {t : pairLine K d (outgoingEnds X)} : IsEndRelative X s t ↔ endEquiv X s = t :=
  (exists_endEquiv K d X).choose_spec s t

theorem endEquiv_map {X : OpenClosedFamily α β m} {Y : OpenClosedFamily α β n}
    (f : X.simplex ⟶ Y.simplex) (s : Y.detSections K d e) :
    endEquiv X ((detSystem K d α β).map f.op e s : X.detSections K d e).1 =
      pairLine.pull (ModuliSimplex.total f) (mapsTo_outgoingEnds f) (bijective_total f)
        (endEquiv Y s.1) :=
  isEndRelative_iff.1 ((isEndRelative_iff (s := s.1).2 rfl).pull f)

/-- The section of a simplex as an element of the line of the cohomology relative to the outgoing
boundaries. -/
def line (x : TwistedSimplex (det K d α β) n e) : pairLine K d (outgoingEnds x.1) :=
  endEquiv x.1 (x.2 : x.1.detSections K d e).1

theorem exists_line_eq (x : TwistedSimplex (det K d α β) n e) :
    ∃ (o : PairOrientation (outgoingEnds x.1)) (r : K), line x = r • o.power K d :=
  (nonempty_orientation x.1).elim fun o => ⟨o, exists_eq_smul_power _ o⟩

theorem eq_zero_of_ne {x : TwistedSimplex (det K d α β) n e}
    {o : PairOrientation (outgoingEnds x.1)} {r : K} (h : line x = r • o.power K d)
    (he : e ≠ d * x.1.degree) : r = 0 :=
  eq_of_smul_power_eq (h.symm.trans ((congrArg (endEquiv x.1)
    ((x.2 : x.1.detSections K d e).2 he)).trans
      ((endEquiv x.1).map_zero.trans (zero_smul K _).symm)))

/-- The orientation of the pullback of a family. -/
def comapOrientation {X : OpenClosedFamily α β n} (θ : Fin (m + 1) → Fin (n + 1))
    (o : PairOrientation (outgoingEnds X)) : PairOrientation (outgoingEnds (X.comap θ)) :=
  (OrientedFamily.comap ⟨X, o⟩ θ).2

/-- An oriented family with the power of its orientation as a section. -/
abbrev ofOriented (x : OrientedFamily α β n) : TwistedSimplex (det K d α β) n (d * x.1.degree) :=
  ⟨x.1, (⟨(endEquiv x.1).symm (x.2.power K d), fun h => absurd rfl h⟩ : x.1.detSections K d _)⟩

theorem line_smul_add (X : OpenClosedFamily α β n) (r : K)
    (s t : (detSystem K d α β).obj (.op X.simplex) e) :
    line (⟨X, r • s + t⟩ : TwistedSimplex (det K d α β) n e) = r • line ⟨X, s⟩ + line ⟨X, t⟩ :=
  ((endEquiv X).map_add _ _).trans (congrArg (· + _) ((endEquiv X).map_smul r _))

theorem line_ofOriented (x : OrientedFamily α β n) :
    line (ofOriented (K := K) (d := d) x) = (1 : K) • x.2.power K d :=
  ((endEquiv x.1).apply_symm_apply _).trans (one_smul K _).symm

theorem line_map {X : OpenClosedFamily α β m} {y : TwistedSimplex (det K d α β) n e}
    (f : X.simplex ⟶ y.1.simplex) {o : PairOrientation (outgoingEnds y.1)} {r : K}
    (h : line y = r • o.power K d) :
    line (⟨X, (detSystem K d α β).map f.op e y.2⟩ : TwistedSimplex (det K d α β) m e) =
      r • PairOrientation.power K d
        (o.pull (ModuliSimplex.total f) (mapsTo_outgoingEnds f) (bijective_total f)) :=
  (endEquiv_map f y.2).trans (PairOrientation.pull_smul_power (bijective_total f) h)

theorem line_comap (θ : Fin (m + 1) → Fin (n + 1)) {x : TwistedSimplex (det K d α β) n e}
    {o : PairOrientation (outgoingEnds x.1)} {r : K} (h : line x = r • o.power K d) :
    line (x.comap θ) = r • PairOrientation.power K d (comapOrientation θ o) :=
  line_map (ModuliSimplex.proj θ x.1) h

end Lines

section Classes

/-- The class of an oriented family. -/
abbrev OrientedFamily.cls (x : OrientedFamily α β n) :
    ((surfaceCategory L).hom α β).simplices _⦋n⦌ := (surfaceSystem L).cls (n := n) x

theorem OrientedFamily.cls_eq_cls {x y : OrientedFamily α β n} : x.cls = y.cls ↔ x.IsIso y :=
  (surfaceSystem L).cls_eq_cls (n := n)

theorem OrientedFamily.cls_surjective : Surjective (cls (α := α) (β := β) (n := n)) :=
  (surfaceSystem L).cls_surjective (n := n)

theorem OrientedFamily.map_cls (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : OrientedFamily α β n) :
    ((surfaceCategory L).hom α β).simplices.map θ.op x.cls = (x.comap θ.toOrderHom).cls :=
  (surfaceSystem L).map_cls θ x

theorem OrientedFamily.reverse_cls (x : OrientedFamily α β n) :
    ((surfaceCategory L).hom α β).reverse x.cls = cls ⟨x.1, -x.2⟩ :=
  (surfaceSystem L).reverse_cls (n := n) x

theorem OrientedFamily.degree_cls (x : OrientedFamily α β n) :
    ((surfaceCategory L).hom α β).degree x.cls = x.1.degree :=
  (surfaceSystem L).degree_cls (n := n) x

end Classes

end FurtherNotions.OpenClosedModuli
