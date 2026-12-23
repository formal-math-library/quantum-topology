/-
Families of circles on one surface with sets of generators.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.AddedTranslate
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.UnitalFamilies

/-!
# Families of circles on one surface

The surface and the basepoint of a pointed diagram are fixed, and each two families of circles there
come with a set of unordered tuples of points.  Some families in general position are sided when
they are lower and upper circles of a setting for these generators.  A pair of reference families
makes finitely many settings larger, with a strong one for itself.

## Main definitions

* `FurtherProofs.FloerNaturality.IsSided`: families that are lower and upper circles.
* `FurtherProofs.FloerNaturality.IsSidedClass`: classes of such settings.
* `FurtherProofs.FloerNaturality.HasReferences`: there are references for finitely many settings.

## Main results

* `FurtherProofs.FloerNaturality.IsSided.comp`: some of the families.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N n : ℕ}

/-- Some of the families of a setting. -/
theorem IsSideSetting.face {D : MultiDiagram N} {m : Fin D.k} {f : Flavour} {T T' : Set (Fin N)}
    {S : ∀ a b : Fin N, Set (D.Generator a b)} (H : IsSideSetting D m f T T' S) {e : Fin n → Fin N}
    (he : Injective e) (hn : 2 ≤ n) {T₁ T₁' : Set (Fin n)} (hT : ∀ a ∈ T₁, e a ∈ T)
    (hT' : ∀ a ∈ T₁', e a ∈ T') :
    IsSideSetting (D.face e he hn) m f T₁ T₁' fun a b => S (e a) (e b) where
  one := H.one
  ne a ha b hb h := H.ne _ (hT a ha) _ (hT' b hb) (congrArg e h)
  lower := H.lower.face he hn hT
  upper := H.upper.face he hn hT'
  closed a ha b hb hab := H.closed _ (hT a ha) _ (hT' b hb) (he.ne hab)
  guard a ha b hb := hasDomainGuard_face he hn hT hT' (H.guard _ (hT a ha) _ (hT' b hb))
  strong hf a ha b hb := hasDomainGuard_face he hn hT hT' (H.strong hf _ (hT a ha) _ (hT' b hb))
  mem_lower a' ha' a ha b hb h := H.mem_lower _ (hT a' ha') _ (hT a ha) _ (hT' b hb) (he.ne h)
  mem_upper a ha b hb b' hb' h := H.mem_upper _ (hT a ha) _ (hT' b hb) _ (hT' b' hb') (he.ne h)

variable {E : PointedDiagram}

variable (E) in
/-- The families of circles on the surface of the diagram `E`. -/
abbrev CircleFamily : Type := Fin E.d → Circle → E.Surface

variable (E) in
/-- Unordered tuples of points for each two families of circles. -/
abbrev TupleSystem : Type :=
  CircleFamily E → CircleFamily E → Set (SymmetricProductSpace E.Surface E.d)

variable {c : Fin N → CircleFamily E} {m : Fin E.k} {f : Flavour} {S : TupleSystem E}
  {T T' : Set (Fin N)}

/-- The generators in `S` of each two of some families. -/
abbrev AreFamilies.gens (h : AreFamilies E c) (S : TupleSystem E) (i j : Fin N) :
    Set (h.multi.Generator i j) := {x | x.1 ∈ S (c i) (c j)}

variable (m f S) in
/-- The families `c` are lower circles for the indices in `T` and upper circles for those in `T'`,
with the generators in `S`. -/
def IsSided (c : Fin N → CircleFamily E) (T T' : Set (Fin N)) : Prop :=
  ∃ h : AreFamilies E c, IsSideSetting h.multi m f T T' (h.gens S)

/-- Some of the families. -/
theorem IsSided.comp (h : IsSided m f S c T T') {e : Fin n → Fin N} (he : Injective e) (hn : 2 ≤ n)
    {T₁ T₁' : Set (Fin n)} (hT : ∀ a ∈ T₁, e a ∈ T) (hT' : ∀ a ∈ T₁', e a ∈ T') :
    IsSided m f S (c ∘ e) T₁ T₁' :=
  h.imp' (fun h => h.comp he hn) fun _ H => H.face he hn hT hT'

variable (m S) in
/-- A *class of settings*: the families of each setting are sided, some of the families of a setting
are a setting, and the flavour with negative levels asks most. -/
structure IsSidedClass (Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) →
    Set (Fin N) → Prop) : Prop where
  /-- The families are lower and upper circles. -/
  isSided : ∀ {N f} {c : Fin N → CircleFamily E} {T T'}, Q f c T T' → IsSided m f S c T T'
  /-- Some of the families are a setting. -/
  comp : ∀ {N n f} {c : Fin N → CircleFamily E} {T T'} {e : Fin n → Fin N} {T₁ T₁'},
    Q f c T T' → Injective e → 2 ≤ n → (∀ a ∈ T₁, e a ∈ T) → (∀ a ∈ T₁', e a ∈ T') →
      Q f (c ∘ e) T₁ T₁'
  /-- Strong settings are settings for every flavour. -/
  of_minus : ∀ {N f} {c : Fin N → CircleFamily E} {T T'}, Q .minus c T T' → Q f c T T'

variable (m) in
/-- There are pairs `p` of a lower and an upper *reference* family, related to `a₀` and `b₀`, for
any finite number of settings of the class `Q` at once: they make the settings larger, and the upper
reference makes strong settings with the lower circles. -/
def HasReferences (Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) →
    Set (Fin N) → Prop) (a₀ b₀ : CircleFamily E) : Prop :=
  ∃ R : Filter (CircleFamily E × CircleFamily E), R.NeBot ∧
    (∀ᶠ p in R, AreEquivalentFamilies (E.w m) a₀ p.1 ∧ AreEquivalentFamilies (E.w m) b₀ p.2) ∧
    ∀ f : Flavour, ∀ a a' b b' : CircleFamily E, AreEquivalentFamilies (E.w m) a₀ a →
      AreEquivalentFamilies (E.w m) b₀ b →
      (Q f ![a, b] {0} {1} → ∀ᶠ p in R, Q f ![a, b, p.2] {0} {1, 2} ∧
        Q .minus ![p.1, a, p.2] {0, 1} {2}) ∧
      (Q f ![a, b, b'] {0} {1, 2} → ∀ᶠ p in R, Q f ![a, b, b', p.2] {0} {1, 2, 3}) ∧
      (Q f ![a', a, b] {0, 1} {2} → ∀ᶠ p in R, Q f ![a', a, b, p.2] {0, 1} {2, 3} ∧
        Q .minus ![p.1, a', a, p.2] {0, 1, 2} {3})

end FurtherProofs.FloerNaturality
