/-
Sign functions of framed links in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Skein.SkeinModule
import Canon.Lemmas.Links2.SkeinSign.Character
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.SignFunction
import Canon.Published2.SkeinSign.Basic

/-!
# Sign functions of framed links

In the proofs a sign function of framed links is a complex function that does not change under
isotopies and when a trivial circle is added, and that changes its sign at every smoothing of a
crossing. The official sign functions have the values `1` and `-1`, and they are multiplicative for
disjoint unions. The proofs use closed curves with vector fields, the official notion is about
unions of annuli; the isotopy classes of the two kinds of framed links correspond by
`Published2.Links.LinkClass.linkClassEquiv`.

So the sign functions of the proofs are the products of an official one with the complex functions
of the class of a framed link in the first homology with coefficients `ℤ/2`.

## Main statements

* `Published2.Links.Skein.isSignFunction_iff_exists`: the sign functions of the proofs.
* `Published2.Links.Skein.isSignFunction_official_iff_exists`: the official ones are those of the
  proofs that have the values `1` and `-1` and are multiplicative for disjoint unions.
-/

open scoped Manifold ContDiff

namespace Published2.Links.Skein

open LinkClass SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)

/-- A function `e` on the framed links of the proofs and a function `s` on the official framed links
have the same values: they agree on links whose isotopy classes correspond. -/
def SameValues {V : Type*} (e : Canon.FramedLink I M → V) (s : Skein.FramedLink I M → V) : Prop :=
  ∀ L K, linkClassEquiv o hE (Canon.LinkClass.mk L) =
    Quotient.mk (Skein.FramedLink.isotopySetoid I M) K → e L = s K

variable {o hE} {V : Type*}

/-- Every official framed link has the isotopy class of a framed link of the proofs. -/
theorem exists_linkClassEquiv_mk (K : Skein.FramedLink I M) :
    ∃ L, linkClassEquiv o hE (Canon.LinkClass.mk L) =
      Quotient.mk (Skein.FramedLink.isotopySetoid I M) K := by
  obtain ⟨c, hc⟩ := (linkClassEquiv o hE).surjective
    (Quotient.mk (Skein.FramedLink.isotopySetoid I M) K)
  obtain ⟨L, rfl⟩ := Quotient.exists_rep c
  exact ⟨L, hc⟩

/-- A function on the framed links of the proofs that isotopies do not change has the same values as
a function on the official framed links. -/
theorem exists_sameValues {e : Canon.FramedLink I M → V}
    (he : ∀ L L', L.IsIsotopic L' → e L = e L') :
    ∃ s, SameValues o hE e s := by
  choose L hL using exists_linkClassEquiv_mk (o := o) (hE := hE)
  exact ⟨fun K => e (L K), fun L' K h =>
    he _ _ (Quotient.exact ((linkClassEquiv o hE).injective (h.trans (hL K).symm)))⟩

/-- A function on the official framed links that isotopies do not change has the same values as a
function on the framed links of the proofs. -/
theorem exists_sameValues_official {s : Skein.FramedLink I M → V}
    (hs : ∀ K K', K.IsotopicB K' → s K = s K') :
    ∃ e, SameValues o hE e s := by
  choose K hK using fun L : Canon.FramedLink I M =>
    Quotient.exists_rep (linkClassEquiv o hE (Canon.LinkClass.mk L))
  exact ⟨fun L => s (K L), fun L K' h => hs _ _ (Quotient.exact ((hK L).trans h))⟩

variable [SecondCountableTopology M] {e : Canon.FramedLink I M → ℂ} {s : Skein.FramedLink I M → ℂ}

/-- The conditions on sign functions in the proofs, for a function on the official framed links with
the same values. -/
theorem isSignFunction_iff_of_sameValues (h : SameValues o hE e s) :
    Canon.Skein.IsSignFunction o.toOther e ↔
      (∀ K K' : Skein.FramedLink I M, K.IsotopicB K' → s K = s K') ∧
        (∀ K K₀ K₁, Skein.IsSkeinTriple o K K₀ K₁ → s K₀ = -s K ∧ s K₁ = -s K) ∧
        ∀ K K', Skein.IsTrivialUnion o K K' → s K' = s K := by
  have hrep : ∀ L, ∃ K, linkClassEquiv o hE (Canon.LinkClass.mk L) =
      Quotient.mk (Skein.FramedLink.isotopySetoid I M) K := fun L => by
    obtain ⟨K, hK⟩ := Quotient.exists_rep (linkClassEquiv o hE (Canon.LinkClass.mk L))
    exact ⟨K, hK.symm⟩
  constructor
  · intro he
    refine ⟨fun K K' hK => ?_, fun K K₀ K₁ hK => ?_, fun K K' hK => ?_⟩
    · obtain ⟨L, hL⟩ := exists_linkClassEquiv_mk (o := o) (hE := hE) K
      rw [← h L K hL, ← h L K' (hL.trans (Quotient.sound hK))]
    · obtain ⟨L, hL⟩ := exists_linkClassEquiv_mk (o := o) (hE := hE) K
      obtain ⟨LA, hA⟩ := exists_linkClassEquiv_mk (o := o) (hE := hE) K₀
      obtain ⟨LB, hB⟩ := exists_linkClassEquiv_mk (o := o) (hE := hE) K₁
      obtain ⟨L', LA', LB', e₁, e₂, e₃, ht⟩ :=
        (isKauffmanTriple_iff o hE _ _ _).2 ⟨K, K₀, K₁, hL.symm, hA.symm, hB.symm, hK⟩
      rw [← h L' K (e₁ ▸ hL), ← h LA' K₀ (e₂ ▸ hA), ← h LB' K₁ (e₃ ▸ hB)]
      exact he.triple L' LA' LB' ht
    · obtain ⟨L, hL⟩ := exists_linkClassEquiv_mk (o := o) (hE := hE) K
      obtain ⟨L₁, hL₁⟩ := exists_linkClassEquiv_mk (o := o) (hE := hE) K'
      obtain ⟨L', L₁', e₁, e₂, ht⟩ :=
        (isTrivialCircleExtension_iff o hE _ _).2 ⟨K, K', hL.symm, hL₁.symm, hK⟩
      rw [← h L' K (e₁ ▸ hL), ← h L₁' K' (e₂ ▸ hL₁)]
      exact he.circle L' L₁' ht
  · rintro ⟨-, hs, hs'⟩
    refine ⟨fun L L' hL => ?_, fun L LA LB hL => ?_, fun L L' hL => ?_⟩
    · obtain ⟨K, hK⟩ := hrep L
      rw [h L K hK, h L' K ((congrArg _ (Quotient.sound hL).symm).trans hK)]
    · obtain ⟨K, K₀, K₁, hK, hK₀, hK₁, ht⟩ :=
        (isKauffmanTriple_iff o hE _ _ _).1 ⟨L, LA, LB, rfl, rfl, rfl, hL⟩
      rw [h L K hK.symm, h LA K₀ hK₀.symm, h LB K₁ hK₁.symm]
      exact hs K K₀ K₁ ht
    · obtain ⟨K, K', hK, hK', hu⟩ :=
        (isTrivialCircleExtension_iff o hE _ _).1 ⟨L, L', rfl, rfl, hL⟩
      rw [h L K hK.symm, h L' K' hK'.symm]
      exact hs' K K' hu

variable (hE)

/-- **The sign functions of the proofs** are the products of a given official one with the complex
functions of the class of a framed link in the first homology with coefficients `ℤ/2`. -/
theorem isSignFunction_iff_exists [ConnectedSpace M] {t : Skein.FramedLink I M → ℤˣ}
    (ht : SkeinSign.IsSignFunction o t) (x : M) (e : Canon.FramedLink I M → ℂ) :
    Canon.Skein.IsSignFunction o.toOther e ↔ ∃ g : Skein.ModTwoClass M x → ℂ,
      SameValues o hE e fun K => ((t K : ℤ) : ℂ) * g (K.modTwoClass x) := by
  constructor
  · intro he
    obtain ⟨s, h⟩ := exists_sameValues (o := o) (hE := hE) he.isotopic
    obtain ⟨h₁, h₂, h₃⟩ := (isSignFunction_iff_of_sameValues h).1 he
    obtain ⟨g, hg⟩ := SkeinSign.exists_eq_modTwoClass (f := fun K => ((t K : ℤ) : ℂ) * s K) o hE x
      (fun K K' hK => by rw [h₁ K K' hK, ht.eq_of_isotopic K K' hK])
      (fun K K₀ K₁ hK => by
        rw [(h₂ K K₀ K₁ hK).1, (h₂ K K₀ K₁ hK).2, (ht.eq_neg_of_smoothing K K₀ K₁ hK).1,
          (ht.eq_neg_of_smoothing K K₀ K₁ hK).2]
        simp)
      (fun K K' hK => by rw [h₃ K K' hK, ht.eq_of_trivialUnion K K' hK])
    refine ⟨g, fun L K hL => ?_⟩
    beta_reduce
    rw [h L K hL, ← hg, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, Int.cast_one, one_mul]
  · rintro ⟨g, h⟩
    refine (isSignFunction_iff_of_sameValues h).2 ⟨fun K K' hK => ?_, fun K K₀ K₁ hK => ?_,
      fun K K' hK => ?_⟩
    · rw [ht.eq_of_isotopic K K' hK, Skein.FramedLink.modTwoClass_eq_of_isotopic hK x]
    · obtain ⟨e₀, e₁⟩ := Skein.FramedLink.modTwoClass_skeinTriple hK x
      rw [(ht.eq_neg_of_smoothing K K₀ K₁ hK).1, (ht.eq_neg_of_smoothing K K₀ K₁ hK).2, e₀, e₁]
      simp
    · rw [ht.eq_of_trivialUnion K K' hK, Skein.FramedLink.modTwoClass_trivialUnion hK x]

variable (o)

/-- **The official sign functions** are the functions with the values `1` and `-1` that are
multiplicative for disjoint unions and have the values of a sign function of the proofs. -/
theorem isSignFunction_official_iff_exists (s : Skein.FramedLink I M → ℤˣ) :
    SkeinSign.IsSignFunction o s ↔
      (∃ e, Canon.Skein.IsSignFunction o.toOther e ∧ SameValues o hE e fun K => ((s K : ℤ) : ℂ)) ∧
        ∀ K K' K'' : Skein.FramedLink I M, Disjoint (K : Set M) (K' : Set M) →
          (K'' : Set M) = (K : Set M) ∪ (K' : Set M) → s K'' = s K * s K' := by
  have key (u v : ℤˣ) : ((u : ℤ) : ℂ) = ((v : ℤ) : ℂ) ↔ u = v := by
    rw [Int.cast_inj, Units.val_inj]
  have key' (u v : ℤˣ) : ((u : ℤ) : ℂ) = -((v : ℤ) : ℂ) ↔ u = -v := by
    rw [← key, Units.val_neg, Int.cast_neg]
  constructor
  · intro hs
    obtain ⟨e, h⟩ := exists_sameValues_official (o := o) (hE := hE) (s := fun K => ((s K : ℤ) : ℂ))
      fun K K' hK => (key _ _).2 (hs.eq_of_isotopic K K' hK)
    exact ⟨⟨e, (isSignFunction_iff_of_sameValues h).2
      ⟨fun K K' hK => (key _ _).2 (hs.eq_of_isotopic K K' hK),
        fun K K₀ K₁ hK => (hs.eq_neg_of_smoothing K K₀ K₁ hK).imp (key' _ _).2 (key' _ _).2,
        fun K K' hK => (key _ _).2 (hs.eq_of_trivialUnion K K' hK)⟩, h⟩, hs.eq_mul_of_union⟩
  · rintro ⟨⟨e, he, h⟩, hu⟩
    obtain ⟨h₁, h₂, h₃⟩ := (isSignFunction_iff_of_sameValues h).1 he
    exact ⟨fun K K' hK => (key _ _).1 (h₁ K K' hK),
      fun K K₀ K₁ hK => (h₂ K K₀ K₁ hK).imp (key' _ _).1 (key' _ _).1,
      fun K K' hK => (key _ _).1 (h₃ K K' hK), hu⟩

end Published2.Links.Skein
