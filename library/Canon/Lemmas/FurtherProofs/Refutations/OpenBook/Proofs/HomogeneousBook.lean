/-
The class of an open book that agrees with that of another one.
-/
import Canon.FloerApplications.ContactIndependence
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.SpinClass
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.FrameImages
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TurnedChoice

/-!
# The class of an open book that agrees with another one

Let two open books of an integral homology sphere have images over the integers, under the maps of
their turned two-handles, that are one element of the hat group.  The image of the second is
homogeneous modulo `2 g' - 2`, for the genus `g'` of its pages.  So the triple of the first has a
homogeneous image modulo `2 g' - 2`.

## Main results

* `FurtherProofs.OpenBook.hasHomogeneousTriple_of_eq`: the statement above.
-/

open scoped Manifold ContDiff Polynomial ENNReal
open Set Function FloerAnalysis HeegaardFloer StatementNotions FurtherProofs.ContactClass
open FarFloer.ContactIndependence
open FloerTheory.TriangleEdges (triple tripleData)

noncomputable section

namespace FurtherProofs.OpenBook

/-- The map of chains that sends each generator to itself, from a set to a larger one. -/
theorem levelMap_inclusion {A : Type*} [DecidableEq A] {G G' : Set A} (h : G ⊆ G') (L : Set ℤ) :
    levelMap (fun (x : G) (y : G') (k : ℤ) => if x.1 = y.1 ∧ k = 0 then (1 : ℤ) else 0) L =
      Finsupp.lmapDomain ℤ ℤ (Prod.map (inclusion h) id) := by
  refine Finsupp.lhom_ext fun p r => ?_
  rw [levelMap, Finsupp.linearCombination_single,
    finsum_eq_single _ (Prod.map (inclusion h) id p) fun q hq => ?_]
  · simp
  · rw [if_neg fun e => hq (Prod.ext (Subtype.ext e.1.symm) (Subtype.ext (sub_eq_zero.1 e.2).symm)),
      Finsupp.single_zero]

/-- Homogeneous elements of one group, for two names of the generators. -/
theorem isHomogeneousModulo_iff_of_inclusion {A : Type*} [DecidableEq A] {G : Set A}
    (hG : G = univ) {L : Set ℤ} {c : A → A → ℤ → ℤ} {M : A → ℤ} {N : ℕ}
    {ι : levelHomology (fun x y : G => c x y) L →ₗ[ℤ[X]]
      levelHomology (fun x y : (univ : Set A) => c x y) L}
    (hι : InducesOnHomology (levelMap (fun (x : G) (y : (univ : Set A)) (k : ℤ) =>
      if x.1 = y.1 ∧ k = 0 then (1 : ℤ) else 0) L) ι)
    {h : levelHomology (fun x y : G => c x y) L} :
    IsHomogeneousModulo (fun x : (univ : Set A) => M x) N (ι h) ↔
      IsHomogeneousModulo (fun x : G => M x) N h := by
  subst hG
  obtain rfl := hι.unique (((levelMap_inclusion (subset_refl (univ : Set A)) L).trans
    (Finsupp.lmapDomain_id ℤ ℤ)) ▸ InducesOnHomology.id)
  rfl

variable {X : BasedThreeManifold}

section Summand

variable {s : X.SpinClass} {n : FloerVertex X .hat s} {o : n.diagram.Orientations}
  {h : integralGroup n o} {e : n.diagram.integralHomology o n.path .hat univ}

/-- Homogeneous elements of the one summand and of the total group. -/
theorem isHomogeneousModulo_iff_of_isInSummand (hs : n.diagram.spinGenerators s = univ)
    (he : IsOpenBookClass.IsInSummand n o h e) {M : n.diagram.Generator → ℤ} {N : ℕ} :
    IsHomogeneousModulo (c := diskCoefficient o n.path univ)
        (fun x : (univ : Set n.diagram.Generator) => M x) N e ↔
      IsHomogeneousModulo (c := diskCoefficient o n.path (n.diagram.spinGenerators s))
        (fun x : n.diagram.spinGenerators s => M x) N h := by
  classical
  obtain ⟨ι, hι, rfl⟩ := he
  exact isHomogeneousModulo_iff_of_inclusion (L := Flavour.hat.levels) (c := fun x y k =>
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ n.diagram.lower)
      (range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1 y.1
      (fun φ O => CoherentOrientation.diskSign o (x := x) (y := y) n.path φ O) k) hs hι

end Summand

/-- A map of the total groups, read on the elements of a smaller set of generators. -/
theorem inducesOnHomology_comp_inclusion {A B : Type*} [DecidableEq A] {G : Set A} {L : Set ℤ}
    {cA : A → A → ℤ → ℤ} {cB : B → B → ℤ → ℤ} {F : ↥(univ : Set A) → B → ℤ → ℤ}
    {f : levelHomology (fun x y : (univ : Set A) => cA x y) L →ₗ[ℤ[X]] levelHomology cB L}
    {ι : levelHomology (fun x y : G => cA x y) L →ₗ[ℤ[X]]
      levelHomology (fun x y : (univ : Set A) => cA x y) L}
    (hf : InducesOnHomology (levelMap F L) f)
    (hι : InducesOnHomology (levelMap (fun (x : G) (y : (univ : Set A)) (k : ℤ) =>
      if x.1 = y.1 ∧ k = 0 then (1 : ℤ) else 0) L) ι) :
    InducesOnHomology (levelMap (fun (x : G) y => F ⟨x, mem_univ _⟩ y) L) (f ∘ₗ ι) := by
  have := hf.comp hι
  rwa [levelMap_inclusion (subset_univ G), levelMap_comp_mapDomain] at this

/-- A map of the total groups, read on the elements of one summand. -/
theorem exists_map_summand {s : X.SpinClass} {n : FloerVertex X .hat s}
    {o : n.diagram.Orientations} {h : integralGroup n o}
    {e : n.diagram.integralHomology o n.path .hat univ} (he : IsOpenBookClass.IsInSummand n o h e)
    {B : Type*} {cB : B → B → ℤ → ℤ} {F : ↥(univ : Set n.diagram.Generator) → B → ℤ → ℤ}
    {f : n.diagram.integralHomology o n.path .hat univ →ₗ[ℤ[X]]
      levelHomology cB Flavour.hat.levels}
    (hf : InducesOnHomology (levelMap F Flavour.hat.levels) f) :
    ∃ g : integralGroup n o →ₗ[ℤ[X]] levelHomology cB Flavour.hat.levels,
      InducesOnHomology (levelMap (fun (x : n.diagram.spinGenerators s) y => F ⟨x, mem_univ _⟩ y)
        Flavour.hat.levels) g ∧ g h = f e := by
  classical
  obtain ⟨ι, hι, rfl⟩ := he
  exact ⟨f ∘ₗ ι, inducesOnHomology_comp_inclusion (A := n.diagram.Generator) (cA := fun x y k =>
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ n.diagram.lower)
      (range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1 y.1
      (fun φ O => CoherentOrientation.diskSign o (x := x) (y := y) n.path φ O) k) hf hι, rfl⟩

variable {K K' : Knot.Link (𝓡 3) X.carrier 1} {π π' : X.carrier → ℂ} {S : BindingSurgery X K π}
  {S' : BindingSurgery X K' π'} {s : X.SpinClass}
  {n n' : FloerVertex (⟨X.carrier, -X.orientation, X.basepoint⟩ : BasedThreeManifold) Flavour.hat s}
  {m : FloerVertex (⟨S.result.carrier, -S.result.orientation, S.result.basepoint⟩ :
    BasedThreeManifold) Flavour.hat S.canonicalClass}
  {m' : FloerVertex (⟨S'.result.carrier, -S'.result.orientation, S'.result.basepoint⟩ :
    BasedThreeManifold) Flavour.hat S'.canonicalClass}

/-- **The triple of an open book** whose image over the integers is that of a book with pages of
genus `g'` has a homogeneous image modulo `2 g' - 2`. -/
theorem hasHomogeneousTriple_of_eq [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hX : Manifold3.firstHomologyOrder X.carrier = 1) {g' : ℕ} (hg₀ : 2 ≤ g')
    (hS' : _root_.Surface.IsOfType ↥{q | S'.fibration q = 1} g' 0 0)
    (σ : TurnedTwoHandleTriple S.isTwoHandle m.diagram m.path n.diagram n.path)
    (σ' : TurnedTwoHandleTriple S'.isTwoHandle m'.diagram m'.path n'.diagram n'.path)
    {o₀ : m.diagram.Orientations} {o₀' : m'.diagram.Orientations} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} (ho : n.diagram.IsCanonicalOrientation o s)
    (ho' : n'.diagram.IsCanonicalOrientation o' s)
    (hp : Nonempty (m.diagram.integralHomology o₀ m.path Flavour.plus
      (m.diagram.spinGenerators S.canonicalClass) ≃+ ℤ))
    {f : m.diagram.integralHomology o₀ m.path Flavour.hat univ →ₗ[ℤ[X]]
      n.diagram.integralHomology o n.path Flavour.hat univ}
    {f' : m'.diagram.integralHomology o₀' m'.path Flavour.hat univ →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' n'.path Flavour.hat univ}
    (hf : IsIntegralTwoHandleMap σ o₀ o f) (hf' : IsIntegralTwoHandleMap σ' o₀' o' f')
    {c : integralGroup m o₀} {c' : integralGroup m' o₀'}
    (hc : m.diagram.IsHomogeneousGenerator o₀ m.path (m.diagram.spinGenerators S.canonicalClass) c)
    (hc' : m'.diagram.IsHomogeneousGenerator o₀' m'.path
      (m'.diagram.spinGenerators S'.canonicalClass) c')
    {a : m.diagram.integralHomology o₀ m.path Flavour.hat univ}
    {a' : m'.diagram.integralHomology o₀' m'.path Flavour.hat univ}
    (ha : IsOpenBookClass.IsInSummand m o₀ c a) (ha' : IsOpenBookClass.IsInSummand m' o₀' c' a')
    {h : integralGroup n o} {h' : integralGroup n' o'}
    (hh : IsOpenBookClass.IsInSummand n o h (f a))
    (hh' : IsOpenBookClass.IsInSummand n' o' h' (f' a'))
    (e : SignedFloerLimit.of n o h = SignedFloerLimit.of n' o' h') :
    HasHomogeneousTriple (triple σ.toTripleData (pos_of_turnedTwoHandle σ)) 0 0 1 2 (2 * g' - 2)
      (m.diagram.spinGenerators S.canonicalClass) := by
  have hI := isIntegralHomologySphere_of_order hX
  have hR := FloerTheory.InvolutiveCobordism.isRationalHomologySphere hI
  have ht := hasTorsionChernClass_of_isRationalHomologySphere (-X.orientation) hR s
  obtain ⟨hone⟩ := FloerTheory.InvolutiveCobordism.nonempty_unique_spinClass X hI
  have hG (n : FloerVertex (⟨X.carrier, -X.orientation, X.basepoint⟩ : BasedThreeManifold)
      Flavour.hat s) : n.diagram.spinGenerators s = univ := eq_univ_of_forall fun x => by
    obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators n.diagram x
    exact (hone.uniq t).trans (hone.uniq s).symm ▸ ht
  obtain ⟨M, hM⟩ := GaugeAnalysis.exists_isRelativeGrading n.diagram s
  obtain ⟨M', hM'⟩ := GaugeAnalysis.exists_isRelativeGrading n'.diagram s
  have hreg (n : FloerVertex (⟨X.carrier, -X.orientation, X.basepoint⟩ : BasedThreeManifold)
    Flavour.hat s) (hd : 0 < n.diagram.genus + 1 - 1) :=
      FloerTheory.GenericPaths.isRegular_of_mem hd n.mem_generic
  obtain ⟨Q, oβ, oγ, θ, τ, L, hQ, hθ, hL, hfL⟩ := exists_regularChoice σ
    (FloerTheory.GenericPaths.isRegular_of_mem (pos_of_turnedTwoHandle σ) m.mem_generic)
    (hreg n (pos_of_turnedTwoHandle' σ)) hf
  obtain ⟨Q', oβ', oγ', θ', τ', L', -, hθ', -, hfL'⟩ := exists_regularChoice σ'
    (FloerTheory.GenericPaths.isRegular_of_mem (pos_of_turnedTwoHandle σ') m'.mem_generic)
    (hreg n' (pos_of_turnedTwoHandle' σ')) hf'
  obtain ⟨g, hg, eg⟩ := exists_map_summand ha hfL
  obtain ⟨g', hg', eg'⟩ := exists_map_summand ha' hfL'
  have h1 := isHomogeneousModulo_genus σ' hX hg₀ hS' hθ' τ' hg' hc' (hG n').ge hM'
  have h2 := isHomogeneousModulo_of_eq ht ho' ho e.symm hM' hM
    ((isHomogeneousModulo_iff_of_isInSummand (hG n') hh').1 (eg' ▸ h1))
  exact hasHomogeneousTriple_of_integral σ hX hp (hG n ▸ hM) hQ hθ hL τ hg hc
    (eg ▸ (isHomogeneousModulo_iff_of_isInSummand (hG n) hh).2 h2)

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
