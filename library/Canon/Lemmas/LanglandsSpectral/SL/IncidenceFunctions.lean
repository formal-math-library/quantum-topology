import Canon.LanglandsStatement.RanPrestack
import Canon.Lemmas.LanglandsSpectral.SL.CurveCuttingFunctions

/-!
# Functions that cut an incidence into agreements with the entries

A point in the union of the graphs of a tuple of points of a curve agrees after every map to a
field with one of the entries.  After localisation on the algebra of the tuple the agreement with
each entry is, on reduced algebras, the vanishing of one function, so agreement with a given set
of entries is the nilpotence of the product of their functions.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `LanglandsSpectral.Agrees`, `LanglandsSpectral.AgreesAmong`: agreement with entries.
* `LanglandsSpectral.agreesAmong_univ`: every incidence agrees among all entries.
* `LanglandsSpectral.exists_cuts_tuple`: the functions, on a cover of the algebra of a tuple.
* `LanglandsSpectral.agreesAmong_map_iff`: sets of entries.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  {R R' : CommAlgCat.{u} k}

/-- The point of an incidence is the entry with the given label. -/
def Agrees (p : (incidenceFunctor X ι).obj R) (l : ι) : Prop :=
  p.down.1.2 = p.down.1.1 l

/-- After every map to a field the point is an entry with a label in the given set. -/
def AgreesAmong (S : Set ι) (p : (incidenceFunctor X ι).obj R) : Prop :=
  ∀ K : CommAlgCat.{u} k, IsField K → ∀ ψ : R ⟶ K, ∃ l ∈ S,
    Agrees ((incidenceFunctor X ι).map ψ p) l

/-- Agreement among entries is kept by maps. -/
theorem AgreesAmong.map {S : Set ι} {p : (incidenceFunctor X ι).obj R} (h : AgreesAmong S p)
    (ψ : R ⟶ R') : AgreesAmong S ((incidenceFunctor X ι).map ψ p) := fun K hK χ => by
  rw [← Functor.map_comp_apply]
  exact h K hK (ψ ≫ χ)

/-- Agreement among more entries is weaker. -/
theorem AgreesAmong.mono {S S' : Set ι} (hS : S ⊆ S') {p : (incidenceFunctor X ι).obj R}
    (h : AgreesAmong S p) : AgreesAmong S' p := fun K hK ψ =>
  (h K hK ψ).imp fun _ hl => ⟨hS hl.1, hl.2⟩

/-- **Every incidence agrees among all entries.** -/
theorem agreesAmong_univ [IsSeparated X.hom] (p : (incidenceFunctor X ι).obj R) :
    AgreesAmong Set.univ p := fun K hK ψ => by
  let := hK.toField
  let q := (incidenceFunctor X ι).map ψ p
  obtain ⟨l, hl⟩ := q.down.2 (IsLocalRing.closedPoint K)
  refine ⟨l, trivial, Over.OverMorphism.ext ?_⟩
  have h : q.down.1.2.left ≫ X.hom = (q.down.1.1 l).left ≫ X.hom :=
    (Over.w q.down.1.2).trans (Over.w (q.down.1.1 l)).symm
  exact (Category.id_comp _).symm.trans (((comp_eq_iff_fromSpecResidueField_eq X.hom h K
    (𝟙 (Spec (CommRingCat.of K)))).2
      (hl.trans (congrArg (_ ≫ ·) (Category.id_comp (q.down.1.1 l).left)))).trans
        (Category.id_comp _))

/-- **Agreement among a finite set of entries is nilpotence of the product of their functions.** -/
theorem agreesAmong_map_iff {p : (incidenceFunctor X ι).obj R}
    {d : ι → R} (hd : ∀ (l : ι) (R' : CommAlgCat.{u} k) [IsReduced R'] (ψ : R ⟶ R'),
      Agrees ((incidenceFunctor X ι).map ψ p) l ↔ ψ.hom (d l) = 0) (S : Finset ι) (χ : R ⟶ R') :
    AgreesAmong (S : Set ι) ((incidenceFunctor X ι).map χ p) ↔
      IsNilpotent (χ.hom (∏ l ∈ S, d l)) := by
  refine ⟨fun h => nilpotent_iff_mem_prime.2 fun J hJ => ?_, fun h K hK ψ => ?_⟩
  · let K : CommAlgCat.{u} k := CommAlgCat.of k J.ResidueField
    have : IsReduced K := inferInstanceAs (IsReduced J.ResidueField)
    obtain ⟨l, hl, h'⟩ := h K (Field.toIsField J.ResidueField)
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R' J.ResidueField))
    rw [← Functor.map_comp_apply, hd] at h'
    rw [← Ideal.algebraMap_residueField_eq_zero, map_prod, map_prod]
    exact Finset.prod_eq_zero hl h'
  · let := hK.toField
    have hz := (h.map ψ.hom).eq_zero
    rw [map_prod, map_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨l, hl, h'⟩ := hz
    refine ⟨l, hl, ?_⟩
    rw [← Functor.map_comp_apply, hd]
    exact h'

/-- Agreement among entries of the incidence itself. -/
theorem agreesAmong_iff {p : (incidenceFunctor X ι).obj R} {d : ι → R}
    (hd : ∀ (l : ι) (R' : CommAlgCat.{u} k) [IsReduced R'] (ψ : R ⟶ R'),
      Agrees ((incidenceFunctor X ι).map ψ p) l ↔ ψ.hom (d l) = 0) (S : Finset ι) :
    AgreesAmong (S : Set ι) p ↔ IsNilpotent (∏ l ∈ S, d l) := by
  have h := agreesAmong_map_iff hd S (𝟙 R)
  rwa [Functor.map_id_apply] at h

/-- On a reduced algebra agreement with an entry is agreement among it alone. -/
theorem agrees_iff_agreesAmong_singleton [IsReduced R] {p : (incidenceFunctor X ι).obj R}
    {d : ι → R} (hd : ∀ (l : ι) (R' : CommAlgCat.{u} k) [IsReduced R'] (ψ : R ⟶ R'),
      Agrees ((incidenceFunctor X ι).map ψ p) l ↔ ψ.hom (d l) = 0) (l : ι) :
    Agrees p l ↔ AgreesAmong {l} p := by
  rw [← Finset.coe_singleton, agreesAmong_iff hd, Finset.prod_singleton, isNilpotent_iff_eq_zero]
  have h := hd l R (𝟙 R)
  rwa [Functor.map_id_apply] at h

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {ι : Type u} [Finite ι]

/-- **Functions cutting out the entries, on a cover of the algebra of a tuple.** -/
theorem exists_cuts_tuple {A : CommAlgCat.{u} k} (x : (tupleFunctor X ι).obj A) :
    ∃ (n : ℕ) (s c : Fin (n + 1) → A), ∑ j, c j * s j = 1 ∧
      ∀ j (R : CommAlgCat.{u} k) [IsReduced R] (φ : A ⟶ R), IsUnit (φ.hom (s j)) →
        ∀ p : (incidenceFunctor X ι).obj R,
          (incidenceTuple X ι).app R p = (tupleFunctor X ι).map φ x →
          ∃ d : ι → R, ∀ (l : ι) (R' : CommAlgCat.{u} k) [IsReduced R'] (ψ : R ⟶ R'),
            Agrees ((incidenceFunctor X ι).map ψ p) l ↔ ψ.hom (d l) = 0 := by
  have : Fintype ι := Fintype.ofFinite ι
  choose s hs hcut using exists_localisation_cutting_functions (A := A) X.hom
    (fun l => (x.down l).left) fun l => Over.w (x.down l)
  have htop : Ideal.span (Set.range s) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hs ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨T, c, hc⟩ : ∃ (T : Finset (Spec (CommRingCat.of A))) (c : T → A),
      ∑ j, c j * s j = 1 := by
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      ((Ideal.eq_top_iff_one _).1 htop)
    refine ⟨f.support, fun j => f j, ?_⟩
    rw [← hf, Finsupp.sum, ← Finset.sum_coe_sort f.support]
    rfl
  let e := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, Fin.cons 0 fun j => s (e j), Fin.cons 0 fun j => c (e j), ?_,
    Fin.cases ?_ fun j R _ φ hφ p hp => ?_⟩
  · rw [Fin.sum_univ_succ]
    simpa using (e.sum_comp fun j => c j * s j).trans hc
  · intro R _ φ hφ p _
    have : Subsingleton R := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (by simpa using hφ))
    refine ⟨0, fun l R' _ ψ => iff_of_true ?_ (map_zero _)⟩
    have h : (1 : R') = 0 := by rw [← map_one ψ.hom, Subsingleton.elim (1 : R) 0, map_zero]
    have : Subsingleton R' := subsingleton_of_zero_eq_one h.symm
    have : IsEmpty (specOver.obj R').unop.left :=
      inferInstanceAs (IsEmpty (PrimeSpectrum R'))
    exact Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)
  obtain ⟨d, -, hd⟩ := hcut (e j) R φ.hom hφ p.down.1.2.left (Over.w p.down.1.2) fun t => by
    obtain ⟨l, hl⟩ := p.down.2 t
    refine ⟨l, hl.trans ?_⟩
    rw [show p.down.1.1 = fun l => (specOver.map φ).unop ≫ x.down l from
      congrArg ULift.down hp]
    rfl
  refine ⟨d, fun l R' _ ψ => ?_⟩
  refine Iff.trans ?_ (hd l R' ψ.hom.toRingHom)
  have hl : ((incidenceFunctor X ι).map ψ p).down.1.1 l =
      (specOver.map ψ).unop ≫ (specOver.map φ).unop ≫ x.down l :=
    congrArg (fun t => (specOver.map ψ).unop ≫ t)
      (congrFun (congrArg ULift.down hp) l)
  exact ⟨fun h => congrArg CommaMorphism.left (h.trans hl),
    fun h => (Over.OverMorphism.ext h).trans hl.symm⟩

end LanglandsSpectral

end
