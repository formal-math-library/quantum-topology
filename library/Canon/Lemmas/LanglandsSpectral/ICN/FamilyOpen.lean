import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.LanglandsSpectral.ICN.FamilyVertices
import Mathlib.Topology.Sets.Opens

/-!
# The part covered by the point of an object is open over ordinary algebras

Let a family classify the points of a left fibration over ordinary algebras.  If the primes of
each object seen along maps to targets of maps from a chosen object form an open set, the primes of
each point over an ordinary algebra seen from the point of that object form an open set, and this
set detects the part that point covers.

## Main results

* `LanglandsSpectral.exists_opens_coveredLocus_familyPoint`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] {r : C ⥤ CommAlgCat.{u} k}
  {W : Over (animatedAlgebras k : SSet.{u + 1})}
  {f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ W}

/-- The primes of an object seen along maps to targets of maps from a chosen object. -/
def seenPrimes (r : C ⥤ CommAlgCat.{u} k) (c₀ c : C) : Set (PrimeSpectrum (r.obj c)) :=
  {q | ∃ (c' : C) (m : c ⟶ c') (_ : c₀ ⟶ c'),
    q ∈ Set.range (PrimeSpectrum.comap (r.map m).hom.toRingHom)}

/-- Primes pulled back along equal maps agree. -/
private theorem comap_congr {A B : CommAlgCat.{u} k} {φ ψ : A ⟶ B} (h : φ = ψ)
    (P : PrimeSpectrum B) :
    PrimeSpectrum.comap φ.hom.toRingHom P = PrimeSpectrum.comap ψ.hom.toRingHom P := by
  rw [h]

/-- Primes pull back along a composite in two steps. -/
private theorem comap_comp {A B D : CommAlgCat.{u} k} (φ : A ⟶ B) (ψ : B ⟶ D)
    (P : PrimeSpectrum D) : PrimeSpectrum.comap (φ ≫ ψ).hom.toRingHom P =
      PrimeSpectrum.comap φ.hom.toRingHom (PrimeSpectrum.comap ψ.hom.toRingHom P) :=
  rfl

/-- A composite lands in a set on spectra exactly when the second map lands in its preimage. -/
private theorem range_comap_comp_subset_iff {A B D : CommAlgCat.{u} k} (φ : A ⟶ B) (ψ : B ⟶ D)
    (V : Set (PrimeSpectrum A)) :
    Set.range (PrimeSpectrum.comap (φ ≫ ψ).hom.toRingHom) ⊆ V ↔
      Set.range (PrimeSpectrum.comap ψ.hom.toRingHom) ⊆
        PrimeSpectrum.comap φ.hom.toRingHom ⁻¹' V := by
  simp only [Set.range_subset_iff]
  rfl

/-- A prime seen on one side of a square is seen on the other. -/
private theorem comap_eq_of_square {A A' B B' D : CommAlgCat.{u} k} (α : A ≅ A') {φ : A' ⟶ B'}
    {χ : A ⟶ B} {β : B ⟶ B'} {ψ : A ⟶ D} {P : PrimeSpectrum D} {q : PrimeSpectrum B'}
    (hm : α.hom ≫ φ = χ ≫ β) (hq : PrimeSpectrum.comap φ.hom.toRingHom q =
      PrimeSpectrum.comap (α.inv ≫ ψ).hom.toRingHom P) :
    PrimeSpectrum.comap χ.hom.toRingHom (PrimeSpectrum.comap β.hom.toRingHom q) =
      PrimeSpectrum.comap ψ.hom.toRingHom P := by
  rw [← comap_comp, ← hm, comap_comp, hq, ← comap_comp, Iso.hom_inv_id_assoc]

/-- A prime seen through a chain of maps. -/
private theorem comap_of_steps {A A' B B' D E : CommAlgCat.{u} k} (i : A ⟶ A') (g : A' ⟶ B)
    (e : B ⟶ B') (e₁ : B' ⟶ D) (b : D ⟶ E) (q : PrimeSpectrum E) {Q : PrimeSpectrum B'}
    {P : PrimeSpectrum B} (h₁ : ∀ R, PrimeSpectrum.comap e₁.hom.toRingHom R = Q)
    (h : PrimeSpectrum.comap e.hom.toRingHom Q = P) :
    PrimeSpectrum.comap (i ≫ ((g ≫ e) ≫ e₁) ≫ b).hom.toRingHom q =
      PrimeSpectrum.comap (i ≫ g).hom.toRingHom P := by
  simp only [comap_comp, h₁, h]

/-- **A point under that of an object is covered exactly when its primes lie over seen primes.** -/
theorem mem_coveredLocus_iff_seenPrimes (hW : leftFibrations W.hom) (hf : IsFamilyEquivalence f)
    (hlift : ∀ (c : C) {R : CommAlgCat.{u} k} (φ : r.obj c ⟶ R),
      ∃ (c' : C) (m : c ⟶ c') (h : r.obj c' = R), r.map m ≫ eqToHom h = φ)
    (hiso : ∀ {c c' : C} (m : c ⟶ c'), IsIso (r.map m) → IsIso m)
    {c₀ c : C} {y : W.left _⦋0⦌}
    (g : Edge (familyPoint f c).pt y) :
    y ∈ coveredLocus (animatedAlgebras.piZero k) W.hom
        (fun _ : PUnit.{u + 2} ↦ (familyPoint f c₀).pt) ↔
      Set.range (PrimeSpectrum.comap ((familyPoint f c).ringIso.inv ≫
        pointMap (animatedAlgebras.piZero k) W.hom g).hom.toRingHom) ⊆ seenPrimes r c₀ c := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hW
  constructor
  · rintro hy _ ⟨P, rfl⟩
    obtain ⟨⟨⟩, x, e, d, Q, hQ⟩ := hy P
    obtain ⟨z, e₁, hz, hQ₁⟩ := exists_field_point hW x Q
    obtain ⟨c', hc', -, a, -⟩ := exists_familyPoint_edges hW hf z
    obtain ⟨g₁, ⟨t₁⟩⟩ := InfinityCat.exists_compStruct g e
    obtain ⟨g₂, ⟨t₂⟩⟩ := InfinityCat.exists_compStruct g₁ e₁
    obtain ⟨g₃, ⟨t₃⟩⟩ := InfinityCat.exists_compStruct g₂ a
    obtain ⟨d₂, -⟩ := InfinityCat.exists_compStruct d e₁
    obtain ⟨d₃, -⟩ := InfinityCat.exists_compStruct d₂ a
    obtain ⟨m, hm⟩ := exists_hom_of_familyPoint_edge hW hf hlift hiso g₃
    obtain ⟨n, -⟩ := exists_hom_of_familyPoint_edge hW hf hlift hiso d₃
    obtain ⟨q'⟩ : Nonempty (PrimeSpectrum (r.obj c')) := by
      have hK : IsField (r.obj c') := hc'.symm ▸ hz
      let := hK.toField
      exact ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
    refine ⟨c', m, n, q', ?_⟩
    let π := animatedAlgebras.piZero k
    have hmap : r.map m = (familyPoint f c).ringIso.inv ≫
        ((pointMap π W.hom g ≫ pointMap π W.hom e) ≫ pointMap π W.hom e₁) ≫
          pointMap π W.hom a ≫ (familyPoint f c').ringIso.hom := by
      rw [hm, AffineOpenPoints.pointMap_comp π W.hom t₁,
        AffineOpenPoints.pointMap_comp π W.hom t₂, ← Category.assoc (pointMap π W.hom g₂),
        AffineOpenPoints.pointMap_comp π W.hom t₃]
      rfl
    refine (comap_congr hmap q').trans ?_
    exact comap_of_steps _ _ _ _ _ q' hQ₁ hQ
  · intro h
    refine mem_coveredLocus_of_edge hW g fun P ↦ ?_
    obtain ⟨c', m, n, q', hq'⟩ := h ⟨P, rfl⟩
    refine ⟨⟨⟩, (familyPoint f c').pt, familyEdge f m, familyEdge f n,
      PrimeSpectrum.comap (familyPoint f c').ringIso.hom.hom.toRingHom q', ?_⟩
    have hm : (familyPoint f c).ringIso.hom ≫ r.map m =
        pointMap (animatedAlgebras.piZero k) W.hom (familyEdge f m) ≫
          (familyPoint f c').ringIso.hom := by
      rw [← hom_familyEdge f m]
      exact Iso.hom_inv_id_assoc _ _
    exact comap_eq_of_square (familyPoint f c).ringIso hm hq'

/-- **The covered part is open at every point over an ordinary algebra** when the seen primes of
every object form open sets. -/
theorem exists_opens_coveredLocus_familyPoint (hW : leftFibrations W.hom)
    (hf : IsFamilyEquivalence f)
    (hlift : ∀ (c : C) {R : CommAlgCat.{u} k} (φ : r.obj c ⟶ R),
      ∃ (c' : C) (m : c ⟶ c') (h : r.obj c' = R), r.map m ≫ eqToHom h = φ)
    (hiso : ∀ {c c' : C} (m : c ⟶ c'), IsIso (r.map m) → IsIso m) {c₀ : C}
    (hopen : ∀ c, IsOpen (seenPrimes r c₀ c)) (z : DiscretePoint W.hom) :
    ∃ U : TopologicalSpace.Opens
        (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.hom z.pt)),
      ∀ (y : W.left _⦋0⦌) (e : Edge z.pt y),
        y ∈ coveredLocus (animatedAlgebras.piZero k) W.hom
            (fun _ : PUnit.{u + 2} ↦ (familyPoint f c₀).pt) ↔
          Set.range (PrimeSpectrum.comap
            (pointMap (animatedAlgebras.piZero k) W.hom e).hom.toRingHom) ⊆ U := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hW
  obtain ⟨c, -, ⟨a⟩, -⟩ := exists_familyPoint_edges hW hf z
  let β := (familyPoint f c).ringIso.inv ≫ pointMap (animatedAlgebras.piZero k) W.hom a
  refine ⟨⟨PrimeSpectrum.comap β.hom.toRingHom ⁻¹' seenPrimes r c₀ c,
    (hopen c).preimage (PrimeSpectrum.continuous_comap _)⟩, fun y e ↦ ?_⟩
  obtain ⟨g, ⟨t⟩⟩ := InfinityCat.exists_compStruct a e
  rw [mem_coveredLocus_iff_seenPrimes hW hf hlift hiso g,
    ← AffineOpenPoints.pointMap_comp (animatedAlgebras.piZero k) W.hom t, ← Category.assoc]
  exact range_comap_comp_subset_iff β _ _

end LanglandsSpectral

end
