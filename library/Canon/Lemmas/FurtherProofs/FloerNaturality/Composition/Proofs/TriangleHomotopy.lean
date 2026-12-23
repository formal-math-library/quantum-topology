/-
Counts of triangles with the same regular paths at the vertices are homotopic.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.FamilyHomotopy
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinChain
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleSplice
import Canon.Lemmas.FurtherProofs.FloerNaturality.HomotopicCoefficients

/-!
# Homotopies between counts of triangles

Coefficients that are, up to each multiplicity, counts of the triangles of regular families are
homotopic when the families have the same regular paths at the vertices.  Read at one corner of the
second pair that is a cycle, they give chain homotopic maps.

## Main results

* `FurtherProofs.FloerNaturality.IsTriangleCount.exists_isNullHomotopy`: the homotopy.
* `FurtherProofs.FloerNaturality.IsTriangleCount.areHomotopicCoefficients`: the maps at a cycle.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles HasFlavour)
open FurtherTheory.TriangleLevels (HasTriangleAntichain)
open FloerAnalysis.FlavourLevels (convolve HasDomainAntichain IsClassClosed restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {Δ : MultiAnalyticData D} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {m : Fin D.k} {J : Fin N → Fin N → D.PathOn} {G₁ : Set (D.Generator i j)}
  {G₂ : Set (D.Generator j l)} {G₃ : Set (D.Generator i l)}
  {c c' : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2}
  (hc : IsTriangleCount Δ p m J G₁ G₂ G₃ c) (hc' : IsTriangleCount Δ p m J G₁ G₂ G₃ c')
  (hp : 2 < p) (hp' : p ≠ ⊤) (hk : D.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hJij : Δ.IsRegularPath p i j hij (J i j)) (hJjl : Δ.IsRegularPath p j l hjl (J j l))
  (hJil : Δ.IsRegularPath p i l hil (J i l))
  (h₁ : HasDomainAntichain (D.pair i j hij) G₁) (h₁' : IsClassClosed (D.pair i j hij) G₁)
  (h₂ : HasDomainAntichain (D.pair j l hjl) G₂) (h₂' : IsClassClosed (D.pair j l hjl) G₂)
  (h₃ : HasDomainAntichain (D.pair i l hil) G₃) (h₃' : IsClassClosed (D.pair i l hil) G₃)
  (hanti : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, HasTriangleAntichain ∅ x y v)

include hc hc' hp hp' hk hJij hJjl hJil h₁ h₁' h₂ h₂' h₃ h₃' hanti

/-- **Counts of triangles are homotopic** when the paths at the vertices are the same and regular. -/
theorem IsTriangleCount.exists_isNullHomotopy :
    ∃ h, IsNullHomotopy m J G₁ G₂ G₃ (fun x y v n => c x y v n + c' x y v n) h := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  obtain ⟨K, hK, -⟩ := hc 0
  obtain ⟨h, hh⟩ := FurtherTheory.FloerNaturality.exists_isNullHomotopy hp hp' hk m hij hjl hil hJij
    hJjl hJil h₁ h₁' h₂ h₂' h₃ h₃' hanti hK hc
  obtain ⟨h', hh'⟩ := FurtherTheory.FloerNaturality.exists_isNullHomotopy hp hp' hk m hij hjl hil
    hJij hJjl hJil h₁ h₁' h₂ h₂' h₃ h₃' hanti hK hc'
  refine ⟨h + h', fun x y v n hne => ?_, fun x hx y hy v hv n => ?_⟩
  · by_cases h0 : h x y v n = 0
    · exact hh'.exists_class x y v n fun h0' => hne (by simp [h0, h0'])
    · exact hh.exists_class x y v n h0
  · have e₁ := convolve_add_right (a := discs m (J i j)) (fun x' v => h x' y v)
      (fun x' v => h' x' y v) x v n
    have e₂ := convolve_add_right (a := discs m (J j l)) (fun y' v => h x y' v)
      (fun y' v => h' x y' v) y v n
    have e₃ := convolve_add_left (b := discs m (J i l)) (fun x v' => h x y v')
      (fun x v' => h' x y v') x v n
    have e := hh.equation x hx y hy v hv n
    have e' := hh'.equation x hx y hy v hv n
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) e₁ e₂) e₃) rfl).trans ?_
    linear_combination e + e' - triangles m K x y v n * (CharTwo.two_eq_zero (R := ZMod 2))

/-- **The maps at a cycle are homotopic.**  At a corner `θ` of the second pair that is a cycle in
every multiplicity the two counts are homotopic coefficients, if for a flavour with negative levels
the non-negative classes of triangles of index `-1` have finitely many multiplicities. -/
theorem IsTriangleCount.areHomotopicCoefficients {f : Flavour} {θ : D.Generator j l} (hθ : θ ∈ G₂)
    (hcyc : ∀ y k, discs m (J j l) θ y k = 0)
    (hfin : (-1 : ℤ) ∈ f.levels → ∀ x ∈ G₁, ∀ v ∈ G₃, {n | ∃ ψ : D.TriClass x θ v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ (-1) ∧
      IsTriangleMultiplicity (D.w m) ψ n ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, IsTriangleMultiplicity q ψ k → 0 ≤ k}.Finite) :
    AreHomotopicCoefficients f (restrictCoeff (discs m (J i j)) G₁ G₁)
      (restrictCoeff (discs m (J i l)) G₃ G₃) (restrictCoeff (fun x v => c x θ v) G₁ G₃)
      (restrictCoeff (fun x v => c' x θ v) G₁ G₃) := by
  obtain ⟨h, hh⟩ := hc.exists_isNullHomotopy hc' hp hp' hk hij hjl hil hJij hJjl hJil h₁ h₁' h₂ h₂'
    h₃ h₃' hanti
  refine areHomotopicCoefficients_restrict (h := fun x v => h x θ v)
    (fun x y n hne => h₁' x y
      (FlavourLevels.nonempty_cls_of_count_ne_zero (D := D.pair i j hij) hne))
    (fun x y n hne => h₃' x y
      (FlavourLevels.nonempty_cls_of_count_ne_zero (D := D.pair i l hil) hne))
    ⟨fun x v n hn => ?_, fun hm x v => ?_⟩ fun x hx v hv n => ?_
  · by_contra hne
    obtain ⟨ψ, -, hψ, h0⟩ := hh.exists_class x.1 θ v.1 n hne
    exact hn.not_ge (h0 _ (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) n hψ)
  · exact (hfin hm x x.2 v v.2).subset fun n hn => hh.exists_class x.1 θ v.1 n hn
  · have e := hh.equation x hx θ hθ v hv n
    have e0 : convolve (discs m (J j l)) (fun y' v => h x y' v) θ v n = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun k _ => by
        rw [hcyc y k, zero_mul]
    rw [e0] at e
    linear_combination e

end FurtherProofs.FloerNaturality
