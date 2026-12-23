/-
The products on parts of a middle cluster algebra as restrictions of its product.
-/
import Canon.Lemmas.Cluster.Scattering.MiddleValues
import Canon.Lemmas.FurtherTheory.MiddleProduct.Fibre
import Canon.Lemmas.FurtherTheory.MiddleProduct.Restriction

/-!
# Middle cluster algebras and their subalgebras

The product of a middle cluster algebra is defined on the spans of all index sets out of which no
structure constant leads.  Here it is shown that these products are the restrictions of the one
product on the span of the whole index set `Θ`, the algebra of Gross, Hacking, Keel and Kontsevich.

## Main results

* `FurtherTheory.MiddleProduct.existsUnique_isMiddleProductPrin`: for the variety `A_prin`.
* `FurtherTheory.MiddleProduct.existsUnique_isMiddleProductA_iff`: for the fibres `A_t`.
* `FurtherTheory.MiddleProduct.existsUnique_isMiddleProductX`: for the variety `X`.
-/

open Cluster Cluster.ScatteringDiagram Finsupp

namespace FurtherTheory.MiddleProduct

section Restriction

variable {L k : Type*} [CommRing k] {Θ : Set L} {α : L → L → L → k → Prop}

/-- There is one product on all of `Θ`, and those on its parts are its restrictions. -/
theorem existsUnique_isRestrictedProduct
    (hα : ∀ {p q r c c'}, α p q r c → α p q r c' → c = c')
    (hΘ : ∃ M : LinearMap.BilinMap k (Θ →₀ k) (Θ →₀ k), IsRestrictedProduct Θ α M) :
    ∃! M : LinearMap.BilinMap k (Θ →₀ k) (Θ →₀ k),
      (∀ p q r : Θ, α p q r (M (single p 1) (single q 1) r)) ∧
        ∀ {S : Set L} (mul : LinearMap.BilinMap k (S →₀ k) (S →₀ k)),
          IsRestrictedProduct Θ α mul ↔ ∃ hS : S ⊆ Θ, ∀ u v,
            mapDomain (Set.inclusion hS) (mul u v) =
              M (mapDomain (Set.inclusion hS) u) (mapDomain (Set.inclusion hS) v) := by
  obtain ⟨M, hM⟩ := hΘ
  refine ⟨M, ⟨hM.2.2, fun mul => restriction_iff mul M fun p q r c => ?_⟩, fun M' hM' => ?_⟩
  · have h : α p q r (mapDomain Subtype.val (M (single p 1) (single q 1)) r) := by
      by_cases hr : r ∈ Θ
      · rw [← show ((⟨r, hr⟩ : Θ) : L) = r from rfl, mapDomain_apply Subtype.val_injective]
        exact hM.2.2 p q ⟨r, hr⟩
      · rw [mapDomain_of_notMem_range _ _ (by simpa using hr)]
        exact hM.2.1 p q r hr
    exact ⟨fun hc => hα hc h, fun e => e ▸ h⟩
  · refine lhom_ext' fun p => LinearMap.ext_ring (lhom_ext' fun q => LinearMap.ext_ring ?_)
    ext r
    exact hα (hM'.1 p q r) (hM.2.2 p q r)

end Restriction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {k : Type*} [Field k] [CharZero k]
  {d : ι → ℕ+}

/-- **The middle cluster algebra of `A_prin`**: there is exactly one product on the vector space
with the basis `Θ` that has the structure constants as its coefficients, and the products in the
sense of `Cluster.ScatteringDiagram.IsMiddleProductPrin` are its restrictions to the spans of parts
of `Θ`. -/
theorem existsUnique_isMiddleProductPrin {B : Matrix ι ex ℤ}
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) {Θ : Set (ι ⊕ ι → ℤ)}
    (hΘ : Θ = {g | dualBasisPoint (Sum.elim d d) g ∈ 𝔇.thetaIndexSet h}) :
    ∃! M : LinearMap.BilinMap k (Θ →₀ k) (Θ →₀ k),
      (∀ p q r : Θ, 𝔇.HasStructureConstant (Sum.elim d d) (dualBasisPoint (Sum.elim d d) p.1)
        (dualBasisPoint (Sum.elim d d) q.1) (dualBasisPoint (Sum.elim d d) r.1)
          (M (single p 1) (single q 1) r)) ∧
        ∀ {S : Set (ι ⊕ ι → ℤ)} (mul : LinearMap.BilinMap k (S →₀ k) (S →₀ k)),
          𝔇.IsMiddleProductPrin h mul ↔ ∃ hS : S ⊆ Θ, ∀ u v,
            mapDomain (Set.inclusion hS) (mul u v) =
              M (mapDomain (Set.inclusion hS) u) (mapDomain (Set.inclusion hS) v) := by
  obtain ⟨_, M, hM, _⟩ := exists_isMiddleProductPrin h hΘ
  subst hΘ
  exact existsUnique_isRestrictedProduct (α := fun p q r => 𝔇.HasStructureConstant (Sum.elim d d)
    (dualBasisPoint _ p) (dualBasisPoint _ q) (dualBasisPoint _ r)) HasStructureConstant.unique
      ⟨M, hM⟩

/-- **The middle cluster algebra of `A_t`**: there is exactly one product on the vector space with
the basis `Θ` that has the structure constants as its coefficients, and the products in the sense of
`Cluster.ScatteringDiagram.IsMiddleProductA` are its restrictions to the spans of parts of `Θ`. -/
theorem existsUnique_isMiddleProductA_iff {B : Matrix ι ex ℤ}
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) (t : Representation k (Multiplicative (ι → ℤ)) k)
    (σ : (ι → ℤ) → ι → ℤ) {Θ : Set (ι → ℤ)}
    (hΘ : Θ = {g | dualBasisPoint (Sum.elim d d) (Sum.elim g 0) ∈ 𝔇.thetaIndexSet h}) :
    ∃! M : LinearMap.BilinMap k (Θ →₀ k) (Θ →₀ k),
      (∀ p q r : Θ, 𝔇.HasAStructureConstant h p.1 q.1 r.1 (M (single p 1) (single q 1) r) t σ) ∧
        ∀ {S : Set (ι → ℤ)} (mul : LinearMap.BilinMap k (S →₀ k) (S →₀ k)),
          𝔇.IsMiddleProductA h mul t σ ↔ ∃ hS : S ⊆ Θ, ∀ u v,
            mapDomain (Set.inclusion hS) (mul u v) =
              M (mapDomain (Set.inclusion hS) u) (mapDomain (Set.inclusion hS) v) := by
  subst hΘ
  obtain ⟨M, hM, -⟩ := existsUnique_isMiddleProductA h t σ
  refine existsUnique_isRestrictedProduct (α := fun p q r c =>
    𝔇.HasAStructureConstant h p q r c t σ) (fun hc hc' => ?_) ⟨M, hM⟩
  obtain ⟨β, hβ, -, rfl⟩ := hc
  obtain ⟨β', hβ', -, rfl⟩ := hc'
  rw [Finsupp.ext fun n => (hβ n).unique (hβ' n)]

/-- **The middle cluster algebra of `X`**: there is exactly one product on the vector space with the
basis `Θ` that has the structure constants as its coefficients, and the products in the sense of
`Cluster.ScatteringDiagram.IsMiddleProductX` are its restrictions to the spans of parts of `Θ`. -/
theorem existsUnique_isMiddleProductX (s : CoordinateSeed ι) (hd : ∀ i, s.d i = (d i : ℕ))
    (hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen) (P : Matrix ι ι ℤ)
    (hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i)
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) k}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) {Θ : Set (ι → ℤ)}
    (hΘ : Θ = {n | xTropicalPoint s d hd P hP n ∈ 𝔇.thetaIndexSet h}) :
    ∃! M : LinearMap.BilinMap k (Θ →₀ k) (Θ →₀ k),
      (∀ p q r : Θ, 𝔇.HasStructureConstant (Sum.elim d d) (xTropicalPoint s d hd P hP p)
        (xTropicalPoint s d hd P hP q) (xTropicalPoint s d hd P hP r)
          (M (single p 1) (single q 1) r)) ∧
        ∀ {S : Set (ι → ℤ)} (mul : LinearMap.BilinMap k (S →₀ k) (S →₀ k)),
          IsMiddleProductX s hd hex P hP 𝔇 h mul ↔ ∃ hS : S ⊆ Θ, ∀ u v,
            mapDomain (Set.inclusion hS) (mul u v) =
              M (mapDomain (Set.inclusion hS) u) (mapDomain (Set.inclusion hS) v) := by
  obtain ⟨_, M, hM, _⟩ := exists_isMiddleProductX s hd hex P hP h hΘ
  subst hΘ
  exact existsUnique_isRestrictedProduct (α := fun p q r => 𝔇.HasStructureConstant (Sum.elim d d)
    (xTropicalPoint s d hd P hP p) (xTropicalPoint s d hd P hP q) (xTropicalPoint s d hd P hP r))
      HasStructureConstant.unique ⟨M, hM⟩

end FurtherTheory.MiddleProduct
