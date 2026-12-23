/-
Guards give the antichains that triangle maps with a torsion corner need.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.TopStrips

/-!
# Settings from guards

Let two families of circles of a multi-diagram be equivalent, with guards against their periodic
domains at the generators of the two pairs with a third family and at the torsion generators of the
two.  Then the discs and triangles with a torsion corner have all the antichains of domains that the
maps with a top generator in the corner need.

## Main results

* `FurtherProofs.FloerNaturality.isDiscSetting_of_hasDomainGuard`: discs.
* `FurtherProofs.FloerNaturality.isProductSetting_upper`,
  `FurtherProofs.FloerNaturality.isProductSetting_lower`: triangles.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {m : Fin D.k} {f : Flavour}

/-- **A guard of a pair is one of the pair in the other order.** -/
theorem hasDomainGuard_swap {B : AddSubgroup (D.Surface → ℤ)} {W : Set D.Surface} (hij : i ≠ j)
    {S : Set (D.Generator i j)} (h : HasDomainGuard D B W S) :
    HasDomainGuard D B W (swapGenerator ⁻¹' S : Set (D.Generator j i)) := by
  have hoff : offCurves (range ∘ D.curve i) (range ∘ D.curve j) =
      offCurves (range ∘ D.curve j) (range ∘ D.curve i) := congrArg compl (union_comm _ _)
  intro x hx φ n g P hP hμ hg hW hle
  refine h (swapGenerator x) hx (Duality.classEquiv φ) n g P hP ?_ (fun p hp k => ?_) hW hle
  · exact (Duality.hasClassMaslovIndex_classEquiv_iff
      (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve i) (D.transverse j i hij.symm) φ _).2 hμ
  · exact (Duality.hasClassMultiplicity_classEquiv_iff φ k).trans (hg p (hoff ▸ hp) k)

/-- A closed set of generators of a pair is one of the pair in the other order. -/
theorem isClassClosed_swap (hij : i ≠ j) {S : Set (D.Generator i j)}
    (h : IsClassClosed (D.pair i j hij) S) :
    IsClassClosed (D.pair j i hij.symm) (swapGenerator ⁻¹' S : Set (D.Generator j i)) :=
  fun x y ⟨φ⟩ => (h (swapGenerator y) (swapGenerator x) ⟨Duality.classEquiv φ⟩).symm

/-- **Non-negative classes of triangles of one index have finitely many multiplicities** at a
basepoint when comparable ones have one multiplicity there. -/
theorem finite_setOf_isTriangleMultiplicity (Δ : MultiAnalyticData D) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} (μ : ℤ)
    (h : ∀ (ψ ψ' : D.TriClass x y v) (n n' : ℤ),
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ' μ →
      IsTriangleMultiplicity (D.w m) ψ n → IsTriangleMultiplicity (D.w m) ψ' n' →
      (∀ q ∉ ⋃ a, familySet D.curve a, ∀ k k', IsTriangleMultiplicity q ψ k →
        IsTriangleMultiplicity q ψ' k' → k ≤ k') → n = n') :
    {n | ∃ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ∧
      IsTriangleMultiplicity (D.w m) ψ n ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, IsTriangleMultiplicity q ψ k → 0 ≤ k}.Finite := by
  classical
  have hoff := Δ.marked_finite_and_off
  have : Finite Δ.marked := hoff.1.to_subtype
  choose f hfc _ hf using fun ψ : D.TriClass x y v =>
    D.exists_triangleDomain_of_class hij hjl hil ψ
  refine Set.not_infinite.1 fun hinf => ?_
  choose ψ hμ hn hnn using fun r => (hinf.natEmbedding _ r).2
  let g : ℕ → Δ.marked → ℕ := fun r z => (f (ψ r) z).toNat
  have h0 : ∀ r (z : Δ.marked), ((g r z : ℕ) : ℤ) = f (ψ r) z := fun r z =>
    Int.toNat_of_nonneg (hnn r z (hoff.2 z z.2) _ ((hf _ _ (hoff.2 z z.2) _).2 rfl))
  obtain ⟨r, s, hrs, hle⟩ := wellQuasiOrdered_le (α := Δ.marked → ℕ) g
  refine hrs.ne ((hinf.natEmbedding _).injective (Subtype.ext
    (h (ψ r) (ψ s) _ _ (hμ r) (hμ s) (hn r) (hn s) fun q hq k k' hk hk' => ?_)))
  obtain ⟨z, hz, hzq⟩ := Δ.meetsEveryRegion q hq
  have hc : ∀ χ, f χ q = f χ z := fun χ => (isPreconnected_connectedComponentIn).constant
    ((hfc χ).mono (connectedComponentIn_subset _ _)) (mem_connectedComponentIn hq) hzq
  rw [(hf _ _ hq _).1 hk, (hf _ _ hq _).1 hk', hc, hc, ← h0 r ⟨z, hz⟩, ← h0 s ⟨z, hz⟩]
  exact Int.ofNat_le.2 (hle ⟨z, hz⟩)

/-- **Discs.**  A guard gives the antichains of domains of discs. -/
theorem isDiscSetting_of_hasDomainGuard {B : AddSubgroup (D.Surface → ℤ)} (hij : i ≠ j)
    {S : Set (D.Generator i j)} (hS : IsClassClosed (D.pair i j hij) S)
    (h : HasDomainGuard D B (range D.w) S) (h' : (-1 : ℤ) ∈ f.levels → HasDomainGuard D B ∅ S) :
    IsDiscSetting (D.pair i j hij) f S := by
  have hQ : (⋃ a, familySet D.curve a)ᶜ ⊆ offCurves (range ∘ D.curve i) (range ∘ D.curve j) :=
    fun p hp => FloerTheory.mem_offCurves_of_notMem (HasBlockGuard.notMem_range hp i)
      (HasBlockGuard.notMem_range hp j)
  exact ⟨hS, (h.hasLoopGuard hij).hasDomainAntichain hQ,
    fun hf => ((h' hf).hasLoopGuard hij).hasStrongDomainAntichain hQ⟩

variable {T : Set (Fin N)} (Δ : MultiAnalyticData D) (hk : D.k = 1) (hij : i ≠ j) (hjl : j ≠ l)
  (hil : i ≠ l) (hT : FurtherTheory.FloerNaturality.IsBlock D T) {S₁ : Set (D.Generator i j)}
  {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
  (h₃ : IsClassClosed (D.pair i l hil) S₃) (g₃ : HasBlockGuard D T (range D.w) S₃)
  (g₃' : (-1 : ℤ) ∈ f.levels → HasBlockGuard D T ∅ S₃)

include Δ hk hT h₃ g₃ g₃'

include hjl in
/-- **Triangles with a torsion corner at the second vertex.** -/
theorem isProductSetting_upper (hj : j ∈ T) (hl : l ∈ T)
    (h₁ : IsClassClosed (D.pair i j hij) S₁) (g₁ : HasBlockGuard D T (range D.w) S₁)
    (g₁' : (-1 : ℤ) ∈ f.levels → HasBlockGuard D T ∅ S₁)
    (g₂ : HasBlockGuard D T ∅ (torsionGenerators D m j l)) :
    IsProductSetting D m f .minus f S₁ (torsionGenerators D m j l) S₃ where
  ne := ⟨hij, hjl, hil⟩
  one := hk
  fst := isDiscSetting_of_hasDomainGuard hij h₁ g₁ g₁'
  snd := isDiscSetting_of_hasDomainGuard hjl (isClassClosed_torsionGenerators m hjl)
    (g₂.mono subset_rfl (empty_subset _) subset_rfl) fun _ => g₂
  top := isDiscSetting_of_hasDomainGuard hil h₃ g₃ g₃'
  triangles _ _ _ hy _ hv := g₃.hasTriangleAntichain hk m hij hjl hil hT hj hl hy hv
  finite hf μ _ _ _ hy _ hv := finite_setOf_isTriangleMultiplicity Δ hij hjl hil μ
    fun _ _ _ _ hμ hμ' hn hn' hle => (existsUnique_isTriangleMultiplicity
      (fun k => D.w_notMem_circle' m i k) (fun k => D.w_notMem_circle' m j k)
      (fun k => D.w_notMem_circle' m l k) _).unique
        ((g₃' hf).isTriangleMultiplicity_of_le hk m hij hjl hil hT hj hl hy hv hμ hμ'
          (fun _ h => absurd h (notMem_empty _)) (fun _ h => absurd h (notMem_empty _)) hle
          (D.w_notMem_familySet m) hn) hn'

include hij in
/-- **Triangles with a torsion corner at the first vertex.** -/
theorem isProductSetting_lower (hi : i ∈ T) (hj : j ∈ T)
    (h₂ : IsClassClosed (D.pair j l hjl) S₂) (g₂ : HasBlockGuard D T (range D.w) S₂)
    (g₂' : (-1 : ℤ) ∈ f.levels → HasBlockGuard D T ∅ S₂)
    (g₁ : HasBlockGuard D T ∅ (torsionGenerators D m i j)) :
    IsProductSetting D m .minus f f (torsionGenerators D m i j) S₂ S₃ where
  ne := ⟨hij, hjl, hil⟩
  one := hk
  fst := isDiscSetting_of_hasDomainGuard hij (isClassClosed_torsionGenerators m hij)
    (g₁.mono subset_rfl (empty_subset _) subset_rfl) fun _ => g₁
  snd := isDiscSetting_of_hasDomainGuard hjl h₂ g₂ g₂'
  top := isDiscSetting_of_hasDomainGuard hil h₃ g₃ g₃'
  triangles _ hx y hy v _ := hasTriangleAntichain_turn hjl hil.symm hij.symm
    (hasTriangleAntichain_turn hil.symm hij hjl.symm (HasBlockGuard.hasTriangleAntichain
      (x := swapGenerator v) (v := swapGenerator y) hk m hil.symm hij hjl.symm hT hi hj hx
      (hasDomainGuard_swap hjl g₂) hy))
  finite hf μ x hx y hy v _ := finite_setOf_isTriangleMultiplicity Δ hij hjl hil μ
    fun ψ ψ' n n' hμ hμ' hn hn' hle => by
      have hrot := fun (ψ : D.TriClass x y v) => (isTriangleIndex_rotateClass_iff
        (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
        (D.transverse i j hij) (D.transverse i l hil) (D.transverse j l hjl) (ψ := ψ) (μ := μ)).2
      have key := HasBlockGuard.isTriangleMultiplicity_of_le (x := swapGenerator v)
        (v := swapGenerator y) hk m hil.symm hij hjl.symm hT hi hj hx
        (hasDomainGuard_swap hjl (g₂' hf)) hy (hrot ψ hμ) (hrot ψ' hμ')
        (fun _ h => absurd h (notMem_empty _)) (fun _ h => absurd h (notMem_empty _))
        (fun q hq k k' h h' => hle q hq k k' (isTriangleMultiplicity_rotateClass_iff.1 h)
          (isTriangleMultiplicity_rotateClass_iff.1 h')) (D.w_notMem_familySet m)
        (isTriangleMultiplicity_rotateClass_iff.2 hn)
      exact (existsUnique_isTriangleMultiplicity (fun k => D.w_notMem_circle' m i k)
        (fun k => D.w_notMem_circle' m j k) (fun k => D.w_notMem_circle' m l k) ψ').unique
        (isTriangleMultiplicity_rotateClass_iff.1 key) hn'

end FurtherProofs.FloerNaturality
