import Canon.Lemmas.GeometricCanonicalBasis.SplitFlag

/-!
# Morphisms to schemes of stable flags from decompositions
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The image of the `s`-th matrix lies in the `r`-th step if `r ≤ s`. -/
theorem mulVec_mem_summandStep {R : Type*} [CommRing R] {m n : ℕ}
    (G : Fin m → Matrix (Fin n) (Fin n) R) {r : ℕ} {s : Fin m} (hs : r ≤ s) (v : Fin n → R) :
    (G s).mulVec v ∈ summandStep G r := by
  rw [← (Pi.basisFun R (Fin n)).sum_repr v, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [Matrix.mulVec_smul, Pi.basisFun_apply, Matrix.mulVec_single_one]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(s, a), hs, rfl⟩)

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {N n m : ℕ}

/-- A decomposition that is stable under a representation gives a morphism to a scheme of flags. -/
theorem exists_hom_flagScheme_of_idempotents {ν : Fin m → I → ℕ} (hν : ∀ i, ∑ r, ν r i = N)
    {T : Scheme.{u}} (x : T ⟶ repSpace out inn k fun _ => N)
    (G : I → Fin m → Matrix (Fin N) (Fin N) Γ(T, ⊤)) (hG : ∀ i, OrthogonalIdempotents (G i))
    (hrk : ∀ i t r, ((G i r).map (T.evaluation ⊤ t trivial)).rank = ν r i)
    (hst : ∀ h r, (∑ s with r ≤ s, G (inn h) s) * (pointMatrix x h : Matrix (Fin N) (Fin N) _) *
      G (out h) r = (pointMatrix x h : Matrix (Fin N) (Fin N) _) * G (out h) r) :
    ∃ y : T ⟶ flagScheme out inn k (fun _ => N) ν, y ≫ flagMap out inn k (fun _ => N) ν = x ∧
      ∀ i t r, (flagPoint y i).sub t r =
        summandStep (fun s => (G i s).map (T.presheaf.germ ⊤ t trivial)) r := by
  have hstable : IsStableFlag x fun i => splitFlag (hG i) (hrk i) (hν i) := by
    intro t r h v hv
    change v ∈ Submodule.span _ _ at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨s, a⟩, hs, rfl⟩ := hv
      let φ := (T.presheaf.germ ⊤ t trivial).hom.mapMatrix (m := Fin N)
      let X : Matrix (Fin N) (Fin N) Γ(T, ⊤) := pointMatrix x h
      have e : (∑ q with s ≤ q, φ (G (inn h) q)) * (φ X * φ (G (out h) s)) =
          φ X * φ (G (out h) s) := by
        rw [← map_mul, ← map_sum, ← map_mul, ← Matrix.mul_assoc]
        exact congrArg φ (hst h s)
      have e' : (φ X).mulVec ((φ (G (out h) s)).col a) =
          ∑ q with s ≤ q, (φ (G (inn h) q)).mulVec ((φ X * φ (G (out h) s)).col a) := by
        rw [← Matrix.sum_mulVec]
        exact congrArg (fun M : Matrix (Fin N) (Fin N) _ => M.col a) e.symm
      refine e'.symm ▸ Submodule.sum_mem _ fun q hq => ?_
      exact mulVec_mem_summandStep (fun s => φ (G (inn h) s))
        (le_trans hs (Finset.mem_filter.1 hq).2) _
    | zero => rw [Matrix.mulVec_zero]; exact zero_mem _
    | add v w _ _ hv hw => rw [Matrix.mulVec_add]; exact add_mem hv hw
    | smul c v _ hv => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hv
  obtain ⟨y, hy, hy'⟩ := hstable.exists_flagPoint_eq
  exact ⟨y, hy, fun i t r => by rw [hy']; rfl⟩

end ComparisonTheorems.GeometricCanonicalBasis
