/-
Few linear functions decide which cocycles of a piece beside tori extend.
-/
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.CollarCocycle

/-!
# Cocycles of a piece beside tori

Let `P` be a closed piece of a space `M`, injective on fundamental groups, whose frontier consists
of finitely many tori with collars, each injective on fundamental groups.  For a homomorphism `f`
of the fundamental group of `M` to a finite group `G` the cocycles of the fundamental group of `P`
with values in the functions on `G` that extend to `M` are described by few linear equations:
their number, divided by the order of `G`, is as small as one likes as soon as `f` keeps
finitely many given elements different from `1`.

## Main results

* `Canon.ProfiniteBoundary.exists_finset_linearMap_extension`
-/

open Set Function FundamentalGroup Topology

namespace Canon.ProfiniteBoundary

variable {M ι ι' : Type} [TopologicalSpace M] {P : Set M} {h : ι → (Circle × Circle) × ℝ → M}

/-- **Cocycles of a piece beside tori.** Those that extend to cocycles which are coboundaries on
given commutative subgroups of the piece, and outside the piece, are given by few linear
equations. -/
theorem exists_finset_linearMap_extension [Finite ι] [Finite ι'] [PathConnectedSpace P]
    (ho : ∀ j, IsOpenEmbedding (h j))
    (hd : Pairwise fun i j => Disjoint (range (h i)) (range (h j)))
    (hhP : ∀ j p, h j p ∈ P ↔ 0 ≤ p.2) (hnh : ∀ x ∈ P, (∀ j, x ∉ range (h j)) → P ∈ 𝓝 x)
    (hP : IsClosed P) {x₀ : P}
    (hPi : Injective (map (⟨Subtype.val, continuous_subtype_val⟩ : C(P, M)) x₀))
    {e : ι → C(Circle × Circle, P)} (he : ∀ j k, (e j k : M) = h j (k, 0))
    (hei : ∀ j, Injective (map (e j) (1, 1)))
    {ψ : ι' → Multiplicative ℤ × Multiplicative ℤ →* FundamentalGroup P x₀}
    (hψ : ∀ i, Injective (ψ i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset (FundamentalGroup M x₀), 1 ∉ E ∧ ∀ {G : Type} [Group G] [Finite G]
      (f : FundamentalGroup M x₀ →* G), (∀ c ∈ E, f c ≠ 1) →
        ∃ (n : ℕ) (Φ : (FundamentalGroup P x₀ → G → ℝ) →ₗ[ℝ] Fin n → ℝ), n ≤ ε * Nat.card G ∧
          ∀ z, IsCocycle (f.comp (map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) z → Φ z = 0 →
            ∃ z' : FundamentalGroup M x₀ → G → ℝ, IsCocycle f z' ∧
              (∀ c, z' (map ⟨Subtype.val, continuous_subtype_val⟩ x₀ c) = z c) ∧
              (∀ i, IsCoboundaryOn f z'
                (range fun c => map ⟨Subtype.val, continuous_subtype_val⟩ x₀ (ψ i c))) ∧
              ∀ (y : ↥Pᶜ) (γ : Path (y : M) x₀), IsCoboundaryOn f z' (range fun ℓ =>
                fundamentalGroupMulEquivOfPath γ
                  (map ⟨Subtype.val, continuous_subtype_val⟩ y ℓ)) := by
  classical
  let γ : ∀ j, Path (e j (1, 1)) x₀ := fun j => PathConnectedSpace.somePath _ _
  let φ : ι ⊕ ι' → Multiplicative ℤ × Multiplicative ℤ →* FundamentalGroup P x₀ := Sum.elim
    (fun j => ((fundamentalGroupMulEquivOfPath (γ j)).toMonoidHom.comp (map (e j) (1, 1))).comp
      (torusEquiv 1 1).symm.toMonoidHom) ψ
  have hφ : ∀ j, Injective (φ j)
    | .inl j => ((fundamentalGroupMulEquivOfPath (γ j)).injective.comp (hei j)).comp
      (torusEquiv 1 1).symm.injective
    | .inr i => hψ i
  have ht : Subgroup.closure (range ![((.ofAdd 1, 1) : Multiplicative ℤ × Multiplicative ℤ),
      (1, .ofAdd 1)]) = ⊤ := by
    refine (Subgroup.eq_top_iff' _).2 fun ⟨a, b⟩ => ?_
    have h1 : (a, b) = ((.ofAdd 1, 1) : Multiplicative ℤ × Multiplicative ℤ) ^ a.toAdd *
        (1, .ofAdd 1) ^ b.toAdd := by
      refine Prod.ext ?_ ?_ <;> simp [← ofAdd_zsmul]
    rw [h1]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (mem_range_self (0 : Fin 2))) _)
      (zpow_mem (Subgroup.subset_closure (mem_range_self (1 : Fin 2))) _)
  obtain ⟨E, hE1, hE⟩ := exists_finset_linearMap_isCoboundaryOn (fun _ : ι ⊕ ι' => mul_comm)
    (fun _ => ht) (φ := φ) (fun j => infinite_range_of_injective (hφ j)) hε
  refine ⟨E.image (map ⟨Subtype.val, continuous_subtype_val⟩ x₀), fun h1 => ?_,
    fun {G} _ _ f hf => ?_⟩
  · obtain ⟨c, hc, hc1⟩ := Finset.mem_image.1 h1
    exact hE1 (hPi (hc1.trans (map_one _).symm) ▸ hc)
  · obtain ⟨n, Φ, hn, hΦ⟩ := hE (f.comp (map ⟨Subtype.val, continuous_subtype_val⟩ x₀))
      fun c hc => hf _ (Finset.mem_image_of_mem _ hc)
    refine ⟨n, Φ, hn, fun z hz h0 => ?_⟩
    obtain ⟨z', h1, h2, h3⟩ := hz.exists_extension_of_collars ho hd hhP hnh hP he fun j =>
      ⟨γ j, (hΦ z hz h0 (.inl j)).mono (range_subset_iff.2 fun ℓ => ⟨torusEquiv 1 1 ℓ, by
        simp [φ]⟩)⟩
    refine ⟨z', h1, h2, fun i => ?_, h3⟩
    obtain ⟨u, hu⟩ := hΦ z hz h0 (.inr i)
    refine ⟨u, ?_⟩
    rintro _ ⟨c, rfl⟩ x
    rw [h2]
    exact hu _ ⟨c, rfl⟩ x

end Canon.ProfiniteBoundary
