/-
The index of a split triangle.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.AppendIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.SplitTriple
import Canon.Lemmas.FloerAnalysis.OneHandle.MappedDisc

/-!
# The index of a split triangle

A triangle of a block that splits into a triangle of the piece and one of the further circles has
as index the sum of their indices.

## Main results

* `FloerTheory.BorderedUniqueness.IsSplitTriple.isTriangleIndex_of_split`: the sum.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d m : ℕ} {e : OpenPartialHomeomorph S S'} {U : Set S'}
  {a b c : Fin d → Circle → S} {A B C : Fin (d + m) → Circle → S'}
  {α β γ : Fin m → Circle → S'}
  {J : ℂ → ∀ x : SymmetricProductSpace S' (d + m),
      TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x}
  {x₁ y₁ v₁ : SymmetricProductSpace S d} {x₂ y₂ v₂ : SymmetricProductSpace S' m}
  {u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' m)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + m))}

/-- **The index of a split triangle** is the sum of the indices of its parts. -/
theorem IsSplitTriple.isTriangleIndex_of_split
    (h : IsSplitTriple e U a b c A B C α β γ J)
    (hm : ∀ z, (u₁ z, u₂ z) ∈ blockPairs e U) (hu : ∀ z, gluePair e (u₁ z, u₂ z) = u z)
    (hW₁ : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x₁ y₁ v₁ u₁)
    (hW₂ : IsWhitneyTriangle (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      x₂ y₂ v₂ u₂)
    (hW : IsWhitneyTriangle (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
      (gluePair e (x₁, x₂)) (gluePair e (y₁, y₂)) (gluePair e (v₁, v₂)) u)
    {μ₁ μ₂ : ℤ}
    (h₁ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) (Quot.mk _ ⟨u₁, hW₁⟩ :
      TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x₁ y₁ v₁) μ₁)
    (h₂ : IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) (Quot.mk _ ⟨u₂, hW₂⟩ :
      TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x₂ y₂ v₂) μ₂) :
    IsTriangleIndex (range ∘ A) (range ∘ B) (range ∘ C) (Quot.mk _ ⟨u, hW⟩ :
      TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
        (gluePair e (x₁, x₂)) (gluePair e (y₁, y₂)) (gluePair e (v₁, v₂))) (μ₁ + μ₂) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  have : IsManifold 𝓘(ℂ, Fin m → ℂ) 1 (SymmetricProductSpace S' m) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨ha, hb, hc, hab, hbc, hac⟩ := h.familiesR
  obtain ⟨hα, hβ, hγ, hαβ, hβγ, hαγ⟩ := h.familiesL
  obtain ⟨ν₁, hν₁, -⟩ := Polygon.exists_triangleIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc hab hbc hac (ContinuousMap.HomotopicWith.refl u₁ hW₁)
  obtain ⟨ν₂, hν₂, -⟩ := Polygon.exists_triangleIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    hα hβ hγ hαβ hβγ hαγ (ContinuousMap.HomotopicWith.refl u₂ hW₂)
  obtain rfl := (Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac
    (Quot.mk _ ⟨u₁, hW₁⟩ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) x₁ y₁ v₁)).unique h₁ ⟨u₁, hW₁, rfl, hν₁⟩
  obtain rfl := (Polygon.existsUnique_isTriangleIndex hα hβ hγ hαβ hβγ hαγ
    (Quot.mk _ ⟨u₂, hW₂⟩ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β))
      (torus (range ∘ γ)) x₂ y₂ v₂)).unique h₂ ⟨u₂, hW₂, rfl, hν₂⟩
  -- the vertices
  have hs₁ : ∀ z, ∀ p ∈ points (u₁ z), p ∈ e.source := fun z => (hm z).1
  have hs₂ : ∀ z, ∀ p ∈ points (u₂ z), p ∈ U := fun z => (hm z).2
  have hx₁ : ∀ p ∈ points x₁, p ∈ e.source := hW₁.1 ⟨-Complex.I, by simp⟩ rfl ▸ hs₁ _
  have hy₁ : ∀ p ∈ points y₁, p ∈ e.source := hW₁.2.1 ⟨-1, by simp⟩ rfl ▸ hs₁ _
  have hv₁ : ∀ p ∈ points v₁, p ∈ e.source := hW₁.2.2.1 ⟨Complex.I, by simp⟩ rfl ▸ hs₁ _
  have hx₂ : ∀ p ∈ points x₂, p ∈ U := hW₂.1 ⟨-Complex.I, by simp⟩ rfl ▸ hs₂ _
  have hy₂ : ∀ p ∈ points y₂, p ∈ U := hW₂.2.1 ⟨-1, by simp⟩ rfl ▸ hs₂ _
  have hv₂ : ∀ p ∈ points v₂, p ∈ U := hW₂.2.2.1 ⟨Complex.I, by simp⟩ rfl ▸ hs₂ _
  -- the first part on the surface
  set u₁' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d) :=
    ⟨fun z => Stab.mapPoints d e (u₁ z),
      (Stab.mapPoints d e).continuousOn.comp_continuous u₁.continuous hs₁⟩
  obtain ⟨Φ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΦ, e1, e2, e3, e4, e5, e6, hμ⟩ :=
    hasTriangleIndex_inter e.open_source hs₁ hx₁ hy₁ hv₁ hν₁
  have hsubS : ∀ {f : Fin d → Circle → S} (i : Fin d), (range ∘ f) i ∩ e.source ⊆ e.source :=
    fun _ => inter_subset_right
  have hmapped : HasTriangleIndex SymmetricProductSpace.mk
      (fun i => e '' (range (a i) ∩ e.source)) (fun i => e '' (range (b i) ∩ e.source))
      (fun i => e '' (range (c i) ∩ e.source)) (Stab.mapPoints d e x₁) (Stab.mapPoints d e y₁)
      (Stab.mapPoints d e v₁) u₁' μ₁ :=
    ⟨_, ϑa, ϑb, ϑc, Θx, Θy, Θv,
      OneHandle.isTrivialization_mapped h.contMDiffOn h.contMDiffOn_symm hs₁ (fun _ => rfl) hΦ,
      OneHandle.isBoundaryAngle_mapped h.contMDiffOn h.contMDiffOn_symm (fun _ => rfl) hsubS
        (fun _ => mapsTo_image e _) e1,
      OneHandle.isBoundaryAngle_mapped h.contMDiffOn h.contMDiffOn_symm (fun _ => rfl) hsubS
        (fun _ => mapsTo_image e _) e2,
      OneHandle.isBoundaryAngle_mapped h.contMDiffOn h.contMDiffOn_symm (fun _ => rfl) hsubS
        (fun _ => mapsTo_image e _) e3,
      OneHandle.isCornerAngle_mapped h.contMDiffOn h.contMDiffOn_symm hsubS
        (fun _ => mapsTo_image e _) (fun _ => mapsTo_image e _) e4,
      OneHandle.isCornerAngle_mapped h.contMDiffOn h.contMDiffOn_symm hsubS
        (fun _ => mapsTo_image e _) (fun _ => mapsTo_image e _) e5,
      OneHandle.isCornerAngle_mapped h.contMDiffOn h.contMDiffOn_symm hsubS
        (fun _ => mapsTo_image e _) (fun _ => mapsTo_image e _) e6, hμ⟩
  have hsum := hasTriangleIndex_appendTuple e.open_target h.isOpen h.disjointU (u₁ := u₁')
    (u₂ := u₂) (u := u) (fun z => (hu z).symm)
    (fun z => (Stab.mapPoints d e).map_source (hs₁ z)) hs₂ hmapped
    (hasTriangleIndex_inter h.isOpen hs₂ hx₂ hy₂ hv₂ hν₂)
  -- into the families
  obtain ⟨Za, ⟨πa, ha₁, ha₂⟩, -, -, -⟩ := h.exists_lower
  obtain ⟨Zb, ⟨πb, hb₁, hb₂⟩, -, -, -⟩ := h.exists_middle
  obtain ⟨Zc, ⟨πc, hc₁, hc₂⟩, -, -, -⟩ := h.exists_upper
  have hsub : ∀ {g : Fin d → Set S} {g' : Fin m → Set S'} {f : Fin (d + m) → Set S'}
      {π : Equiv.Perm (Fin (d + m))}, (∀ i, e '' (g i ∩ e.source) ⊆ f (π (Fin.castAdd m i))) →
      (∀ i, g' i ⊆ f (π (Fin.natAdd d i))) →
      ∀ i, (Fin.append (fun i => e '' (g i ∩ e.source)) (fun i => g' i ∩ U) ∘ π.symm) i ⊆ f i := by
    intro g g' f π h₁ h₂ i
    obtain ⟨i, rfl⟩ := π.surjective i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using h₁ j
    · simpa using inter_subset_left.trans (h₂ j)
  exact ⟨u, hW, rfl, hasTriangleIndex_mono (hsub ha₁ ha₂) (hsub hb₁ hb₂) (hsub hc₁ hc₂)
    (hasTriangleIndex_comp_perm₃ πa.symm πb.symm πc.symm hsum)⟩

end FloerTheory.BorderedUniqueness

end
