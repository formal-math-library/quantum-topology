/-
A component of a space of conjugacy classes, from coordinates.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin

/-!
# Components of spaces of conjugacy classes

A class of homomorphisms that is open, closed and stable under conjugation, and has continuous
coordinates in a connected space which are complete invariants of conjugation, gives a connected
component of every space of conjugacy classes that contains it, homeomorphic to the space of the
coordinates.

## Main statements

* `GarsideBaxter.HigherTeichmuller.connectedComponent_conjClass`
-/

open FockGoncharov

namespace GarsideBaxter.HigherTeichmuller

variable {Γ G C : Type*} [Group Γ] [Group G] [TopologicalSpace G] [TopologicalSpace C]
  {P R : (Γ →* G) → Prop}

/-- A clopen class that meets a connected family contains the whole family. -/
lemma forall_of_isClopen [PreconnectedSpace C]
    (hR : IsClopen {f : RepSubspace (fun _ : Γ →* G => True) | ∃ ρ, R ρ ∧ ⇑ρ = f.1})
    (Φ : C → (Γ →* G)) (hΦ : Continuous fun c => (⇑(Φ c) : Γ → G)) {c₀ : C} (h₀ : R (Φ c₀))
    (c : C) : R (Φ c) := by
  have hc : Continuous fun c => (⟨Φ c, Φ c, trivial, rfl⟩ :
      RepSubspace fun _ : Γ →* G => True) := hΦ.subtype_mk _
  obtain h | h := isClopen_iff.mp (hR.preimage hc)
  · exact absurd ⟨Φ c₀, h₀, rfl⟩ (Set.eq_empty_iff_forall_notMem.mp h c₀)
  · obtain ⟨ρ, hρ, he⟩ := Set.eq_univ_iff_forall.mp h c
    rwa [DFunLike.coe_injective he] at hρ

/-- **A component of the space of conjugacy classes.**  Let `R` be clopen, stable under
conjugation and contained in `P`, and let `Φ`, `coord` be continuous with `coord ∘ Φ = id`, with
`coord` constant on conjugacy classes and every `ρ` of `R` conjugate to `Φ` of its coordinates.
Then the classes of `R` form the component of each of them, and it is homeomorphic to the space
of coordinates. -/
theorem connectedComponent_conjClass [ConnectedSpace C]
    (hR : IsClopen {f : RepSubspace (fun _ : Γ →* G => True) | ∃ ρ, R ρ ∧ ⇑ρ = f.1})
    (hconj : ∀ (ρ σ : Γ →* G) (g : G), (∀ γ, σ γ = g * ρ γ * g⁻¹) → R ρ → R σ)
    (hP : ∀ ρ, R ρ → P ρ) (Φ : C → (Γ →* G)) (hΦ : Continuous fun c => (⇑(Φ c) : Γ → G))
    (hΦR : ∀ c, R (Φ c)) (coord : RepSubspace R → C) (hcoord : Continuous coord)
    (hleft : ∀ c, coord ⟨Φ c, Φ c, hΦR c, rfl⟩ = c)
    (hinv : ∀ f f' : RepSubspace R,
      (∃ g : G, ∀ γ, f'.1 γ = g * f.1 γ * g⁻¹) → coord f' = coord f)
    (hright : ∀ f : RepSubspace R, ∃ g : G, ∀ γ, f.1 γ = g * Φ (coord f) γ * g⁻¹)
    (ρ : Γ →* G) (hρ : R ρ) :
    (∀ σ (h : P σ), conjClass σ h ∈ connectedComponent (conjClass (P := P) ρ (hP ρ hρ)) ↔ R σ) ∧
      Nonempty (connectedComponent (conjClass (P := P) ρ (hP ρ hρ)) ≃ₜ C) := by
  let s : Set (ConjClassSpace P) := {x | ∃ σ, ∃ h : P σ, R σ ∧ conjClass σ h = x}
  have hmem : ∀ σ (h : P σ), conjClass σ h ∈ s ↔ R σ := by
    refine fun σ h => ⟨?_, fun hσ => ⟨σ, h, hσ, rfl⟩⟩
    rintro ⟨τ, hτ, hτR, he⟩
    obtain ⟨g, hg⟩ := Quotient.exact he
    exact hconj τ σ g hg hτR
  have hpre : IsClopen (Quotient.mk (conjSetoid P) ⁻¹' s) := by
    convert hR.preimage (f := fun f : RepSubspace P =>
      (⟨f.1, f.2.choose, trivial, f.2.choose_spec.2⟩ : RepSubspace fun _ : Γ →* G => True))
      (continuous_subtype_val.subtype_mk _) using 1
    ext ⟨f, σ, h, rfl⟩
    refine (hmem σ h).trans ⟨fun hσ => ⟨σ, hσ, rfl⟩, ?_⟩
    rintro ⟨τ, hτ, he⟩
    rwa [DFunLike.coe_injective he] at hτ
  have hs : IsClopen s :=
    ⟨isQuotientMap_quotient_mk'.isClosed_preimage.mp hpre.1,
      isQuotientMap_quotient_mk'.isOpen_preimage.mp hpre.2⟩
  let F : C → s := fun c => ⟨conjClass (Φ c) (hP _ (hΦR c)), _, _, hΦR c, rfl⟩
  have hF : Continuous F :=
    (continuous_quotient_mk'.comp (hΦ.subtype_mk _)).subtype_mk _
  have hbij : Function.Bijective F := by
    refine ⟨fun c c' h => ?_, ?_⟩
    · obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val h)
      rw [← hleft c, ← hleft c']
      exact (hinv _ _ ⟨g, hg⟩).symm
    · rintro ⟨-, σ, h, hσ, rfl⟩
      obtain ⟨g, hg⟩ := hright ⟨σ, σ, hσ, rfl⟩
      exact ⟨_, Subtype.ext (Quotient.sound ⟨g, hg⟩)⟩
  have hopen : IsOpenMap F := by
    intro U hU
    obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp (hU.preimage hcoord)
    refine isOpen_induced_iff.mpr
      ⟨Quotient.mk (conjSetoid P) '' ((fun f => f.1) ⁻¹' V ∩ Quotient.mk _ ⁻¹' s), ?_, ?_⟩
    · refine isQuotientMap_quotient_mk'.isOpen_preimage.mp ?_
      convert (hV.preimage continuous_subtype_val).inter hpre.2 using 1
      refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
      rintro ⟨f, σ, h, rfl⟩ ⟨⟨f', τ, h', rfl⟩, ⟨hτV, hτs⟩, he⟩
      have hσ : R σ := by
        refine (hmem σ h).mp ?_
        exact Eq.subst (motive := fun x : ConjClassSpace P => x ∈ s) he hτs
      have hτ : R τ := (hmem τ h').mp hτs
      obtain ⟨g, hg⟩ := Quotient.exact he
      refine ⟨?_, (hmem σ h).mpr hσ⟩
      have h1 : coord ⟨τ, τ, hτ, rfl⟩ ∈ U := by
        have : (⟨τ, τ, hτ, rfl⟩ : RepSubspace R) ∈ coord ⁻¹' U := hVU ▸ hτV
        exact this
      rw [← hinv ⟨τ, τ, hτ, rfl⟩ ⟨σ, σ, hσ, rfl⟩ ⟨g, hg⟩] at h1
      exact (hVU ▸ h1 : (⟨σ, σ, hσ, rfl⟩ : RepSubspace R) ∈ Subtype.val ⁻¹' V)
    · ext ⟨x, σ, h, hσ, rfl⟩
      constructor
      · rintro ⟨⟨f, τ, h', rfl⟩, ⟨hτV, hτs⟩, he⟩
        have hτ : R τ := (hmem τ h').mp hτs
        refine ⟨coord ⟨τ, τ, hτ, rfl⟩, ?_, Subtype.ext (?_ : _ = _)⟩
        · exact (hVU ▸ hτV : (⟨τ, τ, hτ, rfl⟩ : RepSubspace R) ∈ coord ⁻¹' U)
        · obtain ⟨g, hg⟩ := hright ⟨τ, τ, hτ, rfl⟩
          exact Eq.trans (Quotient.sound ⟨g, hg⟩) he
      · rintro ⟨c, hc, hcx⟩
        refine ⟨⟨Φ c, Φ c, hP _ (hΦR c), rfl⟩, ⟨?_, (hmem (Φ c) (hP _ (hΦR c))).mpr (hΦR c)⟩,
          congrArg Subtype.val hcx⟩
        have : (⟨Φ c, Φ c, hΦR c, rfl⟩ : RepSubspace R) ∈ coord ⁻¹' U := by
          simpa [hleft] using hc
        exact (hVU ▸ this : _ ∈ Subtype.val ⁻¹' V)
  let e : C ≃ₜ s := (Equiv.ofBijective F hbij).toHomeomorphOfContinuousOpen hF hopen
  have hconn : IsPreconnected s := by
    have := isPreconnected_range (continuous_subtype_val.comp e.continuous)
    rwa [Set.range_comp, e.surjective.range_eq, Set.image_univ, Subtype.range_coe] at this
  have hρs : conjClass ρ (hP ρ hρ) ∈ s := (hmem ρ _).mpr hρ
  have heq : connectedComponent (conjClass (P := P) ρ (hP ρ hρ)) = s :=
    (hs.connectedComponent_subset hρs).antisymm (hconn.subset_connectedComponent hρs)
  rw [heq]
  exact ⟨hmem, ⟨e.symm⟩⟩

end GarsideBaxter.HigherTeichmuller
