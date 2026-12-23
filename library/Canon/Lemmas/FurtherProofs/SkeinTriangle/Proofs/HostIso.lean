/-
Combinations of the maps of a neck which are isomorphisms for every host.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.PlaceMap
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Proofs.HostBasis

/-!
# Combinations of the maps of a neck

A neck goes round the place of the changes of a crossing, and its maps are the endomorphisms of the
chains which count solutions outside of it.  If a combination of these maps is invertible for one
group without differential, then it is an isomorphism of the homology for each host.

## Main result

* `FurtherProofs.SkeinTriangle.exists_isOpen_isHomologyIso`
-/

open scoped ContDiff Quaternion
open Manifold Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold

/-- **Combinations of the maps of a neck** which are invertible for one host are isomorphisms of the
homology for each host. -/
theorem exists_isOpen_isHomologyIso (Q : SaddleEquations) (d : ZMod 3) {m : ℝ} (hm : 5 ≤ m) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ {Y : Type} [TopologicalSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
      [SigmaCompactSpace Y] {N : FloerSlice} {S : InstantonKnot.MetricFrame (𝓡 3) Y 3}
      {C : ConeStructure (𝓡 3) Y} {q : N.Space ≃ₜ Y} {Ψ : Circle × ℂ → Y},
      IsHost N.bundle S C q ε m Ψ → ShowsPicture Q d C ε m Ψ →
      ∃ O, IsOpen O ∧ place ε m ⊆ O ∧ ∀ {J : FloerSlice}
        {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space)}
        {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × N.Space → ℝ} {β δ : ℝ} {K : Set N.Space},
        IsInnerNeck N J c n f β δ → J.IsEven → Nat.card J.Generator ≤ 4 → IsCompact K →
        K ⊆ q ⁻¹' (Ψ '' O) → (∀ t, ∀ z ∉ K, 1 ≤ f (t, z)) →
        (∀ x ∈ innerPlace ε, ∀ t, |t| ≤ 1 → f (t, q.symm (Ψ x)) ≤ -(1 / 2)) →
        ∃ (u : J.Generator → ℤ) (p : J.Generator → J.Generator → J.Generator → ℤ),
          (∀ {N' : FloerSlice} {κ : OpenPartialHomeomorph N.Space N'.Space}
            {W : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}, IsCopy N N' κ W K →
            ∀ {R : Bordism (Sum.elim (fun _ : Unit => N') fun _ : Unit => J)
              (Sum.elim (fun _ : Unit => N') noSlice)} {r r' b},
              R.IsOuter (c.trans ((OpenPartialHomeomorph.refl ℝ).prod κ))
                (fun p => (n p).trans (W (c p).2)) (copyLevel κ f) β →
              R.IsCount r r' b → IsNeckAction u p N'.boundary (neckMap b)) ∧
          ∀ {G : Type} [Nonempty G] {m₀ : J.Generator → AddMonoid.End (G →₀ ℤ)}
            {s : J.Generator → ℤ}, IsNeckAction u p 0 m₀ → IsUnit (∑ θ, s θ • m₀ θ) →
            ∀ {A : Type} [AddCommGroup A] {d : AddMonoid.End A}
              {m' : J.Generator → AddMonoid.End A}, IsNeckAction u p d m' →
              IsHomologyIso d d (∑ θ, s θ • m' θ : AddMonoid.End A) := by
  obtain ⟨ε₀, hε₀, hB⟩ := exists_isHost_basis Q d hm
  refine ⟨min ε₀ (1 / (4 * m)), lt_min hε₀ (by positivity), fun ε hε hεε Y _ _ _ _ _ N S C q Ψ
    hN hC => ?_⟩
  obtain ⟨hεε, hεm⟩ := le_min_iff.1 hεε
  obtain ⟨G, N', Ψ', hN', hC', hB⟩ := hB ε hε hεε
  obtain ⟨e, V, he⟩ := hN.exists_isPlaceMap hε (by linarith)
    (by rw [le_div_iff₀ (by positivity)] at hεm; linarith) hN'
    fun p hp k l hk hl => (hC p k hp hk).trans (hC' p l hp hl).symm
  refine ⟨{x | q.symm (Ψ x) ∈ e.source}, e.open_source.preimage
    (q.symm.continuous.comp hN.isLocalDiffeomorph.contMDiff.continuous), fun x => he.mem_source,
    fun {J c n f β δ K} h hJ hJ4 hK hKO hf hfP => ?_⟩
  obtain ⟨u, p, hup⟩ := h.exists_isNeckAction hJ hK hf
  refine ⟨u, p, hup, fun {G₀ _ m₀ s} h₀ hs A _ d' m' h' => ?_⟩
  have hκ : IsCopy N N'.slice e V K := ⟨he.isPositive, he.map_mul, he.isCovered, fun z hz => by
    obtain ⟨x, hx, hxz⟩ := hKO hz
    rwa [mem_ofPred_eq, hxz, q.symm_apply_apply] at hx⟩
  obtain ⟨X, L, R, _, _, _, _, _, _, -, -, -, hR⟩ := (h.copy hK hκ hf).exists_isComposite
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat (Unit ⊕ Unit)
  obtain ⟨r', hr'⟩ := Countable.exists_injective_nat (Unit ⊕ Empty)
  obtain ⟨b, hb⟩ := R.exists_isCount hr hr'
  obtain ⟨x, a, ha, hspan, hind, hsq, hcomm⟩ := hB (h.copy hK hκ hf) hJ (fun y hy t ht => by
    have h1 := hfP y hy t ht
    have h2 : q.symm (Ψ y) ∈ e.source :=
      hκ.subset (by_contra fun h2 => by linarith [hf t _ h2])
    obtain ⟨y', h3, h4⟩ := he.exists_eq h2
    rw [q.apply_symm_apply] at h3
    obtain rfl := hN.injective h3
    rw [N'.point.symm_apply_eq.2 h4, copyLevel_apply h2]
    exact (min_le_left _ _).trans h1) hR hb
  exact IsNeckMap.isHomologyIso (Nat.card_eq_fintype_card.ge.trans hJ4)
    ((hup hκ hR hb).isNeckMap x) ha hspan hind hsq hcomm (h₀.isNeckMap x) hs (h'.isNeckMap x)

end FurtherProofs.SkeinTriangle
