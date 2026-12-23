/-
Lemmas only: the canonical systems of orientations of a diagram are one equivalence class.
-/
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Proofs.Recognition
import Canon.Lemmas.FurtherNotions.EquivalentOrientations

/-!
# The canonical systems of orientations

Two equivalent systems of orientations have twisted complexes that differ by signs of the
generators, so that with one of them the other is canonical.  And the homology tells a canonical
system from all that are not equivalent to it.  So the canonical systems of a diagram, if there are
any, are one equivalence class.

## Main results

* `HeegaardFloer.isCanonicalOrientation_iff_areEquivalent`: this equivalence.
-/

open Finsupp FloerAnalysis FurtherTheory.OrientationSystems
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer

section Signs

variable {B : Type*}

/-- The chains with the coefficient of each element of the basis changed by a sign. -/
def signedChains (e : B → ℤˣ) : Module.End ℤ (B →₀ ℤ) :=
  linearCombination ℤ fun b => single b (e b : ℤ)

variable {e : B → ℤˣ}

theorem signedChains_single (b : B) (r : ℤ) :
    signedChains e (single b r) = single b (r * e b) := by
  rw [signedChains, linearCombination_single, smul_single, smul_eq_mul]

theorem signedChains_signedChains (v : B →₀ ℤ) : signedChains e (signedChains e v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single b r =>
    rw [signedChains_single, signedChains_single, mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, mul_one]

theorem signedChains_mem_supported {V : Set B} {v : B →₀ ℤ} (hv : v ∈ supported ℤ ℤ V) :
    signedChains e v ∈ supported ℤ ℤ V := by
  rw [signedChains, linearCombination_apply]
  exact Submodule.sum_mem _ fun b hb =>
    Submodule.smul_mem _ _ (single_mem_supported ℤ _ (hv hb))

theorem signedChains_mapDomain {t : B → B} (ht : ∀ b, e (t b) = e b) (v : B →₀ ℤ) :
    signedChains e (mapDomain t v) = mapDomain t (signedChains e v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero, mapDomain_zero]
  | add v w hv hw => simp only [map_add, mapDomain_add, hv, hw]
  | single b r =>
    rw [mapDomain_single, signedChains_single, signedChains_single, mapDomain_single, ht]

/-- Signs of the basis that carry one operator to another, and that the maps of the basis keep,
carry the homology of the one to that of the other. -/
theorem HasLaurentHomology.of_signs {δ δ' : Module.End ℤ (B →₀ ℤ)} {V : Set B}
    {R : (B → B) → ℤ → Prop} (h : HasLaurentHomology δ V R)
    (hδ : ∀ b ∈ V, ∀ r, δ' (signedChains e (single b r)) = signedChains e (δ (single b r)))
    (hR : ∀ t k, R t k → ∀ b, e (t b) = e b) : HasLaurentHomology δ' V R := by
  obtain ⟨f, hf, h0, ht⟩ := h
  have h1 : ∀ v ∈ supported ℤ ℤ V, δ' (signedChains e v) = signedChains e (δ v) := fun v hv => by
    rw [← v.sum_single, Finsupp.sum]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun b hb => hδ b (hv hb) _
  have h2 : ∀ v ∈ supported ℤ ℤ V, δ (signedChains e v) = signedChains e (δ' v) := fun v hv => by
    rw [← signedChains_signedChains (e := e) (δ _), ← h1 _ (signedChains_mem_supported hv),
      signedChains_signedChains]
  have h3 {v : B →₀ ℤ} (hv : v ∈ LinearMap.ker δ' ⊓ supported ℤ ℤ V) :
      signedChains e v ∈ LinearMap.ker δ ⊓ supported ℤ ℤ V :=
    ⟨(h2 v hv.2).trans ((congrArg _ hv.1).trans (map_zero _)), signedChains_mem_supported hv.2⟩
  refine ⟨f ∘ₗ (signedChains e).restrict fun v => h3, fun a => ?_, fun v => (h0 _).trans
    ⟨fun ⟨u, hu, hv⟩ => ⟨signedChains e u, signedChains_mem_supported hu, ?_⟩,
      fun ⟨u, hu, hv⟩ => ⟨signedChains e u, signedChains_mem_supported hu, ?_⟩⟩,
    fun t k hk v w hw => ht t k hk _ _ ?_⟩
  · obtain ⟨v, rfl⟩ := hf a
    exact ⟨⟨signedChains e v, (h1 v v.2.2).trans ((congrArg _ v.2.1).trans (map_zero _)),
      signedChains_mem_supported v.2.2⟩, congrArg f (Subtype.ext (signedChains_signedChains _))⟩
  · exact (h1 u hu).trans ((congrArg _ hv).trans (signedChains_signedChains _))
  · exact (h2 u hu).trans (congrArg _ hv)
  · exact (congrArg _ hw).trans (signedChains_mapDomain (hR t k hk) _)

end Signs

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

omit [CompactSpace M] in
/-- The twisted complexes of two systems of orientations that differ by signs of the generators
differ by these signs. -/
theorem twistedInfinityDifferential_signedChains (hg : 0 < D.genus) {or or₂ : D.Orientations}
    {G : Set D.Generator} {e : D.Generator → ℤˣ}
    (he : ∀ x ∈ G, ∀ y ∈ G, ∀ φ : DiskClass D x y, ratio or or₂ φ = e x * e y)
    (J : D.StructurePath) {b : D.Generator × ℤ × (D.Surface → ℤ)} (hb : b.1 ∈ G) (r : ℤ) :
    D.twistedInfinityDifferential or₂ J G (signedChains (fun b => e b.1) (single b r)) =
      signedChains (fun b => e b.1) (D.twistedInfinityDifferential or J G (single b r)) := by
  classical
  let c (or' : D.Orientations) (u : D.Generator × ℤ × (D.Surface → ℤ)) : ℤ :=
    AnalyticDiagram.twistedInfinityDifferential.count SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint J
      (fun _ _ φ O => CoherentOrientation.diskSign or' J φ O) b u
  have hd (or' : D.Orientations) (r : ℤ) : D.twistedInfinityDifferential or' J G (single b r) =
      r • ∑ᶠ u, single u (if u.1 ∈ G then c or' u else 0) := by
    change AnalyticDiagram.twistedInfinityDifferential.model SymmetricProductSpace.mk _ _ _ _ _ _ _
      = _
    exact linearCombination_single ℤ r b
  have hc (u : D.Generator × ℤ × (D.Surface → ℤ)) (hu : u.1 ∈ G) :
      c or₂ u = (e b.1 * e u.1 : ℤˣ) * c or u := by
    simp only [c, AnalyticDiagram.twistedInfinityDifferential.count]
    split_ifs
    · rw [mul_zero]
    · rw [mul_finsum]
      refine finsum_congr fun φ => ?_
      split_ifs
      · rw [mul_finsum_mem, ← he _ hb _ hu φ]
        exact finsum_congr fun O => finsum_congr fun _ => diskSign_eq hg J φ O
      · rw [mul_zero]
  have hS : Function.Injective
      (signedChains fun b : D.Generator × ℤ × (D.Surface → ℤ) => e b.1).toAddMonoidHom :=
    Function.LeftInverse.injective signedChains_signedChains
  rw [signedChains_single, hd, hd, map_smul, mul_smul, smul_finsum]
  refine congrArg _ ((finsum_congr fun u => ?_).trans
    (AddMonoidHom.map_finsum_of_injective _ hS _).symm)
  refine Eq.trans ?_ (signedChains_single u _).symm
  rw [smul_single, smul_eq_mul]
  split_ifs with hu
  · rw [hc u hu, Units.val_mul, ← mul_assoc, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul, mul_comm]
  · rw [mul_zero, zero_mul]

/-- **The canonical systems of orientations of a diagram are one equivalence class**, if there are
any. -/
theorem isCanonicalOrientation_iff_areEquivalent (hg : 0 < D.genus) {or or₂ : D.Orientations}
    {s : Manifold.VectorFieldClass (𝓡 3) M} (h : D.IsCanonicalOrientation or s) :
    D.IsCanonicalOrientation or₂ s ↔ D.AreEquivalent or or₂ (D.spinGenerators s) := by
  refine ⟨fun h₂ => ?_, fun he => ?_⟩
  · obtain ⟨J, hJ, hJ₂⟩ := AnalyticBridge.exists_of_holdsForGenericPath
      (AnalyticDiagram.holdsForGenericPath_and (h.recognises hg) (h₂.recognises hg))
    by_contra hne
    exact hJ₂.minus (hJ.minus_of_ne _ hne)
  · obtain ⟨e, he⟩ := FurtherNotions.exists_signs_of_areEquivalent hg he
    refine ⟨h.1, h.2.1, AnalyticDiagram.holdsForGenericPath_mono h.2.2 fun J hJ x hx =>
      (hJ x hx).of_signs (e := fun b => e b.1) (fun b hb => ?_) ?_⟩
    · exact twistedInfinityDifferential_signedChains hg he J hb.1
    · rintro t k (⟨-, rfl⟩ | ⟨ψ, n, P, -, -, rfl⟩) b <;> rfl

end HeegaardFloer

end
