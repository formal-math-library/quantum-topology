/-
The cohomology of a complex, carried along a map of complexes.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ChainMap
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Pairs

/-!
# The cohomology along a map of complexes

Two finite complexes with maps in both directions that are injective on cohomology have the same
cohomology, and an operator that one of the maps respects up to boundaries becomes the same dot.

## Main results

* `SeidelSmith.EmbedsCohomology.exists_cycle`: the map is surjective on cohomology.
* `SeidelSmith.DottedSpace.IsClassMap.exists_of_embeds`: the classes of the cycles of the second
  complex.
* `SeidelSmith.hasDots_of_embedsCohomology`: Floer complexes with dots.
-/

open Function HeegaardFloer LinearMap MeasureTheory
open scoped Manifold ContDiff

namespace SeidelSmith

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

/-- If there is a map back that is injective on cohomology, then every cycle is the image of a cycle
up to a boundary. -/
theorem EmbedsCohomology.exists_cycle {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] [Module.Finite F N] {C : ℤ → Submodule F M} {d : M →ₗ[F] M}
    {C' : ℤ → Submodule F N} {d' : N →ₗ[F] N} {f : M →ₗ[F] N} {g : N →ₗ[F] M}
    (hf : EmbedsCohomology d C d' C' f) (hg : EmbedsCohomology d' C' d C g) {w : N}
    (hw : d' w = 0) : ∃ z, d z = 0 ∧ w - f z ∈ range d' := by
  have h1 : range d' ≤ (range d').comap (f ∘ₗ g) := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := hg.map_boundary v
    obtain ⟨v', hv'⟩ := hf.map_boundary u
    exact ⟨v', hv'.trans (congrArg f hu)⟩
  let T := (range d').mapQ _ (f ∘ₗ g) h1
  have h2 : ∀ x ∈ (ker d').map (range d').mkQ, T x ∈ (ker d').map (range d').mkQ := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨f (g z), hf.map_cycle _ (hg.map_cycle z hz), rfl⟩
  have h3 : Injective (T.restrict h2) := (injective_iff_map_eq_zero _).2 fun ⟨_, z, hz, rfl⟩ h => by
    have h4 : f (g z) ∈ range d' := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val h)
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2
      (hg.mem_range z hz (hf.mem_range _ (hg.map_cycle z hz) h4)))
  obtain ⟨⟨_, z, hz, rfl⟩, h⟩ := injective_iff_surjective.1 h3 ⟨_, w, hw, rfl⟩
  exact ⟨g z, hg.map_cycle z hz, (Submodule.Quotient.eq _).1 (congrArg Subtype.val h).symm⟩

namespace DottedSpace

variable {F : Type} [Field F] {M N : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N]
  [Module F N] {V : DottedSpace F} {C : ℤ → Submodule F M} {d : M →ₗ[F] M}
  {q : M →ₗ[F] V.carrier} {C' : ℤ → Submodule F N} {d' : N →ₗ[F] N} {f : M →ₗ[F] N}
  {g : N →ₗ[F] M}

/-- **The cohomology along a map of complexes.**  If there are maps in both directions that are
injective on cohomology, the cohomology `V` of the first complex is that of the second, and the
operators that the map respects up to boundaries become the same dots. -/
theorem IsClassMap.exists_of_embeds [Module.Finite F M] [Module.Finite F N]
    (h : V.IsClassMap C d q) (hf : EmbedsCohomology d C d' C' f)
    (hg : EmbedsCohomology d' C' d C g) :
    ∃ q' : N →ₗ[F] V.carrier, V.IsClassMap C' d' q' ∧ (∀ z, d z = 0 → q' (f z) = q z) ∧
      ∀ p X X', V.IsDot d q p X → X' ∘ₗ d' = d' ∘ₗ X' →
        (∀ z, d z = 0 → f (X z) - X' (f z) ∈ range d') → V.IsDot d' q' p X' := by
  have := h.finite
  have h1 : Surjective (q.domRestrict (ker d)) := fun v =>
    let ⟨z, hz, hv⟩ := h.exists_cycle v
    ⟨⟨z, hz⟩, hv⟩
  obtain ⟨s, hs⟩ := (q.domRestrict (ker d)).exists_rightInverse_of_surjective (range_eq_top.2 h1)
  have hs : ∀ v, q (s v) = v := LinearMap.congr_fun hs
  have hfs : ∀ z, d z = 0 → f z - f (s (q z)) ∈ range d' := fun z hz => by
    have h2 : d (z - s (q z)) = 0 := by rw [map_sub, hz, (s (q z)).2, sub_zero]
    obtain ⟨u, hu⟩ := (h.eq_zero_iff _ h2).1 (by rw [map_sub, hs, sub_self])
    rw [← map_sub, ← hu]
    exact hf.map_boundary u
  let φ := (range d').mkQ ∘ₗ f ∘ₗ (ker d).subtype ∘ₗ s
  have hφ : ker φ = ⊥ := ker_eq_bot'.2 fun v hv => by
    rw [← hs v]
    exact (h.eq_zero_iff _ (s v).2).2
      (hf.mem_range _ (s v).2 ((Submodule.Quotient.mk_eq_zero _).1 hv))
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective hφ
  have hψ : ∀ v, ψ (φ v) = v := LinearMap.congr_fun hψ
  let q' := ψ ∘ₗ (range d').mkQ
  have hb : ∀ z ∈ range d', q' z = 0 := fun z hz =>
    (congrArg ψ ((Submodule.Quotient.mk_eq_zero _).2 hz)).trans (map_zero ψ)
  have hq : ∀ z, d z = 0 → q' (f z) = q z := fun z hz =>
    (congrArg ψ ((Submodule.Quotient.eq _).2 (hfs z hz))).trans (hψ (q z))
  have hz : ∀ w, d' w = 0 → ∃ z, d z = 0 ∧ w - f z ∈ range d' ∧ q' w = q z := fun w hw => by
    obtain ⟨z, hz, hwz⟩ := hf.exists_cycle hg hw
    refine ⟨z, hz, hwz, ?_⟩
    rw [← hq z hz, ← sub_eq_zero, ← map_sub]
    exact hb _ hwz
  refine ⟨q', ⟨fun k v => ⟨fun hv => ?_, ?_⟩, fun w hw => ⟨fun h0 => ?_, hb w⟩⟩, hq,
    fun p X X' hX hX' hfX w hw => ⟨?_, ?_⟩⟩
  · obtain ⟨z, hzk, hz, rfl⟩ := (h.mem_part_iff k v).1 hv
    exact ⟨f z, hf.map_part k z hzk, hf.map_cycle z hz, hq z hz⟩
  · rintro ⟨w, hwk, hw, rfl⟩
    let a := q ∘ₗ g ∘ₗ f ∘ₗ (ker d).subtype ∘ₗ s
    have ha : ∀ x z, d' x = 0 → d z = 0 → x - f z ∈ range d' → a (q z) = q (g x) := by
      intro x z hx hz hxz
      obtain ⟨u, hu⟩ := add_mem hxz (hfs z hz)
      rw [sub_add_sub_cancel] at hu
      refine (sub_eq_zero.1 ?_).symm
      change q (g x) - q (g (f (s (q z)))) = 0
      rw [← map_sub]
      refine (h.eq_zero_iff _ ?_).2 ?_
      · rw [map_sub, hg.map_cycle x hx, hg.map_cycle _ (hf.map_cycle _ (s (q z)).2), sub_zero]
      · rw [← map_sub, ← hu]
        exact hg.map_boundary u
    have hak : ∀ v ∈ V.part k, a v ∈ V.part k := fun v hv => by
      obtain ⟨z, hzk, hz, rfl⟩ := (h.mem_part_iff k v).1 hv
      rw [ha (f z) z (hf.map_cycle z hz) hz (by simp)]
      exact (h.mem_part_iff k _).2
        ⟨_, hg.map_part k _ (hf.map_part k z hzk), hg.map_cycle _ (hf.map_cycle z hz), rfl⟩
    have ha0 : Injective a := (injective_iff_map_eq_zero a).2 fun v hv => by
      have h2 := (s v).2
      have h3 := hf.map_cycle _ h2
      rw [← hs v]
      exact (h.eq_zero_iff _ h2).2 (hf.mem_range _ h2
        (hg.mem_range _ h3 ((h.eq_zero_iff _ (hg.map_cycle _ h3)).1 hv)))
    obtain ⟨z, hz, hwz, hqw⟩ := hz w hw
    have h2 : a (q' w) ∈ V.part k := by
      rw [hqw, ha w z hw hz hwz]
      exact (h.mem_part_iff k _).2 ⟨_, hg.map_part k w hwk, hg.map_cycle w hw, rfl⟩
    have h3 : Injective (a.restrict hak) := fun x y hxy =>
      Subtype.ext (ha0 (congrArg Subtype.val hxy))
    obtain ⟨v, hv⟩ := injective_iff_surjective.1 h3 ⟨_, h2⟩
    exact ha0 (congrArg Subtype.val hv) ▸ v.2
  · obtain ⟨z, hz, hwz, hqw⟩ := hz w hw
    obtain ⟨u, rfl⟩ := (h.eq_zero_iff z hz).1 (hqw.symm.trans h0)
    simpa using add_mem hwz (hf.map_boundary u)
  · exact (LinearMap.congr_fun hX' w).symm.trans (by rw [LinearMap.comp_apply, hw, map_zero])
  · obtain ⟨z, hz, ⟨u, hu⟩, hqw⟩ := hz w hw
    obtain ⟨h3, h4⟩ := hX z hz
    have h5 : X' (w - f z) ∈ range d' := ⟨X' u, hu ▸ (LinearMap.congr_fun hX' u).symm⟩
    have h6 := hb _ (sub_mem h5 (hfX z hz))
    rw [map_sub X', sub_sub_sub_cancel_right, map_sub, hq _ h3, sub_eq_zero] at h6
    rw [h6, h4, hqw]

end DottedSpace

variable {n n' m : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin n' → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin n' → ℂ) ∞ X'] {J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) X}
  {J' : EndomorphismPath 𝓘(ℝ, Fin n' → ℂ) X'} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin n → ℂ) X)}
  {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {deg : X → ℤ} {deg' : X' → ℤ}
  {h : Fin m → PointCondition n X} {h' : Fin m → PointCondition n' X'} {F : Type} [Field F]
  {V : DottedSpace F}

/-- **Floer cohomology with dots along maps of complexes.**  Let `V` be the cohomology of two
subsets with the dots of conditions, for one system of orientations.  If for every system of
orientations of a second pair there are maps in both directions that are injective on cohomology,
and one of them respects the dots up to boundaries, then `V` is the cohomology with dots of the
second pair. -/
theorem hasDots_of_embedsCohomology {o : CoherentOrientation 𝒥 Tα Tβ}
    {q : (↥(Tα ∩ Tβ) →₀ F) →ₗ[F] V.carrier}
    (hq : V.IsClassMap (fun k => Finsupp.supported F F {x : ↥(Tα ∩ Tβ) | deg x = k})
      (signedDifferential F o J) q)
    (hX : ∀ k : Fin m, ∀ᵐ c : ℂ, V.IsDot (signedDifferential F o J) q k ((h k).dot F o J c))
    (h0 : ∀ p ≥ m, V.dot p = 0) (hfin : (Tα ∩ Tβ).Finite) (hfin' : (Tα' ∩ Tβ').Finite)
    (hne : Nonempty (CoherentOrientation {J'} Tα' Tβ'))
    (hcomm : ∀ (o' : CoherentOrientation {J'} Tα' Tβ') (k : Fin m), ∀ᵐ c : ℂ,
      (h' k).dot F o' J' c ∘ₗ signedDifferential F o' J' =
        signedDifferential F o' J' ∘ₗ (h' k).dot F o' J' c)
    (hf : ∀ o' : CoherentOrientation {J'} Tα' Tβ', ∃ f, EmbedsCohomology (signedDifferential F o J)
      (fun k => Finsupp.supported F F {x : ↥(Tα ∩ Tβ) | deg x = k}) (signedDifferential F o' J')
      (fun k => Finsupp.supported F F {x : ↥(Tα' ∩ Tβ') | deg' x = k}) f ∧
      ∀ k : Fin m, ∀ᵐ c : ℂ, ∀ z, signedDifferential F o J z = 0 →
        f ((h k).dot F o J c z) - (h' k).dot F o' J' c (f z) ∈ range (signedDifferential F o' J'))
    (hg : ∀ o' : CoherentOrientation {J'} Tα' Tβ', ∃ g, EmbedsCohomology
      (signedDifferential F o' J')
      (fun k => Finsupp.supported F F {x : ↥(Tα' ∩ Tβ') | deg' x = k}) (signedDifferential F o J)
      (fun k => Finsupp.supported F F {x : ↥(Tα ∩ Tβ) | deg x = k}) g) :
    HasDots F J' Tα' Tβ' deg' h' V := by
  have := hfin.to_subtype
  have := hfin'.to_subtype
  refine ⟨hne, fun o' => ?_, h0⟩
  obtain ⟨f, hf, hfX⟩ := hf o'
  obtain ⟨g, hg⟩ := hg o'
  obtain ⟨q', hq', -, hX'⟩ := hq.exists_of_embeds hf hg
  refine ⟨q', hq', fun k => ?_⟩
  filter_upwards [hX k, hcomm o' k, hfX k] with c h1 h2 h3 using hX' k _ _ h1 h2 h3

end SeidelSmith
