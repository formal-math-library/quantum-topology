/-
The highest class under a map that complements an endomorphism.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopImages
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.HomogeneousFactors

/-!
# The highest class under a map that complements an endomorphism

Let a homogeneous chain map complement an endomorphism of degree `-1` with square zero up to
homotopy, and let both complexes have a highest class.  Then the map takes the highest class to the
image of the highest class under the endomorphism, whatever the degree of the map is.

## Main results

* `FurtherProofs.FloerNaturality.IsComplement.sub_mem_range_of_isTopCycle`.
* `FurtherProofs.FloerNaturality.isTopCycle_shiftDown`.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality FloerAnalysis.GradedTower
open FloerTheory.ConjugationDegree HeegaardFloer.Involutive.LocalMap
open HeegaardFloer.Involutive.Cone (map_mem_supported)
open FurtherTheory.FloerNaturality.Associativity (HasFlavour)
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {G G' : Type*} {L : Set ℤ} {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2}
  {M : G → ℤ} {M' : G' → ℤ} {e e' k : ℤ} {V : Module.End (ZMod 2) (G × L →₀ ZMod 2)}
  {U a : Module.End (ZMod 2) (G' × L →₀ ZMod 2)}
  {f : (G × L →₀ ZMod 2) →ₗ[ZMod 2] (G' × L →₀ ZMod 2)}

/-- **The highest class** is taken to the image of the highest class under the endomorphism. -/
theorem IsComplement.sub_mem_range_of_isTopCycle
    (h : IsComplement V (levelDifferential c L) U (levelDifferential c' L) a f)
    (hV : IsHomogeneous (levelDegree M) (levelDegree M) (-2) V)
    (hε : IsHomogeneous (levelDegree M) (levelDegree M) (-1) (levelDifferential c L))
    (hU : IsHomogeneous (levelDegree M') (levelDegree M') (-2) U)
    (hδ : IsHomogeneous (levelDegree M') (levelDegree M') (-1) (levelDifferential c' L))
    (hf : IsHomogeneous (levelDegree M) (levelDegree M') k f)
    (ha : IsEquivariantChainMap U (levelDifferential c' L) U (levelDifferential c' L) a)
    (ha' : IsHomogeneous (levelDegree M') (levelDegree M') (-1) a)
    (haa : AreEquivariantlyHomotopic U (levelDifferential c' L) U (levelDifferential c' L)
      (a ∘ₗ a) 0) {t : G × L →₀ ZMod 2} {w : G' × L →₀ ZMod 2} (ht : IsTopCycle c M L e t)
    (hw : IsTopCycle c' M' L e' w) : f t - a w ∈ LinearMap.range (levelDifferential c' L) := by
  obtain ⟨hfc, p₀, s₀, -, hp₀, hs₀, -, h₁, -, h₂⟩ := id h
  set p := degreePart (levelDegree M') (levelDegree M) (-k) p₀
  have hp : IsEquivariantChainMap U (levelDifferential c' L) V (levelDifferential c L) p :=
    isEquivariantChainMap_degreePart hU hV hδ hε (-k) hp₀
  have hp' : IsHomogeneous (levelDegree M') (levelDegree M) (-k) p := isHomogeneous_degreePart p₀
  have e₁ := homotopic_degreePart_id hV hε h₁
  rw [← add_neg_cancel k, degreePart_comp_right hf] at e₁
  have e₂ := homotopic_degreePart_id hU hδ h₂.symm
  rw [degreePart_add, ← neg_add_cancel k, degreePart_comp_left hf, neg_add_cancel,
    ← neg_add_cancel (1 : ℤ), degreePart_comp_right ha'] at e₂
  set s := degreePart (levelDegree M') (levelDegree M') 1 s₀
  have hs : IsEquivariantChainMap U (levelDifferential c' L) U (levelDifferential c' L) s :=
    isEquivariantChainMap_degreePart hU hU hδ hδ 1 hs₀
  obtain ⟨q₀, hq₀, e₃⟩ := h.exists_comp_id ha haa hp e₁
  set q := degreePart (levelDegree M) (levelDegree M') (k + 1) q₀
  have hq : IsEquivariantChainMap V (levelDifferential c L) U (levelDifferential c' L) q :=
    isEquivariantChainMap_degreePart hV hU hε hδ (k + 1) hq₀
  have e₄ := homotopic_degreePart_id hV hε e₃
  have hk : k + 1 + -1 = k := add_neg_cancel_right k 1
  rw [← add_neg_cancel k, degreePart_comp_left hp', ← hk, degreePart_comp_left ha'] at e₄
  -- the two classes and their images
  have ht₀ := ht.differential_eq_zero
  have hw₀ := hw.differential_eq_zero
  have haw : levelDifferential c' L (a w) = 0 := by
    rw [← LinearMap.comp_apply, ← ha.2, LinearMap.comp_apply, hw₀, map_zero]
  have hpaw : levelDifferential c L (p (a w)) = 0 := by
    rw [← LinearMap.comp_apply, ← hp.2, LinearMap.comp_apply, haw, map_zero]
  have hqt : levelDifferential c' L (q t) = 0 := by
    rw [← LinearMap.comp_apply, ← hq.2, LinearMap.comp_apply, ht₀, map_zero]
  have hpaw' := map_mem_supported hp' (map_mem_supported ha' hw.mem_degreeChains)
  have hqt' := map_mem_supported (isHomogeneous_degreePart (gr := levelDegree M)
    (gr' := levelDegree M') (d := k + 1) q₀) ht.mem_degreeChains
  have r₁ : p (a (q t)) - t ∈ _ := sub_mem_range_of_areEquivariantlyHomotopic e₄ ht₀
  have r₂ := sub_mem_range_of_areEquivariantlyHomotopic e₂ hw₀
  have r₃ := sub_mem_range_of_areEquivariantlyHomotopic e₂ haw
  have r₄ := sub_mem_range_of_isEquivariantChainMap hs
    (sub_mem_range_of_areEquivariantlyHomotopic haa hw₀)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.zero_apply,
    map_zero, sub_zero] at r₂ r₃ r₄
  have hB : ∀ x ∈ LinearMap.range (levelDifferential c L),
      f x ∈ LinearMap.range (levelDifferential c' L) := fun x hx => by
    simpa using sub_mem_range_of_isEquivariantChainMap hfc (v' := 0) (by simpa using hx)
  have hpa : ∀ x ∈ LinearMap.range (levelDifferential c' L),
      p (a x) ∈ LinearMap.range (levelDifferential c L) := fun x hx => by
    simpa using sub_mem_range_of_isEquivariantChainMap (hp.comp ha) (v' := 0) (by simpa using hx)
  have hne : q t ∉ LinearMap.range (levelDifferential c' L) := fun hm =>
    ht.notMem_range (by simpa using sub_mem (hpa _ hm) r₁)
  have haf : a w - f (p (a w)) ∈ LinearMap.range (levelDifferential c' L) := by
    convert sub_mem r₄ r₃ using 1
    abel
  -- the degree of the map
  have hle : e + (k + 1) ≤ e' := not_lt.1 fun hlt => hne (hw.mem_range_of_lt _ hlt _ hqt' hqt)
  obtain hlt | rfl := hle.lt_or_eq
  · have hpw : levelDifferential c L (p w) = 0 := by
      rw [← LinearMap.comp_apply, ← hp.2, LinearMap.comp_apply, hw₀, map_zero]
    have h₃ := hB _ (ht.mem_range_of_lt _ (by omega) _ hpaw' hpaw)
    have h₄ := hB _ (ht.mem_range_of_lt _ (by omega) _ (map_mem_supported hp' hw.mem_degreeChains)
      hpw)
    have h₅ : a w ∈ LinearMap.range (levelDifferential c' L) := by simpa using add_mem haf h₃
    have h₆ := sub_mem_range_of_isEquivariantChainMap hs (v' := 0) (by simpa using h₅)
    rw [map_zero, sub_zero] at h₆
    refine absurd ?_ hw.notMem_range
    convert sub_mem (add_mem h₄ h₆) r₂ using 1
    abel
  obtain ⟨r, hr⟩ := hw.exists_sub_mem_range (q t) hqt' hqt
  obtain rfl | rfl := (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r
  · exact absurd (by simpa using hr) hne
  have h₃ := sub_mem_range_of_isEquivariantChainMap (hp.comp ha) hr
  simp only [one_smul, LinearMap.comp_apply] at h₃
  have h₄ := sub_mem_range_of_isEquivariantChainMap hfc (v := t) (v' := p (a w)) (by
    convert sub_mem h₃ r₁ using 1
    abel)
  convert sub_mem h₄ haf using 1
  abel

/-- The highest class of the levels `i ≤ 0` gives that of the levels `i < 0`. -/
theorem isTopCycle_shiftDown [Finite G] (hc : HasFlavour .minus c)
    {t : G × ↥(Iic (0 : ℤ)) →₀ ZMod 2} (ht : IsTopCycle c M (Iic 0) e t) :
    IsTopCycle c M Flavour.minus.levels (e + 2 * -1) (shiftDown (ZMod 2) G t) := by
  have hs : ∀ k, ∀ v ∈ degreeChains (ZMod 2) Flavour.minus.levels M k,
      ∃ u ∈ degreeChains (ZMod 2) (Iic 0) M (k + 2 * 1), shiftDown (ZMod 2) G u = v :=
    fun k v hv => ⟨(shiftDown (ZMod 2) G).symm v, levelShift_mem_degreeChains 1 hv,
      LinearEquiv.apply_symm_apply _ _⟩
  refine ⟨levelShift_mem_degreeChains (-1) ht.mem_degreeChains, ?_, fun h =>
    ht.notMem_range ((shiftDown_mem_range_iff hc).1 h), fun v hv h => ?_, fun k hk v hv h => ?_⟩
  · rw [← shiftDown_levelDifferential hc, ht.differential_eq_zero, map_zero]
  · obtain ⟨u, hu, rfl⟩ := hs _ v hv
    rw [← shiftDown_levelDifferential hc, LinearEquiv.map_eq_zero_iff] at h
    rw [add_assoc, show (2 * -1 + 2 * 1 : ℤ) = 0 from rfl, add_zero] at hu
    obtain ⟨r, hr⟩ := ht.exists_sub_mem_range u hu h
    exact ⟨r, by rw [← map_smul, ← map_sub]; exact (shiftDown_mem_range_iff hc).2 hr⟩
  · obtain ⟨u, hu, rfl⟩ := hs _ v hv
    rw [← shiftDown_levelDifferential hc, LinearEquiv.map_eq_zero_iff] at h
    exact (shiftDown_mem_range_iff hc).2 (ht.mem_range_of_lt _ (by omega) u hu h)

end FurtherProofs.FloerNaturality
