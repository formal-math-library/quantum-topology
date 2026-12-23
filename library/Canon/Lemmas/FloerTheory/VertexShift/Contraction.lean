/-
A graded minus complex whose plus homology vanishes is contractible.
-/
import Canon.Lemmas.FloerTheory.VertexShift.PlusExtension
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.Lemmas.HeegaardFloer.GradedEquivUpTo

/-!
# Contracting a minus complex

If the plus homology of graded counts vanishes, so does the hat homology, by the triangle of hat,
plus and `U`.  A contraction of the hat complex, spread over the levels and cut down to degree
one, contracts the minus complex up to a map that is the identity plus terms that raise the degree
of the generator, which is bijective.  So the identity of the minus complex is equivariantly
homotopic to zero.

## Main results

* `FloerTheory.VertexShift.exists_contraction`: a contraction over a field.
* `FloerTheory.VertexShift.areEquivariantlyHomotopic_id_zero`: the minus complex is contractible.
-/

open FloerAnalysis FloerAnalysis.FlavourLevels HeegaardFloer HeegaardFloer.PolynomialHomology
open scoped Polynomial

noncomputable section

namespace FloerTheory.VertexShift

/-- An acyclic endomorphism of a vector space has a contraction. -/
theorem exists_contraction {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : V →ₗ[K] V} (hd : ∀ v, d (d v) = 0) (h : ∀ v, d v = 0 → v ∈ LinearMap.range d) :
    ∃ s : V →ₗ[K] V, ∀ v, d (s v) + s (d v) = v := by
  obtain ⟨g, hg⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨p, hp⟩ := (LinearMap.range d).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  set σ : V →ₗ[K] V := g ∘ₗ p
  have hσ : ∀ u ∈ LinearMap.range d, d (σ u) = u := fun u hu => by
    have hpu : p u = ⟨u, hu⟩ := LinearMap.congr_fun hp ⟨u, hu⟩
    have hgu := congrArg Subtype.val (LinearMap.congr_fun hg ⟨u, hu⟩)
    simpa [σ, hpu] using hgu
  refine ⟨σ ∘ₗ (LinearMap.id - σ ∘ₗ d), fun v => ?_⟩
  have hdv := hσ (d v) (LinearMap.mem_range_self d v)
  have hπ := hσ (v - σ (d v)) (h _ (by rw [map_sub, hdv, sub_self]))
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hd v, map_zero,
    sub_zero]
  rw [hπ, sub_add_cancel]

variable {G : Type*} {c : G → G → ℤ → ZMod 2} {M : G → ℤ}

/-- Vanishing plus homology gives an acyclic hat complex. -/
theorem mem_range_hat_of_plus [Finite G] (H : GradedTower.IsGradedBy c M)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    (h : Subsingleton (levelHomology c plusPairLevels)) (v : G × Flavour.hat.levels →₀ ZMod 2)
    (hv : levelMap c Flavour.hat.levels v = 0) :
    v ∈ LinearMap.range (levelMap c Flavour.hat.levels) := by
  obtain ⟨i, k, -, -, h₃⟩ := exists_exact_hat_plus H.eq_zero_of_neg hsq
  obtain ⟨b, hb⟩ := (h₃ (cycleClass (H.commute Flavour.hat) v hv)).1 (h.elim _ _)
  exact (cycleClass_eq_zero (H.commute Flavour.hat) (hv := hv)).1
    (hb.symm.trans ((congrArg k (h.elim b 0)).trans (map_zero k)))

/-- **The minus complex is contractible** when the plus homology vanishes. -/
theorem areEquivariantlyHomotopic_id_zero [Finite G] (H : GradedTower.IsGradedBy c M)
    (hsq : levelDifferential c Flavour.minus.levels ∘ₗ
      levelDifferential c Flavour.minus.levels = 0)
    (h : Subsingleton (levelHomology c plusPairLevels)) :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) LinearMap.id 0 := by
  classical
  have hc : HasFiniteSupport c := ⟨H.eq_zero_of_neg, H.finite⟩
  have hzero : HasFiniteSupport (0 : G → G → ℤ → ZMod 2) :=
    ⟨fun _ _ _ _ => rfl, fun x y => by simp⟩
  have hmap0 : ∀ L : Set ℤ, levelMap (0 : G → G → ℤ → ZMod 2) L = 0 := fun L =>
    Finsupp.lhom_ext fun p r => Finsupp.ext fun q => by
      simp [levelMap_single_apply (hzero.isSummable L)]
  replace hsq : levelMap c Flavour.minus.levels ∘ₗ levelMap c Flavour.minus.levels = 0 := hsq
  have hcc : convolve c c = 0 := eq_of_levelMap_minus (hc.convolve hc) hzero
    (by rw [← levelMap_comp_levelMap hc hc, hsq, hmap0])
  have hsqf : ∀ f : Flavour, levelMap c f.levels ∘ₗ levelMap c f.levels = 0 := fun f => by
    rw [levelMap_comp_levelMap hc hc, hcc, hmap0]
  obtain ⟨s, hs⟩ := exists_contraction
    (fun v => LinearMap.congr_fun (hsqf Flavour.hat) v) (mem_range_hat_of_plus H (hsqf _) h)
  let zero : Flavour.hat.levels := ⟨0, rfl⟩
  let s₀ : G → G → ℤ → ZMod 2 := fun x y n =>
    if n = 0 then s (Finsupp.single (x, zero) 1) (y, zero) else 0
  have hs₀ : HasFiniteSupport s₀ := ⟨fun x y n hn => if_neg hn.ne,
    fun x y => (Set.finite_singleton 0).subset fun n hn => by
      by_contra hne
      exact hn (if_neg hne)⟩
  have hsmap : levelMap s₀ Flavour.hat.levels = s := by
    refine Finsupp.lhom_ext' fun ⟨x, i⟩ => LinearMap.ext_ring (Finsupp.ext fun ⟨y, j⟩ => ?_)
    obtain rfl : i = zero := Subtype.ext i.2
    obtain rfl : j = zero := Subtype.ext j.2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [levelMap_single_apply (hs₀.isSummable _), one_mul]
    simp [s₀, zero]
  set a := shiftPart M M 1 s₀
  have ha : HasFiniteSupport a := ⟨fun x y n hn => by simp [a, shiftPart, hs₀.neg x y n hn],
    fun x y => (hs₀.finite x y).subset fun n hn h0 => hn (by simp [a, shiftPart, h0])⟩
  set e := convolve a c + convolve c a
  have hshift : HasLevelShift M M 1 a := fun x y n hne => by
    by_contra hd
    exact hne (if_neg hd)
  have hedeg : HasLevelShift M M 0 e := fun x y n hne => by
    by_cases h1 : convolve a c x y n = 0
    · have hd := H.hasLevelShift.convolve hshift x y n (by simpa [e, h1] using hne)
      simpa using hd
    · simpa using hshift.convolve H.hasLevelShift x y n h1
  have he0 : ∀ x y, e x y 0 = if y = x then 1 else 0 := fun x y => by
    have key := congrArg (fun v : G × Flavour.hat.levels →₀ ZMod 2 => v (y, zero))
      (hs (Finsupp.single (x, zero) 1))
    rw [← hsmap] at key
    simp only [Finsupp.add_apply] at key
    rw [levelMap_levelMap hs₀ hc, levelMap_levelMap hc hs₀,
      levelMap_single_apply ((hs₀.convolve hc).isSummable _),
      levelMap_single_apply ((hc.convolve hs₀).isSummable _), one_mul, one_mul,
      Finsupp.single_apply] at key
    simp only [zero, Prod.mk.injEq, and_true, sub_self] at key
    rw [show e x y 0 = shiftPart M M 0 (convolve s₀ c + convolve c s₀) x y 0 by
      simp only [e, a, Pi.add_apply, convolve_shiftPart_left H.hasLevelShift,
        convolve_shiftPart_right H.hasLevelShift, shiftPart]
      norm_num
      split_ifs <;> simp]
    by_cases hy : y = x
    · subst hy
      simpa [shiftPart] using key
    · simp only [shiftPart, Pi.add_apply, key, Ne.symm hy, if_false, ite_self, if_neg hy]
  have htri : IsTriangular (Equiv.refl G) (fun y => -M y) e :=
    ⟨fun x => by simp [he0], fun x y n hne => by
      rcases eq_or_ne n 0 with rfl | hn
      · rw [he0] at hne
        exact Or.inl ⟨by simpa using hne, rfl⟩
      · have hd := hedeg x y n hne
        have hpos : 0 ≤ n := by
          by_contra hlt
          exact hne (((ha.convolve hc).add (hc.convolve ha)).neg x y n (not_le.1 hlt))
        right
        simp only [Equiv.refl_apply]
        omega⟩
  have hebij := bijective_levelMap_of_isTriangular htri
    (((ha.convolve hc).add (hc.convolve ha)).isSummable Flavour.minus.levels)
  set δ := levelMap c Flavour.minus.levels
  set S := levelMap a Flavour.minus.levels
  set U := lowerLevel (ZMod 2) G Flavour.minus.levels
  set A := levelMap e Flavour.minus.levels
  have hA : A = δ ∘ₗ S + S ∘ₗ δ := by
    rw [levelMap_comp_levelMap ha hc, levelMap_comp_levelMap hc ha,
      ← levelMap_add ((ha.convolve hc).isSummable _) ((hc.convolve ha).isSummable _)]
  let E := LinearEquiv.ofBijective A hebij
  have hδE : ∀ v, E.symm (δ v) = δ (E.symm v) := fun v => E.injective (by
    rw [E.apply_symm_apply]
    conv_lhs => rw [show v = A (E.symm v) from (E.apply_symm_apply v).symm]
    change δ (A _) = A (δ _)
    have hd : ∀ w, δ (δ w) = 0 := LinearMap.congr_fun hsq
    simp [hA, hd])
  have hUS : ∀ v, U (S v) = S (U v) := fun v =>
    lowerLevel_levelMap _ (ha.isSummable _) ha.neg v
  have hUE : ∀ v, E.symm (U v) = U (E.symm v) := fun v => E.injective (by
    rw [E.apply_symm_apply]
    change U v = A (U _)
    rw [← lowerLevel_levelMap _ (((ha.convolve hc).add (hc.convolve ha)).isSummable _)
      ((ha.convolve hc).add (hc.convolve ha)).neg]
    exact congrArg U (E.apply_symm_apply v).symm)
  refine ⟨IsEquivariantChainMap.id, ⟨by simp, by simp⟩, E.symm.toLinearMap ∘ₗ S,
    LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← hUS, hUE]
  · change v - 0 = δ (E.symm (S v)) + E.symm (S (δ v))
    rw [sub_zero, ← hδE, ← map_add, LinearEquiv.eq_symm_apply]
    exact LinearMap.congr_fun hA v

end FloerTheory.VertexShift

end
