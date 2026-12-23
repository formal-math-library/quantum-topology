/-
Oriented tubes of links in closed oriented 3-manifolds, and their meridians in first homology.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Knot.TubeExistenceCompact

/-!
# Oriented tubes and meridians

## Main results

* `FurtherTheorems.TorresFormula.exists_tube_preservesOrientation`: a link in a closed oriented
  3-manifold has an orientation-preserving tube.
* `FurtherTheorems.TorresFormula.abelianizationCongr_meridianHomology_eq`: in the first homology of the
  complement of a component the meridians of two such tubes agree.
-/

open scoped Manifold ContDiff
open Set

namespace FurtherTheorems.TorresFormula

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- **Oriented tubes around links in closed oriented three-manifolds.** -/
theorem exists_tube_preservesOrientation [CompactSpace M] [T2Space M] (L : Knot.Link (𝓡 3) M n)
    (o : Manifold.Orientation (𝓡 3) M) : ∃ T : Knot.Tube L, T.PreservesOrientation o := by
  classical
  have hcpt : ∀ i, IsCompact (range (L i)) := fun i =>
    Function.Periodic.compact_of_continuous (c := 2 * Real.pi) (L.periodic i) (by positivity)
      (L.contMDiff i).continuous
  have hsep : ∀ i, ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧ range (L i) ⊆ A ∧
      (⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (L j)) ⊆ B ∧ Disjoint A B := fun i =>
    SeparatedNhds.of_isCompact_isCompact (hcpt i)
      ((toFinite _).isCompact_biUnion fun j _ => hcpt j)
      (disjoint_iUnion₂_right.2 fun j hj => disjoint_left.2 fun x ⟨s, hs⟩ ⟨t, ht⟩ =>
        hj (L.injective (ht.trans hs.symm)).1)
  choose A B hA hB hLA hLB hAB using hsep
  choose T hT hTV using fun i =>
    (L.component i).exists_tube_subset_of_compactSpace o
      (V := A i ∩ ⋂ j ∈ ({i}ᶜ : Set (Fin n)), B j)
      ((hA i).inter ((toFinite _).isOpen_biInter fun j _ => hB j))
      (subset_inter (hLA i) (subset_iInter₂ fun j hj => fun x hx =>
        hLB j (mem_biUnion (x := i) (Ne.symm hj) hx)))
  refine ⟨{ toFun := fun i => T i 0
            contMDiff' := fun i => (T i).contMDiff 0
            periodic' := fun i => (T i).periodic 0
            mfderiv_injective' := fun i => (T i).mfderiv_injective 0
            injective' := fun i j s t w w' h => ?_
            core' := fun i => (T i).core 0 }, fun i => hT i 0⟩
  obtain rfl : i = j := by
    by_contra hne
    exact disjoint_left.1 (hAB i) (hTV i 0 (s, w)).1
      (mem_iInter₂.1 (h ▸ hTV j 0 (t, w')).2 i hne)
  obtain ⟨-, hw, hk⟩ := (T i).injective h
  exact ⟨rfl, hw, hk⟩

open FundamentalGroup in
/-- A class of the first homology that is moved to another base point does not depend on the path
along which it is moved. -/
theorem abelianizationCongr_mulEquivOfPath_eq {X : Type*} [TopologicalSpace X] {x y : X}
    (p q : Path x y) (a : Abelianization (FundamentalGroup X x)) :
    (fundamentalGroupMulEquivOfPath p).abelianizationCongr a =
      (fundamentalGroupMulEquivOfPath q).abelianizationCongr a := by
  obtain ⟨g, rfl⟩ : ∃ g, Abelianization.of g = a := QuotientGroup.mk_surjective a
  exact abelianization_mulEquivOfPath_eq p q g

open FundamentalGroup in
/-- A class of the first homology can be moved along two paths one after the other. -/
theorem abelianizationCongr_mulEquivOfPath_trans {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) (a : Abelianization (FundamentalGroup X x)) :
    (fundamentalGroupMulEquivOfPath (p.trans q)).abelianizationCongr a =
      (fundamentalGroupMulEquivOfPath q).abelianizationCongr
        ((fundamentalGroupMulEquivOfPath p).abelianizationCongr a) := by
  obtain ⟨g, rfl⟩ : ∃ g, Abelianization.of g = a := QuotientGroup.mk_surjective a
  exact congrArg Abelianization.of (fundamentalGroupMulEquivOfPath_trans p q g)

open FundamentalGroup in
/-- Moved to one base point, the classes of the meridians of a component with respect to two tubes
that preserve orientation agree in the first homology of the complement of the component. -/
theorem abelianizationCongr_meridianHomology_eq [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    {T T' : Knot.Tube L} (hT : T.PreservesOrientation o) (hT' : T'.PreservesOrientation o)
    (i : Fin n) (γ : Path (T'.framingBase i) (T.framingBase i)) :
    (fundamentalGroupMulEquivOfPath γ).abelianizationCongr (T'.meridianHomology i) =
      T.meridianHomology i := by
  obtain ⟨-, δ, hδ, -⟩ := T.exists_path_meridian_parallel T' hT hT' i (T.torusLoop i 1 0)
    (T.torusLoop i 0 1) (T'.torusLoop i 1 0) (T'.torusLoop i 0 1)
    (fun s => by simp [Knot.Tube.torusLoop]) (fun s => by simp [Knot.Tube.torusLoop])
    (fun s => by simp [Knot.Tube.torusLoop]) (fun s => by simp [Knot.Tube.torusLoop])
  let ι : C(L.complement, ↥(range (L i))ᶜ) :=
    ⟨fun x => ⟨x, fun ⟨t, ht⟩ => (L.mem_complement _).1 x.2 i t ht⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hm : ∀ S : Knot.Tube L, (S.torusLoop i 1 0).map ι.continuous = S.meridianLoop i := fun S =>
    Path.ext (funext fun s => Subtype.ext (by
      simp [ι, Knot.Tube.torusLoop]
      rfl))
  have h1 := congrArg (fun g => Abelianization.of (map ι _ g)) hδ
  simp only [map_fundamentalGroupMulEquivOfPath] at h1
  change Abelianization.of (fundamentalGroupMulEquivOfPath γ
    (fromPath (Path.Homotopic.Quotient.mk (T'.meridianLoop i)))) =
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk (T.meridianLoop i)))
  rw [abelianization_mulEquivOfPath_eq γ (δ.map ι.continuous), ← hm, ← hm]
  exact h1

open FundamentalGroup in
/-- A loop with the same points as another one, moved to its base point, has the same class in the
first homology. -/
theorem abelianizationCongr_eq {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a a)
    (q : Path b b) (h : ∀ s, p s = q s) (γ : Path a b) :
    (fundamentalGroupMulEquivOfPath γ).abelianizationCongr
        (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk p))) =
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk q)) := by
  obtain rfl : a = b := by
    have h0 := h 0
    rwa [p.source, q.source] at h0
  obtain rfl : p = q := Path.ext (funext h)
  rw [abelianizationCongr_mulEquivOfPath_eq γ (Path.refl _)]
  exact congrArg Abelianization.of (fundamentalGroupMulEquivOfPath_refl _)

open FundamentalGroup in
/-- A loop that runs backwards through another one, moved to its base point, is its inverse in the
first homology. -/
theorem abelianizationCongr_eq_inv {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a a)
    (q : Path b b) (h : ∀ s, p s = q (unitInterval.symm s)) (γ : Path a b) :
    (fundamentalGroupMulEquivOfPath γ).abelianizationCongr
        (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk p))) =
      (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk q)))⁻¹ := by
  obtain rfl : a = b := by
    have h0 := h 0
    rwa [p.source, unitInterval.symm_zero, q.target] at h0
  obtain rfl : p = q.symm := Path.ext (funext h)
  rw [abelianizationCongr_mulEquivOfPath_eq γ (Path.refl _), ← map_inv]
  exact congrArg Abelianization.of (fundamentalGroupMulEquivOfPath_refl _)

open FundamentalGroup in
omit [IsManifold (𝓡 3) ∞ M] in
/-- The meridian of the conjugate tube `(t, w) ↦ T i (t, conj w)` is the inverse of the meridian of
the tube `T` in the first homology of the complement of the component. -/
theorem abelianizationCongr_meridianHomology_conj (T : Knot.Tube L) (i : Fin n)
    (γ : Path (T.framingBase i) (T.conj.framingBase i)) :
    (fundamentalGroupMulEquivOfPath γ).abelianizationCongr (T.meridianHomology i) =
      (T.conj.meridianHomology i)⁻¹ := by
  refine abelianizationCongr_eq_inv _ _ (fun s => Subtype.ext ?_) γ
  change T i (0, Complex.exp (2 * Real.pi * s * Complex.I)) = T i (0, (starRingEnd ℂ)
    (Complex.exp (2 * Real.pi * (unitInterval.symm s : ℝ) * Complex.I)))
  rw [← Complex.exp_conj, unitInterval.coe_symm_eq, ← Complex.exp_periodic ((starRingEnd ℂ) _)]
  congr 3
  have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  simp [h2]
  ring

end FurtherTheorems.TorresFormula
