/-
Groups of capped systems pass from a system of a diagram and to systems of all its data.
-/
import Canon.Lemmas.FloerTheory.SuturedCappings.Proofs.SameGroups
import Canon.Lemmas.FloerTheory.SuturedFamily.Proofs.MixedSystems

/-!
# The group of capped systems of one system

A system of a diagram whose large cappings can be chosen to link only linked generators has for
generic paths the group of one capped system, which does not depend on the path, the data or the
capping.  Conversely a group of capped systems is the homology of some system for all data.

## Main results

* `FarFloer.Sutured.exists_hasCappedGroup_of_orientations`: the group of a system.
* `FarFloer.Sutured.HasCappedGroup.exists_orientations`: a system with the group.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

open Based in
/-- A generic path of an admissible based diagram is one of the data with finitely many counted
orbits. -/
theorem holdsForGenericPath_isPath_finite {B : BasedDiagram} (A : AnalyticData B)
    (hB : B.IsAdmissible) : A.HoldsForGenericPath fun J =>
      A.IsPath J ∧ ∀ x y, Finite (Signs.HatOrbit (D := B) J x y) :=
  have : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩
  (A.holdsForGenericPath_isHatRegular Orientation.two_lt_four
    Orientation.four_ne_top).and_isPath.mono fun _ hJ =>
      ⟨hJ.2, fun _ _ => Signs.finite_hatOrbit A Orientation.two_lt_four Orientation.four_ne_top hB
        hJ.2 hJ.1 _ _⟩

open Based in
/-- A system of an admissible based diagram has one group for generic paths. -/
theorem exists_group_of_system {B : BasedDiagram} {A : AnalyticData B} (hB : B.IsAdmissible)
    (oB : Systems A) : ∃ (G : Type) (_ : AddCommGroup G),
      A.HoldsForGenericPath fun J => Nonempty (hatGroup oB J ≃+ G) := by
  obtain ⟨o₁, hiso⟩ := hasHatPartners_self hB A A oB
  obtain ⟨J₀, h₀, -⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath hiso hiso
  refine ⟨hatGroup oB J₀, inferInstance, NearlySymmetricData.HoldsForGenericPath.mono hiso
    fun J hJ => ?_⟩
  obtain ⟨J', ⟨e⟩, ⟨e'⟩⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath hJ h₀
  exact ⟨e.trans e'.symm⟩

open Based in
/-- **A system with the group.**  For all data an admissible diagram has a system with the group
of its capped systems for generic paths. -/
theorem HasCappedGroup.exists_orientations {G : Type} [AddCommGroup G] {D : BalancedDiagram γ}
    [Nonempty D.Surface] (hG : HasCappedGroup G D) (hD : D.IsAdmissible)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ or : T.Orientations,
      T.HoldsForGenericPath fun J => Nonempty (T.homology J or univ ≃+ G) := by
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · obtain ⟨e⟩ := hG.1 hs
    obtain ⟨or⟩ := _root_.Sutured.SurfaceFloerData.nonempty_orientations T
    exact ⟨or, SurfaceFloerData.holdsForGenericPath_of_forall fun J =>
      (nonempty_homology_equiv_int_of_size_eq_zero hs J or).map fun f => f.trans e.symm⟩
  obtain ⟨K₀, hK₀, hcap⟩ := hG.2 hs
  obtain ⟨Ki, hKi, hVi, houti⟩ := D.exists_compact_inner T
  obtain ⟨L, hL, hreal⟩ := exists_compact_realisesDomains T
  have hK : IsCompact (K₀ ∪ (Ki ∪ L)) := hK₀.union (hKi.union hL)
  have hV : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K₀ ∪ (Ki ∪ L)) → x ∈ T.nearDiagonal :=
    fun x ⟨a, ha, hna⟩ => hVi x ⟨a, ha, fun hm => hna (Or.inr (Or.inl hm))⟩
  have hout := fun p (hp : p ∉ K₀ ∪ (Ki ∪ L)) => houti p fun hm => hp (Or.inr (Or.inl hm))
  obtain ⟨C⟩ := D.exists_capping hK
  obtain ⟨A, hA, -, hgen⟩ := exists_cappedData C hK hV hs
  obtain ⟨oC, hoC⟩ := hcap C hK subset_union_left A
  obtain ⟨or, hiso⟩ := (hasSystemTransfer γ D C T hs hD hK hV hout
    (hreal.mono (subset_union_right.trans subset_union_right)) A hA).2 oC
  refine ⟨or, hgen _ _ (hoC.and
    (holdsForGenericPath_isPath_finite A (isAdmissible_cappedDiagram C hs hD)))
    fun J J₁ he ⟨⟨e⟩, hJ₁, hfin⟩ => ?_⟩
  exact (hiso J J₁ he hJ₁ hfin).map fun f => f.trans e

open Based in
/-- **The group of a system.**  When all large compact sets have cappings that link only linked
generators, every system of an admissible diagram has, for generic paths, a group of the capped
systems. -/
theorem exists_hasCappedGroup_of_orientations {D : BalancedDiagram γ} [Nonempty D.Surface]
    (hD : D.IsAdmissible)
    (hlinked : ∀ {K : Set D.Surface}, IsCompact K → ∃ C : D.Capping K, IsLinkedCapping C)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations) :
    ∃ (G : Type) (_ : AddCommGroup G),
      T.HoldsForGenericPath (fun J => Nonempty (T.homology J or univ ≃+ G)) ∧
        HasCappedGroup G D := by
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · exact ⟨ℤ, inferInstance, SurfaceFloerData.holdsForGenericPath_of_forall fun J =>
      nonempty_homology_equiv_int_of_size_eq_zero hs J or,
      fun _ => ⟨AddEquiv.refl ℤ⟩, fun h => absurd hs h.ne'⟩
  obtain ⟨Kc, hKc, hsame⟩ := exists_core_hasSameHatGroups D hD hs
  obtain ⟨Ki, hKi, hVi, houti⟩ := D.exists_compact_inner T
  obtain ⟨L, hL, hreal⟩ := exists_compact_realisesDomains T
  have hK : IsCompact (Kc ∪ (Ki ∪ L)) := hKc.union (hKi.union hL)
  have hV : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ Kc ∪ (Ki ∪ L)) → x ∈ T.nearDiagonal :=
    fun x ⟨a, ha, hna⟩ => hVi x ⟨a, ha, fun hm => hna (Or.inr (Or.inl hm))⟩
  have hout := fun p (hp : p ∉ Kc ∪ (Ki ∪ L)) => houti p fun hm => hp (Or.inr (Or.inl hm))
  obtain ⟨C, hC⟩ := hlinked hK
  have hB := isAdmissible_cappedDiagram C hs hD
  obtain ⟨A, hA, -, hgen⟩ := exists_cappedData C hK hV hs
  obtain ⟨oC, hiso⟩ := exists_capped_system_of_linked C hC hs hK hV hout
    (hreal.mono (subset_union_right.trans subset_union_right)) hA or
  obtain ⟨G, hG, hgroup⟩ := exists_group_of_system hB oC
  refine ⟨G, hG, hgen _ _ (hgroup.and
    (holdsForGenericPath_isPath_finite A hB))
    fun J J₁ he ⟨⟨e⟩, hJ₁, hfin⟩ => (hiso J J₁ he hJ₁ hfin).map fun f => f.trans e,
    fun h => absurd h hs.ne', fun h => ⟨Kc, hKc, fun {K'} C' _ hK' A' => ?_⟩⟩
  obtain ⟨oC', hpair⟩ := (hsame C' C (hK'.trans fun p hp => C'.subset_source hp)
    fun p hp => C.subset_source (Or.inl hp)).1 A' A oC
  obtain ⟨J, hJ, ⟨e⟩⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath hpair hgroup
  exact ⟨oC', NearlySymmetricData.HoldsForGenericPath.mono hJ fun J' ⟨f⟩ => ⟨f.symm.trans e⟩⟩

end FarFloer.Sutured

end
