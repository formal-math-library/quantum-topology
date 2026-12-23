/-
Lemmas only: groups of chosen generators pass from a system of a diagram and to systems of its data.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Selection
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.OuterGroupTransfer

/-!
# The group of one system on the chosen generators

A system of a diagram with the signs of a capped system has on the generators with structures in
a given set the group of the capped system on their images.  So a system of a diagram whose large
cappings can be chosen to link only linked generators has such a group, and conversely a group is,
for all data, that of some system.

## Main results

* `FurtherTheory.SuturedGraded.exists_hasGroupIn_of_orientations`: the group of a system.
* `FurtherTheory.SuturedGraded.HasGroupIn.exists_orientations`: a system with the group.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace FarFloer FarFloer.Sutured
open FarFloer.Based (AnalyticData Systems cappedDiagram)

noncomputable section

namespace FurtherTheory.SuturedGraded

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {O : Set γ.Spinc} {D : BalancedDiagram γ} [Nonempty D.Surface]

/-- Without circles the homology is free on the generators. -/
theorem nonempty_homology_equiv_of_size_eq_zero (hs : D.size = 0)
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (J : T.Path) (or : T.Orientations)
    (G : Set D.Generator) : Nonempty (T.homology J or G ≃+ (↥G →₀ ℤ)) := by
  have h : ∀ x y : D.Generator, or.signedCount J.1 x y (D.IsCounted x y) = 0 := fun x y =>
    finsum_eq_zero_of_forall_eq_zero fun φ =>
      if_neg (D.not_isCounted_of_size_eq_zero hs x y φ)
  have h0 : or.signedDifferential J.1 D.IsCounted G = 0 :=
    Finsupp.lhom_ext fun x a => by simp [CoherentOrientation.signedDifferential, h]
  unfold SurfaceFloerData.homology CoherentOrientation.signedHomology
  rw [h0]
  exact ⟨((Submodule.quotEquivOfEqBot _ (by simp [Submodule.submoduleOf])).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)).toAddEquiv⟩

/-- **A system with the group.**  For all data an admissible diagram has a system with capped
signs and, for generic paths, with the group on the chosen generators. -/
theorem HasGroupIn.exists_orientations {G : Type} [AddCommGroup G]
    (hG : HasGroupIn O G D) (hD : D.IsAdmissible)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ or : T.Orientations, HasCappedSigns D T or ∧
      T.HoldsForGenericPath fun J => Nonempty (T.homology J or (generatorsIn O D) ≃+ G) := by
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · obtain ⟨e⟩ := hG.1 hs
    obtain ⟨or⟩ := _root_.Sutured.SurfaceFloerData.nonempty_orientations T
    exact ⟨or, fun h => absurd hs h.ne', SurfaceFloerData.holdsForGenericPath_of_forall fun J =>
      (nonempty_homology_equiv_of_size_eq_zero hs J or _).map fun f => f.trans e.symm⟩
  obtain ⟨K₀, hK₀, hcap⟩ := hG.2 hs
  obtain ⟨Ki, hKi, hVi, houti⟩ := D.exists_compact_inner T
  obtain ⟨L, hL, hreal⟩ := exists_compact_realisesDomains T
  have hK : IsCompact (K₀ ∪ (Ki ∪ L)) := hK₀.union (hKi.union hL)
  have hV : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K₀ ∪ (Ki ∪ L)) → x ∈ T.nearDiagonal :=
    fun x ⟨a, ha, hna⟩ => hVi x ⟨a, ha, fun hm => hna (Or.inr (Or.inl hm))⟩
  have hout := fun p (hp : p ∉ K₀ ∪ (Ki ∪ L)) => houti p fun hm => hp (Or.inr (Or.inl hm))
  obtain ⟨C⟩ := D.exists_capping hK
  obtain ⟨A, hA, -, hgen⟩ := Based.exists_cappedData C hK hV hs
  obtain ⟨oC, hoC⟩ := hcap C hK subset_union_left A
  obtain ⟨or, hQ, hw, -⟩ := exists_hasCappedSigns C hs hK hV hout
    (hreal.mono (subset_union_right.trans subset_union_right)) hA
    (fun P R hR hP => hgen R P hR hP) oC
  refine ⟨or, hQ, hgen _ _ (hoC.and
    (holdsForGenericPath_isPath_finite A (Based.isAdmissible_cappedDiagram C hs hD)))
    fun J J₁ he ⟨⟨e⟩, hJ₁, hfin⟩ => ?_⟩
  exact (nonempty_homology_addEquiv_capped C hK hV hout hw (hA J) he hJ₁ hfin
    (generatorsIn O D)).map
    fun f => f.trans e

/-- **The group of a system.**  When a diagram has a core and all large compact sets have cappings
that link only linked generators, every system has, for generic paths, a group of the capped
systems on the chosen generators. -/
theorem exists_hasGroupIn_of_orientations (hD : D.IsAdmissible)
    (hcore : HasCoreIn O D)
    (hlinked : ∀ {K : Set D.Surface}, IsCompact K → ∃ C : D.Capping K, IsLinkedCapping C)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations) :
    ∃ (G : Type) (_ : AddCommGroup G),
      T.HoldsForGenericPath (fun J => Nonempty (T.homology J or (generatorsIn O D) ≃+ G)) ∧
        HasGroupIn O G D := by
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · exact ⟨↥(generatorsIn O D) →₀ ℤ, inferInstance,
      SurfaceFloerData.holdsForGenericPath_of_forall fun J =>
        nonempty_homology_equiv_of_size_eq_zero hs J or _,
      fun _ => ⟨AddEquiv.refl _⟩, fun h => absurd hs h.ne'⟩
  obtain ⟨Kc, hKc, hsame⟩ := hcore hs
  obtain ⟨Ki, hKi, hVi, houti⟩ := D.exists_compact_inner T
  obtain ⟨L, hL, hreal⟩ := exists_compact_realisesDomains T
  have hK : IsCompact (Kc ∪ (Ki ∪ L)) := hKc.union (hKi.union hL)
  have hV : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ Kc ∪ (Ki ∪ L)) → x ∈ T.nearDiagonal :=
    fun x ⟨a, ha, hna⟩ => hVi x ⟨a, ha, fun hm => hna (Or.inr (Or.inl hm))⟩
  have hout := fun p (hp : p ∉ Kc ∪ (Ki ∪ L)) => houti p fun hm => hp (Or.inr (Or.inl hm))
  obtain ⟨C, hC⟩ := hlinked hK
  have hB := Based.isAdmissible_cappedDiagram C hs hD
  obtain ⟨A, hA, -, hgen⟩ := Based.exists_cappedData C hK hV hs
  obtain ⟨oC, hw⟩ := exists_weighted_system_of_linked C hC hs hK hV hout
    (hreal.mono (subset_union_right.trans subset_union_right)) hA or
  obtain ⟨G, hG, hgroup⟩ :=
    exists_group_of_system_on hB (isClassClosed_cappedIn (O := O) C hs) oC
  refine ⟨G, hG, hgen _ _
    (hgroup.and (holdsForGenericPath_isPath_finite A hB))
    fun J J₁ he ⟨⟨e⟩, hJ₁, hfin⟩ =>
      (nonempty_homology_addEquiv_capped C hK hV hout hw (hA J) he hJ₁ hfin
        (generatorsIn O D)).map
        fun f => f.trans e,
    fun h => absurd h hs.ne', fun h => ⟨Kc, hKc, fun {K'} C' _ hK' A' => ?_⟩⟩
  exact exists_systems_of_selectedPartners (hsame C' C (hK'.trans C'.subset_source)
    (subset_union_left.trans C.subset_source)) oC hgroup A'

end FurtherTheory.SuturedGraded

end
