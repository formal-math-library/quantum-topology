/-
Lemmas only: one capped system with given groups for all Spin^c structures.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Family

/-!
# One capped system for all structures

A class of disks of a capping joins generators of one structure of the diagram.  So the systems of a
capping that have the groups of the single structures can be put together to one system, and this
gives, for all data of the diagram, a system with capped signs and with all these groups.

## Main results

* `FurtherTheory.SuturedGraded.exists_cappedOrientations_of_groups`: a system with capped signs and
  with given groups of all structures.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace FarFloer FarFloer.Sutured
open FarFloer.Based (AnalyticData Systems cappedDiagram IsHatClass)

noncomputable section

namespace FurtherTheory.SuturedGraded

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {H : γ.Spinc → ModuleCat.{0} ℤ}

/-- **Capped systems put together.**  Systems of a capping chosen for the structures of the diagram
give one with the group of each structure that the system chosen for it has. -/
theorem exists_hatGroupOn_eq [Nonempty D.Surface] {K : Set D.Surface} (C : D.Capping K)
    (h : 0 < D.size) {A : AnalyticData (cappedDiagram C h)} (os : γ.Spinc → Systems A) :
    ∃ oC : Systems A, ∀ J s,
      hatGroupOn oC J (cappedIn {s} C h) = hatGroupOn (os s) J (cappedIn {s} C h) := by
  choose cls hcls using fun x : D.Generator => (D.existsUnique_isGeneratorSpinc x).exists
  have huniq : ∀ {x s}, D.IsGeneratorSpinc x s → cls x = s := fun h =>
    (D.existsUnique_isGeneratorSpinc _).unique (hcls _) h
  have hc : ∀ u v : (cappedDiagram C h).Generator,
      WhitneyClass (torus (range ∘ (cappedDiagram C h).lower))
        (torus (range ∘ (cappedDiagram C h).upper)) u.1 v.1 →
      cls (C.generatorEquiv.symm u) = cls (C.generatorEquiv.symm v) := fun u v φ => by
    obtain ⟨x, rfl⟩ := C.generatorEquiv.surjective u
    obtain ⟨y, rfl⟩ := C.generatorEquiv.surjective v
    obtain ⟨s, hx, hy⟩ := exists_isGeneratorSpinc_of_capped_class C φ
    rw [C.generatorEquiv.symm_apply_apply, C.generatorEquiv.symm_apply_apply, huniq hx, huniq hy]
  refine ⟨glueSystems (fun u => cls (C.generatorEquiv.symm u)) hc os, fun J s => ?_⟩
  have hd : (glueSystems (fun u => cls (C.generatorEquiv.symm u)) hc os).signedDifferential J
      (IsHatClass (cappedDiagram C h)) (cappedIn {s} C h) =
        (os s).signedDifferential J (IsHatClass (cappedDiagram C h)) (cappedIn {s} C h) := by
    unfold CoherentOrientation.signedDifferential
    refine congrArg _ (funext fun u => finsum_congr fun v => ?_)
    obtain ⟨_, x, hx, rfl⟩ := u
    rw [glueSystems_signedCount, C.generatorEquiv.symm_apply_apply,
      show cls x = s from hx _ (hcls x)]
  unfold hatGroupOn CoherentOrientation.signedHomology
  rw [hd]

/-- **One capped system for all structures.**  Around a large compact set every capping has, for all
data, a system with given groups of the single structures. -/
theorem exists_cappedSystem_of_groups [Nonempty D.Surface] (hH : ∀ s, HasGroupIn {s} (H s) D)
    (h : 0 < D.size) : ∃ K₀ : Set D.Surface, IsCompact K₀ ∧
      ∀ {K : Set D.Surface} (C : D.Capping K), IsCompact K → K₀ ⊆ K →
        ∀ A : AnalyticData (cappedDiagram C h), ∃ oC : Systems A, ∀ s,
          A.HoldsForGenericPath fun J => Nonempty (hatGroupOn oC J (cappedIn {s} C h) ≃+ H s) := by
  have := finite_generator (D := D)
  choose cls hcls using fun x : D.Generator => (D.existsUnique_isGeneratorSpinc x).exists
  choose Kc hKc hcap using fun x : D.Generator => (hH (cls x)).2 h
  refine ⟨⋃ x, Kc x, isCompact_iUnion hKc, fun C hK hsub A => ?_⟩
  have key : ∀ s, ∃ oC : Systems A, A.HoldsForGenericPath fun J =>
      Nonempty (hatGroupOn oC J (cappedIn {s} C h) ≃+ H s) := fun s => by
    by_cases hx : ∃ x, cls x = s
    · obtain ⟨x, rfl⟩ := hx
      exact hcap x C hK ((subset_iUnion Kc x).trans hsub) A
    · have : IsEmpty ↥(generatorsIn {s} D) :=
        ⟨fun x => hx ⟨x.1, (mem_generatorsIn_iff (hcls x.1)).1 x.2⟩⟩
      have : IsEmpty ↥(cappedIn {s} C h) :=
        ⟨fun ⟨_, x, hx, _⟩ => IsEmpty.false (α := ↥(generatorsIn {s} D)) ⟨x, hx⟩⟩
      have := (hH s).subsingleton_of_isEmpty h
      obtain ⟨oC⟩ := Based.nonempty_systems A
      refine ⟨oC, Based.NearlySymmetricData.HoldsForGenericPath.mono
        (A.holdsForGenericPath_forall (P := fun _ _ => True) fun i : Empty => i.elim) fun J _ => ?_⟩
      have := subsingleton_hatGroupOn_of_isEmpty oC J (cappedIn {s} C h)
      exact nonempty_addEquiv_of_subsingleton _ _
  choose os hos using key
  obtain ⟨oC, hoC⟩ := exists_hatGroupOn_eq C h os
  exact ⟨oC, fun s => Based.NearlySymmetricData.HoldsForGenericPath.mono (hos s) fun J hJ =>
    hoC J s ▸ hJ⟩

/-- **A system with capped signs and given groups** of all structures exists for all data. -/
theorem exists_cappedOrientations_of_groups [Nonempty D.Surface]
    (hH : ∀ s, HasGroupIn {s} (H s) D) (hD : D.IsAdmissible)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ or : T.Orientations, HasCappedSigns D T or ∧
      ∀ s, T.HoldsForGenericPath fun J => Nonempty (T.spincHomology J or s ≃+ H s) := by
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · obtain ⟨or⟩ := _root_.Sutured.SurfaceFloerData.nonempty_orientations T
    refine ⟨or, fun h => absurd hs h.ne', fun s =>
      SurfaceFloerData.holdsForGenericPath_of_forall fun J => ?_⟩
    obtain ⟨e⟩ := (hH s).1 hs
    obtain ⟨f⟩ := nonempty_homology_equiv_of_size_eq_zero hs J or (generatorsIn {s} D)
    rw [generatorsIn_singleton] at e f
    exact ⟨f.trans e.symm⟩
  obtain ⟨K₀, hK₀, hcap⟩ := exists_cappedSystem_of_groups hH hs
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
  refine ⟨or, hQ, fun s => hgen _ _ ((hoC s).and
    (holdsForGenericPath_isPath_finite A (Based.isAdmissible_cappedDiagram C hs hD)))
    fun J J₁ he ⟨⟨e⟩, hJ₁, hfin⟩ => ?_⟩
  obtain ⟨f⟩ := nonempty_homology_addEquiv_capped C hK hV hout hw (hA J) he hJ₁ hfin
    (generatorsIn {s} D)
  have g := f.trans e
  rw [generatorsIn_singleton] at g
  exact ⟨g⟩

end FurtherTheory.SuturedGraded

end
