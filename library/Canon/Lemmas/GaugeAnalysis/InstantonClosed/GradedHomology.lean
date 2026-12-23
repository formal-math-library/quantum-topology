/-
The algebra of the instanton complex graded modulo eight.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Canon.InstantonFloer.Closed.Continuation

/-!
# The complex graded modulo eight

Complexes with parts in the degrees of `ℤ/8`, and the instanton complex of classes which all
have a degree. The differential is not asked to square to zero.

* `FarTopology.InstantonClosed.nonempty_homology_equiv_pi`: the homology is the product of its
  parts in the eight degrees.
* `FarTopology.InstantonClosed.map_differential_degreePart_le`,
  `FarTopology.InstantonClosed.map_continuationMap_degreePart_le`: the differential lowers and
  a continuation map keeps degrees as soon as the counted solutions do.
* `FarTopology.InstantonClosed.isDegreeQuasiIso_of_homotopies`: a chain map with inverses up to
  homotopy on both sides is a quasi-isomorphism in every degree.
* `FarTopology.InstantonClosed.isDegreeQuasiIso_of_any_homotopies`: on free complexes graded by
  the generators the homotopies may have any degree.
* `FarTopology.InstantonClosed.nonempty_degreeHomology_equiv`: it gives isomorphisms of the
  homology in every degree.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

section Algebra

variable {α : Type*} (D : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)) (dg : α → ZMod 8)

/-- The chains on the generators of degree `j`. -/
abbrev gradedPart (j : ZMod 8) : Submodule ℤ (α →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {a | dg a = j}

/-- The component of degree `j` of a chain, as a linear map. -/
def component (j : ZMod 8) : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ) :=
  (Finsupp.supported ℤ ℤ {a | dg a = j}).subtype ∘ₗ Finsupp.restrictDom ℤ ℤ {a | dg a = j}

/-- The coefficients of a component. -/
theorem component_apply (j : ZMod 8) (x : α →₀ ℤ) (a : α) :
    component dg j x a = if dg a = j then x a else 0 := by
  simp [component, Finsupp.restrictDom, Finsupp.filter_apply]

/-- A component lies in its degree. -/
theorem component_mem (j : ZMod 8) (x : α →₀ ℤ) : component dg j x ∈ gradedPart dg j :=
  (Finsupp.restrictDom ℤ ℤ {a | dg a = j} x).2

/-- The component of a chain of degree `i` in the degree `j`. -/
theorem component_of_mem {i j : ZMod 8} {x : α →₀ ℤ} (hx : x ∈ gradedPart dg i) :
    component dg j x = if i = j then x else 0 := by
  ext a
  rw [component_apply]
  by_cases hax : x a = 0
  · split_ifs <;> simp [hax]
  · have ha : dg a = i := hx (Finsupp.mem_support_iff.2 hax)
    split_ifs <;> simp_all

/-- A chain is the sum of its components. -/
theorem sum_component (x : α →₀ ℤ) : ∑ j, component dg j x = x := by
  ext a
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (dg a)]
  · simp [component_apply]
  · exact fun j _ hj => by simp [component_apply, Ne.symm hj]
  · simp

variable {D dg}

/-- An endomorphism lowering degrees commutes with components up to the shift of degree. -/
theorem component_map (hD : ∀ j, (gradedPart dg (j + 1)).map D ≤ gradedPart dg j) (j : ZMod 8)
    (x : α →₀ ℤ) : component dg j (D x) = D (component dg (j + 1) x) := by
  conv_lhs => rw [← sum_component dg x, map_sum, map_sum]
  rw [Finset.sum_eq_single (j + 1)]
  · rw [component_of_mem dg (hD j ⟨_, component_mem dg _ x, rfl⟩), if_pos rfl]
  · intro i _ hi
    have hm : D (component dg i x) ∈ gradedPart dg (i - 1) :=
      hD (i - 1) ⟨_, by simpa using component_mem dg i x, rfl⟩
    rw [component_of_mem dg hm, if_neg fun h => hi (by simp [← h])]
  · simp

/-- The components of a cycle are cycles. -/
theorem map_component_eq_zero (hD : ∀ j, (gradedPart dg (j + 1)).map D ≤ gradedPart dg j)
    {x : α →₀ ℤ} (hx : D x = 0) (j : ZMod 8) : D (component dg j x) = 0 := by
  simpa [hx] using (component_map hD (j - 1) x).symm

/-- **The homology of a graded endomorphism is the product of its parts.** -/
theorem nonempty_endomorphismHomology_equiv_pi
    (hD : ∀ j, (gradedPart dg (j + 1)).map D ≤ gradedPart dg j) :
    Nonempty (endomorphismHomology D ≃+
      ((j : ZMod 8) → degreeHomology D (gradedPart dg) j)) := by
  let Z := fun j : ZMod 8 => (gradedPart dg j ⊓ D.ker : Submodule ℤ (α →₀ ℤ))
  let q := fun j : ZMod 8 => QuotientAddGroup.mk'
    (((gradedPart dg (j + 1)).map D).toAddSubgroup.addSubgroupOf (Z j).toAddSubgroup)
  let F : D.ker.toAddSubgroup →+ ((j : ZMod 8) → degreeHomology D (gradedPart dg) j) :=
    { toFun := fun x j => q j ⟨component dg j x.1,
        component_mem dg j x.1, map_component_eq_zero hD x.2 j⟩
      map_zero' := by
        funext j
        rw [Pi.zero_apply]
        exact (congrArg (q j) (Subtype.ext (by simp))).trans (map_zero (q j))
      map_add' := fun x y => by
        funext j
        exact (congrArg (q j) (Subtype.ext (map_add (component dg j) x.1 y.1))).trans
          (map_add (q j) ⟨_, component_mem dg j x.1, map_component_eq_zero hD x.2 j⟩
            ⟨_, component_mem dg j y.1, map_component_eq_zero hD y.2 j⟩) }
  have hsurj : Function.Surjective F := by
    intro y
    choose z hz using fun j => QuotientAddGroup.mk'_surjective
      (((gradedPart dg (j + 1)).map D).toAddSubgroup.addSubgroupOf (Z j).toAddSubgroup) (y j)
    refine ⟨⟨∑ j, (z j).1, Submodule.sum_mem _ fun j _ => (z j).2.2⟩, funext fun j => ?_⟩
    refine (congrArg (q j) (Subtype.ext ?_)).trans (hz j)
    simp only [map_sum]
    rw [Finset.sum_eq_single j]
    · rw [component_of_mem dg (z j).2.1, if_pos rfl]
    · exact fun i _ hi => by rw [component_of_mem dg (z i).2.1, if_neg hi]
    · simp
  have hker : F.ker = D.range.toAddSubgroup.addSubgroupOf D.ker.toAddSubgroup := by
    ext x
    constructor
    · intro hx
      have h : ∀ j, ∃ u ∈ gradedPart dg (j + 1), D u = component dg j x.1 := fun j =>
        (QuotientAddGroup.eq_zero_iff
          (N := ((gradedPart dg (j + 1)).map D).toAddSubgroup.addSubgroupOf
          (Z j).toAddSubgroup) _).1 (congrFun (AddMonoidHom.mem_ker.1 hx) j)
      choose u _ hu using h
      exact ⟨∑ j, u j, by rw [map_sum, Finset.sum_congr rfl fun j _ => hu j, sum_component]; rfl⟩
    · rintro ⟨u, hu⟩
      refine AddMonoidHom.mem_ker.2 (funext fun j => ?_)
      refine (QuotientAddGroup.eq_zero_iff _).2 ⟨component dg (j + 1) u, component_mem dg _ u, ?_⟩
      change D (component dg (j + 1) u) = component dg j x.1
      rw [← component_map hD j u]
      exact congrArg (component dg j) hu
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective F hsurj)⟩

variable {C C' : Type*} [AddCommGroup C] [AddCommGroup C'] {E : C →ₗ[ℤ] C}
  {deg : ZMod 8 → Submodule ℤ C} {E' : C' →ₗ[ℤ] C'} {deg' : ZMod 8 → Submodule ℤ C'}
  {φ : C →ₗ[ℤ] C'}

/-- **Inverses up to homotopy give a quasi-isomorphism.** A chain map which keeps degrees and has
degree keeping chain maps as left and right inverses up to degree raising homotopies induces
isomorphisms in every degree. -/
theorem isDegreeQuasiIso_of_homotopies {ψ χ : C' →ₗ[ℤ] C} {k : C →ₗ[ℤ] C} {k' : C' →ₗ[ℤ] C'}
    (hφ : φ ∘ₗ E = E' ∘ₗ φ) (hψ : ψ ∘ₗ E' = E ∘ₗ ψ) (hχ : χ ∘ₗ E' = E ∘ₗ χ)
    (hφdeg : ∀ j, (deg j).map φ ≤ deg' j) (hψdeg : ∀ j, (deg' j).map ψ ≤ deg j)
    (hχdeg : ∀ j, (deg' j).map χ ≤ deg j) (hk : ∀ j, (deg j).map k ≤ deg (j + 1))
    (hk' : ∀ j, (deg' j).map k' ≤ deg' (j + 1))
    (hleft : ψ ∘ₗ φ - LinearMap.id = E ∘ₗ k + k ∘ₗ E)
    (hright : φ ∘ₗ χ - LinearMap.id = E' ∘ₗ k' + k' ∘ₗ E') :
    IsDegreeQuasiIso E deg E' deg' φ := by
  refine ⟨hφ, fun j => ⟨hφdeg j, fun y hy hy0 => ?_, fun x hx hx0 hb => ?_⟩⟩
  · refine ⟨χ y, hχdeg j ⟨y, hy, rfl⟩, ?_, k' y, hk' j ⟨y, hy, rfl⟩, ?_⟩
    · rw [← LinearMap.comp_apply, ← hχ, LinearMap.comp_apply, hy0, map_zero]
    · have h := LinearMap.congr_fun hright y
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.id_apply, hy0, map_zero, add_zero] at h
      exact h.symm
  · obtain ⟨w, hw, hwe⟩ := hb
    refine ⟨ψ w - k x, sub_mem (hψdeg (j + 1) ⟨w, hw, rfl⟩) (hk j ⟨x, hx, rfl⟩), ?_⟩
    have h := LinearMap.congr_fun hleft x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, hx0, map_zero, add_zero] at h
    rw [map_sub, ← LinearMap.comp_apply E ψ, ← hψ, LinearMap.comp_apply, hwe, ← h]
    abel

/-- **A quasi-isomorphism induces an isomorphism of the homology in every degree.** -/
theorem nonempty_degreeHomology_equiv (hφ : IsDegreeQuasiIso E deg E' deg' φ) (j : ZMod 8) :
    Nonempty (degreeHomology E deg j ≃+ degreeHomology E' deg' j) := by
  obtain ⟨hc, hj⟩ := hφ
  obtain ⟨hmap, hsurj, hinj⟩ := hj j
  let Z := (deg j ⊓ E.ker : Submodule ℤ C)
  let Z' := (deg' j ⊓ E'.ker : Submodule ℤ C')
  have hmem : ∀ x ∈ Z, φ x ∈ Z' := fun x hx =>
    ⟨hmap ⟨x, hx.1, rfl⟩, (LinearMap.congr_fun hc x).symm.trans (by simp [show E x = 0 from hx.2])⟩
  let q := QuotientAddGroup.mk' (((deg' (j + 1)).map E').toAddSubgroup.addSubgroupOf
    Z'.toAddSubgroup)
  let g : Z.toAddSubgroup →+ Z'.toAddSubgroup :=
    (φ.toAddMonoidHom.comp Z.toAddSubgroup.subtype).codRestrict _ fun x => hmem x.1 x.2
  have hker : (q.comp g).ker =
      ((deg (j + 1)).map E).toAddSubgroup.addSubgroupOf Z.toAddSubgroup := by
    ext x
    refine (QuotientAddGroup.eq_zero_iff (g x)).trans ⟨hinj x.1 x.2.1 x.2.2, ?_⟩
    rintro ⟨w, hw, hwe⟩
    exact ⟨φ w, (hj (j + 1)).1 ⟨w, hw, rfl⟩,
      (LinearMap.congr_fun hc w).symm.trans (congrArg φ hwe)⟩
  have hqg : Function.Surjective (q.comp g) := fun z => by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    obtain ⟨x, hx, hx0, hb⟩ := hsurj y.1 y.2.1 y.2.2
    exact ⟨⟨x, hx, hx0⟩, (QuotientAddGroup.eq_iff_sub_mem).2 hb⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (q.comp g) hqg)⟩

/-- **Inverses up to homotopies of any degree.** On free complexes whose differential lowers the
degree of the generators by one the homotopies need not raise degrees. -/
theorem isDegreeQuasiIso_of_any_homotopies {β γ : Type*} {dg : β → ZMod 8} {dg' : γ → ZMod 8}
    {F : (β →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)} {F' : (γ →₀ ℤ) →ₗ[ℤ] (γ →₀ ℤ)}
    {φ : (β →₀ ℤ) →ₗ[ℤ] (γ →₀ ℤ)} {ψ : (γ →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)}
    {k : (β →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)} {k' : (γ →₀ ℤ) →ₗ[ℤ] (γ →₀ ℤ)}
    (hF : ∀ j, (gradedPart dg (j + 1)).map F ≤ gradedPart dg j)
    (hF' : ∀ j, (gradedPart dg' (j + 1)).map F' ≤ gradedPart dg' j)
    (hφ : φ ∘ₗ F = F' ∘ₗ φ) (hψ : ψ ∘ₗ F' = F ∘ₗ ψ)
    (hφdeg : ∀ j, (gradedPart dg j).map φ ≤ gradedPart dg' j)
    (hψdeg : ∀ j, (gradedPart dg' j).map ψ ≤ gradedPart dg j)
    (hleft : ψ ∘ₗ φ - LinearMap.id = F ∘ₗ k + k ∘ₗ F)
    (hright : φ ∘ₗ ψ - LinearMap.id = F' ∘ₗ k' + k' ∘ₗ F') :
    IsDegreeQuasiIso F (gradedPart dg) F' (gradedPart dg') φ := by
  refine ⟨hφ, fun j => ⟨hφdeg j, fun y hy hy0 => ?_, fun x hx hx0 hb => ?_⟩⟩
  · refine ⟨ψ y, hψdeg j ⟨y, hy, rfl⟩, ?_, component dg' (j + 1) (k' y),
      component_mem dg' _ _, ?_⟩
    · rw [← LinearMap.comp_apply, ← hψ, LinearMap.comp_apply, hy0, map_zero]
    · have h := LinearMap.congr_fun hright y
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.id_apply, hy0, map_zero, add_zero] at h
      rw [← component_map hF', ← h, component_of_mem dg'
        (sub_mem (hφdeg j ⟨_, hψdeg j ⟨y, hy, rfl⟩, rfl⟩) hy), if_pos rfl]
  · obtain ⟨w, hw, hwe⟩ := hb
    refine ⟨component dg (j + 1) (ψ w - k x), component_mem dg _ _, ?_⟩
    have h := LinearMap.congr_fun hleft x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, hx0, map_zero, add_zero] at h
    have e : F (ψ w - k x) = x := by
      rw [map_sub, ← LinearMap.comp_apply F ψ, ← hψ, LinearMap.comp_apply, hwe, ← h]
      abel
    rw [← component_map hF, e, component_of_mem dg hx, if_pos rfl]

/-- A map with a matrix sends the chains on a set of generators to those on another one, if its
nonzero entries do. -/
theorem map_matrixMap_supported_le {β γ : Type*} {n : β → γ → ℤ} {s : Set β} {t : Set γ}
    (h : ∀ a ∈ s, ∀ b, n a b ≠ 0 → b ∈ t) :
    (Finsupp.supported ℤ ℤ s).map (matrixMap n) ≤ Finsupp.supported ℤ ℤ t := by
  rw [Finsupp.supported_eq_span_single, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  simp only [matrixMap, Finsupp.linearCombination_single, one_smul]
  refine finsum_induction (fun x => x ∈ Finsupp.supported ℤ ℤ t) (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _) fun b => ?_
  by_cases hb : n a b = 0
  · simp [hb]
  · exact Finsupp.single_mem_supported ℤ _ (h a ha b hb)

end Algebra

section Complex

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}

/-- Where every class has a degree, the degree parts are those of one function of the classes. -/
theorem exists_degreePart_eq (h : ∀ a : IrreducibleCriticalClass P π, ∃ j, HasDegree a j) :
    ∃ dg : IrreducibleCriticalClass P π → ZMod 8, (∀ a, HasDegree a (dg a)) ∧
      ∀ d : OrientationData P π, degreePart d = gradedPart dg := by
  choose dg hdg using h
  refine ⟨dg, hdg, fun d => funext fun j => ?_⟩
  have hs : {a | HasDegree a j} = {a | dg a = j} := by
    ext a
    refine ⟨fun ha => ?_, fun ha => ha ▸ hdg a⟩
    obtain ⟨⟨B, hB, hBi⟩, -⟩ := hdg a
    exact ha.2 B hB _ hBi
  unfold degreePart
  rw [hs]

variable (d : OrientationData P π)

/-- **The homology is the product of its parts in the eight degrees**, when every class has a
degree and the differential lowers it by one. -/
theorem nonempty_homology_equiv_pi (h : ∀ a : IrreducibleCriticalClass P π, ∃ j, HasDegree a j)
    (hd : ∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) :
    Nonempty (homology d ≃+ ((j : ZMod 8) → gradedHomology d j)) := by
  obtain ⟨dg, -, hdg⟩ := exists_degreePart_eq h
  have := nonempty_endomorphismHomology_equiv_pi (D := differential d) (dg := dg)
    (by rw [← hdg d]; exact hd)
  rw [← hdg d] at this
  exact this

/-- **The differential has degree `-1`** if the classes joined by trajectories of index one differ
in degree by one. -/
theorem map_differential_degreePart_le
    (h : ∀ a b, (trajectoryOrbits d a b).Nonempty → ∀ j, HasDegree a (j + 1) → HasDegree b j)
    (j : ZMod 8) : (degreePart d (j + 1)).map (differential d) ≤ degreePart d j := by
  refine map_matrixMap_supported_le fun a ha b hb => h a b ?_ j ha
  refine Set.nonempty_iff_ne_empty.2 fun he => hb ?_
  simp [count, signedSum, he]

variable {e' : OrientedFrame o} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **A continuation map keeps degrees** if the classes joined by solutions of index zero have the
same degree. -/
theorem map_continuationMap_degreePart_le (H : Homotopy P π P' π') (d' : OrientationData P' π')
    (h : ∀ a b, (H.indexZeroSolutions d d' a b).Nonempty → ∀ j, HasDegree a j → HasDegree b j)
    (j : ZMod 8) : (degreePart d j).map (H.continuationMap d d') ≤ degreePart d' j := by
  refine map_matrixMap_supported_le fun a ha b hb => h a b ?_ j ha
  refine Set.nonempty_iff_ne_empty.2 fun he => hb ?_
  simp [signedSum, he]

end Complex

end FarTopology.InstantonClosed

end
