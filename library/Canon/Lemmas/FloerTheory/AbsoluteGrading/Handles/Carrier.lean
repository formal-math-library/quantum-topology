/-
Circles carried by a diffeomorphism of a surface less finitely many points.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.RiemannSurface.Trap

/-!
# Carrying circles into a surface with a new piece

In a connected sum the surface `S'` has a compact piece `K`, and an orientation preserving
diffeomorphism carries `S` less finitely many points onto the rest of `S'`.  A carried system of
attaching circles with a circle `a` of the piece added is again one, as soon as no component of
`S'` less `a` stays in the piece.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsCarrier f P K`: such a map.

## Main results

* `FloerTheory.AbsoluteGrading.IsCarrier.isPreconnected_compl_cons`: the connected complement.
* `FloerTheory.AbsoluteGrading.IsCarrier.isAttachingFamily_cons`: the carried attaching family.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {d : ℕ} {f : OpenPartialHomeomorph S S'} {P : Set S} {K : Set S'}

/-- The map `f` carries the surface less the finite set `P` by an orientation preserving
diffeomorphism onto the other surface less the compact piece `K`. -/
structure IsCarrier (f : OpenPartialHomeomorph S S') (P : Set S) (K : Set S') : Prop where
  /-- Finitely many points are left out. -/
  finite : P.Finite
  /-- The piece is compact. -/
  isCompact : IsCompact K
  /-- The source is what is left of the first surface. -/
  source_eq : f.source = Pᶜ
  /-- The target is what is left of the second surface. -/
  target_eq : f.target = Kᶜ
  /-- The map is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source
  /-- The inverse is smooth. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target
  /-- The orientations agree. -/
  orientation : IsOrientationPreservingOn f f.source

namespace IsCarrier

variable (hf : IsCarrier f P K)
include hf

/-- A point that is not left out goes off the piece. -/
theorem apply_notMem {x : S} (hx : x ∉ P) : f x ∉ K := by
  have h := f.map_source (show x ∈ f.source from hf.source_eq ▸ hx)
  rw [hf.target_eq] at h
  exact h

/-- The carried points of a set off the points left out miss the piece. -/
theorem disjoint_image {A : Set S} (hA : Disjoint A P) : Disjoint (f '' A) K :=
  disjoint_left.2 <| forall_mem_image.2 fun _ hx => hf.apply_notMem (disjoint_left.1 hA hx)

/-- Distinct points that are not left out stay distinct. -/
theorem injOn : InjOn f Pᶜ := hf.source_eq ▸ f.injOn

/-- The map is differentiable off the points left out. -/
theorem mdifferentiableAt {x : S} (hx : x ∉ P) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x := by
  have hx' : x ∈ f.source := hf.source_eq ▸ hx
  exact (hf.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hx')).mdifferentiableAt (by simp)

/-- A carried embedded circle is an embedded circle. -/
theorem isSmoothEmbedding_comp [T2Space S] [T2Space S'] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S'] {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hcP : ∀ u, c u ∉ P) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (f ∘ c) := by
  obtain ⟨hs, hi, hd⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
  have hsrc : ∀ u, c u ∈ f.source := fun u => hf.source_eq ▸ hcP u
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨hf.contMDiffOn.comp_contMDiff hs hsrc, fun u v e => hi (hf.injOn (hcP u) (hcP v) e),
      fun u => ?_⟩
  rw [mfderiv_comp u (hf.mdifferentiableAt (hcP u)) (hs.mdifferentiable (by simp) u)]
  have key : ∀ L : ℂ →L[ℝ] ℂ, 0 < L.det → Injective L := fun L hL =>
    (L.toContinuousLinearEquivOfDetNeZero hL.ne').injective
  exact (key _ (hf.orientation _ (hsrc u))).comp (hd u)

omit hf [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S'] [ChartedSpace ℂ S'] in
/-- The union of the carried circles and one circle more. -/
theorem circleSet_cons (f : S → S') (a : Circle → S') (g : Fin d → Circle → S) :
    Manifold3.circleSet (Fin.cons a fun i => f ∘ g i : Fin (d + 1) → Circle → S') =
      f '' Manifold3.circleSet g ∪ range a := by
  ext y
  simp [Manifold3.circleSet, Fin.exists_fin_succ, image_iUnion, or_comm]

/-- The carried image of a connected open set is connected. -/
theorem isPreconnected_image [T2Space S] {U : Set S} (hU : IsOpen U) (hUc : IsPreconnected U) :
    IsPreconnected (f '' (U \ P)) := by
  have key : ∀ F : Set S, F.Finite → IsPreconnected (U \ F) := fun F hF => by
    induction F, hF using Set.Finite.induction_on with
    | empty => simpa using hUc
    | @insert p F _ hF ih =>
      have h := RiemannSurface.Trap.isPreconnected_sdiff_singleton
        (hU.sdiff hF.isClosed) ih p
      rwa [show U \ insert p F = (U \ F) \ {p} by
        ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto]
  exact (key P hf.finite).image _ (f.continuousOn.mono fun x hx => hf.source_eq ▸ hx.2)

/-- **The connected complement.**  If no component off `a` stays in the piece, the carried circles
with `a` added have connected complement as soon as the circles have. -/
theorem isPreconnected_compl_cons [T2Space S] [T2Space S'] {g : Fin d → Circle → S}
    (hg : ∀ i, Continuous (g i)) (hconn : IsPreconnected (Manifold3.circleSet g)ᶜ)
    (hgP : Disjoint (Manifold3.circleSet g) P) {a : Circle → S'} (ha : Continuous a)
    (haK : range a ⊆ K)
    (hK : ∀ x ∈ K \ range a, ¬ connectedComponentIn (range a)ᶜ x ⊆ K) :
    IsPreconnected
      (Manifold3.circleSet (Fin.cons a fun i => f ∘ g i : Fin (d + 1) → Circle → S'))ᶜ := by
  have : LocallyConnectedSpace S' := ChartedSpace.locallyConnectedSpace ℂ S'
  rw [circleSet_cons]
  set G := Manifold3.circleSet g
  set V : Set S' := (f '' G ∪ range a)ᶜ
  have hGc : IsCompact G := isCompact_iUnion fun i => isCompact_range (hg i)
  have hGs : G ⊆ f.source := fun x hx => hf.source_eq ▸ disjoint_left.1 hgP hx
  have hVo : IsOpen V :=
    (((hGc.image_of_continuousOn (f.continuousOn.mono hGs)).isClosed).union
      (isCompact_range ha).isClosed).isOpen_compl
  set T : Set S' := f '' (Gᶜ \ P)
  have hTc : IsPreconnected T := hf.isPreconnected_image hGc.isClosed.isOpen_compl hconn
  have hTV : T ⊆ V := by
    rintro _ ⟨x, ⟨hxG, hxP⟩, rfl⟩
    rintro (⟨y, hy, e⟩ | h)
    · exact hxG (hf.injOn (disjoint_left.1 hgP hy) hxP e ▸ hy)
    · exact hf.apply_notMem hxP (haK h)
  have hVT : V ⊆ T ∪ K := by
    intro y hy
    by_cases hyK : y ∈ K
    · exact Or.inr hyK
    · have hy' : y ∈ f.target := hf.target_eq ▸ hyK
      refine Or.inl ⟨f.symm y, ⟨fun hG => hy (Or.inl ⟨_, hG, f.right_inv hy'⟩), ?_⟩,
        f.right_inv hy'⟩
      have h := f.map_target hy'
      rw [hf.source_eq] at h
      exact h
  -- the component of every point of the complement meets the carried part
  have hmeet : ∀ x ∈ V, (connectedComponentIn V x ∩ T).Nonempty := by
    intro x hx
    set C := connectedComponentIn V x
    by_contra hne
    have hCK : C ⊆ K := fun y hy =>
      (hVT (connectedComponentIn_subset _ _ hy)).resolve_left fun h => hne ⟨y, hy, h⟩
    have hxC : x ∈ C := mem_connectedComponentIn hx
    have hxa : x ∉ range a := fun h => hx (Or.inr h)
    refine hK x ⟨hCK hxC, hxa⟩ ?_
    set C₀ := connectedComponentIn (range a)ᶜ x
    refine (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (u := C) (v := (closure C)ᶜ) (hVo.connectedComponentIn) isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun y hy => ?_)
      ⟨x, mem_connectedComponentIn hxa, hxC⟩).trans hCK
    by_cases hyc : y ∈ closure C
    · refine Or.inl ?_
      have hyK : y ∈ K := closure_minimal hCK hf.isCompact.isClosed hyc
      have hyV : y ∈ V := fun h => h.elim
        (fun hi => disjoint_left.1 (hf.disjoint_image hgP) hi hyK)
        (fun hi => connectedComponentIn_subset _ _ hy hi)
      obtain ⟨z, hzy, hzC⟩ := mem_closure_iff.1 hyc _ hVo.connectedComponentIn
        (mem_connectedComponentIn hyV)
      have e : connectedComponentIn V y = C :=
        (connectedComponentIn_eq hzy).trans (connectedComponentIn_eq hzC).symm
      exact e ▸ mem_connectedComponentIn hyV
    · exact Or.inr hyc
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  exact ⟨connectedComponentIn V x ∪ T ∪ connectedComponentIn V y,
    union_subset (union_subset (connectedComponentIn_subset _ _) hTV)
      (connectedComponentIn_subset _ _),
    Or.inl (Or.inl (mem_connectedComponentIn hx)), Or.inr (mem_connectedComponentIn hy),
    (isPreconnected_connectedComponentIn.union' (hmeet x hx) hTc).union'
      ((hmeet y hy).mono fun z hz => ⟨Or.inr hz.2, hz.1⟩) isPreconnected_connectedComponentIn⟩

/-- **The carried attaching family.**  Attaching circles off the points left out, carried, with a
circle of the piece added, are attaching circles for the carried basepoint. -/
theorem isAttachingFamily_cons [RiemannSurface S] [RiemannSurface S']
    {g : Fin d → Circle → S} {z : S} (hg : IsAttachingFamily g z)
    (hgP : Disjoint (Manifold3.circleSet g) P) (hz : z ∉ P) {a : Circle → S'}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a) (haK : range a ⊆ K)
    (hK : ∀ x ∈ K \ range a, ¬ connectedComponentIn (range a)ᶜ x ⊆ K) :
    IsAttachingFamily (Fin.cons a fun i => f ∘ g i : Fin (d + 1) → Circle → S') (f z) := by
  obtain ⟨hemb, hdis, hcon, hzg⟩ := hg
  have hgu : ∀ i u, g i u ∉ P := fun i u =>
    disjoint_left.1 hgP (mem_iUnion.2 ⟨i, u, rfl⟩)
  have hoff : ∀ i, Disjoint (range a) (range (f ∘ g i)) := fun i => disjoint_right.2 <| by
    rintro _ ⟨u, rfl⟩ hy
    exact hf.apply_notMem (hgu i u) (haK hy)
  refine ⟨Fin.cases ha fun i => hf.isSmoothEmbedding_comp (hemb i) (hgu i), fun i j hij => ?_,
    hf.isPreconnected_compl_cons (fun i => (hemb i).isEmbedding.continuous) hcon hgP
      ha.isEmbedding.continuous haK hK, ?_⟩
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact hoff j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (hoff i).symm
      | succ j =>
        refine disjoint_left.2 ?_
        rintro y ⟨u, rfl⟩ ⟨v, hv⟩
        exact disjoint_left.1 (hdis fun e => hij (congrArg Fin.succ e)) (mem_range_self u)
          ⟨v, hf.injOn (hgu j v) (hgu i u) hv⟩
  · rw [circleSet_cons]
    rintro (⟨x, hx, e⟩ | h)
    · exact hzg (hf.injOn (disjoint_left.1 hgP hx) hz e ▸ hx)
    · exact hf.apply_notMem hz (haK h)

omit hf [ChartedSpace ℂ S'] in
/-- No component off a circle of the piece stays in the piece, if the circle is one of a family
with connected complement whose others miss the piece and some point is off both. -/
theorem not_connectedComponentIn_subset {ι : Type*} {G : ι → Circle → S'} {a : Circle → S'}
    (hG : IsPreconnected (Manifold3.circleSet G)ᶜ) (haG : range a ⊆ Manifold3.circleSet G)
    (hGK : Manifold3.circleSet G ∩ K ⊆ range a) {w : S'} (hwG : w ∉ Manifold3.circleSet G)
    (hwK : w ∉ K) {x : S'} (hx : x ∈ K \ range a) :
    ¬ connectedComponentIn (range a)ᶜ x ⊆ K := fun h =>
  hwK (h (hG.subset_connectedComponentIn (fun hxG => hx.2 (hGK ⟨hxG, hx.1⟩))
    (compl_subset_compl.2 haG) hwG))

end IsCarrier

end FloerTheory.AbsoluteGrading
