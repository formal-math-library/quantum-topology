/-
The pairs of discs in the sphere over the discs that a body is cut along.
-/
import Canon.Lemmas.Links2.Proofs.DiscSlabs.TwoSections
import Canon.Lemmas.TopManifold.Boundary
import Canon.Published2.DiscSlabs

/-!
# Discs over the discs of a cut

A map of the ball that cuts a body along disjoint discs has two disjoint discs of the boundary
sphere over each of them.

## Main results

* `Published2.Links.DiscSlabs.exists_lifted_discs`: the discs over the discs of a cut.
-/

open Set Metric Topology Function

noncomputable section

namespace Published2.Links.DiscSlabs

variable {U : Type*} [TopologicalSpace U] [T2Space U] {ι : Type*} [Finite ι] {D : ι → Set U}
  {π : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → U}

/-- **The discs over the discs of a cut.** A map `π` of the ball that cuts a body along disjoint
discs `D i` has over each disc, with parameters `f i`, two discs `d (i, true)` and `d (i, false)` of
the boundary sphere, and all these discs are disjoint. -/
theorem exists_lifted_discs (h : Published2.DiscSlabs.IsCutBall D π) :
    ∃ (f : ι → closedBall (0 : ℂ) 1 → U)
      (d : ι × Bool → closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∀ i, range (f i) = D i) ∧ (∀ i, Injective (f i)) ∧
      (∀ i z, f i z ∈ TopManifold.boundary 3 U ↔ ‖(z : ℂ)‖ = 1) ∧ (∀ p, Continuous (d p)) ∧
      (∀ p z, π ⟨d p z, sphere_subset_closedBall (d p z).2⟩ = f p.1 z) ∧
      (∀ {p q z w}, d p z = d q w → p = q ∧ z = w) ∧
      ∀ x i, π x ∈ D i → ∃ b z, (x : EuclideanSpace ℝ (Fin 3)) = d (i, b) z := by
  obtain ⟨hD, hd, hc, -, hπ, -, -, hbd, h2, hloc⟩ := h
  choose f hf hfD hfb using hD
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) := by
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    infer_instance
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  -- the part of the ball over a disc is two copies of the disc
  have hsec (i : ι) : ∃ s : Bool → C(closedBall (0 : ℂ) 1, π ⁻¹' D i),
      (∀ b z, π (s b z) = f i z) ∧ (∀ z, s true z ≠ s false z) ∧
        ∀ x : π ⁻¹' D i, ∃ b z, s b z = x := by
    let e : closedBall (0 : ℂ) 1 ≃ₜ D i := (hf i).toHomeomorph.trans (Homeomorph.setCongr (hfD i))
    have he (z) : (e z : U) = f i z := rfl
    let p (x : π ⁻¹' D i) : closedBall (0 : ℂ) 1 := e.symm ⟨π x, x.2⟩
    have hp : Continuous p := e.symm.continuous.comp
      ((hπ.comp continuous_subtype_val).subtype_mk _)
    have hpe {x : π ⁻¹' D i} {z} : p x = z ↔ π x = f i z := by
      rw [← he, e.symm_apply_eq, Subtype.ext_iff]
    have hcl : IsClosed (D i) := hfD i ▸ (isCompact_range (hf i).continuous).isClosed
    have : CompactSpace (π ⁻¹' D i) :=
      isCompact_iff_compactSpace.1 (hcl.preimage hπ).isCompact
    have hp2 (z) : (p ⁻¹' {z}).ncard = 2 := by
      rw [← h2 (f i z) (mem_iUnion.2 ⟨i, hfD i ▸ mem_range_self z⟩),
        ← ncard_image_of_injective _ Subtype.val_injective]
      congr 1
      ext x
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hpe.1 hx
      · intro hx
        exact ⟨⟨x, (hfD i).subset ⟨z, hx.symm⟩⟩, hpe.2 hx, rfl⟩
    have hpl (x) : ∃ W ∈ 𝓝 x, InjOn p W := by
      obtain ⟨W, hW, hWi⟩ := hloc x
      refine ⟨Subtype.val ⁻¹' W, continuous_subtype_val.continuousAt.preimage_mem_nhds hW,
        fun a ha b hb hab => Subtype.ext (hWi ha hb ?_)⟩
      exact (hpe.1 hab).trans (hpe.1 rfl).symm
    obtain ⟨s, h₁, h₂, h₃⟩ := exists_two_sections hp hp2 hpl
    exact ⟨s, fun b z => hpe.1 (h₁ b z), h₂, fun x => (h₃ x).imp fun b hb => ⟨_, hb⟩⟩
  choose s hsπ hsne hsx using hsec
  have hsph (p : ι × Bool) (z) : ((s p.1 p.2 z).1 : EuclideanSpace ℝ (Fin 3)) ∈ sphere 0 1 := by
    have := hbd (mem_iUnion.2 ⟨p.1, (s p.1 p.2 z).2⟩)
    rw [TopManifold.boundary_closedBall] at this
    exact mem_sphere_zero_iff_norm.2 this
  refine ⟨f, fun p z => ⟨(s p.1 p.2 z).1, hsph p z⟩, hfD, fun i => (hf i).injective,
    fun i z => Set.ext_iff.1 (hfb i) z, fun p => ?_, fun p z => hsπ _ _ _,
    fun {p q z w} he => ?_, fun x i hx => ?_⟩
  · exact (continuous_subtype_val.comp (continuous_subtype_val.comp
      (s p.1 p.2).continuous)).subtype_mk _
  · have he' := congrArg Subtype.val he
    have he : (s p.1 p.2 z).1 = (s q.1 q.2 w).1 := Subtype.ext he'
    have hf' : f p.1 z = f q.1 w := by rw [← hsπ p.1 p.2, ← hsπ q.1 q.2, he]
    obtain ⟨i, b⟩ := p
    obtain ⟨j, b'⟩ := q
    obtain rfl : i = j := by_contra fun hij => Set.disjoint_left.1 (hd hij)
      ((hfD i).subset (mem_range_self z)) (hf' ▸ (hfD j).subset (mem_range_self w))
    obtain rfl := (hf i).injective hf'
    refine ⟨Prod.ext rfl ?_, rfl⟩
    have he := Subtype.ext he
    cases b <;> cases b'
    exacts [rfl, absurd he.symm (hsne i z), absurd he (hsne i z), rfl]
  · obtain ⟨b, z, hz⟩ := hsx i ⟨x, hx⟩
    exact ⟨b, z, congrArg (fun y => (y.1 : EuclideanSpace ℝ (Fin 3))) hz.symm⟩

/-- **A point off the discs.** Disjoint discs in the sphere that come in pairs do not cover the
sphere. -/
theorem exists_forall_ne_of_discs [Nonempty ι]
    {d : ι × Bool → closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hd : ∀ p, Continuous (d p)) (hi : ∀ {p q z w}, d p z = d q w → p = q ∧ z = w) :
    ∃ v, ∀ p z, d p z ≠ v := by
  by_contra! hall
  obtain ⟨i⟩ := ‹Nonempty ι›
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (Module.lt_rank_of_lt_finrank (by simp)) _ _)
  have hcl (p) : IsClosed (range (d p)) := (isCompact_range (hd p)).isClosed
  have hcompl : (⋃ (q) (_ : q ≠ (i, true)), range (d q)) = (range (d (i, true)))ᶜ := by
    ext x
    simp only [mem_iUnion, mem_compl_iff]
    constructor
    · rintro ⟨q, hq, z, rfl⟩ ⟨w, hw⟩
      exact hq (hi hw).1.symm
    · intro hx
      obtain ⟨q, z, rfl⟩ := hall x
      exact ⟨q, fun h => hx (h ▸ mem_range_self z), z, rfl⟩
  have hclopen : IsClopen (range (d (i, true))) := by
    refine ⟨hcl _, isClosed_compl_iff.1 (hcompl ▸ ?_)⟩
    exact isClosed_iUnion_of_finite fun q => isClosed_iUnion_of_finite fun _ => hcl q
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨z, hz⟩ := (hclopen.eq_univ ⟨_, mem_range_self ⟨0, h0⟩⟩).superset
    (mem_univ (d (i, false) ⟨0, h0⟩))
  simpa using (hi hz).1

end Published2.Links.DiscSlabs
