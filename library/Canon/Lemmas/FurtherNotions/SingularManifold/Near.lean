import Canon.Lemmas.FurtherNotions.SingularManifold.OpenPoints

/-!
# Points near a stratum of a manifold with singularities

The links over a stratum are proper over it, and a point near a stratum is on one cone.

## Main results

* `StratifiedFrames.exists_tendsto_linkPoints`: a family of points of the links converges when its
  points of the stratum do.
* `ConeMaps.IsSingularManifold.exists_cone`: a point of an open stratum near a deeper stratum is on
  a cone, over a point of the open stratum of a link.
-/

open Bundle HigherBord Set Topology Filter

open scoped ContDiff Manifold

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]

namespace StratifiedFrames

variable (S : StratifiedFrames X M)

/-- The labels of the points of a stratum are continuous. -/
theorem continuous_label (j : Fin (k + 1)) : Continuous (S.label (j := j)) :=
  (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin (n - (j : ℕ)))) (X.bundle j).Fiber).comp
    ((S.continuous_frame j).comp (Bundle.Trivialization.continuous_zeroSection ℝ))

/-- The links over a stratum are proper: a family of their points converges when its points of
the stratum do. -/
theorem exists_tendsto_linkPoints (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (U : Ultrafilter (S.linkPoints i j)) {s : S.Stratum i.succ}
    (h : Tendsto (fun x : S.linkPoints i j => x.1.2) U (𝓝 s)) :
    ∃ x : S.linkPoints i j, x.1.2 = s ∧ Tendsto id (U : Filter (S.linkPoints i j)) (𝓝 x) := by
  obtain ⟨V, r, -, hV, hsV, -, htriv, -⟩ := (X.isLinkBundle i).2.2.2 (S.label s)
  obtain ⟨f, g, hf, -, hfg, ψ, -, hψ⟩ := htriv j
  have hlab : Tendsto (fun x : S.linkPoints i j => S.label x.1.2) U (𝓝 (S.label s)) :=
    ((S.continuous_label _).tendsto s).comp h
  have hmem : ∀ᶠ x in (U : Filter (S.linkPoints i j)), S.label x.1.2 ∈ V :=
    hlab.eventually_mem (hV.mem_nhds hsV)
  -- the points, seen in the link at `s`
  let p : S.linkPoints i j → ℕ → ℝ := fun x => (g (S.label x.1.2, (x.1.1, 0))).1
  have hp : ∀ x : S.linkPoints i j, S.label x.1.2 ∈ V →
      (S.label s, (p x, 0)) ∈ X.toStructuredShape.linkVectors i j ∧
        (f (S.label x.1.2, (p x, 0))).1 = x.1.1 := by
    intro x hx
    obtain ⟨hb, hback⟩ := (hfg _ hx).2 _ x.2
    have h0 := X.zero_vector_mem_linkVectors i j hb
    obtain ⟨e₁, u₁, h1, h2⟩ := hψ _ hx _ hb
    obtain ⟨e₂, u₂, h3, h4⟩ := hψ _ hx _ h0
    have e12 : e₂ = e₁ := extendZero_injective _
      ((congrArg Prod.fst h3).symm.trans (congrArg Prod.fst h1))
    refine ⟨h0, ?_⟩
    rw [h4, e12]
    exact (congrArg Prod.fst h2).symm.trans (congrArg Prod.fst hback)
  obtain ⟨e, he, hlim⟩ := (X.isCompact_linkPoints i j (S.label s)).ultrafilter_le_nhds (U.map p)
    (le_principal_iff.2 (mem_map.2 (by
      filter_upwards [hmem] with x hx
      obtain ⟨z, hz, hze⟩ := (hp x hx).1
      exact ⟨z, hz, congrArg Prod.fst hze, congrArg (fun q => q.2.1) hze⟩)))
  have he0 : (S.label s, (e, 0)) ∈ X.toStructuredShape.linkVectors i j := by
    obtain ⟨z, hz, hz1, rfl⟩ := he
    exact X.zero_vector_mem_linkVectors i j (e := z.1.1) ⟨z, hz, Prod.ext hz1 rfl⟩
  refine ⟨⟨((f (S.label s, (e, 0))).1, s),
    X.zero_vector_mem_linkVectors i j ((hfg _ hsV).1 _ he0).1⟩, rfl, ?_⟩
  refine tendsto_subtype_rng.2 (Tendsto.prodMk_nhds ?_ h)
  have hc := (hf (S.label s, (e, 0)) ⟨hsV, he0⟩).fst
  refine Tendsto.congr' ?_ (hc.tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hlab.prodMk_nhds (Tendsto.prodMk_nhds hlim tendsto_const_nhds), ?_⟩))
  · filter_upwards [hmem] with x hx
    exact (hp x hx).2
  · filter_upwards [hmem] with x hx
    exact ⟨hx, (hp x hx).1⟩

end StratifiedFrames

variable {S : ConeMaps X M} (hS : S.IsSingularManifold)

include hS

/-- A point of the open stratum `j` near a deeper stratum is on one cone, over a point of the open
stratum of a link. -/
theorem ConeMaps.IsSingularManifold.exists_cone {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    {y : S.Stratum (linkCodim j)} (hy : y ∈ S.nearStratum i j) :
    ∃ x ∈ S.openLinkPoints i j, ∃ r, 0 < r ∧ r < S.width x.1.2 ∧ y.1 = S.cone i (r, .mk j x) := by
  have hlt : linkCodim j < i.succ := Fin.lt_def.2 (by simp; omega)
  obtain h | ⟨⟨r, z⟩, ⟨h0, hr⟩, h⟩ := hy
  · exact absurd (y.2.symm.trans h) hlt.ne
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne h0 ?_
    rintro rfl
    refine absurd (y.2.symm.trans ?_) hlt.ne
    rw [← h, hS.cone_zero]
    exact z.param.2
  obtain ⟨j', x, hx, rfl⟩ := S.exists_mem_openLinkPoints i z
  have hc := hS.codim_cone i j' x r hx hr0 hr
  rw [h, y.2] at hc
  obtain rfl : j = j' := Fin.castLE_injective _ hc
  exact ⟨x, hx, r, hr0, hr, h.symm⟩

end CobordismSingularities
