/-
The heights of compact sets in the ends of a 3-manifold with torus ends.
-/
import Canon.Lemmas.Links3.Manifold3.PuncturedTube
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Published3.Manifold3.TorusEnds

/-!
# Heights in torus ends

A compact subset of a 3-manifold with torus ends reaches only up to a finite height in the ends, so
that it avoids their parts above this height.  These parts are as good as the ends themselves: they
are closed from each height on, and the manifold is compact without them.  The same holds for the
solid tori of a tube of a link, less their cores, in the complement of the link.

## Main results

* `Published3.TorusEndedManifold.bddAbove_height`: the heights of a compact set are bounded.
* `Published3.TorusEndedManifold.isClosed_image_height`,
  `Published3.TorusEndedManifold.isCompact_compl_height`: the parts of the ends above a height.
* `Knot.Tube.isClosed_preimage_image_height`, `Knot.Tube.isCompact_preimage_diff_height`: the same
  for the solid tori of a tube.
* `Published3.TorusEndedManifold.isLocalDiffeomorph_raise`: the heights above `c` are those of a
  thickened torus.
-/

open Set Topology
open scoped Manifold ContDiff

/-- Under an injective open map, the points of a set that are not below a height have a closed image
if the set has. -/
theorem isClosed_image_height_of_isClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenMap f) (hinj : Function.Injective f) {h : X → ℝ} (hh : Continuous h)
    {b c : ℝ} (hbc : b ≤ c) (hb : IsClosed (f '' {p | b ≤ h p})) :
    IsClosed (f '' {p | c ≤ h p}) := by
  have h1 : f '' {p | c ≤ h p} = f '' {p | b ≤ h p} \ f '' {p | h p < c} := by
    rw [← image_sdiff hinj]
    congr 1
    ext p
    exact ⟨fun hp => ⟨hbc.trans hp, not_lt.2 (mem_ofPred_eq.le hp)⟩,
      fun hp => (not_lt.1 hp.2 : c ≤ h p)⟩
  rw [h1]
  exact hb.sdiff (hf _ (isOpen_lt hh continuous_const))

namespace Published3.TorusEndedManifold

universe u v

variable {ι : Type v} (M : TorusEndedManifold.{u} ι)

/-- The ends with their collars are open embeddings. -/
theorem isOpenEmbedding_torusEnd (j : ι) : IsOpenEmbedding (M.torusEnd j) :=
  (M.isLocalDiffeomorph_torusEnd j).isLocalHomeomorph.isOpenEmbedding_of_injective
    fun p q h => (M.injective_torusEnd j j p q h).2

/-- The part of an end from a nonnegative height on is closed. -/
theorem isClosed_image_height (j : ι) {c : ℝ} (hc : 0 ≤ c) :
    IsClosed (M.torusEnd j '' {p | c ≤ p.2}) :=
  isClosed_image_height_of_isClosed (M.isOpenEmbedding_torusEnd j).isOpenMap
    (M.isOpenEmbedding_torusEnd j).injective continuous_snd hc (M.isClosed_image_torusEnd j)

/-- The manifold is compact outside the parts of its ends above a height. -/
theorem isCompact_compl_height (c : ℝ) :
    IsCompact (⋃ j, M.torusEnd j '' {p | c < p.2})ᶜ := by
  have := M.finite_ends
  have h1 : IsCompact (⋃ j, M.torusEnd j '' (univ ×ˢ Icc 0 c)) :=
    isCompact_iUnion fun j => (isCompact_univ.prod isCompact_Icc).image
      (M.isOpenEmbedding_torusEnd j).continuous
  refine (M.isCompact_compl.union h1).of_isClosed_subset (isOpen_iUnion fun j =>
    (M.isOpenEmbedding_torusEnd j).isOpenMap _
      (isOpen_lt continuous_const continuous_snd)).isClosed_compl fun x hx => ?_
  by_cases h : x ∈ ⋃ j, M.torusEnd j '' {p | 0 < p.2}
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h
    exact .inr (mem_iUnion.2 ⟨j, p, ⟨mem_univ _, hp.le, not_lt.1 fun h' =>
      hx (mem_iUnion.2 ⟨j, p, h', rfl⟩)⟩, rfl⟩)
  · exact .inl h

/-- The heights that a compact set reaches in the ends are bounded. -/
theorem bddAbove_height {K : Set M.carrier} (hK : IsCompact K) :
    BddAbove {t | ∃ j q, M.torusEnd j (q, t) ∈ K} := by
  have := M.finite_ends
  have h1 (j : ι) : BddAbove {t | 0 ≤ t ∧ ∃ q, M.torusEnd j (q, t) ∈ K} := by
    have h : IsCompact (M.torusEnd j ⁻¹' (K ∩ M.torusEnd j '' {p | 0 ≤ p.2})) :=
      (M.isOpenEmbedding_torusEnd j).isInducing.isCompact_preimage'
        (hK.inter_right (M.isClosed_image_torusEnd j))
        (inter_subset_right.trans (image_subset_range _ _))
    refine (h.image continuous_snd).bddAbove.mono ?_
    rintro t ⟨ht, q, hq⟩
    exact ⟨(q, t), ⟨hq, (q, t), ht, rfl⟩, rfl⟩
  refine ((Set.finite_univ.bddAbove_biUnion (I := univ)).2 fun j _ => h1 j).union
    (bddAbove_Iic (a := 0)) |>.mono ?_
  rintro t ⟨j, q, h⟩
  rcases le_total 0 t with ht | ht
  · exact .inl (mem_biUnion (mem_univ j) ⟨ht, q, h⟩)
  · exact .inr ht

/-- The part of the thickened torus above the height `c`, as a thickened torus. -/
noncomputable def raise (c : ℝ) (p : (Circle × Circle) × ℝ) : (Circle × Circle) × ℝ :=
  (p.1, c + Real.exp p.2)

theorem lt_raise (c : ℝ) (p : (Circle × Circle) × ℝ) : c < (raise c p).2 :=
  lt_add_of_pos_right c (Real.exp_pos _)

theorem raise_injective (c : ℝ) : Function.Injective (raise c) := fun _ _ h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext h1 (Real.exp_injective (add_left_cancel h2))

theorem isLocalDiffeomorph_raise (c : ℝ) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (raise c) :=
  (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).isLocalDiffeomorph.prodMap
    (g := fun t => c + Real.exp t) fun t =>
      Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
        (Filter.Eventually.of_forall fun _ => (contDiff_const.add Real.contDiff_exp).contDiffAt)
        ((Real.hasDerivAt_exp t).const_add c).hasFDerivAt
        ⟨fun _ _ e => mul_right_cancel₀ (Real.exp_ne_zero t) e,
          fun b => ⟨b / Real.exp t, div_mul_cancel₀ b (Real.exp_ne_zero t)⟩⟩

/-- A point above the height `c` comes from the logarithm of its height over `c`. -/
theorem raise_log {c : ℝ} {p : (Circle × Circle) × ℝ} (hp : c < p.2) :
    raise c (p.1, Real.log (p.2 - c)) = p :=
  Prod.ext rfl (by rw [raise, Real.exp_log (sub_pos.2 hp), add_sub_cancel])

/-- The closed half of the thickened torus is the part from the height `c + 1` on. -/
theorem image_raise_le (c : ℝ) : raise c '' {p | 0 ≤ p.2} = {p | c + 1 ≤ p.2} := by
  refine Subset.antisymm ?_ fun p (hp : c + 1 ≤ p.2) => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact add_le_add_right (Real.one_le_exp hp) c
  · refine ⟨_, ?_, raise_log ((lt_add_one c).trans_le hp)⟩
    exact Real.log_nonneg (by linarith)

/-- The open half of the thickened torus is the part above the height `c + 1`. -/
theorem image_raise_lt (c : ℝ) : raise c '' {p | 0 < p.2} = {p | c + 1 < p.2} := by
  refine Subset.antisymm ?_ fun p (hp : c + 1 < p.2) => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact add_lt_add_right (Real.one_lt_exp_iff.2 hp) c
  · refine ⟨_, ?_, raise_log ((lt_add_one c).trans hp)⟩
    exact Real.log_pos (by linarith)

end Published3.TorusEndedManifold

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n} {T : Tube L}

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- A punctured solid torus is embedded in the complement of the link as an open subset. -/
theorem isOpenEmbedding_puncture {P : (Circle × Circle) × ℝ → M} {i : Fin n}
    (hP : ∀ a z t, P ((Circle.exp a, z), t) = T i (a, Real.exp (-t) • (z : ℂ))) :
    IsOpenEmbedding fun p => (⟨P p, puncture_mem hP p⟩ : L.complement) := by
  have h1 : IsOpenEmbedding P := (isLocalDiffeomorph_puncture hP).isLocalHomeomorph
    |>.isOpenEmbedding_of_injective fun p q h => (puncture_injective hP hP h).2
  exact .of_comp _ L.complement.2.isOpenEmbedding_subtypeVal h1

/-- In the complement of the link, the part of a punctured solid torus from a nonnegative height on
is closed: it is the part of radius at most `e⁻ᶜ`. -/
theorem isClosed_preimage_image_height {P : (Circle × Circle) × ℝ → M} {i : Fin n}
    (hP : ∀ a z t, P ((Circle.exp a, z), t) = T i (a, Real.exp (-t) • (z : ℂ))) {c : ℝ}
    (hc : 0 ≤ c) : IsClosed ((↑) ⁻¹' (P '' {p | c ≤ p.2}) : Set L.complement) := by
  have h1 (b : ℝ) : ((↑) ⁻¹' (P '' {p | b ≤ p.2}) : Set L.complement) =
      (fun p => (⟨P p, puncture_mem hP p⟩ : L.complement)) '' {p | b ≤ p.2} := by
    ext x
    simp [Subtype.ext_iff]
  rw [h1]
  exact isClosed_image_height_of_isClosed (isOpenEmbedding_puncture hP).isOpenMap
    (isOpenEmbedding_puncture hP).injective continuous_snd hc
    (h1 0 ▸ isClosed_preimage_image_puncture hP)

/-- In the complement of the link, the parts of the punctured solid tori above a height leave a
compact subset of a compact set. -/
theorem isCompact_preimage_diff_height {P : Fin n → (Circle × Circle) × ℝ → M}
    (hP : ∀ i a z t, P i ((Circle.exp a, z), t) = T i (a, Real.exp (-t) • (z : ℂ)))
    {K : Set M} (hK : IsCompact K) (c : ℝ) :
    IsCompact ((↑) ⁻¹' (K \ ⋃ i, P i '' {p | c < p.2}) : Set L.complement) := by
  have h1 : IsCompact (⋃ i, (fun p => (⟨P i p, puncture_mem (hP i) p⟩ : L.complement)) ''
      (univ ×ˢ Icc 0 c)) :=
    isCompact_iUnion fun i => (isCompact_univ.prod isCompact_Icc).image
      (isOpenEmbedding_puncture (hP i)).continuous
  have h2 : IsOpen (⋃ i, P i '' {p | c < p.2}) := isOpen_iUnion fun i =>
    (isLocalDiffeomorph_puncture (hP i)).isOpenMap _ (isOpen_lt continuous_const continuous_snd)
  refine ((isCompact_preimage_diff_puncture hP hK).union h1).of_isClosed_subset
    ((hK.isClosed.sdiff h2).preimage continuous_subtype_val) fun x hx => ?_
  by_cases h : (x : M) ∈ ⋃ i, P i '' {p | 0 < p.2}
  · obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.1 h
    exact .inr (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, hp.le, not_lt.1 fun h' =>
      hx.2 (mem_iUnion.2 ⟨i, p, h', hpx⟩)⟩, Subtype.ext hpx⟩)
  · exact .inl ⟨hx.1, h⟩

end Knot.Tube
