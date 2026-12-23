/-
Automorphisms of bordisms which contain a part of a cylinder over a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerLines
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitCounts

/-!
# Inner automorphisms of bordisms

A bordism contains the lines of a cylinder over an open part of a closed three-orbifold, and its
incoming ends are those of the cylinder.  An automorphism which is a gauge transformation over this
part far back is one over all the lines.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsPart.slice_mem_innerOver`
-/

open scoped Manifold Quaternion
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {Y Z : Type} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y] [TopologicalSpace Z]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z] {T : MetricFrame (𝓡 3) Y 3}
  {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4} {F : QuaternionBundle T} {F₀ : QuaternionBundle T₀}
  {i : OpenPartialHomeomorph (ℝ × Y) Z} {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {y : ∀ j, (N j).Space → Y} {m : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {X : Bordism (Sum.elim N noSlice) N'} {e' m' a V} {b : ℝ} {O : Set Y}
  {SX : ∀ e, (Sum.elim N noSlice e).Symmetry} {SX' : ∀ k, (N' k).Symmetry}
  {U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The lines over `O` in one of the slices. -/
private theorem exists_mem_innerOver (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hy : IsDivision N F y m) (hO : IsOpen O) (hs : univ ×ˢ O ⊆ i.source)
    (hX : X.IsPart F₀ univ (Sum.rec (fun j p => i (p.1 - b, y j p.2)) fun e => e.elim) e'
      (Sum.rec (fun j p => m j p.2) fun e => e.elim) m' a V)
    (hS : ∀ j, (SX (.inl j)).group ≤ (N j).bundle.innerOver {x | y j x ∈ O})
    (hU : U ∈ X.symmetries SX SX') (j : ι) [Nonempty (N j).Space] :
    ∃ P : Set X.Space, IsOpen P ∧ U ∈ X.bundle.innerOver P ∧
      ∀ z, z ∈ P ↔ ∃ t x, y j x ∈ O ∧ i (t, y j x) = a z := by
  classical
  have ha (z : X.Space) : z ∈ a.source := hX.source_eq ▸ mem_univ z
  have ha' (z : Z) : z ∈ a.target := hX.target_eq ▸ mem_univ z
  obtain ⟨r, hr⟩ := hU.2.1 (.inl j)
  -- the map from the cylinder over the slice
  obtain ⟨e, he, hes, hem⟩ := exists_piece (MetricBundle.AgreesAlong.refl F.cylinder.toMetricBundle)
    (hy.isCoveredAt j) (hy.map_mul j) (hy.bijective.1.comp (sigma_mk_injective (i := j)))
    (s := -b) isOpen_univ fun _ _ _ => mem_univ _
  have he' (p : ℝ × (N j).Space) : e p = (p.1 - b, y j p.2) := he p
  let f := (e.trans i).trans a.symm
  have hf (p : ℝ × (N j).Space) : f p = a.symm (i (p.1 - b, y j p.2)) :=
    congrArg (fun q => a.symm (i q)) (he' p)
  have hfO : univ ×ˢ {x | y j x ∈ O} ⊆ f.source := fun p hp =>
    ⟨⟨hes.ge (mem_univ _), hs ((he' p).symm ▸ ⟨mem_univ _, hp.2⟩)⟩, ha' _⟩
  have hfX {p : ℝ × (N j).Space} (hp : p.1 < -1) : f p = X.incoming (.inl j) p :=
    (hf p).trans ((congrArg a.symm (hX.incoming (.inl j) p hp)).symm.trans (a.left_inv (ha _)))
  -- the isomorphisms of the fibres
  let M₀ (p : ℝ × (N j).Space) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (m j p.2).trans (V (f p)).symm
  let M (p : ℝ × (N j).Space) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if p.1 < -1 then .refl ℝ ℍ[ℝ] else M₀ p
  have hM₀ : (N j).bundle.cylinder.IsCovered X.bundle.toMetricBundle f M₀ :=
    (hem.isCovered.trans hi.isCovered).trans hX.isCovered.symm
  have hMr (p : ℝ × (N j).Space)
      (hp : lift p ∈ (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × (N j).Space)))) :
      M₀ p = M p := by
    by_cases h : p.1 < -1
    · have h1 : V (X.incoming (.inl j) p) = m j p.2 := (hX.eqOn_incoming (.inl j)).apply h hp
      show (m j p.2).trans (V (f p)).symm = if p.1 < -1 then _ else _
      rw [if_pos h, hfX h, h1]
      exact LinearIsometryEquiv.self_trans_symm _
    · exact (if_neg h).symm
  have hM : (N j).bundle.cylinder.IsCovered X.bundle.toMetricBundle f M := by
    refine .of_regular fun p hp => ?_
    by_cases h : p.1 < -1
    · have h1 : ∀ᶠ q : ℝ × (N j).Space in nhds p, q.1 < -1 :=
        continuous_fst.continuousAt.eventually (gt_mem_nhds h)
      exact ⟨X.incoming (.inl j), _, (X.agreesAlong_incoming (.inl j)).isCovered,
        (X.source_incoming (.inl j)).ge (h.trans (neg_lt_zero.2 one_pos)),
          h1.mono fun _ hq => (hfX hq).symm, (if_pos h).symm,
            h1.mono fun _ hq _ => (if_pos hq).symm⟩
    · exact ⟨f, M₀, hM₀, hp, .rfl, (if_neg h).symm, .of_forall hMr⟩
  have hMm (p : ℝ × (N j).Space) (q q' : ℍ[ℝ]) : M p (q * q') = M p q * M p q' := by
    by_cases h : p.1 < -1
    · rw [show M p = _ from if_pos h]
      rfl
    · rw [show M p = _ from if_neg h]
      exact (V (f p)).injective (by simp [M₀, hX.map_mul, hy.map_mul])
  have hyO : IsOpen {x | y j x ∈ O} := hO.preimage
    (continuous_iff_continuousAt.2 fun x => (hy.isCoveredAt j x).continuousAt)
  refine ⟨f '' univ ×ˢ {x | y j x ∈ O},
    f.isOpen_image_of_subset_source (isOpen_univ.prod hyO) hfO, ?_, fun z => ?_⟩
  · obtain ⟨t, ht⟩ := exists_lt (min (-r) (-1))
    have ht' := ht.trans_le (min_le_right _ _)
    obtain ⟨-, v, hv⟩ := hS j (hr t (ht.trans_le (min_le_left _ _)))
    refine QuaternionBundle.mem_innerOver_image (t := t) (v := v) hM hMm hU.1 isOpen_univ
      ordConnected_univ hyO hfO (mem_univ t) fun x hx => ?_
    obtain ⟨h1, h2, h3⟩ := hv x hx
    refine ⟨h1, h2, fun q => ?_⟩
    rw [show M _ = _ from if_pos ht', hfX ht']
    exact h3 q
  · constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1 - b, p.2, hp.2, by rw [hf, a.right_inv (ha' _)]⟩
    · rintro ⟨t, x, hx, h⟩
      refine ⟨(t + b, x), ⟨mem_univ _, hx⟩, ?_⟩
      rw [hf, add_sub_cancel_right, h, a.left_inv (ha z)]

/-- **Automorphisms of a bordism which contains the lines over `O`** are conjugation with a section
of length one over these lines if they are so far back.  So are their slices on necks. -/
theorem Bordism.IsPart.slice_mem_innerOver (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hy : IsDivision N F y m) (hO : IsOpen O) (hs : univ ×ˢ O ⊆ i.source)
    (hX : X.IsPart F₀ univ (Sum.rec (fun j p => i (p.1 - b, y j p.2)) fun e => e.elim) e'
      (Sum.rec (fun j p => m j p.2) fun e => e.elim) m' a V)
    (hS : ∀ j, (SX (.inl j)).group ≤ (N j).bundle.innerOver {x | y j x ∈ O})
    (hU : U ∈ X.symmetries SX SX') {K : FloerSlice}
    {c : OpenPartialHomeomorph (ℝ × K.Space) X.Space} (hc : c.source = Ioo (-1) 1 ×ˢ univ)
    (hcX : K.bundle.cylinder.AgreesAlong X.bundle.toMetricBundle c) {R : Set K.Space} {s : ℝ}
    (hs1 : |s| < 1) (hR : ∀ x ∈ R, a (c (s, x)) ∈ i '' (univ ×ˢ O)) {t : ℝ} (ht : |t| < 1) :
    (fun x => U (c (t, x))) ∈ K.bundle.innerOver R := by
  have h1 (j : ι) : ∃ P : Set X.Space, IsOpen P ∧ U ∈ X.bundle.innerOver P ∧
      ∀ z, z ∈ P ↔ ∃ t x, y j x ∈ O ∧ i (t, y j x) = a z := by
    rcases isEmpty_or_nonempty (N j).Space with h | h
    · exact ⟨∅, isOpen_empty, ⟨hU.1, 1, fun _ h => h.elim⟩, fun z =>
        ⟨fun h => h.elim, fun ⟨_, x, _⟩ => h.elim x⟩⟩
    · exact exists_mem_innerOver hi hy hO hs hX hS hU j
  choose P hP hUP hmem using h1
  have hd : Pairwise (Function.onFun Disjoint P) := fun j k hjk => disjoint_left.2 fun z h h' => by
    obtain ⟨t, x, hx, h1⟩ := (hmem j z).1 h
    obtain ⟨t', x', hx', h2⟩ := (hmem k z).1 h'
    have h3 := i.injOn (hs ⟨mem_univ t, hx⟩) (hs ⟨mem_univ t', hx'⟩) (h1.trans h2.symm)
    exact hjk (congrArg Sigma.fst (hy.bijective.1 (a₁ := ⟨j, x⟩) (a₂ := ⟨k, x'⟩)
      (congrArg Prod.snd h3)))
  have h2 := QuaternionBundle.mem_innerOver_iUnion hP hd hUP hU.1
  have hc' {t : ℝ} (ht : |t| < 1) (x : K.Space) : (t, x) ∈ c.source :=
    hc.ge ⟨abs_lt.1 ht, mem_univ x⟩
  obtain ⟨h3, v, hv⟩ := QuaternionBundle.slice_mem_innerOver hcX (hc' hs1) h2
  have h4 : (fun x => U (c (s, x))) ∈ K.bundle.innerOver R := ⟨h3, v, fun x hx => hv x (by
    obtain ⟨⟨t, w⟩, hw, h⟩ := hR x hx
    obtain ⟨⟨j, x'⟩, rfl⟩ := hy.bijective.2 w
    exact mem_iUnion.2 ⟨j, (hmem j _).2 ⟨t, x', hw.2, h⟩⟩)⟩
  obtain ⟨u, hu, h5⟩ := QuaternionBundle.slice_mul_inv_mem_innerAutomorphisms hcX hU.1 isOpen_Ioo
    ordConnected_Ioo hc.ge (abs_lt.1 ht) (abs_lt.1 hs1)
  have h6 : (fun x => U (c (t, x))) * (fun x => U (c (s, x)))⁻¹ ∈ K.bundle.innerOver R :=
    ⟨K.bundle.innerAutomorphisms_le ⟨u, hu, h5⟩, u, fun x _ => ⟨hu.1.isSmoothAt x, hu.2 x, h5 x⟩⟩
  have h7 := mul_mem h6 h4
  rwa [inv_mul_cancel_right] at h7

end FurtherProofs.Orbifold
