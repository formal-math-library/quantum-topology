/-
Related bundles over orbifolds which are the same near a closed set only.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RelatedEnds

/-!
# Related bundles over orbifolds which are the same near a closed set

Two bundles over an orbifold are related if they are the same near a closed set, up to isomorphisms.
If bundles over two orbifolds are isomorphic near this set, then the bundles over one of the
orbifolds are related if and only if those over the other one are.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.exists_isCovered`: changes of a bundle are
  carried along isomorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.areRelated_iff_of_isCovered`: related bundles.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {M₁ : Type*} [TopologicalSpace M₁]
  [OrbifoldSpace I₁ M₁] [T2Space M₁] {T T' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {T₁ T₁' : MetricFrame I₁ M₁ 4} {F₁ : QuaternionBundle T₁}
  {F₁' : QuaternionBundle T₁'} {j : OpenPartialHomeomorph M₁ M} {V V' : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {C : Set M}

private theorem symm_mul {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : ∀ p q, U (p * q) = U p * U q) (p q : ℍ[ℝ]) :
    U.symm (p * q) = U.symm p * U.symm q :=
  U.injective (by simp [h])

omit [I.Boundaryless] [T2Space M] in
/-- An isomorphism over the identity of an open set. -/
private theorem isCovered_ofSet {i : OpenPartialHomeomorph M M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : F'.toMetricBundle.IsCovered F.toMetricBundle i U) {P : Set M} (hP : IsOpen P)
    (hi : ∀ y ∈ P, y ∈ i.source ∧ i y = y) :
    F'.toMetricBundle.IsCovered F.toMetricBundle (.ofSet P hP) U :=
  .of_forall fun y hy => ⟨U, .rfl, i, (hi y hy).1, by
    filter_upwards [hP.mem_nhds hy] with z hz using (hi z hz).2, h⟩

omit [T2Space M] in
/-- Over the same frames an isomorphism becomes a map of bundles which keeps the frames. -/
private theorem exists_isBundleMap_ofSet {i : OpenPartialHomeomorph M M}
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F'.toMetricBundle.IsCovered F.toMetricBundle i U)
    (hT : T'.IsIdentification T (.refl M)) (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    {P : Set M} (hP : IsOpen P) (hi : ∀ y ∈ P, y ∈ i.source ∧ i y = y) :
    ∃ U' b, F'.IsBundleMap F (.ofSet P hP) U' (fun _ => 1) b := by
  obtain ⟨U', b, h1, -⟩ := ((hT.restrOpen hP).of_eqOnSource (i := .ofSet P hP)
    ⟨(univ_inter _).symm, fun _ _ => rfl⟩).exists_isBundleMap hmul (isCovered_ofSet h hP hi)
  exact ⟨U', b, h1⟩

omit [T2Space M₁] in
/-- **Changes of a bundle** off a closed set are carried along isomorphisms over all
homeomorphisms of orbifolds. -/
theorem IsRelative.exists_isCovered (h : F₁'.IsRelative F₁ (j ⁻¹' C)) (hs : j.source = univ)
    (ht : j.target = univ) (hp : T₁.IsPositive T j)
    (hV : F₁.toMetricBundle.IsCovered F.toMetricBundle j V)
    (hmul : ∀ x p q, V x (p * q) = V x p * V x q) (hC : IsClosed C) :
    ∃ (T' : MetricFrame I M 4) (F' : QuaternionBundle T') (V' : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      F'.IsRelative F C ∧ F₁'.toMetricBundle.IsCovered F'.toMetricBundle j V' ∧
        (∀ x p q, V' x (p * q) = V' x p * V' x q) ∧ ∀ x, j x ∈ C → V' x = V x := by
  classical
  have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
  have hjs (x : M₁) : x ∈ j.source := hs ▸ mem_univ x
  have hjt (y : M) : y ∈ j.target := ht ▸ mem_univ y
  have hj : Continuous j := continuousOn_univ.1 (hs ▸ j.continuousOn)
  have hj' : Continuous j.symm := continuousOn_univ.1 (ht ▸ j.continuousOn_symm)
  obtain ⟨K, hK, hKc, hKC, hF₁⟩ := h.exists_isIdentification
  have hjp : T₁'.IsPositive T j := by
    simpa using h.isIdentification_frame.isPositive.trans hp
  -- the bundle is carried to the other orbifold
  obtain ⟨T₂, F₂, hT₂, hF₂⟩ := F₁'.exists_carried hjp ht
  have hKj : IsCompact (j '' K) := hKc.image hj
  have hO : IsOpen (j '' K)ᶜ := hKj.isClosed.isOpen_compl
  obtain ⟨L, hL, hKL, hLC⟩ := exists_compact_between hKj hC.isOpen_compl (by
    rintro _ ⟨x, hx, rfl⟩ hxC
    exact disjoint_left.1 hKC hx hxC)
  have h1 := isCovered_ofSet (U := fun y => (V (j.symm y)).symm)
    ((hV.symm.trans hF₁.symm.isCovered).trans hF₂.isCovered) hO fun y hy =>
      ⟨⟨⟨hjt y, fun hy' => hy ⟨_, hy', j.right_inv (hjt y)⟩⟩, hjs _⟩, j.right_inv (hjt y)⟩
  -- off a compact set it becomes the given one
  obtain ⟨T', F', R, D, hD, hT', hR, hF', hRV, hLD, hDO, hFD⟩ := hT₂.exists_isIdentification
    (F := F) hO (fun y => symm_mul (hmul (j.symm y))) h1
      isOpen_interior.isClosed_compl (compl_subset_compl.2 hKL)
  have hDL : Dᶜ ⊆ L := (compl_subset_comm.1 hLD).trans interior_subset
  have hCD : C ⊆ D := fun y hy => by_contra fun h => hLC (hDL h) hy
  replace hRV {x : M₁} (hx : j x ∈ D) (hr : lift x ∈ (regular : Set (Cover I₁ M₁))) :
      R (j x) = V x := by
    rw [hRV _ (hDO hx) ((hp.lift_mem_regular_iff (hjs x)).2 hr), j.left_inv (hjs x),
      LinearIsometryEquiv.symm_symm]
  let V' (x : M₁) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if j x ∈ C then V x else R (j x)
  have hVC {x : M₁} (hx : j x ∈ C) : V x = V' x := (if_pos hx).symm
  have hRC {x : M₁} (hx : j x ∉ C) : R (j x) = V' x := (if_neg hx).symm
  refine ⟨T', F', V', ⟨hT', ⟨Dᶜ, hD.isClosed_compl, hL.of_isClosed_subset hD.isClosed_compl hDL,
    disjoint_compl_left_iff_subset.2 hCD, hFD.symm.of_eqOnSource ⟨compl_compl D, fun _ _ => rfl⟩⟩,
      fun y => ?_⟩, .of_regular fun x _ => ?_, fun x p q => ?_, fun x hx => (hVC hx).symm⟩
  · obtain ⟨P, hP, U, b, hyP, hU⟩ := h.exists_isBundleMap (j.symm y)
    obtain ⟨U', b', hU'⟩ := exists_isBundleMap_ofSet
      (U := fun y => (R y).symm.trans ((U (j.symm y)).trans (V (j.symm y))))
        ((hF'.symm.trans hF₂.isCovered.symm).trans (hU.isCovered.trans hV)) hT'
          (fun y p q => by simp [symm_mul (hR y), hU.map_mul, hmul]) (hP.preimage hj') fun y hy =>
            ⟨⟨⟨mem_univ y, hjt y⟩, hy, hjs (j.symm y)⟩, j.right_inv (hjt y)⟩
    exact ⟨_, _, U', b', hyP, hU'⟩
  · by_cases hx : j x ∈ C
    · refine ⟨_, _, (hF₁.isCovered.trans hV).trans hFD.isCovered, ⟨⟨disjoint_right.1 hKC hx, hjs x⟩,
        hCD hx⟩, .rfl, hVC hx, ?_⟩
      filter_upwards [(hD.preimage hj).mem_nhds (hCD hx)] with y hy hr
      by_cases hyC : j y ∈ C
      · exact hVC hyC
      · exact (hRV hy hr).symm.trans (hRC hyC)
    · refine ⟨_, _, hF₂.isCovered.trans hF', ⟨hjs x, mem_univ _⟩, .rfl, hRC hx,
        .of_forall fun y hr => ?_⟩
      by_cases hyC : j y ∈ C
      · exact (hRV (hCD hyC) hr).trans (hVC hyC)
      · exact hRC hyC
  · by_cases hx : j x ∈ C
    · rw [← hVC hx, hmul]
    · rw [← hRC hx, hR]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {W' : F'.Ends N ε} {W₁ : F₁.Ends N ε} {W₁' : F₁'.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {O : Set M₁} {R : ℝ}

omit [T2Space M₁] in
/-- Related bundles are carried along isomorphisms near the closed set. -/
private theorem Ends.areRelated_of_isCovered {C₁ : Set M₁}
    (hV : F₁.toMetricBundle.IsCovered F.toMetricBundle j V)
    (hV' : F₁'.toMetricBundle.IsCovered F'.toMetricBundle j V')
    (hmul : ∀ x p q, V x (p * q) = V x p * V x q) (hmul' : ∀ x p q, V' x (p * q) = V' x p * V' x q)
    (hj : ∀ k t y, R < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y) ∧
      V ((W₁.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ])
    (hj' : ∀ k t y, R < ε k * t → j ((W₁'.endAt k).map (t, y)) = (W'.endAt k).map (t, y) ∧
      V' ((W₁'.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ])
    (hT : T'.IsIdentification T (.refl M))
    (hF : ∀ x ∉ j.target, ∃ (P : Set M) (hP : IsOpen P) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (b : M → FormSpace), x ∈ P ∧ F'.IsBundleMap F (.ofSet P hP) U (fun _ => 1) b)
    (hC : IsClosed C) (hCj : C ⊆ j.target) (hC₁ : ∀ x ∈ C, j.symm x ∈ C₁) (hCj' : C₁ ⊆ j.source)
    (hW : ∀ x, 0 < W.time x → x ∈ C) (h : W₁'.AreRelated W₁ G C₁) : W'.AreRelated W G C := by
  classical
  obtain ⟨hW₁, T₂, F₂, h₂, U₁, b₁, hU₁, r, hr⟩ := h
  obtain ⟨K, hK, -, hKC, hF₂⟩ := h₂.exists_isIdentification
  -- the isomorphism near the closed set
  let Ψ (y : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    (V (j.symm y)).symm.trans ((U₁ (j.symm y)).trans (V' (j.symm y)))
  have hPo : IsOpen (j.target ∩ j.symm ⁻¹' Kᶜ) := j.symm.isOpen_inter_preimage hK.isOpen_compl
  have h1 : F.toMetricBundle.IsCovered F'.toMetricBundle (.ofSet _ hPo) Ψ := isCovered_ofSet
    ((hV.symm.trans hF₂.symm.isCovered).trans (hU₁.isCovered.trans hV')) hPo fun y hy =>
      ⟨⟨⟨hy.1, hy.2⟩, mem_univ _, j.map_target hy.1⟩, j.right_inv hy.1⟩
  obtain ⟨T₃, F₃, S, D, hD, hT₃, hS, hF₃, hSΨ, hCD, hDP, hFD⟩ := hT.exists_isIdentification hPo
    (fun y p q => by simp [Ψ, symm_mul (hmul _), hU₁.map_mul, hmul']) h1 hC
      fun y hy => ⟨hCj hy, disjoint_right.1 hKC (hC₁ y hy)⟩
  have hT₃' : T₃.IsIdentification T' (.refl M) := by simpa using hT₃.trans hT.symm
  obtain ⟨U₂, b₂, hU₂, h2⟩ := hT₃'.exists_isBundleMap (U := fun y => (S y).symm)
    (fun y => symm_mul (hS y)) hF₃.symm
  -- maps near each point
  have h3 (x : M) : ∃ (P : Set M) (hP : IsOpen P) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : M → FormSpace),
      x ∈ P ∧ F'.IsBundleMap F (.ofSet P hP) U (fun _ => 1) b := by
    by_cases hx : x ∈ j.target
    · obtain ⟨P, hP, U, b, hxP, hU⟩ := h₂.exists_isBundleMap (j.symm x)
      have h4 := (hV'.symm.trans hU₁.isCovered.symm).trans (hU.isCovered.trans hV)
      obtain ⟨U', b', hU'⟩ := exists_isBundleMap_ofSet h4 hT
        (fun y p q => by simp [symm_mul (hmul' _), symm_mul (hU₁.map_mul _), hU.map_mul, hmul])
          (j.symm.isOpen_inter_preimage hP) fun y hy =>
            ⟨⟨⟨hy.1, mem_univ _⟩, hy.2, j.map_target hy.1⟩, j.right_inv hy.1⟩
      exact ⟨_, j.symm.isOpen_inter_preimage hP, U', b', ⟨hx, hxP⟩, hU'⟩
    · exact hF x hx
  have h₃ : F₃.IsRelative F C := ⟨hT₃, ⟨Dᶜ, hD.isClosed_compl,
    (W.isEndSystem.isCompact_le 0).of_isClosed_subset hD.isClosed_compl
      fun x hx => not_lt.1 fun h => hx (hCD (hW x h)), disjoint_compl_left_iff_subset.2 hCD,
        hFD.symm.of_eqOnSource ⟨compl_compl D, fun _ _ => rfl⟩⟩, fun x => by
          obtain ⟨P, hP, U, b, hxP, hU⟩ := h3 x
          exact ⟨P, hP, _, _, hxP, by simpa using hU₂.trans hU⟩⟩
  -- far out the isomorphism is carried as it is
  obtain ⟨ρ, hρ, hRρ, hrρ⟩ : ∃ ρ, 0 ≤ ρ ∧ R ≤ ρ ∧ r ≤ ρ := ⟨max 0 (max R r), by simp⟩
  have hfar {k : κ} {t : ℝ} (ht : ρ < ε k * t) (y : (N k).Slice) :
      (W.endAt k).map (t, y) = (W'.endAt k).map (t, y) ∧
        j.symm ((W.endAt k).map (t, y)) = (W₁.endAt k).map (t, y) ∧
          (W₁.endAt k).map (t, y) = (W₁'.endAt k).map (t, y) := by
    have h4 := W₁.time_map k (p := (t, y)) (hρ.trans_lt ht)
    have h5 : (W₁.endAt k).map (t, y) = (W₁'.endAt k).map (t, y) := (hr k t (hrρ.trans_lt ht)).1 y
    have h6 := (hj k t y (hRρ.trans_lt ht)).1
    refine ⟨h6.symm.trans ((congrArg j h5).trans (hj' k t y (hRρ.trans_lt ht)).1), ?_, h5⟩
    rw [← h6, j.left_inv (hCj' (hW₁ _ (h4 ▸ hρ.trans_lt ht)))]
  let U (y : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if ρ < W.time y then U₁ (j.symm y) else U₂ y
  have hU {k : κ} {t : ℝ} (ht : ρ < ε k * t) (y : (N k).Slice) :
      U ((W.endAt k).map (t, y)) = U₁ ((W₁.endAt k).map (t, y)) := by
    rw [← (hfar ht y).2.1]
    exact if_pos (ht.trans_eq (W.time_map k (p := (t, y)) (hρ.trans_lt ht)).symm)
  have hlater : IsOpen {x | ρ < W.time x} :=
    isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous
  obtain ⟨b, hb⟩ : ∃ b, F₃.IsBundleMap F' (.refl M) U (fun _ => 1) b := by
    refine exists_isBundleMap_of_forall_regular (fun y p q => ?_) fun y _ => ?_
    · by_cases hy : ρ < W.time y
      · simp only [U, if_pos hy, hU₁.map_mul]
      · simp only [U, if_neg hy, hU₂.map_mul]
    · by_cases hy : ρ < W.time y
      · obtain ⟨k, ⟨t, z⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hρ.trans_lt hy)
        have h4 := (hU₁.comp_isIdentification ((h₃.isIdentification_endAt W hW k).symm.trans
          (h₂.isIdentification_endAt W₁ hW₁ k))).trans_isIdentification
            ((W₁'.endAt k).isIdentification.symm.trans (W'.endAt k).isIdentification)
        set i := (((W.endAt k).map.symm.trans (W₁.endAt k).map).trans (.refl M₁)).trans
          ((W₁'.endAt k).map.symm.trans (W'.endAt k).map)
        have h5 {p : ℝ × (N k).Slice} (hp : p ∈ (W.endAt k).map.source)
            (ht : ρ < W.time ((W.endAt k).map p)) : (W.endAt k).map p ∈ i.source ∧
              (W.endAt k).map p = i ((W.endAt k).map p) ∧ U ((W.endAt k).map p) =
                U₁ ((W₁.endAt k).map ((W.endAt k).map.symm ((W.endAt k).map p))) := by
          obtain ⟨t, z⟩ := p
          replace ht : ρ < ε k * t := ht.trans_eq (W.isEndSystem.apply_map k _ hp)
          have ht₀ := hρ.trans_lt ht
          obtain ⟨h6, -, h7⟩ := hfar ht z
          have h8 := (W.endAt k).map.left_inv hp
          have h9 := ((W₁'.endAt k).mem_source_map (t, z)).2 ht₀
          have h10 := (W₁'.endAt k).map.left_inv h9
          have h11 := (W₁'.endAt k).map.map_source h9
          rw [← h7] at h10 h11
          exact ⟨by simp [i, h8, h10, h11, (W.endAt k).map.map_source hp,
            ((W₁.endAt k).mem_source_map (t, z)).2 ht₀, ((W'.endAt k).mem_source_map (t, z)).2 ht₀],
            by simp [i, h8, h10, ← h6], by rw [h8, hU ht z]⟩
        obtain ⟨h6, -, h7⟩ := h5 hp hy
        refine ⟨_, _, _, _, h4.restrOpen hlater, ⟨h6, hy⟩, rfl, h7, fun x hx => ?_⟩
        obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (W.endAt k).map.source, (W.endAt k).map p = x :=
          ⟨_, (W.endAt k).map.map_target hx.1.1.1.1, (W.endAt k).map.right_inv hx.1.1.1.1⟩
        obtain ⟨-, h8, h9⟩ := h5 hp hx.2
        exact ⟨mem_univ _, h8, fun _ => h9⟩
      · refine ⟨_, _, _, _, hU₂, mem_univ y, rfl, if_neg hy, fun z _ => ⟨mem_univ z, rfl,
          fun hz => ?_⟩⟩
        by_cases hz' : ρ < W.time z
        · have h4 := hDP (hCD (hW z (hρ.trans_lt hz')))
          rw [h2 z (mem_univ z) hz, hSΨ z h4 hz, LinearIsometryEquiv.symm_symm]
          obtain ⟨k, ⟨t, x⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hρ.trans_lt hz')
          have ht : ρ < ε k * t := hz'.trans_eq (W.isEndSystem.apply_map k _ hp)
          obtain ⟨-, h5, h6⟩ := hfar ht x
          refine (hU ht x).trans ?_
          show _ = (V (j.symm ((W.endAt k).map (t, x)))).symm.trans
            ((U₁ (j.symm ((W.endAt k).map (t, x)))).trans (V' (j.symm ((W.endAt k).map (t, x)))))
          rw [h5, (hj k t x (hRρ.trans_lt ht)).2, h6, (hj' k t x (hRρ.trans_lt ht)).2]
          rfl
        · exact if_neg hz'
  refine ⟨hW, T₃, F₃, h₃, U, b, hb, ρ, fun k t ht => ⟨fun y => (hfar ht y).1, ?_⟩⟩
  convert (hr k t (hrρ.trans_lt ht)).2 using 2 with y
  exact hU ht y

/-- **Related bundles** over orbifolds which are the same near a closed set, as far as two bundles
over them go.  Off this set the orbifolds may be different. -/
theorem Ends.areRelated_iff_of_isCovered (hs : j.source = univ) (ht : j.target = univ)
    (hO : IsOpen O) (hV : F₁.toMetricBundle.IsCovered F.toMetricBundle (j.restrOpen O hO) V)
    (hV' : F₁'.toMetricBundle.IsCovered F'.toMetricBundle (j.restrOpen O hO) V')
    (hmul : ∀ x p q, V x (p * q) = V x p * V x q) (hmul' : ∀ x p q, V' x (p * q) = V' x p * V' x q)
    (hj : ∀ k t y, R < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y) ∧
      V ((W₁.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ])
    (hj' : ∀ k t y, R < ε k * t → j ((W₁'.endAt k).map (t, y)) = (W'.endAt k).map (t, y) ∧
      V' ((W₁'.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ])
    (hT : T'.IsIdentification T (.refl M)) (hT₁ : T₁'.IsIdentification T₁ (.refl M₁))
    (hF : ∀ x ∉ j '' O, ∃ (P : Set M) (hP : IsOpen P) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (b : M → FormSpace), x ∈ P ∧ F'.IsBundleMap F (.ofSet P hP) U (fun _ => 1) b)
    (hF₁ : ∀ x ∉ O, ∃ (P : Set M₁) (hP : IsOpen P) (U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (b : M₁ → FormSpace), x ∈ P ∧ F₁'.IsBundleMap F₁ (.ofSet P hP) U (fun _ => 1) b)
    (hC : IsClosed C) (hCO : j ⁻¹' C ⊆ O) (hW : ∀ x, 0 < W.time x → x ∈ C)
    (hW₁ : ∀ x, 0 < W₁.time x → j x ∈ C) :
    W₁'.AreRelated W₁ G (j ⁻¹' C) ↔ W'.AreRelated W G C := by
  have hjs (x : M₁) : x ∈ j.source := hs ▸ mem_univ x
  have hjt (y : M) : y ∈ j.target := ht ▸ mem_univ y
  have h1 {x : M₁} {y : M} {V : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : j x = y ∧ V x = .refl ℝ ℍ[ℝ]) :
      j.symm y = x ∧ (V (j.symm y)).symm = .refl ℝ ℍ[ℝ] := by
    rw [← h.1, j.left_inv (hjs x), h.2]
    exact ⟨rfl, rfl⟩
  have h2 {y : M} (hy : y ∈ C) : j (j.symm y) ∈ C := by rwa [j.right_inv (hjt y)]
  refine ⟨areRelated_of_isCovered hV hV' hmul hmul' hj hj' hT (fun x hx => hF x ?_) hC
    (fun y hy => ⟨hjt y, hCO (h2 hy)⟩) (fun y hy => h2 hy) (fun x hx => ⟨hjs x, hCO hx⟩) hW,
      areRelated_of_isCovered (R := R) hV.symm hV'.symm (fun y => symm_mul (hmul _))
        (fun y => symm_mul (hmul' _)) (fun k t y h => h1 (hj k t y h))
          (fun k t y h => h1 (hj' k t y h)) hT₁ (fun x hx => hF₁ x fun h => hx ⟨hjs x, h⟩)
            (hC.preimage (continuousOn_univ.1 (hs ▸ j.continuousOn))) (fun x hx => ⟨hjs x, hCO hx⟩)
              (fun x hx => hx) (fun y hy => ⟨hjt y, hCO (h2 hy)⟩) hW₁⟩
  rintro ⟨z, hz, rfl⟩
  exact hx ((j.restrOpen O hO).map_source ⟨hjs z, hz⟩)

end FurtherProofs.Orbifold.QuaternionBundle
