/-
Bundles over punctured four-orbifolds which are changed at the points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.ChangedPoints
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Solutions
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits

/-!
# Punctured four-orbifolds whose bundle is changed at the points

A four-orbifold has ends in the place of some of its points.  Automorphisms of the bundles over the
links of these points need not extend over them.  But they give another bundle over the orbifold,
which is the same bundle without the points, with the same ends.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_carry_eq`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter Manifold Function
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot
  (formMap formMap_formMap formMap_one_apply headForm liftForm)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M'] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ ι : Type*} [Finite ι] {N : κ → SliceDatum J}
  {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} (p : Puncture W' W j q K)
  {v : ∀ i, (N₀ i).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : ∀ i, (N₀ i).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hv : ∀ i, (N₀ i).bundle.IsTurn (N₀ i).bundle (v i) (c i))

omit [I.Boundaryless] [T2Space M] [J.Boundaryless] [Finite ι] in
private theorem mem_source_map (W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)) (i : ι)
    (z : ℝ × (N₀ i).Slice) : z ∈ (W'.endAt (.inr i)).map.source ↔ 0 < z.1 :=
  ((W'.endAt (.inr i)).mem_source_map z).trans (iff_of_eq (congrArg (0 < ·) (one_mul z.1)))

include hv

omit [I.Boundaryless] [T2Space M] [J.Boundaryless] [Finite ι] in
/-- The automorphisms of the bundles over the links as one of `F` near the points. -/
private theorem exists_turn : ∃ V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x a b, V x (a * b) = V x a * V x b) ∧
    ∀ i (z : ℝ × (N₀ i).Slice) y, 0 < z.1 → (W'.endAt (.inr i)).map z = y →
      V (j y) = (p.turn y).symm.trans ((v i z.2).trans (p.turn y)) := by
  let g (s : Σ i, {z : ℝ × (N₀ i).Slice // 0 < z.1}) : M' := (W'.endAt (.inr s.1)).map s.2.1
  have hs (s : Σ i, {z : ℝ × (N₀ i).Slice // 0 < z.1}) : s.2.1 ∈ (W'.endAt (.inr s.1)).map.source :=
    (mem_source_map W' s.1 s.2.1).2 s.2.2
  have hg : Injective fun s => j (g s) := fun s t hst => by
    have h1 : g s = g t := j.injOn (p.source_eq ▸ mem_univ _) (p.source_eq ▸ mem_univ _) hst
    obtain ⟨i, z⟩ := s
    obtain ⟨i', z'⟩ := t
    obtain rfl : i = i' := by
      by_contra h2
      have h3 : g ⟨i, z⟩ ∈ (W'.endAt (.inr i')).map.target :=
        h1 ▸ (W'.endAt (.inr i')).map.map_source (hs ⟨i', z'⟩)
      exact disjoint_left.1 (W'.isEndSystem.disjoint fun h => h2 (Sum.inr_injective h))
        ((W'.endAt (.inr i)).map.map_source (hs ⟨i, z⟩)) h3
    exact congrArg (Sigma.mk i)
      (Subtype.ext ((W'.endAt (.inr i)).map.injOn (hs ⟨i, z⟩) (hs ⟨i, z'⟩) h1))
  refine ⟨extend (fun s => j (g s)) (fun s => (p.turn (g s)).symm.trans
    ((v s.1 s.2.1.2).trans (p.turn (g s)))) fun _ => .refl ℝ ℍ[ℝ], fun x a b => ?_, ?_⟩
  · by_cases hx : ∃ s, j (g s) = x
    · obtain ⟨s, rfl⟩ := hx
      have h1 (a b : ℍ[ℝ]) : (p.turn (g s)).symm (a * b) =
          (p.turn (g s)).symm a * (p.turn (g s)).symm b :=
        (p.turn (g s)).injective (by simp [p.isBundleMap.map_mul])
      rw [hg.extend_apply]
      simp [h1, p.isBundleMap.map_mul, (hv s.1).isBundleMap.map_mul]
    · rw [extend_apply' _ _ _ hx]
      rfl
  · rintro i z _ hz rfl
    exact hg.extend_apply _ _ ⟨i, z, hz⟩

omit [I.Boundaryless] [T2Space M] [Finite ι] in
/-- Near the points this automorphism of `F` is one of the bundles over the links. -/
private theorem isCovered {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : ∀ i (z : ℝ × (N₀ i).Slice) y, 0 < z.1 → (W'.endAt (.inr i)).map z = y →
      V (j y) = (p.turn y).symm.trans ((v i z.2).trans (p.turn y))) {O : Set M} (hO : IsOpen O)
    (hOj : ∀ x ∈ O, ∃ i, ∃ z : ℝ × (N₀ i).Slice, 0 < z.1 ∧ j ((W'.endAt (.inr i)).map z) = x) :
    F.toMetricBundle.IsCovered F.toMetricBundle (.ofSet O hO) V := .of_forall fun x hx => by
  obtain ⟨i, z, hz, rfl⟩ := hOj x hx
  have h1 := (W'.endAt (.inr i)).isIdentification.isCovered.trans p.isBundleMap.isCovered
  set e := (W'.endAt (.inr i)).map.trans j
  have hx' : e z ∈ e.target :=
    e.map_source ⟨(mem_source_map W' i z).2 hz, p.source_eq ▸ mem_univ _⟩
  refine ⟨_, ?_, e.symm.trans ((OpenPartialHomeomorph.refl _).trans e),
    ⟨hx', mem_univ _, e.map_target hx'⟩, ?_,
      h1.symm.trans ((hv i).cylinder.isBundleMap.isCovered.trans h1)⟩
  · filter_upwards [e.open_target.mem_nhds hx'] with x hx
    have h3 := hV i (e.symm x) _ ((mem_source_map W' i _).1 (e.map_target hx).1) rfl
    rw [show j ((W'.endAt (.inr i)).map (e.symm x)) = x from e.right_inv hx] at h3
    exact h3.symm
  · filter_upwards [e.open_target.mem_nhds hx'] with x hx using e.right_inv hx

omit [Finite ι] in
/-- A map of bundles which is given by the automorphisms of the bundles over the links. -/
private theorem formMap_eq_carry {A : M → FormSpace} (hA : F.IsConnection A) {O : Set M'}
    {hO : IsOpen O} {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : M' → Matrix (Fin 4) (Fin 4) ℝ}
    {b : M' → FormSpace} (h : F'.IsBundleMap F (j.restrOpen O hO) U B b) {i : ι}
    (hU : ∀ z : ℝ × (N₀ i).Slice, 0 < z.1 → (W'.endAt (.inr i)).map z ∈ O →
      lift ((W'.endAt (.inr i)).map z) ∈ (regular : Set (Cover I M')) →
        U ((W'.endAt (.inr i)).map z) = (v i z.2).trans (p.turn ((W'.endAt (.inr i)).map z)))
    {z : ℝ × (N₀ i).Slice} (hz : 0 < z.1) (hzO : (W'.endAt (.inr i)).map z ∈ O)
    {β : (N₀ i).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hβ : p.pull A ((W'.endAt (.inr i)).map z) = liftForm (β z.2)) :
    formMap (B ((W'.endAt (.inr i)).map z)) (U ((W'.endAt (.inr i)).map z)).symm
      (A (j ((W'.endAt (.inr i)).map z))) + b ((W'.endAt (.inr i)).map z) =
        liftForm ((hv i).carry β z.2) := by
  have h1 := h.comp_isIdentification (F'' := (N₀ i).bundle.cylinder)
    (W'.endAt (.inr i)).isIdentification
  have h2 := (hv i).cylinder.isBundleMap.trans
    (p.isBundleMap.comp_isIdentification (F'' := (N₀ i).bundle.cylinder)
      (W'.endAt (.inr i)).isIdentification)
  have hj (y : M') : y ∈ j.source := p.source_eq ▸ mem_univ y
  have h3 := h1.formMap_add_eq ((h2.restrOpen
    ((W'.endAt (.inr i)).map.isOpen_inter_preimage hO)).of_eqOnSource ⟨ext fun z =>
      ⟨fun h => ⟨⟨mem_univ _, h.1, hj _⟩, h.1, h.2.2⟩, fun h => ⟨h.2.1, hj _, h.2.2⟩⟩,
        fun _ _ => rfl⟩) (fun z hz hr => ?_)
      (x := z) ⟨(mem_source_map W' i z).2 hz, hj _, hzO⟩ (hA.1.isSmoothAt _)
  · refine h3.trans ?_
    have h4 (w : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
        liftForm (formMap 1 (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) w + c i z.2) =
          formMap 1 (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (liftForm w) + headForm 3 ℍ[ℝ] (c i z.2) := by
      ext k : 1
      rw [PiLp.add_apply, formMap_one_apply]
      refine Fin.cases ?_ (fun k => ?_) k
      · exact ((add_zero _).trans (map_zero U)).symm
      · exact congrArg (· + c i z.2 k) (formMap_one_apply U w k)
    rw [IsTurn.carry_apply, h4, ← hβ, pull, map_add, formMap_formMap, add_right_comm, ← add_assoc]
    rfl
  · obtain ⟨e, he⟩ := (W'.endAt (.inr i)).isIdentification z hz.1
    exact hU z ((mem_source_map W' i z).1 hz.1) hz.2.2
      (he.apply_lift ▸ (he.mem_regular_iff he.lift_mem_source).2 hr)

/-- **The bundle changes at the points** by automorphisms `v i` of the bundles over their links. -/
theorem exists_carry_eq {A : M → FormSpace} (hA : F.IsConnection A) {R : ℝ}
    {β : ∀ i, (N₀ i).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hβ : ∀ i (z : ℝ × (N₀ i).Slice), R < z.1 →
      p.pull A ((W'.endAt (.inr i)).map z) = liftForm (β i z.2)) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (h : F₁.IsRelative F (interior K)ᶜ)
      (hW : ∀ x, 0 < W.time x → x ∈ (interior K)ᶜ) (p₁ : Puncture W' (h.ends W hW) j q K)
      (A₁ : M → FormSpace) (R₁ : ℝ), F₁.IsConnection A₁ ∧
        ∀ i (z : ℝ × (N₀ i).Slice), R₁ < z.1 →
          p₁.pull A₁ ((W'.endAt (.inr i)).map z) = liftForm ((hv i).carry (β i) z.2) := by
  have hjs (y : M') : y ∈ j.source := p.source_eq ▸ mem_univ y
  obtain ⟨V, hV, hVv⟩ := p.exists_turn hv
  -- the neighbourhood of the points
  have hZ : IsClosed (j '' {y | W'.time y ≤ 0}) :=
    ((W'.isEndSystem.isCompact_le 0).image_of_continuousOn
      (j.continuousOn.mono fun y _ => hjs y)).isClosed
  have hO := (isOpen_interior (s := K)).inter hZ.isOpen_compl
  set O := interior K ∩ (j '' {y | W'.time y ≤ 0})ᶜ
  have hq := finite_range q
  have hqO : range q ⊆ O := by
    rintro _ ⟨i, rfl⟩
    refine ⟨mem_interior_iff_mem_nhds.2 (p.mem_nhds i), ?_⟩
    rintro ⟨y, -, hy⟩
    exact p.target_eq.subset (hy ▸ j.map_source (hjs y)) ⟨i, rfl⟩
  have hOq {x : M} (hx : x ∈ O \ range q) : ∃ i, ∃ z : ℝ × (N₀ i).Slice, 0 < z.1 ∧
      j ((W'.endAt (.inr i)).map z) = x := by
    obtain ⟨y, rfl⟩ : ∃ y, j y = x := ⟨j.symm x, j.right_inv (p.target_eq.superset hx.2)⟩
    have hy : 0 < W'.time y := not_le.1 fun h => hx.1.2 ⟨y, h, rfl⟩
    obtain ⟨i, z, hz, rfl⟩ := p.exists_map_eq (interior_subset hx.1.1) hy
    exact ⟨i, z, hz ▸ hy, rfl⟩
  have hFV := p.isCovered hv hVv (hO.sdiff hq.isClosed) fun x => hOq
  obtain ⟨T₁, F₁, L, O', hO', w, R₁, B, b, a, hLO, hqO', h1, hw, hwL, hR₁, hreg⟩ :=
    exists_isRelative_of_isCovered hq.isCompact hO hqO hV hFV
  have h : F₁.IsRelative F (interior K)ᶜ :=
    h1.mono (compl_subset_compl.2 (hLO.trans inter_subset_left))
  have hW (x : M) (hx : 0 < W.time x) : x ∈ (interior K)ᶜ :=
    fun h => (p.time_nonpos (interior_subset h)).not_gt hx
  have hLK {y : M'} (hy : j y ∉ K) : j y ∉ L := fun h => hy (interior_subset (hLO h).1)
  have hjw : F'.IsBundleMap F₁ j (fun y => (p.turn y).trans (w (j y)))
      (fun y => p.matrix y * B (j y))
        fun y => p.shift y + formMap (p.matrix y) (p.turn y).symm (b (j y)) :=
    (p.isBundleMap.trans hw).of_eqOnSource ⟨ext fun y => ⟨fun hy => ⟨hy, p.target_eq.subset
      (j.map_source hy)⟩, fun hy => hy.1⟩, fun _ _ => rfl⟩
  have hpos := p.isPositive.trans h.isIdentification_frame.symm.isPositive
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at hpos
  have hB (x : M) (hx : x ∈ (range q)ᶜ) : B x * (B x)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1
      (hw.mem_specialOrthogonalGroup ((h.isIdentification_frame.symm.restrOpen
        hq.isClosed.isOpen_compl).of_eqOnSource (i := .ofSet _ hq.isClosed.isOpen_compl)
          ⟨(univ_inter _).symm, fun _ _ => rfl⟩).isIsometry hx)).1
  have hoff {y : M'} (hy : j y ∉ K) : (p.turn y).trans (w (j y)) = .refl ℝ ℍ[ℝ] ∧
      p.matrix y * B (j y) = 1 ∧
        p.shift y + formMap (p.matrix y) (p.turn y).symm (b (j y)) = 0 := by
    obtain ⟨h2, h3, h4⟩ := p.eq_of_notMem hy
    obtain ⟨h5, h6, h7⟩ := hwL _ (hLK hy)
    rw [h2, h3, h4, h5, h6, h7, mul_one, map_zero, add_zero]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨A₁, S, hA₁, hS⟩ : ∃ (A₁ : M → FormSpace) (S : ℝ), F₁.IsConnection A₁ ∧
      ∀ i (z : ℝ × (N₀ i).Slice) y, S < z.1 → (W'.endAt (.inr i)).map z = y →
        formMap (p.matrix y * B (j y)) ((p.turn y).trans (w (j y))).symm (A₁ (j y)) +
          (p.shift y + formMap (p.matrix y) (p.turn y).symm (b (j y))) =
            liftForm ((hv i).carry (β i) z.2) := by
    obtain ⟨A₁, hA₁, hAA⟩ := hR₁.exists_isConnection_nhdsSet hq.isClosed hqO' hA
    obtain ⟨t, ht⟩ := eventually_atTop.1 (eventually_all.2 fun i => eventually_comap.1
      ((p.tendsto i).eventually ((eventually_nhdsSet_iff_forall.1 hAA _ (mem_range_self i)).and
        (hO'.mem_nhds (hqO' (mem_range_self i))))))
    refine ⟨A₁, max (max t 0) R, hA₁, ?_⟩
    rintro i z _ hz rfl
    obtain ⟨h3, h4⟩ := ht z.1 ((le_max_left t 0).trans ((le_max_left _ _).trans hz.le)) i z rfl
    have hjO : IsOpen (j ⁻¹' O') := hO'.preimage p.continuous
    have h5 := (hjw.trans hR₁).of_eqOnSource (i := j.restrOpen _ hjO) ⟨rfl, fun _ _ => rfl⟩
    have h6 := p.formMap_eq_carry hv hA h5 (i := i) (fun z hz hzO hr => ?_)
      ((le_max_right t 0).trans_lt ((le_max_left _ _).trans_lt hz)) h4
        (hβ i z ((le_max_right _ _).trans_lt hz))
    · rw [h3, ← h6, map_add, formMap_formMap]
      exact (add_assoc _ _ _).trans (congrArg (_ + ·) (add_comm _ _))
    · obtain ⟨e, U, C, d, he⟩ := p.isBundleMap.exists_lift (hjs ((W'.endAt (.inr i)).map z))
      obtain ⟨h6, h7⟩ := hreg _ ⟨hzO, p.target_eq.subset (j.map_source (hjs _))⟩
        (he.apply_lift ▸ (he.mem_regular_iff he.lift_mem_source).2 hr)
      rw [h6, h7, hVv i z _ hz rfl]
      exact LinearIsometryEquiv.ext fun _ => by simp
  exact ⟨T₁, F₁, h, hW, { p with
    isPositive := hpos
    turn := _
    matrix := _
    shift := _
    isBundleMap := hjw
    isIdentification := (hjw.trans_isIdentification (F₁.toMetricBundle.isIdentification_ofSet
      p.isClosed.isOpen_compl)).isIdentification fun y hy => hoff hy.2
    eq_of_notMem := hoff
    apply_inl := p.apply_inl
    apply_inr_mem := p.apply_inr_mem
    tendsto := p.tendsto
    exists_rays := p.exists_rays
    matrix_mul_transpose := fun y => by
      rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc (B (j y)), hB _ (p.target_eq.subset
        (j.map_source (hjs y))), one_mul, p.matrix_mul_transpose]
    exists_factor_eq := p.exists_factor_eq
    exists_static := ⟨A₁, S, hA₁, fun i => ⟨_, hS i⟩⟩ }, A₁, S, hA₁, fun i z hz => hS i z _ hz rfl⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture
