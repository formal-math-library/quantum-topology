/-
Four-orbifolds which consist of two others, without points near which these are isometric to them.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.JoinedParts

/-!
# Joined four-orbifolds without some points, and isometries

Let a four-orbifold consist of two parts with necks between them, and let the parts be isometric to
it near some of their points.  Near these points the frames, and the reference connections of the
bundles, may be different.  Without these points the orbifold still consists of the two parts
without them, and all three have cylindrical ends in the place of the points.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.of_isEquivalence`: a change of the
  bundle near the points.
* `FurtherProofs.Orbifold.IsJoin.exists_puncture_of_isIsometry`
-/

open scoped Manifold Quaternion Topology Matrix
open Set Filter TopologicalSpace
open FurtherProofs.InstantonKnot (formMap formMap_formMap)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M L : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace L] [OrbifoldSpace I L] [T2Space L]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {T₁ : MetricFrame I L 4}
  {F : QuaternionBundle T} {F₁ : QuaternionBundle T₁} {a : OpenPartialHomeomorph L M} {V : Set M}

section Part

variable {κ ι : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F₁.Ends N ε} {S : MetricFrame I L 4}
  {G : QuaternionBundle S} {q : ι → L} {K C : Set L}

/-- **The ends** of a bundle which is changed on a compact set. -/
private theorem exists_ends (h : G.IsEquivalence F₁ (.refl L) (fun _ => .refl ℝ ℍ[ℝ]) K)
    (W : F₁.Ends N ε) (hKW : ∀ x ∈ K, W.time x ≤ 0) :
    ∃ W₀ : G.Ends N ε, W₀.time = W.time ∧ ∀ k, (W₀.endAt k).map = (W.endAt k).map := by
  have hK := h.isCompact.isClosed.isOpen_compl
  have h1 := h.isIdentification.of_eqOnSource (i := .ofSet Kᶜ hK)
    ⟨by simp [hK.interior_eq], fun _ _ => rfl⟩
  refine ⟨{
    endAt := fun k =>
      { map := (W.endAt k).map
        mem_source_map := (W.endAt k).mem_source_map
        isIdentification := (W.endAt k).isIdentification.trans_ofSet h1.symm fun x hx hxK =>
          (hKW x hxK).not_gt (W.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨k, hx⟩)) }
    sign_mul_self := W.sign_mul_self
    time := W.time
    isEndSystem := ⟨W.isEndSystem.contMDiff, W.isEndSystem.isCompact_le, W.isEndSystem.apply_map,
      W.isEndSystem.iUnion_target, W.isEndSystem.disjoint⟩ }, rfl, fun _ => rfl⟩

variable [I.Boundaryless]

/-- **Ends in the place of points** do not depend on the frames and on the connection near these
points. -/
theorem QuaternionBundle.Ends.Puncture.of_isEquivalence {M' : Type*} [TopologicalSpace M']
    [OrbifoldSpace I M'] {T' : MetricFrame I M' 4} {F' : QuaternionBundle T'}
    {N₀ : ι → SliceDatum J} {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W₀ : G.Ends N ε}
    {j : OpenPartialHomeomorph M' L} {K₀ : Set L} (p : Puncture W' W₀ j q K₀)
    (h : G.IsEquivalence F₁ (.refl L) (fun _ => .refl ℝ ℍ[ℝ]) K) (hT : S.IsIsometry T₁ (.refl L))
    (hK : K₀ ⊆ K) (hKW : ∀ x ∈ K, W.time x ≤ 0)
    (hW : ∀ k x, 0 < ε k * x.1 → (W₀.endAt k).map x = (W.endAt k).map x) :
    Nonempty (Puncture W' W j q K) := by
  have h1 := p.isBundleMap.trans h.isBundleMap
  rw [OpenPartialHomeomorph.trans_refl] at h1
  have hpos := p.isPositive.trans h.isPositive
  rw [OpenPartialHomeomorph.trans_refl] at hpos
  have hB (x : L) : h.matrix x * (h.matrix x)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1
      (h.isBundleMap.mem_specialOrthogonalGroup hT (mem_univ x))).1
  have hoff {y : M'} (hy : j y ∉ K) : (p.turn y).trans (.refl ℝ ℍ[ℝ]) = .refl ℝ ℍ[ℝ] ∧
      p.matrix y * h.matrix (j y) = 1 ∧
        p.shift y + formMap (p.matrix y) (p.turn y).symm (h.shift (j y)) = 0 := by
    obtain ⟨h2, h3, h4⟩ := p.eq_of_notMem fun h => hy (hK h)
    rw [h2, h3, h4, h.matrix_eq_one hy, h.shift_eq_zero hy, mul_one, map_zero, add_zero]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨A, R, hA, hAR⟩ := p.exists_static
  exact ⟨{ p with
    isPositive := hpos
    turn := _
    matrix := _
    shift := _
    isBundleMap := h1
    isClosed := h.isCompact.isClosed
    isCompact := h.isCompact
    mem_nhds := fun i => mem_of_superset (p.mem_nhds i) hK
    time_nonpos := fun hx => hKW _ hx
    isIdentification := (h1.trans_isIdentification (F₁.toMetricBundle.isIdentification_ofSet
      h.isCompact.isClosed.isOpen_compl)).isIdentification fun y hy => hoff hy.2
    eq_of_notMem := hoff
    apply_inl := fun k x hx => (p.apply_inl k x hx).trans (hW k x hx)
    apply_inr_mem := fun i x hx => hK (p.apply_inr_mem i x hx)
    tendsto := p.tendsto
    exists_rays := p.exists_rays
    matrix_mul_transpose := fun y => by
      rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc (h.matrix (j y)), hB, one_mul,
        p.matrix_mul_transpose]
    exists_factor_eq := p.exists_factor_eq
    exists_static := ⟨h.carry.symm A, R, (h.isConnection_carry (A := h.carry.symm A)).1
      ((h.carry.apply_symm_apply A).symm ▸ hA), fun i => (hAR i).imp fun β hβ x y hx hy => by
        rw [← hβ x y hx hy]
        conv_rhs => rw [← h.carry.apply_symm_apply A]
        rw [h.carry_apply, map_add, formMap_formMap, add_assoc, add_comm (p.shift y)]
        rfl⟩ }⟩

/-- **A part which is isometric to the orbifold on a compact set** has the same bundle there, up to
a change of the frames and of the connection. -/
private theorem exists_isEquivalence (h : F₁.AgreesAlong F.toMetricBundle a) (ha : a.source = univ)
    (hT : T₁.IsIsometry T (a.restrOpen (interior K) isOpen_interior)) (hK : IsCompact K)
    (hC : IsClosed C) (hCK : C ⊆ interior K) :
    ∃ (S : MetricFrame I L 4) (G : QuaternionBundle S), S.IsIsometry T₁ (.refl L) ∧
      G.IsEquivalence F₁ (.refl L) (fun _ => .refl ℝ ℍ[ℝ]) K ∧ ∀ s, ∀ hs : IsOpen s, s ⊆ C →
        G.toMetricBundle.IsIdentification F.toMetricBundle (a.restrOpen s hs) := by
  obtain ⟨χ, hχ, h0, h1, -⟩ := exists_isSmoothFunction_zero_one_nhds I
    isOpen_interior.isClosed_compl hC (disjoint_compl_left_iff_subset.2 hCK)
  set j := (a.restrOpen (interior K) isOpen_interior).symm
  have hjt : j.target = interior K := by
    show a.source ∩ interior K = _
    rw [ha, univ_inter]
  have h2 : F.AgreesAlong F₁.toMetricBundle j :=
    (h.of_eqOn (j' := a.restrOpen (interior K) isOpen_interior) inter_subset_left
      fun _ _ => rfl).symm
  obtain ⟨B, b, hB, -⟩ := QuaternionBundle.exists_isBundleMap h2.isPositive (fun _ _ _ => rfl)
    h2.isCovered
  obtain ⟨S, hS, hm, G, R, A, hR, hoff, hreg, hG, hid⟩ :=
    QuaternionBundle.exists_isBundleMap_of_isometries (κ := Unit) (F := F₁) (F' := fun _ => F)
      (j := fun _ => j) (U := fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ => hB)
      (fun _ x hx => hB.mem_specialOrthogonalGroup hT.symm hx)
      (fun k l hkl => (hkl (Subsingleton.elim k l)).elim) hχ fun x hx => mem_iUnion.2 ⟨(),
        hjt.ge (by_contra fun hxK => notMem_tsupport_iff_eventuallyEq.2
          (eventually_nhdsSet_iff_forall.1 h0 x hxK) hx)⟩
  have hoff' {x : L} (hx : x ∉ interior K) := hoff x fun _ => hjt.symm ▸ hx
  refine ⟨_, G, hR.isIsometry fun x _ => hS x, ?_, fun s hs hsC => ?_⟩
  · have hoffK : G.toMetricBundle.IsIdentification F₁.toMetricBundle
        (.restrOpen (.refl L) Kᶜ hK.isClosed.isOpen_compl) :=
      (hR.restrOpen hK.isClosed.isOpen_compl).isIdentification fun x hx =>
        hoff' fun h => hx.2 (interior_subset h)
    refine ⟨rfl, rfl, (hR.isIsometry fun x _ => hS x).isPositive, fun x _ => ?_, fun _ _ _ => rfl,
      hK, hoffK.of_eqOnSource ⟨by simp [hK.isClosed.isOpen_compl.interior_eq], fun _ _ => rfl⟩,
      fun _ => rfl⟩
    by_cases hx : x ∈ interior K
    · obtain ⟨e, W, he⟩ := (hG ()).2.symm.trans h2.isCovered x
        ⟨hjt.ge hx, j.map_target (hjt.ge hx)⟩
      exact ⟨e, W, he.congr fun y hy =>
        ⟨mem_univ _, (j.right_inv (he.proj_mem_source hy).1).symm, rfl⟩⟩
    · obtain ⟨e, W, C, c, he⟩ := hR.exists_lift (mem_univ x)
      refine ⟨e, W, he.toIsLift, he.isBundleMap.isCovered, fun {y} hy hy' => ?_⟩
      rw [(he.apply_eq hy hy').1]
      by_cases hyK : proj y ∈ interior K
      · have hr : y ∈ regular := hy'.resolve_left fun h => hx (by rwa [h, proj_lift] at hyK)
        have hz := j.map_target (hjt.ge hyK)
        obtain ⟨e', W', C', c', he'⟩ := hB.exists_lift hz
        have h3 := hreg () _ hz ((he'.mem_regular_iff he'.lift_mem_source).1 (by
          rwa [he'.apply_lift, j.right_inv (hjt.ge hyK), lift_mem_regular_iff]))
        rwa [j.right_inv (hjt.ge hyK)] at h3
      · exact (hoff' hyK).1
  · have h3 := a.symm.isOpen_inter_preimage hs
    refine (hid () _ h3 fun x hx => ?_).symm.of_eqOnSource ⟨ext fun x => ?_, fun _ _ => rfl⟩
    · exact (eventually_nhdsSet_iff_forall.1 h1 _ (hsC hx.2)).self_of_nhds
    · have hxa : x ∈ a.source := ha.ge (mem_univ x)
      have h4 : a.symm (a x) = x := a.left_inv hxa
      exact ⟨fun hx => ⟨hjt.ge (hCK (hsC hx.2)), a.map_source hxa, mem_preimage.2 (h4.symm ▸ hx.2)⟩,
        fun hx => ⟨hxa, h4 ▸ hx.2.2⟩⟩

/-- **A part which is isometric to the orbifold near some points** may be changed near them such
that its bundle is that of the orbifold there.  The ends do not change. -/
private theorem exists_changed [Finite ι] (h : F₁.AgreesAlong F.toMetricBundle a)
    (ha : a.source = univ) (hV : IsOpen V) (hqV : ∀ i, a (q i) ∈ V)
    (hT : T₁.IsIsometry T (a.trans (.ofSet V hV))) (hVW : ∀ x, a x ∈ V → W.time x ≤ 0) :
    ∃ (K O : Set L) (hO : IsOpen O) (S : MetricFrame I L 4) (G : QuaternionBundle S)
      (W₀ : G.Ends N ε), K ⊆ a ⁻¹' V ∧ O ⊆ K ∧ (∀ i, q i ∈ O) ∧ S.IsIsometry T₁ (.refl L) ∧
        G.IsEquivalence F₁ (.refl L) (fun _ => .refl ℝ ℍ[ℝ]) K ∧
        G.toMetricBundle.IsIdentification F.toMetricBundle (a.restrOpen O hO) ∧
        W₀.time = W.time ∧ ∀ k, (W₀.endAt k).map = (W.endAt k).map := by
  have := locallyCompactSpace_quotient I L
  have haV : IsOpen (a ⁻¹' V) := hV.preimage (continuousOn_univ.1 (ha ▸ a.continuousOn))
  obtain ⟨K, hK, hqK, hKV⟩ := exists_compact_between (finite_range q).isCompact haV
    (range_subset_iff.2 hqV)
  obtain ⟨C, hC, hqC, hCK⟩ := exists_compact_between (finite_range q).isCompact isOpen_interior hqK
  have hTK : T₁.IsIsometry T (a.restrOpen (interior K) isOpen_interior) := fun x hx => by
    obtain ⟨e, he, h1⟩ := hT x ⟨hx.1, hKV (interior_subset hx.2)⟩
    have hs : IsOpen (proj ⁻¹' interior K : Set (Cover I L)) :=
      isOpen_interior.preimage continuous_proj
    exact ⟨_, (he.restr hs (by rw [mem_preimage, proj_lift]; exact hx.2)).congr
      fun y hy => ⟨⟨(he.proj_mem_source hy.1).1, hy.2⟩, rfl⟩, h1.restrOpen hs⟩
  obtain ⟨S, G, hS, hG, hid⟩ := exists_isEquivalence h ha hTK hK hC.isClosed hCK
  obtain ⟨W₀, hW₀, hW₀'⟩ := exists_ends hG W fun x hx => hVW x (hKV hx)
  exact ⟨K, interior C, isOpen_interior, S, G, W₀, hKV,
    (interior_subset.trans hCK).trans interior_subset, fun i => hqC (mem_range_self i), hS, hG,
      hid _ _ interior_subset, hW₀, hW₀'⟩

end Part

variable [I.Boundaryless] [T2Space M] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I R]
  [T2Space R] [J.Boundaryless] {κ κ₁ κ₂ ι₁ ι₂ η : Type*} {N : κ → SliceDatum J}
  {N₀ : ι₁ ⊕ ι₂ → SliceDatum J} {N₁ : κ₁ → SliceDatum J} {N₂ : κ₂ → SliceDatum J}
  {C : η → SliceDatum J} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {T₂ : MetricFrame I R 4}
  {F₂ : QuaternionBundle T₂} {W : F.Ends N ε}
  {W₁ : F₁.Ends (Sum.elim C N₁) (Sum.elim (fun _ => 1) ε₁)}
  {W₂ : F₂.Ends (Sum.elim C N₂) (Sum.elim (fun _ => -1) ε₂)} {a' : OpenPartialHomeomorph R M}
  {c : ∀ k, OpenPartialHomeomorph (ℝ × (C k).Slice) M} {q₁ : ι₁ → L} {q₂ : ι₂ → R} {O : Opens M}
  {O₁ : Opens L} {O₂ : Opens R} {e : ∀ i, OpenPartialHomeomorph (ℝ × (N₀ i).Slice) M}
  {r : ι₁ ⊕ ι₂ → ℝ}

/-- **Composites without some points** consist of their parts without these points, if near the
points the parts are isometric to the composite. -/
theorem IsJoin.exists_puncture_of_isIsometry [Finite ι₁] [Finite ι₂]
    (h : IsJoin F W₁ W₂ a a' c) (hq₁ : q₁.Injective) (hq₂ : q₂.Injective)
    (hF : ∀ i, F.IsConeAt (N₀ i) (Sum.elim (a ∘ q₁) (a' ∘ q₂) i) (e i) (r i))
    (hO : ∀ x, x ∈ O ↔ ∀ i, x ≠ Sum.elim (a ∘ q₁) (a' ∘ q₂) i) (hO₁ : ∀ x, x ∈ O₁ ↔ ∀ i, x ≠ q₁ i)
    (hO₂ : ∀ x, x ∈ O₂ ↔ ∀ i, x ≠ q₂ i) (hV : IsOpen V)
    (hqV : ∀ i, Sum.elim (a ∘ q₁) (a' ∘ q₂) i ∈ V) (hT₁ : T₁.IsIsometry T (a.trans (.ofSet V hV)))
    (hT₂ : T₂.IsIsometry T (a'.trans (.ofSet V hV))) (hW : ∀ x ∈ V, W.time x ≤ 0)
    (hW₁ : ∀ x, a x ∈ V → W₁.time x ≤ 0) (hW₂ : ∀ x, a' x ∈ V → W₂.time x ≤ 0) :
    ∃ (K : Set M) (K₁ : Set L) (K₂ : Set R) (j : OpenPartialHomeomorph O M)
      (j₁ : OpenPartialHomeomorph O₁ L) (j₂ : OpenPartialHomeomorph O₂ R) (T' : MetricFrame I O 4)
      (T₁' : MetricFrame I O₁ 4) (T₂' : MetricFrame I O₂ 4) (F' : QuaternionBundle T')
      (F₁' : QuaternionBundle T₁') (F₂' : QuaternionBundle T₂')
      (W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1))
      (V₁ : F₁'.Ends (Sum.elim (Sum.elim C N₁) fun i => N₀ (.inl i))
        (Sum.elim (Sum.elim (fun _ => 1) ε₁) fun _ => 1))
      (V₂ : F₂'.Ends (Sum.elim (Sum.elim C N₂) fun i => N₀ (.inr i))
        (Sum.elim (Sum.elim (fun _ => -1) ε₂) fun _ => 1)),
      (∀ y, j y = y) ∧ (∀ y, j₁ y = y) ∧ (∀ y, j₂ y = y) ∧
        K ⊆ V ∧ K₁ ⊆ a ⁻¹' V ∧ K₂ ⊆ a' ⁻¹' V ∧
        Nonempty (Puncture W' W j (Sum.elim (a ∘ q₁) (a' ∘ q₂)) K) ∧
        Nonempty (Puncture V₁ W₁ j₁ q₁ K₁) ∧ Nonempty (Puncture V₂ W₂ j₂ q₂ K₂) ∧
        (∀ i x, 0 < x.1 →
          a (j₁ ((V₁.endAt (.inr i)).map x)) = j ((W'.endAt (.inr (.inl i))).map x)) ∧
        (∀ i x, 0 < x.1 →
          a' (j₂ ((V₂.endAt (.inr i)).map x)) = j ((W'.endAt (.inr (.inr i))).map x)) ∧
        ∃ (i₁ : OpenPartialHomeomorph O₁ O) (i₂ : OpenPartialHomeomorph O₂ O)
          (c' : ∀ k, OpenPartialHomeomorph (ℝ × (C k).Slice) O),
          (∀ y, j (i₁ y) = a y) ∧ (∀ y, j (i₂ y) = a' y) ∧ (∀ k y, j (c' k (0, y)) = c k (0, y)) ∧
          ∀ {V₁' : F₁'.Ends (Sum.elim C (Sum.elim N₁ fun i => N₀ (.inl i)))
              (Sum.elim (fun _ => 1) (Sum.elim ε₁ fun _ => 1))}
            {V₂' : F₂'.Ends (Sum.elim C (Sum.elim N₂ fun i => N₀ (.inr i)))
              (Sum.elim (fun _ => -1) (Sum.elim ε₂ fun _ => 1))},
            V₁'.IsReindexed V₁ (Equiv.sumAssoc η κ₁ ι₁).symm →
              V₂'.IsReindexed V₂ (Equiv.sumAssoc η κ₂ ι₂).symm → IsJoin F' V₁' V₂' i₁ i₂ c' := by
  have has (x : L) : x ∈ a.source := h.source_left.ge (mem_univ x)
  have has' (x : R) : x ∈ a'.source := h.source_right.ge (mem_univ x)
  have hne (x : L) (y : R) : a x ≠ a' y := fun hxy =>
    disjoint_left.1 h.disjoint (a.map_source (has x)) (hxy ▸ a'.map_source (has' y))
  obtain ⟨K₁, P₁, hP₁, S₁, G₁, U₁, hK₁, hPK₁, hqP₁, hS₁, hG₁, hid₁, ht₁, hm₁⟩ :=
    exists_changed (q := q₁) h.agreesAlong_left h.source_left hV (fun i => hqV (.inl i)) hT₁ hW₁
  obtain ⟨K₂, P₂, hP₂, S₂, G₂, U₂, hK₂, hPK₂, hqP₂, hS₂, hG₂, hid₂, ht₂, hm₂⟩ :=
    exists_changed (q := q₂) h.agreesAlong_right h.source_right hV (fun i => hqV (.inr i)) hT₂ hW₂
  -- the neighbourhood of the points
  have hP : IsOpen (a '' P₁ ∪ a' '' P₂) :=
    (a.isOpen_image_of_subset_source hP₁ fun x _ => has x).union
      (a'.isOpen_image_of_subset_source hP₂ fun x _ => has' x)
  set P := a '' P₁ ∪ a' '' P₂
  have hPa {x : L} : a x ∈ P ↔ x ∈ P₁ := by
    refine ⟨?_, fun hx => .inl (mem_image_of_mem a hx)⟩
    rintro (⟨y, hy, hyx⟩ | ⟨y, -, hyx⟩)
    exacts [a.injOn (has y) (has x) hyx ▸ hy, (hne x y hyx.symm).elim]
  have hPa' {x : R} : a' x ∈ P ↔ x ∈ P₂ := by
    refine ⟨?_, fun hx => .inr (mem_image_of_mem a' hx)⟩
    rintro (⟨y, -, hyx⟩ | ⟨y, hy, hyx⟩)
    exacts [(hne y x hyx).elim, a'.injOn (has' y) (has' x) hyx ▸ hy]
  have hPV : P ⊆ V := union_subset (image_subset_iff.2 (hPK₁.trans hK₁))
    (image_subset_iff.2 (hPK₂.trans hK₂))
  have hqP (i : ι₁ ⊕ ι₂) : Sum.elim (a ∘ q₁) (a' ∘ q₂) i ∈ P := by
    cases i
    exacts [hPa.2 (hqP₁ _), hPa'.2 (hqP₂ _)]
  have hq : (Sum.elim (a ∘ q₁) (a' ∘ q₂)).Injective :=
    .sumElim (fun i l hil => hq₁ (a.injOn (has _) (has _) hil))
      (fun i l hil => hq₂ (a'.injOn (has' _) (has' _) hil)) fun i l => hne _ _
  obtain ⟨K, T₀', j, s, hKP, hj, -, hpunct⟩ := exists_forall_puncture (N := N) (ε := ε) (N₀ := N₀)
    (c := e) (r := r) T hq hO fun i => hP.mem_nhds (hqP i)
  obtain ⟨T', F', W', -, ⟨p⟩, -⟩ := hpunct W
    F.toMetricBundle.isIdentification_refl.toIsIdentification hF fun x hx => hW x (hPV hx)
  have hJ : IsJoin F U₁ U₂ a a' c :=
    { h with
      agreesAlong_left := (MetricBundle.AgreesAlong.trans ⟨hG₁.isPositive, hG₁.isCovered⟩
        h.agreesAlong_left).of_eqOn (fun x hx => ⟨mem_univ x, hx⟩) fun _ _ => rfl
      agreesAlong_right := (MetricBundle.AgreesAlong.trans ⟨hG₂.isPositive, hG₂.isCovered⟩
        h.agreesAlong_right).of_eqOn (fun x hx => ⟨mem_univ x, hx⟩) fun _ _ => rfl
      exists_neck_left := fun k => by simpa only [hm₁] using h.exists_neck_left k
      exists_neck_right := fun k => by simpa only [hm₂] using h.exists_neck_right k }
  obtain ⟨j₁, j₂, T₁', T₂', F₁', F₂', V₁, V₂, hj₁, hj₂, ⟨p₁⟩, ⟨p₂⟩, h₁, h₂, hjoin⟩ :=
    hJ.exists_puncture p Sum.inl_injective (fun _ => rfl) Sum.inr_injective (fun _ => rfl)
      range_inl_union_range_inr hO₁ hO₂ hP hKP (hKP.trans (union_subset_union
        (image_subset_iff.2 fun x _ => a.map_source (has x))
          (image_subset_iff.2 fun x _ => a'.map_source (has' x))))
      (hid₁.of_eqOnSource ⟨ext fun x => and_congr_right fun _ => hPa, fun _ _ => rfl⟩)
      (hid₂.of_eqOnSource ⟨ext fun x => and_congr_right fun _ => hPa', fun _ _ => rfl⟩)
      (fun x hx => hW x (hPV hx)) (fun x hx => ht₁ ▸ hW₁ x (hPV hx))
      fun x hx => ht₂ ▸ hW₂ x (hPV hx)
  have hjt {x : M} (hx : x ∉ range (Sum.elim (a ∘ q₁) (a' ∘ q₂))) : j (j.symm x) = x :=
    j.right_inv (p.target_eq.ge hx)
  refine ⟨K, K₁, K₂, j, j₁, j₂, T', T₁', T₂', F', F₁', F₂', W', V₁, V₂, hj, hj₁, hj₂,
    hKP.trans hPV, hK₁, hK₂, ⟨p⟩, p₁.of_isEquivalence hG₁ hS₁ (fun x hx => hPK₁ (hPa.1 (hKP hx)))
      (fun x hx => hW₁ x (hK₁ hx)) fun k x _ => by rw [hm₁],
    p₂.of_isEquivalence hG₂ hS₂ (fun x hx => hPK₂ (hPa'.1 (hKP hx)))
      (fun x hx => hW₂ x (hK₂ hx)) fun k x _ => by rw [hm₂], h₁, h₂, _, _, _, fun y => ?_,
      fun y => ?_, fun k y => ?_, hjoin⟩
  · refine (hjt ?_).trans (congrArg a (hj₁ y))
    rintro ⟨i | i, hi⟩
    · exact (hO₁ y).1 y.2 i (a.injOn (has _) (has _) ((congrArg a (hj₁ y)).symm.trans hi.symm))
    · exact hne _ _ hi.symm
  · refine (hjt ?_).trans (congrArg a' (hj₂ y))
    rintro ⟨i | i, hi⟩
    · exact hne _ _ hi
    · exact (hO₂ y).1 y.2 i (a'.injOn (has' _) (has' _) ((congrArg a' (hj₂ y)).symm.trans hi.symm))
  · refine hjt fun ⟨i, hi⟩ => h.compl_eq.ge (mem_iUnion.2 ⟨k, y, rfl⟩) ?_
    show c k (0, y) ∈ a.target ∪ a'.target
    rw [show c k (0, y) = _ from hi.symm]
    cases i
    exacts [.inl (a.map_source (has _)), .inr (a'.map_source (has' _))]

end FurtherProofs.Orbifold
