/-
A vector field that raises a barycentric coordinate.
-/
import Canon.Lemmas.EulerStructure.Vect.SingularField
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Velocity

/-!
# Fields that raise a barycentric coordinate

On a three-manifold with a `C¹` triangulation let `q` be the greatest barycentric coordinate and
`m` a continuous function that is one of the coordinates at every point.  Where `0 < m < q` the
coordinates equal to `m` can be raised and those equal to `q` lowered along the simplex that holds
the point, so in all tetrahedra around it.  This is a convex and open condition on a vector, so a
smooth vector field does it on a whole closed set.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.Raises`: the condition.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_vector_of_rates`: vectors with given rates.
* `FurtherTheorems.GeneralisedOrbifolds.exists_raising_field`: the field.
-/

open Set Filter Function AbstractSimplicialComplex DefectTQFT FieldTheoryResults.Orbifold.Dual
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every tangent vector is the value of a smooth local vector field. -/
theorem exists_local_field_apply_eq (x₀ : M) (v : TangentSpace I x₀) :
    ∃ U ∈ 𝓝 x₀, ∃ σ : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, σ x⟩ : TangentBundle I M)) U ∧ σ x₀ = v := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  refine ⟨e.baseSet, e.open_baseSet.mem_nhds hx₀, fun x => e.symm x (e ⟨x₀, v⟩).2, ?_, ?_⟩
  · exact e.contMDiffOn_section_baseSet_iff.2 ((contMDiffOn_const (c := (e ⟨x₀, v⟩).2)).congr
      fun x hx => by rw [e.apply_mk_symm hx])
  · exact e.symm_apply_apply_mk hx₀ v
end Manifold

namespace FurtherTheorems.GeneralisedOrbifolds

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
  {T : TriangulationB M}

/-- **Vectors with given rates.**  Numbers of sum zero at the vertices of the carrier of a point
are the rates of the coordinates along a vector there, in every closed tetrahedron at the point.
A function with a minimum at the point does not change along the vector. -/
theorem exists_vector_of_rates (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (x : M)
    {w : Fin T.numVertices → ℝ} (h0 : ∀ v, coordinates T x v = 0 → w v = 0)
    (hsum : ∑ v, w v = 0) :
    ∃ V : EuclideanSpace ℝ (Fin (2 + 1)),
      (∀ s : T.Simplex 3, x ∈ T.simplex s.1 →
        ∀ k, rate (cellVelocity T s ⟨x, V⟩) k = w (s.vertex k)) ∧
      ∀ h : M → ℝ, MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h x → IsLocalMin h x →
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h x V = (0 : ℝ) := by
  classical
  obtain ⟨t, ht, hst, hc⟩ := T.exists_tetrahedron_superset (EulerVect.carrier_mem_faces (T := T) x)
  let s₀ : T.Simplex 3 := ⟨t, ht, hc⟩
  have hx₀ : x ∈ T.simplex s₀.1 := EulerVect.mem_simplex_iff_carrier_subset.2 hst
  have hcar : ∀ v, v ∉ EulerVect.carrier T x → coordinates T x v = 0 ∧ w v = 0 := fun v hv => by
    have h : coordinates T x v = 0 := by
      by_contra h
      exact hv (EulerVect.mem_carrier.2 h)
    exact ⟨h, h0 v h⟩
  -- the rates at the vertices of a tetrahedron
  have hrate : ∀ s : T.Simplex 3, x ∈ T.simplex s.1 →
      rate (lastThree fun k => w (s.vertex k)) = fun k => w (s.vertex k) := fun s hs => by
    refine rate_lastThree ?_
    show ∑ k, w (s.1.orderEmbOfFin s.2.2 k) = 0
    rw [← Finset.sum_image (f := w) (fun _ _ _ _ e => (s.1.orderEmbOfFin s.2.2).injective e),
      Finset.image_orderEmbOfFin_univ, ← hsum]
    exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv =>
      (hcar v fun h => hv (EulerVect.mem_simplex_iff_carrier_subset.1 hs h)).2
  -- the segment with these rates
  set a : ℝ × ℝ × ℝ := lastThree fun k => w (s₀.vertex k)
  set z := cellCoord T s₀ x
  let S : Set ℝ := {r | z + r • a ∈ closedCell}
  have hbary : ∀ r k, bary (z + r • a) k = coordinates T x (s₀.vertex k) + r * w (s₀.vertex k) :=
    fun r k => by
    have h : bary (z + r • a) = bary z + r • rate a := by
      rw [bary, map_add, map_smul, ← add_assoc]
      rfl
    rw [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrate s₀ hx₀, bary_cellCoord hx₀]
  have hS : S ∈ 𝓝 (0 : ℝ) := by
    have h : ∀ᶠ r : ℝ in 𝓝 0, ∀ k, 0 ≤ bary (z + r • a) k := by
      refine eventually_all.2 fun k => ?_
      simp only [hbary]
      by_cases hk : coordinates T x (s₀.vertex k) = 0
      · exact Eventually.of_forall fun r => by rw [hk, h0 _ hk, mul_zero, add_zero]
      · have hpos : 0 < coordinates T x (s₀.vertex k) :=
          lt_of_le_of_ne ((EulerVect.coords_mem_stdSimplex (T := T) x).1 _) (Ne.symm hk)
        have hcont : Tendsto (fun r : ℝ => coordinates T x (s₀.vertex k) + r * w (s₀.vertex k))
            (𝓝 0) (𝓝 (coordinates T x (s₀.vertex k))) :=
          Continuous.tendsto' (by fun_prop) _ _ (by simp)
        exact (hcont.eventually_const_lt hpos).mono fun _ h => h.le
    exact h
  let γ : ℝ → M := fun r => cellPoint T s₀ (z + r • a)
  have hγ0 : γ 0 = x := by
    show cellPoint T s₀ (z + (0 : ℝ) • a) = x
    rw [zero_smul, add_zero, cellPoint_cellCoord hx₀]
  have hcoord : ∀ r ∈ S, ∀ v, coordinates T (γ r) v = coordinates T x v + r * w v :=
    fun r hr v => by
    by_cases hv : v ∈ s₀.1
    · obtain ⟨k, rfl⟩ : v ∈ Set.range s₀.vertex := by
        show v ∈ Set.range (s₀.1.orderEmbOfFin s₀.2.2)
        rw [Finset.range_orderEmbOfFin]
        exact hv
      exact (coordinates_cellPoint s₀ hr k).trans (hbary r k)
    · have h1 := (EulerVect.carrier_subset_iff.1 (EulerVect.mem_simplex_iff_carrier_subset.1
        (cellPoint_mem s₀ (z + r • a)))).2 v hv
      obtain ⟨h2, h3⟩ := hcar v fun h => hv (hst h)
      rw [h2, h3, mul_zero, add_zero]
      exact h1
  have hmem : ∀ s : T.Simplex 3, x ∈ T.simplex s.1 → MapsTo γ S (T.simplex s.1) :=
    fun s hs r hr => by
    refine EulerVect.mem_simplex_iff_carrier_subset.2 fun v hv => ?_
    refine EulerVect.mem_simplex_iff_carrier_subset.1 hs ?_
    by_contra h
    obtain ⟨h2, h3⟩ := hcar v h
    refine EulerVect.mem_carrier.1 hv ?_
    have h4 := hcoord r hr v
    rw [h2, h3, mul_zero, add_zero] at h4
    exact h4
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    (cellFrame T s₀ z).comp ((1 : ℝ →L[ℝ] ℝ).smulRight a)
  have hL : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) γ S 0 L := by
    have hline : HasFDerivWithinAt (fun r : ℝ => z + r • a) ((1 : ℝ →L[ℝ] ℝ).smulRight a) S 0 :=
      (((hasFDerivAt_id (0 : ℝ)).smul_const a).const_add z).hasFDerivWithinAt
    have hz0 : z + (0 : ℝ) • a = z := by rw [zero_smul, add_zero]
    have h2 := HasMFDerivWithinAt.comp (0 : ℝ) (hasMFDerivWithinAt_cellPoint hT s₀
      (z := z + (0 : ℝ) • a) (by rw [hz0]; exact cellCoord_mem hx₀))
      hline.hasMFDerivWithinAt fun r hr => hr
    have e : cellFrame T s₀ (z + (0 : ℝ) • a) = cellFrame T s₀ z := by rw [hz0]
    rw [e] at h2
    exact h2
  have hL1 : L 1 = cellFrame T s₀ z a := by simp [L]
  refine ⟨cellFrame T s₀ z a, fun s hs k => ?_, fun h hh hmin => ?_⟩
  · have h1 := (hasDerivWithinAt_cellCoord hT hL (hmem s hs) (hγ0.symm ▸ hs)).hasDerivAt hS
    have h2 : HasDerivAt (cellCoord T s ∘ γ) (lastThree fun k => w (s.vertex k)) 0 := by
      have h3 : HasDerivAt (fun r : ℝ => cellCoord T s x + r • lastThree fun k => w (s.vertex k))
          (lastThree fun k => w (s.vertex k)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (lastThree fun k => w (s.vertex k))).const_add (cellCoord T s x)
      refine h3.congr_of_eventuallyEq (eventually_of_mem hS fun r hr => ?_)
      simp only [comp_apply, cellCoord, hcoord r hr, ← map_smul, ← map_add]
      rfl
    have h4 := h1.unique h2
    rw [hL1] at h4
    have h5 : cellVelocity T s ⟨x, cellFrame T s₀ z a⟩ = lastThree fun k => w (s.vertex k) :=
      (congrArg (fun y => cellVelocity T s ⟨y, cellFrame T s₀ z a⟩) hγ0.symm).trans h4
    rw [h5, hrate s hs]
  · have hh' : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h (γ 0) := hγ0.symm ▸ hh
    let A : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ := mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h (γ 0)
    have h1 : HasFDerivAt (h ∘ γ) (A.comp L) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hh'.hasMFDerivAt.comp (0 : ℝ) (hL.hasMFDerivAt hS))
    have h1 : HasDerivAt (h ∘ γ) (A (L 1)) 0 := h1.hasDerivAt
    have h2 : IsLocalMin (h ∘ γ) 0 := by
      have hc : Tendsto γ (𝓝 0) (𝓝 x) := hγ0 ▸ (hL.hasMFDerivAt hS).continuousAt
      have h3 := hc.eventually hmin
      filter_upwards [h3] with r hr
      rwa [comp_apply, comp_apply, hγ0]
    rw [hL1] at h1
    exact (congrArg (fun y => (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h y :
      EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ) (cellFrame T s₀ z a)) hγ0.symm).trans
        (h2.hasDerivAt_eq_zero h1)

/-- Along the vector `p` the coordinates equal to `m` grow faster than at the rate `1` and those
equal to `q` fall, in every closed tetrahedron at the point. -/
def Raises (T : TriangulationB M) (m q : M → ℝ) (p : TangentBundle (𝓡∂ (2 + 1)) M) : Prop :=
  ∀ s : T.Simplex 3, p.1 ∈ T.simplex s.1 → ∀ k,
    (coordinates T p.1 (s.vertex k) = m p.1 → 1 < rate (cellVelocity T s p) k) ∧
      (coordinates T p.1 (s.vertex k) = q p.1 → rate (cellVelocity T s p) k < 0)

variable {m q : M → ℝ}

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- The condition is convex. -/
theorem convex_raises (x : M) :
    Convex ℝ {v : EuclideanSpace ℝ (Fin (2 + 1)) | Raises T m q ⟨x, v⟩} := by
  intro v hv w hw a b ha hb hab s hs k
  have h : rate (cellVelocity T s ⟨x, a • v + b • w⟩) k =
      a * rate (cellVelocity T s ⟨x, v⟩) k + b * rate (cellVelocity T s ⟨x, w⟩) k := by
    rw [cellVelocity_add, cellVelocity_smul, cellVelocity_smul, map_add, map_smul, map_smul]
    rfl
  refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> rw [h]
  · have h1 := (hv s hs k).1 h'
    have h2 := (hw s hs k).1 h'
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      rw [hab]
      linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 ha, mul_le_mul_of_nonneg_left h2.le hb]
  · have h1 := (hv s hs k).2 h'
    have h2 := (hw s hs k).2 h'
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      rw [hab]
      linarith
    · nlinarith [mul_neg_of_pos_of_neg ha h1, mul_nonpos_of_nonneg_of_nonpos hb h2.le]

omit [T2Space M] [CompactSpace M] in
/-- The condition is open. -/
theorem eventually_raises (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (hm : Continuous m)
    (hq : Continuous q) {p₀ : TangentBundle (𝓡∂ (2 + 1)) M} (h : Raises T m q p₀) :
    ∀ᶠ p in 𝓝 p₀, Raises T m q p := by
  have hπ : Continuous (Bundle.TotalSpace.proj : TangentBundle (𝓡∂ (2 + 1)) M → M) :=
    FiberBundle.continuous_proj _ _
  have hc : ∀ v, Continuous fun p : TangentBundle (𝓡∂ (2 + 1)) M => coordinates T p.1 v :=
    fun v => (continuous_apply v).comp ((EulerVect.continuous_coords (T := T)).comp hπ)
  refine eventually_all.2 fun s => ?_
  by_cases hs : p₀.1 ∈ T.simplex s.1
  · have hcont := continuousOn_cellVelocity hT s p₀ hs
    have hk : ∀ k, Tendsto (fun p => rate (cellVelocity T s p) k)
        (𝓝[{p | p.1 ∈ T.simplex s.1}] p₀) (𝓝 (rate (cellVelocity T s p₀) k)) := fun k =>
      (((continuous_apply k).comp rate.continuous).tendsto _).comp hcont
    have h1 : ∀ k, ∀ᶠ p in 𝓝 p₀, p.1 ∈ T.simplex s.1 →
        coordinates T p.1 (s.vertex k) = m p.1 → 1 < rate (cellVelocity T s p) k := fun k => by
      by_cases he : coordinates T p₀.1 (s.vertex k) = m p₀.1
      · have := eventually_nhdsWithin_iff.1 ((hk k).eventually_const_lt ((h s hs k).1 he))
        exact this.mono fun p hp hps _ => hp hps
      · exact eventually_of_mem ((isOpen_ne_fun (hc (s.vertex k)) (hm.comp hπ)).mem_nhds he)
          fun p hp _ h' => absurd h' hp
    have h2 : ∀ k, ∀ᶠ p in 𝓝 p₀, p.1 ∈ T.simplex s.1 →
        coordinates T p.1 (s.vertex k) = q p.1 → rate (cellVelocity T s p) k < 0 := fun k => by
      by_cases he : coordinates T p₀.1 (s.vertex k) = q p₀.1
      · have := eventually_nhdsWithin_iff.1 ((hk k).eventually_lt_const ((h s hs k).2 he))
        exact this.mono fun p hp hps _ => hp hps
      · exact eventually_of_mem ((isOpen_ne_fun (hc (s.vertex k)) (hq.comp hπ)).mem_nhds he)
          fun p hp _ h' => absurd h' hp
    filter_upwards [eventually_all.2 h1, eventually_all.2 h2] with p hp1 hp2 hps k
    exact ⟨hp1 k hps, hp2 k hps⟩
  · exact eventually_of_mem
      (((EulerVect.isClosed_simplex s.1).isOpen_compl.preimage hπ).mem_nhds hs)
      fun p hp hps => absurd hps hp

/-- Between `0` and `q` the coordinates equal to `m` can be raised. -/
theorem exists_raises (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {x : M} (h0 : 0 < m x) (hlt : m x < q x)
    (hm : ∃ v, coordinates T x v = m x) (hq : ∃ v, coordinates T x v = q x) :
    ∃ V : EuclideanSpace ℝ (Fin (2 + 1)), Raises T m q ⟨x, V⟩ ∧
      ∀ h : M → ℝ, MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h x → IsLocalMin h x →
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h x V = (0 : ℝ) := by
  classical
  let J := Finset.univ.filter fun v => coordinates T x v = m x
  let I := Finset.univ.filter fun v => coordinates T x v = q x
  have hJ : (1 : ℝ) ≤ J.card := by
    obtain ⟨v, hv⟩ := hm
    exact_mod_cast Finset.card_pos.2 ⟨v, by simp [J, hv]⟩
  have hI : (1 : ℝ) ≤ I.card := by
    obtain ⟨v, hv⟩ := hq
    exact_mod_cast Finset.card_pos.2 ⟨v, by simp [I, hv]⟩
  let w : Fin T.numVertices → ℝ := fun v =>
    (if v ∈ J then 2 * (I.card : ℝ) else 0) + if v ∈ I then -(2 * (J.card : ℝ)) else 0
  have hdis : ∀ v ∈ J, v ∉ I := fun v hv hv' => by
    simp only [J, I, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    exact hlt.ne (hv.symm.trans hv')
  obtain ⟨V, hV, hh⟩ := exists_vector_of_rates hT x (w := w) (fun v hv => by
    have h1 : v ∉ J := by
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, hv]
      exact h0.ne
    have h2 : v ∉ I := by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, hv]
      exact (h0.trans hlt).ne
    simp [w, h1, h2]) (by
    simp only [w, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    ring)
  refine ⟨V, fun s hs k => ⟨fun h => ?_, fun h => ?_⟩, hh⟩ <;> rw [hV s hs k]
  · have h1 : s.vertex k ∈ J := by simpa [J] using h
    simp only [w, if_pos h1, if_neg (hdis _ h1)]
    linarith
  · have h1 : s.vertex k ∈ I := by simpa [I] using h
    simp only [w, if_pos h1, if_neg fun h' => hdis _ h' h1]
    linarith

/-- The derivative of the function `h` along a vector. -/
def along (h : M → ℝ) (p : TangentBundle (𝓡∂ (2 + 1)) M) : ℝ :=
  mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h p.1 p.2

omit [T2Space M] [CompactSpace M] in
/-- It is continuous. -/
theorem continuous_along {h : M → ℝ} (hh : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ h) :
    Continuous (along h) := by
  have : IsManifold (𝓡∂ (2 + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.snd.comp
    (hh.continuous_tangentMap (by simp))

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- It is linear in the vector. -/
theorem along_add_smul (h : M → ℝ) (x : M) (v w : EuclideanSpace ℝ (Fin (2 + 1))) (a b : ℝ) :
    along h ⟨x, a • v + b • w⟩ = a * along h ⟨x, v⟩ + b * along h ⟨x, w⟩ := by
  let A : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ := mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h x
  show A (a • v + b • w) = a * A v + b * A w
  rw [map_add, map_smul, map_smul]
  rfl

/-- **A field that raises `m`.**  On a closed set of points between `0` and `q` a smooth vector
field raises the coordinates equal to `m`; near the boundary, the zeros of `h`, it points
inwards. -/
theorem exists_raising_field (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (hm : Continuous m)
    (hq : Continuous q) (hmv : ∀ x, ∃ v, coordinates T x v = m x)
    (hqv : ∀ x, ∃ v, coordinates T x v = q x) {Z : Set M} (hZ : IsClosed Z)
    (hpos : ∀ x ∈ Z, 0 < m x ∧ m x < q x) {h : M → ℝ}
    (hh : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ h) (h0 : ∀ x, 0 ≤ h x)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h x ≠ 0) :
    ∃ η > (0 : ℝ), ∃ v : (x : M) → TangentSpace (𝓡∂ (2 + 1)) x,
      ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)).tangent ∞
        (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ (2 + 1)) M)) ∧
      (∀ x ∈ Z, Raises T m q ⟨x, v x⟩) ∧ ∀ x, h x ≤ η → 0 < along h ⟨x, v x⟩ := by
  classical
  have hdiff : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h x := fun x =>
    (hh x).mdifferentiableAt (by simp)
  -- a field near a point from a vector there
  have hfield : ∀ x₀ (V : TangentSpace (𝓡∂ (2 + 1)) x₀), (x₀ ∈ Z → Raises T m q ⟨x₀, V⟩) →
      ∃ U ∈ 𝓝 x₀, ∃ σ : (x : M) → TangentSpace (𝓡∂ (2 + 1)) x,
        ContMDiffOn (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)).tangent ∞
          (fun x => (⟨x, σ x⟩ : TangentBundle (𝓡∂ (2 + 1)) M)) U ∧
        (∀ y ∈ U, y ∈ Z → Raises T m q ⟨y, σ y⟩) ∧
          (0 < along h ⟨x₀, V⟩ → ∀ y ∈ U, 0 < along h ⟨y, σ y⟩) := fun x₀ V hV => by
    obtain ⟨U, hU, σ, hσ, rfl⟩ := Manifold.exists_local_field_apply_eq x₀ V
    have hc : ContinuousAt (fun x => (⟨x, σ x⟩ : TangentBundle (𝓡∂ (2 + 1)) M)) x₀ :=
      (hσ.contMDiffAt hU).continuousAt
    have h1 : ∀ᶠ y in 𝓝 x₀, y ∈ Z → Raises T m q ⟨y, σ y⟩ := by
      by_cases hxZ : x₀ ∈ Z
      · exact (hc.eventually (eventually_raises hT hm hq (hV hxZ))).mono fun y hy _ => hy
      · exact eventually_of_mem (hZ.isOpen_compl.mem_nhds hxZ) fun y hy h => absurd h hy
    have h2 : ∀ᶠ y in 𝓝 x₀, 0 < along h ⟨x₀, σ x₀⟩ → 0 < along h ⟨y, σ y⟩ := by
      by_cases h0 : 0 < along h ⟨x₀, σ x₀⟩
      · exact ((((continuous_along hh).tendsto _).comp hc).eventually_const_lt h0).mono
          fun y hy _ => hy
      · exact Eventually.of_forall fun y h => absurd h h0
    refine ⟨U ∩ {y | (y ∈ Z → Raises T m q ⟨y, σ y⟩) ∧
      (0 < along h ⟨x₀, σ x₀⟩ → 0 < along h ⟨y, σ y⟩)}, inter_mem hU (h1.and h2), σ,
      hσ.mono inter_subset_left, fun y hy => hy.2.1, fun h y hy => hy.2.2 h⟩
  -- near a boundary point
  have hbd : ∀ x₀, h x₀ = 0 → ∃ V : TangentSpace (𝓡∂ (2 + 1)) x₀,
      (x₀ ∈ Z → Raises T m q ⟨x₀, V⟩) ∧ 0 < along h ⟨x₀, V⟩ := fun x₀ hx₀ => by
    obtain ⟨N, hN⟩ : ∃ N : EuclideanSpace ℝ (Fin (2 + 1)), 0 < along h ⟨x₀, N⟩ := by
      by_contra! hcon
      let A : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ := mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h x₀
      have hA : ∀ N, A N ≤ 0 := hcon
      have hA0 : A = 0 := ContinuousLinearMap.ext fun N => le_antisymm (hA N) (by
        have h1 := hA (-N)
        rw [map_neg] at h1
        exact neg_nonpos.1 h1)
      exact hreg x₀ hx₀ hA0
    by_cases hxZ : x₀ ∈ Z
    · obtain ⟨V, hV, hVh⟩ := exists_raises hT (hpos x₀ hxZ).1 (hpos x₀ hxZ).2 (hmv x₀) (hqv x₀)
      have hV0 : along h ⟨x₀, V⟩ = 0 :=
        hVh h (hdiff x₀) (Eventually.of_forall fun y => hx₀ ▸ h0 y)
      have hc : Tendsto (fun κ : ℝ => (⟨x₀, V + κ • N⟩ : TangentBundle (𝓡∂ (2 + 1)) M)) (𝓝 0)
          (𝓝 ⟨x₀, V⟩) :=
        ((FiberBundle.continuous_totalSpaceMk (EuclideanSpace ℝ (Fin (2 + 1)))
          (TangentSpace (𝓡∂ (2 + 1))) x₀).tendsto V).comp
            (Continuous.tendsto' (continuous_const.add (continuous_id.smul continuous_const)) _ _
              (by simp) :
              Tendsto (fun κ : ℝ => V + κ • N) (𝓝 0) (𝓝 V))
      have hev := hc.eventually (eventually_raises hT hm hq hV)
      obtain ⟨κ, hκ, hκ0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
      refine ⟨V + κ • N, fun _ => hκ, ?_⟩
      have h2 := along_add_smul h x₀ V N 1 κ
      rw [one_smul, hV0, mul_zero, zero_add] at h2
      rw [h2]
      exact mul_pos hκ0 hN
    · exact ⟨N, fun h => absurd h hxZ, hN⟩
  choose! V₀ hV₀ hV₀h using hbd
  choose! U hU σ hσ hσZ hσh using fun x₀ (hx₀ : h x₀ = 0) => hfield x₀ (V₀ x₀) (hV₀ x₀ hx₀)
  let G : Set M := ⋃ x₀ ∈ {x | h x = 0}, interior (U x₀)
  have hG : IsOpen G := isOpen_biUnion fun _ _ => isOpen_interior
  have hpG : ∀ x ∈ Gᶜ, 0 < h x := fun x hx => lt_of_le_of_ne (h0 x) fun h' =>
    hx (mem_biUnion (x := x) h'.symm (mem_interior_iff_mem_nhds.2 (hU x h'.symm)))
  obtain ⟨η, hη, hηG⟩ : ∃ η > (0 : ℝ), ∀ x ∈ Gᶜ, η < h x := by
    rcases Gᶜ.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => by simp [he] at hx⟩
    · obtain ⟨x₁, hx₁, hmin⟩ := hG.isClosed_compl.isCompact.exists_isMinOn hne
        hh.continuous.continuousOn
      exact ⟨h x₁ / 2, half_pos (hpG x₁ hx₁), fun x hx =>
        (half_lt_self (hpG x₁ hx₁)).trans_le (hmin hx)⟩
  let t : (x : M) → Set (TangentSpace (𝓡∂ (2 + 1)) x) := fun x =>
    {V | (x ∈ Z → Raises T m q ⟨x, V⟩) ∧ (h x ≤ η → 0 < along h ⟨x, V⟩)}
  have ht : ∀ x, Convex ℝ (t x) := fun x v hv w hw a b ha hb hab =>
    ⟨fun hx => convex_raises x (hv.1 hx) (hw.1 hx) ha hb hab, fun hx => by
      refine lt_of_lt_of_eq ?_ (along_add_smul h x v w a b).symm
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab
        rw [hab, zero_mul, zero_add, one_mul]
        exact hw.2 hx
      · exact add_pos_of_pos_of_nonneg (mul_pos ha (hv.2 hx)) (mul_nonneg hb (hw.2 hx).le)⟩
  obtain ⟨v, hv⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡∂ (2 + 1))
    (TangentSpace (𝓡∂ (2 + 1))) (n := ⊤) t ht fun x₀ => by
      by_cases hx₀ : x₀ ∈ G
      · obtain ⟨x₁, hx₁, hmem⟩ := mem_iUnion₂.1 hx₀
        exact ⟨U x₁, mem_interior_iff_mem_nhds.1 hmem, σ x₁, hσ x₁ hx₁, fun y hy =>
          ⟨hσZ x₁ hx₁ y hy, fun _ => hσh x₁ hx₁ (hV₀h x₁ hx₁) y hy⟩⟩
      · obtain ⟨V, hV⟩ : ∃ V : TangentSpace (𝓡∂ (2 + 1)) x₀, x₀ ∈ Z → Raises T m q ⟨x₀, V⟩ := by
          by_cases hxZ : x₀ ∈ Z
          · obtain ⟨V, hV, -⟩ :=
              exists_raises hT (hpos x₀ hxZ).1 (hpos x₀ hxZ).2 (hmv x₀) (hqv x₀)
            exact ⟨V, fun _ => hV⟩
          · exact ⟨0, fun h => absurd h hxZ⟩
        obtain ⟨O, hO, τ, hτ, hτZ, -⟩ := hfield x₀ V hV
        exact ⟨O ∩ {y | η < h y}, inter_mem hO ((isOpen_lt continuous_const
          hh.continuous).mem_nhds (hηG x₀ hx₀)), τ, hτ.mono inter_subset_left, fun y hy =>
            ⟨hτZ y hy.1, fun h' => absurd hy.2 (not_lt.2 h')⟩⟩
  exact ⟨η, hη, fun x => v x, v.contMDiff, fun x => (hv x).1, fun x => (hv x).2⟩

end FurtherTheorems.GeneralisedOrbifolds

end
