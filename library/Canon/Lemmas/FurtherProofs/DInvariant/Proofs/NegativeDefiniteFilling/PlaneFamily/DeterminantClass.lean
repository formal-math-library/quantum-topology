import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.PlaneFamily.Basic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.OpenCochains.Gysin
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.BundlePullback

/-!
# The class of the determinant

For a family of complex planes there is a class of pairs of vectors relative to the independent
pairs which on every fibre is the pull-back of the class of the origin by the determinant, and the
pull-backs of all such classes by the zero section agree: this common pull-back is the first
Chern class of the family.  It is natural for maps of bases covered by injective linear maps of
the planes.

Existence pulls back the Thom class of the determinant line.  For uniqueness, over the non-zero
vectors `(x, a)` the determinant line lifts to pairs by `M ↦ (a, ι(a) M / |a|²)`, so a class which
is zero on all fibres pulls back to zero over the non-zero vectors, and the projection from them
is injective on the second cohomology by the Gysin sequence.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.PlaneFamily.exists_isDeterminantClass`.
* `FurtherProofs.DInvariant.FloerAnalysis.PlaneFamily.map_zeroPairs_eq`.
* `FurtherProofs.DInvariant.FloerAnalysis.PlaneFamily.chernClass`,
  `FurtherProofs.DInvariant.FloerAnalysis.PlaneFamily.chernClass_eq`,
  `FurtherProofs.DInvariant.FloerAnalysis.PlaneFamily.chernClass_eq_map_of_mapsTo`,
  `FurtherProofs.DInvariant.FloerAnalysis.PlaneFamily.chernClass_comap`. -/

open Set TopologicalSpace AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology
  OpenCochains FurtherProofs.DInvariant.OpenCochains

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open FurtherProofs.DInvariant

/-- The determinant of two vectors of `ℂ²`. -/
def coordDet : C((ℂ × ℂ) × (ℂ × ℂ), ℂ) :=
  ⟨fun p => p.1.1 * p.2.2 - p.1.2 * p.2.1, by fun_prop⟩

/-- The independent pairs of vectors of `ℂ²`. -/
def coordIndependent : Set ((ℂ × ℂ) × (ℂ × ℂ)) := coordDet ⁻¹' {0}ᶜ

/-- The determinant respects independence of vectors of `ℂ²`. -/
theorem mapsTo_coordDet : MapsTo coordDet coordIndependent ({0}ᶜ : Set ℂ) := fun _ h => h

/-- A vector contracted with a Plücker vector, over the square of its length: the vector orthogonal
to it which with it has that Plücker vector. -/
def contract {N : ℕ} (a : Fin N → ℂ) (M : Fin N → Fin N → ℂ) : Fin N → ℂ :=
  fun k => (∑ i, starRingEnd ℂ (a i) * M i k) / ∑ i, starRingEnd ℂ (a i) * a i

/-- The square of the length of a non-zero vector is not zero. -/
theorem sum_conj_mul_self_ne_zero {N : ℕ} {a : Fin N → ℂ} (ha : a ≠ 0) :
    ∑ i, starRingEnd ℂ (a i) * a i ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  have h : (∑ i, starRingEnd ℂ (a i) * a i) = ((∑ i, Complex.normSq (a i) : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.normSq_eq_conj_mul_self]
  rw [h, ne_eq, Complex.ofReal_eq_zero]
  exact (Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.2 hi⟩).ne'

/-- The contraction of the Plücker vector of `a` and `v` is `v` less its component along `a`. -/
theorem contract_plucker {N : ℕ} {a : Fin N → ℂ} (ha : a ≠ 0) (v : Fin N → ℂ) :
    contract a (plucker a v) = v -
      ((∑ i, starRingEnd ℂ (a i) * v i) / ∑ i, starRingEnd ℂ (a i) * a i) • a := by
  funext k
  have h := sum_conj_mul_self_ne_zero ha
  simp only [contract, plucker, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]
  have e1 : ∑ i, starRingEnd ℂ (a i) * (a i * v k) = (∑ i, starRingEnd ℂ (a i) * a i) * v k := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have e2 : ∑ i, starRingEnd ℂ (a i) * (a k * v i) = (∑ i, starRingEnd ℂ (a i) * v i) * a k := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, sub_div, mul_div_cancel_left₀ _ h, div_mul_eq_mul_div]

/-- Contraction is linear in the Plücker vector. -/
theorem contract_smul {N : ℕ} (a : Fin N → ℂ) (z : ℂ) (M : Fin N → Fin N → ℂ) :
    contract a (z • M) = z • contract a M := by
  funext k
  simp only [contract, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, Finset.mul_sum]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)

namespace PlaneFamily

variable {R : Type} [CommRing R] {B B' : Type} [TopologicalSpace B] [TopologicalSpace B'] {N : ℕ}
  (T : PlaneFamily B N)

variable {T} in
/-- The pairs of vectors at a point in the coordinates of a frame. -/
def Frame.pairs (F : T.Frame) (x : F.dom) : C((ℂ × ℂ) × (ℂ × ℂ), T.Pairs) :=
  ⟨fun p => ⟨((x : B), p.1.1 • F.fst x + p.1.2 • F.snd x, p.2.1 • F.fst x + p.2.2 • F.snd x),
    F.mem_plane x p.1, F.mem_plane x p.2⟩, by fun_prop⟩

variable {T} in
/-- Coordinates respect independence. -/
theorem Frame.mapsTo_pairs (F : T.Frame) (x : F.dom) :
    MapsTo (F.pairs x) coordIndependent T.independent := fun p hp h => by
  change plucker _ _ = 0 at h
  rw [Frame.pairs, ContinuousMap.coe_mk, plucker_comb, smul_eq_zero] at h
  rcases h with h | h
  · exact hp h
  · exact F.entry_ne x (congrFun (congrFun h _) _)

/-- A class of the pairs relative to the independent pairs is a *determinant class* when on every
fibre it is the pull-back of the class of the origin by the determinant. -/
def IsDeterminantClass (τ : relativeCohomology R T.Pairs R T.independent 2) : Prop :=
  ∀ (F : T.Frame) (x : F.dom),
    relativeCohomology.map R R 2 (F.pairs x) (F.mapsTo_pairs x) τ =
      relativeCohomology.map R R 2 coordDet mapsTo_coordDet (complexClass R)

variable {T} in
/-- The line at a point in the coordinate of a frame. -/
def Frame.lineFibre (F : T.Frame) (x : F.dom) : C(ℂ, T.Line) :=
  ⟨fun z => (F.lineChart (x, z)).1,
    continuous_subtype_val.comp (F.lineChart.continuous.comp (continuous_const.prodMk continuous_id))⟩

variable {T} in
/-- The coordinate of the line respects non-zero vectors. -/
theorem Frame.mapsTo_lineFibre (F : T.Frame) (x : F.dom) :
    MapsTo (F.lineFibre x) ({0}ᶜ : Set ℂ) T.lineNeZero := fun _ hz h => by
  rcases smul_eq_zero.1 h with h | h
  · exact hz h
  · exact F.entry_ne x (congrFun (congrFun h _) _)

variable {T} in
/-- The Thom class of the determinant line is the class of the origin in every frame. -/
theorem Frame.map_lineFibre_thomClass [SecondCountableTopology B] (F : T.Frame) (x : F.dom) :
    relativeCohomology.map R R 2 (F.lineFibre x) (F.mapsTo_lineFibre x)
      (T.lineAtlas.thomClass R) = complexClass R := by
  obtain ⟨n, hn⟩ := mem_iUnion.1
    (show (x : B) ∈ ⋃ n, (T.frames n).dom by rw [T.iUnion_frames]; trivial)
  obtain ⟨g, hg⟩ := (T.frames n).exists_eq_smul ⟨x, hn⟩
    ⟨_, by simpa using F.mem_plane x (1, 0), _, by simpa using F.mem_plane x (0, 1), rfl⟩
  have hg0 : g ≠ 0 := fun h => F.entry_ne x (by simp only at hg; simp [hg, h])
  have e : F.lineFibre x = (T.lineAtlas.fibre n ⟨x, hn⟩).comp (scalarMap g) := by
    refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext rfl ?_)
    change z • plucker (F.fst x) (F.snd x) =
      (g * z) • plucker ((T.frames n).fst x) ((T.frames n).snd x)
    simp only at hg
    rw [hg, smul_smul, mul_comm]
  have hm : MapsTo ((T.lineAtlas.fibre n ⟨x, hn⟩).comp (scalarMap g)) ({0}ᶜ : Set ℂ) T.lineNeZero :=
    (T.lineAtlas.mapsTo_fibre n ⟨x, hn⟩).comp (mapsTo_scalarMap hg0)
  refine (LinearMap.congr_fun (relativeCohomology.map_congr R R 2 (F.mapsTo_lineFibre x) hm e)
    (T.lineAtlas.thomClass R)).trans ?_
  refine (relativeCohomology.map_map R R 2 _ _ (T.lineAtlas.mapsTo_fibre n ⟨x, hn⟩)
    (mapsTo_scalarMap hg0) (T.lineAtlas.thomClass R) hm).symm.trans ?_
  exact (congrArg _ (T.lineAtlas.map_fibre_thomClass n ⟨x, hn⟩)).trans
    (map_mul_complexClass R hg0)

/-- **Determinant classes exist.** -/
theorem exists_isDeterminantClass [SecondCountableTopology B] :
    ∃ τ : relativeCohomology R T.Pairs R T.independent 2, T.IsDeterminantClass τ := by
  refine ⟨relativeCohomology.map R R 2 T.det T.mapsTo_det (T.lineAtlas.thomClass R), fun F x => ?_⟩
  have hc : MapsTo coordDet coordIndependent ({0}ᶜ : Set ℂ) := mapsTo_preimage _ _
  have h : MapsTo ((F.lineFibre x).comp coordDet) coordIndependent T.lineNeZero :=
    (F.mapsTo_lineFibre x).comp hc
  have h1 : MapsTo (T.det.comp (F.pairs x)) coordIndependent T.lineNeZero :=
    T.mapsTo_det.comp (F.mapsTo_pairs x)
  have e : T.det.comp (F.pairs x) = (F.lineFibre x).comp coordDet :=
    ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl
      (plucker_comb (F.fst (x : B)) (F.snd (x : B)) p.1.1 p.1.2 p.2.1 p.2.2))
  refine (relativeCohomology.map_map R R 2 T.det (F.pairs x) T.mapsTo_det (F.mapsTo_pairs x)
    (T.lineAtlas.thomClass R) h1).trans ?_
  refine (LinearMap.congr_fun (relativeCohomology.map_congr R R 2 h1 h e)
    (T.lineAtlas.thomClass R)).trans ?_
  refine (relativeCohomology.map_map R R 2 (F.lineFibre x) coordDet (F.mapsTo_lineFibre x) hc
    (T.lineAtlas.thomClass R) h).symm.trans ?_
  exact congrArg _ (F.map_lineFibre_thomClass x)

/-- The zero vector lies in every plane. -/
theorem zero_mem_plane (b : B) : (0 : Fin N → ℂ) ∈ T.plane b := by
  obtain ⟨F, hF⟩ := T.exists_mem_frame b
  simpa using F.mem_plane ⟨b, hF⟩ 0

/-- The pairs of two zero vectors. -/
def zeroPairs : C(B, T.Pairs) :=
  ⟨fun b => ⟨(b, 0, 0), T.zero_mem_plane b, T.zero_mem_plane b⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

/-- The zero vector. -/
def zeroVector : C(B, T.Vectors) :=
  ⟨fun b => ⟨(b, 0), T.zero_mem_plane b⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩

/-- Multiples of vectors of a plane lie in it. -/
theorem smul_mem_plane {b : B} {v : Fin N → ℂ} (hv : v ∈ T.plane b) (a : ℂ) :
    a • v ∈ T.plane b := by
  obtain ⟨F, hF⟩ := T.exists_mem_frame b
  rw [F.plane_eq b hF] at hv ⊢
  obtain ⟨z, rfl⟩ := hv
  exact ⟨a • z, by simp [smul_smul, smul_add]⟩

/-- Differences of vectors of a plane lie in it. -/
theorem sub_mem_plane {b : B} {u v : Fin N → ℂ} (hu : u ∈ T.plane b) (hv : v ∈ T.plane b) :
    u - v ∈ T.plane b := by
  obtain ⟨F, hF⟩ := T.exists_mem_frame b
  rw [F.plane_eq b hF] at hu hv ⊢
  obtain ⟨z, rfl⟩ := hu
  obtain ⟨w, rfl⟩ := hv
  exact ⟨z - w, by simp [sub_smul]; abel⟩

/-- The projection from the non-zero vectors. -/
def neZeroProj : C(T.vectorsNeZero, B) :=
  T.vectorsProj.comp ((ContinuousMap.id T.Vectors).restrict T.vectorsNeZero)

/-- The projection from the non-zero vectors is injective on the second cohomology. -/
theorem injective_map_neZeroProj [SecondCountableTopology B] :
    Function.Injective (singularCohomologyB.map R R 2 T.neZeroProj) := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (T.quadAtlas.thomClass R)
  have hT := hasThomIso_of_quadHom (q := T.vectorsProj)
    fun n => T.quadAtlas.isExactAt_cone_quadHom η hη n
  have hzq : (T.zeroVector.comp T.vectorsProj).Homotopic (ContinuousMap.id T.Vectors) := by
    refine ⟨⟨⟨fun p => ⟨(p.2.1.1, ((p.1 : ℝ) : ℂ) • p.2.1.2), T.smul_mem_plane p.2.2 _⟩,
      by fun_prop⟩, fun p => ?_, fun p => ?_⟩⟩
    · refine Subtype.ext (Prod.ext rfl ?_)
      show (((0 : unitInterval) : ℝ) : ℂ) • p.1.2 = 0
      simp
    · refine Subtype.ext (Prod.ext rfl ?_)
      show (((1 : unitInterval) : ℝ) : ℂ) • p.1.2 = p.1.2
      simp
  exact HasThomIso.injective_pullToComplement (z := T.zeroVector) rfl hT (n := 2) (by norm_num)

/-- The lift of the determinant line to pairs over the non-zero vectors. -/
def lift : C((T.comap T.neZeroProj).Line, T.Pairs) :=
  ⟨fun p => ⟨(p.1.1.1.1.1, p.1.1.1.1.2, contract p.1.1.1.1.2 p.1.2), p.1.1.1.2, by
      obtain ⟨⟨y, M⟩, u, hu, v, hv, hM⟩ := p
      change M = plucker u v at hM
      change u ∈ T.plane y.1.1.1 at hu
      change v ∈ T.plane y.1.1.1 at hv
      change contract y.1.1.2 M ∈ T.plane y.1.1.1
      obtain ⟨F, hF⟩ := T.exists_mem_frame y.1.1.1
      have hy := y.1.2
      rw [F.plane_eq _ hF] at hu hv hy
      obtain ⟨c, rfl⟩ := hu
      obtain ⟨d, rfl⟩ := hv
      obtain ⟨e, he⟩ := hy
      simp only at he hM
      rw [hM, plucker_comb, contract_smul]
      refine T.smul_mem_plane ?_ _
      by_cases h1 : e.1 = 0
      · have h2 : e.2 ≠ 0 := fun h2 => y.2 (by rw [← he, h1, h2]; simp)
        have h : plucker (F.fst y.1.1.1) (F.snd y.1.1.1) =
            plucker y.1.1.2 ((-1 / e.2) • F.fst y.1.1.1 + (0 : ℂ) • F.snd y.1.1.1) := by
          rw [← he, h1, plucker_comb]
          field_simp
          simp
        rw [h, contract_plucker y.2]
        exact T.sub_mem_plane (F.mem_plane ⟨_, hF⟩ (_, _)) (T.smul_mem_plane y.1.2 _)
      · have h : plucker (F.fst y.1.1.1) (F.snd y.1.1.1) =
            plucker y.1.1.2 ((0 : ℂ) • F.fst y.1.1.1 + (1 / e.1) • F.snd y.1.1.1) := by
          rw [← he, plucker_comb]
          field_simp
          simp
        rw [h, contract_plucker y.2]
        exact T.sub_mem_plane (F.mem_plane ⟨_, hF⟩ (_, _)) (T.smul_mem_plane y.1.2 _)⟩,
    by
      refine ((continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val)))).prodMk ?_).subtype_mk _
      have ha : Continuous fun p : (T.comap T.neZeroProj).Line => p.1.1.1.1.2 :=
        continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_subtype_val)))
      have hM : Continuous fun p : (T.comap T.neZeroProj).Line => p.1.2 :=
        continuous_snd.comp continuous_subtype_val
      refine ha.prodMk (continuous_pi fun k => ?_)
      have := fun i => (continuous_apply i).comp ha
      have := fun i => (continuous_apply k).comp ((continuous_apply i).comp hM)
      exact Continuous.div₀ (by fun_prop) (by fun_prop) fun p => sum_conj_mul_self_ne_zero p.1.1.2⟩

/-- The lift recovers the Plücker vector. -/
theorem plucker_lift (p : (T.comap T.neZeroProj).Line) :
    plucker (T.lift p).1.2.1 (T.lift p).1.2.2 = p.1.2 := by
  obtain ⟨⟨y, M⟩, u, hu, v, hv, hM⟩ := p
  change M = plucker u v at hM
  change u ∈ T.plane y.1.1.1 at hu
  change v ∈ T.plane y.1.1.1 at hv
  change plucker y.1.1.2 (contract y.1.1.2 M) = M
  obtain ⟨F, hF⟩ := T.exists_mem_frame y.1.1.1
  have hy := y.1.2
  rw [F.plane_eq _ hF] at hu hv hy
  obtain ⟨c, rfl⟩ := hu
  obtain ⟨d, rfl⟩ := hv
  obtain ⟨e, he⟩ := hy
  simp only at he hM
  obtain ⟨z, hz⟩ : ∃ z : ℂ × ℂ, plucker y.1.1.2 (z.1 • F.fst y.1.1.1 + z.2 • F.snd y.1.1.1) = M := by
    rw [← he, hM]
    simp only [plucker_comb]
    by_cases h1 : e.1 = 0
    · have h2 : e.2 ≠ 0 := fun h2 => y.2 (by rw [← he, h1, h2]; simp)
      exact ⟨(-(c.1 * d.2 - c.2 * d.1) / e.2, 0), by rw [h1]; congr 1; field_simp; ring⟩
    · exact ⟨(0, (c.1 * d.2 - c.2 * d.1) / e.1), by congr 1; field_simp; ring⟩
  rw [← hz, contract_plucker y.2]
  funext i k
  simp only [plucker, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The lift respects independence. -/
theorem mapsTo_lift : MapsTo T.lift (T.comap T.neZeroProj).lineNeZero T.independent :=
  fun p hp h => hp (by rw [← T.plucker_lift p]; exact h)

/-- A class of pairs which is zero on all fibres pulls back to zero by the zero section. -/
theorem map_zeroPairs_eq_zero [SecondCountableTopology B]
    (d : relativeCohomology R T.Pairs R T.independent 2)
    (hd : ∀ (F : T.Frame) (x : F.dom),
      relativeCohomology.map R R 2 (F.pairs x) (F.mapsTo_pairs x) d = 0) :
    singularCohomologyB.map R R 2 T.zeroPairs
      (relativeCohomology.forget R T.Pairs R T.independent 2 d) = 0 := by
  refine T.injective_map_neZeroProj ?_
  rw [map_zero]
  have : SecondCountableTopology ↥T.vectorsNeZero :=
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).isInducing.secondCountableTopology
  let A := (T.comap T.neZeroProj).lineAtlas
  have h0 : relativeCohomology.map R R 2 T.lift T.mapsTo_lift d = 0 := by
    refine add_eq_left.1 (A.eq_thomClass (u := A.thomClass R +
      relativeCohomology.map R R 2 T.lift T.mapsTo_lift d) fun i y => ?_)
    rw [map_add, A.map_fibre_thomClass, add_eq_left, relativeCohomology.map_map R R 2 _ _
      T.mapsTo_lift (A.mapsTo_fibre i y) _ (T.mapsTo_lift.comp (A.mapsTo_fibre i y))]
    obtain ⟨F, hF⟩ := T.exists_mem_frame y.1.1.1.1
    obtain ⟨⟨e, he⟩, ⟨v, hv⟩⟩ : (∃ e : ℂ × ℂ, e.1 • F.fst y.1.1.1.1 + e.2 • F.snd y.1.1.1.1 =
        y.1.1.1.2) ∧ ∃ v : ℂ × ℂ, v.1 • F.fst y.1.1.1.1 + v.2 • F.snd y.1.1.1.1 =
          (T.lift (A.fibre i y 1)).1.2.2 := by
      have h1 := y.1.1.2
      have h2 := (T.lift (A.fibre i y 1)).2.2
      rw [F.plane_eq _ hF] at h1
      rw [show (T.lift (A.fibre i y 1)).1.1 = y.1.1.1.1 from rfl, F.plane_eq _ hF] at h2
      exact ⟨h1, h2⟩
    let j : C(ℂ, (ℂ × ℂ) × (ℂ × ℂ)) := ⟨fun z => (e, z • v), by fun_prop⟩
    have hj : (T.lift.comp (A.fibre i y)) = (F.pairs ⟨_, hF⟩).comp j := by
      refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext rfl (Prod.ext he.symm ?_))
      change contract y.1.1.1.2 _ = (z * v.1) • F.fst y.1.1.1.1 + (z * v.2) • F.snd y.1.1.1.1
      rw [mul_smul, mul_smul, ← smul_add, hv]
      change contract y.1.1.1.2 _ = z • contract y.1.1.1.2 _
      rw [← contract_smul]
      refine congrArg _ ?_
      change z • _ = z • (1 : ℂ) • _
      rw [one_smul]
    have hj' : MapsTo j ({0}ᶜ : Set ℂ) coordIndependent := fun z hz => by
      have h : T.lift (A.fibre i y z) ∈ T.independent := T.mapsTo_lift (A.mapsTo_fibre i y hz)
      change (T.lift.comp (A.fibre i y)) z ∈ T.independent at h
      rw [hj] at h
      intro h'
      refine h ?_
      rw [ContinuousMap.comp_apply, Frame.pairs, ContinuousMap.coe_mk, plucker_comb]
      exact smul_eq_zero.2 (Or.inl h')
    rw [LinearMap.congr_fun (relativeCohomology.map_congr R R 2 _
      (show MapsTo ((F.pairs ⟨_, hF⟩).comp j) ({0}ᶜ : Set ℂ) T.independent from
        fun z hz => F.mapsTo_pairs ⟨_, hF⟩ (hj' hz)) hj) d,
      ← relativeCohomology.map_map R R 2 _ _ (F.mapsTo_pairs ⟨_, hF⟩) hj', hd, map_zero]
  let σ : C(T.vectorsNeZero, (T.comap T.neZeroProj).Line) :=
    ⟨fun y => ⟨(y, 0), 0, (T.comap T.neZeroProj).zero_mem_plane y, 0,
      (T.comap T.neZeroProj).zero_mem_plane y, by funext i k; simp [plucker]⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
  have hH : (T.zeroPairs.comp T.neZeroProj).Homotopic (T.lift.comp σ) := by
    refine ⟨⟨⟨fun p => ⟨(p.2.1.1.1, ((p.1 : ℝ) : ℂ) • p.2.1.1.2, 0),
      T.smul_mem_plane p.2.1.2 _, T.zero_mem_plane p.2.1.1.1⟩, by fun_prop⟩,
      fun y => ?_, fun y => ?_⟩⟩
    · refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
      show (((0 : unitInterval) : ℝ) : ℂ) • y.1.1.2 = 0
      simp
    · refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
      · show (((1 : unitInterval) : ℝ) : ℂ) • y.1.1.2 = y.1.1.2
        simp
      · show (0 : Fin N → ℂ) = contract y.1.1.2 0
        funext k
        simp [contract]
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    singularCohomologyB.map_eq_of_homotopic R R 2 hH, singularCohomologyB.map_comp,
    LinearMap.comp_apply, ← relativeCohomology.forget_map R R 2 T.lift T.mapsTo_lift, h0,
    map_zero, map_zero]

/-- **All determinant classes have the same pull-back by the zero section.** -/
theorem map_zeroPairs_eq [SecondCountableTopology B]
    {τ τ' : relativeCohomology R T.Pairs R T.independent 2} (h : T.IsDeterminantClass τ)
    (h' : T.IsDeterminantClass τ') :
    singularCohomologyB.map R R 2 T.zeroPairs
        (relativeCohomology.forget R T.Pairs R T.independent 2 τ) =
      singularCohomologyB.map R R 2 T.zeroPairs
        (relativeCohomology.forget R T.Pairs R T.independent 2 τ') := by
  have := T.map_zeroPairs_eq_zero (τ - τ') fun F x => by
    rw [map_sub, h F x, h' F x, sub_self]
  rwa [map_sub, map_sub, sub_eq_zero] at this

variable (R) in
/-- The first Chern class of a family of planes. -/
def chernClass [SecondCountableTopology B] : singularCohomologyB R B R 2 :=
  singularCohomologyB.map R R 2 T.zeroPairs (relativeCohomology.forget R T.Pairs R T.independent 2
    (T.exists_isDeterminantClass (R := R)).choose)

/-- The zero section pulls every determinant class back to the first Chern class. -/
theorem chernClass_eq [SecondCountableTopology B]
    {τ : relativeCohomology R T.Pairs R T.independent 2} (h : T.IsDeterminantClass τ) :
    singularCohomologyB.map R R 2 T.zeroPairs
      (relativeCohomology.forget R T.Pairs R T.independent 2 τ) = T.chernClass R :=
  T.map_zeroPairs_eq h (T.exists_isDeterminantClass (R := R)).choose_spec

variable {N' : ℕ} (T' : PlaneFamily B' N')

/-- The map of pairs given by a map of bases and a linear map carrying planes to planes. -/
def pairsMap (f : C(B', B)) (L : (Fin N' → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (h : ∀ b, MapsTo L (T'.plane b) (T.plane (f b))) : C(T'.Pairs, T.Pairs) :=
  ⟨fun p => ⟨(f p.1.1, L p.1.2.1, L p.1.2.2), h _ p.2.1, h _ p.2.2⟩, by
    have := L.continuous_of_finiteDimensional
    fun_prop⟩

/-- The map of pairs given by an injective linear map respects independence. -/
theorem mapsTo_pairsMap (f : C(B', B)) {L : (Fin N' → ℂ) →ₗ[ℂ] (Fin N → ℂ)}
    (hL : Function.Injective L) (h : ∀ b, MapsTo L (T'.plane b) (T.plane (f b))) :
    MapsTo (pairsMap T T' f L h) T'.independent T.independent :=
  fun _ hp => plucker_map_ne_zero hL hp

/-- The class of the determinant on pairs of vectors of `ℂ²` is invariant under maps which
multiply the determinant by a non-zero scalar. -/
theorem map_coordDet_of_comp_eq {L : C((ℂ × ℂ) × (ℂ × ℂ), (ℂ × ℂ) × (ℂ × ℂ))} {g : ℂ}
    (hg : g ≠ 0) (hdet : coordDet.comp L = (scalarMap g).comp coordDet)
    (hL : MapsTo L coordIndependent coordIndependent) :
    relativeCohomology.map R R 2 L hL
        (relativeCohomology.map R R 2 coordDet mapsTo_coordDet (complexClass R)) =
      relativeCohomology.map R R 2 coordDet mapsTo_coordDet (complexClass R) := by
  have h1 : MapsTo (coordDet.comp L) coordIndependent ({0}ᶜ : Set ℂ) :=
    fun p hp => mapsTo_coordDet (hL hp)
  have h2 : MapsTo ((scalarMap g).comp coordDet) coordIndependent ({0}ᶜ : Set ℂ) :=
    fun p hp => mapsTo_scalarMap hg (mapsTo_coordDet hp)
  rw [relativeCohomology.map_map R R 2 coordDet L mapsTo_coordDet hL (complexClass R) h1,
    relativeCohomology.map_congr R R 2 h1 h2 hdet,
    ← relativeCohomology.map_map R R 2 (scalarMap g) coordDet (mapsTo_scalarMap hg)
      mapsTo_coordDet (complexClass R) h2, map_mul_complexClass R hg]

/-- Determinant classes pull back to determinant classes. -/
theorem IsDeterminantClass.pullback {τ : relativeCohomology R T.Pairs R T.independent 2}
    (hτ : T.IsDeterminantClass τ) (f : C(B', B)) {L : (Fin N' → ℂ) →ₗ[ℂ] (Fin N → ℂ)}
    (hL : Function.Injective L) (h : ∀ b, MapsTo L (T'.plane b) (T.plane (f b))) :
    T'.IsDeterminantClass (relativeCohomology.map R R 2 (pairsMap T T' f L h)
      (mapsTo_pairsMap T T' f hL h) τ) := fun F x => by
  obtain ⟨G, hG⟩ := T.exists_mem_frame (f x)
  have hp : ∀ z : ℂ × ℂ, ∃ a : ℂ × ℂ, a.1 • G.fst (f x) + a.2 • G.snd (f x) =
      z.1 • L (F.fst x) + z.2 • L (F.snd x) := fun z => by
    have h' := h _ (F.mem_plane x z)
    rw [G.plane_eq _ hG, map_add, map_smul, map_smul] at h'
    exact h'
  obtain ⟨a, ha⟩ := hp (1, 0)
  obtain ⟨c, hc⟩ := hp (0, 1)
  simp only [one_smul, zero_smul, add_zero, zero_add] at ha hc
  let A : C((ℂ × ℂ) × (ℂ × ℂ), (ℂ × ℂ) × (ℂ × ℂ)) :=
    ⟨fun p => (p.1.1 • a + p.1.2 • c, p.2.1 • a + p.2.2 • c), by fun_prop⟩
  have hg0 : a.1 * c.2 - a.2 * c.1 ≠ 0 := fun h0 => by
    refine plucker_map_ne_zero hL (u := F.fst x) (v := F.snd x)
      (fun h' => F.entry_ne x (by simp [h'])) ?_
    rw [← ha, ← hc, plucker_comb, h0, zero_smul]
  have hdet : coordDet.comp A = (scalarMap (a.1 * c.2 - a.2 * c.1)).comp coordDet := by
    refine ContinuousMap.ext fun p => ?_
    simp only [coordDet, A, scalarMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hA : MapsTo A coordIndependent coordIndependent := fun p hp => by
    change coordDet (A p) ∈ ({0}ᶜ : Set ℂ)
    rw [show coordDet (A p) = (a.1 * c.2 - a.2 * c.1) * coordDet p from
      ContinuousMap.congr_fun hdet p]
    exact mul_ne_zero hg0 hp
  have e : (pairsMap T T' f L h).comp (F.pairs x) = (G.pairs ⟨f x, hG⟩).comp A := by
    refine ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
    simp only [pairsMap, Frame.pairs, A, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      map_add, map_smul, ← ha, ← hc, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, add_smul, smul_add, smul_smul] <;>
    abel
  have h1 : MapsTo ((pairsMap T T' f L h).comp (F.pairs x)) coordIndependent T.independent :=
    fun p hp => mapsTo_pairsMap T T' f hL h (F.mapsTo_pairs x hp)
  have h2 : MapsTo ((G.pairs ⟨f x, hG⟩).comp A) coordIndependent T.independent :=
    fun p hp => G.mapsTo_pairs ⟨f x, hG⟩ (hA hp)
  rw [relativeCohomology.map_map R R 2 _ _ (mapsTo_pairsMap T T' f hL h) (F.mapsTo_pairs x) τ h1,
    relativeCohomology.map_congr R R 2 h1 h2 e,
    ← relativeCohomology.map_map R R 2 _ _ (G.mapsTo_pairs ⟨f x, hG⟩) hA τ h2,
    hτ G ⟨f x, hG⟩]
  exact map_coordDet_of_comp_eq hg0 hdet hA

/-- **The first Chern class is natural** for maps of bases covered by injective linear maps of
the planes. -/
theorem chernClass_eq_map_of_mapsTo [SecondCountableTopology B] [SecondCountableTopology B']
    (f : C(B', B)) {L : (Fin N' → ℂ) →ₗ[ℂ] (Fin N → ℂ)} (hL : Function.Injective L)
    (h : ∀ b, MapsTo L (T'.plane b) (T.plane (f b))) :
    T'.chernClass R = singularCohomologyB.map R R 2 f (T.chernClass R) := by
  have hd := IsDeterminantClass.pullback T T' (T.exists_isDeterminantClass (R := R)).choose_spec
    f hL h
  have e : (pairsMap T T' f L h).comp T'.zeroPairs = T.zeroPairs.comp f :=
    ContinuousMap.ext fun b => Subtype.ext (Prod.ext rfl (Prod.ext (map_zero L) (map_zero L)))
  rw [← T'.chernClass_eq hd, relativeCohomology.forget_map, chernClass,
    ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, e, singularCohomologyB.map_comp,
    LinearMap.comp_apply]

/-- **The first Chern class is natural.** -/
theorem chernClass_comap [SecondCountableTopology B] [SecondCountableTopology B'] (f : C(B', B)) :
    (T.comap f).chernClass R = singularCohomologyB.map R R 2 f (T.chernClass R) :=
  chernClass_eq_map_of_mapsTo T (T.comap f) f (L := LinearMap.id) Function.injective_id
    fun _ _ hv => hv

end PlaneFamily

end FurtherProofs.DInvariant.FloerAnalysis

end
