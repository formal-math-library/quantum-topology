/-
Orbifolds of metrics on the product of the line with the 3-sphere which agree later or earlier.
-/
import Canon.Lemmas.Manifold.EquationPull
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DenseIsometry
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Positive
import Canon.Lemmas.FurtherProofs.SingularCobordism.ConeMetric
import Canon.Lemmas.FurtherProofs.SingularCobordism.Extension
import Canon.Lemmas.FurtherProofs.SingularCobordism.Identification

/-!
# Orbifolds of metrics which agree after a translation of the time

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is an orbifold.  Where
two such surfaces and metrics agree after a translation of the time, this translation is an isometry
of the orbifolds.

## Main definition

* `FurtherProofs.Orbifold.IsMovedOn`: surfaces and metrics which agree after a translation.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.isIsometry`: maps of orbifolds with the same metric.
* `FurtherProofs.Orbifold.IsStructureOf.isConformalAt_of_isMovedOn`: the equations of the
  surfaces.
* `FurtherProofs.Orbifold.IsStructureOf.exists_isIsometry`: the translation is an isometry.
-/

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Filter Manifold SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*} [TopologicalSpace X']
  [OrbifoldSpace I' X'] {T' : MetricFrame I' X' 4} {W W' : ℝ → Set ℍ[ℝ]} {G R G' R' : Gram4}
  {A A' : PairPath} {F : QuaternionBundle T} {F' : QuaternionBundle T'} {r : X → ℝ × ℍ[ℝ]}
  {r' : X' → ℝ × ℍ[ℝ]} {j : OpenPartialHomeomorph X' X} {a : ℝ}

/-- Two orthonormal bases of one metric with the same orientation differ by a rotation. -/
private theorem mem_specialOrthogonalGroup_of_mul {B R G : Matrix (Fin 4) (Fin 4) ℝ}
    (h : R * G * Rᵀ = 1) (h' : B * R * G * (B * R)ᵀ = 1) (hR : 0 < R.det) (hB : 0 < (B * R).det) :
    B ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  have h1 : B * Bᵀ = 1 := by
    calc B * Bᵀ = B * (R * G * Rᵀ) * Bᵀ := by rw [h, mul_one]
      _ = 1 := by simpa only [Matrix.mul_assoc, Matrix.transpose_mul] using h'
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h2
  rw [Matrix.det_mul] at hB
  exact Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 h1,
    by nlinarith [pos_of_mul_pos_left hB hR.le]⟩

/-- **Maps of orbifolds over `ℝ × S³`** with the same metric, up to a translation of the time, are
isometries. -/
theorem IsCobordism.isIsometry (h : IsCobordism W G A R F r) (h' : IsCobordism W' G' A' R' F' r')
    (hj : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift (I := I) (I' := I') j x e)
    (hr : ∀ x ∈ j.source, r (j x) = (a + (r' x).1, (r' x).2))
    (hG : ∀ x ∈ j.source, (r (j x)).2 ∈ W (r (j x)).1 → (r' x).2 ∈ W' (r' x).1 →
      G (r (j x)).1 (r (j x)).2 = G' (r' x).1 (r' x).2) : T'.IsIsometry T j := fun x hx => by
  obtain ⟨e, he⟩ := hj x hx
  let U : Set (Cover I X) := {y | (r (proj y)).2 ∈ W (r (proj y)).1}
  let U' : Set (Cover I' X') := {y | (r' (proj y)).2 ∈ W' (r' (proj y)).1}
  have hU' : IsOpen U' := by
    convert h'.isReading.isOpen.preimage h'.isReading.contMDiff.continuous using 1
    ext y
    simp [U', h'.norm_eq_one]
  have hd : Dense (U' ∩ {y | y ∈ e.source → e y ∈ U}) := by
    refine h'.dense.inter_of_isOpen_left (dense_iff_inter_open.2 fun V hV hVn => ?_) hU'
    by_cases h1 : (V ∩ e.source).Nonempty
    · obtain ⟨_, ⟨y, hy, rfl⟩, hyU⟩ := h.dense.inter_open_nonempty _
        (e.isOpen_image_source_inter hV) ((inter_comm V e.source ▸ h1).image e)
      exact ⟨y, hy.2, fun _ => hyU⟩
    · obtain ⟨y, hy⟩ := hVn
      exact ⟨y, hy, fun hy' => (h1 ⟨y, hy, hy'⟩).elim⟩
  refine ⟨e, he, InstantonKnot.MetricFrame.isIsometry_of_dense hd he.contMDiffOn
    he.contMDiffOn_symm fun y hy => ⟨T'.cover.derivMatrix T.cover e y, ?_,
      InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e y⟩⟩
  have hy0 : e y ∈ U := hy.2.2 hy.1
  have h1 := h.isReading.derivMatrix_mul_eq h'.isReading (f := e) (a := a)
    ((he.contMDiffAt hy.1).mdifferentiableAt (by simp)) (by
      filter_upwards [e.open_source.mem_nhds hy.1] with z hz
      rw [Function.comp_apply, he.proj_apply hz, hr _ (he.proj_mem_source hz)]
      rfl) hy0 hy.2.1
  have h2 : G (r (proj (e y))).1 (r (proj (e y))).2 = G' (r' (proj y)).1 (r' (proj y)).2 := by
    have h2 := hG _ (he.proj_mem_source hy.1)
    rw [← he.proj_apply hy.1] at h2
    exact h2 hy0 hy.2.1
  have h3 := h'.isReading.mul_mul_transpose hy.2.1
  have h4 := h'.isReading.det_pos hy.2.1
  rw [Function.comp_apply, Function.comp_apply] at h1
  rw [← h1] at h3 h4
  exact mem_specialOrthogonalGroup_of_mul (h.isReading.mul_mul_transpose hy0) (h2 ▸ h3)
    (h.isReading.det_pos hy0) h4

end

variable {S S' : Set (ℝ × ℍ[ℝ])} {G G' : Gram4} {O : Set (ℝ × ℍ[ℝ])} {a : ℝ}
  {D D' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- On the open set `O` the surface `S` and the metric `G` are `S'` and `G'` after a translation of
the time by `a`. -/
structure IsMovedOn (a : ℝ) (O S : Set (ℝ × ℍ[ℝ])) (G : Gram4) (S' : Set (ℝ × ℍ[ℝ]))
    (G' : Gram4) : Prop where
  isOpen : IsOpen O
  mem_iff {t : ℝ} {x : ℍ[ℝ]} : (t, x) ∈ O → ‖x‖ = 1 → ((a + t, x) ∈ S' ↔ (t, x) ∈ S)
  gram_eq {t : ℝ} {x : ℍ[ℝ]} : (t, x) ∈ O → ‖x‖ = 1 → (t, x) ∉ S → G' (a + t) x = G t x

/-- The differential of a function which is translated in time. -/
private theorem surfaceDeriv_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → ℍ[ℝ] → V) (a t : ℝ) (x : ℍ[ℝ]) (w : Fin 4 → ℝ) :
    surfaceDeriv (fun s => f (a + s)) (t, x) w = surfaceDeriv f (a + t, x) w := by
  simp only [surfaceDeriv]
  rw [deriv_comp_const_add (f := fun s => f s x)]

/-- **The equations of the orbifolds** correspond where the metrics do. -/
theorem IsStructureOf.isConformalAt_of_isMovedOn (hD : IsStructureOf D S G)
    (hD' : IsStructureOf D' S' G') (h : IsMovedOn a O S G S' G')
    {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : (p.1, toQuaternion p.2) ∈ O)
    {k : D.Index} (hk : p ∈ D.source k) {l : D'.Index} (hl : (a + p.1, p.2) ∈ D'.source l) :
    IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun q => D'.equation l (a + q.1, q.2)) (D.equation k)
      p := by
  obtain ⟨U, ζ, Q, hq, hζ, hQ, he⟩ := hD.exists_isCoverMetric hk
  obtain ⟨U', ζ', Q', hq', hζ', hQ', he'⟩ := hD'.exists_isCoverMetric hl
  have hs : Continuous fun p : ℝ × ℍ[ℝ] => (a + p.1, p.2) := by fun_prop
  have h1 : IsSurfaceFunctionOn (S ∩ {p | ‖p.2‖ = 1}) {p | p ∈ O ∧ (a + p.1, p.2) ∈ U'}
      fun t => ζ' (a + t) := by
    refine ⟨h.isOpen.inter (hζ'.1.preimage hs), ?_, fun t x hx hp => ?_, ?_⟩
    · exact hζ'.2.1.comp (f := fun p : ℝ × ℍ[ℝ] => (a + p.1, p.2)) (by fun_prop)
        fun p hp => ⟨hp.1, hp.2.2⟩
    · exact (hζ'.2.2.1 _ x hx hp.2).trans ((h.mem_iff hp.1 hx).trans (and_iff_left hx).symm)
    · rintro ⟨t, x⟩ ⟨⟨hp, hx⟩, hO, hU⟩ z
      obtain ⟨w, hw⟩ := hζ'.2.2.2 (a + t, x) ⟨(h.mem_iff hO hx).2 hp, hU⟩ z
      exact ⟨w, (surfaceDeriv_add ζ' a t x w).trans hw⟩
  have h2 : IsCoverMetric G {p | p ∈ O ∧ (a + p.1, p.2) ∈ U'} (fun t => ζ' (a + t))
      fun q => Q' ((a + q.1.1, q.1.2), q.2) :=
    { contDiff := hQ'.contDiff.comp (by fun_prop)
      apply_smul := fun p ξ r => hQ'.apply_smul _ ξ r
      sum_eq := fun {t x w} c hp hw => by
        obtain ⟨hx, ⟨hO, hU⟩, hpw⟩ := hp
        have h3 : (t, x) ∉ S := fun hm => hw (by
          have e := (hζ'.2.2.1 _ x hx hU).2 ((h.mem_iff hO hx).2 hm)
          exact pow_eq_zero_iff two_ne_zero |>.1 (hpw.trans e))
        rw [← h.gram_eq hO hx h3, surfaceDeriv_add]
        exact hQ'.sum_eq c ⟨hx, hU, hpw⟩ hw
      pos := fun {t x w c z} hp hz hc =>
        hQ'.pos ⟨hp.1, hp.2.1.2, hp.2.2⟩ (hz.trans (surfaceDeriv_add ζ' a t x c)) hc }
  have h3 : IsSurfaceFunctionOn (S ∩ {p | ‖p.2‖ = 1}) U ζ :=
    ⟨hζ.1, hζ.2.1, fun t x hx ht => (hζ.2.2.1 t x hx ht).trans (and_iff_left hx).symm,
      fun p hp => hζ.2.2.2 p ⟨hp.1.1, hp.2⟩⟩
  refine IsConformalAt.congr (hQ.isConformalAt h2 h3 h1 hq ⟨hp, hq'⟩) ?_ he
  have h4 : ContinuousAt (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (a + q.1, q.2))
    p := by fun_prop
  exact h4.eventually he'

variable {W W' : ℝ → Set ℍ[ℝ]} {A A' : PairPath} {R R' : Gram4}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  {T' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D') 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'}

/-- **Orbifolds of metrics which agree** on an open set after a translation of the time are
isometric there. -/
theorem IsStructureOf.exists_isIsometry (hD : IsStructureOf D S G) (hD' : IsStructureOf D' S' G')
    (h : IsMovedOn a O S G S' G')
    (hF : IsCobordism W G A R F fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q.1, toQuaternion q.2))
    (hF' : IsCobordism W' G' A' R' F' fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q.1, toQuaternion q.2)) (hW : ∀ {t x}, x ∈ W t → (t, x) ∉ S) :
    ∃ j : OpenPartialHomeomorph (ConeManifold D) (ConeManifold D'),
      j.source = {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (q.1, toQuaternion q.2) ∈ O} ∧
      (∀ q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, j q = (a + q.1, q.2)) ∧
      T.IsIsometry T' j := by
  let ψ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ :=
    { toFun := fun q => (a + q.1, q.2)
      invFun := fun q => (-a + q.1, q.2)
      left_inv := fun q => Prod.ext (neg_add_cancel_left _ _) rfl
      right_inv := fun q => Prod.ext (add_neg_cancel_left _ _) rfl
      contMDiff_toFun := (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
      contMDiff_invFun := (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd }
  let f : ConeManifold D → ConeManifold D' := ψ
  let V : Set (ConeManifold D) :=
    {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (q.1, toQuaternion q.2) ∈ O}
  have hV : IsOpen V := h.isOpen.preimage contMDiff_cylinderPoint.continuous
  have hf : ∀ q ∈ V, OrbifoldSpace.IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) f q := fun (q : ℝ × sphere _ 1) hq => by
    obtain ⟨k, hk⟩ := D.exists_mem_source q
    obtain ⟨l, hl⟩ := D'.exists_mem_source (ψ q)
    exact ConeManifold.isLocalDiffeomorphAt (D := D) (D' := D') (ψ.isLocalDiffeomorph q) hk hl
      (hD.isConformalAt_of_isMovedOn hD' h hq hk hl)
  have hi : InjOn f V := ψ.injective.injOn
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : Nonempty (ConeManifold D) := inferInstanceAs (Nonempty (ℝ × sphere _ _))
  obtain ⟨j, h1, -, h2, h3⟩ := OrbifoldSpace.exists_openPartialHomeomorph_of_injOn hV hi hf
  refine ⟨j, h1, fun q => congrFun h2 q, hF'.isIsometry hF (a := a) h3 (fun q _ => ?_)
    fun q hq _ hqW => ?_⟩
  · rw [h2]
    rfl
  · rw [h2]
    rw [h1] at hq
    exact h.gram_eq hq (norm_toQuaternion_coe _) (hW hqW)

end FurtherProofs.Orbifold
