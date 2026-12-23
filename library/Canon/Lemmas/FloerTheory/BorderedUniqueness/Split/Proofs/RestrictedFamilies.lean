/-
Regular families over the triangle that are standard outside a core and near given points.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinTriple
import Canon.Lemmas.FloerApplications.Based.TRI.RegularFamilies
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleFredholm
import Canon.Lemmas.FloerAnalysis.HS.NearbyFamilies
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.FrozenDensity

/-!
# Regular families that are standard outside a core and near given points

Let the curves of one torus of a triple lie inside a set `K` of the surface, let `z₀` be a point
of the disc at which all triangles take values in this torus, and let `Ω` be a compact set of
times not containing `z₀`.  For paths near the complex structure that are the complex structure at
the tuples with a point outside `K`, and at all tuples when their vertex lies in `Ω`, there are
families over the triangle near the constant one with these ends that are the complex structure at
such tuples and near `Ω` and have regular triangles: the interpolations by weights that vanish
near `Ω` are such families, and regularity is dense among them, since every triangle has at `z₀` a
value with all its points inside `K`.  Being generic, regularity holds at one family for finitely
many triples on one surface.

## Main results

* `FloerTheory.BorderedUniqueness.exists_nhds_forall_interpolatedFamily_mem`: the interpolations of
  paths near the complex structure are near the constant family.
* `FloerTheory.BorderedUniqueness.exists_frozenInterpolation`: the frozen interpolations.
* `FloerTheory.BorderedUniqueness.exists_isGδ_dense_frozen`: regularity among frozen families.
* `FloerTheory.BorderedUniqueness.exists_nhds_restrictedFamily_of_point`: the families.
* `FloerTheory.BorderedUniqueness.exists_nhds_restrictedTriples`: one family for finitely many
  triples on one surface.
* `FloerTheory.BorderedUniqueness.exists_nhds_restrictedFamily`: the middle edge and finitely many
  inner times.
-/

open Set Metric Filter HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open scoped Manifold ContDiff Topology ENNReal
open FarFloer.Based.Isotopy (IsDiagramFamily withTriple)
open Manifold3 (circleSet)
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The interpolations by fixed weights of paths near the complex structure are near the constant
family. -/
theorem exists_nhds_forall_interpolatedFamily_mem {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [CompactSpace S] {d : ℕ}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun q : S => TangentSpace 𝓘(ℝ, ℂ) q}
    (hV : SymmetricProductSpace.mk '' {q : Fin d → S | ¬ Function.Injective q} ⊆ V)
    (hg : ∀ (q : S) (v w : ℂ), g.inner q (Complex.I * v) (Complex.I * w) = g.inner q v w)
    {w σ : Fin 3 → ℂ → ℝ} (hws : ∀ k, ContDiffOn ℝ ∞ (w k) puncturedTriangle)
    (hw : ∀ k, ∀ z ∈ puncturedTriangle, 0 ≤ w k z)
    (hsum : ∀ z ∈ puncturedTriangle, ∑ k, w k z ≤ 1)
    (hσ : ∀ k, ContDiffOn ℝ ∞ (σ k) puncturedTriangle)
    (hσ01 : ∀ k, MapsTo (σ k) puncturedTriangle (Icc 0 1))
    {O : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hO : O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
      fun _ => complexStructure (SymmetricProductSpace S d)) :
    ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)),
      ∀ J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ k, J k ∈ N) → (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J k)) →
          interpolatedFamily w (fun k z => J k (σ k z)) ∈ O := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set A := PathSpace.smoothPaths (X := SymmetricProductSpace S d) (Fin d → ℂ) fun _ _ => univ
  have hsm : ∀ P, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g P → P ∈ A := fun P hP =>
    ⟨PathCoefficients.contDiffOn_coefficients hP.1.2, fun _ _ _ => mem_univ _⟩
  have hJ₀ := hsm _ (ComplexStructurePath.isNearlySymmetricPathFor_smul_I hV g)
  have := PathSpace.firstCountableTopology_smoothPaths (X := SymmetricProductSpace S d)
    (E := Fin d → ℂ) (A := fun _ _ => univ)
  obtain ⟨U, hU⟩ := exists_antitone_basis
    (𝓝 (⟨complexStructurePath (SymmetricProductSpace S d), hJ₀⟩ : A))
  by_contra! hno
  have hbad : ∀ n, ∃ J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      (∀ k, ∀ h : J k ∈ A, (⟨J k, h⟩ : A) ∈ U n) ∧
      (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J k)) ∧
      interpolatedFamily w (fun k z => J k (σ k z)) ∉ O := fun n => by
    obtain ⟨N, hN, hNU⟩ := mem_nhds_subtype _ _ _ |>.1 (hU.mem n)
    obtain ⟨J, hJN, hJ, hJO⟩ := hno N hN
    exact ⟨J, fun k h => hNU (show (⟨J k, h⟩ : A).1 ∈ N from hJN k), hJ, hJO⟩
  choose J hJU hJ hJO using hbad
  obtain ⟨n, hn⟩ := ((tendsto_interpolatedFamily_vertices hV hg hws hw hsum hσ hσ01 hJ fun k =>
    (continuous_subtype_val.tendsto _).comp
      (hU.tendsto fun n => hJU n k (hsm _ (hJ n k)))).eventually_mem hO).exists
  exact hJO n hn

/-- A smooth path that is the complex structure on a set is so on its closure. -/
theorem apply_eq_I_smul_of_mem_closure {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun q : S => TangentSpace 𝓘(ℝ, ℂ) q}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {A : Set (SymmetricProductSpace S d)}
    (hA : ∀ x ∈ A, ∀ v : Fin d → ℂ, J s x v = Complex.I • v) {x : SymmetricProductSpace S d}
    (hx : x ∈ closure A) (v : Fin d → ℂ) : J s x v = Complex.I • v := by
  set φ := extChartAt 𝓘(ℝ, Fin d → ℂ) x
  have hc : ContinuousAt (fun y => PathCoefficients.coefficients J x (s, φ y)) x := by
    refine ((((PathCoefficients.contDiffOn_coefficients hJ.1.2 x).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun y hy => mk_mem_prod hs hy)).continuousAt
        ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))).comp ?_)
    exact continuousAt_extChartAt x
  have hA' : A ∩ φ.source ⊆ (fun y => PathCoefficients.coefficients J x (s, φ y)) ⁻¹'
      {Scaling.mulI (Fin d → ℂ)} := by
    rintro y ⟨hy, hys⟩
    obtain ⟨u, hcomm, hcoef⟩ := Scaling.exists_chartUnit x (φ.map_source hys)
    have hy' : Scaling.modelMap (J s y) = Scaling.mulI (Fin d → ℂ) :=
      ContinuousLinearMap.ext (hA y hy)
    rw [mem_preimage, mem_singleton_iff, hcoef J s, φ.left_inv hys, hy', hcomm, mul_assoc,
      Units.mul_inv, mul_one]
  have hmem : x ∈ closure (A ∩ φ.source) := by
    rw [inter_comm]
    exact (isOpen_extChartAt_source x).inter_closure ⟨mem_extChartAt_source x, hx⟩
  have h := closure_minimal (s := {Scaling.mulI (Fin d → ℂ)}) subset_rfl isClosed_singleton
    (closure_mono ((image_mono hA').trans (image_preimage_subset _ _))
      (hc.continuousWithinAt.mem_closure_image hmem))
  have h' := DFunLike.congr_fun (mem_singleton_iff.1 h) v
  rwa [PathCoefficients.coefficients_self J s x] at h'

/-- A point of the disc other than the vertices is off the ends of every large enough size. -/
theorem eventually_mem_offEnds {z : ℂ} (h₁ : z ≠ -Complex.I) (h₂ : z ≠ -1) (h₃ : z ≠ Complex.I) :
    ∀ᶠ T : ℝ in atTop, z ∈ offEnds T := by
  have key : ∀ b c : ℂ, c ≠ 0 →
      ∀ᶠ T : ℝ in atTop, ‖b‖ < Real.exp (Real.pi * T) * ‖c‖ := fun b c hc =>
    ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)).atTop_mul_const
      (norm_pos_iff.2 hc)).eventually_gt_atTop ‖b‖
  refine (key _ _ ?_).and ((key _ _ ?_).and (key _ _ ?_))
  · exact fun h => h₁ (by linear_combination Complex.I * h + z * Complex.I_mul_I)
  · exact fun h => h₂ (by linear_combination h + z * Complex.I_mul_I)
  · exact fun h => h₃ (by linear_combination -Complex.I * h + z * Complex.I_mul_I)

/-- The points of the disc in an end of a large size are close to its vertex. -/
theorem eventually_dist_vertex_lt {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T : ℝ in atTop,
    ∀ z ∈ closedBall (0 : ℂ) 1, (z ∈ incomingEnd T → dist z (-Complex.I) < ε) ∧
      (Complex.I * z ∈ incomingEnd T → dist z (-1) < ε) ∧
      (z ∈ outgoingEnd T → dist z Complex.I < ε) := by
  filter_upwards [((Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop Real.pi_pos)).atTop_mul_const hε).eventually_ge_atTop 2] with T hT
  intro z hz
  simp only [Function.comp_apply, id_eq] at hT
  have key : ∀ a b : ℂ, ‖a‖ = 1 → Real.exp (Real.pi * T) * ‖b‖ < ‖1 + a * z‖ → ‖b‖ < ε := by
    intro a b ha h
    have h' : ‖1 + a * z‖ ≤ 2 := (norm_add_le _ _).trans (by
      rw [norm_one, norm_mul, ha, one_mul]
      linarith [mem_closedBall_zero_iff.1 hz])
    exact lt_of_mul_lt_mul_left ((h.trans_le h').trans_le hT) (Real.exp_pos _).le
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [dist_eq_norm]
  · have := key Complex.I _ Complex.norm_I h
    rwa [show 1 - Complex.I * z = -Complex.I * (z - -Complex.I) by
      linear_combination Complex.I_sq, norm_mul, norm_neg, Complex.norm_I, one_mul] at this
  · have := key (Complex.I * Complex.I) _ (by simp) (by rw [mul_assoc]; exact h)
    rwa [show 1 - Complex.I * (Complex.I * z) = z - -1 by
      linear_combination -z * Complex.I_sq] at this
  · have := key (-Complex.I) _ (by simp) (by rw [neg_mul, ← sub_eq_add_neg]; exact h)
    rwa [show 1 + Complex.I * z = Complex.I * (z - Complex.I) by
      linear_combination Complex.I_sq, norm_mul, Complex.norm_I, one_mul] at this

/-- A family over the triangle serves every pair of pairs of families with the same data. -/
theorem isTriangleFamily_of_data {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c a' b' c' : Fin d → Set S} {B B' : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun q : S => TangentSpace 𝓘(ℝ, ℂ) q}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
    {F : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hF : IsTriangleFamily a b c B V g Jab Jbc Jac T F)
    (hab : IsNearlySymmetric.Data SymmetricProductSpace.mk a' b' B' V g)
    (hbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b' c' B' V g) :
    IsTriangleFamily a' b' c' B' V g Jab Jbc Jac T F :=
  ⟨hF.1, fun z hz => ⟨⟨hab, (hF.2.1 z hz).1.2⟩, hbc, (hF.2.1 z hz).1.2⟩, hF.2.2⟩

/-- **Frozen interpolations.**  For a compact set `Ω` of times and a point `z₀` off it there are a
size of the ends and a closed neighbourhood `W` of `Ω` missing `z₀`, so that paths near the
complex structure that are the complex structure at the tuples leaving `K`, and everywhere when
their vertex lies in `Ω`, have an interpolation near the constant family that is frozen on `W` and
on these tuples. -/
theorem exists_frozenInterpolation {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [CompactSpace S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun q : S => TangentSpace 𝓘(ℝ, ℂ) q}
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g) (K : Set S) {Ω : Set ℂ}
    (hΩ : IsCompact Ω) {z₀ : ℂ} (hz₀v : ∀ k, z₀ ≠ ![-Complex.I, -1, Complex.I] k)
    (hz₀Ω : z₀ ∉ Ω) :
    ∃ T : ℝ, 1 ≤ T ∧ ∃ W : Set ℂ, IsClosed W ∧ z₀ ∈ offEnds T ∧ z₀ ∉ W ∧
      (∃ W', IsOpen W' ∧ Ω ⊆ W' ∧ W' ⊆ W) ∧
      ∀ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
          fun _ => complexStructure (SymmetricProductSpace S d),
        ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)),
          ∀ J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
            (∀ k, J k ∈ N) →
            (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J k)) →
            (∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (∃ q ∈ points x, q ∉ K) → ∀ v : Fin d → ℂ,
              J k s x v = Complex.I • v) →
            (∀ k, ![-Complex.I, -1, Complex.I] k ∈ Ω → ∀ s ∈ Icc (0 : ℝ) 1,
              ∀ x (v : Fin d → ℂ), J k s x v = Complex.I • v) →
            ∃ L ∈ O, IsTriangleFamily a b c B V g (J 0) (J 1) (J 2) T L ∧
              IsFrozenFamily W (closure {x | ∃ q ∈ points x, q ∉ K}) L := by
  have hV := hdab.2.2.2.1
  have hg := hdab.2.2.2.2.2.2
  -- neighbourhoods of `Ω` and of the points to be left free
  set vert : Fin 3 → ℂ := ![-Complex.I, -1, Complex.I]
  set free : Set ℂ := insert z₀ (vert '' {k | vert k ∉ Ω})
  have hfreef : free.Finite := ((toFinite _).image _).insert _
  obtain ⟨δ, hδ, hdisj⟩ := (show Disjoint Ω free from disjoint_left.2 fun z hz h => by
    rcases h with rfl | ⟨k, hk, rfl⟩
    exacts [hz₀Ω hz, hk hz]).exists_cthickenings hΩ hfreef.isClosed
  set W := cthickening δ Ω
  have hz₀W : z₀ ∉ W := fun h =>
    disjoint_left.1 hdisj h (self_subset_cthickening _ (Or.inl rfl))
  obtain ⟨T, ⟨hTz₀, hTv⟩, hT⟩ := ((eventually_mem_offEnds (by simpa [vert] using hz₀v 0)
    (by simpa [vert] using hz₀v 1) (by simpa [vert] using hz₀v 2)).and
      (eventually_dist_vertex_lt hδ)).and (eventually_ge_atTop (1 : ℝ)) |>.exists
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℂ) (n := ⊤)
    (isClosed_cthickening (δ := δ) (E := Ω)) (isClosed_cthickening (δ := δ) (E := free)) hdisj
  obtain ⟨cw, σ, hcs, hc, hsum, hσ, hσ01, hend⟩ := exists_vertex_weights
  set w : Fin 3 → ℂ → ℝ := fun k z => cw k z * χ z
  have hws : ∀ k, ContDiffOn ℝ ∞ (w k) puncturedTriangle := fun k =>
    (hcs k).mul ((χ.contMDiff.of_le (by simp)).contDiff.contDiffOn)
  have hw : ∀ k, ∀ z ∈ puncturedTriangle, 0 ≤ w k z := fun k z hz =>
    mul_nonneg (hc k z hz) (hχI z).1
  have hwsum : ∀ z ∈ puncturedTriangle, ∑ k, w k z ≤ 1 := fun z hz =>
    (Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (hc k z hz) (hχI z).2).trans (hsum z hz)
  refine ⟨T, hT, W, isClosed_cthickening, hTz₀, hz₀W, ⟨thickening δ Ω, isOpen_thickening,
    self_subset_thickening hδ Ω, thickening_subset_cthickening δ Ω⟩, fun O hO => ?_⟩
  obtain ⟨N, hN, hNO⟩ := exists_nhds_forall_interpolatedFamily_mem hV hg hws hw hwsum hσ hσ01
    hO
  refine ⟨N, hN, fun J hJN hJ hJK hJΩ => ?_⟩
  -- the interpolation is a frozen family
  obtain ⟨hLs, hLn, hLeq⟩ := interpolatedFamily_vertices hV hg hws hw hwsum hσ hσ01 hJ
  set L : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) :=
    interpolatedFamily w fun k z => J k (σ k z)
  have hstd : ∀ z ∈ puncturedTriangle, ∀ x, (∀ k, w k z = 0 ∨ ∀ v : Fin d → ℂ,
      J k (σ k z) x v = Complex.I • v) → ∀ v : Fin d → ℂ, L z x v = Complex.I • v := by
    intro z _ x h v
    have hzero : ∀ k, w k z • Scaling.deviation (Scaling.modelMap (J k (σ k z) x)) = 0 := by
      intro k
      rcases h k with h | h
      · rw [h, zero_smul]
      · rw [show Scaling.modelMap (J k (σ k z) x) = Scaling.mulI (Fin d → ℂ) from
          ContinuousLinearMap.ext h, Scaling.deviation_mulI, smul_zero]
    show Scaling.ofDeviation (∑ k, w k z • Scaling.deviation (Scaling.modelMap (J k (σ k z) x))) v =
      _
    simp [hzero, Scaling.ofDeviation_zero]
  -- near a vertex in `Ω` all is the complex structure, near the others the cutoff is one
  have hkey : ∀ k, ∀ z ∈ puncturedTriangle, dist z (vert k) < δ → cw k z = 1 →
      (∀ j, j ≠ k → cw j z = 0) → L z = J k (σ k z) := by
    intro k z hz hd h1 h0
    by_cases hk : vert k ∈ Ω
    · funext x
      refine ContinuousLinearMap.ext fun v => (hstd z hz x (fun m => ?_) v).trans
        (hJΩ k hk _ (hσ01 k hz) x v).symm
      rcases eq_or_ne m k with rfl | hm
      · exact Or.inr (hJΩ m hk _ (hσ01 m hz) x)
      · exact Or.inl (by simp [w, h0 m hm])
    · have hχz : χ z = 1 := hχ1 (mem_cthickening_of_dist_le z (vert k) δ free
        (Or.inr ⟨k, hk, rfl⟩) hd.le)
      exact hLeq k z hz (by simp [w, h1, hχz]) fun j hj => by simp [w, h0 j hj]
  have hL : IsTriangleFamily a b c B V g (J 0) (J 1) (J 2) T L := by
    refine ⟨hLs, fun z hz => ⟨⟨hdab, hLn z hz⟩, hdbc, hLn z hz⟩, fun z hz h => ?_,
      fun z hz h => ?_, fun z hz h => ?_⟩
    · obtain ⟨h1, h0, e⟩ := (hend T hT z hz).1 h
      exact (hkey 0 z hz ((hTv z hz.1).1 h) h1 h0).trans (congrArg _ e)
    · obtain ⟨h1, h0, e⟩ := (hend T hT z hz).2.1 h
      exact (hkey 1 z hz ((hTv z hz.1).2.1 h) h1 h0).trans (congrArg _ e)
    · obtain ⟨h1, h0, e⟩ := (hend T hT z hz).2.2 h
      exact (hkey 2 z hz ((hTv z hz.1).2.2 h) h1 h0).trans (congrArg _ e)
  refine ⟨L, hNO J hJN hJ, hL, fun z hz x hx => hstd z hz x fun k => hx.imp
    (fun h => by simp [w, hχ0 h])
    (apply_eq_I_smul_of_mem_closure (hJ k) (hσ01 k hz) (hJK k _ (hσ01 k hz)))⟩

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n}

/-- **Regularity is generic among frozen families**, when all triangles take at a point `z₀` off
the ends and off `W` values in a torus of curves inside `K`. -/
theorem exists_isGδ_dense_frozen (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J k))
    {K : Set D.Surface} {a : Fin n} (haK : ∀ k, range (D.curve a k) ⊆ interior K) {T : ℝ}
    {W : Set ℂ} (hW : IsClosed W) {z₀ : ℂ} (hz₀ : z₀ ∈ closedBall (0 : ℂ) 1)
    (hTz₀ : z₀ ∈ offEnds T) (hz₀W : z₀ ∉ W)
    (htor : ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) x y v,
      IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v u → diskExtension u z₀ ∈ torus (range ∘ D.curve a)) :
    ∃ G : Set (FrozenFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T W
        (closure {x | ∃ b ∈ points x, b ∉ K})),
      IsGδ G ∧ Dense G ∧ ∀ F ∈ G,
        HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p
          F.1.1 := by
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  set Cs : Set (SymmetricProductSpace D.Surface D.d) := closure {x | ∃ b ∈ points x, b ∉ K}
  have hfree : ∀ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      ∀ x y v, IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v u →
      ∃ z ∈ closedBall (0 : ℂ) 1, z ∈ offEnds T ∧ z ∉ W ∧
        diskExtension u z ∉ closure Δ.nearDiagonal ∪ Cs := by
    intro u x y v hu
    have hb := htor u x y v hu
    refine ⟨z₀, hz₀, hTz₀, hz₀W, ?_⟩
    rintro (h | h)
    · exact disjoint_left.1 (Δ.disjoint_closure a) h hb
    · obtain ⟨t, ht, htx⟩ := hb
      have hopen : IsOpen {q : SymmetricProductSpace D.Surface D.d |
          ∀ b ∈ points q, b ∈ interior K} := by
        rw [← SymmetricProductSpace.isQuotientMap_mk.isOpen_preimage,
          SymmetricProductSpace.preimage_mk_setOf_forall_mem (U := interior K), Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun k => isOpen_interior.preimage (continuous_apply k)
      obtain ⟨q, hq, b, hb', hbK⟩ := mem_closure_iff.1 h _ hopen fun b hb' => by
        rw [← htx] at hb'
        obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hb'
        exact haK k (ht k)
      exact hbK (interior_subset (hq b hb'))
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨G, hGδ, hGd, hG⟩ := exists_isGδ_dense_regular_frozenFamilySpace (W := W) (Cs := Cs)
    (hJ₀ i j).1 (hJ₀ j l).1 hp hp'
    (he j i hij.symm).finite_inter (he l j hjl.symm).finite_inter (he l i hil.symm).finite_inter
    (D.torus_inter_inter_eq_empty hij hjl hil) hW isClosed_closure
    (Δ.hasTriangleCharts hij hjl hil (hJ 0) (hJ 1) (hJ 2) hp' T)
    (Δ.hasTriangleCoefficients hij hjl (J 0) (J 1) (J 2) T)
    (Δ.hasTriangleFredholm hij hjl hil (hJ 0) (hJ 1) (hJ 2) hp hp' T)
    (pieces := fun q M => trianglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) e ((q : ℝ) + 1) M.1)
    (fun _ _ _ ⟨x, _, y, _, v, _, hW', hs, heq, _⟩ => ⟨x, y, v, hW', hs, heq⟩)
    (fun q => Δ.hasNearbySections_trianglePieceSet (he i l hil) hp' (by positivity))
    (fun q => Δ.isSeqCompactFamily_trianglePieceSet hij hjl hil he (by positivity))
    (fun q => isRegularityOpen_triangle hp hp' (he j i hij.symm).finite_inter
      (he l j hjl.symm).finite_inter (he l i hil.symm).finite_inter
      (Δ.hasTriangleCoefficients hij hjl (J 0) (J 1) (J 2) T)
      (Δ.hasTriangleFredholm hij hjl hil (hJ 0) (hJ 1) (hJ 2) hp hp' T)
      (fun _ _ ⟨x, _, y, _, v, _, hW', hs, heq, _⟩ => ⟨x, y, v, hW', hs, heq⟩)
      (Δ.hasNearbySections_trianglePieceSet (he i l hil) hp' (by positivity)))
    fun q M u ⟨x, _, y, _, v, _, hW', _⟩ => hfree u x y v hW'
  exact ⟨G, hGδ, hGd, fun F hF =>
    Δ.hasRegularTriangles_of_pieces hij hjl hil (hJ 0) (hJ 1) (hJ 2) he (J := F.1) (hG F hF)⟩

/-- **Regular families that are standard outside a core and on a compact set of times.**  Let the
triangles take at the point `z₀` off `Ω` values in a torus of curves inside `K`.  For paths near the
complex structure that are the complex structure at the tuples leaving `K`, and at every tuple
when their vertex lies in `Ω`, some family near the constant one with these ends is the complex
structure at such tuples and near `Ω` and has regular triangles. -/
theorem exists_nhds_restrictedFamily_of_point (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {K : Set D.Surface} {a : Fin n}
    (haK : ∀ k, range (D.curve a k) ⊆ interior K) {Ω : Set ℂ} (hΩ : IsCompact Ω) {z₀ : ℂ}
    (hz₀ : z₀ ∈ closedBall (0 : ℂ) 1) (hz₀v : ∀ k, z₀ ≠ ![-Complex.I, -1, Complex.I] k)
    (hz₀Ω : z₀ ∉ Ω)
    (htor : ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) x y v,
      IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v u → diskExtension u z₀ ∈ torus (range ∘ D.curve a)) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d))
        fun _ => complexStructure (SymmetricProductSpace D.Surface D.d),
      ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∀ J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        (∀ k, J k ∈ N) →
        (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J k)) →
        (∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (∃ b ∈ points x, b ∉ K) → ∀ v : Fin D.d → ℂ,
          J k s x v = Complex.I • v) →
        (∀ k, ![-Complex.I, -1, Complex.I] k ∈ Ω → ∀ s ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin D.d → ℂ),
          J k s x v = Complex.I • v) →
        ∃ F ∈ O, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
            Δ.marked Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T F ∧
          (∀ z ∈ puncturedTriangle, ∀ x, (∃ b ∈ points x, b ∉ K) → ∀ v : Fin D.d → ℂ,
            F z x v = Complex.I • v) ∧
          (∃ W : Set ℂ, IsOpen W ∧ Ω ⊆ W ∧ ∀ z ∈ W ∩ puncturedTriangle, ∀ x (v : Fin D.d → ℂ),
            F z x v = Complex.I • v) ∧
          HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p F := by
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨T, hT, W, hW, hTz₀, hz₀W, ⟨W', hW'o, hΩW', hW'W⟩, h⟩ :=
    exists_frozenInterpolation (hJ₀ i j).1 (hJ₀ j l).1 K hΩ hz₀v hz₀Ω
  refine ⟨T, hT, fun O hO => ?_⟩
  obtain ⟨O', hO'O, hO'o, hO'⟩ := mem_nhds_iff.1 hO
  obtain ⟨N, hN, hNO⟩ := h O' (hO'o.mem_nhds hO')
  refine ⟨N, hN, fun J hJN hJ hJK hJΩ => ?_⟩
  obtain ⟨L, hLO, hL, hLf⟩ := hNO J hJN hJ hJK hJΩ
  obtain ⟨G, -, hGd, hG⟩ :=
    exists_isGδ_dense_frozen Δ hij hjl hil hp hp' hJ haK hW hz₀ hTz₀ hz₀W htor
  obtain ⟨F, hF, hFO⟩ := hGd.exists_mem_open
    (hO'o.preimage (continuous_subtype_val.comp continuous_subtype_val)) ⟨⟨⟨L, hL⟩, hLf⟩, hLO⟩
  exact ⟨F.1.1, hO'O hFO, F.1.2, fun z hz x hx => F.2 z hz x (Or.inr (subset_closure hx)),
    ⟨W', hW'o, hΩW', fun z hz x => F.2 z hz.2 x (Or.inl (hW'W hz.1))⟩, hG F hF⟩

/-- **Regular families that are standard outside a core and at given times.**  For paths near the
complex structure that are the complex structure at the tuples leaving `K`, some family near the
constant one with these ends is the complex structure at such tuples and near `Z` and has regular
triangles. -/
theorem exists_nhds_restrictedFamily (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {K : Set D.Surface}
    (hmid : ∀ k, range (D.curve j k) ⊆ interior K) {Z : Set ℂ} (hZ : Z.Finite)
    (hZb : Z ⊆ ball 0 1) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d))
        fun _ => complexStructure (SymmetricProductSpace D.Surface D.d),
      ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∀ J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        (∀ k, J k ∈ N) →
        (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J k)) →
        (∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (∃ a ∈ points x, a ∉ K) → ∀ v : Fin D.d → ℂ,
          J k s x v = Complex.I • v) →
        ∃ F ∈ O, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
            Δ.marked Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T F ∧
          (∀ z ∈ puncturedTriangle, ∀ x, (∃ a ∈ points x, a ∉ K) → ∀ v : Fin D.d → ℂ,
            F z x v = Complex.I • v) ∧
          (∃ W : Set ℂ, IsOpen W ∧ Z ⊆ W ∧ ∀ z ∈ W ∩ puncturedTriangle, ∀ x (v : Fin D.d → ℂ),
            F z x v = Complex.I • v) ∧
          HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p F := by
  set z₀ : ℂ := (-(3 / 5) : ℝ) + (-(4 / 5) : ℝ) * Complex.I with hz₀
  have hz₀n : ‖z₀‖ = 1 := by rw [hz₀, Complex.norm_add_mul_I]; norm_num
  have hmem : z₀ ∈ closedBall (0 : ℂ) 1 := by simp [hz₀n]
  obtain ⟨T, hT, h'⟩ := exists_nhds_restrictedFamily_of_point Δ hij hjl hil hp hp' hmid
    hZ.isCompact hmem (fun k => by fin_cases k <;> norm_num [hz₀, Complex.ext_iff])
    (fun h => (mem_ball_zero_iff.1 (hZb h)).ne hz₀n)
    (fun u x y v hu => by
      rw [diskExtension, dif_pos hmem]
      exact hu.2.2.2.2.1 ⟨z₀, hmem⟩ hz₀n (by norm_num [hz₀]) (by norm_num [hz₀]))
  refine ⟨T, hT, fun O hO => ?_⟩
  obtain ⟨N, hN, h⟩ := h' O hO
  refine ⟨N, hN, fun J hJN hJ hJK => h J hJN hJ hJK fun k hk => absurd (hZb hk) ?_⟩
  fin_cases k <;> simp

/-- **One family for finitely many triples.**  For finitely many triples on one surface, with data
of one neighbourhood and one metric, one family near the constant one is standard outside a core
and near `Ω` and has regular triangles for every triple. -/
theorem exists_nhds_restrictedTriples {E : BasedDiagram} {ι : Type*} [Finite ι] [Nonempty ι]
    {a b c : ι → Fin E.d → Circle → E.Surface} {ha : ∀ q, IsDiagramFamily E (a q)}
    {hb : ∀ q, IsDiagramFamily E (b q)} {hc : ∀ q, IsDiagramFamily E (c q)}
    {hab : ∀ q, CurveFamily.Crosses (a q) (b q)} {hbc : ∀ q, CurveFamily.Crosses (b q) (c q)}
    {hac : ∀ q, CurveFamily.Crosses (a q) (c q)}
    {h3 : ∀ q, circleSet (a q) ∩ circleSet (b q) ∩ circleSet (c q) = ∅}
    (Δ : ∀ q, MultiAnalyticData (withTriple (ha q) (hb q) (hc q) (hab q) (hbc q) (hac q) (h3 q)))
    {V : Set (SymmetricProductSpace E.Surface E.d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun q : E.Surface => TangentSpace 𝓘(ℝ, ℂ) q}
    (hΔV : ∀ q, (Δ q).nearDiagonal = V) (hΔg : ∀ q, (Δ q).metric = g)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {K : Set E.Surface} {s : Fin 3}
    (hsK : ∀ q k, range (![a q, b q, c q] s k) ⊆ interior K) {Ω : Set ℂ} (hΩ : IsCompact Ω)
    {z₀ : ℂ} (hz₀ : z₀ ∈ closedBall (0 : ℂ) 1)
    (hz₀v : ∀ k, z₀ ≠ ![-Complex.I, -1, Complex.I] k) (hz₀Ω : z₀ ∉ Ω)
    (htor : ∀ q (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace E.Surface E.d)) x y v,
      IsWhitneyTriangle (torus (range ∘ a q)) (torus (range ∘ b q)) (torus (range ∘ c q)) x y v u →
        diskExtension u z₀ ∈ torus (range ∘ ![a q, b q, c q] s)) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin E.d → ℂ)
        (SymmetricProductSpace E.Surface E.d))
        fun _ => complexStructure (SymmetricProductSpace E.Surface E.d),
      ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace E.Surface E.d)),
      ∀ J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d),
        (∀ k, J k ∈ N) →
        (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J k)) →
        (∀ k, ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, (∃ b ∈ points x, b ∉ K) → ∀ v : Fin E.d → ℂ,
          J k r x v = Complex.I • v) →
        (∀ k, ![-Complex.I, -1, Complex.I] k ∈ Ω → ∀ r ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin E.d → ℂ),
          J k r x v = Complex.I • v) →
        ∃ F ∈ O, (∀ q, IsTriangleFamily (range ∘ a q) (range ∘ b q) (range ∘ c q) (Δ q).marked
            V g (J 0) (J 1) (J 2) T F) ∧
          (∀ z ∈ puncturedTriangle, ∀ x, (∃ b ∈ points x, b ∉ K) → ∀ v : Fin E.d → ℂ,
            F z x v = Complex.I • v) ∧
          (∃ W : Set ℂ, IsOpen W ∧ Ω ⊆ W ∧ ∀ z ∈ W ∩ puncturedTriangle, ∀ x (v : Fin E.d → ℂ),
            F z x v = Complex.I • v) ∧
          ∀ q, HasRegularTriangles (range ∘ a q) (range ∘ b q) (range ∘ c q) p F := by
  obtain ⟨q₀⟩ := ‹Nonempty ι›
  have hdata : ∀ q, IsNearlySymmetric.Data SymmetricProductSpace.mk (range ∘ a q) (range ∘ b q)
      (Δ q).marked V g ∧ IsNearlySymmetric.Data SymmetricProductSpace.mk (range ∘ b q)
        (range ∘ c q) (Δ q).marked V g := fun q => by
    obtain ⟨J₀, hJ₀⟩ := (Δ q).exists_isNearlySymmetric
    rw [← hΔV q, ← hΔg q]
    exact ⟨(hJ₀ 0 1).1, (hJ₀ 1 2).1⟩
  have : CompactSpace (SymmetricProductSpace E.Surface E.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨T, hT, W, hW, hTz₀, hz₀W, ⟨W', hW'o, hΩW', hW'W⟩, h⟩ :=
    exists_frozenInterpolation (hdata q₀).1 (hdata q₀).2 K hΩ hz₀v hz₀Ω
  refine ⟨T, hT, fun O hO => ?_⟩
  obtain ⟨O', hO'O, hO'o, hO'⟩ := mem_nhds_iff.1 hO
  obtain ⟨N, hN, hNO⟩ := h O' (hO'o.mem_nhds hO')
  refine ⟨N, hN, fun J hJN hJ hJK hJΩ => ?_⟩
  obtain ⟨L, hLO, hL, hLf⟩ := hNO J hJN hJ hJK hJΩ
  set Cs : Set (SymmetricProductSpace E.Surface E.d) := closure {x | ∃ b ∈ points x, b ∉ K}
  let Sp := fun q => FrozenFamilySpace (range ∘ a q) (range ∘ b q) (range ∘ c q) (Δ q).marked
    V g (J 0) (J 1) (J 2) T W Cs
  have hGall : ∀ q, ∃ G : Set (Sp q), IsGδ G ∧ Dense G ∧ ∀ F ∈ G,
      HasRegularTriangles (range ∘ a q) (range ∘ b q) (range ∘ c q) p F.1.1 := fun q => by
    obtain ⟨rfl, rfl⟩ : V = (Δ q).nearDiagonal ∧ g = (Δ q).metric :=
      ⟨(hΔV q).symm, (hΔg q).symm⟩
    exact exists_isGδ_dense_frozen (Δ q) (i := 0) (j := 1) (l := 2) (by decide) (by decide)
      (by decide) hp hp' hJ (hsK q) hW hz₀ hTz₀ hz₀W (htor q)
  -- the spaces of the triples are one
  let e : ∀ q, Sp q₀ ≃ₜ Sp q := fun q =>
    { toFun := fun F => ⟨⟨F.1.1, isTriangleFamily_of_data F.1.2 (hdata q).1 (hdata q).2⟩, F.2⟩
      invFun := fun F => ⟨⟨F.1.1, isTriangleFamily_of_data F.1.2 (hdata q₀).1 (hdata q₀).2⟩, F.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  choose G hGδ hGd hG using hGall
  have : BaireSpace (Sp q₀) := baireSpace_frozenFamilySpace (hdata q₀).1 (hdata q₀).2
  have hd : Dense (⋂ q, e q ⁻¹' G q) := dense_iInter_of_Gδ
    (fun q => (hGδ q).preimage (e q).continuous) fun q => (hGd q).preimage (e q).isOpenMap
  obtain ⟨F, hF, hFO⟩ := hd.exists_mem_open
    (hO'o.preimage (continuous_subtype_val.comp continuous_subtype_val)) ⟨⟨⟨L, hL⟩, hLf⟩, hLO⟩
  exact ⟨F.1.1, hO'O hFO, fun q => isTriangleFamily_of_data F.1.2 (hdata q).1 (hdata q).2,
    fun z hz x hx => F.2 z hz x (Or.inr (subset_closure hx)),
    ⟨W', hW'o, hΩW', fun z hz x => F.2 z hz.2 x (Or.inl (hW'W hz.1))⟩,
    fun q => hG q _ (mem_iInter.1 hF q)⟩

end FloerTheory.BorderedUniqueness
