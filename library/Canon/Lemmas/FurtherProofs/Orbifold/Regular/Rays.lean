/-
Isomorphisms of bundles over orbifolds which are extended along rays.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ByFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ConvexFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Sections
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isomorphisms along rays

Over a star-shaped set of regular points bundles of quaternion algebras have frames.  So an
isomorphism of two bundles near the centre of the star extends to the whole set.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isCovered_of_frames`: isomorphisms by frames.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isCovered_of_starConvex`: extensions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {e : OpenPartialHomeomorph X X'}

/-- **Isomorphisms by frames.** -/
theorem MetricBundle.isCovered_of_frames {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
    (he : ∀ x ∈ e.source, ∃ d, OrbifoldSpace.IsLift (I := I') (I' := I) e x d)
    {A K : X → V ≃ₗᵢ[ℝ] V} {B : X' → V ≃ₗᵢ[ℝ] V}
    (hA : ∀ q, ∀ x ∈ e.source, F.IsSmoothAt (fun y => A y q) x)
    (hB : ∀ q, ∀ x ∈ e.source, F'.IsSmoothAt (fun y => B y q) (e x))
    (hK : ∀ q, ∀ x ∈ e.source, IsSmoothFunctionAt I (fun y => K y q) x) :
    F.IsCovered F' e fun y => (A y).symm.trans ((K y).trans (B (e y))) := fun x hx => by
  obtain ⟨d, hd⟩ := he x hx
  have h1 (q : V) {y : Cover I X} (hy : y ∈ d.source) :
      F'.IsSmoothAt (fun y => B y q) (proj (d y)) := by
    rw [hd.proj_apply hy]
    exact hB q _ (hd.proj_mem_source hy)
  have h2 (q : V) {y : Cover I X} (hy : y ∈ d.source) :
      (MetricBundle.trivial T V).IsSmoothAt (fun y => K y q) (proj y) :=
    hK q _ (hd.proj_mem_source hy)
  refine ⟨d, fun y => (A (proj y)).symm.trans ((K (proj y)).trans (B (proj (d y)))), hd,
    InstantonKnot.MetricBundle.isCovered_of_frames (P := A ∘ proj) (K := K ∘ proj) (Q := B ∘ proj)
      hd.contMDiffOn (fun q y hy => isSmoothAt_proj.1 (hA q _ (hd.proj_mem_source hy)))
      (fun q y hy => isSmoothAt_proj.1 (h1 q hy)) fun q y hy =>
        InstantonKnot.MetricBundle.isSmoothAt_trivial.1 (isSmoothAt_proj.1 (h2 q hy)),
    fun hy _ => ?_⟩
  rw [hd.proj_apply hy]

namespace QuaternionBundle

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Frames over a star-shaped part. -/
private theorem exists_frame [T2Space X] (F : QuaternionBundle T)
    {b : OpenPartialHomeomorph P (RegularPart I X)} (hb : ContMDiffOn 𝓘(ℝ, P) I ∞ b b.source)
    (hb' : ContMDiffOn I 𝓘(ℝ, P) ∞ b.symm b.target) {x₀ : P} (hx₀ : x₀ ∈ b.source)
    (hc : StarConvex ℝ x₀ b.source) {K : Set (RegularPart I X)} (hK : IsCompact K)
    (hbK : b.target ⊆ K) : ∃ A : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, A x (p * q) = A x p * A x q) ∧
      ∀ y ∈ b.target, ∀ q, F.IsSmoothAt (fun x => A x q) y.1 := by
  classical
  have : T2Space (RegularPart I X) := isOpenEmbedding_val.isEmbedding.t2Space
  obtain ⟨A, hA, h1⟩ := F.onRegular.exists_frame_of_starConvex hb hb' hx₀ hc hK hbK
  refine ⟨fun x => if h : lift x ∈ (regular : Set (Cover I X)) then A ⟨x, h⟩ else .refl ℝ ℍ[ℝ],
    fun x p q => ?_, fun y hy q => F.isBelow_onRegular.isSmoothAt_comp_iff.1
      ((h1 y hy q).congr_of_eventuallyEq (.of_forall fun z => ?_))⟩
  · beta_reduce
    split_ifs
    exacts [hA _ p q, rfl]
  · exact congrArg (fun L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => L q) (dif_pos z.2)

omit [FiniteDimensional ℝ P] in
/-- A contraction along the rays which is the identity near the centre. -/
private theorem exists_contraction {x₀ : P} {l : P →L[ℝ] ℝ} {r r' : ℝ} (h₀ : l x₀ < r')
    (hr : r' < r) : ∃ π : P → P, ContDiff ℝ ∞ π ∧ (∀ p, l p < r' → π p = p) ∧
      ∀ p, l (π p) < r ∧ ∃ t ∈ Icc (0 : ℝ) 1, π p = x₀ + t • (p - x₀) := by
  let θ (p : P) : ℝ := Real.smoothTransition ((l p - r') / (r - r'))
  let D (p : P) : ℝ := 1 + θ p * ((l p - r') / (r' - l x₀))
  have h1 : 0 < r - r' := sub_pos.2 hr
  have h2 : 0 < r' - l x₀ := sub_pos.2 h₀
  have hθ {p : P} (hp : l p ≤ r') : θ p = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le)
  have hD (p : P) : 1 ≤ D p := by
    rcases le_total (l p) r' with hp | hp
    · simp [D, hθ hp]
    · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _)
        (div_nonneg (sub_nonneg.2 hp) h2.le))
  have hD0 (p : P) : 0 < D p := one_pos.trans_le (hD p)
  have hDs : ContDiff ℝ ∞ D := contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (by fun_prop)).mul (by fun_prop))
  refine ⟨fun p => x₀ + (D p)⁻¹ • (p - x₀), contDiff_const.add ((hDs.inv fun p =>
    (hD0 p).ne').smul (by fun_prop)), fun p hp => by simp [D, hθ hp.le], fun p => ⟨?_, _,
      ⟨(inv_pos.2 (hD0 p)).le, inv_le_one_of_one_le₀ (hD p)⟩, rfl⟩⟩
  have h3 : l p - l x₀ < (r - l x₀) * D p := by
    rcases lt_or_ge (l p) r with hp | hp
    · nlinarith [hD p]
    · have h4 : θ p = 1 := Real.smoothTransition.one_of_one_le ((one_le_div h1).2 (by linarith))
      have h5 : D p = (l p - l x₀) / (r' - l x₀) := by
        simp only [D, h4]
        field_simp
        ring
      rw [h5, ← mul_div_assoc, lt_div_iff₀ h2]
      nlinarith
  rw [map_add, map_smul, map_sub, smul_eq_mul, inv_mul_eq_div]
  have h4 := (div_lt_iff₀ (hD0 p)).2 h3
  linarith

/-- **Isomorphisms extend along rays.**  The set `b.source` is star-shaped, and near its centre an
isomorphism `V` is given.  So there is one over the whole set, which is `V` near the centre. -/
theorem exists_isCovered_of_starConvex [T2Space X] [T2Space X'] {F : QuaternionBundle T}
    {F' : QuaternionBundle T'}
    (he : ∀ x ∈ e.source, ∃ d, OrbifoldSpace.IsLift (I := I') (I' := I) e x d)
    {b : OpenPartialHomeomorph P (RegularPart I X)} (hb : ContMDiffOn 𝓘(ℝ, P) I ∞ b b.source)
    (hb' : ContMDiffOn I 𝓘(ℝ, P) ∞ b.symm b.target)
    {c : OpenPartialHomeomorph P (RegularPart I' X')} (hc : ContMDiffOn 𝓘(ℝ, P) I' ∞ c c.source)
    (hc' : ContMDiffOn I' 𝓘(ℝ, P) ∞ c.symm c.target) (hbc : c.source = b.source)
    (hbe : ∀ p ∈ b.source, (b p).1 ∈ e.source ∧ e (b p).1 = (c p).1) {x₀ : P} (hx₀ : x₀ ∈ b.source)
    (hs : StarConvex ℝ x₀ b.source) {K : Set (RegularPart I X)} (hK : IsCompact K)
    (hbK : b.target ⊆ K) {L : Set (RegularPart I' X')} (hL : IsCompact L) (hcL : c.target ⊆ L)
    {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hVmul : ∀ x p q, V x (p * q) = V x p * V x q) {R : Set X}
    (hR : IsOpen R) (hV : F.IsCovered F'.toMetricBundle (e.restrOpen R hR) V) {l : P →L[ℝ] ℝ}
    {r r' : ℝ} (h₀ : l x₀ < r') (hr : r' < r) (hbR : ∀ p ∈ b.source, l p < r → (b p).1 ∈ R) :
    ∃ W : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, W x (p * q) = W x p * W x q) ∧
      F.IsCovered F'.toMetricBundle (e.restrOpen (val '' b.target)
        (isOpenEmbedding_val.isOpenMap _ b.open_target)) W ∧
      ∀ p ∈ b.source, l p < r' → W (b p).1 = V (b p).1 := by
  classical
  obtain ⟨A, hA, hA'⟩ := F.exists_frame hb hb' hx₀ hs hK hbK
  obtain ⟨B, hB, hB'⟩ := F'.exists_frame hc hc' (hbc ▸ hx₀) (hbc ▸ hs) hL hcL
  obtain ⟨π, hπ, hπ1, hπ2⟩ := exists_contraction h₀ hr
  have hπs {p : P} (hp : p ∈ b.source) : π p ∈ b.source := by
    obtain ⟨-, t, ht, h1⟩ := hπ2 p
    exact h1 ▸ hs.add_smul_sub_mem hp ht.1 ht.2
  -- the isomorphism in the frames
  let N (p : P) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (A (b p).1).trans ((V (b p).1).trans (B (c p).1).symm)
  have hN (q : ℍ[ℝ]) {p : P} (hp : p ∈ b.source) (hpr : l p < r) :
      ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p => N p q) p := by
    let a := stdOrthonormalBasis ℝ ℍ[ℝ]
    let g (i) (x : X) : ℝ := ⟪(V x).symm (B (e x) (a i)), A x q⟫
    have h1 (i) : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ) ∞ (fun p => g i (b p).1) p := by
      have h2 : F'.IsSmoothAt (fun y => B y (a i)) (e (b p).1) := by
        rw [(hbe p hp).2]
        exact hB' _ (c.map_source (hbc ▸ hp)) _
      have h3 : IsSmoothFunctionAt I (g i) (b p).1 := F.isParallelPairing_inner.isSmoothAt
        (hV.isFibreMap.isSmoothAt ⟨(hbe p hp).1, hbR p hp hpr⟩ h2) (hA' _ (b.map_source hp) q)
      exact (F.isBelow_onRegular.toIsBelow.contMDiffAt_comp_iff.2 h3).comp p
        (hb.contMDiffAt (b.open_source.mem_nhds hp))
    refine (contMDiffAt_finsetSum (t := Finset.univ) fun i _ => (h1 i).smul
      (contMDiffAt_const (c := a i))).congr_of_eventuallyEq ?_
    filter_upwards [b.open_source.mem_nhds hp] with z hz
    rw [← a.sum_repr' (N z q)]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • a i) ?_
    rw [← (B (c z).1).inner_map_map, ← (V (b z).1).symm.inner_map_map]
    simp [N, g, (hbe z hz).2]
  let K (x : X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    if h : lift x ∈ (regular : Set (Cover I X)) then N (π (b.symm ⟨x, h⟩)) else .refl ℝ ℍ[ℝ]
  have hKb (y : RegularPart I X) : K y.1 = N (π (b.symm y)) := dif_pos y.2
  have hsymm {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ p q, U (p * q) = U p * U q) (p q : ℍ[ℝ]) :
      U.symm (p * q) = U.symm p * U.symm q := U.injective (by simp [hU])
  have hKmul (x : X) (p q : ℍ[ℝ]) : K x (p * q) = K x p * K x q := by
    by_cases h : lift x ∈ (regular : Set (Cover I X))
    · simp [hKb ⟨x, h⟩, N, hA, hVmul, hsymm (hB _)]
    · simp [K, h]
  have hsource {x : X} (hx : x ∈ e.source ∩ val '' b.target) : ∃ p ∈ b.source, (b p).1 = x := by
    obtain ⟨-, y, hy, rfl⟩ := hx
    exact ⟨b.symm y, b.map_target hy, congrArg val (b.right_inv hy)⟩
  refine ⟨fun x => (A x).symm.trans ((K x).trans (B (e x))), fun x p q => ?_,
    MetricBundle.isCovered_of_frames (fun x hx => ?_) (fun q x hx => ?_) (fun q x hx => ?_)
      fun q x hx => ?_, fun p hp hpr => ?_⟩
  · simp [hsymm (hA x), hKmul, hB]
  · obtain ⟨d, hd⟩ := he x hx.1
    exact ⟨_, hd.restrOpen _ hx.2⟩
  · obtain ⟨p, hp, rfl⟩ := hsource hx
    exact hA' _ (b.map_source hp) q
  · obtain ⟨p, hp, rfl⟩ := hsource hx
    show F'.IsSmoothAt _ (e (b p).1)
    rw [(hbe p hp).2]
    exact hB' _ (c.map_source (hbc ▸ hp)) q
  · obtain ⟨p, hp, rfl⟩ := hsource hx
    refine F.isBelow_onRegular.toIsBelow.contMDiffAt_comp_iff.1 ?_
    have h1 : ContMDiffAt I 𝓘(ℝ, P) ∞ (π ∘ b.symm) (b p) := (hπ.contMDiff _).comp _
      (hb'.contMDiffAt (b.open_target.mem_nhds (b.map_source hp)))
    refine (ContMDiffAt.comp_of_eq (hN q (hπs hp) (hπ2 p).1) h1
      (congrArg π (b.left_inv hp))).congr_of_eventuallyEq (.of_forall fun y => ?_)
    exact congrArg (fun L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => L q) (hKb y)
  · refine LinearIsometryEquiv.ext fun q => ?_
    simp [hKb, b.left_inv hp, hπ1 p hpr, N, (hbe p hp).2]

end QuaternionBundle

end FurtherProofs.Orbifold
