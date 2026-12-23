/-
Fields along surfaces of four-space and the rotation of their framings.
-/
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Determinant

/-!
# The normal planes of a surface of four-space

The positive bases of a surface of `ℝ⁴` depend continuously on the point.  A transverse field `n`
along the surface has a smooth partner `m`: a positive basis, `n` and `m` form a positive basis
of `ℝ⁴`.  So a field along the surface has a complex code, its coefficients at `n` and `m`, it is
transverse exactly where the code has no zero, and `cos θ • n + sin θ • m` is a framing for every
function `θ`.  Fields whose angles agree on the boundary are homotopic rel boundary.

## Main results

* `Lasagna.Surface.exists_local_frames`: positive bases depend continuously on the point.
* `Lasagna.Surface.exists_partner`: the partner of a field.
* `Lasagna.Surface.exists_code`: the code of a field.
* `Lasagna.Surface.IsPartner.exists_homotopy`: fields with equal boundary angles are homotopic.
* `Lasagna.Surface.IsPartner.exists_turned`: the surface with a turned framing.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Bundle

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The vector of a tangent vector of `ℝ⁴`. -/
abbrev fibreVec (v : TangentBundle (𝓡 4) E4) : E4 := v.2

/-- The determinant of the coordinates of four vectors of `ℝ⁴`. -/
def vol (a b c d : E4) : ℝ :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![a, b, c, d]

theorem vol_eq (a b c d : E4) : vol a b c d =
    (a 0 * b 1 - a 1 * b 0) * (c 2 * d 3 - c 3 * d 2) -
      (a 0 * b 2 - a 2 * b 0) * (c 1 * d 3 - c 3 * d 1) +
      (a 0 * b 3 - a 3 * b 0) * (c 1 * d 2 - c 2 * d 1) +
      (a 1 * b 2 - a 2 * b 1) * (c 0 * d 3 - c 3 * d 0) -
      (a 1 * b 3 - a 3 * b 1) * (c 0 * d 2 - c 2 * d 0) +
      (a 2 * b 3 - a 3 * b 2) * (c 0 * d 1 - c 1 * d 0) := by
  simp [vol, Basis.det_apply, Matrix.det_succ_row_zero, Basis.toMatrix, Fin.sum_univ_succ,
    Fin.succAbove]
  ring

/-- The determinant of continuous fields is continuous. -/
theorem continuousOn_vol {X : Type*} [TopologicalSpace X] {s : Set X} {a b c d : X → E4}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s)
    (hd : ContinuousOn d s) : ContinuousOn (fun z => vol (a z) (b z) (c z) (d z)) s := by
  simp only [vol_eq]
  fun_prop

/-- Independent vectors have nonzero determinant. -/
theorem vol_ne_zero {a b c d : E4} (h : LinearIndependent ℝ ![a, b, c, d]) : vol a b c d ≠ 0 := by
  let B := basisOfLinearIndependentOfCardEqFinrank h (by simp)
  have hB : (![a, b, c, d] : Fin 4 → E4) = B := funext fun i => by simp [B]
  rw [vol, hB]
  exact ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.isUnit_det B).ne_zero

/-- Three independent vectors extend to four with positive determinant. -/
theorem exists_vol_pos {a b c : E4} (h : LinearIndependent ℝ ![a, b, c]) :
    ∃ d, 0 < vol a b c d := by
  obtain ⟨d, hd⟩ : ∃ d, d ∉ Submodule.span ℝ (range ![a, b, c]) := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have := finrank_span_eq_card h
    rw [Submodule.eq_top_iff'.2 hall, finrank_top, finrank_euclideanSpace_fin] at this
    simp at this
  have h4 : LinearIndependent ℝ ![a, b, c, d] := by
    have h' := h.finSnoc (x := d) hd
    rwa [show Fin.snoc ![a, b, c] d = ![a, b, c, d] from funext fun i => by
      fin_cases i <;> rfl] at h'
  have hneg : vol a b c (-d) = -vol a b c d := by
    simp only [vol_eq, PiLp.neg_apply]
    ring
  rcases (vol_ne_zero h4).lt_or_gt with hlt | hgt
  · exact ⟨-d, by linarith⟩
  · exact ⟨d, hgt⟩

/-- Vectors of nonzero determinant span. -/
theorem exists_coefficients {a b c d : E4} (h : vol a b c d ≠ 0) (v : E4) :
    ∃ x y : ℝ, v = x • a + y • b + (vol a b v d / vol a b c d) • c +
      (vol a b c v / vol a b c d) • d := by
  refine ⟨vol v b c d / vol a b c d, vol a v c d / vol a b c d,
    smul_right_injective E4 h ?_⟩
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ h]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, vol_eq]
  fin_cases i <;> (simp; ring)

/-- The determinant is linear in the last vector. -/
theorem vol_add_smul (a b c w w' : E4) (α β : ℝ) :
    vol a b c (α • w + β • w') = α * vol a b c w + β * vol a b c w' := by
  simp only [vol_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The determinant changes with the first two vectors by the determinant of the change. -/
theorem vol_change (a b c d : E4) (α β γ δ : ℝ) :
    vol (α • a + β • b) (γ • a + δ • b) c d = (α * δ - β * γ) * vol a b c d := by
  simp only [vol_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A vector with a coefficient at `c` or at `d` is off the plane of `a` and `b`. -/
theorem notMem_span_pair_of_vol {a b c d : E4} (h : vol a b c d ≠ 0) (s t : ℝ) {x y : ℝ}
    (hxy : x ≠ 0 ∨ y ≠ 0) : s • a + t • b + x • c + y • d ∉ Submodule.span ℝ ({a, b} : Set E4) := by
  intro hmem
  obtain ⟨u, w, he⟩ := Submodule.mem_span_pair.1 hmem
  have h₁ : ∀ s' t' x' y' : ℝ, vol a b (s' • a + t' • b + x' • c + y' • d) d = x' * vol a b c d ∧
      vol a b c (s' • a + t' • b + x' • c + y' • d) = y' * vol a b c d := fun s' t' x' y' => by
    constructor <;> (simp only [vol_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have he' : u • a + w • b + (0 : ℝ) • c + (0 : ℝ) • d = s • a + t • b + x • c + y • d := by
    rw [← he]
    module
  have hx := (h₁ s t x y).1
  have hy := (h₁ s t x y).2
  rw [← he', (h₁ u w 0 0).1, zero_mul] at hx
  rw [← he', (h₁ u w 0 0).2, zero_mul] at hy
  exact hxy.elim (fun hne => hne ((mul_eq_zero.1 hx.symm).resolve_right h))
    fun hne => hne ((mul_eq_zero.1 hy.symm).resolve_right h)

/-- Independent vectors with a third off their plane are independent. -/
theorem linearIndependent_triple {a b v : E4}
    (h : ∀ x y : ℝ, x • a + y • b = 0 → x = 0 ∧ y = 0)
    (hv : v ∉ Submodule.span ℝ ({a, b} : Set E4)) : LinearIndependent ℝ ![a, b, v] := by
  have h' := (LinearIndependent.pair_iff.2 h).finSnoc (x := v) (by
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union])
  rwa [show Fin.snoc ![a, b] v = ![a, b, v] from funext fun k => by fin_cases k <;> rfl] at h'

/-- A basis pulled back along an equivalence that carries one orientation to another. -/
private theorem orientation_map_symm {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] {n : ℕ} (σ : Fin n ≃ Fin 2) (A : V ≃ₗ[ℝ] V')
    (x : _root_.Orientation ℝ V (Fin n)) :
    _root_.Orientation.map (Fin 2) A.symm (_root_.Orientation.reindex ℝ V' σ
      (_root_.Orientation.map (Fin n) A x)) = _root_.Orientation.reindex ℝ V σ x := by
  induction x using Module.Ray.ind with
  | h f hf =>
    simp only [_root_.Orientation.reindex, _root_.Orientation.map, Module.Ray.map_apply]
    congr 1
    ext v
    simp
    rfl

namespace Surface

variable (S : Surface (𝓡 4) E4)

/-- **Positive bases depend continuously on the point.** -/
theorem exists_local_frames {x₀ : E4} (hx₀ : x₀ ∈ S.carrier) :
    ∃ (O : Set E4) (T₁ T₂ : E4 → E4), O ∈ 𝓝 x₀ ∧ ContinuousOn T₁ (S.carrier ∩ O) ∧
      ContinuousOn T₂ (S.carrier ∩ O) ∧ ∀ x ∈ S.carrier ∩ O,
        ((⟨x, T₁ x⟩ : TangentBundle (𝓡 4) E4), (⟨x, T₂ x⟩ : TangentBundle (𝓡 4) E4)) ∈
          S.frames := by
  classical
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, hii, -, -, -, -, hc, -, hf, -⟩ :=
    S.exists_parametrization'
  have : IsManifold (𝓡∂ 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  rw [hc] at hx₀
  obtain ⟨s₀, rfl⟩ := hx₀
  set σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  let c : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s₀) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  set b₀ := c.adjustToOrientation (_root_.Orientation.reindex ℝ _ σ (oX.toFun s₀))
  have hb₀ : b₀.orientation = _ := c.orientation_adjustToOrientation _
  obtain ⟨U₀, hU₀, hloc⟩ := eventually_iff_exists_mem.1 (oX.locally_const s₀)
  let τ := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2) : X → Type _) s₀
  set U := U₀ ∩ τ.baseSet
  have hU : U ∈ 𝓝 s₀ := inter_mem hU₀ (τ.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt _ _ s₀))
  have hemb := (hi.continuous.isClosedEmbedding hii).isEmbedding
  rw [hemb.isInducing.nhds_eq_comap] at hU
  obtain ⟨O, hO, hOU⟩ := mem_comap.1 hU
  let w : Fin 2 → X → TangentBundle (𝓡∂ 2) X := fun k s =>
    τ.toOpenPartialHomeomorph.symm (s, (b₀ k : EuclideanSpace ℝ (Fin 2)))
  let e := hemb.toHomeomorph
  have : Nonempty X := ⟨s₀⟩
  let ρ : E4 → X := invFun i
  have hρ : ∀ s, ρ (i s) = s := leftInverse_invFun hii
  have hρc : ContinuousOn ρ (range i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine e.symm.continuous.congr fun x => ?_
    obtain ⟨s, hs⟩ := x.2
    show e.symm x = ρ x
    rw [← hs, hρ]
    exact e.symm_apply_eq.2 (Subtype.ext hs.symm)
  let T : Fin 2 → E4 → E4 := fun k x => fibreVec (tangentMap (𝓡∂ 2) (𝓡 4) i (w k (ρ x)))
  have hT : ∀ k s, T k (i s) = fibreVec (tangentMap (𝓡∂ 2) (𝓡 4) i (w k s)) := fun k s => by
    simp only [T, hρ]
  have hTc : ∀ k, ContinuousOn (T k) (S.carrier ∩ O) := fun k => by
    rw [hc]
    refine ((contMDiff_snd_tangentBundle_modelSpace E4 (𝓡 4) (n := ∞)).continuous.comp
      (hi.continuous_tangentMap (by simp))).comp_continuousOn
      (τ.toOpenPartialHomeomorph.continuousOn_symm.comp
        ((hρc.mono inter_subset_left).prodMk continuousOn_const) ?_)
    rintro _ ⟨⟨y, rfl⟩, hyO⟩
    exact τ.mem_target.2 (show ρ (i y) ∈ τ.baseSet from (hρ y).symm ▸ (hOU hyO).2)
  refine ⟨O, T 0, T 1, hO, hTc 0, hTc 1, ?_⟩
  rintro _ ⟨hx, hxO⟩
  rw [hc] at hx
  obtain ⟨s, rfl⟩ := hx
  have hs : s ∈ U := hOU hxO
  obtain ⟨A, hA, hAo⟩ := hloc s hs.1
  have hwp : ∀ k, (w k s).proj = s := fun k => τ.proj_symm_apply' hs.2
  have hw : ∀ k, w k s = ⟨s, A.symm (b₀ k)⟩ := fun k => by
    have hmem : (⟨s, A.symm (b₀ k)⟩ : TangentBundle (𝓡∂ 2) X) ∈ τ.source :=
      τ.mem_source.2 hs.2
    refine (congrArg τ.toOpenPartialHomeomorph.symm (Prod.ext ?_ ?_)).trans
      (τ.toOpenPartialHomeomorph.left_inv hmem)
    · exact (τ.coe_fst hmem).symm
    · show _ = (τ _).2
      rw [TangentBundle.trivializationAt_apply]
      show _ = tangentCoordChange (𝓡∂ 2) s s₀ s (A.symm (b₀ k))
      rw [← hA, LinearEquiv.apply_symm_apply]
  rw [hf]
  refine ⟨s, b₀.map A.symm, ?_, ?_⟩
  · rw [Basis.orientation_map, hb₀, ← hAo]
    exact orientation_map_symm σ A (oX.toFun s)
  · rw [hT, hT, hw, hw, Basis.map_apply, Basis.map_apply]
    rfl

/-- Positive bases at one point differ by positive determinants and are independent. -/
theorem frames_rel {p q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hp : p ∈ S.frames)
    (hq : q ∈ S.frames) (h : p.1.proj = q.1.proj) :
    ∃ α β γ δ : ℝ, 0 < α * δ - β * γ ∧ fibreVec q.1 = α • fibreVec p.1 + β • fibreVec p.2 ∧
      fibreVec q.2 = γ • fibreVec p.1 + δ • fibreVec p.2 := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, -, hii, -, -, -, -, -, -, hf, -⟩ := S.exists_parametrization'
  rw [hf] at hp hq
  obtain ⟨s, b, hb, rfl⟩ := hp
  obtain ⟨s', b', hb', rfl⟩ := hq
  obtain rfl : s = s' := hii h
  have hval : ∀ k, (mfderiv (𝓡∂ 2) (𝓡 4) i s (b' k) : E4) =
      b.repr (b' k) 0 • (mfderiv (𝓡∂ 2) (𝓡 4) i s (b 0) : E4) +
        b.repr (b' k) 1 • (mfderiv (𝓡∂ 2) (𝓡 4) i s (b 1) : E4) := fun k => by
    conv_lhs => rw [← b.sum_repr (b' k), Fin.sum_univ_two]
    rw [map_add, map_smul, map_smul]
  refine ⟨_, _, _, _, ?_, hval 0, hval 1⟩
  have hdet := (b.orientation_eq_iff_det_pos b').1 (hb.trans hb'.symm)
  rw [Basis.det_apply, Matrix.det_fin_two] at hdet
  simp only [Basis.toMatrix_apply] at hdet
  linarith

/-- The vectors of a positive basis are over the same point. -/
theorem proj_snd_of_mem_frames {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4}
    (hq : q ∈ S.frames) : q.2.proj = q.1.proj := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, -, -, -, -, -, -, -, -, hf, -⟩ := S.exists_parametrization'
  rw [hf] at hq
  obtain ⟨s, b, -, rfl⟩ := hq
  rfl

/-- A positive basis and a vector off its plane are independent. -/
theorem linearIndependent_frames {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4}
    (hq : q ∈ S.frames) {v : E4}
    (hv : v ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4)) :
    LinearIndependent ℝ ![fibreVec q.1, fibreVec q.2, v] := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, -, -, hid, -, -, -, -, -, hf, -⟩ := S.exists_parametrization'
  rw [hf] at hq
  obtain ⟨s, b, -, rfl⟩ := hq
  refine linearIndependent_triple (fun x y hxy => ?_) hv
  have hz : x • b 0 + y • b 1 = 0 := hid s <| by
    rw [map_add, map_smul, map_smul]
    exact hxy.trans (ContinuousLinearMap.map_zero _).symm
  have hr := fun k => DFunLike.congr_fun (congrArg b.repr hz) k
  exact ⟨by simpa using hr 0, by simpa using hr 1⟩

/-- The fields `n` and `m` complete every positive basis of the surface to a positive basis of
`ℝ⁴`. -/
def IsPartner (n m : E4 → E4) : Prop :=
  ∀ q ∈ S.frames, 0 < vol (fibreVec q.1) (fibreVec q.2) (n q.1.proj) (m q.1.proj)

/-- **The partner of a transverse field.** -/
theorem exists_partner {n : E4 → E4} (hn : ContinuousOn n S.carrier)
    (ht : ∀ q ∈ S.frames,
      n q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4)) :
    ∃ m : E4 → E4, ContDiff ℝ ∞ m ∧ S.IsPartner n m := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, -, -, -, -, -, hc, -, -, -⟩ := S.exists_parametrization'
  have hcl : IsClosed S.carrier := hc ▸ (isCompact_range hi.continuous).isClosed
  let t : E4 → Set E4 := fun y => {w | ∀ q ∈ S.frames, q.1.proj = y →
    0 < vol (fibreVec q.1) (fibreVec q.2) (n y) w}
  have htc : ∀ y, Convex ℝ (t y) := fun y w hw w' hw' α β hα hβ hαβ q hq hqy => by
    have h := vol_add_smul (fibreVec q.1) (fibreVec q.2) (n y) w w' α β
    have h1 := hw q hq hqy
    have h2 := hw' q hq hqy
    refine lt_of_lt_of_eq ?_ h.symm
    rcases hα.eq_or_lt with e | hα'
    · rw [← e, show β = 1 by linarith, zero_mul, zero_add, one_mul]
      exact h2
    · exact add_pos_of_pos_of_nonneg (mul_pos hα' h1) (mul_nonneg hβ h2.le)
  obtain ⟨m, hm⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
    𝓘(ℝ, E4) htc fun y => by
    by_cases hy : y ∈ S.carrier
    · obtain ⟨O, T₁, T₂, hO, h₁, h₂, hT⟩ := S.exists_local_frames hy
      have hyO := mem_of_mem_nhds hO
      obtain ⟨d, hd⟩ := exists_vol_pos (S.linearIndependent_frames (hT y ⟨hy, hyO⟩)
        (ht _ (hT y ⟨hy, hyO⟩)))
      refine ⟨d, ?_⟩
      have hcont := continuousOn_vol (d := fun _ => d) h₁ h₂ (hn.mono (inter_subset_left (t := O)))
        continuousOn_const
      have hev := (hcont y ⟨hy, hyO⟩).eventually (lt_mem_nhds hd)
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev, hO] with z hz hzO q hq hqz
      have hzS : z ∈ S.carrier := hqz ▸ (S.proj_mem_carrier_of_mem_frames hq).1
      obtain ⟨α, β, γ, δ, hdet, e₁, e₂⟩ := S.frames_rel (hT z ⟨hzS, hzO⟩) hq hqz.symm
      rw [e₁, e₂]
      exact lt_of_lt_of_eq (mul_pos hdet (hz ⟨hzS, hzO⟩))
        (vol_change (T₁ z) (T₂ z) (n z) d α β γ δ).symm
    · exact ⟨0, eventually_of_mem (hcl.isOpen_compl.mem_nhds hy) fun z hz q hq hqz =>
        absurd (hqz ▸ (S.proj_mem_carrier_of_mem_frames hq).1) hz⟩
  exact ⟨m, m.contMDiff.contDiff, fun q hq => hm q.1.proj q hq rfl⟩

/-- The field `g` is the code of the field `v`: its parts are the coefficients of `v` at `n` and
at `m` beside the tangent plane. -/
def IsCode (n m v : E4 → E4) (g : E4 → ℂ) : Prop :=
  ∀ q ∈ S.frames, ∃ a b : ℝ, v q.1.proj = a • fibreVec q.1 + b • fibreVec q.2 +
    (g q.1.proj).re • n q.1.proj + (g q.1.proj).im • m q.1.proj

/-- **The code of a field.**  It is continuous, and it has no zero if the field is transverse. -/
theorem exists_code {n m v : E4 → E4} (hm : S.IsPartner n m) (hn : ContinuousOn n S.carrier)
    (hmc : ContinuousOn m S.carrier) (hv : ContinuousOn v S.carrier) :
    ∃ g : E4 → ℂ, ContinuousOn g S.carrier ∧ S.IsCode n m v g := by
  classical
  have hex : ∀ x ∈ S.carrier, ∃ q ∈ S.frames, q.1.proj = x := fun x hx => by
    obtain ⟨O, T₁, T₂, hO, -, -, hT⟩ := S.exists_local_frames hx
    exact ⟨_, hT x ⟨hx, mem_of_mem_nhds hO⟩, rfl⟩
  choose! fr hfr hfrp using hex
  let coef : E4 → E4 → E4 → ℂ := fun a b x =>
    ⟨vol a b (v x) (m x) / vol a b (n x) (m x), vol a b (n x) (v x) / vol a b (n x) (m x)⟩
  have hinv : ∀ q ∈ S.frames, coef (fibreVec (fr q.1.proj).1) (fibreVec (fr q.1.proj).2) q.1.proj =
      coef (fibreVec q.1) (fibreVec q.2) q.1.proj := fun q hq => by
    set x := q.1.proj
    have hx := (S.proj_mem_carrier_of_mem_frames hq).1
    obtain ⟨α, β, γ, δ, hdet, e₁, e₂⟩ := S.frames_rel hq (hfr x hx) (hfrp x hx).symm
    have hsc := fun c d : E4 => vol_change (fibreVec q.1) (fibreVec q.2) c d α β γ δ
    simp only [coef, e₁, e₂, hsc, mul_div_mul_left _ _ hdet.ne']
  refine ⟨fun x => coef (fibreVec (fr x).1) (fibreVec (fr x).2) x, fun x hx => ?_, fun q hq => ?_⟩
  · obtain ⟨O, T₁, T₂, hO, h₁, h₂, hT⟩ := S.exists_local_frames hx
    have hn' := hn.mono (inter_subset_left (t := O))
    have hm' := hmc.mono (inter_subset_left (t := O))
    have hv' := hv.mono (inter_subset_left (t := O))
    have hden := continuousOn_vol h₁ h₂ hn' hm'
    have hne : ∀ z ∈ S.carrier ∩ O, vol (T₁ z) (T₂ z) (n z) (m z) ≠ 0 := fun z hz =>
      (hm _ (hT z hz)).ne'
    have hc : ContinuousOn (fun z => coef (T₁ z) (T₂ z) z) (S.carrier ∩ O) :=
      Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (((continuousOn_vol h₁ h₂ hv' hm').div hden hne).prodMk
          ((continuousOn_vol h₁ h₂ hn' hv').div hden hne))
    have he : EqOn (fun x => coef (fibreVec (fr x).1) (fibreVec (fr x).2) x)
        (fun z => coef (T₁ z) (T₂ z) z) (S.carrier ∩ O) := fun z hz => hinv (⟨z, T₁ z⟩, ⟨z, T₂ z⟩) (hT z hz)
    exact ((hc.congr he) x ⟨hx, mem_of_mem_nhds hO⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ hO)
  · obtain ⟨a, b, e⟩ := exists_coefficients (hm q hq).ne' (v q.1.proj)
    exact ⟨a, b, by dsimp only; rw [hinv q hq]; exact e⟩

/-- The framing `n` turned by the angle `θ` in the normal plane of `n` and `m`. -/
def turnField (n m : E4 → E4) (θ : E4 → ℝ) (x : E4) : E4 :=
  Real.cos (θ x) • n x + Real.sin (θ x) • m x

variable {S}

/-- A vector whose coefficients at `n` and `m` are not both zero is transverse. -/
theorem IsPartner.notMem_span {n m : E4 → E4} (hm : S.IsPartner n m)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames) {a b x y : ℝ}
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    a • fibreVec q.1 + b • fibreVec q.2 + x • n q.1.proj + y • m q.1.proj ∉
      Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
  exact notMem_span_pair_of_vol (hm q hq).ne' a b hxy

/-- The code of a transverse field has no zero. -/
theorem IsCode.ne_zero {n m v : E4 → E4} {g : E4 → ℂ} (hg : S.IsCode n m v g)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames)
    (hv : v q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4)) :
    g q.1.proj ≠ 0 := by
  intro h
  obtain ⟨a, b, e⟩ := hg q hq
  refine hv (Submodule.mem_span_pair.2 ⟨a, b, ?_⟩)
  rw [e, h]
  simp

/-- A turned framing is transverse. -/
theorem IsPartner.turnField_notMem {n m : E4 → E4} (hm : S.IsPartner n m) (θ : E4 → ℝ)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames) :
    turnField n m θ q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
  have h : Real.cos (θ q.1.proj) ≠ 0 ∨ Real.sin (θ q.1.proj) ≠ 0 := by
    by_contra! h
    simpa [h.1, h.2] using Real.sin_sq_add_cos_sq (θ q.1.proj)
  simpa [turnField] using hm.notMem_span hq (a := 0) (b := 0) h

/-- **Fields with equal angles on the boundary.**  If the code of `v` has the continuous angle `θ`
and on the boundary `θ'` agrees with `θ` and `v` is the turned field, then `v` is homotopic rel
boundary through transverse fields to the field turned by `θ'`. -/
theorem IsPartner.exists_homotopy {n m v : E4 → E4} {g : E4 → ℂ} {θ θ' : E4 → ℝ}
    (hm : S.IsPartner n m) (hn : ContinuousOn n S.carrier) (hmc : ContinuousOn m S.carrier)
    (hv : ContinuousOn v S.carrier)
    (hvt : ∀ q ∈ S.frames, v q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4))
    (hgc : ContinuousOn g S.carrier) (hg : S.IsCode n m v g)
    (hθ : ContinuousOn θ S.carrier) (hθ' : ContinuousOn θ' S.carrier)
    (hgθ : ∀ x ∈ S.carrier, (g x).re = ‖g x‖ * Real.cos (θ x) ∧
      (g x).im = ‖g x‖ * Real.sin (θ x))
    (hb : ∀ x ∈ S.boundary, θ x = θ' x ∧ ‖g x‖ = 1 ∧ v x = turnField n m θ x) :
    ∃ H : ℝ → E4 → E4,
      ContinuousOn (fun p : ℝ × E4 => H p.1 p.2) (Icc 0 1 ×ˢ S.carrier) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ S.frames,
        H t q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4)) ∧
      (∀ t, ∀ x ∈ S.boundary, H t x = H 0 x) ∧
      (∀ x ∈ S.carrier, H 0 x = v x ∧ H 1 x = turnField n m θ' x) := by
  let ψ : ℝ → E4 → ℝ := fun t x => (1 - t) * θ x + t * θ' x
  let H : ℝ → E4 → E4 := fun t x => (1 - t) • (v x - ‖g x‖ • turnField n m θ x) +
    ((1 - t) * ‖g x‖ + t) • turnField n m (ψ t) x
  refine ⟨H, ?_, fun t ht q hq => ?_, fun t x hx => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · have hs : ∀ {f : E4 → E4}, ContinuousOn f S.carrier →
        ContinuousOn (fun p : ℝ × E4 => f p.2) (Icc (0 : ℝ) 1 ×ˢ S.carrier) := fun hf =>
      hf.comp continuous_snd.continuousOn fun p hp => hp.2
    have hs' : ∀ {f : E4 → ℝ}, ContinuousOn f S.carrier →
        ContinuousOn (fun p : ℝ × E4 => f p.2) (Icc (0 : ℝ) 1 ×ˢ S.carrier) := fun hf =>
      hf.comp continuous_snd.continuousOn fun p hp => hp.2
    have ht : ContinuousOn (fun p : ℝ × E4 => p.1) (Icc (0 : ℝ) 1 ×ˢ S.carrier) :=
      continuous_fst.continuousOn
    have hψ : ContinuousOn (fun p : ℝ × E4 => ψ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ S.carrier) :=
      ((continuousOn_const.sub ht).mul (hs' hθ)).add (ht.mul (hs' hθ'))
    exact ((continuousOn_const.sub ht).smul ((hs hv).sub ((hs' hgc.norm).smul
      (((Real.continuous_cos.comp_continuousOn (hs' hθ)).smul (hs hn)).add
        ((Real.continuous_sin.comp_continuousOn (hs' hθ)).smul (hs hmc)))))).add
      ((((continuousOn_const.sub ht).mul (hs' hgc.norm)).add ht).smul
        (((Real.continuous_cos.comp_continuousOn hψ).smul (hs hn)).add
          ((Real.continuous_sin.comp_continuousOn hψ).smul (hs hmc))))
  · have hx := (S.proj_mem_carrier_of_mem_frames hq).1
    obtain ⟨a, b, e⟩ := hg q hq
    have hg0 : 0 < ‖g q.1.proj‖ := norm_pos_iff.2 (hg.ne_zero hq (hvt q hq))
    have hc : 0 < (1 - t) * ‖g q.1.proj‖ + t := by
      rcases ht.1.eq_or_lt with rfl | h
      · simpa using hg0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) hg0.le) h
    have heq : H t q.1.proj = ((1 - t) * a) • fibreVec q.1 + ((1 - t) * b) • fibreVec q.2 +
        (((1 - t) * ‖g q.1.proj‖ + t) * Real.cos (ψ t q.1.proj)) • n q.1.proj +
        (((1 - t) * ‖g q.1.proj‖ + t) * Real.sin (ψ t q.1.proj)) • m q.1.proj := by
      simp only [H, turnField, e, (hgθ _ hx).1, (hgθ _ hx).2]
      module
    rw [heq]
    refine hm.notMem_span hq ?_
    by_contra! h
    simpa [(mul_eq_zero.1 h.1).resolve_left hc.ne', (mul_eq_zero.1 h.2).resolve_left hc.ne']
      using Real.sin_sq_add_cos_sq (ψ t q.1.proj)
  · obtain ⟨h1, h2, h3⟩ := hb x hx
    have hψ : ∀ s, ψ s x = θ x := fun s => by simp only [ψ, ← h1]; ring
    simp only [H, turnField, h2, h3, hψ, one_smul, sub_self, smul_zero]
    module
  · simp only [H, ψ, turnField]
    simp
  · simp only [H, ψ, turnField]
    simp

/-- **The surface with a turned framing.** -/
theorem IsPartner.exists_turned {n m : E4 → E4} (hm : S.IsPartner n m) (hms : ContDiff ℝ ∞ m)
    (hn : S.normal = (fun x => (⟨x, n x⟩ : TangentBundle (𝓡 4) E4)) '' S.carrier)
    {θ : E4 → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ∃ S' : Surface (𝓡 4) E4, S'.carrier = S.carrier ∧ S'.boundary = S.boundary ∧
      S'.frames = S.frames ∧
      S'.normal = (fun x => (⟨x, turnField n m θ x⟩ : TangentBundle (𝓡 4) E4)) '' S.carrier := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, hii, hid, hν, hνp, -, hc, hb, hf, hnor⟩ :=
    S.exists_parametrization'
  have hνn : ∀ s, fibreVec (ν s) = n (i s) := fun s => by
    have h := mem_range_self (f := ν) s
    rw [← hnor, hn] at h
    obtain ⟨x, -, hx⟩ := h
    have hxs : x = i s := (congrArg TotalSpace.proj hx).trans (hνp s)
    rw [← hx, ← hxs]
  refine ⟨{
    carrier := S.carrier
    boundary := S.boundary
    frames := S.frames
    normal := (fun x => (⟨x, turnField n m θ x⟩ : TangentBundle (𝓡 4) E4)) '' S.carrier
    exists_parametrization' := ⟨X, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, oX, i, fun s => ⟨i s, turnField n m θ (i s)⟩, hi, hii, hid, ?_,
      fun _ => rfl, fun s w h => ?_, hc, hb, hf, by rw [hc, ← range_comp]; rfl⟩ },
    rfl, rfl, rfl, rfl⟩
  · intro s
    rw [contMDiffAt_totalSpace]
    refine ⟨hi s, ?_⟩
    have hν2 : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ fun y => fibreVec (ν y) :=
      (contMDiff_snd_tangentBundle_modelSpace E4 (𝓡 4)).comp hν
    have hcos := (Real.contDiff_cos.comp hθ).contMDiff.comp hi
    have hsin := (Real.contDiff_sin.comp hθ).contMDiff.comp hi
    have h := (hcos.smul hν2).add (hsin.smul (hms.contMDiff.comp hi))
    exact (h s).congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp [turnField, hνn, Pi.smul_apply', Function.comp_def])
  · let o₂ := _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun s)
    let c : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    set b := c.adjustToOrientation o₂
    have hq : ((⟨i s, mfderiv (𝓡∂ 2) (𝓡 4) i s (b 0)⟩ : TangentBundle (𝓡 4) E4),
        (⟨i s, mfderiv (𝓡∂ 2) (𝓡 4) i s (b 1)⟩ : TangentBundle (𝓡 4) E4)) ∈ S.frames :=
      hf.ge ⟨s, b, c.orientation_adjustToOrientation o₂, rfl⟩
    refine hm.turnField_notMem θ hq (Submodule.mem_span_pair.2 ⟨b.repr w 0, b.repr w 1, ?_⟩)
    refine Eq.trans ?_ (eq_of_heq ((TotalSpace.mk.injEq _ _ _ _).mp h).2).symm
    conv_rhs => rw [← b.sum_repr w, Fin.sum_univ_two, map_add, map_smul, map_smul]
    rfl

end Surface

end Lasagna

end
