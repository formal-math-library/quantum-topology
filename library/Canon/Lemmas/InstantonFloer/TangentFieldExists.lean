/-
Existence of vector fields without zeros on the 3-sphere that are tangent to a given link.
-/
import Canon.Lemmas.InstantonFloer.GreatHopf
import Canon.Lemmas.InstantonFloer.TangentField
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Fields tangent to an arbitrary link of the 3-sphere exist

In the left-invariant frame a vector field on the 3-sphere is a map to `ℝ³`.  Such a map is
given on the link by the velocity and extends to a smooth map `W` on all quaternions.  The
multiples of the velocities fill a set of dimension at most two, so some vector `e` is not among
them.  The field `φ W + (1 - φ) e`, for a cut-off `φ` that is `1` on the link and has support
where `W` and `e` are independent, has no zeros.

## Main results

* `Knot.exists_contDiff_eq_on_curves`: smooth periodic functions on disjoint embedded closed
  curves of a Euclidean space extend to smooth functions on the space.
* `SingularInstanton.nonempty_tangentField`: every link of the 3-sphere has a tangent field.
-/

open scoped Manifold Quaternion ContDiff RealInnerProductSpace Topology
open Metric Set Filter

noncomputable section

namespace Knot

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Near a point of a family of disjoint embedded closed curves, a smooth periodic function on
the curves is the restriction of a smooth function: it is composed with a local inverse of the
curve's height in the direction of its velocity. -/
theorem exists_contDiffOn_eq_near_curve {Γ : Fin n → ℝ → E} (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i))
    (hper : ∀ i, Function.Periodic (Γ i) (2 * Real.pi))
    (hinj : ∀ i j s t, Γ i s = Γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {w : Fin n → ℝ → F} (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (hwper : ∀ i, Function.Periodic (w i) (2 * Real.pi))
    (i : Fin n) (t₀ : ℝ) (hne : deriv (Γ i) t₀ ≠ 0) :
    ∃ U ∈ 𝓝 (Γ i t₀), ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧
      ∀ j s, Γ j s ∈ U → g (Γ j s) = w j s := by
  set v := deriv (Γ i) t₀
  let ℓ : E → ℝ := fun x => ⟪v, x⟫
  have hℓ : ContDiff ℝ ∞ ℓ := contDiff_const.inner ℝ contDiff_id
  let h : ℝ → ℝ := fun t => ℓ (Γ i t)
  have hh : ContDiff ℝ ∞ h := hℓ.comp (hΓ i)
  have hv : HasDerivAt (Γ i) v t₀ := ((hΓ i).differentiable (by simp) t₀).hasDerivAt
  have hh' : HasDerivAt h ⟪v, v⟫ t₀ := by
    simpa [h, ℓ] using! (hasDerivAt_const t₀ v).inner ℝ hv
  have h0 : ⟪v, v⟫ ≠ (0 : ℝ) := inner_self_ne_zero.2 hne
  let e := hh.contDiffAt.toOpenPartialHomeomorph h
    (f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h0))
    (by simpa using! hh'.hasFDerivAt_equiv h0) (by simp)
  have he : (e : ℝ → ℝ) = h := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  have ht₀ : t₀ ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  let G : Set ℝ := {t | deriv h t ≠ 0}
  have hG : IsOpen G := isOpen_compl_singleton.preimage (hh.continuous_deriv (by simp))
  have ht₀G : t₀ ∈ G := by simpa [G, hh'.deriv] using h0
  let T : Set ℝ := e.target ∩ e.symm ⁻¹' G
  have hT : IsOpen T := e.isOpen_inter_preimage_symm hG
  have hsymm : ContDiffOn ℝ ∞ e.symm T := fun y hy =>
    (e.contDiffAt_symm_deriv hy.2 hy.1
      (by rw [he]; exact (hh.differentiable (by simp) _).hasDerivAt)
      (by rw [he]; exact hh.contDiffAt)).contDiffWithinAt
  obtain ⟨δ', hδ', hball⟩ :=
    Metric.isOpen_iff.1 (e.open_source.inter hG) t₀ ⟨ht₀, ht₀G⟩
  obtain ⟨δ, hδ, hδlt, hδπ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ δ < Real.pi :=
    ⟨min (δ' / 2) (Real.pi / 2), lt_min (by linarith) (by linarith [Real.pi_pos]),
      (min_le_left _ _).trans_lt (by linarith),
      (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])⟩
  let C : Set E := (⋃ j ∈ {j | j ≠ i}, Γ j '' Icc (t₀ - δ) (t₀ - δ + 2 * Real.pi)) ∪
    Γ i '' Icc (t₀ + δ) (t₀ + 2 * Real.pi - δ)
  have hC : IsClosed C :=
    ((Set.toFinite _).isClosed_biUnion fun j _ =>
      (isCompact_Icc.image (hΓ j).continuous).isClosed).union
      (isCompact_Icc.image (hΓ i).continuous).isClosed
  have hx₀ : Γ i t₀ ∉ C := by
    rintro (hx | ⟨s, hs, hx⟩)
    · simp only [mem_iUnion, mem_image] at hx
      obtain ⟨j, hj, s, -, hx⟩ := hx
      exact hj (hinj j i s t₀ hx).1
    · obtain ⟨k, hk⟩ := (hinj i i s t₀ hx).2
      have hπ := Real.two_pi_pos
      have hk0 : (0 : ℝ) < k := by nlinarith [hs.1]
      have hk1 : (k : ℝ) < 1 := by nlinarith [hs.2]
      have h0' : (0 : ℤ) < k := by exact_mod_cast hk0
      have h1' : k < (1 : ℤ) := by exact_mod_cast hk1
      omega
  refine ⟨Cᶜ ∩ ℓ ⁻¹' T, Filter.inter_mem (hC.isOpen_compl.mem_nhds hx₀)
    ((hT.preimage hℓ.continuous).mem_nhds ?_), fun x => w i (e.symm (ℓ x)), ?_, ?_⟩
  · show h t₀ ∈ T
    rw [← he]
    exact ⟨e.map_source ht₀, show e.symm (e t₀) ∈ G by rwa [e.left_inv ht₀]⟩
  · exact ((hw i).comp_contDiffOn (hsymm.comp hℓ.contDiffOn fun x (hx : x ∈ Cᶜ ∩ ℓ ⁻¹' T) => hx.2) :)
  · rintro j s ⟨hs, -⟩
    have hp := Real.two_pi_pos
    set s' := toIcoMod hp (t₀ - δ) s
    obtain ⟨k, hk⟩ : ∃ k : ℤ, s = s' + k * (2 * Real.pi) :=
      ⟨toIcoDiv hp (t₀ - δ) s, by rw [← zsmul_eq_mul]; simp [s']⟩
    have hΓs : Γ j s = Γ j s' := by rw [hk]; exact ((hper j).int_mul k) s'
    have hws : w j s = w j s' := by rw [hk]; exact ((hwper j).int_mul k) s'
    have hmem := toIcoMod_mem_Ico hp (t₀ - δ) s
    have hji : j = i := by
      by_contra hne'
      exact hs (Or.inl (mem_biUnion (show j ∈ {j | j ≠ i} from hne')
        ⟨s', ⟨hmem.1, hmem.2.le⟩, hΓs.symm⟩))
    subst hji
    have hlt : s' < t₀ + δ := by
      by_contra hge
      exact hs (Or.inr ⟨s', ⟨not_lt.1 hge, by linarith [hmem.2]⟩, hΓs.symm⟩)
    have hsrc : s' ∈ e.source := (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hmem.1])).1
    rw [hΓs, hws]
    show w j (e.symm (h s')) = w j s'
    rw [← he, e.left_inv hsrc]

/-- A smooth periodic function on each of finitely many disjoint embedded closed curves of a
Euclidean space is the restriction of a smooth function on the space. -/
theorem exists_contDiff_eq_on_curves {Γ : Fin n → ℝ → E} (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i))
    (hper : ∀ i, Function.Periodic (Γ i) (2 * Real.pi))
    (hinj : ∀ i j s t, Γ i s = Γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hne : ∀ i t, deriv (Γ i) t ≠ 0)
    {w : Fin n → ℝ → F} (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (hwper : ∀ i, Function.Periodic (w i) (2 * Real.pi)) :
    ∃ W : E → F, ContDiff ℝ ∞ W ∧ ∀ i t, W (Γ i t) = w i t := by
  have hclosed : IsClosed (⋃ i, range (Γ i)) := by
    refine isClosed_iUnion_of_finite fun i => ?_
    exact ((hper i).compact_of_continuous Real.two_pi_pos.ne' (hΓ i).continuous).isClosed
  suffices h : ∃ W : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯,
      ∀ x, W x ∈ {y : F | ∀ i t, Γ i t = x → y = w i t} by
    obtain ⟨W, hW⟩ := h
    exact ⟨W, W.contMDiff.contDiff, fun i t => hW (Γ i t) i t rfl⟩
  refine exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E) (fun x => ?_) fun x => ?_
  · intro y hy z hz a b _ _ hab i t hit
    rw [hy i t hit, hz i t hit, Convex.combo_self hab]
  · by_cases hx : x ∈ ⋃ i, range (Γ i)
    · obtain ⟨i, t₀, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨U, hU, g, hg, hgU⟩ :=
        exists_contDiffOn_eq_near_curve hΓ hper hinj hw hwper i t₀ (hne i t₀)
      exact ⟨U, hU, g, hg.contMDiffOn, fun y hy j s hjs => by
        rw [← hjs] at hy ⊢; exact hgU j s hy⟩
    · exact ⟨_, hclosed.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const,
        fun y hy i t hit =>
          absurd (mem_iUnion.2 ⟨i, mem_range.2 ⟨t, hit⟩⟩ : y ∈ ⋃ j, range (Γ j)) hy⟩

end Knot

namespace SingularInstanton

attribute [local instance] fact_finrank_four

variable {n : ℕ}

/-- Every link of the 3-sphere has a vector field without zeros on the sphere that is tangent to
it.  For the links `K♮` and `K♯` this is the field that orients the moduli spaces. -/
theorem nonempty_tangentField
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Nonempty (TangentField K) := by
  let Γ : Fin n → ℝ → ℍ[ℝ] := fun i t => toQuaternion (K i t : EuclideanSpace ℝ (Fin 4))
  let L := Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv
  have hK : ∀ i, ContDiff ℝ ∞ fun t => (K i t : EuclideanSpace ℝ (Fin 4)) := fun i =>
    (contMDiff_coe_sphere.comp (K.contMDiff i)).contDiff
  have hΓ : ∀ i, ContDiff ℝ ∞ (Γ i) := fun i => L.contDiff.comp (hK i)
  have hder : ∀ i t, deriv (Γ i) t =
      toQuaternion (deriv (fun u => (K i u : EuclideanSpace ℝ (Fin 4))) t) := fun i t =>
    (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hK i).differentiable (by simp) t).hasDerivAt).deriv
  have hne : ∀ i t, deriv (Γ i) t ≠ 0 := fun i t h => K.mfderiv_ne_zero i t <| by
    rw [hder] at h
    have h' : deriv (fun u => (K i u : EuclideanSpace ℝ (Fin 4))) t = 0 :=
      Quaternion.linearIsometryEquivTuple.symm.injective (h.trans (map_zero _).symm)
    have e := DFunLike.congr_fun
      (Manifold.mfderiv_coe_sphere_comp ((K.contMDiff i).mdifferentiableAt (by simp)
        (x := t))) (1 : ℝ)
    rw [fderiv_apply_one_eq_deriv, h'] at e
    refine ContinuousLinearMap.ext_ring ?_
    exact Manifold.injective_mfderiv_coe_sphere (K i t) (e.symm.trans (map_zero _).symm)
  have hper : ∀ i, Function.Periodic (Γ i) (2 * Real.pi) := fun i t => by
    simp only [Γ, K.periodic i t]
  have hinj : ∀ i j s t, Γ i s = Γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun i j s t h =>
      K.injective (Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective h))
  have hn : ∀ i t, ‖Γ i t‖ = 1 := fun i t =>
    (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 (K i t).2)
  have hd : ∀ i, ContDiff ℝ ∞ (deriv (Γ i)) := fun i => (contDiff_infty_iff_deriv.1 (hΓ i)).2
  let w : Fin n → ℝ → Fin 3 → ℝ := fun i t a => ⟪deriv (Γ i) t, Γ i t * imUnit a⟫
  have hw : ∀ i, ContDiff ℝ ∞ (w i) := fun i =>
    contDiff_pi.2 fun a => (hd i).inner ℝ ((hΓ i).mul contDiff_const)
  have hwper : ∀ i, Function.Periodic (w i) (2 * Real.pi) := fun i t => by
    funext a
    have hp : deriv (Γ i) (t + 2 * Real.pi) = deriv (Γ i) t := by
      rw [← deriv_comp_add_const, funext (hper i)]
    simp only [w, hper i t, hp]
  have htan : ∀ i t, ∑ a, w i t a • (Γ i t * imUnit a) = deriv (Γ i) t := fun i t => by
    refine sum_inner_smul_mul_imUnit (hn i t) ?_
    have h1 := ((hΓ i).differentiable (by simp) t).hasDerivAt
    have h2 := h1.inner ℝ h1
    rw [show (fun s => ⟪Γ i s, Γ i s⟫) = fun _ => (1 : ℝ) from funext fun s => by
      rw [real_inner_self_eq_norm_sq, hn, one_pow]] at h2
    have h3 := h2.unique (hasDerivAt_const t (1 : ℝ))
    rw [real_inner_comm (Γ i t) (deriv (Γ i) t)] at h3
    linarith
  have hw0 : ∀ i t, w i t ≠ 0 := fun i t h => hne i t <| by simpa [h] using (htan i t).symm
  obtain ⟨W, hW, hWΓ⟩ := Knot.exists_contDiff_eq_on_curves hΓ hper hinj hne hw hwper
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → ℝ,
      e ∉ (⋃ i, range fun p : ℝ × ℝ => p.1 • w i p.2) ∪ {0} := by
    have hle : dimH ((⋃ i, range fun p : ℝ × ℝ => p.1 • w i p.2) ∪ {0}) ≤ 2 := by
      rw [dimH_union, dimH_singleton, dimH_iUnion, max_le_iff]
      refine ⟨iSup_le fun i => (((contDiff_fst.smul ((hw i).comp contDiff_snd)).of_le
        (by simp)).dimH_range_le).trans ?_, zero_le⟩
      simp
    exact (dense_compl_of_dimH_lt_finrank (hle.trans_lt (by simp; norm_num))).nonempty
  let N : Set ℍ[ℝ] := {x | LinearIndependent ℝ ![W x, e]}
  have hN : IsOpen N := isOpen_setOfPred_linearIndependent.preimage
    (continuous_pi fun a => by fin_cases a <;> simp [hW.continuous, continuous_const])
  have hlink : IsClosed (⋃ i, range (Γ i)) := isClosed_iUnion_of_finite fun i =>
    ((hper i).compact_of_continuous Real.two_pi_pos.ne' (hΓ i).continuous).isClosed
  have hsub : ⋃ i, range (Γ i) ⊆ N := by
    intro x hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    show LinearIndependent ℝ ![W (Γ i t), e]
    rw [hWΓ, LinearIndependent.pair_iff' (hw0 i t)]
    exact fun c hc => he (Or.inl (mem_iUnion.2 ⟨i, (c, t), hc⟩))
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℍ[ℝ]) (n := ⊤)
    hN.isClosed_compl hlink (disjoint_compl_left_iff_subset.2 hsub)
  let v : Fin 3 → ℍ[ℝ] → ℝ := fun a x => φ x * W x a + (1 - φ x) * e a
  have hv : ∀ a, ContDiff ℝ ∞ (v a) := fun a =>
    (φ.contMDiff.contDiff.mul (contDiff_pi.1 hW a)).add
      ((contDiff_const.sub φ.contMDiff.contDiff).mul contDiff_const)
  refine ⟨TangentField.ofComponents v (fun a => .of_contDiff (hv a) subset_rfl) ?_ ?_⟩
  · intro q _
    by_contra hz
    push Not at hz
    have hz' : φ q • W q + (1 - φ q) • e = 0 := funext fun a => by simpa [v] using hz a
    by_cases hqN : q ∈ N
    · obtain ⟨h1, h2⟩ := (LinearIndependent.pair_iff.1 hqN) _ _ hz'
      linarith
    · rw [show φ q = 0 from hφ0 hqN] at hz'
      exact he (Or.inr (by simpa using hz'))
  · intro i t
    refine ⟨1, ?_⟩
    rw [one_smul, ← hder]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (htan i t)
    have hφt : φ (Γ i t) = 1 := hφ1 (mem_iUnion.2 ⟨i, t, rfl⟩)
    show (φ (Γ i t) * W (Γ i t) a + (1 - φ (Γ i t)) * e a) • _ = _
    rw [hφt, hWΓ]
    simp [Γ]

end SingularInstanton
