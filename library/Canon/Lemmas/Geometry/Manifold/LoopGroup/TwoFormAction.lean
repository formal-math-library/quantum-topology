/-
Gauge invariance of the two-form on Sobolev connections and its contraction with gauge directions.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PathDerivative

/-!
# The two-form and the gauge action

The two-form on connections is invariant under all loops of class `H^s` in the group, and its
contraction with the gauge direction of `ξ` is `-⟨·, ξ⟩ + ½ B (ξ(0), θ + θ̄)` pulled back by the
holonomy.

## Main definitions

* `LoopGauge.conjLie`: conjugation of functions with values in the Lie algebra.

## Main results

* `LoopGauge.connForm_act`: invariance.
* `LoopGauge.connForm_infAct`: the contraction.
-/

open Filter Function Topology Set MeasureTheory SobolevCircle QuasiHamiltonian
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {s t : ℝ} {𝔤 : Submodule ℝ A}

/-- Conjugation by a loop of functions with values in the Lie algebra. -/
def conjLie (hs : 1 / 2 < s) (ht : |t| ≤ s) (u : Vec A s) : Vec 𝔤 t →L[ℝ] Vec 𝔤 t :=
  (Vec.map (WittenVolume.proj 𝔤)).comp ((conjVec hs ht u).comp (Vec.map 𝔤.subtypeL))

/-- Functions with values in the Lie algebra are determined by their images. -/
theorem map_subtype_injective : Injective (Vec.map 𝔤.subtypeL : Vec 𝔤 t → Vec A t) :=
  LeftInverse.injective (g := Vec.map (WittenVolume.proj 𝔤)) fun a => by
    rw [Vec.map_map]
    exact Vec.map_eq_self (fun Y => WittenVolume.proj_apply 𝔤 Y) a

/-- Conjugation by the adjoint undoes conjugation. -/
theorem conjVec_star_conjVec (hs : 1 / 2 < s) {u : Vec A s}
    (hu : ∀ x : AddCircle (1 : ℝ), Vec.vals hs u x ∈ unitary A) (w : Vec A (s - 1)) :
    conjVec hs (abs_sub_one_le hs) (Vec.map (starMap A) u)
      (conjVec hs (abs_sub_one_le hs) u w) = w := by
  refine congrFun (Vec.eq_of_forall_incl
    (F := fun w => conjVec hs (abs_sub_one_le hs) (Vec.map (starMap A) u)
      (conjVec hs (abs_sub_one_le hs) u w)) (G := fun w => w)
    ((conjVec hs _ _).continuous.comp (conjVec hs _ _).continuous) continuous_id
    (sub_le_self s zero_le_one) fun w => ?_) w
  rw [← incl_conjVec, ← incl_conjVec]
  refine congrArg _ (Vec.ext_vals (T := 1) hs fun x => ?_)
  simp only [vals_conjVec, Vec.vals_map, starMap_apply, star_star, ← mul_assoc,
    (Unitary.mem_iff.1 (hu x)).1, one_mul]
  simp [mul_assoc, (Unitary.mem_iff.1 (hu x)).1]

/-- The pairing is invariant under conjugation by loops that keep the form. -/
theorem pairing_conjVec (B : A →L[ℝ] A →L[ℝ] ℝ) (hs : 1 / 2 < s) {u : Vec A s}
    (hB : ∀ (x : AddCircle (1 : ℝ)) c d,
      B (Vec.vals hs u x * c * star (Vec.vals hs u x))
        (Vec.vals hs u x * d * star (Vec.vals hs u x)) = B c d)
    (v : Vec A s) (w : Vec A (s - 1)) :
    pairing B hs (conjVec hs (abs_self_le hs) u v) (conjVec hs (abs_sub_one_le hs) u w) =
      pairing B hs v w := by
  have hts : s - 1 ≤ s := sub_le_self s zero_le_one
  refine congrFun (Vec.eq_of_forall_incl
    (F := fun w => pairing B hs (conjVec hs (abs_self_le hs) u v)
      (conjVec hs (abs_sub_one_le hs) u w)) (G := fun w => pairing B hs v w)
    ((pairing B hs _).continuous.comp (conjVec hs _ u).continuous) (pairing B hs v).continuous
    hts fun w => ?_) w
  rw [← incl_conjVec, pairing_apply, pairing_apply,
    ← Vec.incl_bilin B hs (abs_sub_one_le hs) (abs_self_le hs) hts,
    ← Vec.incl_bilin B hs (abs_sub_one_le hs) (abs_self_le hs) hts]
  refine congrArg (fun z => Vec.mean (Vec.incl hts z)) (Vec.ext_vals (T := 1) hs fun x => ?_)
  simp [hB]

omit [FiniteDimensional ℝ A] in
/-- The form of a path is unchanged when all data are conjugated by one element that keeps the
form. -/
theorem pathForm_eq_of_conj (B : A →L[ℝ] A →L[ℝ] ℝ) {k : A}
    (hk : ∀ c d, B (k * c * star k) (k * d * star k) = B c d)
    {h h' f f' g g' : C(Icc (0 : ℝ) 1, A)}
    (hf : ∀ t, pathConj h' f' t = k * pathConj h f t * star k)
    (hg : ∀ t, pathConj h' g' t = k * pathConj h g t * star k) :
    pathForm B h' f' g' = pathForm B h f g := by
  let L : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A k).comp
    ((ContinuousLinearMap.mul ℝ A).flip (star k))
  have hL : ∀ c, L c = k * c * star k := fun c => (mul_assoc k c (star k)).symm
  have hext : ∀ {p p' : C(Icc (0 : ℝ) 1, A)}, (∀ t, p' t = k * p t * star k) → ∀ u,
      IccExtend zero_le_one p' u = L (IccExtend zero_le_one p u) := fun hp u => by
    rw [hL, IccExtend, IccExtend, comp_apply, comp_apply, hp]
  have hprim : ∀ {p p' : C(Icc (0 : ℝ) 1, A)}, (∀ t, p' t = k * p t * star k) → ∀ t,
      pathPrimitive p' t = k * pathPrimitive p t * star k := fun {p p'} hp t => by
    rw [← hL, pathPrimitive_apply, pathPrimitive_apply,
      ← L.intervalIntegral_comp_comm (p.continuous.Icc_extend'.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun u _ => hext hp u
  rw [pathForm_apply, pathForm_apply, pathPairing_apply, pathPairing_apply, pathPairing_apply,
    pathPairing_apply]
  refine congrArg (2⁻¹ * ·) (congrArg₂ (· - ·) ?_ ?_) <;>
    refine intervalIntegral.integral_congr fun u _ => ?_
  · simp only [hext (hprim hf) u, hext hg u, hL, hk]
  · simp only [hext (hprim hg) u, hext hf u, hL, hk]

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {ι : G →* A}
  (hι : Continuous ι) (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary A)
  (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
include hu h𝔤

omit [TopologicalSpace G] [CompactSpace G] in
/-- Conjugates of functions with values in the Lie algebra. -/
theorem map_conjLie (hs : 1 / 2 < s) {u : Vec A s}
    (hur : ∀ x : AddCircle (1 : ℝ), Vec.vals hs u x ∈ Set.range ι) (v : Vec 𝔤 s) :
    Vec.map 𝔤.subtypeL (conjLie hs (abs_self_le hs) u v) =
      conjVec hs (abs_self_le hs) u (Vec.map 𝔤.subtypeL v) := by
  refine Vec.ext_vals (T := 1) hs fun x => ?_
  obtain ⟨g, hg⟩ := hur x
  simp only [conjLie, ContinuousLinearMap.comp_apply, Vec.vals_map, vals_conjVec, ← hg,
    Submodule.subtypeL_apply]
  exact congrArg Subtype.val (WittenVolume.proj_apply 𝔤
    ⟨_, conj_mem hu h𝔤 g (Vec.vals (T := 1) hs v x).2⟩)

omit [TopologicalSpace G] [CompactSpace G] in
/-- Conjugates of connections with values in the Lie algebra. -/
theorem map_conjLie_sub_one (hs : 1 / 2 < s) {u : Vec A s}
    (hur : ∀ x : AddCircle (1 : ℝ), Vec.vals hs u x ∈ Set.range ι) (v : Vec 𝔤 (s - 1)) :
    Vec.map 𝔤.subtypeL (conjLie hs (abs_sub_one_le hs) u v) =
      conjVec hs (abs_sub_one_le hs) u (Vec.map 𝔤.subtypeL v) := by
  refine congrFun (Vec.eq_of_forall_incl
    (F := fun v : Vec 𝔤 (s - 1) => Vec.map 𝔤.subtypeL (conjLie hs (abs_sub_one_le hs) u v))
    (G := fun v : Vec 𝔤 (s - 1) => conjVec hs (abs_sub_one_le hs) u (Vec.map 𝔤.subtypeL v))
    ((Vec.map _).continuous.comp (conjLie hs _ u).continuous)
    ((conjVec hs _ u).continuous.comp (Vec.map _).continuous)
    (sub_le_self s zero_le_one) fun v => ?_) v
  rw [← Vec.incl_map, ← incl_conjVec, ← map_conjLie hu h𝔤 hs hur, conjLie, conjLie,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← Vec.incl_map,
    ← incl_conjVec, ← Vec.incl_map, ← Vec.incl_map]

omit [TopologicalSpace G] [CompactSpace G] in
/-- The conjugate of a splitting splits at the transformed connection. -/
theorem splitMap_conjLie (hs : 1 / 2 < s) {u : Vec A s}
    (hur : ∀ x : AddCircle (1 : ℝ), Vec.vals hs u x ∈ Set.range ι) {a a' : Vec 𝔤 (s - 1)}
    (ha' : Vec.map 𝔤.subtypeL a' = act 1 hs u (Vec.map 𝔤.subtypeL a))
    (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s) (p : Vec 𝔤 s × 𝔤) :
    splitMap hs a' ((conjLie hs (abs_self_le hs) u).comp Ψ)
        (conjLie hs (abs_self_le hs) u p.1, p.2) =
      (conjLie hs (abs_sub_one_le hs) u (splitMap hs a Ψ p).1,
        WittenVolume.proj 𝔤 (Vec.vals hs u (0 : AddCircle (1 : ℝ)) *
          (splitMap hs a Ψ p).2 * star (Vec.vals hs u (0 : AddCircle (1 : ℝ))))) := by
  have huu : ∀ x : AddCircle (1 : ℝ), Vec.vals hs u x ∈ unitary A := fun x => by
    obtain ⟨g, hg⟩ := hur x
    exact hg ▸ hu g
  refine Prod.ext (map_subtype_injective ?_) (Subtype.ext ?_)
  · simp only [splitMap_apply]
    have hts : s - 1 ≤ s := sub_le_self s zero_le_one
    rw [map_add, map_add, map_proj_infAct hu h𝔤, Vec.map_map (L' := WittenVolume.proj 𝔤),
      Vec.map_eq_self (fun Y => WittenVolume.proj_apply 𝔤 Y), map_conjLie hu h𝔤 hs hur,
      ContinuousLinearMap.comp_apply, ← Vec.incl_map, map_conjLie hu h𝔤 hs hur, incl_conjVec,
      Vec.incl_map, ha', map_conjLie_sub_one hu h𝔤 hs hur, map_add, map_add, map_add,
      map_proj_infAct hu h𝔤, Vec.map_map (L' := WittenVolume.proj 𝔤),
      Vec.map_eq_self (fun Y => WittenVolume.proj_apply 𝔤 Y)]
    exact congrArg (· + _) (infAct_act huu _ (map_star_subtype hu h𝔤 p.1))
  · have h := congrArg (fun z => Vec.vals hs z (0 : AddCircle (1 : ℝ)))
      (map_conjLie hu h𝔤 hs hur p.1)
    obtain ⟨g, hg⟩ := hur 0
    simp only [splitMap_apply]
    rw [← hg, show ((WittenVolume.proj 𝔤
        (ι g * (Vec.vals hs p.1 (0 : AddCircle (1 : ℝ)) : A) * star (ι g)) : 𝔤) : A) =
      ι g * (Vec.vals hs p.1 (0 : AddCircle (1 : ℝ)) : A) * star (ι g) from congrArg Subtype.val
        (WittenVolume.proj_apply 𝔤 ⟨_, conj_mem hu h𝔤 g (Subtype.prop _)⟩), hg]
    simpa using h

omit [TopologicalSpace G] [CompactSpace G] in
/-- Conjugation by a loop in the group is bijective on functions and on connections. -/
theorem bijective_conjLie (hs : 1 / 2 < s) {u : Vec A s}
    (hur : ∀ x : AddCircle (1 : ℝ), Vec.vals hs u x ∈ Set.range ι) :
    Bijective (conjLie hs (abs_self_le hs) u : Vec 𝔤 s → Vec 𝔤 s) ∧
      Bijective (conjLie hs (abs_sub_one_le hs) u : Vec 𝔤 (s - 1) → Vec 𝔤 (s - 1)) := by
  set us := Vec.map (starMap A) u
  have husr : ∀ x : AddCircle (1 : ℝ), Vec.vals hs us x ∈ Set.range ι := fun x => by
    obtain ⟨g, hg⟩ := hur x
    exact ⟨g⁻¹, by simp [us, ← hg, star_apply_eq_inv hu]⟩
  have huu : ∀ {u : Vec A s}, (∀ x : AddCircle (1 : ℝ), Vec.vals hs u x ∈ Set.range ι) →
      ∀ x : AddCircle (1 : ℝ), Vec.vals hs u x ∈ unitary A := fun h x => by
    obtain ⟨g, hg⟩ := h x
    exact hg ▸ hu g
  have hss : Vec.map (starMap A) us = u := Vec.ext_vals (T := 1) hs fun x => by simp [us]
  have h₁ : ∀ {u v : Vec A s}, (∀ x : AddCircle (1 : ℝ), Vec.vals hs u x ∈ Set.range ι) →
      (∀ x : AddCircle (1 : ℝ), Vec.vals hs v x ∈ Set.range ι) → Vec.map (starMap A) u = v →
      ∀ w : Vec 𝔤 s, conjLie hs (abs_self_le hs) v (conjLie hs (abs_self_le hs) u w) = w :=
    fun {u v} hu' hv' e w => map_subtype_injective <| Vec.ext_vals (T := 1) hs fun x => by
      rw [map_conjLie hu h𝔤 hs hv', vals_conjVec, map_conjLie hu h𝔤 hs hu', vals_conjVec, ← e,
        Vec.vals_map, starMap_apply, star_star]
      simp only [← mul_assoc, (Unitary.mem_iff.1 (huu hu' x)).1, one_mul]
      rw [mul_assoc, (Unitary.mem_iff.1 (huu hu' x)).1, mul_one]
  have h₂ : ∀ {u v : Vec A s}, (∀ x : AddCircle (1 : ℝ), Vec.vals hs u x ∈ Set.range ι) →
      (∀ x : AddCircle (1 : ℝ), Vec.vals hs v x ∈ Set.range ι) → Vec.map (starMap A) u = v →
      ∀ w : Vec 𝔤 (s - 1),
        conjLie hs (abs_sub_one_le hs) v (conjLie hs (abs_sub_one_le hs) u w) = w :=
    fun {u v} hu' hv' e w => map_subtype_injective <| by
      rw [map_conjLie_sub_one hu h𝔤 hs hv', map_conjLie_sub_one hu h𝔤 hs hu', ← e,
        conjVec_star_conjVec hs (huu hu')]
  exact ⟨⟨LeftInverse.injective (h₁ hur husr rfl), RightInverse.surjective (h₁ husr hur hss)⟩,
    LeftInverse.injective (h₂ hur husr rfl), RightInverse.surjective (h₂ husr hur hss)⟩

include hι hinj
variable {B : A →L[ℝ] A →L[ℝ] ℝ} (hBs : ∀ c d, B c d = B d c)
  (hBinf : ∀ X ∈ 𝔤, ∀ c d, B (commutatorMap A X c) d + B c (commutatorMap A X d) = 0)
  (hBinv : ∀ g c d, B (ι g * c * star (ι g)) (ι g * d * star (ι g)) = B c d)
include hBs hBinf hBinv

/-- **Invariance** under loops in the group. -/
theorem connForm_act (hs : 1 / 2 < s) {u : Vec A s}
    (hur : ∀ x : AddCircle (1 : ℝ), Vec.vals hs u x ∈ Set.range ι) {a a' : Vec 𝔤 (s - 1)}
    (ha' : Vec.map 𝔤.subtypeL a' = act 1 hs u (Vec.map 𝔤.subtypeL a)) (α β : Vec 𝔤 (s - 1)) :
    connForm B hs a' (conjLie hs (abs_sub_one_le hs) u α) (conjLie hs (abs_sub_one_le hs) u β) =
      connForm B hs a α β := by
  obtain ⟨Ψ, hΨ⟩ := exists_isInvertible_splitMap hι hu h𝔤 hs a
  obtain ⟨g₀, hg₀⟩ := hur 0
  have huu : ∀ x : AddCircle (1 : ℝ), Vec.vals hs u x ∈ unitary A := fun x => by
    obtain ⟨g, hg⟩ := hur x
    exact hg ▸ hu g
  set C := conjLie (𝔤 := 𝔤) hs (abs_self_le hs) u
  set C' := conjLie (𝔤 := 𝔤) hs (abs_sub_one_le hs) u
  set R : 𝔤 → 𝔤 := fun X => WittenVolume.proj 𝔤 (Vec.vals hs u (0 : AddCircle (1 : ℝ)) *
    X * star (Vec.vals hs u (0 : AddCircle (1 : ℝ))))
  have hR : ∀ X : 𝔤, (R X : A) = ι g₀ * X * star (ι g₀) := fun X => by
    simp only [R, ← hg₀]
    exact congrArg Subtype.val (WittenVolume.proj_apply 𝔤 ⟨_, conj_mem hu h𝔤 g₀ X.2⟩)
  have hRb : Bijective R := by
    refine ⟨fun X Y h => Subtype.ext ?_, fun Y => ⟨WittenVolume.proj 𝔤 (star (ι g₀) * Y * ι g₀),
      Subtype.ext ?_⟩⟩
    · have h' := congrArg (fun Z : 𝔤 => star (ι g₀) * Z * ι g₀) h
      simp only [hR, ← mul_assoc, (Unitary.mem_iff.1 (hu g₀)).1, one_mul] at h'
      simpa [mul_assoc, (Unitary.mem_iff.1 (hu g₀)).1] using h'
    · have hm : star (ι g₀) * (Y : A) * ι g₀ ∈ 𝔤 := by
        simpa [star_apply_eq_inv hu] using conj_mem hu h𝔤 g₀⁻¹ Y.2
      rw [hR, show ((WittenVolume.proj 𝔤 (star (ι g₀) * Y * ι g₀) : 𝔤) : A) =
        star (ι g₀) * Y * ι g₀ from congrArg Subtype.val (WittenVolume.proj_apply 𝔤 ⟨_, hm⟩)]
      simp only [← mul_assoc, (Unitary.mem_iff.1 (hu g₀)).2, one_mul]
      rw [mul_assoc, (Unitary.mem_iff.1 (hu g₀)).2, mul_one]
  have hM : ∀ p, splitMap hs a' (C.comp Ψ) (C p.1, p.2) =
      (C' (splitMap hs a Ψ p).1, R (splitMap hs a Ψ p).2) :=
    fun p => splitMap_conjLie hu h𝔤 hs hur ha' Ψ p
  obtain ⟨e, he⟩ := hΨ
  have hbij : Bijective (splitMap hs a' (C.comp Ψ)) := by
    have h : Bijective fun p : Vec 𝔤 s × 𝔤 => splitMap hs a' (C.comp Ψ) (C p.1, p.2) := by
      simp only [hM]
      rw [← he]
      exact ((bijective_conjLie hu h𝔤 hs hur).2.prodMap hRb).comp e.bijective
    exact (Bijective.of_comp_iff _
      ((bijective_conjLie hu h𝔤 hs hur).1.prodMap bijective_id)).1 h
  have hΨ' : (splitMap hs a' (C.comp Ψ)).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hbij.1)
      (LinearMap.range_eq_top.2 hbij.2), ContinuousLinearMap.ext fun _ => rfl⟩
  have hdir : ∀ γ, ∃ p : Vec 𝔤 s × 𝔤, (splitMap hs a Ψ p).1 = γ ∧
      Vec.vals hs p.1 (0 : AddCircle (1 : ℝ)) = 0 ∧
      (splitMap hs a' (C.comp Ψ) (C p.1, p.2)).1 = C' γ ∧
      Vec.vals hs (C p.1) (0 : AddCircle (1 : ℝ)) = 0 := fun γ => by
    have hp := congrArg (fun q => q) (e.apply_symm_apply (γ, 0))
    rw [← ContinuousLinearEquiv.coe_coe, he] at hp
    refine ⟨e.symm (γ, 0), congrArg Prod.fst hp, congrArg Prod.snd hp, ?_, ?_⟩
    · rw [hM, hp]
    · have h := congrArg Prod.snd (hM (e.symm (γ, 0)))
      rw [hp] at h
      simpa [R, splitMap_apply] using h
  obtain ⟨p, rfl, hp0, hp', hp0'⟩ := hdir α
  obtain ⟨q, rfl, hq0, hq', hq0'⟩ := hdir β
  rw [← hp', ← hq',
    connForm_splitMap hι hinj hu h𝔤 hBs hBinf hBinv hs hΨ' (p := (C p.1, p.2))
      (q := (C q.1, q.2)) hp0' hq0',
    connForm_splitMap hι hinj hu h𝔤 hBs hBinf hBinv hs ⟨e, he⟩ hp0 hq0, splitForm_apply,
    splitForm_apply]
  have hB : ∀ (x : AddCircle (1 : ℝ)) c d, B (Vec.vals hs u x * c * star (Vec.vals hs u x))
      (Vec.vals hs u x * d * star (Vec.vals hs u x)) = B c d := fun x c d => by
    obtain ⟨g, hg⟩ := hur x
    exact hg ▸ hBinv g c d
  refine congrArg₂ (· + ·) ?_ (pathForm_eq_of_conj B (k := Vec.vals hs u (0 : AddCircle (1 : ℝ)))
    (hB 0) (fun t => ?_) fun t => ?_)
  · simp only [slicePairing, ← pairing_apply, ha', ContinuousLinearMap.comp_apply,
      map_conjLie hu h𝔤 hs hur, C]
    rw [show infAct 1 hs (act 1 hs u (Vec.map 𝔤.subtypeL a))
        (conjVec hs (abs_self_le hs) u (Vec.map 𝔤.subtypeL q.1)) =
      conjVec hs (abs_sub_one_le hs) u (infAct 1 hs (Vec.map 𝔤.subtypeL a)
        (Vec.map 𝔤.subtypeL q.1)) from infAct_act huu _ (map_star_subtype hu h𝔤 q.1)]
    simp only [← Vec.incl_map, map_conjLie hu h𝔤 hs hur, incl_conjVec, pairing_conjVec B hs hB]
  all_goals
    simp only [pathConj_apply, transportPath_apply, pathVals_apply, ha', C,
      transport_act huu (map_star_subtype hu h𝔤 a), ContinuousLinearMap.comp_apply,
      map_conjLie hu h𝔤 hs hur, vals_conjVec, star_mul, star_star]
    simp only [mul_assoc, ← mul_assoc (star (Vec.vals hs u ((t : ℝ) : AddCircle (1 : ℝ))))
      (Vec.vals hs u ((t : ℝ) : AddCircle (1 : ℝ))), (Unitary.mem_iff.1 (huu _)).1, one_mul]

/-- The contraction for smoother data. -/
theorem connForm_infAct_incl (hs : 1 / 2 < s) (b α : Vec 𝔤 s) (ξ : Vec 𝔤 (s + 1)) :
    connForm B hs (Vec.incl (sub_le_self s zero_le_one) b) (Vec.map (WittenVolume.proj 𝔤)
        (infAct 1 hs (Vec.map 𝔤.subtypeL (Vec.incl (sub_le_self s zero_le_one) b))
          (Vec.map 𝔤.subtypeL (Vec.incl (le_add_of_nonneg_right zero_le_one) ξ))))
        (Vec.incl (sub_le_self s zero_le_one) α) =
      -pairing B hs (Vec.map 𝔤.subtypeL (Vec.incl (le_add_of_nonneg_right zero_le_one) ξ))
          (Vec.map 𝔤.subtypeL (Vec.incl (sub_le_self s zero_le_one) α)) +
        2⁻¹ * B (Vec.vals hs (Vec.incl (le_add_of_nonneg_right zero_le_one) ξ)
            (0 : AddCircle (1 : ℝ)) : A)
          (fderiv ℝ (transportPath hs) (Vec.incl (sub_le_self s zero_le_one) b)
              (Vec.incl (sub_le_self s zero_le_one) α) 1 *
              star (transportPath hs (Vec.incl (sub_le_self s zero_le_one) b) 1) +
            star (transportPath hs (Vec.incl (sub_le_self s zero_le_one) b) 1) *
              fderiv ℝ (transportPath hs) (Vec.incl (sub_le_self s zero_le_one) b)
                (Vec.incl (sub_le_self s zero_le_one) α) 1) := by
  have hts : s - 1 ≤ s := sub_le_self s zero_le_one
  have hsr : s ≤ s + 1 := le_add_of_nonneg_right zero_le_one
  have hr : 1 / 2 < s + 1 := by linarith
  have hr1 : 1 / 2 < s + 1 - 1 := by linarith
  have hcast : s ≤ s + 1 - 1 := le_of_eq (by ring)
  set ξA := Vec.map 𝔤.subtypeL ξ
  set bA := Vec.map 𝔤.subtypeL b
  set ξs := Vec.incl hsr ξA
  set γA := Vec.bilin (mulMap A).flip hs (abs_self_le hs) (Vec.map (starMap A) ξs) bA +
    Vec.bilin (mulMap A) hs (abs_self_le hs) ξs bA - Vec.incl hcast (Vec.deriv 1 ξA)
  have hinf : infAct 1 hs (Vec.map 𝔤.subtypeL (Vec.incl hts b))
      (Vec.map 𝔤.subtypeL (Vec.incl hsr ξ)) = Vec.incl hts γA := by
    rw [← Vec.incl_map, ← Vec.incl_map, infAct_apply,
      ← Vec.incl_bilin _ hs (abs_sub_one_le hs) (abs_self_le hs) hts,
      ← Vec.incl_bilin _ hs (abs_sub_one_le hs) (abs_self_le hs) hts, Vec.deriv_incl 1 hsr,
      map_sub, map_add, Vec.incl_incl]
  set γ := Vec.map (WittenVolume.proj 𝔤) γA
  have hγ : Vec.map 𝔤.subtypeL γ = γA := Vec.incl_injective hts (by
    rw [Vec.incl_map, Vec.incl_map, ← hinf, map_proj_infAct hu h𝔤])
  rw [hinf, ← Vec.incl_map, connForm_incl hι hinj hu h𝔤 hBs hBinf hBinv hs b γ α, hγ,
    fderiv_transportPath_incl hι hinj hu h𝔤 hs b α]
  set H : ℝ → A := transport 1 hs (Vec.map 𝔤.subtypeL (Vec.incl hts b))
  have hHd : ∀ t, HasDerivAt H (H t * Vec.vals hs bA (t : AddCircle (1 : ℝ))) t := fun t => by
    simp only [H, ← Vec.incl_map]
    exact hasDerivAt_transport_incl hs bA (map_star_subtype hu h𝔤 b) t
  have hHu : ∀ t, H t ∈ unitary A := transport_mem_unitary hs _
  have hHr : ∀ t, H t ∈ Set.range ι := fun t => by
    obtain ⟨g, hg⟩ := transport_subtype_mem (T := 1) hι hu h𝔤 hs (Vec.incl hts b) t
    exact ⟨g, hg.symm⟩
  have hB : ∀ t c d, B (H t * c * star (H t)) (H t * d * star (H t)) = B c d := fun t c d => by
    obtain ⟨g, hg⟩ := hHr t
    exact hg ▸ hBinv g c d
  have hb : ∀ t : ℝ, star (Vec.vals (T := 1) hs bA t) = -Vec.vals (T := 1) hs bA t := fun t => by
    simpa [bA] using star_eq_neg_of_mem hu h𝔤 (Vec.vals (T := 1) hs b _).2
  have hv : ∀ (v : Vec A s), Continuous fun t : ℝ => Vec.vals (T := 1) hs v t := fun v =>
    (map_continuous _).comp (AddCircle.continuous_mk' 1)
  have hξd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Vec.vals (T := 1) hs ξs t)
      (Vec.vals hs (Vec.incl hcast (Vec.deriv 1 ξA)) (t : AddCircle (1 : ℝ))) t := fun t => by
    refine ((Vec.hasDerivAt_vals hr1 hr ξA t).congr_of_eventuallyEq
      (Eventually.of_forall fun z => Vec.vals_incl hs hr hsr ξA _)).congr_deriv ?_
    rw [Vec.vals_incl hs hr1]
    rfl
  have hξs : ∀ t : ℝ, star (Vec.vals (T := 1) hs ξs t) = -Vec.vals (T := 1) hs ξs t := fun t => by
    simpa [ξs, ξA, Vec.vals_incl hs hr] using
      star_eq_neg_of_mem hu h𝔤 (Vec.vals (T := 1) hr ξ (t : AddCircle (1 : ℝ))).2
  have hγt : ∀ t : ℝ, Vec.vals hs γA (t : AddCircle (1 : ℝ)) =
      commutatorMap A (Vec.vals (T := 1) hs ξs t) (Vec.vals (T := 1) hs bA t) -
        Vec.vals hs (Vec.incl hcast (Vec.deriv 1 ξA)) (t : AddCircle (1 : ℝ)) := fun t => by
    simp only [γA, map_sub, map_add, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      Vec.vals_bilin _ _ _ hs, Vec.vals_map, starMap_apply, hξs t, commutatorMap,
      _root_.sub_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', mul_neg]
    abel
  set ξ0 := Vec.vals (T := 1) hs ξs 0
  have hc : ∀ t : ℝ, HasDerivAt (fun r => star (H r) * ξ0 * H r)
      (-commutatorMap A (Vec.vals hs bA (t : AddCircle (1 : ℝ))) (star (H t) * ξ0 * H t)) t :=
    fun t => (hasDerivAt_star_mul_mul hb hHd (hasDerivAt_const t ξ0)).congr_deriv (by
      simp [commutatorMap])
  have hy := isVariation_integral hb hHu hHd (hv (Vec.map 𝔤.subtypeL α))
  have hz : IsVariation (commutatorMap A) (fun t : ℝ => Vec.vals (T := 1) hs bA t)
      (fun t : ℝ => commutatorMap A (Vec.vals (T := 1) hs ξs t) (Vec.vals (T := 1) hs bA t) -
        Vec.vals hs (Vec.incl hcast (Vec.deriv 1 ξA)) (t : AddCircle (1 : ℝ)))
      ((fun r => star (H r) * ξ0 * H r) - fun t : ℝ => Vec.vals (T := 1) hs ξs t) :=
    IsVariation.gaugeDirection (fun c d => by simp [commutatorMap]) (hv ξs).continuousOn
      (fun u _ => hξd u) (by simp [H, transport_zero, ξ0])
      (fun u _ => (hc u).continuousAt.continuousWithinAt) fun u _ => hc u
  rw [← loopTwoForm_eq_pathForm (a := fun t : ℝ => Vec.vals (T := 1) hs bA t) (h := H) hb hHd
      (by simpa only [← hγt] using hv γA) (hv (Vec.map 𝔤.subtypeL α))
      (fun t _ => hB t) hz hy (fun t => rfl) (fun t => hγt t) (fun t => rfl),
    loopTwoForm_gauge (fun c d => by simp [commutatorMap]) hBs
      (fun u c d => hBinf _ (by simp [bA]) c d) (hv bA).continuousOn
      (hv (Vec.map 𝔤.subtypeL α)).continuousOn hy (hv ξs).continuousOn
      (hv (Vec.incl hcast (Vec.deriv 1 ξA))).continuousOn (fun u _ => hξd u)
      (by simp [H, transport_zero, ξ0]) (fun u _ => (hc u).continuousAt.continuousWithinAt)
      fun u _ => hc u]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [pairing_apply, ← Vec.incl_map hts, ← Vec.incl_map hsr,
      ← Vec.incl_bilin B hs (abs_sub_one_le hs) (abs_self_le hs) hts,
      Vec.mean_incl, Vec.mean_bilin_eq_integral (T := 1) B hs hs, inv_one, one_smul]
    refine congrArg Neg.neg (intervalIntegral.integral_congr fun u _ => ?_)
    rw [hBs]
  · refine congrArg (2⁻¹ * ·) ?_
    have hξ1 : Vec.vals (T := 1) hs ξs ((1 : ℝ) : AddCircle (1 : ℝ)) = ξ0 := by
      rw [AddCircle.coe_period]
    have h0 : (Vec.vals hs (Vec.incl hsr ξ) (0 : AddCircle (1 : ℝ)) : A) = ξ0 := by
      simp [ξ0, ξs, ξA, Vec.incl_map]
    simp only [hξ1, h0, ContinuousMap.mul_apply, pathPrimitive_apply, transportPath_apply,
      show ((1 : Icc (0 : ℝ) 1) : ℝ) = 1 from rfl]
    set R := ∫ u in (0 : ℝ)..1, H u * Vec.vals (T := 1) hs (Vec.map 𝔤.subtypeL α) u * star (H u)
    have hR : (∫ u in (0 : ℝ)..1, IccExtend zero_le_one
        (pathConj (transportPath hs (Vec.incl hts b)) (pathVals hs (Vec.map 𝔤.subtypeL α))) u) =
        R := intervalIntegral.integral_congr fun u hu' => by
      rw [uIcc_of_le zero_le_one] at hu'
      rw [IccExtend_of_mem _ _ hu', pathConj_apply]
      rfl
    rw [hR, map_add, _root_.add_apply, map_add]
    have hH := Unitary.mem_iff.1 (hHu 1)
    refine congrArg₂ (· + ·) ?_ (by rw [mul_assoc])
    rw [← hB 1 (star (H 1) * ξ0 * H 1)]
    congr 1
    · refine congrArg B ?_
      simp only [← mul_assoc, hH.2, one_mul]
      rw [mul_assoc, hH.2, mul_one]
    · simp only [← mul_assoc, hH.2, one_mul, H]


/-- **The contraction with a gauge direction.** -/
theorem connForm_infAct (hs : 1 / 2 < s) (a α : Vec 𝔤 (s - 1)) (ξ : Vec 𝔤 s) :
    connForm B hs a (Vec.map (WittenVolume.proj 𝔤)
        (infAct 1 hs (Vec.map 𝔤.subtypeL a) (Vec.map 𝔤.subtypeL ξ))) α =
      -pairing B hs (Vec.map 𝔤.subtypeL ξ) (Vec.map 𝔤.subtypeL α) +
        2⁻¹ * B (Vec.vals hs ξ (0 : AddCircle (1 : ℝ)) : A)
          (fderiv ℝ (transportPath hs) a α 1 * star (transportPath hs a 1) +
            star (transportPath hs a 1) * fderiv ℝ (transportPath hs) a α 1) := by
  have hts : s - 1 ≤ s := sub_le_self s zero_le_one
  have hC := (contDiff_connForm hι hinj hu h𝔤 hBs hBinf hBinv hs).continuous
  have hT := contDiff_transportPath hι hinj hu h𝔤 hs
  have hI : Continuous fun a : Vec 𝔤 (s - 1) => infAct 1 hs (Vec.map 𝔤.subtypeL a) :=
    (contDiff_infAct hs).continuous.comp (Vec.map 𝔤.subtypeL).continuous
  have hev : ∀ t : Icc (0 : ℝ) 1, Continuous fun f : C(Icc (0 : ℝ) 1, A) => f t := fun t =>
    continuous_eval_const t
  have h₁ : ∀ b α : Vec 𝔤 s, ∀ ξ : Vec 𝔤 s,
      connForm B hs (Vec.incl hts b) (Vec.map (WittenVolume.proj 𝔤)
          (infAct 1 hs (Vec.map 𝔤.subtypeL (Vec.incl hts b)) (Vec.map 𝔤.subtypeL ξ)))
          (Vec.incl hts α) =
        -pairing B hs (Vec.map 𝔤.subtypeL ξ) (Vec.map 𝔤.subtypeL (Vec.incl hts α)) +
          2⁻¹ * B (Vec.vals hs ξ (0 : AddCircle (1 : ℝ)) : A)
            (fderiv ℝ (transportPath hs) (Vec.incl hts b) (Vec.incl hts α) 1 *
                star (transportPath hs (Vec.incl hts b) 1) +
              star (transportPath hs (Vec.incl hts b) 1) *
                fderiv ℝ (transportPath hs) (Vec.incl hts b) (Vec.incl hts α) 1) := by
    intro b α
    let L : Vec 𝔤 s →L[ℝ] ℝ := ((connForm B hs (Vec.incl hts b)).flip (Vec.incl hts α)).comp
      ((Vec.map (WittenVolume.proj 𝔤)).comp
        ((infAct 1 hs (Vec.map 𝔤.subtypeL (Vec.incl hts b))).comp (Vec.map 𝔤.subtypeL)))
    let R : Vec 𝔤 s →L[ℝ] ℝ :=
      -((pairing B hs).flip (Vec.map 𝔤.subtypeL (Vec.incl hts α))).comp (Vec.map 𝔤.subtypeL) +
        (2⁻¹ : ℝ) • (B.flip (fderiv ℝ (transportPath hs) (Vec.incl hts b) (Vec.incl hts α) 1 *
              star (transportPath hs (Vec.incl hts b) 1) +
            star (transportPath hs (Vec.incl hts b) 1) *
              fderiv ℝ (transportPath hs) (Vec.incl hts b) (Vec.incl hts α) 1)).comp
          (𝔤.subtypeL.comp ((ContinuousMap.evalCLM ℝ (0 : AddCircle (1 : ℝ))).comp (Vec.vals hs)))
    exact congrFun (Vec.eq_of_forall_incl (F := ⇑L) (G := ⇑R) L.continuous R.continuous
      (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1))
      fun ξ => connForm_infAct_incl hι hinj hu h𝔤 hBs hBinf hBinv hs b α ξ)
  have h₂ : ∀ (b : Vec 𝔤 s) (α : Vec 𝔤 (s - 1)),
      connForm B hs (Vec.incl hts b) (Vec.map (WittenVolume.proj 𝔤)
          (infAct 1 hs (Vec.map 𝔤.subtypeL (Vec.incl hts b)) (Vec.map 𝔤.subtypeL ξ))) α =
        -pairing B hs (Vec.map 𝔤.subtypeL ξ) (Vec.map 𝔤.subtypeL α) +
          2⁻¹ * B (Vec.vals hs ξ (0 : AddCircle (1 : ℝ)) : A)
            (fderiv ℝ (transportPath hs) (Vec.incl hts b) α 1 *
                star (transportPath hs (Vec.incl hts b) 1) +
              star (transportPath hs (Vec.incl hts b) 1) *
                fderiv ℝ (transportPath hs) (Vec.incl hts b) α 1) := by
    intro b
    let D : Vec 𝔤 (s - 1) →L[ℝ] A := (ContinuousMap.evalCLM ℝ (1 : Icc (0 : ℝ) 1)).comp
      (fderiv ℝ (transportPath hs) (Vec.incl hts b))
    let m := ContinuousLinearMap.mul ℝ A
    let R : Vec 𝔤 (s - 1) →L[ℝ] ℝ :=
      -(pairing B hs (Vec.map 𝔤.subtypeL ξ)).comp (Vec.map 𝔤.subtypeL) +
        (2⁻¹ : ℝ) • (B (Vec.vals hs ξ (0 : AddCircle (1 : ℝ)) : A)).comp
          ((m.flip (star (transportPath hs (Vec.incl hts b) 1))).comp D +
            (m (star (transportPath hs (Vec.incl hts b) 1))).comp D)
    let L : Vec 𝔤 (s - 1) →L[ℝ] ℝ := connForm B hs (Vec.incl hts b)
      (Vec.map (WittenVolume.proj 𝔤)
        (infAct 1 hs (Vec.map 𝔤.subtypeL (Vec.incl hts b)) (Vec.map 𝔤.subtypeL ξ)))
    exact congrFun (Vec.eq_of_forall_incl (F := ⇑L) (G := ⇑R) L.continuous R.continuous hts
      fun α => h₁ b α ξ)
  have hd : Continuous fun a => fderiv ℝ (transportPath hs) a α 1 :=
    (hev 1).comp ((hT.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hH : Continuous fun a => star (transportPath (𝔤 := 𝔤) hs a 1) :=
    ((hev 1).comp hT.continuous).star
  refine congrFun (Vec.eq_of_forall_incl
    (F := fun a : Vec 𝔤 (s - 1) => connForm B hs a (Vec.map (WittenVolume.proj 𝔤)
      (infAct 1 hs (Vec.map 𝔤.subtypeL a) (Vec.map 𝔤.subtypeL ξ))) α)
    (G := fun a : Vec 𝔤 (s - 1) => -pairing B hs (Vec.map 𝔤.subtypeL ξ) (Vec.map 𝔤.subtypeL α) +
      2⁻¹ * B (Vec.vals hs ξ (0 : AddCircle (1 : ℝ)) : A)
        (fderiv ℝ (transportPath hs) a α 1 * star (transportPath hs a 1) +
          star (transportPath hs a 1) * fderiv ℝ (transportPath hs) a α 1))
    ((hC.clm_apply ((Vec.map (WittenVolume.proj 𝔤)).continuous.comp
      (hI.clm_apply continuous_const))).clm_apply continuous_const)
    (continuous_const.add (continuous_const.mul ((B _).continuous.comp
      ((hd.mul hH).add (hH.mul hd))))) hts fun b => h₂ b α) a

end LoopGauge
