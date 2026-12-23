/-
Automorphisms of bundles over orbifolds which are gauge transformations over parts of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnPart
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerOver
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.StaticLines

/-!
# Inner automorphisms along a cylinder

On a cylinder in an orbifold an automorphism of a bundle is a path of automorphisms of the bundle
over the slice.  So it is conjugation with a section of length one over a part of the cylinder if it
is so over one slice.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_eq_conj_slice`: automorphisms along the lines.
* `FurtherProofs.Orbifold.QuaternionBundle.mem_innerOver_image`: **the condition spreads along the
  lines** of a cylinder.
* `FurtherProofs.Orbifold.QuaternionBundle.slice_mul_inv_mem_innerAutomorphisms`: the slices of an
  automorphism.
* `FurtherProofs.Orbifold.QuaternionBundle.slice_mem_innerOver`,
  `FurtherProofs.Orbifold.QuaternionBundle.mem_innerOver_iUnion`: slices and disjoint sets.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Real TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] {n : ℕ}
  {T : MetricFrame I M (n + 1)} {T' : MetricFrame J N n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {c : OpenPartialHomeomorph (ℝ × N) M}
  {m : ℝ × N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {A : Set ℝ} {s t : ℝ}

/-- **Along the lines of a cylinder** an automorphism changes by conjugation with a section. -/
theorem exists_eq_conj_slice (hc : F'.cylinder.IsCovered F.toMetricBundle c m)
    (hm : ∀ p q q', m p (q * q') = m p q * m p q') (hU : U ∈ F.automorphisms) (hA : IsOpen A)
    (hA' : A.OrdConnected) {O : Set N} (hO : IsOpen O) (hs : A ×ˢ O ⊆ c.source) (ht : t ∈ A) :
    ∃ g : ℝ × N → ℍ[ℝ], ∀ p ∈ A ×ˢ O, F'.cylinder.IsSmoothAt g p ∧ ‖g p‖ = 1 ∧
      ∀ q, (m p).symm (U (c p) (m p q)) =
        g p * (m (t, p.2)).symm (U (c (t, p.2)) (m (t, p.2) q)) * (g p)⁻¹ := by
  classical
  let P : Opens (ℝ × N) := ⟨A ×ˢ O, hA.prod hO⟩
  -- the points are moved to the slice at the time `t`
  let h (x : ℝ × P) : ℝ × N := (t + smoothTransition x.1 * (x.2.1.1 - t), x.2.1.2)
  have hh (x : ℝ × P) : h x ∈ c.source := hs ⟨hA'.convex.add_smul_sub_mem ht x.2.2.1
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, x.2.2.2⟩
  let V (x : ℝ × P) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (m (h x)).trans ((U (c (h x))).trans (m (h x)).symm)
  have hV : V ∈ (F'.cylinder.onPart P).cylinder.automorphisms := by
    refine exists_isBundleMap_one (fun x p q => (m (h x)).injective (by
      obtain ⟨b, hb⟩ := hU
      simp [V, hm, hb.map_mul])) fun x => ?_
    obtain ⟨s, hs, W, h1⟩ := exists_isCoveredLift_conj (F' := F'.cylinder) hc hU
      (fun _ _ => rfl) (hh x)
    let k (w : ℝ × coverOver (𝓘(ℝ, ℝ).prod J) P) : ℝ × Cover J N :=
      (t + smoothTransition w.1 * ((w.2.1 : ℝ × Cover J N).1 - t), (w.2.1 : ℝ × Cover J N).2)
    have hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) (𝓘(ℝ, ℝ).prod J) ∞ k := by
      have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) (𝓘(ℝ, ℝ).prod J) ∞
          fun w : ℝ × coverOver (𝓘(ℝ, ℝ).prod J) P => (w.2.1 : ℝ × Cover J N) :=
        contMDiff_subtype_val.comp contMDiff_snd
      exact ContMDiff.prodMk (contMDiff_const.add
        ((smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
          ((contMDiff_fst.comp h2).sub contMDiff_const))) (contMDiff_snd.comp h2)
    refine ⟨k ⁻¹' s, hs.preimage hk.continuous, W ∘ k, ⟨contMDiff_id.contMDiffOn,
      contMDiff_id.contMDiffOn, h1.lift_mem_source, rfl, fun _ => mem_univ _, fun _ => rfl,
        fun _ => Iff.rfl⟩, fun i l w hw hi hl => ?_, fun {w} hw hw' => ?_⟩
    · exact (h1.isCovered i l (k w) hw hi hl).comp w (hk w)
    · exact h1.apply_eq hw (hw'.imp (congrArg k) (And.intro (mem_univ _) ∘ And.right ∘ And.right))
  obtain ⟨u, hu, huV⟩ := exists_eq_conj_zero hV
  let g (p : ℝ × N) : ℍ[ℝ] := if hp : p ∈ P then u (1, ⟨p, hp⟩) else 1
  have hg (p : ℝ × N) (hp : p ∈ P) : g p = u (1, ⟨p, hp⟩) := dif_pos hp
  refine ⟨g, fun p hp => ⟨?_, ?_, fun q => ?_⟩⟩
  · have h1 := F'.cylinder.isIdentification_onPart (O := P)
      (j := P.openPartialHomeomorphSubtypeCoe ⟨⟨p, hp⟩⟩) fun _ _ => rfl
    exact (h1.isSmoothAt_comp_iff (f := g) (x := (⟨p, hp⟩ : P)) trivial).1
      (((hu.1.slice 1).isSmoothAt _).congr_of_eventuallyEq (.of_forall fun x => hg x.1 x.2))
  · rw [hg p hp, hu.2]
  · have h2 := huV 1 ⟨p, hp⟩ q
    simp only [V, h, smoothTransition.one, smoothTransition.zero] at h2
    simpa [hg p hp] using h2

/-- **The condition spreads along the lines of a cylinder**: an automorphism is conjugation with a
section of length one over a part of a cylinder if it is so over one slice. -/
theorem mem_innerOver_image (hc : F'.cylinder.IsCovered F.toMetricBundle c m)
    (hm : ∀ p q q', m p (q * q') = m p q * m p q') (hU : U ∈ F.automorphisms) (hA : IsOpen A)
    (hA' : A.OrdConnected) {O : Set N} (hO : IsOpen O) (hs : A ×ˢ O ⊆ c.source) (ht : t ∈ A)
    {v : N → ℍ[ℝ]} (hv : ∀ y ∈ O, F'.IsSmoothAt v y ∧ ‖v y‖ = 1 ∧
      ∀ q, (m (t, y)).symm (U (c (t, y)) (m (t, y) q)) = v y * q * (v y)⁻¹) :
    U ∈ F.innerOver (c '' (A ×ˢ O)) := by
  obtain ⟨g, hg⟩ := exists_eq_conj_slice hc hm hU hA hA' hO hs ht
  refine ⟨hU, fun x => m (c.symm x) (g (c.symm x) * v (c.symm x).2), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hg p hp
  obtain ⟨h4, h5, h6⟩ := hv p.2 hp.2
  have h7 := c.left_inv (hs hp)
  have h8 : g p * v p.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [h2, h5])
  refine ⟨?_, ?_, fun q => ?_⟩
  · exact hc.symm.isFibreMap.isSmoothAt (s := fun p => g p * v p.2) (c.map_source (hs hp))
      (by rw [h7]; exact isSmoothAt_mul h1 h4.comp_snd)
  · simp [h7, h2, h5]
  · beta_reduce
    rw [h7, eq_mul_inv_iff_mul_eq₀ ((m p).map_eq_zero_iff.not.2 h8)]
    obtain ⟨q, rfl⟩ := (m p).surjective q
    have h9 := h3 q
    rw [h6, (m p).symm_apply_eq] at h9
    rw [h9, ← hm, ← hm]
    simp [mul_assoc, norm_ne_zero_iff.1 (h2.trans_ne one_ne_zero),
      norm_ne_zero_iff.1 (h5.trans_ne one_ne_zero)]

/-- **The slices of an automorphism** over a cylinder are the same up to gauge transformations. -/
theorem slice_mul_inv_mem_innerAutomorphisms (hc : F'.cylinder.AgreesAlong F.toMetricBundle c)
    (hU : U ∈ F.automorphisms) (hA : IsOpen A) (hA' : A.OrdConnected)
    (hAc : A ×ˢ univ ⊆ c.source) (hs : s ∈ A) (ht : t ∈ A) :
    (fun y => U (c (s, y))) * (fun y => U (c (t, y)))⁻¹ ∈ F'.innerAutomorphisms := by
  obtain ⟨g, hg⟩ :=
    exists_eq_conj_slice hc.isCovered (fun _ _ _ => rfl) hU hA hA' isOpen_univ hAc ht
  have h1 (y : N) := hg (s, y) ⟨hs, trivial⟩
  exact ⟨fun y => g (s, y), ⟨MetricBundle.isSmooth_iff.2 fun y => (h1 y).1.slice, fun y =>
    (h1 y).2.1⟩, fun y q => ((h1 y).2.2 _).trans
      (congrArg (fun q => g (s, y) * q * (g (s, y))⁻¹) ((U (c (t, y))).apply_symm_apply q))⟩

/-- The slices of automorphisms which are conjugation with a section over the set `R`. -/
theorem slice_mem_innerOver (hc : F'.cylinder.AgreesAlong F.toMetricBundle c)
    (ht : ∀ y, (t, y) ∈ c.source) {R : Set M} (hU : U ∈ F.innerOver R) :
    (fun y => U (c (t, y))) ∈ F'.innerOver {y | c (t, y) ∈ R} := by
  obtain ⟨hU, v, hv⟩ := hU
  refine ⟨slice_mem_automorphisms hc.isCovered ht hU, fun y => v (c (t, y)), fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hv _ hy
  exact ⟨((hc.isCovered.isSmoothAt_comp_iff (ht y)).2 h1).slice, h2⟩

/-- The condition over disjoint open sets. -/
theorem mem_innerOver_iUnion {κ : Type*} {R : κ → Set M} (hR : ∀ k, IsOpen (R k))
    (hd : Pairwise (onFun Disjoint R)) (hU : ∀ k, U ∈ F.innerOver (R k))
    (hU' : U ∈ F.automorphisms) : U ∈ F.innerOver (⋃ k, R k) := by
  classical
  choose v hv using fun k => (hU k).2
  let w (x : M) : ℍ[ℝ] := if h : ∃ k, x ∈ R k then v h.choose x else 1
  have hw {k : κ} {x : M} (hx : x ∈ R k) : w x = v k x := by
    have h : ∃ k, x ∈ R k := ⟨k, hx⟩
    exact (dif_pos h).trans (congrArg (v · x)
      (hd.eq (not_disjoint_iff.2 ⟨x, h.choose_spec, hx⟩)))
  refine ⟨hU', w, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  obtain ⟨h1, h2⟩ := hv k x hk
  refine ⟨h1.congr_of_eventuallyEq ?_, by rwa [hw hk]⟩
  filter_upwards [(hR k).mem_nhds hk] with y hy using hw hy

end FurtherProofs.Orbifold.QuaternionBundle
