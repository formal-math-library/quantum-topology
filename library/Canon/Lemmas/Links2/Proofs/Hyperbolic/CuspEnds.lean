/-
The ends of complete hyperbolic 3-manifolds with cusps and their truncations.
-/
import Canon.Bridge.Proofs.Hyperbolic.Structures
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.CuspEnds
import Canon.Published2.Hyperbolic.CuspEnds

/-!
# Cusp ends

The official `Published2.Hyperbolic.IsCuspEnds` says that maps of products of a torus and a
half-line parametrise the ends of a complete hyperbolic 3-manifold. The proofs on Dehn filling
use `Canon.IsCuspEnds`: the same maps, together with a truncation of the ends at given heights.

## Main results

* `Published2.Links.CuspEnds.isCuspEnds_iff`: the two notions, for compact truncations.
* `Published2.Links.CuspEnds.compactSpace_iff`: compactness is needed.
-/

noncomputable section

open Hyperbolic Set Topology
open scoped MatrixGroups

namespace Published2.Links.CuspEnds

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- High up in a cusp the points leave every compact set. -/
theorem exists_forall_lt_proj_notMem {g : SL(2, ℂ)} {a : ℂ} (ha : a ≠ 0)
    {A K : Set UpperHalfSpace} (h : ∀ p ∈ A, S.proj (g • p) = S.proj (g • p.shift a))
    (hK : IsCompact K) : ∃ T : ℝ, ∀ p ∈ A, T < p.t → S.proj (g • p) ∉ S.proj '' K := by
  obtain ⟨ε, hε, hle⟩ := S.exists_pos_forall_le_dist_apply hK
  refine ⟨‖a‖ / ε, fun q hqA hq => ?_⟩
  rintro ⟨k, hk, hkq⟩
  obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hkq.symm
  obtain ⟨δ, hδ, hδq⟩ := S.proj_eq_iff_exists_mem.1 (h q hqA)
  have hδ1 : δ ≠ 1 := by
    rintro rfl
    have h2 := congrArg UpperHalfSpace.z (smul_left_cancel g hδq)
    exact ha (by simpa [UpperHalfSpace.shift] using h2)
  have h1 := hle _ hk _ (S.Γ.mul_mem (S.Γ.mul_mem hγ hδ) (S.Γ.inv_mem hγ))
    (fun h => hδ1 (by simpa [mul_inv_eq_one] using h))
  have h2 : (γ * δ * γ⁻¹) (γ (g • q)) = γ (g • q.shift a) :=
    congrArg γ ((congrArg δ (γ.symm_apply_apply _)).trans hδq)
  rw [h2, γ.dist_eq, dist_smul] at h1
  have hq0 := q.t_pos
  have h3 : ‖a‖ / q.t < ε := by
    rw [div_lt_iff₀ hε] at hq
    rw [div_lt_iff₀ hq0]
    linarith
  have h4 : Real.cosh (dist q (q.shift a)) < Real.cosh ε := by
    have h5 : Real.cosh (dist q (q.shift a)) = 1 + (‖a‖ / q.t) ^ 2 / 2 := by
      refine (cosh_dist_mk_add q a).trans ?_
      rw [Complex.normSq_eq_norm_sq]
      field_simp
    have h6 : (‖a‖ / q.t) ^ 2 < ε ^ 2 := by gcongr
    have h7 := one_add_sq_div_two_le_cosh hε.le
    linarith
  rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hε] at h4
  linarith

/-- The part of a cusp end above a height is closed. -/
theorem isClosed_image_setOf_le {ι : Type*} {g : ι → SL(2, ℂ)} {a b : ι → ℂ} {η : ι → ℝ}
    {f : ∀ i, (UnitAddCircle × UnitAddCircle) × Ioi (η i) → X}
    (hf : Published2.Hyperbolic.IsCuspEnds S g a b f) (i : ι) {c : ℝ} (hc : η i < c) :
    IsClosed (f i '' {p | c ≤ p.2}) := by
  have := S.isUniformizingGroup.properlyDiscontinuous
  have : T2Space (MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have : T2Space X := S.otherHomeomorph.isEmbedding.t2Space
  have hfi : Continuous (f i) := hf.isOpenEmbedding.continuous.comp continuous_sigmaMk
  have hinj : Function.Injective (f i) := fun p q h =>
    eq_of_heq (Sigma.mk.inj (@hf.isOpenEmbedding.injective ⟨i, p⟩ ⟨i, q⟩ h)).2
  have ha : a i ≠ 0 := fun h0 => by
    have h1 := hinj ((hf.apply_coe i (1 / 2) 0 ⟨c, hc⟩).trans
      ((hf.apply_coe i 0 0 ⟨c, hc⟩).trans (by simp [h0])).symm)
    obtain ⟨n, hn⟩ := AddCircle.coe_eq_zero_iff _ |>.1 (congrArg (fun p => p.1.1) h1)
    have h2 : (2 * n : ℤ) = 1 := by
      have : (2 * n : ℝ) = 1 := by
        rw [zsmul_one] at hn
        linarith
      exact_mod_cast this
    omega
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨q, rfl⟩ := S.proj_surj x
  obtain ⟨T, hT⟩ := exists_forall_lt_proj_notMem (S := S) (g := g i) ha
    (A := {p | ∃ (x y : ℝ), p.z = x * a i + y * b i ∧ η i < p.t})
    (fun p ⟨x, y, hp, ht⟩ => by
      have h1 := hf.apply_coe i (x + 1) y ⟨p.t, ht⟩
      rw [AddCircle.coe_add_period, hf.apply_coe i x y ⟨p.t, ht⟩] at h1
      refine Eq.trans ?_ (h1.trans ?_) <;> refine congrArg (fun p => S.proj (g i • p)) ?_
      · exact UpperHalfSpace.ext hp rfl
      · refine UpperHalfSpace.ext ?_ rfl
        change ((x + 1 : ℝ) : ℂ) * a i + y * b i = p.z + a i
        rw [hp]
        push_cast
        ring)
    (isCompact_closedBall q 1)
  have hc1 : IsCompact
      {p : (UnitAddCircle × UnitAddCircle) × Ioi (η i) | (p.2 : ℝ) ∈ Icc c T} := by
    have h1 : IsCompact ((↑) ⁻¹' Icc c T : Set (Ioi (η i))) :=
      (IsInducing.subtypeVal.isCompact_preimage_iff fun t ht =>
        ⟨⟨t, hc.trans_le ht.1⟩, rfl⟩).2 isCompact_Icc
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    convert (isCompact_univ (X := UnitAddCircle × UnitAddCircle)).prod h1 using 1
    ext p
    simp
  filter_upwards [(S.proj_isOpenMap _ Metric.isOpen_ball).mem_nhds
    ⟨q, Metric.mem_ball_self one_pos, rfl⟩,
    (hc1.image hfi).isClosed.isOpen_compl.mem_nhds fun ⟨p, hp, hpq⟩ => hx ⟨p, hp.1, hpq⟩]
  rintro _ hy1 hy2 ⟨⟨⟨u, v⟩, t⟩, ht, rfl⟩
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
  have h1 : T < t := lt_of_not_ge fun h => hy2 ⟨_, ⟨ht, h⟩, rfl⟩
  refine hT (UpperHalfSpace.mk (u * a i + v * b i) t ((hf.pos i).trans t.2)) ⟨u, v, rfl, t.2⟩ h1 ?_
  rw [← hf.apply_coe i u v t]
  exact image_mono Metric.ball_subset_closedBall hy1

/-- The product of the torus and a half-line, with angles and with points of circles. -/
def endHomeomorph (η : ℝ) :
    (UnitAddCircle × UnitAddCircle) × Ioi η ≃ₜ {p : Canon.Torus × ℝ // η < p.2} :=
  let c := AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))
  ((c.prodCongr c).prodCongr (Homeomorph.refl (Ioi η))).trans
    { toFun := fun z => ⟨(z.1, z.2.1), z.2.2⟩
      invFun := fun z => (z.1.1, ⟨z.1.2, z.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

theorem endHomeomorph_apply_coe (η : ℝ) (p : (UnitAddCircle × UnitAddCircle) × Ioi η) :
    (endHomeomorph η p : Canon.Torus × ℝ) = ((p.1.1.toCircle, p.1.2.toCircle), (p.2 : ℝ)) :=
  Prod.ext (Prod.ext (AddCircle.homeomorphCircle_apply _ _) (AddCircle.homeomorphCircle_apply _ _))
    rfl

variable {ι M : Type*} [TopologicalSpace M] {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
  {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
  {e : ι → Canon.Torus → M} {η : ι → ℝ}
  {E : ι → Canon.Torus × ℝ → MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}

/-- **Cusp ends**: for every complete hyperbolic 3-manifold and every continuous map `j` of a
compact space, `Canon.IsCuspEnds` says that the maps `E` are official parametrisations of the ends
of the manifold, that `j` is onto the part below the heights `h`, and that `e` parametrises the tori
at these heights, which lie above the heights `η` at which the ends begin. -/
theorem isCuspEnds_iff [CompactSpace M] (hj : Continuous j) :
    Canon.IsCuspEnds g h a b j e η E ↔
      Published2.Hyperbolic.IsCuspEnds S g a b (η := η)
        (fun i p => S.otherHomeomorph.symm (E i ((p.1.1.toCircle, p.1.2.toCircle), p.2))) ∧
      (∀ i, η i < h i) ∧ range j = (⋃ i, E i '' {p | h i < p.2})ᶜ ∧
      ∀ i x, j (e i x) = E i (x, h i) := by
  set f : ∀ i, (UnitAddCircle × UnitAddCircle) × Ioi (η i) → X :=
    fun i p => S.otherHomeomorph.symm (E i ((p.1.1.toCircle, p.1.2.toCircle), p.2)) with hf
  have hfE (i : ι) (p) : S.otherHomeomorph (f i p) = E i (endHomeomorph (η i) p).1 := by
    rw [endHomeomorph_apply_coe]
    exact S.otherHomeomorph.apply_symm_apply _
  have hcoe (i : ι) (x y : ℝ) (t : Ioi (η i)) :
      S.otherHomeomorph (f i ((x, y), t)) =
        E i ((Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), t) := by
    simp only [hf, Homeomorph.apply_symm_apply, AddCircle.toCircle_apply_mk, div_one]
  constructor
  · intro hE
    have hu : IsOpenEmbedding (Sigma.map id fun i => endHomeomorph (η i) :
        (Σ i, (UnitAddCircle × UnitAddCircle) × Ioi (η i)) → Canon.EndDomain Canon.Torus η) :=
      (isOpenEmbedding_sigmaMap Function.injective_id).2 fun i =>
        (endHomeomorph (η i)).isOpenEmbedding
    have hopen : IsOpenEmbedding fun p : Σ i, (UnitAddCircle × UnitAddCircle) × Ioi (η i) =>
        f p.1 p.2 := by
      convert S.otherHomeomorph.symm.isOpenEmbedding.comp (hE.isOpenEmbedding.comp hu) with p
      exact (S.otherHomeomorph.symm_apply_eq.2 (hfE p.1 p.2).symm).symm
    refine ⟨⟨hE.eta_pos, fun i x y t => ?_, hopen, ?_⟩, hE.eta_lt, hE.range_eq, hE.apply_torus⟩
    · refine S.otherHomeomorph.injective ((hcoe i x y t).trans ?_)
      rw [S.otherHomeomorph_proj, UpperHalfSpace.toOther_smul]
      exact hE.apply_eq i x y (UpperHalfSpace.toOther (UpperHalfSpace.mk (x * a i + y * b i) t
        ((hE.eta_pos i).trans t.2))) t.2 rfl
    · have h1 := range_sigma_eq_iUnion_range
        fun p : Σ i, (UnitAddCircle × UnitAddCircle) × Ioi (η i) => f p.1 p.2
      refine (S.otherHomeomorph.isCompact_preimage.2 (isCompact_range hj)).of_isClosed_subset
        (h1 ▸ hopen.isOpen_range.isClosed_compl) fun x hx => ?_
      rw [mem_preimage, hE.range_eq]
      rintro ⟨_, ⟨i, rfl⟩, p, hp, hpx⟩
      refine hx (mem_iUnion.2 ⟨i, (endHomeomorph (η i)).symm ⟨p, (hE.eta_lt i).trans hp⟩, ?_⟩)
      exact S.otherHomeomorph.injective ((hfE i _).trans (by rw [Homeomorph.apply_symm_apply, hpx]))
  · rintro ⟨hF, hη, hr, ht⟩
    have hv : IsOpenEmbedding (Sigma.map id fun i => (endHomeomorph (η i)).symm :
        Canon.EndDomain Canon.Torus η → Σ i, (UnitAddCircle × UnitAddCircle) × Ioi (η i)) :=
      (isOpenEmbedding_sigmaMap Function.injective_id).2 fun i =>
        (endHomeomorph (η i)).symm.isOpenEmbedding
    refine ⟨hF.pos, hη, fun i s t p hp hb => ?_, ?_, hr, ht, fun i c hc => ?_⟩
    · have h1 := congrArg S.otherHomeomorph (hF.apply_coe i s t ⟨p.height, hp⟩)
      rw [hcoe, S.otherHomeomorph_proj, UpperHalfSpace.toOther_smul] at h1
      rw [h1]
      exact congrArg (fun q => Quotient.mk _ (g i • q)) (Canon.UpperHalfSpace3.ext hb.symm rfl)
    · convert S.otherHomeomorph.isOpenEmbedding.comp (hF.isOpenEmbedding.comp hv) with p
      refine ((hfE p.1 _).trans ?_).symm
      exact congrArg (fun x => E p.1 (Subtype.val x)) ((endHomeomorph _).apply_symm_apply p.2)
    · convert S.otherHomeomorph.isClosedMap _ (isClosed_image_setOf_le hF i hc) using 1
      rw [image_image]
      simp only [hfE]
      refine Subset.antisymm ?_ ?_
      · intro y ⟨p, hp, hy⟩
        exact ⟨(endHomeomorph (η i)).symm ⟨p, hc.trans_le hp⟩, hp, (congrArg (fun x => E i
          (Subtype.val x)) ((endHomeomorph _).apply_symm_apply _)).trans hy⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨_, hp, rfl⟩

/-- For finitely many cusps and an embedding `j`, the maps of `Canon.IsCuspEnds` are official
parametrisations exactly if the truncation is compact: otherwise the manifold has other ends. -/
theorem compactSpace_iff [Finite ι] (hj : IsEmbedding j) (hE : Canon.IsCuspEnds g h a b j e η E) :
    CompactSpace M ↔ Published2.Hyperbolic.IsCuspEnds S g a b (η := η)
      (fun i p => S.otherHomeomorph.symm (E i ((p.1.1.toCircle, p.1.2.toCircle), p.2))) := by
  refine ⟨fun _ => ((isCuspEnds_iff hj.continuous).1 hE).1, fun hF => ?_⟩
  have hK (i : ι) := ((isCompact_setOf_norm_z_le_and_t_mem_Icc (‖a i‖ + ‖b i‖) (hE.eta_pos i)
    (h i)).image (continuous_const_smul (g i))).image S.proj_continuous
  refine isCompact_univ_iff.1 (hj.isCompact_iff.2 ?_)
  rw [image_univ]
  refine ((hF.isCompact_compl.union (isCompact_iUnion hK)).image
    S.otherHomeomorph.continuous).of_isClosed_subset ?_ ?_
  · rw [hE.range_eq]
    refine (isOpen_iUnion fun i => ?_).isClosed_compl
    convert (hE.isOpenEmbedding.isOpenMap.comp isOpenMap_sigmaMk) {z | h i < z.1.2}
      (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)) using 1
    exact Subset.antisymm (fun _ ⟨p, hp, hy⟩ => ⟨⟨p, (hE.eta_lt i).trans hp⟩, hp, hy⟩)
      fun _ ⟨p, hp, hy⟩ => ⟨p.1, hp, hy⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := S.otherHomeomorph.surjective y
    refine mem_image_of_mem _ ((em _).symm.imp_right fun hx => ?_)
    obtain ⟨i, ⟨⟨u, v⟩, t⟩, rfl⟩ := mem_iUnion.1 hx
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    obtain ⟨u, hu, rfl⟩ := (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).ge (mem_univ u)
    obtain ⟨v, hv, rfl⟩ := (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).ge (mem_univ v)
    refine mem_iUnion.2 ⟨i, _, ⟨_, ⟨?_, t.2.le, ?_⟩, rfl⟩, (hF.apply_coe i u v t).symm⟩
    · have hle {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (0 + 1)) (z : ℂ) : ‖s * z‖ ≤ ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hs.2.trans_eq (zero_add 1))
      exact (norm_add_le _ _).trans (add_le_add (hle hu _) (hle hv _))
    · refine le_of_not_gt fun ht => ?_
      rw [hE.range_eq] at hy
      exact hy (mem_iUnion.2 ⟨i, _, ht, (S.otherHomeomorph.apply_symm_apply _).symm⟩)

end Published2.Links.CuspEnds

end
