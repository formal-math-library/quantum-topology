/-
Relative vector fields of a region carried along an open embedding.
-/
import Canon.EulerStructure.Charge
import Canon.Lemmas.BordismPresentation.Generation.Handle.DiscSquash
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeOffset
import Canon.Lemmas.Manifold.InverseFunction

/-!
# Euler structures of a region carried to another manifold

A map which embeds an open set carries the vector fields of a region in this set, the homotopies,
the opposites and the twists along knots to the image.  So the Chern class of an Euler structure of
the region is carried to the class of the image of the knot.

## Main definitions

* `FurtherTheory.ChargeChern.carried`: the field carried along a map.

## Main results

* `FurtherTheory.ChargeChern.exists_tube_within`: a tube is thinned away from its solid torus.
* `FurtherTheory.ChargeChern.IsOpenEmbeddingOn.hasChernClassOn_carried`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function Manifold3.IsChargeStructure

noncomputable section

namespace FurtherTheory.ChargeChern

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {l : Knot.Link (𝓡 3) X 1}

/-- **Thin tubes.**  A tube about a knot whose solid torus lies in an open set may be changed off
the solid torus to lie in the open set. -/
theorem exists_tube_within [T2Space X] (V : Knot.Tube l) {W : Set X} (hW : IsOpen W)
    (hV : V.closedTube ⊆ W) :
    ∃ (l' : Knot.Link (𝓡 3) X 1) (V' : Knot.Tube l'), (∀ p, V' 0 p ∈ W) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → V' 0 =ᶠ[𝓝 p] V 0 := by
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)).exists_thickening_subset_open
      (hW.preimage (V.continuous 0)) (s := Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1)
      fun p hp => hV (V.apply_mem_closedTube_iff.2 (mem_closedBall_zero_iff.1 hp.2))
  have hmem : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 + δ → V 0 p ∈ W := by
    rintro ⟨t, w⟩ hw
    have ht : V 0 (toIcoMod Real.two_pi_pos 0 t, w) = V 0 (t, w) :=
      Function.Periodic.sub_zsmul_eq (f := fun t => V 0 (t, w)) (fun t => V.periodic 0 t w) _
    rw [← ht]
    have hI := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    by_cases h1 : ‖w‖ ≤ 1
    · exact hV (V.apply_mem_closedTube_iff.2 h1)
    · have h0 : 0 < ‖w‖ := by linarith
      refine hsub (mem_thickening_iff.2 ⟨(toIcoMod Real.two_pi_pos 0 t, ‖w‖⁻¹ • w),
        ⟨⟨hI.1, by simpa using hI.2.le⟩, ?_⟩, ?_⟩)
      · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
      · rw [Prod.dist_eq, dist_self, max_lt_iff]
        refine ⟨hδ, ?_⟩
        have h2 : w - ‖w‖⁻¹ • w = (1 - ‖w‖⁻¹) • w := by rw [sub_smul, one_smul]
        have h3 : 0 ≤ 1 - ‖w‖⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (not_le.1 h1).le)
        rw [dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg h3, sub_mul, inv_mul_cancel₀ h0.ne']
        linarith [show ‖w‖ < 1 + δ from hw]
  obtain ⟨r, hr, hri, hrb, hr1⟩ := BordismPresentation.Handle.exists_squash ℂ
    (show 1 < 1 + δ by linarith)
  set c : ℝ := Real.sqrt (1 + δ) with hc
  have hc1 : 1 < c := by
    rw [hc, Real.lt_sqrt one_pos.le]
    linarith
  have hc0 : 0 < c := one_pos.trans hc1
  have hcc : c ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
  set g : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, c • r (c⁻¹ • p.2)) with hg
  have hrs : ContDiff ℝ ∞ r := contMDiff_iff_contDiff.1 hr.contMDiff
  have hgs : ContDiff ℝ ∞ g :=
    contDiff_fst.prodMk ((hrs.comp (contDiff_snd.const_smul c⁻¹)).const_smul c)
  have hgi : Injective g := fun p q h => by
    obtain ⟨h1, h2⟩ : p.1 = q.1 ∧ c • r (c⁻¹ • p.2) = c • r (c⁻¹ • q.2) := Prod.mk.inj h
    exact Prod.ext h1 (smul_right_injective ℂ (inv_ne_zero hc0.ne')
      (hri (smul_right_injective ℂ hc0.ne' h2)))
  have hgd : ∀ p, Injective (fderiv ℝ g p) := by
    intro p
    have h1 : HasFDerivAt r (fderiv ℝ r (c⁻¹ • p.2)) (c⁻¹ • p.2) :=
      (hrs.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt g ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (c • (fderiv ℝ r (c⁻¹ • p.2)).comp (c⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
      hasFDerivAt_fst.prodMk ((h1.comp p (hasFDerivAt_snd.const_smul c⁻¹)).const_smul c)
    have h3 : Injective (fderiv ℝ r (c⁻¹ • p.2)) := by
      have h := (hr (c⁻¹ • p.2)).mfderivToContinuousLinearEquiv_coe (by simp)
      rw [mfderiv_eq_fderiv] at h
      rw [← h]
      exact ((hr (c⁻¹ • p.2)).mfderivToContinuousLinearEquiv (by simp)).injective
    rw [h2.fderiv]
    intro a b hab
    obtain ⟨h4, h5⟩ : a.1 = b.1 ∧ c • fderiv ℝ r (c⁻¹ • p.2) (c⁻¹ • a.2) =
        c • fderiv ℝ r (c⁻¹ • p.2) (c⁻¹ • b.2) := Prod.mk.inj hab
    exact Prod.ext h4 (smul_right_injective ℂ (inv_ne_zero hc0.ne')
      (h3 (smul_right_injective ℂ hc0.ne' h5)))
  have hgm : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (V 0 ∘ g) :=
    (V.contMDiff_self 0).comp (contMDiff_iff_contDiff.2 hgs)
  have hgn : ∀ p, ‖(g p).2‖ < 1 + δ := fun p => by
    have h1 := hrb (c⁻¹ • p.2)
    have h2 : ‖(g p).2‖ ^ 2 < (1 + δ) ^ 2 := by
      rw [hg, norm_smul, mul_pow, Real.norm_of_nonneg hc0.le, hcc, sq (1 + δ)]
      exact mul_lt_mul_of_pos_left h1 (by linarith)
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) h2
  obtain ⟨l', V', hV'⟩ := Knot.Tube.exists_of_family (fun _ : Fin 1 => V 0 ∘ g)
    (fun _ => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hgm)
    (fun _ t w => V.periodic 0 t _)
    (fun _ p => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
        mfderiv_comp p ((V.contMDiff_self 0).mdifferentiable (by simp) _)
          (hgs.contMDiff.mdifferentiable (by simp) p), mfderiv_eq_fderiv]
      exact (V.mfderiv_self_injective 0 _).comp (hgd p))
    fun i j s t w w' h => by
      obtain ⟨-, hw, hk⟩ := V.injective (i := 0) (j := 0) (s := s) (t := t)
        (w := (g (s, w)).2) (w' := (g (t, w')).2) h
      have h1 : g (0, w) = g (0, w') := Prod.ext rfl hw
      exact ⟨Subsingleton.elim i j, congrArg Prod.snd (hgi h1), hk⟩
  refine ⟨l', V', fun p => ?_, fun p hp => ?_⟩
  · rw [hV']
    exact hmem _ (hgn p)
  · have h1 : {q : ℝ × ℂ | ‖q.2‖ < c} ∈ 𝓝 p :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (hp.trans_lt hc1)
    filter_upwards [h1] with q hq
    have h2 : r (c⁻¹ • q.2) = c⁻¹ • q.2 := hr1 _ (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hc0.le, inv_mul_le_one₀ hc0]
      exact (show ‖q.2‖ < c from hq).le)
    rw [hV']
    show V 0 (q.1, c • r (c⁻¹ • q.2)) = V 0 q
    rw [h2, smul_inv_smul₀ hc0.ne']

omit [IsManifold (𝓡 3) ∞ X] in
/-- Twists depend on the tube near its solid torus alone. -/
theorem isTwistOn_of_eventuallyEq {V : Knot.Tube l} {l' : Knot.Link (𝓡 3) X 1} {V' : Knot.Tube l'}
    (hV : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → V' 0 =ᶠ[𝓝 p] V 0) {R : Set X}
    {u v : ∀ x : X, TangentSpace (𝓡 3) x} (h : IsTwistOn R V u v) : IsTwistOn R V' u v := by
  have hT : V'.closedTube = V.closedTube := by
    ext x
    simp only [Knot.Tube.closedTube, mem_iUnion]
    refine exists_congr fun i => ?_
    obtain rfl := Subsingleton.elim i 0
    exact exists_congr fun p => and_congr_right fun hp => by
      rw [(hV p (mem_closedBall_zero_iff.1 hp.2)).self_of_nhds]
  refine ⟨hT ▸ h.1, fun t w hw => ?_, fun x hx hn => h.2.2 x hx (hT ▸ hn)⟩
  have h1 := hV (t, w) hw
  have h2 : ∀ a : ℝ × ℂ, (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V' 0) (t, w) a :
      EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) (t, w) a :=
    fun a => (congrArg (fun D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) => D a)
      (h1.mfderiv_eq (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (I' := 𝓡 3)) :)
  obtain ⟨e1, e2⟩ := h.2.1 t w hw
  rw [h1.self_of_nhds]
  exact ⟨e1.trans (h2 _).symm, e2.trans (h2 _).symm⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- The map `φ` embeds the open set `U` as an open set, with bijective differentials. -/
structure IsOpenEmbeddingOn (φ : X → Y) (U : Set X) : Prop where
  isOpen : IsOpen U
  injOn : InjOn φ U
  contMDiffAt {x : X} (hx : x ∈ U) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ x
  bijective {x : X} (hx : x ∈ U) : Bijective (mfderiv (𝓡 3) (𝓡 3) φ x)

open Classical in
/-- The field `a` on the set `U` carried along the map `φ`. -/
def carried (φ : X → Y) (U : Set X) (a : ∀ x : X, TangentSpace (𝓡 3) x) (y : Y) :
    TangentSpace (𝓡 3) y :=
  if h : ∃ x ∈ U, φ x = y then
    (mfderiv (𝓡 3) (𝓡 3) φ h.choose (a h.choose) : EuclideanSpace ℝ (Fin 3))
  else 0

/-- The collar charts `c' j` are the images under `φ` of the collar charts `c j`, which have their
values in `U`. -/
def IsCollarImage {κ : Type*} (φ : X → Y) (U : Set X) (c : κ → ℝ × ℝ × ℝ → X)
    (c' : κ → ℝ × ℝ × ℝ → Y) : Prop :=
  ∀ j (p : ℝ × ℝ × ℝ), p.2.2 ∈ Icc (0 : ℝ) 1 →
    c j p ∈ U ∧ MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (c j) p ∧ c' j =ᶠ[𝓝 p] φ ∘ c j

namespace IsOpenEmbeddingOn

variable {φ : X → Y} {U : Set X} (h : IsOpenEmbeddingOn φ U)
include h

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- Open subsets have open images. -/
theorem isOpen_image {W : Set X} (hW : IsOpen W) (hWU : W ⊆ U) : IsOpen (φ '' W) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← Manifold.map_nhds_eq_of_bijective_mfderiv ((h.contMDiffAt (hWU hx)).of_le (by simp))
    (h.bijective (hWU hx))]
  exact image_mem_map (hW.mem_nhds hx)

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- The carried field at the image of a point. -/
theorem carried_apply (a : ∀ x : X, TangentSpace (𝓡 3) x) {x : X} (hx : x ∈ U) :
    carried φ U a (φ x) = mfderiv (𝓡 3) (𝓡 3) φ x (a x) := by
  have he : ∃ z ∈ U, φ z = φ x := ⟨x, hx, rfl⟩
  refine (dif_pos he).trans ?_
  rw [h.injOn he.choose_spec.1 hx he.choose_spec.2]

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- Fields with the same value at a point are carried to such fields. -/
theorem carried_congr {a b : ∀ x : X, TangentSpace (𝓡 3) x} {x : X} (hx : x ∈ U) (e : a x = b x) :
    carried φ U a (φ x) = carried φ U b (φ x) := by
  rw [h.carried_apply a hx, h.carried_apply b hx, e]

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- The carried field vanishes where the field does. -/
theorem carried_eq_zero_iff {a : ∀ x : X, TangentSpace (𝓡 3) x} {x : X} (hx : x ∈ U) :
    carried φ U a (φ x) = 0 ↔ a x = 0 := by
  rw [h.carried_apply a hx]
  exact ⟨fun h0 => (h.bijective hx).1 (h0.trans (map_zero _).symm), fun h0 => by
    rw [h0]
    exact map_zero _⟩

/-- Moving fields are carried to moving fields. -/
theorem continuousOn_carried {Z : Type*} [TopologicalSpace Z]
    {F : Z → ∀ x : X, TangentSpace (𝓡 3) x} {A : Set (Z × X)} (hA : ∀ p ∈ A, p.2 ∈ U)
    (hF : ContinuousOn (fun p : Z × X => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) X)) A) :
    ContinuousOn (fun p : Z × Y => (⟨p.2, carried φ U (F p.1) p.2⟩ : TangentBundle (𝓡 3) Y))
      (Prod.map id φ '' A) := by
  have hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U := fun x hx => (h.contMDiffAt hx).contMDiffWithinAt
  have h1 : ContinuousOn (fun p : Z × X => (⟨φ p.2, carried φ U (F p.1) (φ p.2)⟩ :
      TangentBundle (𝓡 3) Y)) A := by
    refine ((hφ.continuousOn_tangentMapWithin (by simp) h.isOpen.uniqueMDiffOn).comp hF hA).congr
      fun p hp => ?_
    show (⟨φ p.2, carried φ U (F p.1) (φ p.2)⟩ : TangentBundle (𝓡 3) Y) =
      ⟨φ p.2, mfderivWithin (𝓡 3) (𝓡 3) φ U p.2 (F p.1 p.2)⟩
    rw [h.carried_apply (F p.1) (hA p hp), mfderivWithin_of_isOpen h.isOpen (hA p hp)]
  rintro _ ⟨⟨z, x⟩, hp, rfl⟩
  have hx : x ∈ U := hA _ hp
  have hle : 𝓝[Prod.map id φ '' A] (Prod.map id φ (z, x)) ≤ map (Prod.map id φ) (𝓝[A] (z, x)) := by
    intro T hT
    obtain ⟨O, hO, hOT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (mem_map.1 hT)
    have hO' : O ∩ univ ×ˢ U ∈ 𝓝 (z, x) :=
      inter_mem hO (prod_mem_nhds univ_mem (h.isOpen.mem_nhds hx))
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2
      ⟨Prod.map id φ '' (O ∩ univ ×ˢ U), ?_, ?_⟩
    · have h2 := image_mem_map (m := Prod.map id φ) hO'
      rwa [nhds_prod_eq, ← prod_map_map_eq', map_id,
        Manifold.map_nhds_eq_of_bijective_mfderiv ((h.contMDiffAt hx).of_le (by simp))
          (h.bijective hx), ← nhds_prod_eq] at h2
    · rintro _ ⟨⟨o, ho, rfl⟩, b, hb, e⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain rfl : b = o := Prod.ext e1 (h.injOn (hA b hb) ho.2.2 e2)
      exact hOT ⟨ho.1, hb⟩
  refine Tendsto.mono_left ?_ hle
  exact tendsto_map'_iff.2 (h1 (z, x) hp)

variable {κ : Type*} {c : κ → ℝ × ℝ × ℝ → X} {c' : κ → ℝ × ℝ × ℝ → Y}
  {u v : ∀ x : X, TangentSpace (𝓡 3) x} {A R : Set X}

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- The differential of the image of a collar chart. -/
theorem mfderiv_collar (hc : IsCollarImage φ U c c') {j : κ} {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Icc (0 : ℝ) 1) (w : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (c' j) p w : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) (𝓡 3) φ (c j p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (c j) p w) := by
  obtain ⟨h1, h2, h3⟩ := hc j p hp
  have h4 := h3.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := 𝓡 3)
  have h5 := mfderiv_comp p ((h.contMDiffAt h1).mdifferentiableAt (by simp)) h2
  exact (congrArg (fun D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) => D w) (h4.trans h5) :)

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- A field directed outside is carried to one. -/
theorem isOutwardOn_carried (hc : IsCollarImage φ U c c') (hA : A ⊆ U)
    (hu : IsOutwardOn (range c) A u) : IsOutwardOn (range c') (φ '' A) (carried φ U u) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ h0
    exact hu.1 x hx ((h.carried_eq_zero_iff (hA hx)).1 h0)
  · rintro _ ⟨j, rfl⟩ p hp ⟨x, hx, e⟩
    have hp' : p.2.2 ∈ Icc (0 : ℝ) 1 := by rw [hp]; exact ⟨le_rfl, zero_le_one⟩
    obtain ⟨h1, h2, h3⟩ := hc j p hp'
    have h4 : c' j p = φ (c j p) := h3.self_of_nhds
    obtain rfl : x = c j p := h.injOn (hA hx) h1 (e.trans h4)
    obtain ⟨w, hw, hw0⟩ := hu.2 _ ⟨j, rfl⟩ p hp hx
    refine ⟨w, ?_, hw0⟩
    rw [h4, h.carried_apply u h1, hw]
    exact (h.mfderiv_collar hc hp' w).symm

/-- A relative vector field is carried to one. -/
theorem isRelativeOn_carried (hc : IsCollarImage φ U c c') (hR : R ⊆ U)
    (hu : IsRelativeOn (range c) R u) : IsRelativeOn (range c') (φ '' R) (carried φ U u) := by
  refine ⟨?_, h.isOutwardOn_carried hc hR hu.2⟩
  have h1 := h.continuousOn_carried (Z := Unit) (F := fun _ => u) (A := univ ×ˢ R)
    (fun p hp => hR hp.2) (hu.1.comp continuous_snd.continuousOn fun p hp => hp.2)
  rw [prodMap_image_prod, image_id] at h1
  exact h1.comp (Continuous.prodMk_right ()).continuousOn fun y hy => ⟨mem_univ _, hy⟩

/-- Homologous relative vector fields are carried to homologous ones. -/
theorem homologousOn_carried (hc : IsCollarImage φ U c c') (hR : R ⊆ U) (hRc : IsPreconnected R)
    (huv : HomologousOn (range c) R u v) :
    HomologousOn (range c') (φ '' R) (carried φ U u) (carried φ U v) := by
  refine ⟨h.isRelativeOn_carried hc hR huv.1, h.isRelativeOn_carried hc hR huv.2.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hφ : ContinuousOn φ R := fun z hz => (h.contMDiffAt (hR hz)).continuousAt.continuousWithinAt
  have e1 : connectedComponentIn R x = R := (connectedComponentIn_subset _ _).antisymm
    (hRc.subset_connectedComponentIn hx subset_rfl)
  have e2 : connectedComponentIn (φ '' R) (φ x) = φ '' R :=
    (connectedComponentIn_subset _ _).antisymm
      ((hRc.image φ hφ).subset_connectedComponentIn ⟨x, hx, rfl⟩ subset_rfl)
  have e3 : φ '' R \ {φ x} = φ '' (R \ {x}) := by
    rw [← image_singleton, ← (h.injOn.mono hR).image_sdiff_subset (singleton_subset_iff.2 hx)]
  obtain ⟨F, hF, hFo, hF01⟩ := huv.2.2 x hx
  rw [e1] at hF hFo hF01
  refine ⟨fun t => carried φ U (F t), ?_, fun t ht => ?_, ?_⟩
  · have h1 := h.continuousOn_carried (F := F) (fun p hp => hR hp.2.1) hF
    rw [prodMap_image_prod, image_id] at h1
    rwa [e2, e3]
  · rw [e2, e3]
    exact h.isOutwardOn_carried hc (sdiff_subset.trans hR) (hFo t ht)
  · rw [e2, e3]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨h.carried_congr (hR hz.1) (hF01 z hz).1, h.carried_congr (hR hz.1) (hF01 z hz).2⟩

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- An opposite is carried to an opposite. -/
theorem isOppositeOn_carried (hc : IsCollarImage φ U c c') (hR : R ⊆ U)
    (huv : IsOppositeOn (range c) R u v) :
    IsOppositeOn (range c') (φ '' R) (carried φ U u) (carried φ U v) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨j, rfl⟩ p hp
    obtain ⟨h1, -, h3⟩ := hc j p hp
    have h4 : c' j p = φ (c j p) := h3.self_of_nhds
    obtain ⟨e1, e2⟩ := huv.1 _ ⟨j, rfl⟩ p hp
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) φ (c j p)
    have hm := h.mfderiv_collar hc hp (j := j)
    rw [h4, h.carried_apply u h1, h.carried_apply v h1]
    exact ⟨(congrArg D e1).trans (hm _).symm, (congrArg D e2).trans ((map_add D _ _).trans
      (congrArg₂ (· + ·) (map_smul D _ _) ((map_smul D _ _).trans
        (congrArg (Real.sin (Real.pi * p.2.2) • ·) (hm _).symm))))⟩
  · rintro _ ⟨x, hx, rfl⟩ hn
    have h1 := huv.2 x hx (by
      rintro _ ⟨j, rfl⟩ p hp rfl
      exact hn _ ⟨j, rfl⟩ p hp (hc j p hp).2.2.self_of_nhds.symm)
    rw [h.carried_apply u (hR hx), h.carried_apply v (hR hx), h1]
    exact map_neg (mfderiv (𝓡 3) (𝓡 3) φ x) (u x)

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- A twist along a knot is carried to the twist along its image. -/
theorem isTwistOn_carried {l : Knot.Link (𝓡 3) X 1} {V : Knot.Tube l}
    {l' : Knot.Link (𝓡 3) Y 1} {V' : Knot.Tube l'} (hR : R ⊆ U) (hVU : ∀ p, V 0 p ∈ U)
    (hV : ∀ p, V' 0 p = φ (V 0 p)) (huv : IsTwistOn R V u v) :
    IsTwistOn (φ '' R) V' (carried φ U u) (carried φ U v) := by
  have hcomp : V' 0 = φ ∘ V 0 := funext hV
  have hd : ∀ p a : ℝ × ℂ, (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V' 0) p a :
      EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) φ (V 0 p)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) p a) := fun p a => by
    rw [hcomp, mfderiv_comp p ((h.contMDiffAt (hVU p)).mdifferentiableAt (by simp))
      ((V.contMDiff 0).mdifferentiableAt (by simp))]
    rfl
  refine ⟨?_, fun t w hw => ?_, ?_⟩
  · refine Subset.trans ?_ (interior_maximal (image_mono interior_subset)
      (h.isOpen_image isOpen_interior (interior_subset.trans hR)))
    intro y hy
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
    obtain rfl := Subsingleton.elim i 0
    exact ⟨V 0 p, huv.1 (mem_iUnion.2 ⟨0, p, hp, rfl⟩), (hV p).symm⟩
  · obtain ⟨e1, e2⟩ := huv.2.1 t w hw
    rw [hV, h.carried_apply u (hVU _), h.carried_apply v (hVU _), e1, e2]
    exact ⟨(hd _ _).symm, (hd _ _).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ hn
    refine h.carried_congr (hR hx) (huv.2.2 x hx fun hm => hn ?_)
    obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hm
    obtain rfl := Subsingleton.elim i 0
    exact mem_iUnion.2 ⟨0, p, hp, (hV p).trans (congrArg φ e)⟩

/-- **The Chern class of a carried structure.**  The class of a knot in the region is carried to the
class of its image. -/
theorem hasChernClassOn_carried [T2Space X] [T2Space Y] (hc : IsCollarImage φ U c c') (hR : R ⊆ U)
    (hRc : IsPreconnected R) {V : Knot.Tube l} (hu : HasChernClassOn (range c) R V u) :
    ∃ (l' : Knot.Link (𝓡 3) Y 1) (V' : Knot.Tube l'), (∀ t, l' 0 t = φ (l 0 t)) ∧
      HasChernClassOn (range c') (φ '' R) V' (carried φ U u) := by
  obtain ⟨ū, ⟨u₁, hu₁, hop⟩, u₂, v₂, hu₂, htw, hv₂⟩ := hu
  obtain ⟨l₁, V₁, hV₁, hev⟩ := exists_tube_within V isOpen_interior htw.1
  have hU : ∀ p, V₁ 0 p ∈ U := fun p => hR (interior_subset (hV₁ p))
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (φ ∘ V₁ 0) := fun p =>
    (h.contMDiffAt (hU p)).comp p (V₁.contMDiff_self 0 p)
  obtain ⟨l', V', hV'⟩ := Knot.Tube.exists_of_family (fun _ : Fin 1 => φ ∘ V₁ 0)
    (fun _ => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hs)
    (fun _ t w => congrArg φ (V₁.periodic 0 t w))
    (fun _ p => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
        mfderiv_comp p ((h.contMDiffAt (hU p)).mdifferentiableAt (by simp))
          ((V₁.contMDiff_self 0).mdifferentiableAt (by simp))]
      exact (h.bijective (hU p)).1.comp (V₁.mfderiv_self_injective 0 p))
    fun i j s t w w' e =>
      ⟨Subsingleton.elim i j, (V₁.injective (h.injOn (hU _) (hU _) e)).2⟩
  refine ⟨l', V', fun t => ?_, carried φ U ū, ⟨carried φ U u₁, h.homologousOn_carried hc hR hRc hu₁,
    h.isOppositeOn_carried hc hR hop⟩, carried φ U u₂, carried φ U v₂,
    h.homologousOn_carried hc hR hRc hu₂, h.isTwistOn_carried hR hU (fun p => by rw [hV']; rfl)
      (isTwistOn_of_eventuallyEq hev htw), h.homologousOn_carried hc hR hRc hv₂⟩
  rw [← V'.core, hV', ← V.core]
  exact congrArg φ (hev (t, 0) (by simp)).self_of_nhds

end IsOpenEmbeddingOn

end FurtherTheory.ChargeChern
