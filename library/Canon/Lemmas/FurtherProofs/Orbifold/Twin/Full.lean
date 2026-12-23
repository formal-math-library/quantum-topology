/-
Sections and isomorphisms over a part of an orbifold whose complement has codimension two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Integral
import Canon.Lemmas.FurtherProofs.Orbifold.SlightComplement
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Parallel
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Readings

/-!
# Full parts of an orbifold

A part of an orbifold is full if the rest has codimension two.  Then solutions of equations of first
order over the part, among them parallel sections and isomorphisms of connections, extend to the
orbifold.

## Main results

* `FurtherProofs.Orbifold.RegularPart.IsFull.isPreconnected`: full parts are connected.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.exists_covForm_eq`: sections.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.exists_isBundleMap`: isomorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.eq_zero_of_covDeriv`: coclosed one-forms
  which are exact over the part vanish.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.span_loopTransports_eq_top`: the
  transports of an irreducible connection.
-/

open scoped Manifold ContDiff Quaternion
open MeasureTheory Set TopologicalSpace
open InstantonFloer.Closed (OrientedFrame covDeriv)
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq re_apply_of_map_mul rotateForm)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U}

/-- The rest of the orbifold is slight. -/
theorem RegularPart.IsFull.isSlight_compl (hU : IsFull U) :
    IsSlight (𝓡 3) (proj ⁻¹' {x : X | ∃ y : U, y.1.1 = x} : Set (Cover (𝓡 3) X))ᶜ := by
  refine (congrArg (IsSlight (𝓡 3)) (Set.ext fun y => ?_)).mpr hU
  refine ⟨fun h hy hyU => h ⟨⟨_, hyU⟩, rfl⟩, fun h ⟨x, hx⟩ => ?_⟩
  have hy : y ∈ regular := lift_mem_regular_iff.1 (hx ▸ x.1.2)
  have h1 : below y hy = x.1 := Subtype.ext hx.symm
  exact h hy (h1 ▸ x.2)

/-- Full parts are dense. -/
theorem RegularPart.IsFull.dense (hU : IsFull U) : Dense {x : X | ∃ y : U, y.1.1 = x} :=
  dense_of_isSlight hU.isSlight_compl

/-- **Full parts are connected** over connected open sets. -/
theorem RegularPart.IsFull.isPreconnected (hU : IsFull U) {R : Set X} (hR : IsOpen R)
    (hR' : IsPreconnected R) : IsPreconnected {x : U | x.1.1 ∈ R} := by
  have h : Topology.IsInducing fun x : U => x.1.1 :=
    isOpenEmbedding_val.isInducing.comp .subtypeVal
  rw [← h.isPreconnected_image]
  refine (congrArg IsPreconnected ?_).mpr (isPreconnected_of_isSlight hU.isSlight_compl hR hR')
  ext x
  exact ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨hy, y, rfl⟩, fun ⟨hx, y, h⟩ => ⟨y, (h ▸ hx : y.1.1 ∈ R), h⟩⟩

namespace QuaternionBundle.Trivialization

variable {F F' : QuaternionBundle T} {e : OrientedFrame o} (V : F.Trivialization e)
  (V' : F'.Trivialization e) {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {R : Set X}

/-- One-forms are determined by their values on the frame over the part. -/
theorem eq_of_form_eq {x : U} (h : ∀ i, V.form a i x = V.form b i x) :
    a x.1.1 = b x.1.1 := by
  have h1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (V.matrix_mem x)).1
  refine (rotateForm (V.matrix x) h1).injective (PiLp.ext fun i => (V.toFibre x).symm.injective ?_)
  have h2 := h i
  rwa [form, form, formMap_apply_eq, formMap_apply_eq] at h2

/-- **Sections whose covariant derivative extends** extend. -/
theorem exists_covForm_eq (hU : IsFull U) (hR : IsOpen R) (ha : F.IsConnection a)
    (hb : F.forms.IsSmooth b) {ξ : U → ℍ[ℝ]}
    (hξ : ∀ x : U, x.1.1 ∈ R → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ x)
    (h : ∀ x : U, x.1.1 ∈ R → ∀ i, covDeriv e (V.connection a) ξ i x = V.form b i x) :
    ∃ f : X → ℍ[ℝ], (∀ x ∈ R, F.IsSmoothAt f x ∧ F.covForm a f x = b x) ∧
      ∀ x : U, x.1.1 ∈ R → f x.1.1 = V.toFibre x (ξ x) := by
  set g : X → ℍ[ℝ] := Function.extend (fun x : U => x.1.1) (fun x => V.toFibre x (ξ x)) 0
  have h1 (x : U) : g x.1.1 = V.toFibre x (ξ x) :=
    (isOpenEmbedding_val.injective.comp Subtype.val_injective).extend_apply _ _ x
  have h2 : (fun x : U => (V.toFibre x).symm (g x.1.1)) = ξ := funext fun x => by
    rw [h1, LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨f, hf, hfg⟩ := MetricBundle.exists_isSmoothAt_of_isSlight (f := g) (b := b)
    (F := (F.recentre ha.1).toMetricBundle) hU.isSlight_compl hR
    (fun x _ => hb.isSmoothAt x) <| by
      rintro _ ⟨hx, x, rfl⟩
      have h3 : F.IsSmoothAt g x.1.1 := V.isSmoothAt_iff.2 (h2 ▸ hξ x hx)
      refine ⟨h3, (congrFun (gradient_recentre ha.1 g) _).trans (V.eq_of_form_eq fun i => ?_)⟩
      rw [← V.covDeriv_eq h3, h2, h x hx]
  refine ⟨f, fun x hx => ⟨(hf x hx).1, ?_⟩, fun x hx => (hfg ⟨hx, x, rfl⟩).trans (h1 x)⟩
  exact (congrFun (gradient_recentre ha.1 f) x).symm.trans (hf x hx).2

/-- **Coclosed forms which are exact over the part** vanish. -/
theorem eq_zero_of_covDeriv [CompactSpace X] [T2Space X] (hU : IsFull U) (ha : F.IsConnection a)
    (hb : F.IsConnection b) (h0 : F.covDivergence a b = 0) {ξ : U → ℍ[ℝ]}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (h1 : covDeriv e (V.connection a) ξ = V.form b) :
    b = 0 := by
  borelize X
  obtain ⟨f, hf, -⟩ := V.exists_covForm_eq hU isOpen_univ ha hb.1 (fun x _ => hξ x)
    fun x _ i => congrFun (congrFun h1 i) x
  have h2 : (F.recentre ha.1).gradient f = b :=
    (gradient_recentre ha.1 f).trans (funext fun x => (hf x (mem_univ x)).2)
  have h3 (x : X) : (F.recentre ha.1).divergence b x = 0 :=
    (divergence_recentre ha.1 b x).trans (congrFun h0 x)
  have h4 := (F.recentre ha.1).integral_inner_divergence (f := f)
    (MetricBundle.isSmooth_iff.2 fun x => (hf x (mem_univ x)).1) hb.1 (.inl (.of_compactSpace f))
  simp only [h2, h3, inner_zero_right, integral_zero, real_inner_self_eq_norm_sq] at h4
  have hc : Continuous fun x => ‖b x‖ ^ 2 := hb.1.continuous_norm.pow 2
  have h5 := (hc.ae_eq_iff_eq T.volume continuous_const).1 ((integral_eq_zero_iff_of_nonneg
    (fun x => sq_nonneg _) (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).1
      (neg_eq_zero.1 h4.symm))
  exact funext fun x => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h5 x))

/-- **The transports of an irreducible connection** round the loops in a part span all
quaternions. -/
theorem span_loopTransports_eq_top (hU : IsFull U) (hR : IsOpen R) (hR' : IsPreconnected R)
    (ha : F.IsConnection a) (hi : F.IsIrreducibleOver R a) {x : U} (hx : x.1.1 ∈ R) :
    Submodule.span ℝ (loopTransports e (V.connection a) {y : U | y.1.1 ∈ R} x) = ⊤ := by
  by_contra h
  obtain ⟨ξ, hξ, hξ0, h1⟩ := exists_parallel_of_span_ne_top e (V.isConnection_connection ha)
    (hR.preimage (isOpenEmbedding_val.continuous.comp continuous_subtype_val))
    (hU.isPreconnected hR hR') hx h
  obtain ⟨f, hf, hfξ⟩ := V.exists_covForm_eq hU hR ha (b := 0) MetricBundle.isSmooth_zero
    (fun y hy => (h1 y hy).1) fun y hy i => ((h1 y hy).2 i).trans <| by
      rw [form, Pi.zero_apply, map_zero, PiLp.zero_apply]
  -- the imaginary part is parallel
  have h2 (y : X) (hy : y ∈ R) : F.IsSmoothAt (fun y => (f y).im) y ∧ (f y).im.re = 0 ∧
      F.covForm a (fun y => (f y).im) y = 0 := by
    refine ⟨F.isParallel_im.isSmoothAt (hf y hy).1, rfl, ?_⟩
    rw [← gradient_recentre ha.1]
    refine PiLp.ext fun i => ((F.recentre ha.1).isParallel_im.deriv (hf y hy).1.isDiffAt i).trans ?_
    have h3 : (F.recentre ha.1).deriv i f y = 0 := (deriv_recentre ha.1 i f y).trans
      (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) (hf y hy).2)
    rw [h3, map_zero]
    rfl
  have h3 : (f x.1.1).im = 0 := hi _ h2 _ hx
  have h4 : (f x.1.1).re = 0 := by
    rw [hfξ x hx, re_apply_of_map_mul (V.isBundleMap.map_mul x), hξ0]
  refine hξ ((V.toFibre x).map_eq_zero_iff.1 ?_)
  rw [← hfξ x hx, ← Quaternion.re_add_im (f x.1.1), h3, h4, Quaternion.coe_zero, add_zero]

/-- **Isomorphisms of connections** over the part extend. -/
theorem exists_isBundleMap (hU : IsFull U) (ha : F.IsConnection a) (hb : F'.IsConnection b)
    {W : U → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hW : ∀ x p q, W x (p * q) = W x p * W x q)
    (h : ∀ (f : U → ℍ[ℝ]) (x : U), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f x →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => W x (f x)) x ∧ ∀ i,
        covDeriv e (V'.connection b) (fun x => W x (f x)) i x =
          W x (covDeriv e (V.connection a) f i x)) :
    ∃ (Φ : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (c : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
      F.IsBundleMap F' (.refl X) Φ 1 c ∧ (∀ x, a x = formMap 1 (Φ x).symm (b x) + c x) ∧
        ∀ (x : U) q, Φ x.1.1 (V.toFibre x q) = V'.toFibre x (W x q) := by
  let L : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := Function.extend (fun x : U => x.1.1)
    (fun x => (V.toFibre x).symm.trans ((W x).trans (V'.toFibre x))) fun _ => .refl ℝ ℍ[ℝ]
  have hL (x : U) (q : ℍ[ℝ]) : L x.1.1 q = V'.toFibre x (W x ((V.toFibre x).symm q)) :=
    congrArg (fun e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => e q)
      ((isOpenEmbedding_val.injective.comp Subtype.val_injective).extend_apply _ _ x)
  have hm (x : U) : V'.matrix x = V.matrix x := T.onRegular.eq_of_sum_smul_frame_eq fun i =>
    (V'.isBundleMap.mfderiv_frame i (mem_univ x)).symm.trans
      (V.isBundleMap.mfderiv_frame i (mem_univ x))
  obtain ⟨Φ, c, hc, hac, hΦ⟩ := exists_isBundleMap_of_isSlight (F := F) (F' := F') (U := L)
    hU.isSlight_compl (fun y ⟨x, hx⟩ => lift_mem_regular_iff.1 (hx ▸ x.1.2)) ha hb
    (by
      rintro _ ⟨x, rfl⟩ p q
      have h1 : (V.toFibre x).symm (p * q) = (V.toFibre x).symm p * (V.toFibre x).symm q :=
        (V.toFibre x).injective (by simp [V.isBundleMap.map_mul])
      rw [hL, hL, hL, h1, hW, V'.isBundleMap.map_mul])
    (by
      rintro _ ⟨x, rfl⟩ f hf
      obtain ⟨h1, h2⟩ := h _ x (V.isSmoothAt_iff.1 hf)
      have h3 : (fun y : U => (V'.toFibre y).symm (L y.1.1 (f y.1.1))) =
          fun y => W y ((V.toFibre y).symm (f y.1.1)) := funext fun y => by
        rw [hL, LinearIsometryEquiv.symm_apply_apply]
      have h4 : F'.IsSmoothAt (fun y => L y (f y)) x.1.1 := V'.isSmoothAt_iff.2 (h3 ▸ h1)
      refine ⟨h4, fun i => ?_⟩
      have h5 := V'.eq_of_form_eq (x := x) (a := F'.covForm b fun y => L y (f y))
        (b := fun y => WithLp.toLp 2 fun i => L y (F.covForm a f y i)) fun i => ?_
      · exact congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) h5
      · rw [← V'.covDeriv_eq h4, h3, h2, V.covDeriv_eq hf, form, form, formMap_apply_eq,
          formMap_apply_eq, hm]
        simp only [hL, map_sum, map_smul, LinearIsometryEquiv.symm_apply_apply])
  exact ⟨Φ, c, hc, hac, fun x q => by rw [hΦ ⟨x, rfl⟩, hL, LinearIsometryEquiv.symm_apply_apply]⟩

end QuaternionBundle.Trivialization

end FurtherProofs.Orbifold
