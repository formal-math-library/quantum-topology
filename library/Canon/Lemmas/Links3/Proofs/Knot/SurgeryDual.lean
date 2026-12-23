/-
Surgery of slope one over an integer from one knot in the three-sphere to another: the two
versions.
-/
import Canon.Bridge.Proofs.Casson.ReciprocalSurgery
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Setting
import Canon.Published3.Knot.SurgeryDual

/-!
# Surgery pairs and surgery duals

A `Canon.GordonLuecke.SurgeryPair` is a map of the three-sphere which off two knots is an oriented
diffeomorphism of the complements and in tubes on the circle is `(z, r u) ↦ (z u⁻ⁿ, r u)`.  A
`Published3.SurgeryDual` is a diffeomorphism of the complements which satisfies the same formula
with the angles of the tubes unrolled.

## Main results

* `Published3.Links.SurgeryDual.exists_of_gluing`: the passage for any two oriented 3-manifolds;
* `Published3.Links.SurgeryDual.ofPair`: every surgery pair is a surgery dual, with the same map;
* `Published3.Links.SurgeryDual.exists_pair`: conversely, surgery duals in the sphere along
  zero-framed tubes come from surgery pairs;
* `Published3.Links.SurgeryDual.exists_pair_iff`: the two passages together.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Published3.Links.SurgeryDual

open Canon

variable {M N : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N} {K : Set M} {K' : Set N}
  {n : ℤ} {τ : Circle × ℂ → M} {σ : Circle × ℂ → N} {ψ : M → N}

/-- The points off the knot of a tube are those of the complement of its parametrised core. -/
theorem mem_complement_link (hτ : IsOrientedTube o K τ) {x : M} :
    x ∈ hτ.link.complement ↔ x ∉ K := by
  show x ∈ hτ.link.carrierᶜ ↔ _
  rw [hτ.carrier_link]
  rfl

/-- The angle of a nonzero complex number in polar form. -/
theorem exp_arg_exp (u θ : ℝ) :
    Circle.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)).arg = Circle.exp θ := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (Complex.exp_log (Complex.exp_ne_zero ((u : ℂ) + (θ : ℂ) * Complex.I)))
  refine Circle.exp_eq_exp.2 ⟨k, ?_⟩
  rw [← Complex.log_im]
  simpa using congrArg Complex.im hk

/-- A gluing with coefficient `1 / n`, along tubes on the circle, is a surgery dual along the same
tubes with their angles unrolled. -/
theorem exists_of_gluing (hg : IsReciprocalGluing o o' K n τ σ ψ) (hτ : IsOrientedTube o K τ)
    (hσ : IsOrientedTube o' K' σ) :
    ∃ D : SurgeryDual (Manifold.Orientation.ofOther o) (Manifold.Orientation.ofOther o') n
      hτ.tube hσ.tube, ∀ x, (D.toDiffeomorph x : N) = ψ x := by
  have hKc : IsOpen Kᶜ := by
    rw [← hτ.carrier_link]
    exact hτ.link.complement.isOpen
  have hat : ∀ y ∈ hτ.link.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ y := fun y hy =>
    hg.contMDiffOn.contMDiffAt (hKc.mem_nhds ((mem_complement_link hτ).1 hy))
  have hloc : ∀ y ∈ hτ.link.complement, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ y := fun y hy =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.eventually_of_mem (hτ.link.complement.isOpen.mem_nhds hy) hat)
      (hg.bijective_mfderiv ((mem_complement_link hτ).1 hy))
  have hset : ((hτ.link.complement : TopologicalSpace.Opens M) : Set M) = Kᶜ :=
    ext fun _ => mem_complement_link hτ
  have himg : ψ '' (hτ.link.complement : Set M) = hσ.link.complement := by
    rw [hset, hg.image_compl, hσ.range_core]
    exact ext fun _ => (mem_complement_link hσ).symm
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens hloc (by rw [hset]; exact hg.injOn) himg
  refine ⟨⟨Φ, ?_, hτ.preservesOrientation_tube, fun x t u θ hx => ?_⟩, hΦ⟩
  · exact Manifold.Orientation.preserves_restrictOpens_of_comp hΦ
      (fun v => Φ.mdifferentiable (by simp) v)
      (fun x hx => (hat x hx).mdifferentiableAt (by simp))
      fun x hx => ((Manifold.Orientation.ofOther o).preservesAt_iff_other
        (Manifold.Orientation.ofOther o') ψ x).2 (hg.orientation x ((mem_complement_link hτ).1 hx))
  · rw [hΦ, hx]
    show ψ (τ (Circle.exp (t + n * θ), _)) = σ (Circle.exp t, _)
    rw [hg.gluing _ _ (Complex.exp_ne_zero _)]
    refine congrArg σ (Prod.ext ?_ rfl)
    simp only [reciprocalTwist, exp_arg_exp, zpow_neg, Circle.exp_add, Circle.exp_intCast_mul]
    exact mul_inv_cancel_right _ _

omit [T2Space M] in
/-- The core of a tube is its knot. -/
theorem coreCircle_eq (hτ : IsOrientedTube o K τ) : coreCircle τ = K :=
  hτ.range_core

/-- A surgery pair is a gluing of the sphere with itself. -/
theorem gluing_of_pair (S : GordonLuecke.SurgeryPair) :
    IsReciprocalGluing (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      S.knot.1.sphereImage S.framing S.tube S.dualTube S.map where
  tube := S.seifert
  newTube_isOpenEmbedding := S.dual_seifert.fst.isOpenEmbedding
  newTube_isLocalDiffeomorph := S.dual_seifert.fst.isLocalDiffeomorph
  contMDiffOn := coreCircle_eq S.seifert.fst ▸ S.contMDiffOn_map
  injOn := coreCircle_eq S.seifert.fst ▸ S.injOn_map
  image_compl := coreCircle_eq S.seifert.fst ▸ S.image_map
  orientation := coreCircle_eq S.seifert.fst ▸ S.orientation_map
  gluing := S.map_tube

/-- The **surgery dual of a surgery pair**: the knots, the coefficient and the tubes are those of
the pair, and so is the map of the complements. -/
def ofPair (S : GordonLuecke.SurgeryPair) :
    SurgeryDual (Manifold.Orientation.ofOther (ManifoldOrientation.sphere 3))
      (Manifold.Orientation.ofOther (ManifoldOrientation.sphere 3)) S.framing
      S.seifert.fst.tube S.dual_seifert.fst.tube :=
  (exists_of_gluing (gluing_of_pair S) S.seifert.fst S.dual_seifert.fst).choose

/-- The diffeomorphism of the complements is the map of the surgery pair. -/
theorem ofPair_apply (S : GordonLuecke.SurgeryPair) (x : S.seifert.fst.link.complement) :
    ((ofPair S).toDiffeomorph x : SphereThree) = S.map x :=
  (exists_of_gluing (gluing_of_pair S) S.seifert.fst S.dual_seifert.fst).choose_spec x

variable {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {k : Knot.Link (𝓡 3) M 1} {k' : Knot.Link (𝓡 3) N 1} {T : Knot.Tube k} {T' : Knot.Tube k'}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A knot is its only component. -/
theorem carrier_eq_range (k : Knot.Link (𝓡 3) M 1) : k.carrier = range (k 0) :=
  ciSup_unique

/-- The diffeomorphism of a surgery dual in the circle coordinates of the tubes. -/
theorem apply_circleTube (D : SurgeryDual oM oN n T T') (x : k.complement) (z : Circle) {w : ℂ}
    (hw : w ≠ 0) (hx : (x : M) = T.circleTube 0 (z, w)) :
    (D.toDiffeomorph x : N) = T'.circleTube 0 (reciprocalTwist n (z, w)) := by
  have hpol : Complex.exp ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I) = w :=
    Complex.exp_log hw
  have h := D.apply_tube x (Complex.arg z - n * w.arg) (Real.log ‖w‖) w.arg
    (by rw [hpol, sub_add_cancel, hx]; rfl)
  rw [h, hpol, ← T'.circleTube_exp]
  refine congrArg (T'.circleTube 0) (Prod.ext ?_ rfl)
  simp only [reciprocalTwist, Circle.exp_sub, Circle.exp_arg, zpow_neg, Circle.exp_intCast_mul]
  exact div_eq_mul_inv _ _

/-- A surgery dual along a zero-framed tube is a gluing with coefficient `1 / n`: the
diffeomorphism of the complements, with any values on the knot. -/
theorem exists_gluing (D : SurgeryDual oM oN n T T') (hT : T.PreservesOrientation oM)
    (h0 : T.IsZeroFramed) (c : M → N) :
    ∃ ψ : M → N, IsReciprocalGluing oM.toOther oN.toOther k.carrier n (T.circleTube 0)
      (T'.circleTube 0) ψ ∧ ∀ x : k.complement, ψ x = D.toDiffeomorph x := by
  set ψ : M → N := extend (Subtype.val : k.complement → M) (fun x => (D.toDiffeomorph x : N)) c
  have hψ : ∀ x : k.complement, ψ x = D.toDiffeomorph x := fun x =>
    Subtype.val_injective.extend_apply _ _ x
  have hcomp : ψ ∘ (Subtype.val : k.complement → M) = Subtype.val ∘ D.toDiffeomorph := funext hψ
  have hat : ∀ x : k.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ x := fun x => by
    refine contMDiffAt_subtype_iff.1 ?_
    show ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ (Subtype.val : k.complement → M)) x
    rw [hcomp]
    exact (contMDiff_subtype_val.comp D.toDiffeomorph.contMDiff) x
  have hval (x : k.complement) :
      MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : k.complement → M) x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  refine ⟨ψ, ⟨?_, T'.isOpenEmbedding_circleTube 0, T'.isLocalDiffeomorph_circleTube 0,
    fun x hx => (hat ⟨x, hx⟩).contMDiffWithinAt, fun x hx y hy e => ?_, ?_, fun x hx => ?_,
    fun z w hw => ?_⟩, hψ⟩
  · rw [carrier_eq_range]
    exact T.isSeifertFramedTube_circleTube hT h0 0
  · exact congrArg Subtype.val (D.toDiffeomorph.injective (Subtype.ext
      ((hψ ⟨x, hx⟩).symm.trans (e.trans (hψ ⟨y, hy⟩)))))
  · rw [T'.range_circleTube_core, ← carrier_eq_range]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [hψ ⟨x, hx⟩]
      exact (D.toDiffeomorph ⟨x, hx⟩).2
    · refine ⟨D.toDiffeomorph.symm ⟨y, hy⟩, (D.toDiffeomorph.symm ⟨y, hy⟩).2, ?_⟩
      rw [hψ, D.toDiffeomorph.apply_symm_apply]
  · refine (oM.preservesAt_iff_other oN ψ x).1 ?_
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : k.complement → M))
      (w := ⟨x, hx⟩) (oM.restrictOpens_preserves _ _) ?_
      ((hat ⟨x, hx⟩).mdifferentiableAt (by simp)) (hval _)
    rw [hcomp]
    exact Manifold.Orientation.PreservesAt.comp (oN.restrictOpens_preserves _ _)
      (D.preserves ⟨x, hx⟩) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (D.toDiffeomorph.mdifferentiable (by simp) _)
  · have hm : T.circleTube 0 (z, w) ∈ k.complement := T.mem_complement 0 _ hw
    exact (hψ ⟨_, hm⟩).trans (apply_circleTube D ⟨_, hm⟩ z hw rfl)

/-- A surgery dual in the three-sphere, along zero-framed oriented tubes and with nonzero
coefficient, comes from a surgery pair with the same knots, coefficient, tubes and map. -/
theorem exists_pair {k k' : Knot.Link (𝓡 3) SphereThree 1} {T : Knot.Tube k} {T' : Knot.Tube k'}
    (D : SurgeryDual (Manifold.Orientation.ofOther (ManifoldOrientation.sphere 3))
      (Manifold.Orientation.ofOther (ManifoldOrientation.sphere 3)) n T T') (hn : n ≠ 0)
    (hT : T.PreservesOrientation (Manifold.Orientation.ofOther (ManifoldOrientation.sphere 3)))
    (hT' : T'.PreservesOrientation (Manifold.Orientation.ofOther (ManifoldOrientation.sphere 3)))
    (h0 : T.IsZeroFramed) (h0' : T'.IsZeroFramed) {κ κ' : Canon.Knot}
    (hκ : κ.1.sphereImage = k.carrier) (hκ' : κ'.1.sphereImage = k'.carrier) :
    ∃ S : GordonLuecke.SurgeryPair, S.knot = κ ∧ S.dual = κ' ∧ S.framing = n ∧
      S.tube = T.circleTube 0 ∧ S.dualTube = T'.circleTube 0 ∧
      ∀ x : k.complement, S.map x = D.toDiffeomorph x := by
  obtain ⟨ψ, hg, hψ⟩ := exists_gluing D hT h0 id
  have hc : coreCircle (T.circleTube 0) = k.carrier :=
    (T.range_circleTube_core 0).trans (carrier_eq_range k).symm
  have hc' : coreCircle (T'.circleTube 0) = k'.carrier :=
    (T'.range_circleTube_core 0).trans (carrier_eq_range k').symm
  refine ⟨⟨κ, κ', n, hn, T.circleTube 0, T'.circleTube 0, hκ ▸ hg.tube, ?_, ψ, hc ▸ hg.contMDiffOn,
    hc ▸ hg.injOn, hc ▸ hg.image_compl, hc ▸ hg.orientation, hg.gluing⟩,
    rfl, rfl, rfl, rfl, rfl, hψ⟩
  rw [hκ', carrier_eq_range]
  exact T'.isSeifertFramedTube_circleTube hT' h0' 0

omit [T2Space N] in
/-- A Seifert framed tube, with its angle unrolled, is zero-framed. -/
theorem isZeroFramed_tube (h : IsSeifertFramedTube o K τ) : h.fst.tube.IsZeroFramed :=
  (h.fst.tube.isZeroFramed_iff_isSeifertFramedTube h.fst.preservesOrientation_tube).2 fun i => by
    rw [h.fst.circleTube_tube, h.fst.range_link]
    exact h

/-- **Surgery pairs are surgery duals.**  For two knots in the three-sphere with Seifert framed
tubes and a nonzero `n`, the maps of the complements of the surgery pairs are the diffeomorphisms of
the surgery duals along the same tubes with their angles unrolled. -/
theorem exists_pair_iff {κ κ' : Canon.Knot} {τ σ : Circle × ℂ → SphereThree} (hn : n ≠ 0)
    (hτ : IsSeifertFramedTube (ManifoldOrientation.sphere 3) κ.1.sphereImage τ)
    (hσ : IsSeifertFramedTube (ManifoldOrientation.sphere 3) κ'.1.sphereImage σ)
    (f : hτ.fst.link.complement → SphereThree) :
    (∃ S : GordonLuecke.SurgeryPair, S.knot = κ ∧ S.dual = κ' ∧ S.framing = n ∧ S.tube = τ ∧
        S.dualTube = σ ∧ ∀ x : hτ.fst.link.complement, S.map x = f x) ↔
      ∃ D : SurgeryDual (Manifold.Orientation.ofOther (ManifoldOrientation.sphere 3))
        (Manifold.Orientation.ofOther (ManifoldOrientation.sphere 3)) n hτ.fst.tube hσ.fst.tube,
        ∀ x, (D.toDiffeomorph x : SphereThree) = f x := by
  constructor
  · rintro ⟨S, rfl, rfl, rfl, rfl, rfl, hf⟩
    exact ⟨ofPair S, fun x => (ofPair_apply S x).trans (hf x)⟩
  · rintro ⟨D, hD⟩
    obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := exists_pair D hn hτ.fst.preservesOrientation_tube
      hσ.fst.preservesOrientation_tube (isZeroFramed_tube hτ) (isZeroFramed_tube hσ)
      hτ.fst.carrier_link.symm hσ.fst.carrier_link.symm
    exact ⟨S, h1, h2, h3, h4.trans (hτ.fst.circleTube_tube 0),
      h5.trans (hσ.fst.circleTube_tube 0), fun x => (h6 x).trans (hD x)⟩

end Published3.Links.SurgeryDual

end
