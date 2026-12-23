/-
Homeomorphisms of a surface that keep a curve up to homotopy.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappingNormalForm
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SurfaceDiffeomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.CircleLoops
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.Proofs.HomotopicCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.Proofs.SignedBands
import Canon.Lemmas.Topology.BruschlinskyTorsion
import Canon.Manifold3.Fibration.Proofs.NonseparatingCurve

/-!
# Homeomorphisms of a surface that keep a curve

Let a map from a closed oriented surface to the circle have no logarithm and a simple closed curve
as level `-1`.  A homeomorphism that keeps the orientation, the class of the map and, up to
homotopy, the curve is isotopic to a diffeomorphism that is the identity near the curve and at
finitely many other points.

## Main results

* `InstantonKnot.isConnected_compl_range`, `InstantonKnot.not_nullhomotopic`: the curve does not
  separate and is not null-homotopic.
* `InstantonKnot.exists_band_isotopic`: the diffeomorphism and the band about the curve.
-/

open Set Filter Topology Bruschlinsky
open scoped Manifold ContDiff
open Canon (IsAnnularBand SimpleClosedCurve)
open Surface (LoopHomotopic)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- A curve that is the level `-1` of a map to the circle without a logarithm does not separate the
surface. -/
theorem isConnected_compl_range [T2Space S] [ConnectedSpace S] (o : Manifold.Orientation (𝓡 2) S)
    {u : C(S, Circle)} (hu : ¬IsNull u) {γ : SimpleClosedCurve (𝓡 2) S}
    (hγ : ∀ x, u x = -1 ↔ x ∈ γ.range) : IsConnected γ.rangeᶜ := by
  obtain ⟨e, he, h0, -, hs⟩ := exists_signed_band o hu hγ isOpen_univ (subset_univ _)
  have hr : (he.parallel 0).range = γ.range := congrArg range (funext h0)
  refine ⟨nonempty_compl.2 fun h => hu ?_, hr ▸ isPreconnected_compl_core he fun hc => hu ?_⟩
  · obtain rfl : u = .const S (-1) := ContinuousMap.ext fun x => (hγ x).2 (h ▸ mem_univ x)
    exact isNull_const _
  · rwa [← cls_eq_zero_iff, ← cls_across_eq he (u := u) (fun x => ?_) hs, cls_eq_zero_iff]
    rw [hγ, ← hr]
    rfl

/-- Such a curve is not null-homotopic. -/
theorem not_nullhomotopic [T2Space S] [ConnectedSpace S] (o : Manifold.Orientation (𝓡 2) S)
    {u : C(S, Circle)} (hu : ¬IsNull u) {γ : SimpleClosedCurve (𝓡 2) S}
    (hγ : ∀ x, u x = -1 ↔ x ∈ γ.range) {c : C(Circle, S)} (hc : Function.Injective c)
    (hcγ : range c = γ.range) : ¬c.Nullhomotopic := fun h => by
  have := Canon.HasPlaneCharts.contractibleSpace_of_nullhomotopic (X := S) (fun x => ?_) hc h
    (hcγ ▸ (isConnected_compl_range o hu hγ).isPreconnected)
  · exact hu (isNull_of_contractibleSpace u)
  · obtain ⟨Φ, hΦ⟩ := Canon.exists_complexChart x
    exact ⟨Φ.toOpenPartialHomeomorph, hΦ⟩

/-- A homeomorphism that keeps the orientation, the class of a map to the circle and its level
`-1`, a curve, up to homotopy is isotopic to a diffeomorphism that is the identity near the
curve. -/
theorem exists_isotopic_eq_near {g : ℕ} (hg : 0 < g) (s : Surface.ClosedOriented S g) {φ : S ≃ₜ S}
    (hφ : s.orientation.HomeomorphPreserves s.orientation φ) {u : C(S, Circle)} (hu : ¬IsNull u)
    {γ : SimpleClosedCurve (𝓡 2) S} (hγ : ∀ x, u x = -1 ↔ x ∈ γ.range)
    (hφu : cls (u.comp (φ : C(S, S))) = cls u) (hφγ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      LoopHomotopic (fun t => φ (γ t)) fun t => γ (ε * t)) :
    ∃ f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S, s.orientation.Preserves s.orientation f ∧
      ContinuousMap.HomotopicWith (φ : C(S, S)) (f.toHomeomorph : C(S, S))
        (fun k => Function.Bijective k) ∧ ∃ U, IsOpen U ∧ γ.range ⊆ U ∧ ∀ x ∈ U, f x = x := by
  have := s.isOfType.t2Space
  have := s.isOfType.compactSpace
  have := s.isOfType.connectedSpace
  let S₀ : Canon.ClosedOrientedManifold 2 :=
    { carrier := S, orientation := s.orientation.toOther }
  obtain ⟨f₁, hf₁, -, H, hH0, hH1, hH⟩ := exists_diffeomorph_isotopic s hφ finite_empty
  have h₁ : ContinuousMap.HomotopicWith (φ : C(S, S)) (f₁.toHomeomorph : C(S, S))
      fun k => Function.Bijective k := ⟨⟨⟨H, hH0, hH1⟩, hH⟩⟩
  obtain ⟨e, he, h0, -, hs⟩ := exists_signed_band s.orientation hu hγ isOpen_univ (subset_univ _)
  -- the image of the curve is carried back to it
  have hγ₁ := loopHomotopic_of_homotopic (f := (φ : C(S, S))) (g := (f₁.toHomeomorph : C(S, S)))
    (h₁.map (·.toHomotopy)) γ.contMDiff_toFun.continuous γ.periodic
  obtain ⟨ε, hε, h⟩ := hφγ
  obtain ⟨j, hiso, hj⟩ := exists_isSmoothlyIsotopicToId_image_range_eq S₀ hg
    s.isOfType.isSurfaceOfType (β := γ.mapDiffeomorph f₁)
    (isConnected_compl_range s.orientation hu hγ) ⟨ε, hε, hγ₁.symm.trans h⟩
  obtain ⟨Φ, rfl⟩ := hiso.exists_diffeomorph
  let f₁' : Canon.markedDiffeomorphismGroup S₀.orientation (∅ : Set S₀.carrier) :=
    ⟨f₁.toHomeomorph, ⟨f₁.contMDiff, f₁.symm.contMDiff⟩,
      (s.orientation.preserves_toOther_iff _ _).2 hf₁, image_empty _⟩
  let j' : Canon.markedDiffeomorphismGroup S₀.orientation (∅ : Set S₀.carrier) :=
    ⟨Φ.toHomeomorph, ⟨Φ.contMDiff, Φ.symm.contMDiff⟩,
      hiso.isOrientationPreserving S₀.orientation, image_empty _⟩
  obtain ⟨w, hwc, -, hw, -⟩ := SimpleClosedCurve.exists_strictMono_or_strictAnti (S := S₀) (γ := γ)
    (f := j' * f₁') fun t => hj ▸ ⟨f₁ (γ t), ⟨t, rfl⟩, rfl⟩
  obtain ⟨f', σ, hσ, -, hmk, ε, hε, hf'⟩ :=
    SimpleClosedCurve.exists_mk_eq_and_apply_band (S := S₀) (j' * f₁') hwc hw he h0
  replace hf' : ∀ q : ℝ × ℝ, |q.2| < ε → f'.1 (e q) = e (σ * q.1, σ * q.2) := hf'
  -- the isotopy
  have hmk' : Canon.MappingClassGroup.mk S₀.orientation ∅ (f' * f₁'⁻¹) = 1 := by
    rw [map_mul, map_inv, hmk, map_mul, (Canon.MappingClassGroup.mk_eq_one_iff (f := j')).2 hiso,
      one_mul, mul_inv_cancel]
  obtain ⟨K, K', hK, -, hl, hr, -, hK0, hK1⟩ := Canon.MappingClassGroup.mk_eq_one_iff.1 hmk'
  have h₂ : ContinuousMap.HomotopicWith (f₁.toHomeomorph : C(S, S)) (f'.1 : C(S, S))
      fun k => Function.Bijective k := by
    refine ⟨⟨⟨⟨fun q => K (q.1, f₁ q.2), hK.continuous.comp ((continuous_subtype_val.comp
      continuous_fst).prodMk (f₁.continuous.comp continuous_snd))⟩, fun x => ?_, fun x => ?_⟩,
      fun t => (Function.bijective_iff_has_inverse.2 ⟨fun x => K' (t, x), hl t, hr t⟩).comp
        f₁.bijective⟩⟩
    · exact (congrArg (fun t : ℝ => K (t, f₁ x)) Set.Icc.coe_zero).trans (hK0 _)
    · refine (congrArg (fun t : ℝ => K (t, f₁ x)) Set.Icc.coe_one).trans ((hK1 _).trans ?_)
      exact congrArg f'.1 (f₁.symm_apply_apply x)
  have hσ1 : σ = 1 := by
    refine hσ.resolve_right fun h => hu ?_
    subst h
    have h3 : cls (u.comp (f'.1 : C(S, S))) = cls u := by
      rw [← hφu, ← pullback_cls, ← pullback_cls]
      exact pullback_eq_of_homotopic ((h₁.trans h₂).map (·.toHomotopy.symm)) _
    have hU : IsOpen (e '' {q | |q.2| < ε}) := he.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _
      (isOpen_lt continuous_snd.abs continuous_const)
    have hc : ∀ t, f'.1 (γ t) = γ (-t) := fun t => by
      rw [← h0, ← h0, hf' _ (by simpa using hε)]
      simp
    have h4 : cls u = cls (u.comp (f'.1 : C(S, S)))⁻¹ := by
      refine cls_eq_of_im_mul_im_pos (fun x => ?_) fun x hx => ?_
      · show _ ↔ (u (f'.1 x))⁻¹ = -1
        rw [inv_eq_iff_eq_inv, inv_neg, inv_one, hγ, hγ]
        refine ⟨fun ⟨t, ht⟩ => ⟨-t, ht ▸ (hc t).symm⟩, fun ⟨t, ht⟩ => ⟨-t, f'.1.injective ?_⟩⟩
        rw [hc, neg_neg, ht]
      · obtain ⟨t, rfl⟩ := (hγ x).1 hx
        filter_upwards [hU.mem_nhds ⟨(t, 0), by simpa using hε, h0 t⟩] with y ⟨q, hq, hqy⟩ hy
        subst hqy
        have hq0 : q.2 ≠ 0 := fun h => hy ((hγ _).2 ⟨q.1, by rw [← h0, ← h]⟩)
        have h5 : ((u (f'.1 (e q)))⁻¹ : Circle).1.im = -(u (e (-1 * q.1, -1 * q.2)) : ℂ).im := by
          rw [hf' q hq]
          exact (congrArg Complex.im (Circle.coe_inv_eq_conj _)).trans (Complex.conj_im _)
        refine pos_of_mul_pos_left (b := q.2 * q.2) ?_ (mul_self_nonneg _)
        calc _ < _ := mul_pos_of_neg_of_neg (hs q hq0)
              (hs (-1 * q.1, -1 * q.2) (by simpa using hq0))
          _ = (u (e q) : ℂ).im * -(u (e (-1 * q.1, -1 * q.2)) : ℂ).im * (q.2 * q.2) := by ring
          _ = _ := by rw [← h5]; rfl
    rw [cls_inv, h3, eq_neg_iff_add_eq_zero, ← cls_mul, cls_eq_zero_iff, ← pow_two] at h4
    exact isNull_of_pow two_ne_zero h4
  subst hσ1
  refine ⟨⟨f'.1.toEquiv, f'.2.1.1, f'.2.1.2⟩, (s.orientation.preserves_toOther_iff _ _).1 f'.2.2.1,
    h₁.trans h₂, e '' {q | |q.2| < ε}, ?_, ?_, ?_⟩
  · exact he.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _
      (isOpen_lt continuous_snd.abs continuous_const)
  · rintro _ ⟨t, rfl⟩
    exact ⟨(t, 0), by simpa using hε, h0 t⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hf' q hq).trans (by simp)

/-- Such a homeomorphism is isotopic to a diffeomorphism that keeps the points of a finite set off
the curve and is the identity where the map across a band about the curve is not `1`. -/
theorem exists_band_isotopic {g : ℕ} (hg : 0 < g) (s : Surface.ClosedOriented S g) {φ : S ≃ₜ S}
    (hφ : s.orientation.HomeomorphPreserves s.orientation φ) {P : Set S} (hP : P.Finite)
    {u : C(S, Circle)} (hu : ¬IsNull u) {γ : SimpleClosedCurve (𝓡 2) S}
    (hγ : ∀ x, u x = -1 ↔ x ∈ γ.range) (hγP : Disjoint γ.range P)
    (hφu : cls (u.comp (φ : C(S, S))) = cls u) (hφγ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      LoopHomotopic (fun t => φ (γ t)) fun t => γ (ε * t)) [T2Space S] :
    ∃ (e : ℝ × ℝ → S) (he : IsAnnularBand (𝓡 2) e) (f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S),
      (∀ t, e (t, 0) = γ t) ∧ cls (across he) = cls u ∧ Disjoint (range e) P ∧
        s.orientation.Preserves s.orientation f ∧ (∀ p ∈ P, f p = p) ∧
          (∀ x, across he x ≠ 1 → f x = x) ∧ ContinuousMap.HomotopicWith (φ : C(S, S))
            (f.toHomeomorph : C(S, S)) fun k => Function.Bijective k := by
  have := s.isOfType.compactSpace
  have := s.isOfType.connectedSpace
  have := hP.to_subtype
  obtain ⟨f, hf, hφf, U, hU, hγU, hfU⟩ := exists_isotopic_eq_near hg s hφ hu hγ hφu hφγ
  obtain ⟨e, he, h0, heU, hs⟩ := exists_signed_band s.orientation hu hγ
    (hU.inter hP.isClosed.isOpen_compl) fun x hx => ⟨hγU hx, disjoint_left.1 hγP hx⟩
  have hcls : cls (across he) = cls u := cls_across_eq he (fun x => by
    rw [hγ]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, (h0 t).trans ht⟩, fun ⟨t, ht⟩ => ⟨t, (h0 t).symm.trans ht⟩⟩) hs
  have hconn := isPreconnected_compl_band he (isPreconnected_compl_core he (by
    rwa [← cls_eq_zero_iff, hcls, cls_eq_zero_iff])) one_half_pos
  have hopen : IsOpen {x | ∀ q, e q = x → (1 / 2 : ℝ) < |q.2|} := by
    convert ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed.isOpen_compl
      (s := e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) using 1
    ext x
    refine ⟨fun h ⟨q, hq, hqx⟩ => (h q hqx).not_ge (abs_le.2 hq.2), fun h q hq => ?_⟩
    refine not_le.1 fun hq2 => h ⟨(Int.fract q.1, q.2), ⟨⟨Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩, abs_le.1 hq2⟩, ?_⟩
    rw [← hq, ← he.apply_add_int (Int.fract q.1) q.2 ⌊q.1⌋, Int.fract_add_floor]
  have hP1 : ∀ q, e q ∉ P := fun q => (heU (mem_range_self q)).2
  have hfe : ∀ q, f (e q) = e q := fun q => hfU _ (heU (mem_range_self q)).1
  obtain ⟨h, hh, hhW, ho, hi⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓡 2) (M := S) (by simp) hopen hconn (fun x _ => BoundarylessManifold.isInteriorPoint)
    (x := fun p : P => f p) (y := Subtype.val) (f.injective.comp Subtype.val_injective)
    Subtype.val_injective (fun p q hq => (hP1 q (f.injective ((hfe q).trans hq) ▸ p.2)).elim)
    fun p q hq => (hP1 q (hq ▸ p.2)).elim
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := hi.exists_family
  refine ⟨e, he, f.trans h, h0, hcls, disjoint_left.2 ?_, hf.diffeomorph_trans (ho _),
    fun p hp => hh ⟨p, hp⟩, fun x hx => ?_, hφf.trans ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact hP1 q
  · obtain ⟨q, rfl⟩ : x ∈ range e := by
      by_contra hx'
      exact hx (show IsAnnularBand.dualMap e x = 1 from Function.extend_apply' _ _ _ hx')
    refine (congrArg h (hfe q)).trans (hhW _ fun hW => hx ?_)
    exact (he.dualMap_apply q).trans (PropertyP.phase_eq_one_iff.2 (hW q rfl).le)
  · refine ⟨⟨⟨⟨fun q => Ψ q.1 (f q.2), hΨ.continuous.comp ((continuous_subtype_val.comp
      continuous_fst).prodMk (f.continuous.comp continuous_snd))⟩, fun x => ?_, fun x => ?_⟩,
      fun t => (Ψ t).bijective.comp f.bijective⟩⟩
    · exact (congrArg (fun t : ℝ => Ψ t (f x)) Set.Icc.coe_zero).trans (hΨ0 _)
    · exact (congrArg (fun t : ℝ => Ψ t (f x)) Set.Icc.coe_one).trans (hΨ1 _)

end FurtherProofs.InstantonKnot
