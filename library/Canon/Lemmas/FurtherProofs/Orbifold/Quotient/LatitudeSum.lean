/-
Sums along the circles of latitude over a quotient by an involution.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ConjugateForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SymmetricSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ThinSum
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FamilyBelow
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Quotient
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormAlgebra
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnCover
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Involution

/-!
# Sums along the circles of latitude over a quotient

Let an orbifold be the quotient of a manifold by an involution, and let this manifold be the sum of
a cylinder and the projective plane, such that the involution is complex conjugation on the side of
the plane.  If the bundle is there that of the functions and self-dual two-forms, then the metrics
and terms for all circles of latitude are metrics and terms over the orbifold.

## Main definition

* `FurtherProofs.Orbifold.IsConjugateSum F N m S`: such sums `S`.

## Main result

* `FurtherProofs.Orbifold.exists_isThin_below`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter Manifold Kirby
open FurtherProofs.InstantonKnot (CircleSum LatitudeSum jTurn latitudeBundle latitudeCover
  latitudeFrame latitudeMap quaternionRotation quaternionRotation_apply quaternionTurn_mul_apply
  rotationPart rotationPart_mem)
open FurtherProofs.InstantonKnot.Circuit (conjugate conjugate_conjugate share share_conjugate)
open FurtherProofs.PropertyP (quaternionTurn)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- The involution keeps the points which are not regular. -/
theorem OrbifoldSpace.IsInvolution.move_eq_of_notMem {s : Finset (Move I X)} {m : Move I X}
    (h : IsInvolution s m) (hX : IsSharp I X) {y : Cover I X} (hy : y ∉ regular) :
    move m y = y := by
  by_contra hne
  obtain ⟨A, B, hA, hB, hyA, hyB, hAB⟩ := t2_separation hne
  have hc : Continuous (move m : Cover I X → Cover I X) :=
    continuousOn_univ.1 (h.source_eq ▸ (move m).continuousOn)
  refine hy (hX y ⟨B ∩ move m ⁻¹' A, (hB.inter (hA.preimage hc)).mem_nhds ⟨hyB, hyA⟩,
    fun u hu v hv huv => ?_⟩)
  obtain h1 | h1 := h.eq_or_eq_move huv
  · exact h1.symm
  · exact (disjoint_left.1 hAB hu.2 (h1 ▸ hv.1)).elim

variable {T : MetricFrame I X 4}

/-- The manifold over the orbifold is the sum `S` of the cylinder over `N` and the projective plane.
The involution `m` is complex conjugation on the side of the plane, and there the bundle `F` is that
of the functions and self-dual two-forms.  On the side of the cylinder `m` is given by a map of the
slice which keeps the tubes about the core. -/
structure IsConjugateSum (F : QuaternionBundle T) (N : InstantonKnot.SliceDatum (𝓡 3))
    (m : Move I X)
    (S : CircleSum N.Slice ProjectivePlane (Cover I X) (latitudeMap (1 / 2)) Real.pi) : Prop where
  isIdentification :
    N.bundle.toMetricBundle.cylinder.IsIdentification F.onCover.toMetricBundle S.outer
  isPositive : latitudeFrame.IsPositive T.cover S.inner
  move_inner {p : ProjectivePlane} :
    p ∈ S.inner.source → move m (S.inner p) = S.inner (conjugate p)
  exists_move_outer : ∃ τ : N.Slice → N.Slice,
    (∀ q ∈ S.outer.source, move m (S.outer q) = S.outer (q.1, τ q.2)) ∧
      ∀ p, ∃ p', τ (S.tube p) = S.tube p' ∧ ‖p'.2‖ = ‖p.2‖
  exists_isCovered : ∃ (O : Set X) (hO : IsOpen O) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
    (∀ x p q, U x (p * q) = U x p * U x q) ∧
      F.toMetricBundle.IsCovered T.selfDualAlgebra.toMetricBundle (.ofSet O hO) U ∧
        ∀ p ∈ S.inner.source, proj (S.inner p) ∈ O

/-- Complex conjugation keeps the tubes about the middle circle of latitude. -/
private theorem conjugate_mem_compl {r : ℝ} {p : ProjectivePlane}
    (hp : p ∈ (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r})ᶜ) :
    conjugate p ∈ (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r})ᶜ := by
  rintro ⟨v, hv, hvp⟩
  refine hp ⟨(-v.1, InstantonKnot.reflectSlice v.2), ?_, ?_⟩
  · simpa using hv
  · rw [InstantonKnot.reflectSlice_apply, ← InstantonKnot.conjugate_latitudeMap, hvp,
      conjugate_conjugate]

/-- At regular points the moves carry the frames to the frames. -/
private theorem derivMatrix_move {m : Move I X} {y : Cover I X} (hy : y ∈ (move m).source)
    (hr : y ∈ regular) : T.cover.derivMatrix T.cover (move m) y = 1 := by
  refine T.cover.eq_of_sum_smul_frame_eq (x := move m y) fun i => ?_
  refine (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ (move m) y i).symm.trans
    ((T.mfderiv_frame i ⟨hy, .inl hr⟩).trans ?_)
  simp [Matrix.one_apply]

variable {F : QuaternionBundle T} {N : InstantonKnot.SliceDatum (𝓡 3)} {m : Move I X}
  {s : Finset (Move I X)}
  {S : CircleSum N.Slice ProjectivePlane (Cover I X) (latitudeMap (1 / 2)) Real.pi}

/-- Complex conjugation keeps the side of the plane. -/
theorem conjugate_mem_source {p : ProjectivePlane} (hp : p ∈ S.inner.source) :
    conjugate p ∈ S.inner.source := by
  rw [S.source_inner] at hp ⊢
  exact conjugate_mem_compl hp

variable [I.Boundaryless]

/-- **The odd bundle of the plane** is carried to the bundle, and conjugation to the involution. -/
private theorem IsConjugateSum.exists_isCovered_inner (h : IsConjugateSum F N m S)
    (hs : IsInvolution s m) : ∃ V : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (∀ x p q, V x (p * q) = V x p * V x q) ∧
        latitudeBundle.IsCovered F.onCover.toMetricBundle S.inner V ∧
          ∀ p ∈ S.inner.source, p ∈ latitudeCover.source none → ∀ v w,
            latitudeBundle.turn (none : latitudeCover.Index) (conjugate p) w =
              jTurn (latitudeBundle.turn (none : latitudeCover.Index) p v) →
            S.inner p ∈ regular → V (conjugate p) w = V p v := by
  obtain ⟨O, hO, U, hmul, hU, hSO⟩ := h.exists_isCovered
  obtain ⟨Φ, hΦm, hΦ, hΦU⟩ := QuaternionBundle.exists_isCovered_onCover hmul hU
  obtain ⟨V₀, h0, h1, h2⟩ := InstantonKnot.exists_isCovered_selfDualAlgebra_latitudeFrame
  have hS0 {p} (hp : p ∈ S.inner.source) : p ≠ latitudeMap (1 / 2) 0 := by
    rintro rfl
    rw [S.source_inner] at hp
    exact hp ⟨0, by simpa using S.radius_pos.le, rfl⟩
  have ht (A : Matrix (Fin 4) (Fin 4) ℝ) :
      (rotationPart A)ᵀ ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    InstantonKnot.transpose_mem (rotationPart_mem A)
  have hL (A p) : InstantonKnot.polarTurn A p = quaternionTurn (rotationPart A)ᵀ p :=
    quaternionRotation_apply _ p
  let B (p : ProjectivePlane) := latitudeFrame.derivMatrix T.cover S.inner p
  have hB {p} (hp : p ∈ S.inner.source) : 0 < (B p).det := by
    obtain ⟨B', hB', h3⟩ := h.isPositive.exists_matrix p hp
    rwa [show B p = B' from T.cover.eq_of_sum_smul_frame_eq (x := S.inner p) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ S.inner p i).symm.trans (h3 i)]
  have h3 := (h1.trans (InstantonKnot.isCovered_selfDualAlgebra h.isPositive.contMDiffOn
    h.isPositive.contMDiffOn_symm fun p hp => hB hp)
      contMDiff_id.contMDiffOn).trans (hΦ.symm contMDiff_id.contMDiffOn)
        (h.isPositive.contMDiffOn.comp' contMDiff_id.contMDiffOn)
  refine ⟨fun p => (V₀ p).trans ((InstantonKnot.polarTurn (B p)).trans (Φ (S.inner p)).symm),
    fun x p q => ?_, fun k l p hp hk hl => h3 k l p ⟨⟨hS0 hp, hp⟩, hSO p hp⟩ hk hl,
    fun p hp hp' v w hvw hr => ?_⟩
  · refine (Φ (S.inner x)).injective ?_
    simp [hΦm, h0, InstantonKnot.polarTurn_mul]
  have hpc := conjugate_mem_source hp
  have hpm : S.inner p ∈ (move m).source := hs.source_eq ▸ mem_univ _
  set D := latitudeFrame.derivMatrix latitudeFrame conjugate p
  have hD := InstantonKnot.derivMatrix_conjugate_mem p
  -- the derivatives
  have h4 : B p = D * B (conjugate p) := by
    have hm (y : Cover I X) : MDifferentiableAt I I (move m) y :=
      ((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds
        (hs.source_eq ▸ mem_univ y))).mdifferentiableAt (by simp)
    have hS {q} (hq : q ∈ S.inner.source) : MDifferentiableAt (𝓡 4) I S.inner q :=
      (h.isPositive.contMDiffOn.contMDiffAt (S.inner.open_source.mem_nhds hq)).mdifferentiableAt
        (by simp)
    have h5 := InstantonKnot.MetricFrame.derivMatrix_comp (T'' := latitudeFrame) (T' := T.cover)
      (T := T.cover) (hm _) (hS hp)
    rw [derivMatrix_move hpm hr, mul_one] at h5
    refine h5.symm.trans (Eq.trans ?_ (InstantonKnot.MetricFrame.derivMatrix_comp (f := conjugate)
      (T' := latitudeFrame) (hS hpc)
        ((InstantonKnot.Circuit.contMDiff_conjugate p).mdifferentiableAt (by simp))))
    refine InstantonKnot.MetricFrame.derivMatrix_congr ?_
    filter_upwards [S.inner.open_source.mem_nhds hp] with q hq using h.move_inner hq
  have h5 : (rotationPart (B p))ᵀ = (rotationPart (B (conjugate p)))ᵀ * Dᵀ := by
    have h6 := InstantonKnot.rotationPart_mul_mul (hB hpc) hD (one_mem _)
    rw [mul_one, mul_one, ← h4] at h6
    rw [h6, Matrix.transpose_mul]
  have h6 : Φ (S.inner (conjugate p)) = Φ (S.inner p) := by
    rw [← h.move_inner hp, hΦU _ ((move_mem_regular_iff m hpm).2 hr)
      (by rw [proj_move m hpm]; exact hSO p hp), proj_move m hpm, hΦU _ hr (hSO p hp)]
  refine (congrArg (fun e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => e.symm _) h6).trans
    (congrArg (Φ (S.inner p)).symm ?_)
  show InstantonKnot.polarTurn (B (conjugate p)) (V₀ (conjugate p) w) =
    InstantonKnot.polarTurn (B p) (V₀ p v)
  rw [h2 p hp' (hS0 hp) v w hvw, hL, hL, h5,
    quaternionTurn_mul_apply (ht _) (InstantonKnot.transpose_mem hD)]

/-- **Sums along the circles of latitude over a quotient.**  There are radii of the tubes such that
the tubes are thin, and such that the metrics and terms for all circles of latitude are metrics and
terms over the orbifold, if the slice has no perturbation.  The involution carries the terms over
the manifold with the connections. -/
theorem exists_isThin_below [T2Space X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane]
    (hX : IsSharp I X) (hs : IsInvolution s m) :
    ∃ ρ : Fin 3 → ℝ, 0 < ρ 0 ∧ ρ 0 < ρ 1 ∧ 2 * ρ 1 ≤ ρ 2 ∧ ρ 2 < 1 / 16 ∧
      ∀ {N : InstantonKnot.SliceDatum (𝓡 3)} {T : MetricFrame I X 4} {F : QuaternionBundle T}
        {W : F.onCover.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}
        {S : CircleSum N.Slice ProjectivePlane (Cover I X) (latitudeMap (1 / 2)) Real.pi},
        S.radius = ρ → IsConjugateSum F N m S → N.term = 0 →
        (∀ p, (W.endAt (.inl 0)).map p = S.outer (p.1 - 1, p.2)) →
        (∀ p, (W.endAt (.inr 0)).map p = S.outer (p.1 + 1, p.2)) → S.size 2 < 1 →
        ∃ (r : ℝ) (hr : S.radius 0 < r) (hr' : r < S.radius 1)
          (hu : IsClosed (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r})) (D : LatitudeSum W),
          D.sum = S.shrink le_rfl (S.strictMono_size (by decide)) hr.le hr' hu ∧ D.IsThin ∧
            (∀ c, ∀ C ⊆ (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ D.width})ᶜ,
              (D.family c).IsOff (D.sum.inner '' C)) ∧
            ∀ c > 0, ∃ P : Family F ℝ, P.fixedTerm = 0 ∧ P.core = proj '' (D.family c).core ∧
              (∀ l, (P.metric l).cover = (D.family c).metric l) ∧
              (∀ π : X → ℝ, (∀ j, ((D.family c).localTerm j).IsLocalOver (π ∘ proj)) →
                ∀ j, (P.localTerm j).IsLocalOver π) ∧
              (∃ C, IsCompact C ∧ C ⊆ proj '' (S.inner ''
                (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ S.radius 2})ᶜ) ∧ P.IsWithin C) ∧
              (∀ l A, F.IsConnection A → (D.family c).term l (A ∘ proj) = P.term l A ∘ proj) ∧
              (P.problem fun _ _ => ()).IsBelow ((D.family c).problem fun _ _ => ()) s := by
  obtain ⟨ρ, h0, h1, h2, h3, h4⟩ := InstantonKnot.exists_isThin I (Cover I X)
  refine ⟨ρ, h0, h1, h2, h3, fun {N T F W S} hSρ hS hN hWo hWo' hS1 => ?_⟩
  obtain ⟨V, hVm, hV, hVc⟩ := hS.exists_isCovered_inner hs
  have hN0 (B) (hB : N.bundle.IsConnection B) : N.term.toFun B = 0 := by
    rw [hN]
    rfl
  obtain ⟨r, hr, hr', hu, D, hDS, hthin, hoff, hins, r₀, hr₀, hr₀', hu₀, f, hD⟩ :=
    h4 (b := S.size 2 + 1) S hSρ hS.isIdentification hS.isPositive hVm hV hWo hWo' hS1
      (lt_add_one _) (by rw [hN]; exact fun _ _ _ => rfl)
  refine ⟨r, hr, hr', hu, D, hDS, hthin, hoff, fun c hc => ?_⟩
  have he : InstantonKnot.IsConjugationAlong F.onCover (S.inner.restrOpen _ hu₀.isOpen_compl)
      ((move m).restrOpen regular isOpen_regular) :=
    { isIdentification := F.isIdentification_move m
      apply_mem := fun {y} hy => ⟨hs.source_eq ▸ mem_univ _, (move_mem_regular_iff m hy.1).2 hy.2⟩
      apply_apply := fun {y} _ => hs.move_move y
      conjugate_mem := fun {p} hp => ⟨conjugate_mem_source hp.1, conjugate_mem_compl hp.2⟩
      apply_eq := fun hp _ => hS.move_inner hp.1
      mem_source := fun {p} hp hne => ⟨hs.source_eq ▸ mem_univ _, by_contra fun h5 => hne
        (S.inner.injOn (conjugate_mem_source hp.1) hp.1
          ((hS.move_inner hp.1).symm.trans (hs.move_eq_of_notMem hX h5)))⟩ }
  have hf (p : ProjectivePlane) : f (fun j => share j (conjugate p)) = f fun j => share j p := by
    simp only [share_conjugate]
  have hj (p) (hp : p ∈ D.sum.inner.source) :
      p ∈ (S.inner.restrOpen _ hu₀.isOpen_compl).source ∧
        S.inner.restrOpen _ hu₀.isOpen_compl p = D.sum.inner p := by
    rw [hDS] at hp ⊢
    exact ⟨⟨hp.1, fun h5 => hp.2 (image_mono (fun v hv => le_trans hv hr₀'.le) h5)⟩, rfl⟩
  have h5 (l) (a) (ha : a ∈ s) (y) (hy : y ∈ regular) :
      ((D.family c).metric l).toFun (move a y) = ((D.family c).metric l).toFun y := by
    by_cases ham : a = m
    · rw [ham, D.metric_family]
      exact hD.metric_apply_of_mem he hf l ⟨hs.source_eq ▸ mem_univ y, hy⟩
    · rw [hs.move_eq ha ham]
  -- the moves carry the terms with the connections
  have h6 {l : ℝ} {A B : Cover I X → PropertyP.FormSpace} {a : Move I X} (ha : a ∈ s)
      (hA : F.onCover.IsConnection A) (hB : F.onCover.IsConnection B)
      (hAB : ∀ y ∈ regular, B y = A (move a y)) {y : Cover I X} (hy : y ∈ regular) :
      (D.family c).term l B y = (D.family c).term l A (move a y) := by
    by_cases ham : a = m
    · rw [ham] at hAB ⊢
      exact (hD.term_apply_of_mem he hN0 hj hf (fun p hp hp' v w hvw hpe =>
        hVc p hp.1 hp' v w hvw hpe.2) hc l hA hB (fun x hx => (hAB x hx.2).symm)
          ⟨hs.source_eq ▸ mem_univ y, hy⟩).symm
    · rw [hs.move_eq ha ham, hB.1.eq_of_dense hA.1 dense_regular fun y hy =>
        (hAB y hy).trans (congrArg A (hs.move_eq ha ham y))]
  obtain ⟨P, hP, hPc, hPm, hPl, hPs, hPt⟩ := Family.exists_below hs.isUniformized (D.family c)
    (fun A hA => D.fixedTerm_eq_zero hN0 c hA) h5 fun l A hA a ha y hy =>
      have hA' := QuaternionBundle.isConnection_comp_proj_iff.2 hA
      (h6 ha hA' hA' (fun y _ => congrArg A
        (proj_move a (hs.isUniformized.subset_source ha (mem_univ y))).symm) hy).symm
  -- the terms
  obtain ⟨K, hKS, hK, hKD⟩ := hins c
  have h7 (y) (hy : y ∈ K) : (proj '' K).indicator (1 : X → ℝ) (proj y) = 1 :=
    indicator_of_mem (mem_image_of_mem _ hy) _
  have h8 := hPl ((proj '' K).indicator 1) fun j => (hKD j).2 _ fun x hx y hy =>
    (h7 x hx).trans (h7 y hy).symm
  refine ⟨P, hP, hPc, hPm, hPl, ⟨proj '' K, hK.image continuous_proj, image_mono hKS,
    hP ▸ ⟨empty_subset _, fun _ _ _ => rfl⟩, fun j => ⟨hPs _ (fun j => (hKD j).1.trans
      (subset_preimage_image _ _)) j, fun {f g} hfg x hx => h8 j f g x fun y hy => hfg ?_⟩⟩, hPt,
    { metric_eq := fun l => (hPm l).symm
      term_comp := fun l _ hA => hPt l _ hA
      condition_comp := fun _ _ _ => rfl
      term_move := fun _ _ _ _ ha hA hB hAB _ hy => h6 ha hA hB hAB hy
      condition_move := fun _ _ _ _ _ _ _ _ => rfl }⟩
  by_contra h9
  rw [indicator_of_notMem h9, indicator_of_mem hx] at hy
  exact zero_ne_one hy

end FurtherProofs.Orbifold
