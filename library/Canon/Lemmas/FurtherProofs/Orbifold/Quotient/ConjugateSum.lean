/-
Sums of a cylinder and the projective plane, with an involution, and their quotients.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Descent
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CoverIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.JoinedBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegaugeCover
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.LatitudeSum
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Trajectories

/-!
# Quotients of symmetric sums

A four-manifold is the sum of a cylinder and the projective plane.  An involution of it is complex
conjugation on the side of the plane, and comes from an involution of the slice on the other side.
Then a bundle over the quotient of the slice, which consists of functions and one-forms along the
tube of the sum, gives a bundle over the quotient of the four-manifold.

## Main definition

* `FurtherProofs.Orbifold.IsSymmetricSum m' m S`: the involutions fit.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsInvolution.exists_openPartialHomeomorph`: maps of
  quotients.
* `FurtherProofs.Orbifold.IsSymmetricSum.exists_isConjugateSum`: the bundle.
-/

open scoped Manifold ContDiff Topology Quaternion ComplexConjugate MeasureTheory
open Set Manifold
open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot (CircleSum latitudeFrame latitudeMap tubeBox tubeBox_mono)
open FurtherProofs.InstantonKnot.Circuit (conjugate)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {s : Finset (Move I X)} {m : Move I X} (h : OrbifoldSpace.IsInvolution s m)
  (hX : IsSharp I X)
include h hX

/-- The points which are not regular are alone in their fibres. -/
theorem OrbifoldSpace.IsInvolution.eq_of_notMem {y z : Cover I X} (hy : y ∉ regular)
    (hz : proj z = proj y) : z = y :=
  (h.eq_or_eq_move hz.symm).elim id fun h1 => h1.trans (h.move_eq_of_notMem hX hy)

/-- **Equivariant maps** of manifolds are maps of their quotients. -/
theorem OrbifoldSpace.IsInvolution.exists_openPartialHomeomorph {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X']
    [OrbifoldSpace I' X'] {s' : Finset (Move I' X')} {m' : Move I' X'}
    (h' : OrbifoldSpace.IsInvolution s' m') (hX' : IsSharp I' X')
    {φ : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (hφ : ContMDiffOn I' I ∞ φ φ.source)
    (hφ' : ContMDiffOn I I' ∞ φ.symm φ.target)
    (hm : ∀ u ∈ φ.source, move m' u ∈ φ.source ∧ move m (φ u) = φ (move m' u)) :
    ∃ j : OpenPartialHomeomorph X' X, j.source = proj '' φ.source ∧
      (∀ u ∈ φ.source, proj u ∈ j.source ∧ proj (φ u) = j (proj u)) ∧
        ∀ x ∈ j.source, lift x ∈ φ.source := by
  obtain ⟨j, h1, h2, -⟩ := hX'.exists_openPartialHomeomorph hX hφ hφ' fun u hu v hv => by
    constructor
    · intro huv
      obtain h3 | h3 := h.eq_or_eq_move huv
      · rw [φ.injOn hv hu h3]
      · rw [φ.injOn hv (hm u hu).1 (h3.trans (hm u hu).2), h'.proj_move]
    · intro huv
      obtain rfl | rfl := h'.eq_or_eq_move huv
      · rfl
      · rw [← (hm u hu).2, h.proj_move]
  refine ⟨j, h1, fun u hu => ⟨h1 ▸ mem_image_of_mem _ hu, (h2 u hu).symm⟩, fun x hx => ?_⟩
  rw [h1] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  obtain h3 | h3 := h'.eq_or_eq_move (proj_lift (proj u)).symm
  · rwa [h3]
  · rw [h3]
    exact (hm u hu).1

end General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {N : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N.Slice)]

/-- The involution `m` of the sum `S` is complex conjugation on the side of the plane, and on the
side of the cylinder it is the involution `m'` of the slice, which turns the core of the tube. -/
structure IsSymmetricSum (m' : Move (𝓡 3) N.Slice) (m : Move I X)
    (S : CircleSum N.onCover.Slice ProjectivePlane (Cover I X) (latitudeMap (1 / 2)) Real.pi) :
    Prop where
  move_tube (z : Circle) (w : ℂ) : move m' (S.tube (z, w)) = S.tube (z⁻¹, conj w)
  move_inner {p : ProjectivePlane} :
    p ∈ S.inner.source → move m (S.inner p) = S.inner (conjugate p)
  move_outer {q : ℝ × N.onCover.Slice} :
    q ∈ S.outer.source → move m (S.outer q) = S.outer (q.1, move m' q.2)

variable {m' : Move (𝓡 3) N.Slice} {m : Move I X} {s' : Finset (Move (𝓡 3) N.Slice)}
  {s : Finset (Move I X)}
  {S : CircleSum N.onCover.Slice ProjectivePlane (Cover I X) (latitudeMap (1 / 2)) Real.pi}

/-- The involution keeps the side of the cylinder. -/
theorem IsSymmetricSum.move_mem_source (h : IsSymmetricSum m' m S)
    (hs' : OrbifoldSpace.IsInvolution s' m') {q : ℝ × N.onCover.Slice} (hq : q ∈ S.outer.source) :
    (q.1, move m' q.2) ∈ S.outer.source :=
  S.source_outer.ge fun ⟨h1, ⟨z, w⟩, h2, h3⟩ => S.source_outer.le hq
    ⟨h1, (z⁻¹, conj w), (Complex.norm_conj w).trans_le h2, (h.move_tube z w).symm.trans
      ((congrArg (move m') h3).trans (hs'.move_move q.2))⟩

/-- The map of the quotients on the side of the cylinder. -/
private theorem IsSymmetricSum.exists_openPartialHomeomorph (h : IsSymmetricSum m' m S)
    (hs : OrbifoldSpace.IsInvolution s m) (hs' : OrbifoldSpace.IsInvolution s' m')
    (hX : IsSharp I X) (hN : IsSharp (𝓡 3) N.Slice)
    (ho : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) I ∞ S.outer S.outer.source)
    (ho' : ContMDiffOn I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ S.outer.symm S.outer.target) :
    let φ : OpenPartialHomeomorph (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N.Slice)) (Cover I X) := S.outer
    ∃ j : OpenPartialHomeomorph (ℝ × N.Slice) X, j.source = proj '' φ.source ∧
      (∀ u ∈ φ.source, proj u ∈ j.source ∧ proj (φ u) = j (proj u)) ∧
        ∀ x ∈ j.source, lift x ∈ φ.source :=
  hs.exists_openPartialHomeomorph hX hs'.prod hN.prod ho ho' fun _ hu =>
    ⟨h.move_mem_source hs' hu, h.move_outer hu⟩

/-- Smaller sides. -/
theorem IsSymmetricSum.shrink (h : IsSymmetricSum m' m S) {b r : ℝ} (hb : S.size 0 ≤ b)
    (hb' : b < S.size 1) (hr : S.radius 0 ≤ r) (hr' : r < S.radius 1)
    (hu : IsClosed (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r})) :
    IsSymmetricSum m' m (S.shrink hb hb' hr hr' hu) :=
  ⟨h.move_tube, fun hp => h.move_inner hp.1, fun hq => h.move_outer hq.1⟩

/-- **A bundle which is the cylinder over the regular points** of the side of the cylinder is the
cylinder there after a change of the frames and of the fibres over the other points. -/
theorem IsSymmetricSum.exists_regauge [I.Boundaryless] (h : IsSymmetricSum m' m S)
    (hs : OrbifoldSpace.IsInvolution s m) (hs' : OrbifoldSpace.IsInvolution s' m')
    (hX : IsSharp I X) (hN : IsSharp (𝓡 3) N.Slice) {T : MetricFrame I X 4} (F : QuaternionBundle T)
    (ho : N.onCover.bundle.cylinder.IsIdentificationOn F.onCover.toMetricBundle S.outer
      (isOpen_regular (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (X := ℝ × N.Slice))) :
    ∃ (R : X → Matrix (Fin 4) (Fin 4) ℝ)
      (hR : ∀ x, R x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (hm : ∀ i l, Measurable[borel X] fun x => R x i l) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (hU : ∀ k p, @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
        F.cover.turn k y ((U (proj y)).symm p)) (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
      (j : OpenPartialHomeomorph (ℝ × N.Slice) X),
      N.onCover.bundle.toMetricBundle.cylinder.IsIdentification
        (F.regauge hR hm U hU hmul).onCover.toMetricBundle S.outer ∧
      N.bundle.cylinder.toMetricBundle.IsIdentification
        (F.regauge hR hm U hU hmul).toMetricBundle j ∧
      j.source = (fun q => (q.1, proj q.2)) '' S.outer.source ∧
      (∀ q ∈ S.outer.source, j (q.1, proj q.2) = proj (S.outer q)) ∧
      ∀ x, x ∉ j.target ∨ (lift x : Cover I X) ∈ regular → R x = 1 ∧ U x = .refl ℝ ℍ[ℝ] := by
  let φ : OpenPartialHomeomorph (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N.Slice)) (Cover I X) := S.outer
  have hfix {y} (hy : y ∈ S.outer.source)
      (hr : y ∉ (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N.Slice)))) :
      move m (S.outer y) = S.outer y :=
    (h.move_outer hy).trans (congrArg S.outer (hs'.prod.move_eq_of_notMem hN.prod hr))
  obtain ⟨R, hR, hm, U, hU, hmul, h1, h2⟩ := F.exists_regauge_onCover dense_regular
    (F' := N.onCover.bundle.cylinder) (e := φ) ho fun y hy hr z hz =>
      (hs.eq_or_eq_move hz.symm).elim id fun h1 => h1.trans (hfix hy hr)
  obtain ⟨j, hjs, hjφ, hl⟩ := h.exists_openPartialHomeomorph hs hs' hX hN ho.contMDiffOn
    ho.contMDiffOn_symm
  refine ⟨R, hR, hm, U, hU, hmul, j, h1, MetricBundle.isIdentification_of_cover hN.prod hX
    (fun u hu z hz => hs.eq_of_notMem hX hu hz) hjφ hl h1, hjs, fun q hq => (hjφ q hq).2.symm,
    fun x hx => h2 x fun y hy hyx => ?_⟩
  by_contra hr
  obtain hx | hx := hx
  · obtain ⟨h3, h4⟩ := hjφ y hy
    exact hx (hyx ▸ h4 ▸ j.map_source h3)
  · exact hs.move_ne (lift_mem_regular_iff.1 (hyx ▸ hx)) (hfix hy hr)

/-- A closed part of the quotient which contains the side of the cylinder off a smaller tube. -/
theorem IsSymmetricSum.exists_isClosed [T2Space X] (h : IsSymmetricSum m' m S)
    (hs : OrbifoldSpace.IsInvolution s m) (hs' : OrbifoldSpace.IsInvolution s' m') {b : ℝ}
    (hb : S.size 0 < b) : ∃ C : Set X, IsClosed C ∧
      (∀ q ∉ tubeBox S.tube b, proj (S.outer q) ∈ C) ∧
        ∀ x ∈ C, ∃ q ∈ S.outer.source, proj (S.outer q) = x := by
  let A : Set (ℝ × N.onCover.Slice) :=
    {q | |q.1| < b ∧ ∃ p : Circle × ℂ, ‖p.2‖ < b ∧ S.tube p = q.2}ᶜ
  have hAc : IsClosed A := (((isOpen_lt continuous_abs continuous_const).preimage
    continuous_fst).inter ((S.isTube.isLocalDiffeomorph.isOpenMap _ (isOpen_lt continuous_snd.norm
      continuous_const)).preimage continuous_snd)).isClosed_compl
  have hA : A ⊆ S.outer.source := S.source_outer.symm ▸ compl_subset_compl.2
    fun q hq => ⟨hq.1.trans_lt hb, hq.2.imp fun p hp => hp.imp_left fun h => h.trans_lt hb⟩
  refine ⟨proj '' (S.outer '' A), ?_, fun q hq => ⟨_, ⟨q, fun h => hq
    ⟨h.1.le, h.2.imp fun p hp => hp.imp_left le_of_lt⟩, rfl⟩, rfl⟩, ?_⟩
  · refine (isOpenMap_proj.isQuotientMap continuous_proj fun x =>
      ⟨(lift x : Cover I X), proj_lift x⟩).isClosed_preimage.1
        ((congrArg IsClosed ?_).mpr (S.isClosed_image_outer hAc hA))
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨_, ⟨q, hq, rfl⟩, hqy⟩
    obtain rfl | rfl := hs.eq_or_eq_move hqy
    · exact mem_image_of_mem _ hq
    · exact ⟨(q.1, move m' q.2), fun ⟨h1, ⟨z, w⟩, h2, h3⟩ => hq
        ⟨h1, (z⁻¹, conj w), (Complex.norm_conj w).trans_lt h2,
          (h.move_tube z w).symm.trans ((congrArg (move m') h3).trans (hs'.move_move q.2))⟩,
        (h.move_outer (hA hq)).symm⟩
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hA hq, rfl⟩

/-- **The bundle over the quotient of a symmetric sum.**  Over the part `P` it consists of functions
and self-dual two-forms, and on the side of the cylinder it is the given one. -/
theorem IsSymmetricSum.exists_isConjugateSum [I.Boundaryless] [T2Space X]
    (h : IsSymmetricSum m' m S) (hs : OrbifoldSpace.IsInvolution s m)
    (hs' : OrbifoldSpace.IsInvolution s' m') (hX : IsSharp I X) (hN : IsSharp (𝓡 3) N.Slice)
    {T₀ : MetricFrame I X 4} (ho : N.frame.cover.cylinder.IsPositive T₀.cover S.outer)
    (hi : latitudeFrame.IsPositive T₀.cover S.inner) {O : Set N.Slice} (hO : IsOpen O)
    (hB : N.frame.formAlgebra.AgreesAlong N.bundle.toMetricBundle (.ofSet O hO)) {P : Set X}
    (hP : IsOpen P) (hPi : ∀ p ∈ S.inner.source, proj (S.inner p) ∈ P)
    (hPo : ∀ q ∈ S.outer.source, proj (S.outer q) ∈ P → proj q.2 ∈ O) {b : ℝ} (hb : S.size 0 < b)
    (hb' : b < S.size 1) (hu : IsClosed (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ S.radius 0})) :
    let S' := S.shrink hb.le hb' le_rfl (S.strictMono_radius (by decide : (0 : Fin 3) < 1)) hu
    ∃ (T : MetricFrame I X 4) (F : QuaternionBundle T) (j : OpenPartialHomeomorph (ℝ × N.Slice) X),
      T.IsPositive T₀ (.refl X) ∧ IsConjugateSum F N.onCover m S' ∧
      T.selfDualAlgebra.AgreesAlong F.toMetricBundle (.ofSet P hP) ∧
      N.bundle.cylinder.toMetricBundle.IsIdentification F.toMetricBundle j ∧
      j.source = (fun q => (q.1, proj q.2)) '' S'.outer.source ∧
      ∀ q ∈ S'.outer.source, j (q.1, proj q.2) = proj (S'.outer q) := by
  intro S'
  obtain ⟨j, hjs, hjφ, hl⟩ := h.exists_openPartialHomeomorph hs hs' hX hN ho.contMDiffOn
    ho.contMDiffOn_symm
  have hone (u : Cover I X) (hu : u ∉ regular) (z) (hz : proj z = proj u) : z = u :=
    hs.eq_of_notMem hX hu hz
  have hj₀ : N.frame.cylinder.IsPositive T₀ j :=
    MetricFrame.isPositive_of_cover hN.prod hX hone hjφ hl ho
  obtain ⟨C, hC, hbC, hCS⟩ := h.exists_isClosed hs hs' hb
  have hCj : C ⊆ j.target := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := hCS x hx
    obtain ⟨h1, h2⟩ := hjφ q hq
    exact h2 ▸ j.map_source h1
  have hPC : P ∪ C = univ := eq_univ_of_forall fun x => by
    obtain ⟨q, hq, hqx⟩ | ⟨p, hp, hpx⟩ := S.exists_eq (lift x)
    · refine .inr ?_
      rw [← proj_lift (I := I) x, ← hqx]
      exact hbC q fun h => hq (tubeBox_mono hb'.le h)
    · refine .inl ?_
      rw [← proj_lift (I := I) x, ← hpx]
      refine hPi p (S.source_inner.ge fun ⟨v, hv, hvp⟩ => hp ⟨v, ?_, hvp⟩)
      exact le_trans hv (S.strictMono_radius (by decide : (0 : Fin 3) < 1)).le
  obtain ⟨T₁, F₁, W, -, h1, hCW, h2, h3⟩ := exists_joinedBundle hj₀ hP hC hCj hPC hO hB
    fun q hq hqP => by
      obtain ⟨u, hu, rfl⟩ := hjs.le hq
      rw [← (hjφ u hu).2] at hqP
      exact hPo u hu hqP
  have hS' {u} (hu : u ∈ S'.outer.source) : u ∈ S.outer.source ∧ proj (S.outer u) ∈ W :=
    ⟨hu.1, hCW (hbC u hu.2)⟩
  let φ' : OpenPartialHomeomorph (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N.Slice)) (Cover I X) := S'.outer
  obtain ⟨R, hR, hRm, U, hU, hmul, j', h5, h7, hj's, hj'φ, h6⟩ :=
    (h.shrink hb.le hb' le_rfl _ hu).exists_regauge hs hs' hX hN F₁
      (MetricBundle.isIdentificationOn_cover (φ := φ') (ho.contMDiffOn.mono inter_subset_left)
        (ho.contMDiffOn_symm.mono inter_subset_left) (fun u hu => (hjφ u (hS' hu).1).2)
          fun u hu => by
            obtain ⟨h4, h5⟩ := hS' hu
            obtain ⟨h6, h7⟩ := hjφ u h4
            exact h2 _ h6 ((congrArg (· ∈ W) h7).mp h5))
  set F₂ := F₁.regauge hR hRm U hU hmul
  have hT : (T₁.regauge R hR hRm).IsPositive T₀ (.refl X) := by
    simpa using (T₁.isPositive_regauge hR hRm).symm.trans h1
  have h8 := hB.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id (by simp)
  have h9 : N.bundle.cylinder.AgreesAlong F₂.toMetricBundle j' :=
    ⟨h7.toIsIdentification.isPositive, h7.isCovered⟩
  have hF : (T₁.regauge R hR hRm).selfDualAlgebra.AgreesAlong F₂.toMetricBundle (.ofSet P hP) := by
    refine agreesAlong_regauge (Q := j'.target) hP (hP.inter j'.open_target) hR hRm hU hmul h3 h6
      ((h7.toIsIdentification.selfDualAlgebra.symm.trans
        (N.frame.agreesAlong_cylinder.symm.trans (h8.trans h9))).of_eqOn (fun x hx => ?_)
          fun x hx => (j'.right_inv hx.2).symm)
    obtain ⟨u, hu, hux⟩ := hj's.le (j'.map_target hx.2)
    have h10 : proj (S.outer u) = x := by
      refine (hj'φ u hu).symm.trans ?_
      exact (congrArg j' hux).trans (j'.right_inv hx.2)
    have h11 : (j'.symm x).2 ∈ O := hux ▸ hPo u hu.1 (h10 ▸ hx.1)
    exact ⟨hx.2, trivial, ⟨trivial, h11⟩, j'.map_target hx.2⟩
  refine ⟨_, F₂, j', hT, ⟨h5, ?_, fun hp => h.move_inner hp.1, ⟨move m', fun q hq =>
    h.move_outer hq.1, fun p => ⟨_, h.move_tube p.1 p.2, Complex.norm_conj p.2⟩⟩, P, hP,
    fun _ => .refl ℝ ℍ[ℝ], fun _ _ _ => rfl, hF.symm.isCovered, fun p hp => hPi p hp.1⟩, hF, h7,
    hj's, hj'φ⟩
  have h10 := hi.trans (hT.symm.cover (isLift_refl (proj (S.outer (0, S.tube (1, 0))))))
  rw [OpenPartialHomeomorph.trans_refl] at h10
  exact h10.restrOpen hu.isOpen_compl

end FurtherProofs.Orbifold
