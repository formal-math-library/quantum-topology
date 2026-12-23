/-
Bundles over quotients of symmetric sums which are prescribed on the side of the plane.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.OpenPart
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormAlgebra
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PrescribedFibres
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.ConjugateSum

/-!
# Bundles which are prescribed on the side of the plane

The bundle over the quotient of a sum of a cylinder and the projective plane may be changed on the
side of the plane.  If it is isomorphic to another bundle, then after a change its frames and its
connection are those of the other bundle wherever the cylinder does not reach.

## Main results

* `FurtherProofs.Orbifold.IsConjugateSum.of_isCovered`: other bundles over the same sum.
* `FurtherProofs.Orbifold.IsSymmetricSum.exists_isEquivalence`: the change.
-/

open scoped Manifold Topology Quaternion
open Set Manifold
open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot (CircleSum latitudeMap tubeBox)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {m : Move I X} {T T' : MetricFrame I X 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'}

/-- **Isomorphic bundles** over the same sum. -/
theorem IsConjugateSum.of_isCovered {N : InstantonKnot.SliceDatum (𝓡 3)}
    {S : CircleSum N.Slice ProjectivePlane (Cover I X) (latitudeMap (1 / 2)) Real.pi}
    (h : IsConjugateSum F N m S) (hT : T.IsPositive T' (.refl X)) {W : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hm : ∀ x p q, W x (p * q) = W x p * W x q)
    (hW : F'.toMetricBundle.IsCovered F.toMetricBundle (.refl X) W)
    (ho : N.bundle.toMetricBundle.cylinder.IsIdentification F'.onCover.toMetricBundle S.outer) :
    IsConjugateSum F' N m S where
  isIdentification := ho
  isPositive := by
    have h1 := h.isPositive.trans (hT.cover (isLift_refl (proj (S.outer (0, S.tube (1, 0))))))
    rwa [OpenPartialHomeomorph.trans_refl] at h1
  move_inner := h.move_inner
  exists_move_outer := h.exists_move_outer
  exists_isCovered := by
    obtain ⟨P, hP, Z, hZm, hZ, hPS⟩ := h.exists_isCovered
    obtain ⟨Y, hYm, hY, -⟩ := hT.exists_isCovered_selfDualAlgebra
    have h1 := hW.trans (hZ.trans hY)
    rw [OpenPartialHomeomorph.trans_refl, OpenPartialHomeomorph.refl_trans] at h1
    exact ⟨P, hP, _, fun x p q => (congrArg (fun p => Y _ (Z _ p)) (hm x p q)).trans
      ((congrArg (Y _) (hZm ..)).trans (hYm ..)), h1, hPS⟩

variable [T2Space X] {N : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N.Slice)]
  {m' : Move (𝓡 3) N.Slice}
  {s' : Finset (Move (𝓡 3) N.Slice)} {s : Finset (Move I X)}
  {S : CircleSum N.onCover.Slice ProjectivePlane (Cover I X) (latitudeMap (1 / 2)) Real.pi}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {R : MetricFrame I' X' 4}
  {G : QuaternionBundle R} {e : OpenPartialHomeomorph X X'} {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set X}

/-- **Bundles which are prescribed on the side of the plane.**  A bundle over the sum which is
isomorphic to `G` may be replaced by one which is `G` where the cylinder does not reach. -/
theorem IsSymmetricSum.exists_isEquivalence (h : IsSymmetricSum m' m S)
    (hs : OrbifoldSpace.IsInvolution s m) (hs' : OrbifoldSpace.IsInvolution s' m')
    (hX : IsSharp I X) (hN : IsSharp (𝓡 3) N.Slice) {b : ℝ} (hb : S.size 0 < b)
    (hb' : b < S.size 1) (hu : IsClosed (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ S.radius 0}))
    (hF : IsConjugateSum F N.onCover m
      (S.shrink hb.le hb' le_rfl (S.strictMono_radius (by decide : (0 : Fin 3) < 1)) hu))
    {i : OpenPartialHomeomorph (ℝ × N.Slice) X}
    (hi : N.bundle.cylinder.toMetricBundle.IsIdentification F.toMetricBundle i)
    (his : i.source = (fun q => (q.1, proj q.2)) '' (S.outer.source ∩ (tubeBox S.tube b)ᶜ))
    (hiS : ∀ q ∈ S.outer.source ∩ (tubeBox S.tube b)ᶜ, i (q.1, proj q.2) = proj (S.outer q))
    (hV : F.IsEquivalence G e V K) (hK : Kᶜ ⊆ i.target) :
    ∃ (T₁ : MetricFrame I X 4) (F₁ : QuaternionBundle T₁)
      (i₁ : OpenPartialHomeomorph (ℝ × N.Slice) X), IsConjugateSum F₁ N.onCover m
        (S.shrink hb.le hb' le_rfl (S.strictMono_radius (by decide : (0 : Fin 3) < 1)) hu) ∧
      N.bundle.cylinder.toMetricBundle.IsIdentification F₁.toMetricBundle i₁ ∧
      i₁.source = (fun q => (q.1, proj q.2)) '' (S.outer.source ∩ (tubeBox S.tube b)ᶜ) ∧
      (∀ q ∈ S.outer.source ∩ (tubeBox S.tube b)ᶜ, i₁ (q.1, proj q.2) = proj (S.outer q)) ∧
      ∃ V₁, ∃ K₁ ⊆ K, F₁.IsEquivalence G e V₁ K₁ ∧ ∀ p,
        p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ S.radius 2} → proj (S.inner p) ∉ K₁ := by
  -- the part which may be changed
  obtain ⟨C, hC, hbC, hCS⟩ := h.exists_isClosed hs hs' hb
  let Ω : Set X := proj '' S.outer.target
  have hΩ : IsOpen Ω := isOpenMap_proj _ S.outer.open_target
  have hCΩ : C ⊆ Ω := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := hCS x hx
    exact mem_image_of_mem _ (S.outer.map_source hq)
  have hpΩ {p : ProjectivePlane} (hp : p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ S.radius 2}) :
      proj (S.inner p) ∉ Ω := by
    rintro ⟨y, hy, hyp⟩
    refine S.inner_notMem hp ?_
    obtain h1 | h1 := hs.eq_or_eq_move hyp
    · exact h1 ▸ hy
    · obtain ⟨q, hq, rfl⟩ := S.outer.image_source_eq_target.symm ▸ hy
      rw [h1, h.move_outer hq]
      exact S.outer.map_source (h.move_mem_source hs' hq)
  have hiC : i.target ⊆ C := fun x hx => by
    obtain ⟨q, hq, hqx⟩ := his.le (i.map_target hx)
    rw [← i.right_inv hx, ← hqx, hiS q hq]
    exact hbC q hq.2
  -- the change
  set j := (e.restrOpen Cᶜ hC.isOpen_compl).symm
  obtain ⟨T₁, F₁, W, s₁, hs₁, D, hD, hT₁, hWm, hW, hWD, hWs, hCs, hjD, hGF, hFF⟩ :=
    QuaternionBundle.exists_isIdentification_restrOpen (F := F) (F' := G) (j := j)
      (U := fun y => (V (e.symm y)).symm) (hV.isPositive.restrOpen hC.isOpen_compl).symm
      (fun y p q => (V (e.symm y)).injective (by simp [hV.map_mul]))
      (.of_forall fun y hy => ⟨_, .rfl, e.symm, hy.1, .rfl, hV.isCovered.symm⟩)
      hΩ.isClosed_compl fun x hx => ⟨hV.mem_source x, fun h => hx (hCΩ h)⟩
  have hiD {x : X} (hx : x ∈ i.target) : x ∈ D := hjD fun h => h.2 (hiC hx)
  -- the side of the cylinder
  let φ : OpenPartialHomeomorph (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N.Slice)) (Cover I X) :=
    (S.shrink hb.le hb' le_rfl (S.strictMono_radius (by decide : (0 : Fin 3) < 1)) hu).outer
  obtain ⟨Q, hQ, hQm, U, hU, hUm, i₁, k1, k2, k3, k4, k5⟩ :=
    (h.shrink hb.le hb' le_rfl _ hu).exists_regauge hs hs' hX hN F₁
      (MetricBundle.isIdentificationOn_cover (φ := φ) (j := i.trans (.ofSet D hD))
        (F' := N.bundle.cylinder.toMetricBundle) (F := F₁.toMetricBundle)
        hF.isIdentification.contMDiffOn hF.isIdentification.contMDiffOn_symm
        (fun u hu => (hiS u hu).symm) fun u hu =>
          have hu' := his.ge (mem_image_of_mem _ hu)
          (hi.trans hFF).exists_isIdentificationOn ⟨hu', hiD (i.map_source hu')⟩)
  have hii : i₁ ≈ i := ⟨k3.trans his.symm, fun x hx => by
    obtain ⟨q, hq, rfl⟩ := k3.le hx
    exact (k4 q hq).trans (hiS q hq).symm⟩
  have hT₂ := hT₁.symm.trans (T₁.isPositive_regauge hQ hQm)
  have hW₂ := (hW.regauge hQ hQm hU).symm
  rw [OpenPartialHomeomorph.refl_symm] at hT₂ hW₂
  rw [OpenPartialHomeomorph.trans_refl] at hT₂
  have hWU (x : X) (p q : ℍ[ℝ]) : ((W x).trans (U x)).symm (p * q) =
      ((W x).trans (U x)).symm p * ((W x).trans (U x)).symm q :=
    ((W x).trans (U x)).injective (by simp [hWm, hUm])
  set F₂ := F₁.regauge hQ hQm U hU hUm
  refine ⟨_, F₂, i₁, hF.of_isCovered hT₂ hWU hW₂ k1, k2, k3, k4, ?_⟩
  -- the isomorphism
  have hKo := hV.isCompact.isClosed.isOpen_compl
  have hO := hKo.union (j.restrOpen s₁ hs₁).open_target
  have h1 := hW₂.trans hV.isCovered
  have h2 := hT₂.symm.trans hV.isPositive
  rw [OpenPartialHomeomorph.refl_trans] at h1
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h2
  have h3 {x : X} (hx : x ∈ Kᶜ) : x ∈ i₁.target ∧ i (i₁.symm x) = x := by
    have h4 : x ∈ i₁.target := hii.target_eq ▸ hK hx
    exact ⟨h4, (hii.2 (i₁.map_target h4)).symm.trans (i₁.right_inv h4)⟩
  suffices h4 : ∃ V₁, F₂.IsEquivalence G e V₁ (Kᶜ ∪ (j.restrOpen s₁ hs₁).target)ᶜ from
    h4.imp fun V₁ hV₁ => ⟨_, compl_subset_comm.1 subset_union_left, hV₁, fun p hp =>
      not_not.2 (.inr (hCs (hpΩ hp)))⟩
  refine QuaternionBundle.exists_isEquivalence_of_regular hV.source_eq hV.target_eq h2 h1
    (fun x p q => (congrArg (V _) (hWU x p q)).trans (hV.map_mul ..)) hO
      (hV.isCompact.of_isClosed_subset hO.isClosed_compl (compl_subset_comm.1 subset_union_left))
      (.of_forall_exists fun x hx => ?_) fun x hx hr => ?_
  · obtain hxK | hxj := hx.2
    · refine ⟨_, k2.symm.trans (hi.trans hV.isIdentification), ⟨(h3 hxK).1, ?_⟩, ?_⟩
      · show i₁.symm x ∈ (i.trans (e.restr Kᶜ)).source
        rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, (h3 hxK).2,
          e.restr_source, hKo.interior_eq]
        exact ⟨hii.source_eq ▸ i₁.map_target (h3 hxK).1, hx.1, hxK⟩
      · filter_upwards [hKo.mem_nhds hxK] with y hy using congrArg e (h3 hy).2.symm
    · exact ⟨_, (MetricBundle.isIdentification_regauge hC.isOpen_compl fun y hy =>
        k5 y (.inl fun h => hy (hiC (hii.target_eq ▸ h)))).symm.trans hGF.symm,
          ⟨hxj.1.2, hxj⟩, .rfl⟩
  · have h5 : W x = V x := by
      obtain hxK | hxj := hx
      · exact (hWD x (hiD (hK hxK))).trans (hV.lift_eq hxK).symm
      · have h6 := EqOnRegular.apply (I := I') hWs hxj.2
          ((hV.isPositive.lift_mem_regular_iff hxj.1.1).2 hr)
        have h7 : j (j.symm x) = x := j.right_inv hxj.1
        have h8 : e.symm (j.symm x) = x := h7
        rw [h7, h8] at h6
        exact h6
    refine LinearIsometryEquiv.ext fun p => ?_
    show V x ((W x).symm ((U x).symm p)) = p
    rw [(k5 x (.inr hr)).2, h5]
    exact (V x).apply_symm_apply p

end FurtherProofs.Orbifold
