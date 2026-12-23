/-
The relations of the operator space of a closed surface with coloured marked points.
-/
import Canon.Lemmas.FurtherNotions.MarkedPoints.PointClass
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.QuantumRep.RadicalIdeal
import Canon.Lemmas.Skein.OpensChart

/-!
# The relations of coloured marked points

Let `S` be a closed surface with a finite set `P` of marked points with colours `d`.  The relations
by which the skein algebra of the punctured surface is divided in the operator space are the
radical and, for every marked point `p`, the multiples of `c_p - λ`, where `c_p` is the class of a
small loop around `p` and `λ` the scalar of the colour of `p`.

## Main results

* `FurtherNotions.MarkedPoints.span_markedPointRelators`: the relations of the marked points.
* `FurtherNotions.MarkedPoints.relations_eq`: the relations of the operator space.
* `FurtherNotions.MarkedPoints.mul_mem_relations`: they form a two-sided ideal.
-/

open Set Function Metric
open scoped Manifold ContDiff
open QuantumRep

noncomputable section

namespace FurtherNotions.MarkedPoints

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (o : Manifold.Orientation (𝓡 2) S) {P : Set S} (A : ℂˣ)

include o in
/-- Around a marked point of a finite set there is a disc, with a framed link over its boundary
circle, which misses the projection of a given framed link. -/
theorem exists_isPointDisc_disjoint (hP : P.Finite) {p : S} (hp : p ∈ P)
    (L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) :
    ∃ e : ℂ → S, IsPointDisc P p e ∧ Disjoint (shadow L) ((e '' closedBall 0 1) ×ˢ univ) ∧
      ∃ L' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
        shadow L' = shadow L ∪ (e '' sphere 0 1) ×ˢ Icc (-1) 1 := by
  set D : Set S := Prod.fst '' shadow L with hD
  have hDc : IsCompact D := (L.isCompact_coe.image
    (continuous_subtype_val.prodMap continuous_id)).image continuous_fst
  have hpD : p ∉ D := by
    rintro ⟨_, ⟨q, -, rfl⟩, hq⟩
    exact q.1.2 (subset_closure (show (q.1 : S) ∈ P from (show (q.1 : S) = p from hq) ▸ hp))
  have hcl : closure ((P ∪ D) \ {p}) ⊆ (P \ {p}) ∪ D :=
    closure_minimal (fun x hx => hx.1.imp (fun h => ⟨h, hx.2⟩) id)
      (hP.sdiff.isClosed.union hDc.isClosed)
  obtain ⟨e, K, he0, hec, hei, heP, hK⟩ := exists_framedLink_band_around_of_notMem_closure
    (P := P ∪ D) (x₀ := p) fun h => (hcl h).elim (fun h => h.2 rfl) hpD
  have hsub : P ⊆ P ∪ D := subset_union_left
  have he : IsPointDisc P p e := ⟨hec, hei, he0, subset_antisymm
    (fun x hx => heP ⟨hx.1, closure_mono hsub hx.2⟩) (singleton_subset_iff.2
      ⟨⟨0, mem_closedBall_self zero_le_one, he0⟩, subset_closure hp⟩)⟩
  have hLe : Disjoint (shadow L) ((e '' closedBall 0 1) ×ˢ univ) := by
    rw [disjoint_left]
    intro q hq hqe
    have hqD : q.1 ∈ D := mem_image_of_mem _ hq
    exact hpD ((heP ⟨hqe.1, subset_closure (Or.inr hqD)⟩ : q.1 = p) ▸ hqD)
  have hle : punctured (P ∪ D) ≤ punctured P := compl_subset_compl.2 (closure_mono hsub)
  set K' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ) :=
    K.map (Prod.map (TopologicalSpace.Opens.inclusion hle) id) with hK'
  have hK's : shadow K' = (e '' sphere 0 1) ×ˢ Icc (-1) 1 := by
    rw [← hK, shadow, hK', Skein.FramedLink.coe_map_prodMap_id (contMDiff_inclusion hle)
      (inclusion_injective hle)
      (Skein.SkeinModule.preserves_inclusion o hle), ← image_comp]
    rfl
  have hdisj : Disjoint (L : Set (punctured P × ℝ)) K' := by
    rw [disjoint_left]
    intro q hq hq'
    have h := hK's.subset (mem_image_of_mem (Prod.map Subtype.val id) hq')
    exact disjoint_left.1 hLe (mem_image_of_mem _ hq)
      ⟨image_mono sphere_subset_closedBall h.1, trivial⟩
  refine ⟨e, he, hLe, L.union K', ?_⟩
  rw [← hK's, shadow, Skein.FramedLink.coe_union hdisj, image_union]
  rfl

/-- The relations of a marked point: the difference of the class of a small loop around a marked
point and of the scalar of its colour, multiplied by any skein. -/
theorem sub_mul_mem_span {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hP : P.Finite) (d : S → ℕ)
    {p : S} (hp : p ∈ P) (y : Skein.SkeinAlgebra (o.restrictOpens (punctured P)) ℂ A) :
    (pointClass o A P p - algebraMap ℂ _ (peripheralValue (A : ℂ) (d p))) * y ∈
      Submodule.span ℂ (markedPointRelators
        (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A d) := by
  induction y using Skein.SkeinModule.induction_on with
  | hmk L =>
    obtain ⟨e, he, hL, L', hL'⟩ := exists_isPointDisc_disjoint o hP hp L
    rw [sub_mul, ← Algebra.smul_def, ← mk_eq_pointClass_mul o A hS hP he
      (hL.mono_right (prod_mono_left (image_mono sphere_subset_closedBall))) hL', ← he.apply_zero]
    exact Submodule.subset_span ⟨L, L', e, he.apply_zero ▸ hp, he.continuousOn, he.injOn,
      he.apply_zero ▸ he.inter_closure, hL, hL', rfl⟩
  | hadd x y hx hy =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  | hsmul r x hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hx

/-- **The relations of the marked points** of a closed surface are the multiples of the differences
`c_p - λ` of the classes of small loops and of the scalars of the colours. -/
theorem span_markedPointRelators {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hP : P.Finite)
    (d : S → ℕ) :
    Submodule.span ℂ (markedPointRelators
        (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A d) =
      ⨆ p ∈ P, LinearMap.range (LinearMap.mulLeft ℂ
        (pointClass o A P p - algebraMap ℂ _ (peripheralValue (A : ℂ) (d p)))) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup₂_le fun p hp => ?_)
  · rintro _ ⟨L, L', e, he0, hec, hei, heP, hL, hL', rfl⟩
    have he : IsPointDisc P (e 0) e := ⟨hec, hei, rfl, heP⟩
    refine Submodule.mem_iSup_of_mem (e 0) (Submodule.mem_iSup_of_mem he0
      ⟨Skein.SkeinModule.mk _ ℂ A L, ?_⟩)
    rw [LinearMap.mulLeft_apply, sub_mul, ← Algebra.smul_def, mk_eq_pointClass_mul o A hS hP he
      (hL.mono_right (prod_mono_left (image_mono sphere_subset_closedBall))) hL']
  · rintro _ ⟨y, rfl⟩
    exact sub_mul_mem_span o A hS hP d hp y

/-- **The relations of the operator space** of a closed surface with finitely many coloured marked
points are the sum of the radical and of the multiples of the differences `c_p - λ` of the classes
of small loops around the marked points and of the scalars of their colours. -/
theorem relations_eq {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hP : P.Finite)
    (c : ConnectedComponents ((𝓡 2).boundary S) → ℕ) (d : S → ℕ) :
    relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d =
      radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A ⊔
        ⨆ p ∈ P, LinearMap.range (LinearMap.mulLeft ℂ
          (pointClass o A P p - algebraMap ℂ _ (peripheralValue (A : ℂ) (d p)))) := by
  have : IsEmpty ((𝓡 2).boundary S) := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    infer_instance
  rw [relations, boundaryRelators_of_isEmpty, union_empty, span_markedPointRelators o A hS hP d]

/-- **The relations are a two-sided ideal** of the skein algebra of the punctured surface. -/
theorem mul_mem_relations {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hP : P.Finite)
    (c : ConnectedComponents ((𝓡 2).boundary S) → ℕ) (d : S → ℕ)
    {x : Skein.SkeinAlgebra (o.restrictOpens (punctured P)) ℂ A}
    (hx : x ∈ relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d)
    (y : Skein.SkeinAlgebra (o.restrictOpens (punctured P)) ℂ A) :
    y * x ∈ relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d ∧
      x * y ∈ relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d := by
  rw [relations_eq o A hS hP] at hx ⊢
  set N := radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A ⊔
        ⨆ p ∈ P, LinearMap.range (LinearMap.mulLeft ℂ
          (pointClass o A P p - algebraMap ℂ _ (peripheralValue (A : ℂ) (d p)))) with hN
  have key : N ≤ N.comap (LinearMap.mulLeft ℂ y) ⊓ N.comap (LinearMap.mulRight ℂ y) := by
    refine sup_le (fun z hz => ⟨le_sup_left (a := radical _ A) (mul_mem_radical_left y hz),
      le_sup_left (a := radical _ A) (mul_mem_radical_right y hz)⟩) (iSup₂_le fun p hp => ?_)
    rintro _ ⟨z, rfl⟩
    have hle : LinearMap.range (LinearMap.mulLeft ℂ (pointClass o A P p -
        algebraMap ℂ _ (peripheralValue (A : ℂ) (d p)))) ≤ N :=
      le_sup_of_le_right (le_iSup₂_of_le p hp le_rfl)
    have hc := Subalgebra.mem_center_iff.1 (Subalgebra.sub_mem _ (pointClass_mem_center o A hS hP p)
      (Subalgebra.algebraMap_mem _ (peripheralValue (A : ℂ) (d p)))) y
    refine ⟨hle ⟨y * z, ?_⟩, hle ⟨z * y, ?_⟩⟩
    · simp only [LinearMap.mulLeft_apply]
      rw [← mul_assoc, ← mul_assoc, hc]
    · simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]
  exact key hx

end FurtherNotions.MarkedPoints
