/-
Lemmas only: diagrams with one surface and the same circles give crossings one structure.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.Mirror
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.Homologous
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.Matched
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.Proofs.Alignment
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.SideLifts
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.AlignedFlows
import Canon.Lemmas.Sutured.GeneratorSpinc.ExistsUnique

/-!
# Classes do not depend on the field

Two diagrams with one surface and the same circles are replaced by aligned ones.  For these the
matched fields of a generator have lifts on the lower side; the upper side is the lower side of
the reversed diagrams, whose lifts are read in the negated frame.  So the fields are homologous
and the crossings have one structure in both diagrams.

## Main results

* `FarFloer.Sutured.HasSnapLifts.of_neg`: lifts of negated fields.
* `FarFloer.Sutured.exists_generator_of_sameCurves`: the generator with the same crossings.
* `FarFloer.Sutured.isGeneratorSpinc_of_aligned`: aligned diagrams.
* `FarFloer.Sutured.hasClassAt_of_sameCurves`: one structure.
-/

open scoped Manifold ContDiff Topology
open Set Function FloerAnalysis.SpinClass
open _root_.Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o o' : Manifold.Orientation (𝓡∂ 3) M}

/-- A negated positive frame is positive for the opposite orientation. -/
theorem isPositiveFrame_neg {p : M} {e : Fin 3 → TangentSpace (𝓡∂ 3) p}
    (h : IsPositiveFrame o p e) (ho : o'.toFun p = -o.toFun p) : IsPositiveFrame o' p (-e) := by
  have ho' : o.toFun p = -o'.toFun p := by rw [ho]; exact (neg_neg (o.toFun p)).symm
  have h0 := h.neg_entry (v' := update e 0 (-e 0)) ho 0 (update_self ..)
    fun l hl => update_of_ne hl ..
  have h1 := h0.neg_entry (v' := update (update e 0 (-e 0)) 1 (-e 1)) ho' 1
    (by simp) fun l hl => update_of_ne hl ..
  refine h1.neg_entry ho 2 (by simp) fun l hl => ?_
  fin_cases l
  · simp
  · simp
  · exact absurd rfl hl

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The coordinates in a negated frame are those of the negated vector. -/
theorem frameCoordinates_neg {p : M} (e : Fin 3 → TangentSpace (𝓡∂ 3) p)
    (u : TangentSpace (𝓡∂ 3) p) : frameCoordinates (-e) u = frameCoordinates e (-u) := by
  have hdet : ∀ w : Fin 3 → EuclideanSpace ℝ (Fin 3), spaceDet (-w) = -spaceDet w := fun w => by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det.toMultilinearMap.map_smul_univ
      (fun _ => (-1 : ℝ)) w
    simp only [neg_one_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    norm_num at h
    exact h
  have hc : ∀ (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)),
      spaceCoord (-w) i v = spaceCoord w i (-v) := fun w i v => by
    have hu : update (-w) i v = -update w i (-v) := funext fun l => by
      rcases eq_or_ne l i with rfl | hl
      · simp
      · simp [update_of_ne hl]
    rw [spaceCoord_apply, spaceCoord_apply, hu, hdet, hdet, neg_div_neg_eq]
  let w : Fin 3 → EuclideanSpace ℝ (Fin 3) := e
  let v : EuclideanSpace ℝ (Fin 3) := u
  show spaceCoordinates (-w) v = spaceCoordinates w (-v)
  rw [spaceCoordinates_apply, spaceCoordinates_apply, hc, hc, hc]

variable [CompactSpace M] [T2Space M]

omit [CompactSpace M] [T2Space M] in
/-- **Lifts of negated fields** in a frame give lifts of the fields in the negated frame, which is
positive for the opposite orientation. -/
theorem HasSnapLifts.of_neg {K B : Set M} {u u' : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (h : HasSnapLifts o' K B (fun q => -u q) fun q => -u' q)
    (ho : ∀ q, o.toFun q = -o'.toFun q) : HasSnapLifts o K B u u' := by
  obtain ⟨e, he, hpos, s, t, hs, ht, hsu, htu, hsnap⟩ := h
  refine ⟨fun q => -e q, fun i => Manifold.continuous_tangent_neg (p := id) (he i),
    fun q hq => isPositiveFrame_neg (hpos q hq) (ho q), s, t, hs, ht, fun q hq => ?_,
    fun q hq => ?_, fun q hq => ?_⟩
  · rw [frameCoordinates_neg]
    exact hsu q hq
  · rw [frameCoordinates_neg]
    exact htu q hq
  · rw [frameCoordinates_neg]
    exact hsnap q hq

variable {γ : SuturedManifold o} {A B : BalancedDiagram γ}

/-- **The generator with the same crossings** on a diagram with the same curves. -/
theorem exists_generator_of_sameCurves (h : A.SameCurves B) {x : A.Generator}
    {p : Fin A.size → A.Surface} (hp : SymmetricProductSpace.mk p = (x : A.SymProduct)) :
    ∃ (y : B.Generator) (q : Fin B.size → B.Surface),
      SymmetricProductSpace.mk q = (y : B.SymProduct) ∧
        range (B.inclusion ∘ q) = range (A.inclusion ∘ p) := by
  have hg := γ.isReversal_reversed
  obtain ⟨e, he⟩ := h.exists_lowerEquiv
  obtain ⟨f, hf⟩ : ∃ f : Fin A.size ≃ Fin B.size,
      ∀ i, B.inclusion '' range (B.upper (f i)) = A.inclusion '' range (A.upper i) :=
    BalancedDiagram.SameCurves.exists_lowerEquiv (D := A.reversal hg) (D' := B.reversal hg)
      ⟨h.range_inclusion, h.upper, h.lower⟩
  obtain ⟨r, hr, hrx⟩ := x.2.1
  obtain ⟨r₂, hr₂, hrx₂⟩ := x.2.2
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hp.trans hrx.symm)
  obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hp.trans hrx₂.symm)
  -- the crossing on a lower circle of the second diagram
  have hmem : ∀ l, ∃ y ∈ range (B.lower l), B.inclusion y = A.inclusion (p (σ (e.symm l))) :=
    fun l => by
      have h' := (he (e.symm l)).ge (mem_image_of_mem A.inclusion (hr (e.symm l)))
      rw [e.apply_symm_apply] at h'
      exact h'
  choose q hq hqe using hmem
  set π : Equiv.Perm (Fin B.size) := ((f.symm.trans τ).trans σ.symm).trans e with hπ
  have hup : ∀ m, q (π m) ∈ range (B.upper m) := fun m => by
    have h' := (hf (f.symm m)).ge (mem_image_of_mem A.inclusion (hr₂ (f.symm m)))
    rw [f.apply_symm_apply] at h'
    obtain ⟨y, hy, hye⟩ := h'
    have : q (π m) = y := B.isEmbedding.injective (by
      rw [hqe, hye]
      simp [hπ])
    rwa [this]
  refine ⟨⟨SymmetricProductSpace.mk q, ⟨q, hq, rfl⟩, ⟨q ∘ π, hup,
    ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨π, rfl⟩).symm⟩⟩, q, rfl, ?_⟩
  rw [show B.inclusion ∘ q = (A.inclusion ∘ p) ∘ (σ ∘ e.symm) from funext hqe]
  exact (σ.surjective.comp e.symm.surjective).range_comp _

variable
  (hγ : ∀ r ∈ (𝓡∂ 3).boundary M,
    (connectedComponentIn ((𝓡∂ 3).boundary M) r ∩ γ.annuli).Nonempty)

include hγ in
/-- **Aligned diagrams.**  Generators with the same crossings have one structure. -/
theorem isGeneratorSpinc_of_aligned {c : ℝ} (hc : A.IsAligned B c) {x : A.Generator}
    {y : B.Generator} {p : Fin A.size → A.Surface} {q : Fin B.size → B.Surface}
    (hp : SymmetricProductSpace.mk p = (x : A.SymProduct))
    (hq : SymmetricProductSpace.mk q = (y : B.SymProduct))
    (hpq : range (A.inclusion ∘ p) = range (B.inclusion ∘ q)) {s : γ.Spinc}
    (hs : A.IsGeneratorSpinc x s) : B.IsGeneratorSpinc y s := by
  have hg := γ.isReversal_reversed
  have hrev : (A.reversal hg).IsAligned (B.reversal hg) c := by
    refine ⟨⟨hc.sameCurves.range_inclusion, hc.sameCurves.upper, hc.sameCurves.lower⟩,
      hc.neg_one_lt, hc.neg, ⟨fun i => ?_, fun i => ?_⟩, ⟨fun i => ?_, fun i => ?_⟩,
      fun r hr => ?_, fun r hr => ?_, ?_⟩
    · exact lt_neg.1 (hc.upperZero_lt.1 i)
    · exact lt_neg.1 (hc.upperZero_lt.2 i)
    · exact neg_lt_neg (hc.lt_lowerZero.1 i)
    · exact neg_lt_neg (hc.lt_lowerZero.2 i)
    · exact congrArg Neg.neg (hc.top r (hr.imp neg_le.1 neg_le.1))
    · exact congrArg Neg.neg (hc.bottom r (hr.imp neg_le_neg_iff.1 neg_le_neg_iff.1))
    · obtain ⟨W, hW, hsub, heq⟩ := hc.boundary
      refine ⟨W, hW, fun r hr => hsub ⟨hr.1, ?_, ?_⟩, fun r hr => congrArg Neg.neg (heq r hr)⟩
      · exact neg_le_neg_iff.1 hr.2.2
      · exact le_neg.1 hr.2.1
  obtain ⟨Z₁, Z₁', hZ₁, hZ₁', ht₁, ht₁', hlift₁⟩ := exists_sideLifts hγ hc
  obtain ⟨Z₂, Z₂', hZ₂, hZ₂', ht₂, ht₂', hlift₂⟩ := exists_sideLifts (hg.annuli_eq.symm ▸ hγ) hrev
  -- the crossings lie on both families
  have hcl : ∀ k, p k ∈ Manifold3.circleSet A.lower ∧ p k ∈ Manifold3.circleSet A.upper := by
    intro k
    obtain ⟨r, hr, hrx⟩ := x.2.1
    obtain ⟨r', hr', hrx'⟩ := x.2.2
    have hk : p k ∈ SymmetricProductSpace.points (x : A.SymProduct) :=
      hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩
    obtain ⟨i, hi⟩ := SymmetricProductSpace.mem_points_mk.1 (hrx.symm ▸ hk)
    obtain ⟨j, hj⟩ := SymmetricProductSpace.mem_points_mk.1 (hrx'.symm ▸ hk)
    exact ⟨mem_iUnion.2 ⟨i, hi ▸ hr i⟩, mem_iUnion.2 ⟨j, hj ▸ hr' j⟩⟩
  have hback : ∀ {σ : ℝ → M} {w : ∀ r : M, TangentSpace (𝓡∂ 3) r}, IsMIntegralCurve σ w →
      IsMIntegralCurve (fun t => σ (-t)) (fun r => -w r) := fun {σ w} h => by
    have h' := h.comp_mul (-1)
    simp [comp_def, Pi.neg_def] at h'
    exact h'
  have hrange : ∀ σ : ℝ → M, range (fun t => σ (-t)) = range σ := fun σ =>
    (neg_surjective (G := ℝ)).range_comp σ
  -- fields matched along the surface
  obtain ⟨u, u', hu, hu', hxu, hyu, hZu, hZu', hsegS⟩ :=
    exists_matched_fields hc.sameCurves hp hq hpq (Z := Z₁ ∪ Z₂) (Z' := Z₁' ∪ Z₂')
      (hZ₁.union hZ₂) (hZ₁'.union hZ₂')
      (fun k σ hσ h0 => disjoint_union_right.2 ⟨ht₁ _ (hcl k).1 σ hσ h0,
        hrange σ ▸ ht₂ _ (hcl k).2 _ (hback hσ) ((congrArg σ neg_zero).trans h0)⟩)
      (fun k σ hσ h0 => by
        obtain ⟨j, hj⟩ := (hpq.ge (mem_range_self k) : B.inclusion (q k) ∈ _)
        exact disjoint_union_right.2 ⟨ht₁' _ (hcl j).1 σ hσ (h0.trans hj.symm),
          hrange σ ▸ ht₂' _ (hcl j).2 _ (hback hσ)
            (((congrArg σ neg_zero).trans h0).trans hj.symm)⟩)
  have hhom : γ.AreHomologousFields u u' := by
    have hf := A.isGradientLike.2.1.continuous
    set S : Set M := (𝓡∂ 3).boundary M ∪ range A.inclusion with hS
    have hS' : S = (𝓡∂ 3).boundary M ∪ {r | A.height r = 0} := by
      ext r
      by_cases hr : r ∈ (𝓡∂ 3).boundary M
      · simp [hS, hr]
      · have hri : r ∈ (𝓡∂ 3).interior M := by
          rwa [← (𝓡∂ 3).compl_boundary]
        simp [hS, A.range_inclusion, hr, hri]
    refine areHomologousFields_of_snap_lifts hu hu' (K₁ := {r | A.height r ≤ 0})
      (K₂ := {r | 0 ≤ A.height r}) (B := S) (isClosed_le hf continuous_const)
      (isClosed_le continuous_const hf) (eq_univ_of_forall fun r => le_total (A.height r) 0)
      (hS' ▸ ((𝓡∂ 3).isClosed_boundary (M := M) (n := ∞) (by simp)).union
        (isClosed_eq hf continuous_const))
      subset_union_left (fun r hr => hS' ▸ Or.inr (le_antisymm hr.1 hr.2)) ?_ ?_
    · rintro r (hr | ⟨z, rfl⟩) τ hτ
      · exact SuturedManifold.IsBoundaryVector.segment_ne_zero
          ⟨hr, fun h => (A.tori_eq_empty ▸ h : r ∈ (∅ : Set M)).elim⟩
          (hu.2.2.1 r) (hu.2.1 r) (hu'.2.2.1 r) hτ
      · exact hsegS z τ hτ
    · rintro K (rfl | rfl)
      · exact hlift₁ u u' hu hu' (fun r hr => hZu r (Or.inl hr))
          (fun r hr => hZu' r (Or.inl hr)) hsegS
      · have hneg : ∀ {v : ∀ r : M, TangentSpace (𝓡∂ 3) r}, γ.IsBoundaryCompatible v →
            γ.reversed.IsBoundaryCompatible fun r => -v r := fun {v} hv =>
          ⟨Manifold.continuous_tangent_neg (p := id) hv.1, fun r => neg_ne_zero.2 (hv.2.1 r),
            fun r => hg.isBoundaryVector_neg (hv.2.2.1 r), hg.tori_eq.trans hv.2.2.2⟩
        have h := hlift₂ (fun r => -u r) (fun r => -u' r) (hneg hu) (hneg hu')
          (fun r hr => congrArg Neg.neg (hZu r (Or.inr hr)))
          (fun r hr => congrArg Neg.neg (hZu' r (Or.inr hr)))
          fun z τ hτ hzero => hsegS z τ hτ (by
            simp only [smul_neg, ← neg_add, neg_eq_zero] at hzero
            exact hzero)
        refine HasSnapLifts.of_neg ?_ fun r => hg.symm.orientation_eq r
        rwa [show {r | (A.reversal hg).height r ≤ 0} = {r | 0 ≤ A.height r} from
          Set.ext fun r => (neg_nonpos : -A.height r ≤ 0 ↔ 0 ≤ A.height r)] at h
  rwa [(A.existsUnique_isGeneratorSpinc x).unique hs hxu,
    show SuturedManifold.Spinc.mk γ u hu = SuturedManifold.Spinc.mk γ u' hu' from Quot.sound hhom]

include hγ in
/-- **The field does not matter.**  Diagrams with one surface and the same circles give a set of
crossings one structure when every component of the boundary meets the annuli. -/
theorem hasClassAt_of_sameCurves
    {D D' : BalancedDiagram γ} (h : D.SameCurves D') {P : Set M} {s : γ.Spinc}
    (hs : D.HasClassAt P s) : D'.HasClassAt P s := by
  obtain ⟨E, E', c, hc, hD, hD'⟩ := exists_aligned h
  obtain ⟨x, p, hp, rfl, hxs⟩ := (hD P s).1 hs
  obtain ⟨y, q, hq, hqp⟩ := exists_generator_of_sameCurves hc.sameCurves hp
  exact (hD' _ _).2
    ⟨y, q, hq, hqp, isGeneratorSpinc_of_aligned hγ hc hp hq hqp.symm hxs⟩

end FarFloer.Sutured

end
