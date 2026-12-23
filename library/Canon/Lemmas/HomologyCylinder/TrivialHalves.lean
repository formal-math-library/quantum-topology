/-
The two halves of the boundary of the exterior of the trivial plat.
-/
import Canon.HomologyCylinder.Surface
import Canon.Lemmas.Braid.PlatExterior.SliceType
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Surface.BandShear
import Canon.Lemmas.Surface.DiscPinch
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Topology.InteriorInvariance

/-!
# The trivial halves

The product of a surface `Σ = Σ_{g,1}` and an interval is homeomorphic to the exterior
`Braid.PlatExterior.solid (2 * g)` of the trivial plat.  Pinched over the boundary circle, its top
and bottom are two embeddings of `Σ` in the boundary of the exterior, homotopic relative to the
base point to the homotopy equivalence `x ↦ (x, 0)`.

* `Surface.OneBoundary.exists_trivialHalves`.
-/

open Set Metric Function Topology TopManifold
open Braid.PlatExterior (solid slice)

noncomputable section

namespace Surface

/-- A homeomorphism of the product of two sets onto the product of two sets. -/
theorem nonempty_homeomorph_prod {X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] {s : Set X} {s' : Set X'} {t : Set Y} {t' : Set Y'}
    (e : s ≃ₜ s') (f : t ≃ₜ t') : Nonempty (↥(s ×ˢ t) ≃ₜ ↥(s' ×ˢ t')) :=
  ⟨(Homeomorph.Set.prod s t).trans ((e.prodCongr f).trans (Homeomorph.Set.prod s' t').symm)⟩

/-- The product of a surface of type `(g, 1, 0)` with an interval is homeomorphic to the exterior
of the trivial plat on `2 g` places. -/
theorem nonempty_homeomorph_prod_Icc_solid {g : ℕ} (hg : 1 ≤ g) {X : Type*} [TopologicalSpace X]
    {W : Set X} (hW : IsOfType ↥W g 1 0) :
    Nonempty (↥(W ×ˢ Icc (-1 : ℝ) 1) ≃ₜ ↥(solid (2 * g))) := by
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hW (BandModel.isOfType_crossed hg)
  obtain ⟨h⟩ := BandModel.exists_homeomorph_crossed_separate hg
  obtain ⟨e'⟩ := nonempty_homeomorph_of_isOfType (BandModel.isOfType_separate hg)
    (Braid.PlatExterior.isOfType_slice (n := 2 * g) (by omega))
  obtain ⟨a⟩ := nonempty_homeomorph_prod e (Homeomorph.refl ↥(Icc (-1 : ℝ) 1))
  obtain ⟨b⟩ := nonempty_homeomorph_prod e' ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).trans
    (iccHomeoI (-2 : ℝ) 2 (by norm_num)).symm)
  exact ⟨(a.trans h).trans b⟩

/-- For a homeomorphism of a closed subset of a product of a surface without boundary and the line
onto the exterior of the trivial plat, frontier points correspond. -/
theorem apply_mem_frontier_solid_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    (hM : ∀ x : M, IsPlanarAt x) {A : Set (M × ℝ)} (hA : IsClosed A) (e : ↥A ≃ₜ ↥(solid n))
    (a : A) : (e a : ℂ × ℝ) ∈ frontier (solid n) ↔ (a : M × ℝ) ∈ frontier A := by
  have hS : IsClosed (solid n) := (Braid.PlatExterior.isClosed_slice n).prod isClosed_Icc
  rw [hS.frontier_eq, hA.frontier_eq, mem_sdiff, mem_sdiff]
  refine and_congr (iff_of_true (e a).2 a.2) (not_congr ?_)
  refine Brouwer.mem_interior_iff_of_homeomorph (E := EuclideanSpace ℝ (Fin 2) × ℝ) (F := ℂ × ℝ)
    ?_ (fun p => ?_) (fun q => ⟨OpenPartialHomeomorph.refl _, trivial⟩) e a
  · simp [Complex.finrank_real_complex]
  · obtain ⟨φ, hφ⟩ := hM p.1
    exact ⟨φ.prod (OpenPartialHomeomorph.refl ℝ), hφ, trivial⟩

namespace OneBoundary

/-- **The trivial halves.**  Two embeddings of `Σ` cover the boundary of the exterior of the
trivial plat on `2 g` places, meet exactly in the common image of `∂Σ`, and induce one bijection
of fundamental groups. -/
theorem exists_trivialHalves {g : ℕ} (hg : 1 ≤ g) (S : Surface.OneBoundary g) :
    ∃ (jp jm : C(S.carrier, ↥(solid (2 * g)))) (h : jm S.basepoint = jp S.basepoint),
      Topology.IsEmbedding jp ∧ Topology.IsEmbedding jm ∧
      range jp ∪ range jm = Subtype.val ⁻¹' frontier (solid (2 * g)) ∧
      range jp ∩ range jm = jp '' S.boundary ∧
      (∀ x ∈ S.boundary, jp x = jm x) ∧
      FundamentalGroup.mapOfEq jm h = FundamentalGroup.map jp S.basepoint ∧
      Bijective (FundamentalGroup.map jp S.basepoint) := by
  classical
  obtain ⟨D, P₀, hD, -, -, hP₀, ⟨e₀⟩⟩ := S.isOfType
  obtain rfl : P₀ = ∅ := Finset.card_eq_zero.1 hP₀
  set W : Set (standard g) := (D 0 '' ball 0 1)ᶜ with hW
  have hWeq : ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ = W := by
    ext x
    simp [hW, Fin.forall_fin_one]
  let e : S.carrier ≃ₜ ↥W := e₀.trans (Homeomorph.setCongr hWeq)
  have : CompactSpace S.carrier := by
    have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
    have hWc : IsClosed W := ((hD 0).isOpenMap _ isOpen_ball).isClosed_compl
    have : CompactSpace ↥W := isCompact_iff_compactSpace.1 hWc.isCompact
    exact e.symm.surjective.compactSpace e.symm.continuous
  have hM : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
  -- the boundary circle
  have hbd : ∀ x, x ∈ S.boundary ↔ (e x : standard g) ∈ D 0 '' sphere 0 1 := fun x => by
    show x ∈ TopManifold.boundary 2 S.carrier ↔ _
    rw [S.isOfType.topManifold_boundary_eq_setOf_not_isPlanarAt, mem_ofPred_eq,
      ← isPlanarAt_homeomorph_iff e₀,
      not_isPlanarAt_compl_discs_iff D _ hM (fun j => (hD j).continuous) (by simp)]
    simp [e]
    rfl
  have hAc : IsClosed (W ×ˢ Icc (-1 : ℝ) 1) :=
    (((hD 0).isOpenMap _ isOpen_ball).isClosed_compl).prod isClosed_Icc
  obtain ⟨H⟩ := nonempty_homeomorph_prod_Icc_solid hg (W := W)
    (S.isOfType.of_homeomorph e)
  obtain ⟨P, hPmem, hP0, hPC, -, hPinj, hPrange, hPinter⟩ := exists_pinch (hD 0)
  -- the family of maps of the surface
  let J : C(Icc (-1 : ℝ) 1 × S.carrier, ↥(solid (2 * g))) :=
    ⟨fun p => H ⟨P (p.1, e p.2), hPmem _⟩,
      H.continuous.comp ((P.continuous.comp
        (continuous_fst.prodMk (e.continuous.comp continuous_snd))).subtype_mk _)⟩
  let one : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  let negOne : Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
  let zero : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let jp : C(S.carrier, ↥(solid (2 * g))) := J.comp ((ContinuousMap.const _ one).prodMk (.id _))
  let jm : C(S.carrier, ↥(solid (2 * g))) := J.comp ((ContinuousMap.const _ negOne).prodMk (.id _))
  let j₀ : C(S.carrier, ↥(solid (2 * g))) := J.comp ((ContinuousMap.const _ zero).prodMk (.id _))
  have hfix : ∀ x ∈ S.boundary, ∀ t, J (t, x) = j₀ x := fun x hx t => by
    show H ⟨_, _⟩ = H ⟨_, _⟩
    exact congrArg H (Subtype.ext ((hPC t _ ((hbd x).1 hx)).trans (hPC zero _ ((hbd x).1 hx)).symm))
  have hinj : ∀ t : Icc (-1 : ℝ) 1, |(t : ℝ)| = 1 → Injective fun x => J (t, x) := fun t ht x y h =>
    e.injective (hPinj t ht (congrArg Subtype.val (H.injective h) :))
  have hbase : ∀ t, J (t, S.basepoint) = j₀ S.basepoint := fun t =>
    hfix _ S.basepoint_mem t
  have hhom : ∀ (f : C(S.carrier, ↥(solid (2 * g)))) (t : Icc (-1 : ℝ) 1),
      (∀ x, f x = J (t, x)) → f.HomotopicRel j₀ {S.basepoint} := fun f t hf => by
    have hmem : ∀ s : unitInterval, (1 - (s : ℝ)) * t ∈ Icc (-1 : ℝ) 1 := fun s => by
      obtain ⟨h1, h2⟩ := t.2
      obtain ⟨h3, h4⟩ := s.2
      constructor <;> nlinarith
    refine ⟨{
      toFun := fun q => J (⟨(1 - (q.1 : ℝ)) * t, hmem q.1⟩, q.2)
      continuous_toFun := J.continuous.comp
        ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_snd)
      map_zero_left := fun x => by
        rw [hf x]
        exact congrArg (fun u => J (u, x)) (Subtype.ext (by simp))
      map_one_left := fun x => congrArg (fun u => J (u, x)) (Subtype.ext (by simp [zero]))
      prop' := fun s x hx => by
        rw [mem_singleton_iff.1 hx]
        exact (hbase _).trans ((hf _).trans (hbase t)).symm }⟩
  refine ⟨jp, jm, (hbase negOne).trans (hbase one).symm,
    (Continuous.isClosedEmbedding jp.continuous (hinj one (by simp [one]))).isEmbedding,
    (Continuous.isClosedEmbedding jm.continuous (hinj negOne (by simp [negOne]))).isEmbedding,
    ?_, ?_, fun x hx => (hfix x hx one).trans (hfix x hx negOne).symm, ?_, ?_⟩
  · refine Set.ext fun v => ?_
    obtain ⟨a, rfl⟩ := H.surjective v
    rw [mem_preimage, apply_mem_frontier_solid_iff hM hAc H a, frontier_prod_eq,
      frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1), closure_Icc]
    have ha := hPrange a.1 a.2
    have hsph : (a : standard g × ℝ).1 ∈ frontier W ↔
        (a : standard g × ℝ).1 ∈ D 0 '' sphere 0 1 := by
      rw [show frontier W = frontier (D 0 '' ball 0 1) from frontier_compl _]
      constructor
      · intro h
        rw [((hD 0).isOpenMap _ isOpen_ball).frontier_eq] at h
        have hc : closure (D 0 '' ball 0 1) ⊆ D 0 '' closedBall 0 1 :=
          closure_minimal (image_mono ball_subset_closedBall)
            ((isCompact_closedBall _ _).image (hD 0).continuous).isClosed
        obtain ⟨u, hu, hux⟩ := hc h.1
        refine ⟨u, ?_, hux⟩
        rcases (mem_closedBall.1 hu).lt_or_eq with hlt | heq
        · exact absurd ⟨u, mem_ball.2 hlt, hux⟩ h.2
        · exact mem_sphere.2 heq
      · rintro ⟨u, hu, hux⟩
        rw [((hD 0).isOpenMap _ isOpen_ball).frontier_eq]
        refine ⟨?_, ?_⟩
        · rw [← hux]
          refine image_closure_subset_closure_image (hD 0).continuous ⟨u, ?_, rfl⟩
          rw [closure_ball _ one_ne_zero]
          exact sphere_subset_closedBall hu
        · rintro ⟨u', hu', hux'⟩
          rw [(hD 0).injective (hux'.trans hux.symm), mem_ball] at hu'
          exact hu'.ne (mem_sphere.1 hu)
    have habs : ((a : standard g × ℝ).2 ∈ ({-1, 1} : Set ℝ)) ↔ |(a : standard g × ℝ).2| = 1 := by
      rw [abs_eq zero_le_one, mem_insert_iff, mem_singleton_iff, or_comm]
    have hWcl : closure W = W := ((hD 0).isOpenMap _ isOpen_ball).isClosed_compl.closure_eq
    simp only [mem_union, mem_prod, hWcl, hsph, habs]
    constructor
    · intro h
      have := ha.1 (by
        rcases h with ⟨x, hx⟩ | ⟨x, hx⟩
        · exact ⟨one, e x, by simp [one], congrArg Subtype.val (H.injective hx)⟩
        · exact ⟨negOne, e x, by simp [negOne], congrArg Subtype.val (H.injective hx)⟩)
      rcases this with h1 | h1
      · exact Or.inr ⟨h1, a.2.2⟩
      · exact Or.inl ⟨a.2.1, h1⟩
    · intro h
      obtain ⟨t, x, ht, hx⟩ := ha.2 (by
        rcases h with ⟨-, h1⟩ | ⟨h1, -⟩
        exacts [Or.inr h1, Or.inl h1])
      obtain ⟨y, rfl⟩ := e.surjective x
      rcases (abs_eq zero_le_one).1 ht with h1 | h1
      · obtain rfl : t = one := Subtype.ext h1
        exact Or.inl ⟨y, congrArg H (Subtype.ext hx)⟩
      · obtain rfl : t = negOne := Subtype.ext h1
        exact Or.inr ⟨y, congrArg H (Subtype.ext hx)⟩
  · refine Subset.antisymm ?_ ?_
    · rintro v ⟨⟨x, rfl⟩, x', hx'⟩
      obtain ⟨h1, h2⟩ := hPinter (e x) (e x') (congrArg Subtype.val (H.injective hx').symm)
      exact ⟨x, (hbd x).2 h1, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, x, (hfix x hx negOne).trans (hfix x hx one).symm⟩
  · refine MonoidHom.ext fun γ => ?_
    exact (DFunLike.congr_fun (FundamentalGroup.mapOfEq_eq_of_homotopicRel
      ((hhom jm negOne fun _ => rfl).trans (hhom jp one fun _ => rfl).symm) _ rfl) γ).trans
        (FundamentalGroup.mapOfEq_rfl_apply jp γ)
  · -- the map `x ↦ (x, 0)` has the projection as homotopy inverse
    have hp : jp S.basepoint = j₀ S.basepoint := hbase one
    let k : C(↥(solid (2 * g)), S.carrier) :=
      ⟨fun v => e.symm ⟨((H.symm v : standard g × ℝ)).1, (H.symm v).2.1⟩,
        e.symm.continuous.comp ((continuous_fst.comp
          (continuous_subtype_val.comp H.symm.continuous)).subtype_mk _)⟩
    have hk : ∀ x, H.symm (j₀ x) = ⟨((e x : standard g), 0), (e x).2, by norm_num⟩ := fun x => by
      show H.symm (H ⟨P (zero, e x), _⟩) = _
      rw [H.symm_apply_apply]
      exact Subtype.ext (hP0 zero (e x) rfl)
    have hkj : ∀ x, k (j₀ x) = x := fun x => by
      show e.symm ⟨(H.symm (j₀ x) : standard g × ℝ).1, _⟩ = x
      rw [e.symm_apply_eq]
      exact Subtype.ext (by rw [hk])
    have h₁ : (k.comp j₀).HomotopicRel (ContinuousMap.id _) {S.basepoint} := by
      rw [show k.comp j₀ = ContinuousMap.id _ from ContinuousMap.ext hkj]
      exact ⟨ContinuousMap.HomotopyRel.refl _ _⟩
    have h₂ : (j₀.comp k).HomotopicRel (ContinuousMap.id _) {j₀ S.basepoint} := by
      have hm : ∀ (s : unitInterval) (v : ↥(solid (2 * g))),
          ((H.symm v : standard g × ℝ).1, (s : ℝ) * (H.symm v : standard g × ℝ).2) ∈
            W ×ˢ Icc (-1 : ℝ) 1 := fun s v => by
        obtain ⟨h1, h2⟩ := (H.symm v).2.2
        obtain ⟨h3, h4⟩ := s.2
        exact ⟨(H.symm v).2.1, by nlinarith, by nlinarith⟩
      refine ⟨{
        toFun := fun q => H ⟨_, hm q.1 q.2⟩
        continuous_toFun := H.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
        map_zero_left := fun v => by
          show H _ = H ⟨P (zero, e (k v)), _⟩
          refine congrArg H (Subtype.ext ?_)
          refine Eq.trans ?_ (hP0 zero (e (k v)) rfl).symm
          simp [k]
        map_one_left := fun v => by
          show H _ = v
          conv_rhs => rw [← H.apply_symm_apply v]
          exact congrArg H (Subtype.ext (by simp))
        prop' := fun s v hv => by
          rw [mem_singleton_iff.1 hv]
          show H _ = j₀ (k (j₀ S.basepoint))
          rw [hkj]
          conv_rhs => rw [← H.apply_symm_apply (j₀ S.basepoint)]
          refine congrArg H (Subtype.ext ?_)
          simp [hk] }⟩
    have hb := FundamentalGroup.bijective_mapOfEq_of_homotopicRel j₀ k rfl (hkj _) h₁ h₂
    rw [← FundamentalGroup.mapOfEq_eq_of_homotopicRel (hhom jp one fun _ => rfl) hp rfl] at hb
    have hmap : ∀ {v : ↥(solid (2 * g))} (h : jp S.basepoint = v),
        Bijective (FundamentalGroup.mapOfEq jp h) →
          Bijective (FundamentalGroup.map jp S.basepoint) := fun h hbij => by
      subst h
      rwa [show ⇑(FundamentalGroup.map jp S.basepoint) = FundamentalGroup.mapOfEq jp rfl from
        funext fun γ => (FundamentalGroup.mapOfEq_rfl_apply jp γ).symm]
    exact hmap hp hb

end OneBoundary

end Surface
