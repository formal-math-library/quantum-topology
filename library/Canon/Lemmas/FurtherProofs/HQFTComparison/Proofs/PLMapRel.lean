/-
The piecewise affine comparison of two triangulations, homotopic to the identity relative to the
boundary.
-/
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.RelRetraction
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.AbsorbedCopy
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.DoubleWhitehead

/-!
# Comparing triangulations relative to the boundary, up to homotopy relative to the boundary

Two triangulations of a compact 3-manifold which agree on the boundary are related by a piecewise
affine bijection which is the identity of the boundary and, as a map of the manifold, homotopic to
the identity relative to the boundary.  The bijection is that of the doubles outside the cores; as
the shells are absorbed by pushes homotopic to projections relative to their tops, no homotopy
moves a point of the boundary.

## Main results

* `FieldTheoryResults.HQFTComparison.exists_plMap_rel`: the bijection.
-/

open Set Function Topology AbstractSimplicialComplex TriangulationB
open Canon (manifoldBoundary IsTopologicalManifoldWithBoundary IsPiecewiseAffineBijOn)
open FieldTheoryResults.Orbifold
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.HQFTComparison

variable {X : Type} [TopologicalSpace X] {T S : TriangulationB X} {B : Set X}

/-- Composing homotopic maps relative to a set with a map gives homotopic maps relative to the
preimage. -/
theorem homotopicRel_comp_right {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {k k' : C(X, Z)} (h : k.HomotopicRel k' B) (f : C(Y, X)) {P : Set Y} (hP : MapsTo f P B) :
    (k.comp f).HomotopicRel (k'.comp f) P :=
  let ⟨F⟩ := h
  ⟨{ toFun := fun q => F (q.1, f q.2)
     continuous_toFun := by fun_prop
     map_zero_left := fun y => F.apply_zero _
     map_one_left := fun y => F.apply_one _
     prop' := fun t _ hy => F.eq_fst t (hP hy) }⟩

/-- A map homotopic to the identity relative to a set fixes it. -/
theorem apply_eq_self_of_homotopicRel_id {k : C(X, X)} (h : k.HomotopicRel (ContinuousMap.id X) B)
    {x : X} (hx : x ∈ B) : k x = x :=
  let ⟨F⟩ := h
  (F.eq_fst 1 hx).symm.trans (F.apply_one x)

/-- The double of a triangulation with itself folds onto the space by any map fixing the seam. -/
theorem exists_fold [T2Space X] {D : BoundaryMatch S S B} (A : MixedDouble D) {k : C(X, X)}
    (hk : ∀ x ∈ B, k x = x) :
    ∃ fold : C(A.Space, X), (∀ y, fold (A.fstPoint y) = S.toHomeomorph y) ∧
      ∀ y, fold (A.sndPoint y) = k (S.toHomeomorph y) := by
  have := S.complex.compactSpace_realization
  let j : S.complex.stdRealization ⊕ S.complex.stdRealization → A.Space :=
    Sum.elim A.fstPoint A.sndPoint
  have hj : Continuous j :=
    A.isClosedEmbedding_fstPoint.continuous.sumElim A.isClosedEmbedding_sndPoint.continuous
  have hq : IsQuotientMap j := hj.isClosedMap.isQuotientMap hj fun p =>
    (A.mem_range_or p).elim (fun ⟨y, e⟩ => ⟨Sum.inl y, e⟩) fun ⟨y, e⟩ => ⟨Sum.inr y, e⟩
  let v : C(S.complex.stdRealization ⊕ S.complex.stdRealization, X) :=
    ⟨Sum.elim S.toHomeomorph fun y => k (S.toHomeomorph y),
      S.toHomeomorph.continuous.sumElim (k.continuous.comp S.toHomeomorph.continuous)⟩
  have hseam : ∀ y z, A.fstPoint y = A.sndPoint z →
      S.toHomeomorph y = k (S.toHomeomorph z) := fun y z e => by
    rw [← S.toHomeomorph.symm_apply_apply y, ← S.toHomeomorph.symm_apply_apply z,
      A.fst_eq_snd_iff] at e
    rw [← e.1, hk _ e.2]
  have hv : FactorsThrough v j := by
    rintro (y | y) (z | z) e
    · exact congrArg (fun w => v (Sum.inl w)) (A.isClosedEmbedding_fstPoint.injective e)
    · exact hseam y z e
    · exact (hseam z y e.symm).symm
    · exact congrArg (fun w => v (Sum.inr w)) (A.isClosedEmbedding_sndPoint.injective e)
  have hq' : IsQuotientMap (⟨j, hj⟩ : C(_, A.Space)) := hq
  exact ⟨hq'.lift v hv,
    fun y => DFunLike.congr_fun (hq'.lift_comp v hv) (Sum.inl y),
    fun y => DFunLike.congr_fun (hq'.lift_comp v hv) (Sum.inr y)⟩

/-- The points of the core lie in the open second copy. -/
theorem core_mem {g : (Fin S.numVertices → ℝ) × ℝ → Fin S.numVertices → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hg : IsPiecewiseAffineBijOn g (raisedSet S B ε) S.complex.stdRealization)
    (htop : ∀ z ∈ boundaryCoords S B, g (z, ε) = z) {y : Fin S.numVertices → ℝ}
    (hy : y ∈ S.complex.stdRealization) :
    g (y, 0) ∈ S.complex.stdRealization ∧ g (y, 0) ∉ boundaryCoords S B := by
  have hm : (y, (0 : ℝ)) ∈ raisedSet S B ε := (mem_raisedSet hε.le).2 ⟨hy, le_rfl, Or.inl rfl⟩
  refine ⟨hg.bijOn.mapsTo hm, fun hb => ?_⟩
  have hm' : (g (y, 0), ε) ∈ raisedSet S B ε :=
    (mem_raisedSet hε.le).2 ⟨hg.bijOn.mapsTo hm, hε.le, Or.inr ⟨hb, le_rfl⟩⟩
  exact hε.ne (congrArg Prod.snd (hg.bijOn.injOn hm hm' (htop _ hb).symm))

/-- The shelled copy of the first triangulation on the boundary. -/
theorem absorbMap_top {D : BoundaryMatch T S B} (A : MixedDouble D) {ε : ℝ} (hε : 0 < ε)
    {g : (Fin S.numVertices → ℝ) × ℝ → Fin S.numVertices → ℝ}
    (htop : ∀ z ∈ boundaryCoords S B, g (z, ε) = z)
    {gT : (Fin T.numVertices → ℝ) × ℝ → Fin T.numVertices → ℝ}
    {GT : (Fin T.numVertices → ℝ) → (Fin T.numVertices → ℝ) × ℝ}
    (hinv : InvOn GT gT (raisedSet T B ε) T.complex.stdRealization)
    (htopT : ∀ z ∈ boundaryCoords T B, gT (z, ε) = z) {y : T.complex.stdRealization}
    (hy : T.toHomeomorph y ∈ B) :
    A.absorbMap ε g (GT y.1) =
      extend A.snd (g ((S.toHomeomorph.symm (T.toHomeomorph y)).1, 0)) 0 := by
  have hyB := coe_mem_boundaryCoords.2 hy
  have e := hinv.1 (show (y.1, ε) ∈ raisedSet T B ε from
    (mem_raisedSet hε.le).2 ⟨y.2, hε.le, Or.inr ⟨hyB, le_rfl⟩⟩)
  rw [htopT _ hyB] at e
  rw [e, A.absorbMap_wall htop hyB, sub_self, MixedDouble.relabelCLM_boundary y hy]

open Classical in
/-- **The comparison relative to the boundary.**  Two triangulations equal on the boundary are
piecewise affinely the same by a bijection which is the identity of the boundary and homotopic to
the identity of the manifold relative to the boundary. -/
theorem exists_plMap_rel [Nonempty X] (hX : IsTopologicalManifoldWithBoundary 3 X)
    (hB : B = manifoldBoundary 3 X)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 X)ᶜ) (hBcl : IsClosed B)
    (D : BoundaryMatch T S B) :
    ∃ (q : (Fin T.numVertices → ℝ) → Fin S.numVertices → ℝ)
      (cq : C(T.complex.stdRealization, S.complex.stdRealization)),
      IsPiecewiseAffineBijOn q T.complex.stdRealization S.complex.stdRealization ∧
        (∀ y, (cq y : Fin S.numVertices → ℝ) = q y.1) ∧
        (∀ y, T.toHomeomorph y ∈ B → S.toHomeomorph (cq y) = T.toHomeomorph y) ∧
        (T.toHomeomorph : C(T.complex.stdRealization, X)).HomotopicRel
          ((S.toHomeomorph : C(S.complex.stdRealization, X)).comp cq) (T.toHomeomorph ⁻¹' B) := by
  have := hX.t2Space
  obtain ⟨A⟩ := MixedDouble.nonempty D
  obtain ⟨A'⟩ := MixedDouble.nonempty D.diag
  obtain ⟨εT, hεT, hT⟩ := exists_relRetraction (T := T) hX hB
  obtain ⟨εS, hεS, hS⟩ := exists_relRetraction (T := S) hX hB
  set ε := min εT εS
  have hε : 0 < ε := lt_min hεT hεS
  obtain ⟨gT, GT, kT, -, hGT, hinvT, htopT, hkT, hkTid⟩ := hT ε hε (min_le_left _ _)
  obtain ⟨gS, GS, kS, hgS, hGS, hinvS, htopS, hkS, hkSid⟩ := hS ε hε (min_le_right _ _)
  have hBc : ∀ R : TriangulationB X, IsClosed (boundaryCoords R B) := fun R =>
    ((isCompact_iff_compactSpace.2 R.complex.compactSpace_realization).isClosed
      |>.isClosedEmbedding_subtypeVal.isClosedMap) _ (hBcl.preimage R.toHomeomorph.continuous)
  -- the core as a set of points of the double
  have := S.complex.compactSpace_realization
  let core : S.complex.stdRealization → A.Space := fun y =>
    A.sndPoint ⟨_, (core_mem hε hgS htopS y.2).1⟩
  have hcore : Continuous core := by
    refine A.isClosedEmbedding_sndPoint.continuous.comp (Continuous.subtype_mk ?_ _)
    exact hgS.isPiecewiseAffineOn.1.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun y =>
        (mem_raisedSet hε.le).2 ⟨y.2, le_rfl, Or.inl rfl⟩
  obtain ⟨τ, ψ, h, H, hτ, hψ, hhsnd, hhfst, hτh, hH0, hH1, hHfix⟩ :=
    A.exists_doubleMap hX hB μ A' (isCompact_range hcore) (by
      rintro _ ⟨y, rfl⟩
      exact (A.heightFun_sndPoint _).1.lt_of_ne fun e => (core_mem hε hgS htopS y.2).2
        (coe_mem_boundaryCoords.2 ((A.heightFun_sndPoint _).2.1 e.symm)))
  have hτcore : ∀ y : S.complex.stdRealization, τ (core y).1 = extend A'.snd (gS (y.1, 0)) 0 :=
    fun y => by rw [hτh _ (mem_range_self y), hhsnd]; rfl
  have hsub : A.core gS ⊆ A.complex.stdRealization := by
    rintro _ ⟨y, hy, rfl⟩
    exact (A.sndPoint ⟨_, (core_mem hε hgS htopS hy).1⟩).2
  have hkeep : A.complex.stdRealization \ A.core gS ∪ A.coreEdge gS ⊆ A.complex.stdRealization :=
    union_subset sdiff_subset ((A.coreEdge_subset gS).trans hsub)
  have hτ' : IsPiecewiseAffineBijOn τ (A.complex.stdRealization \ A.core gS ∪ A.coreEdge gS)
      (A'.complex.stdRealization \ A'.core gS ∪ A'.coreEdge gS) := by
    refine ⟨hτ.isPiecewiseAffineOn.mono hkeep, ?_⟩
    have himg : ∀ Y ⊆ S.complex.stdRealization,
        τ '' ((fun y => extend A.snd (gS (y, 0)) 0) '' Y) =
          (fun y => extend A'.snd (gS (y, 0)) 0) '' Y := fun Y hY => by
      rw [image_image]
      exact image_congr fun y hy => hτcore ⟨y, hY hy⟩
    have e : τ '' (A.complex.stdRealization \ A.core gS ∪ A.coreEdge gS) =
        A'.complex.stdRealization \ A'.core gS ∪ A'.coreEdge gS := by
      rw [image_union, hτ.bijOn.injOn.image_sdiff_subset hsub, hτ.bijOn.image_eq,
        MixedDouble.core, MixedDouble.coreEdge, himg _ subset_rfl,
        himg (boundaryCoords S B) (Subtype.coe_image_subset _ _)]
      rfl
    exact e ▸ (hτ.bijOn.injOn.mono hkeep).bijOn_image
  -- the bijection
  have hM := (A.absorbMap_spec hε (hBc T) hgS htopS).comp hGT
  have hM' := (A'.absorbMap_spec hε (hBc S) hgS htopS).comp hGS
  set M := A.absorbMap ε gS ∘ GT with hMdef
  set M' := A'.absorbMap ε gS ∘ GS with hM'def
  set K := (⟨S.numVertices, S.complex, S.toHomeomorph⟩ : Canon.Triangulation X).geometricComplex
  have hK : K.space = S.complex.stdRealization := Canon.Triangulation.space_geometricComplex _
  obtain ⟨N, hN, hNinv⟩ := Canon.Ends.exists_symm_space (L := K)
    (Canon.Triangulation.finite_faces_geometricComplex _) (f := M') (by rw [hK]; exact hM')
  rw [hK] at hN hNinv
  set q := N ∘ τ ∘ M
  have hq : IsPiecewiseAffineBijOn q T.complex.stdRealization S.complex.stdRealization :=
    hN.comp (hτ'.comp hM)
  let cq : C(T.complex.stdRealization, S.complex.stdRealization) :=
    ⟨fun y => ⟨q y.1, hq.bijOn.mapsTo y.2⟩,
      (continuousOn_iff_continuous_domRestrict.1 hq.isPiecewiseAffineOn.1).subtype_mk _⟩
  have hMq : ∀ y : T.complex.stdRealization, M' (cq y).1 = τ (M y.1) := fun y =>
    hNinv.2 (hτ'.bijOn.mapsTo (hM.bijOn.mapsTo y.2))
  have hMB : ∀ y : T.complex.stdRealization, T.toHomeomorph y ∈ B →
      M y.1 = (core (S.toHomeomorph.symm (T.toHomeomorph y))).1 := fun y hy =>
    absorbMap_top A hε htopS hinvT htopT hy
  have hqB : ∀ y, T.toHomeomorph y ∈ B → S.toHomeomorph (cq y) = T.toHomeomorph y := fun y hy => by
    set w := S.toHomeomorph.symm (T.toHomeomorph y)
    have hw : S.toHomeomorph w ∈ B := by rwa [S.toHomeomorph.apply_symm_apply]
    have e : M' w.1 = τ (M y.1) := by
      rw [hMB y hy, hτcore, hM'def, comp_apply, absorbMap_top A' hε htopS hinvS htopS hw,
        S.toHomeomorph.symm_apply_apply]
    have : cq y = w := Subtype.ext (hM'.bijOn.injOn (cq y).2 w.2 ((hMq y).trans e.symm))
    rw [this, S.toHomeomorph.apply_symm_apply]
  -- both shelled copies fold to the retractions
  have hkTB := fun x => apply_eq_self_of_homotopicRel_id (x := x) hkTid
  have hkSB := fun x => apply_eq_self_of_homotopicRel_id (x := x) hkSid
  have hψB := fun x => apply_eq_self_of_homotopicRel_id (x := x) hψ
  obtain ⟨fold, hfold₁, hfold₂⟩ := exists_fold A' hkSB
  have hMmem : ∀ y : T.complex.stdRealization, M y.1 ∈ A.complex.stdRealization := fun y =>
    hkeep (hM.bijOn.mapsTo y.2)
  let cM : C(T.complex.stdRealization, A.Space) := ⟨fun y => ⟨_, hMmem y⟩,
    (continuousOn_iff_continuous_domRestrict.1 hM.isPiecewiseAffineOn.1).subtype_mk _⟩
  -- a point of a shell
  have hshell : ∀ (v : S.complex.stdRealization) {t : ℝ}, S.toHomeomorph v ∈ B → 0 ≤ t → t ≤ ε →
      ∃ u : S.complex.stdRealization, u.1 = gS (v.1, ε - t) ∧
        kS (S.toHomeomorph u) = S.toHomeomorph v := fun v t hv ht hle => by
    have hm : (v.1, ε - t) ∈ raisedSet S B ε := (mem_raisedSet hε.le).2
      ⟨v.2, sub_nonneg.2 hle, Or.inr ⟨coe_mem_boundaryCoords.2 hv, sub_le_self _ ht⟩⟩
    exact ⟨⟨_, hgS.bijOn.mapsTo hm⟩, rfl, hkS _ v (congrArg Prod.fst (hinvS.1 hm))⟩
  have hfoldS : ∀ (w : S.complex.stdRealization) (p : A'.Space), p.1 = M' w.1 →
      fold p = kS (S.toHomeomorph w) := fun w p hp => by
    have hG := hGS.bijOn.mapsTo w.2
    obtain ⟨hv, h0, hcase⟩ := (mem_raisedSet hε.le).1 hG
    set v : S.complex.stdRealization := ⟨_, hv⟩
    rw [hkS w v rfl]
    rcases hcase with e | ⟨hvB, hle⟩
    · have : p = A'.fstPoint v := Subtype.ext <| by
        rw [hp, hM'def, comp_apply, show GS w.1 = (v.1, 0) from Prod.ext rfl e, A'.absorbMap_base]
        rfl
      rw [this, hfold₁]
    · have hvB' : S.toHomeomorph v ∈ B := coe_mem_boundaryCoords.1 (show v.1 ∈ _ from hvB)
      obtain ⟨u, hu, hku⟩ := hshell v hvB' h0 hle
      have : p = A'.sndPoint u := Subtype.ext <| by
        rw [hp, hM'def, comp_apply, show GS w.1 = (v.1, (GS w.1).2) from rfl,
          A'.absorbMap_wall htopS hvB, MixedDouble.relabelCLM_boundary v hvB',
          S.toHomeomorph.symm_apply_apply, ← hu]
        rfl
      rw [this, hfold₂, hku]
  have hfoldT : ∀ y, fold (h (cM y)) = ψ (kT (T.toHomeomorph y)) := fun y => by
    have hG := hGT.bijOn.mapsTo y.2
    obtain ⟨hv, h0, hcase⟩ := (mem_raisedSet hε.le).1 hG
    set v : T.complex.stdRealization := ⟨_, hv⟩
    rw [hkT y v rfl]
    rcases hcase with e | ⟨hvB, hle⟩
    · have : cM y = A.fstPoint (T.toHomeomorph.symm (T.toHomeomorph v)) := Subtype.ext <| by
        show A.absorbMap ε gS (GT y.1) = _
        rw [show GT y.1 = (v.1, 0) from Prod.ext rfl e, A.absorbMap_base,
          T.toHomeomorph.symm_apply_apply]
        rfl
      rw [this, hhfst, hfold₁, S.toHomeomorph.apply_symm_apply]
    · have hvB' : T.toHomeomorph v ∈ B := coe_mem_boundaryCoords.1 (show v.1 ∈ _ from hvB)
      set v' := S.toHomeomorph.symm (T.toHomeomorph v)
      obtain ⟨u, hu, hku⟩ :=
        hshell v' (by rwa [S.toHomeomorph.apply_symm_apply]) h0 hle
      have : cM y = A.sndPoint u := Subtype.ext <| by
        show A.absorbMap ε gS (GT y.1) = _
        rw [show GT y.1 = (v.1, (GT y.1).2) from rfl, A.absorbMap_wall htopS hvB,
          MixedDouble.relabelCLM_boundary v hvB', ← hu]
        rfl
      rw [this, hhsnd, hfold₂, hku, S.toHomeomorph.apply_symm_apply]
      exact (hψB _ hvB').symm
  -- the homotopy
  let tT : C(T.complex.stdRealization, X) := T.toHomeomorph
  set P := T.toHomeomorph ⁻¹' B
  have h₁ : tT.HomotopicRel (kT.comp tT) P := by
    have := homotopicRel_comp_right hkTid.symm tT (P := P) fun y hy => hy
    rwa [ContinuousMap.id_comp] at this
  have h₂ : (kT.comp tT).HomotopicRel ((ψ : C(X, X)).comp (kT.comp tT)) P := by
    have := homotopicRel_comp_right hψ.symm (kT.comp tT) (P := P) fun y hy => by
      show kT (T.toHomeomorph y) ∈ B
      rwa [hkTB _ hy]
    rwa [ContinuousMap.id_comp] at this
  have h₃ : ((ψ : C(X, X)).comp (kT.comp tT)).HomotopicRel
      (kS.comp ((S.toHomeomorph : C(_, X)).comp cq)) P := by
    refine ⟨{
      toFun := fun p => fold (H (p.1, cM p.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun y => (congrArg fold (hH0 _)).trans (hfoldT y)
      map_one_left := fun y => hfoldS (cq y) _ ((hH1 (cM y)).trans (hMq y).symm)
      prop' := fun t y hy => ?_ }⟩
    show fold (H (t, cM y)) = _
    have e : cM y = core (S.toHomeomorph.symm (T.toHomeomorph y)) := Subtype.ext (hMB y hy)
    rw [hHfix t _ (e ▸ mem_range_self _)]
    exact hfoldT y
  have h₄ : (kS.comp ((S.toHomeomorph : C(_, X)).comp cq)).HomotopicRel
      ((S.toHomeomorph : C(_, X)).comp cq) P := by
    have := homotopicRel_comp_right hkSid ((S.toHomeomorph : C(_, X)).comp cq) (P := P)
      fun y hy => by
        show S.toHomeomorph (cq y) ∈ B
        rwa [hqB y hy]
    rwa [ContinuousMap.id_comp] at this
  exact ⟨q, cq, hq, fun y => rfl, hqB, h₁.trans (h₂.trans (h₃.trans h₄))⟩

end FieldTheoryResults.HQFTComparison
