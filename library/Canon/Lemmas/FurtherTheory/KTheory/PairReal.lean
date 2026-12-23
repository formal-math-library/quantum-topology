import Canon.Lemmas.FurtherTheory.KTheory.PairComplex
import Canon.Lemmas.FurtherTheory.KTheory.RealBundleMonoid

/-!
# The pair sequence of Real K-theory

For a closed invariant subspace `Y` of a compact Hausdorff Real space `X` the sequence
`KR(X, Y) → KR(X) → KR(Y)` is exact, and `KR(X, ∅) → KR(X)` is bijective.

## Main results

* `FurtherTheory.KPair.exists_collapse_realBundle`: a Real bundle trivial on `Y` comes from `X/Y`.
* `FurtherTheory.KPair.relativeKR_exact`: exactness.
* `FurtherTheory.KPair.relativeKR_empty_bijective`: the pair `(X, ∅)`.
-/

noncomputable section

namespace FurtherTheory.KPair

open FreeFermion KTheory Matrix Bundle Topology

variable {X : RealSpace} {Y : Set X.carrier} {k : Type} [Fintype k] [DecidableEq k]

/-- An invariant subspace as a Real space. -/
def realSubspace (X : RealSpace) (Y : Set X.carrier) (hY : Set.MapsTo X.conj Y Y) : RealSpace where
  carrier := Y
  conj := ⟨fun y => ⟨X.conj y.1, hY y.2⟩,
    (X.conj.continuous.comp continuous_subtype_val).subtype_mk _⟩
  conj_conj y := Subtype.ext (X.conj_conj y.1)

/-- The inclusion of an invariant subspace. -/
def realIncl (X : RealSpace) (Y : Set X.carrier) (hY : Set.MapsTo X.conj Y Y) :
    C((realSubspace X Y hY).carrier, X.carrier) :=
  subspaceIncl Y

/-- The inclusion of an invariant subspace is equivariant. -/
theorem realIncl_conj (X : RealSpace) (Y : Set X.carrier) (hY : Set.MapsTo X.conj Y Y)
    (y : (realSubspace X Y hY).carrier) :
    realIncl X Y hY ((realSubspace X Y hY).conj y) = X.conj (realIncl X Y hY y) :=
  rfl

/-- The map to the collapsed Real space. -/
def realCollapseIncl (X : RealSpace) (Y : Set X.carrier) (hY : Set.MapsTo X.conj Y Y) :
    C(X.carrier, (X.collapse Y hY).carrier) :=
  collapseIncl Y

/-- The map to the collapsed Real space is equivariant. -/
theorem realCollapseIncl_conj (X : RealSpace) (Y : Set X.carrier) (hY : Set.MapsTo X.conj Y Y)
    (x : X.carrier) :
    realCollapseIncl X Y hY (X.conj x) = (X.collapse Y hY).conj (realCollapseIncl X Y hY x) :=
  rfl

/-- The base point of the collapsed Real space. -/
def realCollapseBase (X : RealSpace) (Y : Set X.carrier) (hY : Set.MapsTo X.conj Y Y) :
    C(RealSpace.point.carrier, (X.collapse Y hY).carrier) :=
  collapseBase X.carrier Y

/-- The base point is fixed by the involution. -/
theorem realCollapseBase_conj (X : RealSpace) (Y : Set X.carrier) (hY : Set.MapsTo X.conj Y Y)
    (w : RealSpace.point.carrier) :
    realCollapseBase X Y hY (RealSpace.point.conj w) =
      (X.collapse Y hY).conj (realCollapseBase X Y hY w) :=
  rfl

/-- The restriction to an invariant subspace. -/
def restrictKR (X : RealSpace) (Y : Set X.carrier) (hY : Set.MapsTo X.conj Y Y) :
    KR X →+ KR (realSubspace X Y hY) :=
  KR.pullback (realIncl X Y hY) (realIncl_conj X Y hY)

/-- The pullback along `X → X/Y`. -/
def collapseKR (X : RealSpace) (Y : Set X.carrier) (hY : Set.MapsTo X.conj Y Y) :
    KR (X.collapse Y hY) →+ KR X :=
  KR.pullback (realCollapseIncl X Y hY) (realCollapseIncl_conj X Y hY)

/-- Pulling back twice is pulling back along the composite. -/
theorem KR_pullback_pullback {V W : RealSpace} (g : C(W.carrier, X.carrier))
    (hg : ∀ w, g (W.conj w) = X.conj (g w)) (f : C(V.carrier, W.carrier))
    (hf : ∀ v, f (V.conj v) = W.conj (f v)) (h : C(V.carrier, X.carrier))
    (hh : ∀ v, h (V.conj v) = X.conj (h v)) (e : h = g.comp f) (a : KR X) :
    KR.pullback f hf (KR.pullback g hg a) = KR.pullback h hh a := by
  subst e
  induction a using QuotientAddGroup.induction_on with
  | H a =>
    induction a using FreeAbelianGroup.induction_on' with
    | zero => simp
    | pure ξ =>
      show KR.pullback f hf (KR.pullback g hg (KR.of ξ)) = KR.pullback (g.comp f) hh (KR.of ξ)
      rw [KR_pullback_of, KR_pullback_of, KR_pullback_of]
      have ιgf := RealBundle.pullback_isInducing (g.comp f) ξ.bundle
      have ιg := RealBundle.pullback_isInducing g ξ.bundle
      have ιf := RealBundle.pullback_isInducing f (ComplexVectorBundle.pullback g ξ.bundle)
      exact KR.of_congr ⟨fun _ => LinearEquiv.refl ℂ _,
        ιgf.continuous_iff.2 ((continuous_fst.comp ιf.continuous).prodMk
          ((continuous_snd.comp ιg.continuous).comp (continuous_snd.comp ιf.continuous))),
        ιf.continuous_iff.2 ((continuous_fst.comp ιgf.continuous).prodMk (ιg.continuous_iff.2
          ((f.continuous.comp (continuous_fst.comp ιgf.continuous)).prodMk
            (continuous_snd.comp ιgf.continuous)))),
        fun _ _ => rfl⟩
    | neg a ha => simp only [QuotientAddGroup.mk_neg, map_neg, ha]
    | add a b ha hb => simp only [QuotientAddGroup.mk_add, map_add, ha, hb]

variable [CompactSpace X.carrier] [T2Space X.carrier]

/-- A Real bundle that is trivial over a closed invariant subspace is pulled back from the
collapsed space. -/
theorem exists_collapse_realBundle (hY : IsClosed Y) (hYc : Set.MapsTo X.conj Y Y)
    (ξ : RealBundle X)
    (h : (RealBundle.pullback (realIncl X Y hYc) (realIncl_conj X Y hYc)
      ξ).Isomorphic (oneReal (realSubspace X Y hYc) k)) :
    ∃ η : RealBundle (X.collapse Y hYc),
      (RealBundle.pullback (realCollapseIncl X Y hYc) (realCollapseIncl_conj X Y hYc)
        η).Isomorphic ξ ∧
      (RealBundle.pullback (realCollapseBase X Y hYc)
        (realCollapseBase_conj X Y hYc) η).Isomorphic (oneReal RealSpace.point k) := by
  obtain ⟨N, ⟨e₀⟩⟩ := exists_embedding ξ.bundle
  have he := RealPhases.isEquivariant_realEmbedding ξ e₀
  set e := RealPhases.realEmbedding ξ e₀ with hee
  set R := RealPhases.swapRep (Fin N)
  set U := R.U ()
  have hUU : U * cj true U = 1 := (R.sq_mul ()).trans (by simp)
  obtain ⟨g, -, hg, hgσ⟩ := h
  have hone : ∀ c : k → ℂ, c ∈ LinearMap.range (1 : Matrix k k ℂ).mulVecLin := fun c => ⟨c, by simp⟩
  let L : ∀ _ : (realSubspace X Y hYc).carrier, (k → ℂ) →ₗ[ℂ] (Fin N ⊕ Fin N → ℂ) := fun y =>
    (e.map (realIncl X Y hYc y)).comp ((g y).symm.toLinearMap.comp
      (LinearMap.codRestrict _ LinearMap.id hone))
  have hLinj : ∀ y c, L y c = 0 → c = 0 := fun y c hc => by
    have := (g y).symm.injective ((e.inj (realIncl X Y hYc y) (hc.trans (map_zero _).symm)).trans
      (map_zero (g y).symm).symm)
    exact congrArg Subtype.val this
  have hLc : ∀ c, Continuous fun y => L y c := fun c => by
    have hs : Continuous fun y : (realSubspace X Y hYc).carrier =>
        (⟨y, ⟨c, hone c⟩⟩ : TotalSpace ℂ (oneReal (realSubspace X Y hYc) k).bundle.E) :=
      (rangeBundle_isInducing (hc := (projField_one (realSubspace X Y hYc) k).continuous)
        (hP := (projField_one (realSubspace X Y hYc) k).idem)).continuous_iff.2
          (continuous_id.prodMk continuous_const)
    exact e.continuous.comp (continuous_snd.comp
      ((RealBundle.pullback_isInducing (realIncl X Y hYc) ξ.bundle).continuous.comp (hg.comp hs)))
  have hLσ : ∀ (y : (realSubspace X Y hYc).carrier) c,
      L ((realSubspace X Y hYc).conj y) (star c) = U *ᵥ star (L y c) := fun y c => by
    have h₁ := hgσ (x := y) (y := (realSubspace X Y hYc).conj y) rfl ((g y).symm ⟨c, hone c⟩)
    replace h₁ := h₁.trans (congrArg _ ((g y).apply_symm_apply _))
    have h₂ : (⟨star c, hone (star c)⟩ :
        (oneReal (realSubspace X Y hYc) k).bundle.E ((realSubspace X Y hYc).conj y)) =
        (oneReal (realSubspace X Y hYc) k).conjMap (x := y) rfl ⟨c, hone c⟩ :=
      Subtype.ext (show star c = (1 : Matrix k k ℂ) *ᵥ star c by rw [one_mulVec])
    show e.map (realIncl X Y hYc ((realSubspace X Y hYc).conj y))
      ((g ((realSubspace X Y hYc).conj y)).symm ⟨star c, hone (star c)⟩) = _
    rw [h₂, ← h₁, LinearEquiv.symm_apply_apply]
    exact he () (realIncl X Y hYc y) _
  let S₀ : C(Y, Fin N ⊕ Fin N → k → ℂ) := ⟨fun y i j => L y (Pi.single j 1) i,
    continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp (hLc _)⟩
  obtain ⟨T, hT⟩ := ContinuousMap.exists_restrict_eq hY S₀
  let T' : X.carrier → Matrix (Fin N ⊕ Fin N) k ℂ := fun x => Matrix.of (T x)
  have hT' : ∀ y : Y, T' y.1 = LinearMap.toMatrix' (L y) := fun y => by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    exact congrFun (congrFun (DFunLike.congr_fun hT y) i) j
  have hTc : ∀ (y : Y) c, T' y.1 *ᵥ c = L y c := fun y c => by
    rw [hT', ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  let S : X.carrier → Matrix (Fin N ⊕ Fin N) k ℂ := fun x =>
    (2⁻¹ : ℝ) • (T' x + U * cj true (T' (X.conj x)))
  have hScont : Continuous S :=
    ((show Continuous T' from T.continuous).add (continuous_const.matrix_mul
      ((continuous_cj true).comp
        ((show Continuous T' from T.continuous).comp X.conj.continuous)))).const_smul (2⁻¹ : ℝ)
  have hcjU : ∀ M : Matrix (Fin N ⊕ Fin N) k ℂ, U * cj true (U * cj true M) = M := fun M => by
    rw [cj_mul, cj_cj, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hSY : ∀ y : Y, S y.1 = T' y.1 := fun y => by
    have h₁ : U * cj true (T' (X.conj y.1)) = T' y.1 := by
      refine Matrix.ext_iff_mulVec.2 fun c => ?_
      have h₂ := hLσ y c
      rw [← mulVec_mulVec]
      have h₃ : cj true (T' (X.conj y.1)) *ᵥ c = star (T' (X.conj y.1) *ᵥ star c) := by
        simpa [cjVec] using cj_mulVec true (T' (X.conj y.1)) (star c)
      rw [h₃, hTc ⟨X.conj y.1, hYc y.2⟩,
        show L ⟨X.conj y.1, hYc y.2⟩ (star c) = U *ᵥ star (L y c) from h₂, hTc,
        RealPhases.mulVec_star_mulVec_star R]
    show (2⁻¹ : ℝ) • _ = _
    rw [h₁, ← two_smul ℝ, smul_smul]
    norm_num
  have hSσ : ∀ x, S (X.conj x) * (stdRep k).U () = U * cj true (S x) := fun x => by
    show S (X.conj x) * 1 = _
    rw [Matrix.mul_one]
    show (2⁻¹ : ℝ) • _ = U * cj true ((2⁻¹ : ℝ) • _)
    rw [← Complex.coe_smul (2⁻¹ : ℝ) (T' x + _), cj_real_smul, Matrix.mul_smul, Complex.coe_smul,
      cj_add, Matrix.mul_add, hcjU, X.conj_conj, add_comm]
  have hYU : Y ⊆ frameSet e S := fun x hx => by
    have hSc : ∀ c, S x *ᵥ c = L ⟨x, hx⟩ c := fun c => by rw [hSY ⟨x, hx⟩, hTc ⟨x, hx⟩]
    refine mem_frameSet e (Matrix.ext_iff_mulVec.2 fun c => ?_)
      (fun c hc => hLinj ⟨x, hx⟩ c ((hSc c).symm.trans hc)) ?_
    · rw [← mulVec_mulVec, hSc c]
      exact ((e.isProjTo_proj x).fixed _).2 ⟨_, rfl⟩
    · let y : (realSubspace X Y hYc).carrier := ⟨x, hx⟩
      refine ((g y).finrank_eq).trans ?_
      refine (LinearEquiv.ofTop _ ?_).finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℂ)
      exact eq_top_iff.2 fun c _ => hone c
  obtain ⟨ρ, hρ, hsupp⟩ := exists_cutoff hY (isOpen_frameSet e hScont) hYU
  let D : Flattening e k := ⟨S, hScont, ρ * ρ.comp X.conj,
    (tsupport_mul_subset_left (f := ρ) (g := ρ.comp X.conj)).trans hsupp⟩
  have hf := D.isEquivariant_embedding (τ := RealPhases.act X) (R₁ := stdRep k)
    (RealPhases.bundleAct_surjective ξ) he
    (fun _ x => by
      show ρ (X.conj x) * ρ (X.conj (X.conj x)) = ρ x * ρ (X.conj x)
      rw [X.conj_conj, mul_comm])
    fun _ x => hSσ x
  set f := D.embedding with hfdef
  have hP := Embedding.projField (RealPhases.bundleAct_surjective ξ) hf
  have hPY : ∀ x ∈ Y, f.proj x = fromBlocks 1 0 0 0 := fun x hx => D.proj_embedding (by
    show ρ x * ρ (X.conj x) = 1
    rw [hρ hx, hρ (hYc hx)]
    exact mul_one 1)
  set Q₀ : Matrix (k ⊕ (Fin N ⊕ Fin N)) (k ⊕ (Fin N ⊕ Fin N)) ℂ := fromBlocks 1 0 0 0
  let Q : (X.collapse Y hYc).carrier → Matrix (k ⊕ (Fin N ⊕ Fin N)) (k ⊕ (Fin N ⊕ Fin N)) ℂ :=
    collapseLift f.proj Q₀ hPY
  have hQ : ProjField ((stdRep k).sum R) (RealPhases.act (X.collapse Y hYc)) Q :=
    ⟨continuous_collapseLift _ hPY hP.continuous,
      collapse_cases (fun x => hP.herm x)
        (Matrix.IsHermitian.fromBlocks isHermitian_one (by simp) isHermitian_zero),
      collapse_cases (fun x => hP.idem x)
        (show Q₀ * Q₀ = Q₀ by simp [Q₀, fromBlocks_multiply]),
      fun i => collapse_cases (fun x => hP.equiv i x)
        (show ((stdRep k).sum R).U i * cj true Q₀ = Q₀ * ((stdRep k).sum R).U i by
          simp [Q₀, Rep.sum, stdRep, cj_fromBlocks, fromBlocks_multiply])⟩
  refine ⟨RealPhases.fieldBundle hQ, ?_, ?_⟩
  · refine isomorphic_trans
      (RealPhases.pullback_fieldBundle (realCollapseIncl X Y hYc) (realCollapseIncl_conj X Y hYc)
        hQ hP) ?_
    exact RealBundle.Isomorphic.inverse ⟨fun x => f.rangeEquiv x, f.continuous_rangeEquiv.1,
      f.continuous_rangeEquiv.2, fun {x y} e v => Subtype.ext (by subst e; exact hf () x v)⟩
  · have hQb : ProjField ((stdRep k).sum R) (RealPhases.act RealSpace.point)
        fun w => Q (realCollapseBase X Y hYc w) :=
      ⟨continuous_const, fun _ => hQ.herm _, fun _ => hQ.idem _,
        fun i w => hQ.equiv i (collapsePoint Y)⟩
    refine isomorphic_trans
      (RealPhases.pullback_fieldBundle (realCollapseBase X Y hYc) (realCollapseBase_conj X Y hYc)
        hQ hQb)
      (RealPhases.fieldBundle_iso
        (a := fun _ => fromCols (1 : Matrix k k ℂ) (0 : Matrix k (Fin N ⊕ Fin N) ℂ))
        (b := fun _ => fromRows (1 : Matrix k k ℂ) (0 : Matrix (Fin N ⊕ Fin N) k ℂ)) _ _ ?_)
    have hb : ∀ w, Q (realCollapseBase X Y hYc w) = Q₀ := fun _ => rfl
    refine ⟨continuous_const, continuous_const, fun w => ⟨Matrix.one_mul _, ?_⟩,
      fun w => ⟨?_, Matrix.mul_one _⟩, fun w => ?_, fun w => ?_, fun i w => ?_, fun i w => ?_⟩
    · rw [hb, fromCols_mul_fromBlocks]; simp
    · rw [hb, fromBlocks_mul_fromRows]; simp
    · rw [hb, fromRows_mul_fromCols]; simp [Q₀]
    · rw [fromCols_mul_fromRows]; simp
    · show (1 : Matrix k k ℂ) * cj true (fromCols 1 0) = fromCols 1 0 * fromBlocks 1 0 0 _
      rw [fromCols_mul_fromBlocks, cj_true, fromCols_map]
      simp
    · show fromBlocks (1 : Matrix k k ℂ) 0 0 (R.U i) * cj true (fromRows 1 0) = fromRows 1 0 * 1
      rw [cj_true, fromRows_map, fromBlocks_mul_fromRows, Matrix.mul_one]
      simp

/-- **Exactness of the sequence of a pair**: a class on a compact Hausdorff Real space restricts
to zero on a closed invariant subspace exactly when it comes from the relative group. -/
theorem relativeKR_exact (hY : IsClosed Y) (hYc : Set.MapsTo X.conj Y Y) (a : KR X) :
    restrictKR X Y hYc a = 0 ↔
      ∃ z : relativeKR X Y hYc, collapseKR X Y hYc z.1 = a := by
  have hcs : CompactSpace (realSubspace X Y hYc).carrier :=
    (isCompact_iff_compactSpace.1 hY.isCompact : CompactSpace Y)
  have : T2Space (realSubspace X Y hYc).carrier := (inferInstance : T2Space Y)
  constructor
  · intro h
    obtain ⟨ξ, N, _, _, rfl⟩ := exists_KR_eq_sub a
    rw [restrictKR, map_sub, sub_eq_zero, KR_pullback_of, KR_pullback_of,
      KR.of_congr (pullback_oneReal (X := X) (W := realSubspace X Y hYc) (k := N) _ _)] at h
    obtain ⟨γ, hγ⟩ := KR_of_eq_iff.1 h
    obtain ⟨γ', M, _, _, hM⟩ := exists_real_complement γ
    set ι : RealBundle X → RealBundle (realSubspace X Y hYc) :=
      RealBundle.pullback (realIncl X Y hYc) (realIncl_conj X Y hYc)
    have hadd : ∀ u v : RealBundle X,
        RealVect.mk (ι (u.whitneySum v)) = RealVect.mk (ι u) + RealVect.mk (ι v) := fun u v => by
      have s := RealBundle.pullback_isInducing (realIncl X Y hYc) (u.whitneySum v).bundle
      have i := fun r : RealBundle X => RealBundle.pullback_isInducing (realIncl X Y hYc) r.bundle
      have d := RealBundle.sum_isInducing (ι u).bundle (ι v).bundle
      have d' := (RealBundle.sum_isInducing u.bundle v.bundle)
      have a₁ := (i u).continuous.comp (continuous_fst.comp d.continuous)
      have a₂ := (i v).continuous.comp (continuous_snd.comp d.continuous)
      exact Quotient.sound ⟨fun x => LinearEquiv.refl ℂ _,
        d.continuous_iff.2 (Continuous.prodMk
          ((i u).continuous_iff.2 ((continuous_fst.comp s.continuous).prodMk
            (continuous_fst.comp (d'.continuous.comp (continuous_snd.comp s.continuous)))))
          ((i v).continuous_iff.2 ((continuous_fst.comp s.continuous).prodMk
            (continuous_snd.comp (d'.continuous.comp (continuous_snd.comp s.continuous)))))),
        s.continuous_iff.2 ((continuous_fst.comp a₁).prodMk (d'.continuous_iff.2
          ((continuous_snd.comp a₁).prodMk (continuous_snd.comp a₂)))),
        fun _ _ => rfl⟩
    have hst : (ι (ξ.whitneySum (oneReal X M))).Isomorphic
        (oneReal (realSubspace X Y hYc) (N ⊕ M)) := by
      refine Quotient.exact (s := realSetoid _) (?_ : RealVect.mk _ = RealVect.mk _)
      rw [hadd, show RealVect.mk (ι (oneReal X M)) = RealVect.mk (oneReal _ M) from
        Quotient.sound (pullback_oneReal _ _), mk_oneReal_sum, ← hM, ← add_assoc, ← add_assoc]
      exact congrArg (· + RealVect.mk γ') (Quotient.sound (s := realSetoid _) hγ)
    obtain ⟨η, hη, hη₀⟩ := exists_collapse_realBundle hY hYc _ hst
    refine ⟨⟨KR.of η - KR.of (oneReal (X.collapse Y hYc) (N ⊕ M)), ?_⟩, ?_⟩
    · show KR.pullback (realCollapseBase X Y hYc) (realCollapseBase_conj X Y hYc) _ = 0
      rw [map_sub, KR_pullback_of, KR_pullback_of, sub_eq_zero]
      exact (KR.of_congr hη₀).trans (KR.of_congr (pullback_oneReal _ _)).symm
    · show collapseKR X Y hYc (KR.of η - KR.of (oneReal (X.collapse Y hYc) (N ⊕ M))) = _
      have hsum : (oneReal X (N ⊕ M)).Isomorphic ((oneReal X N).whitneySum (oneReal X M)) :=
        Quotient.exact (s := realSetoid X) mk_oneReal_sum
      rw [collapseKR, map_sub, KR_pullback_of, KR_pullback_of, KR.of_congr hη,
        KR.of_congr (pullback_oneReal (X := X.collapse Y hYc) (W := X) (k := N ⊕ M) _ _),
        KR.of_add ((realSetoid X).iseqv.refl _), KR.of_add hsum]
      exact add_sub_add_right_eq_sub _ _ _
  · rintro ⟨z, rfl⟩
    let c : C((realSubspace X Y hYc).carrier, (X.collapse Y hYc).carrier) :=
      (realCollapseIncl X Y hYc).comp (realIncl X Y hYc)
    have hc : ∀ y, c ((realSubspace X Y hYc).conj y) = (X.collapse Y hYc).conj (c y) :=
      fun _ => rfl
    have e : c = (realCollapseBase X Y hYc).comp
        (ContinuousMap.const (realSubspace X Y hYc).carrier PUnit.unit) :=
      ContinuousMap.ext fun y => collapseIncl_of_mem y.2
    rw [restrictKR, collapseKR, KR_pullback_pullback (h := c) (hh := hc)
        (e := rfl),
      ← KR_pullback_pullback (X := X.collapse Y hYc) (W := RealSpace.point)
        (V := realSubspace X Y hYc) (realCollapseBase X Y hYc) (realCollapseBase_conj X Y hYc)
        (ContinuousMap.const _ PUnit.unit) (fun _ => rfl) c hc e]
    exact (congrArg _ (AddMonoidHom.mem_ker.1 z.2)).trans (map_zero _)

/-- The Real K-group of the empty space is zero. -/
theorem KR_eq_zero {W : RealSpace} [IsEmpty W.carrier] (a : KR W) : a = 0 := by
  induction a using QuotientAddGroup.induction_on with
  | H a =>
    induction a using FreeAbelianGroup.induction_on' with
    | zero => rfl
    | pure ξ =>
      have : IsEmpty (TotalSpace ℂ ξ.bundle.E) := ⟨fun p => isEmptyElim p.proj⟩
      have : IsEmpty (TotalSpace ℂ (ξ.whitneySum ξ).bundle.E) := ⟨fun p => isEmptyElim p.proj⟩
      have h : ξ.Isomorphic (ξ.whitneySum ξ) :=
        ⟨fun x => isEmptyElim x, continuous_of_const fun p => isEmptyElim p,
          continuous_of_const fun p => isEmptyElim p, fun {x} => isEmptyElim x⟩
      exact left_eq_add.1 (KR.of_add h)
    | neg a ha => rw [QuotientAddGroup.mk_neg, ha, neg_zero]
    | add a b ha hb => rw [QuotientAddGroup.mk_add, ha, hb, add_zero]

/-- **The pair with empty subspace gives back Real K-theory**: for a compact Hausdorff Real space
pulling back along `X → X/∅` identifies `KR(X, ∅)` with `KR(X)`. -/
theorem relativeKR_empty_bijective :
    Function.Bijective fun z : relativeKR X ∅ (Set.mapsTo_empty _ _) =>
      collapseKR X ∅ (Set.mapsTo_empty _ _) z.1 := by
  have : IsEmpty (realSubspace X ∅ (Set.mapsTo_empty _ _)).carrier :=
    inferInstanceAs (IsEmpty (∅ : Set X.carrier))
  have : CompactSpace (X.collapse ∅ (Set.mapsTo_empty _ _)).carrier :=
    inferInstanceAs (CompactSpace (Collapse _ _))
  have : T2Space (X.collapse ∅ (Set.mapsTo_empty _ _)).carrier := t2Space_collapse isClosed_empty
  have : CompactSpace RealSpace.point.carrier := inferInstanceAs (CompactSpace PUnit)
  have : T2Space RealSpace.point.carrier := inferInstanceAs (T2Space PUnit)
  refine ⟨fun z z' h => sub_eq_zero.1 (Subtype.ext ?_),
    fun a => (relativeKR_exact isClosed_empty _ a).1 (KR_eq_zero _)⟩
  rw [AddSubgroup.coe_sub, ZeroMemClass.coe_zero]
  set Z := X.collapse ∅ (Set.mapsTo_empty _ _) with hZ
  obtain ⟨w, hw⟩ := (RealPhases.phasesEquiv Z).surjective (z.1 - z'.1)
  rw [← hw, AddEquiv.map_eq_zero_iff]
  refine phases_eq_zero_of_restrict (τ := RealPhases.act X) (τZ := RealPhases.act Z)
    (fun _ _ => rfl) (fun _ => rfl) w ?_ ?_
  · refine (RealPhases.phasesEquiv X).map_eq_zero_iff.1 ?_
    refine ((RealPhases.phasesEquiv_map (X := Z) (W := X) (collapseIncl ∅) (fun _ => rfl)
      w).symm).trans ?_
    rw [hw, map_sub]
    exact sub_eq_zero.2 h
  · refine (map_eq_zero_congr (momAct_point (timeSymm 1)).symm _ _
      (RealPhases.isMap_act (X := Z) (W := RealSpace.point) (collapseBase X.carrier ∅)
        fun _ => rfl) w).2 ?_
    refine (RealPhases.phasesEquiv RealSpace.point).map_eq_zero_iff.1 ?_
    refine ((RealPhases.phasesEquiv_map (X := Z) (W := RealSpace.point)
      (collapseBase X.carrier ∅) (fun _ => rfl) w).symm).trans ?_
    rw [hw, map_sub]
    exact sub_eq_zero.2 ((AddMonoidHom.mem_ker.1 z.2).trans (AddMonoidHom.mem_ker.1 z'.2).symm)

end FurtherTheory.KPair

end
