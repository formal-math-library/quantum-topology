import Canon.Lemmas.FurtherTheory.KTheory.PairFlatten
import Canon.Lemmas.FreeFermion.RelativeBundlePhases

/-!
# The pair sequence of complex K-theory

For a closed subspace `Y` of a compact Hausdorff space `X` the sequence
`K(X, Y) → K(X) → K(Y)` is exact, and `K(X, ∅) → K(X)` is bijective.

## Main results

* `FurtherTheory.KPair.exists_collapse_bundle`: a bundle that is trivial on `Y` comes from `X/Y`.
* `FurtherTheory.KPair.relativeK_exact`: exactness.
* `FurtherTheory.KPair.relativeK_empty_bijective`: the pair `(X, ∅)`.
-/

noncomputable section

namespace FurtherTheory.KPair

open FreeFermion KTheory Matrix Bundle Topology
open Algebra (GrothendieckAddGroup)

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
  {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- The inclusion of a subspace. -/
def subspaceIncl (Y : Set X) : C(Y, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The trivial bundle with the coordinates `k`, as the range of the identity. -/
abbrev oneBundle (X : Type) [TopologicalSpace X] (k : Type) [Fintype k] [DecidableEq k] :
    ComplexVectorBundle X :=
  rangeBundle (fun _ : X => (1 : Matrix k k ℂ)) continuous_const fun _ => Matrix.one_mul 1

/-- Inverse continuous families of matrices between two fields give isomorphic bundles. -/
theorem mk_rangeBundle_eq {P : X → Matrix n n ℂ} {hc : Continuous P} {hP : ∀ x, P x * P x = P x}
    {Q : X → Matrix m m ℂ} {hc' : Continuous Q} {hQ : ∀ x, Q x * Q x = Q x}
    (a : X → Matrix m n ℂ) (b : X → Matrix n m ℂ) (ha : Continuous a) (hb : Continuous b)
    (hA : ∀ x, Q x * a x = a x) (hB : ∀ x, P x * b x = b x) (hl : ∀ x, b x * a x = P x)
    (hr : ∀ x, a x * b x = Q x) :
    Vect.mk (rangeBundle P hc hP) = Vect.mk (rangeBundle Q hc' hQ) := by
  have hd := (rangeBundle_isInducing (hc := hc) (hP := hP))
  have hd' := (rangeBundle_isInducing (hc := hc') (hP := hQ))
  refine Quotient.sound ⟨fun x => rangeEquiv (hA x) (hB x) (hl x) (hr x),
    hd'.continuous_iff.2 ?_, hd.continuous_iff.2 ?_⟩
  · exact (continuous_fst.comp hd.continuous).prodMk
      ((ha.comp (continuous_fst.comp hd.continuous)).matrix_mulVec
        (continuous_snd.comp hd.continuous))
  · exact (continuous_fst.comp hd'.continuous).prodMk
      ((hb.comp (continuous_fst.comp hd'.continuous)).matrix_mulVec
        (continuous_snd.comp hd'.continuous))

/-- Equal fields give isomorphic bundles. -/
theorem mk_rangeBundle_congr {P Q : X → Matrix n n ℂ} {hc : Continuous P}
    {hP : ∀ x, P x * P x = P x} {hc' : Continuous Q} {hQ : ∀ x, Q x * Q x = Q x}
    (h : ∀ x, P x = Q x) : Vect.mk (rangeBundle P hc hP) = Vect.mk (rangeBundle Q hc' hQ) := by
  obtain rfl : P = Q := funext h
  rfl

/-- A trivial bundle with two blocks of coordinates is a sum. -/
theorem mk_oneBundle_sum : Vect.mk (oneBundle X (n ⊕ m)) =
    Vect.mk (oneBundle X n) + Vect.mk (oneBundle X m) :=
  (mk_rangeBundle_congr (hc' := continuous_const)
    (hQ := fun _ => by simp) fun _ => fromBlocks_one.symm).trans
      (Quotient.sound ⟨fun x => rangeSumEquiv x, continuous_rangeSumEquiv.1,
        continuous_rangeSumEquiv.2⟩)

/-- Trivial bundles pull back to trivial ones. -/
theorem pullback_oneBundle (f : C(W, X)) :
    Vect.pullback f (Vect.mk (oneBundle X k)) = Vect.mk (oneBundle W k) :=
  Quotient.sound (ComplexPhases.pullback_rangeBundle f)

/-- The map of K-theory on the class of a bundle. -/
theorem complexKPullback_class (f : C(W, X)) (v : Vect X) :
    complexKPullback f (GrothendieckAddGroup.of v) =
      GrothendieckAddGroup.of (Vect.pullback f v) :=
  DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply
    (GrothendieckAddGroup.of.comp (Vect.pullback f))) v

/-- Pulling back twice is pulling back along the composite. -/
theorem complexKPullback_pullback {Z : Type} [TopologicalSpace Z] (g : C(X, Z)) (f : C(W, X))
    (u : ComplexKTheory Z) :
    complexKPullback f (complexKPullback g u) = complexKPullback (g.comp f) u := by
  induction complexKTheory_mem_closure u using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨ξ, rfl⟩ := hx
    simp only [complexKPullback_class]
    refine congrArg GrothendieckAddGroup.of (Quotient.sound ?_)
    have ιgf := (RealBundle.pullback_isInducing (g.comp f) ξ)
    have ιg := RealBundle.pullback_isInducing g ξ
    have ιf := RealBundle.pullback_isInducing f (ComplexVectorBundle.pullback g ξ)
    exact ⟨fun _ => LinearEquiv.refl ℂ _,
      ιgf.continuous_iff.2 ((continuous_fst.comp ιf.continuous).prodMk
        ((continuous_snd.comp ιg.continuous).comp (continuous_snd.comp ιf.continuous))),
      ιf.continuous_iff.2 ((continuous_fst.comp ιgf.continuous).prodMk (ιg.continuous_iff.2
        ((f.continuous.comp (continuous_fst.comp ιgf.continuous)).prodMk
          (continuous_snd.comp ιgf.continuous))))⟩
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | neg x _ hx => simp only [map_neg, hx]

/-- Over a compact Hausdorff space every bundle is a summand of a trivial one. -/
theorem exists_complement [CompactSpace X] [T2Space X] (ξ : ComplexVectorBundle X) :
    ∃ (η : ComplexVectorBundle X) (N : ℕ),
      Vect.mk ξ + Vect.mk η = Vect.mk (oneBundle X (Fin N)) := by
  obtain ⟨N, ⟨e⟩⟩ := exists_embedding ξ
  have hc : Continuous fun x => 1 - e.proj x := continuous_const.sub e.continuous_proj
  have hP : ∀ x, e.proj x * e.proj x = e.proj x := fun x => (e.isProjTo_proj x).idem
  have hQ : ∀ x, (1 - e.proj x) * (1 - e.proj x) = 1 - e.proj x := fun x => by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP]; simp
  refine ⟨rangeBundle _ hc hQ, N, ?_⟩
  have hξ : Vect.mk ξ = Vect.mk (rangeBundle e.proj e.continuous_proj hP) :=
    Quotient.sound ⟨fun x => e.rangeEquiv x, e.continuous_rangeEquiv.1, e.continuous_rangeEquiv.2⟩
  have hs : Continuous fun x => fromBlocks (e.proj x) 0 0 (1 - e.proj x) :=
    e.continuous_proj.matrix_fromBlocks continuous_const continuous_const hc
  have hsum : Vect.mk (rangeBundle _ hs fun x => by simp [fromBlocks_multiply, hP, hQ]) =
      Vect.mk (rangeBundle e.proj e.continuous_proj hP) + Vect.mk (rangeBundle _ hc hQ) :=
    Quotient.sound ⟨fun x => rangeSumEquiv x, continuous_rangeSumEquiv.1,
      continuous_rangeSumEquiv.2⟩
  rw [hξ, ← hsum]
  refine mk_rangeBundle_eq (fun x => fromCols (e.proj x) (1 - e.proj x))
    (fun x => fromRows (e.proj x) (1 - e.proj x)) ?_ ?_ (fun x => Matrix.one_mul _)
    (fun x => ?_) (fun x => ?_) fun x => ?_
  · exact continuous_pi fun i => continuous_pi fun j => by
      rcases j with j | j
      · exact (continuous_apply j).comp ((continuous_apply i).comp e.continuous_proj)
      · exact (continuous_apply j).comp ((continuous_apply i).comp hc)
  · exact continuous_pi fun j => continuous_pi fun i => by
      rcases j with j | j
      · exact (continuous_apply i).comp ((continuous_apply j).comp e.continuous_proj)
      · exact (continuous_apply i).comp ((continuous_apply j).comp hc)
  · rw [fromBlocks_mul_fromRows, hP, hQ]
    simp
  · rw [fromRows_mul_fromCols, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hP,
      hQ]
    simp
  · rw [fromCols_mul_fromRows, hP, hQ, add_sub_cancel]

/-- Bundles with the same class become isomorphic after adding a common bundle. -/
theorem exists_add_eq {a b : Vect X}
    (h : (GrothendieckAddGroup.of a : ComplexKTheory X) = GrothendieckAddGroup.of b) :
    ∃ c : Vect X, a + c = b + c := by
  obtain ⟨c, hc⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (Vect X))).eq_iff_exists.1 h
  exact ⟨c, by rw [add_comm a, add_comm b]; exact hc⟩

/-- Every class is that of a bundle less a trivial one. -/
theorem exists_sub_oneBundle [CompactSpace X] [T2Space X] (a : ComplexKTheory X) :
    ∃ (ξ : ComplexVectorBundle X) (N : ℕ), a = GrothendieckAddGroup.of (Vect.mk ξ) -
      GrothendieckAddGroup.of (Vect.mk (oneBundle X (Fin N))) := by
  have hmem := complexKTheory_mem_closure a
  have key : ∃ v w : Vect X, a = GrothendieckAddGroup.of v - GrothendieckAddGroup.of w := by
    induction hmem using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨ξ, rfl⟩ := hx; exact ⟨Vect.mk ξ, 0, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨v, w, rfl⟩ := hx
      obtain ⟨v', w', rfl⟩ := hy
      exact ⟨v + v', w + w', by rw [map_add, map_add]; abel⟩
    | neg x _ hx =>
      obtain ⟨v, w, rfl⟩ := hx
      exact ⟨w, v, neg_sub _ _⟩
  obtain ⟨v, w, rfl⟩ := key
  induction v, w using Quotient.inductionOn₂ with
  | _ α β =>
    obtain ⟨η, N, hN⟩ := exists_complement β
    refine ⟨α.whitneySum η, N, ?_⟩
    rw [← hN, show Vect.mk (α.whitneySum η) = Vect.mk α + Vect.mk η from rfl, map_add, map_add]
    exact (add_sub_add_right_eq_sub _ _ _).symm

/-- A cut-off that is one on a closed set and supported in a given neighbourhood. -/
theorem exists_cutoff [CompactSpace X] [T2Space X] {Y U : Set X} (hY : IsClosed Y) (hU : IsOpen U)
    (hYU : Y ⊆ U) : ∃ ρ : C(X, ℝ), Set.EqOn ρ 1 Y ∧ tsupport ρ ⊆ U := by
  obtain ⟨V, hV, hYV, hVU⟩ := normal_exists_closure_subset hY hU hYU
  obtain ⟨ρ, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hY
    (Set.disjoint_left.2 fun x hx hxY => hx (hYV hxY))
  exact ⟨ρ, h1, (closure_mono fun x hx => not_not.1 fun h => Function.mem_support.1 hx
    (h0 h)).trans hVU⟩

/-- A bundle that is trivial over a closed subspace is pulled back from the collapsed space. -/
theorem exists_collapse_bundle [CompactSpace X] [T2Space X] {Y : Set X} (hY : IsClosed Y)
    (ξ : ComplexVectorBundle X)
    (h : Vect.pullback (subspaceIncl Y) (Vect.mk ξ) = Vect.mk (oneBundle Y k)) :
    ∃ η : ComplexVectorBundle (Collapse X Y),
      Vect.pullback (collapseIncl Y) (Vect.mk η) = Vect.mk ξ ∧
      Vect.pullback (collapseBase X Y) (Vect.mk η) = Vect.mk (oneBundle PUnit.{1} k) := by
  obtain ⟨N, ⟨e⟩⟩ := exists_embedding ξ
  obtain ⟨g, -, hg⟩ := Quotient.exact h
  have hone : ∀ c : k → ℂ, c ∈ LinearMap.range (1 : Matrix k k ℂ).mulVecLin := fun c => ⟨c, by simp⟩
  let L : ∀ y : Y, (k → ℂ) →ₗ[ℂ] (Fin N → ℂ) := fun y =>
    (e.map y.1).comp ((g y).symm.toLinearMap.comp (LinearMap.codRestrict _ LinearMap.id hone))
  have hLinj : ∀ y c, L y c = 0 → c = 0 := fun y c hc => by
    have := (g y).symm.injective ((e.inj y.1 (hc.trans (map_zero _).symm)).trans
      (map_zero (g y).symm).symm)
    exact congrArg Subtype.val this
  have hLc : ∀ c, Continuous fun y => L y c := fun c => by
    have hs : Continuous fun y : Y => (⟨y, ⟨c, hone c⟩⟩ : TotalSpace ℂ (oneBundle Y k).E) :=
      rangeBundle_isInducing.continuous_iff.2 (continuous_id.prodMk continuous_const)
    exact e.continuous.comp (continuous_snd.comp
      ((RealBundle.pullback_isInducing (subspaceIncl Y) ξ).continuous.comp (hg.comp hs)))
  let S₀ : C(Y, Fin N → k → ℂ) := ⟨fun y i j => L y (Pi.single j 1) i,
    continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp (hLc _)⟩
  obtain ⟨S, hS⟩ := ContinuousMap.exists_restrict_eq hY S₀
  have hSY : ∀ y : Y, (Matrix.of (S y.1) : Matrix (Fin N) k ℂ) = LinearMap.toMatrix' (L y) :=
    fun y => by
      ext i j
      rw [LinearMap.toMatrix'_apply]
      exact congrFun (congrFun (DFunLike.congr_fun hS y) i) j
  have hSc : ∀ (y : Y) c, (Matrix.of (S y.1) : Matrix (Fin N) k ℂ) *ᵥ c = L y c := fun y c => by
    rw [hSY, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have hYU : Y ⊆ frameSet e fun x => Matrix.of (S x) := fun x hx => by
    refine mem_frameSet e (Matrix.ext_iff_mulVec.2 fun c => ?_)
      (fun c hc => hLinj ⟨x, hx⟩ c ((hSc ⟨x, hx⟩ c).symm.trans hc)) ?_
    · rw [← mulVec_mulVec, hSc ⟨x, hx⟩ c]
      exact ((e.isProjTo_proj x).fixed _).2 ⟨_, rfl⟩
    · refine ((g ⟨x, hx⟩).finrank_eq).trans ?_
      refine (LinearEquiv.ofTop _ ?_).finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℂ)
      exact eq_top_iff.2 fun c _ => hone c
  have hScont : Continuous fun x => (Matrix.of (S x) : Matrix (Fin N) k ℂ) := S.continuous
  obtain ⟨ρ, hρ, hsupp⟩ := exists_cutoff hY (isOpen_frameSet e hScont) hYU
  let D : Flattening e k := ⟨fun x => Matrix.of (S x), hScont, ρ, hsupp⟩
  set f := D.embedding with hf
  have hP : ∀ x ∈ Y, f.proj x = fromBlocks 1 0 0 0 := fun x hx => D.proj_embedding (hρ hx)
  have hQi : ∀ z, collapseLift f.proj (fromBlocks 1 0 0 0) hP z *
      collapseLift f.proj (fromBlocks 1 0 0 0) hP z =
      collapseLift f.proj (fromBlocks 1 0 0 0) hP z :=
    collapse_cases (fun x => (f.isProjTo_proj x).idem)
      (show fromBlocks 1 0 0 0 * fromBlocks (1 : Matrix k k ℂ) 0 0 (0 : Matrix (Fin N) (Fin N) ℂ) =
        fromBlocks 1 0 0 0 by simp [fromBlocks_multiply])
  refine ⟨rangeBundle _ (continuous_collapseLift _ hP f.continuous_proj) hQi, ?_, ?_⟩
  · refine (Quotient.sound (ComplexPhases.pullback_rangeBundle (collapseIncl Y))).trans ?_
    exact (Quotient.sound ⟨fun x => f.rangeEquiv x, f.continuous_rangeEquiv.1,
      f.continuous_rangeEquiv.2⟩ : Vect.mk ξ = _).symm
  · refine (Quotient.sound (ComplexPhases.pullback_rangeBundle (collapseBase X Y))).trans ?_
    refine mk_rangeBundle_eq (fun _ => fromCols (1 : Matrix k k ℂ) (0 : Matrix k (Fin N) ℂ))
      (fun _ => fromRows (1 : Matrix k k ℂ) (0 : Matrix (Fin N) k ℂ)) continuous_const
      continuous_const (fun _ => Matrix.one_mul _) (fun _ => ?_) (fun _ => ?_) fun _ => ?_
    · rw [show ∀ w, collapseBase X Y w = collapsePoint Y from fun _ => rfl, collapseLift_point,
        fromBlocks_mul_fromRows]
      simp
    · rw [show ∀ w, collapseBase X Y w = collapsePoint Y from fun _ => rfl, collapseLift_point,
        fromRows_mul_fromCols]
      simp
    · rw [fromCols_mul_fromRows]; simp

/-- **Exactness of the sequence of a pair**: a class on a compact Hausdorff space restricts to
zero on a closed subspace exactly when it comes from the relative group. -/
theorem relativeK_exact [CompactSpace X] [T2Space X] {Y : Set X} (hY : IsClosed Y)
    (a : ComplexKTheory X) :
    complexKPullback (subspaceIncl Y) a = 0 ↔
      ∃ z : relativeK X Y, complexKPullback (collapseIncl Y) z.1 = a := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  constructor
  · intro h
    obtain ⟨ξ, N, rfl⟩ := exists_sub_oneBundle a
    rw [map_sub, sub_eq_zero, complexKPullback_class, complexKPullback_class,
      pullback_oneBundle] at h
    obtain ⟨c, hc⟩ := exists_add_eq h
    induction c using Quotient.inductionOn with
    | _ γ =>
      obtain ⟨γ', M, hγ⟩ := exists_complement γ
      have hst : Vect.pullback (subspaceIncl Y) (Vect.mk (ξ.whitneySum (oneBundle X (Fin M)))) =
          Vect.mk (oneBundle Y (Fin N ⊕ Fin M)) := by
        rw [show Vect.mk (ξ.whitneySum (oneBundle X (Fin M))) =
          Vect.mk ξ + Vect.mk (oneBundle X (Fin M)) from rfl, map_add, pullback_oneBundle,
          mk_oneBundle_sum, ← hγ, ← add_assoc, ← add_assoc]
        exact congrArg (· + Vect.mk γ') hc
      obtain ⟨η, hη, hη₀⟩ := exists_collapse_bundle hY _ hst
      refine ⟨⟨GrothendieckAddGroup.of (Vect.mk η) -
        GrothendieckAddGroup.of (Vect.mk (oneBundle (Collapse X Y) (Fin N ⊕ Fin M))), ?_⟩, ?_⟩
      · refine AddMonoidHom.mem_ker.2 ?_
        rw [map_sub, complexKPullback_class, complexKPullback_class, hη₀, pullback_oneBundle,
          sub_self]
      · rw [map_sub, complexKPullback_class, complexKPullback_class, hη, pullback_oneBundle,
          mk_oneBundle_sum, show Vect.mk (ξ.whitneySum (oneBundle X (Fin M))) =
            Vect.mk ξ + Vect.mk (oneBundle X (Fin M)) from rfl, map_add, map_add]
        exact add_sub_add_right_eq_sub _ _ _
  · rintro ⟨z, rfl⟩
    have e : (collapseIncl Y).comp (subspaceIncl Y) =
        (collapseBase X Y).comp (ContinuousMap.const Y PUnit.unit) :=
      ContinuousMap.ext fun y => collapseIncl_of_mem y.2
    rw [complexKPullback_pullback, e, ← complexKPullback_pullback, AddMonoidHom.mem_ker.1 z.2,
      map_zero]

/-- The K-group of the empty space is zero. -/
theorem complexK_eq_zero [IsEmpty W] (a : ComplexKTheory W) : a = 0 := by
  induction complexKTheory_mem_closure a using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨ξ, rfl⟩ := hx
    have : IsEmpty (TotalSpace ℂ ξ.E) := ⟨fun p => isEmptyElim p.proj⟩
    have : IsEmpty (TotalSpace ℂ (ComplexVectorBundle.trivial 0 : ComplexVectorBundle W).E) :=
      ⟨fun p => isEmptyElim p.proj⟩
    have h : Vect.mk ξ = 0 :=
      Quotient.sound ⟨fun x => isEmptyElim x, continuous_of_const fun p => isEmptyElim p,
        continuous_of_const fun p => isEmptyElim p⟩
    show GrothendieckAddGroup.of (Vect.mk ξ) = 0
    rw [h, map_zero]
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | neg x _ hx => rw [hx, neg_zero]

/-- **The pair with empty subspace gives back K-theory**: for a compact Hausdorff space pulling
back along `X → X/∅` identifies `K(X, ∅)` with `K(X)`. -/
theorem relativeK_empty_bijective [CompactSpace X] [T2Space X] :
    Function.Bijective fun z : relativeK X ∅ => complexKPullback (collapseIncl ∅) z.1 := by
  have : T2Space (Collapse X ∅) := t2Space_collapse isClosed_empty
  refine ⟨fun z z' h => sub_eq_zero.1 (Subtype.ext ?_),
    fun a => (relativeK_exact isClosed_empty a).1 (complexK_eq_zero _)⟩
  rw [AddSubgroup.coe_sub, ZeroMemClass.coe_zero,
    ← (ComplexPhases.phasesEquiv _).symm.map_eq_zero_iff]
  set w := (ComplexPhases.phasesEquiv (Collapse X ∅)).symm (z.1 - z'.1) with hw
  have hz : ComplexPhases.phasesEquiv (Collapse X ∅) w = z.1 - z'.1 :=
    AddEquiv.apply_symm_apply _ _
  have hb : ∀ i, ComplexPhases.act (Collapse X ∅) i (collapsePoint ∅) = collapsePoint ∅ :=
    fun i => i.elim
  refine phases_eq_zero_of_restrict (τ := ComplexPhases.act X) (fun i => i.elim) hb w ?_ ?_
  · refine (ComplexPhases.phasesEquiv X).map_eq_zero_iff.1 ?_
    refine ((ComplexPhases.phasesEquiv_map (collapseIncl ∅) w).symm).trans ?_
    rw [hz, map_sub]
    exact sub_eq_zero.2 h
  · refine (map_eq_zero_congr (momAct_point noSymm).symm _ _
      (ComplexPhases.isMap_act (collapseBase X ∅)) w).2 ?_
    refine (ComplexPhases.phasesEquiv PUnit.{1}).map_eq_zero_iff.1 ?_
    rw [← ComplexPhases.phasesEquiv_map, hz, map_sub, AddMonoidHom.mem_ker.1 z.2,
      AddMonoidHom.mem_ker.1 z'.2, sub_zero]

end FurtherTheory.KPair

end
