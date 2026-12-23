/-
The fundamental group of the torus without a slit.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.Gluing
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.Grid
import Canon.Lemmas.FundamentalGroup.PuncturedTorusBasis

/-!
# The torus without a slit

The fundamental group of the torus without a closed part of the diagonal that contains `(-1, -1)` is
free on the two loops through `(i, i)` along the factors.
-/

open Set Topology unitInterval FundamentalGroup MulOpposite

noncomputable section

namespace FurtherTheory.LagrangianFloer.TorusSum

/-- A simply connected set is simply connected in any subspace that contains it. -/
theorem isSimplyConnected_preimage_val {X : Type*} [TopologicalSpace X] {S T : Set X} (hST : S ⊆ T)
    (hS : IsSimplyConnected S) : IsSimplyConnected (Subtype.val ⁻¹' S : Set T) := by
  rw [← (Topology.IsEmbedding.subtypeVal (p := (· ∈ T))).isSimplyConnected_image,
    Subtype.image_preimage_coe, inter_eq_right.2 hST]
  exact hS

/-- A multiplicative function on paths is computed on the middle piece of a path when it is trivial on
the rest. -/
theorem value_eq_subpath {T H : Type*} [TopologicalSpace T] [Group H] {Ψ : ∀ a b : T, Path a b → H}
    (h₁ : ∀ {a b c : T} (p : Path a b) (q : Path b c), Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (h₂ : ∀ {a b : T} (p q : Path a b), p.Homotopic q → Ψ _ _ p = Ψ _ _ q) {Y₀ : Set T}
    (hY : ∀ {a b : T} (p : Path a b), (∀ t, p t ∈ Y₀) → Ψ _ _ p = 1) {a b : T} (p : Path a b)
    {u v : I} (h0 : ∀ t ≤ u, p t ∈ Y₀) (h1 : ∀ t, v ≤ t → p t ∈ Y₀) :
    Ψ _ _ p = Ψ _ _ (p.subpath u v) := by
  have key : ∀ r s t, Ψ _ _ (p.subpath r t) = Ψ _ _ (p.subpath r s) * Ψ _ _ (p.subpath s t) :=
    fun r s t => (h₂ _ _ ⟨Path.Homotopy.subpathTransSubpath p r s t⟩).symm.trans (h₁ _ _)
  have e : Ψ _ _ p = Ψ _ _ (p.subpath 0 1) := by
    rw [Path.subpath_zero_one]
    exact VanKampen.congr_of_forall_eq Ψ _ _ fun t => rfl
  rw [e, key 0 u 1, key u v 1, hY (p.subpath 0 u), hY (p.subpath v 1), one_mul, mul_one]
  · exact VanKampen.subpath_mem_of_le p le_one' fun t ht => h1 t ht.1
  · exact VanKampen.subpath_mem_of_le p nonneg' fun t ht => h0 t ht.2

/-- The circle along the first factor through `(i, i)`, in a part of the torus. -/
def rowIn {S : Set (Circle × Circle)} (h : ∀ x, (x, corner) ∈ S) : C(Circle, S) where
  toFun x := ⟨(x, corner), h x⟩
  continuous_toFun := by fun_prop

/-- The circle along the second factor through `(i, i)`, in a part of the torus. -/
def columnIn {S : Set (Circle × Circle)} (h : ∀ y, (corner, y) ∈ S) : C(Circle, S) where
  toFun y := ⟨(corner, y), h y⟩
  continuous_toFun := by fun_prop

/-- The loop along the first factor through `(i, i)`, in a part of the torus. -/
def rowLoopIn {S : Set (Circle × Circle)} (h : ∀ x, (x, corner) ∈ S) :
    Path (⟨(corner, corner), h corner⟩ : S) ⟨(corner, corner), h corner⟩ :=
  fullCircle.map (f := rowIn h) (map_continuous _)

/-- The loop along the second factor through `(i, i)`, in a part of the torus. -/
def columnLoopIn {S : Set (Circle × Circle)} (h : ∀ y, (corner, y) ∈ S) :
    Path (⟨(corner, corner), h corner⟩ : S) ⟨(corner, corner), h corner⟩ :=
  fullCircle.map (f := columnIn h) (map_continuous _)

theorem re_corner : (corner : ℂ).re = 0 := by rw [coe_corner, Complex.I_re]

/-- Where the left half of the circle runs. -/
theorem leftHalf_facts (t : I) :
    (leftHalf t = -1 ↔ (t : ℝ) = 1 / 2) ∧
      ((1 / 4 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3 / 4) → (leftHalf t : ℂ).re < 0) ∧
      ((t : ℝ) = 1 / 4 → 0 < (leftHalf t : ℂ).im) ∧ ((t : ℝ) = 3 / 4 → (leftHalf t : ℂ).im < 0) := by
  have hval : leftHalf t = -Circle.exp (2 * Real.arctan (2 * t - 1)) := rfl
  have h1 : Real.arctan (1 / 2) < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono (by norm_num)
  have h2 : 0 < Real.arctan (1 / 2) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (by norm_num)
  have h3 : 0 < Real.sin (2 * Real.arctan (1 / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hval, neg_inj]
    constructor <;> intro h
    · have := isOpenEmbedding_exp_arctan.injective (h.trans (by simp : 1 = Circle.exp (2 * Real.arctan 0)))
      linarith
    · rw [h]
      norm_num
  · have h4 := Real.arctan_strictMono.monotone (show (2 : ℝ) * t - 1 ≤ 1 / 2 by linarith)
    have h5 := Real.arctan_strictMono.monotone (show -(1 / 2) ≤ (2 : ℝ) * t - 1 by linarith)
    rw [Real.arctan_neg] at h5
    rw [hval, Circle.coe_neg, Complex.neg_re, Circle.re_exp, neg_neg_iff_pos]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  · rw [hval, h, Circle.coe_neg, Complex.neg_im, Circle.im_exp,
      show (2 : ℝ) * (1 / 4) - 1 = -(1 / 2) by norm_num, Real.arctan_neg, mul_neg, Real.sin_neg, neg_neg]
    exact h3
  · rw [hval, h, Circle.coe_neg, Complex.neg_im, Circle.im_exp,
      show (2 : ℝ) * (3 / 4) - 1 = 1 / 2 by norm_num, neg_neg_iff_pos]
    exact h3

open Surface.puncturedTorus in
/-- A sheet does not meet the diagonal. -/
theorem re_ne_of_neg_mem_sheet {i : Fin 2} {p : Circle × Circle} (h : -p ∈ sheet i) :
    (p.1 : ℂ).re ≠ (p.2 : ℂ).re := by
  fin_cases i
  · have h' : ((-p).2 : ℂ).re < ((-p).1 : ℂ).re := h
    simp only [Prod.snd_neg, Prod.fst_neg, Circle.coe_neg, Complex.neg_re, neg_lt_neg_iff] at h'
    exact h'.ne
  · have h' : ((-p).1 : ℂ).re < ((-p).2 : ℂ).re := h
    simp only [Prod.snd_neg, Prod.fst_neg, Circle.coe_neg, Complex.neg_re, neg_lt_neg_iff] at h'
    exact h'.ne'

open Surface.puncturedTorus in
/-- **The fundamental group of the torus without a part of the diagonal** is free on the two loops
along the factors, when the part contains `(-1, -1)` and cuts the square of the other points into a
simply connected set. -/
theorem exists_mulEquiv_compl {Z : Set (Circle × Circle)} (hZ1 : -1 ∈ Z)
    (hZd : ∀ p ∈ Z, (p.1 : ℂ).re = (p.2 : ℂ).re)
    (hsc : IsSimplyConnected ({p : Circle × Circle | p.1 ≠ -1 ∧ p.2 ≠ -1} \ Z))
    (hr : ∀ x, (x, corner) ∈ Zᶜ) (hc : ∀ y, (corner, y) ∈ Zᶜ) :
    ∃ ψ : FundamentalGroup ↥Zᶜ ⟨(corner, corner), hr corner⟩ ≃* FreeGroup (Fin 2),
      ψ (fromPath (.mk (rowLoopIn hr))) = .of 0 ∧ ψ (fromPath (.mk (columnLoopIn hc))) = .of 1 := by
  let n : Circle × Circle ≃ₜ Circle × Circle := Homeomorph.neg _
  have hsheet : ∀ i, n ⁻¹' sheet i ⊆ Zᶜ := fun i p hp h => re_ne_of_neg_mem_sheet hp (hZd p h)
  have hneg : ∀ i, negSide i ⊆ sheet i := fun i p hp =>
    ((sheet_facts i).2.2.2.symm.subset (Or.inl hp)).1
  have hpos : ∀ i, posSide i ⊆ sheet i := fun i p hp =>
    ((sheet_facts i).2.2.2.symm.subset (Or.inr hp)).1
  have hsq : n ⁻¹' square = {p | p.1 ≠ -1 ∧ p.2 ≠ -1} := by
    ext p
    show -p.1 ≠ 1 ∧ -p.2 ≠ 1 ↔ _
    rw [Ne, neg_eq_iff_eq_neg, Ne, neg_eq_iff_eq_neg]
    rfl
  have hv : Continuous (Subtype.val : ↥Zᶜ → Circle × Circle) := continuous_subtype_val
  have hdisj : ∀ i j, i ≠ j → Disjoint (sheet i) (sheet j) := fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    all_goals exact Set.disjoint_left.2 fun p hp hq => lt_asymm (α := ℝ) hp hq
  have hY : IsSimplyConnected (Subtype.val ⁻¹' (n ⁻¹' square) : Set ↥Zᶜ) := by
    rw [hsq, ← (Topology.IsEmbedding.subtypeVal (p := (· ∈ Zᶜ))).isSimplyConnected_image,
      Subtype.image_preimage_coe, inter_comm]
    exact hsc
  obtain ⟨ψ, Ψ, h1, h2, h3, h4, h5, -⟩ := exists_mulEquiv_cocycle_of_sheets_univ
    (T := ↥Zᶜ) (Y₀ := Subtype.val ⁻¹' (n ⁻¹' square)) (O := fun i => Subtype.val ⁻¹' (n ⁻¹' sheet i))
    (Sm := fun i => Subtype.val ⁻¹' (n ⁻¹' negSide i))
    (Sp := fun i => Subtype.val ⁻¹' (n ⁻¹' posSide i))
    ((((isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const)).preimage n.continuous).preimage hv)
    (fun i => ((sheet_facts i).1.1.preimage n.continuous).preimage hv)
    (eq_univ_of_forall fun p => by
      rcases mem_square_or_sheet (p := n p) (fun h => p.2 (neg_eq_iff_eq_neg.1 h ▸ hZ1)) with h | ⟨i, h⟩
      exacts [Or.inl h, Or.inr (mem_iUnion.2 ⟨i, h⟩)])
    hY
    (fun i => isSimplyConnected_preimage_val (hsheet i)
      (n.isSimplyConnected_preimage.2 (sheet_facts i).2.1.1))
    (fun i j hij => ((hdisj i j hij).preimage _).preimage _)
    (fun i => ((sheet_facts i).1.2.1.preimage n.continuous).preimage hv)
    (fun i => ((sheet_facts i).1.2.2.preimage n.continuous).preimage hv)
    (fun i => by rw [← preimage_inter, ← preimage_inter, (sheet_facts i).2.2.2]; rfl)
    (fun i => Disjoint.preimage _ (Disjoint.preimage _ (by
      fin_cases i <;> exact Set.disjoint_left.2 fun p hp hq => lt_asymm (α := ℝ) hp.2 hq.2)))
    (fun i => (isSimplyConnected_preimage_val ((preimage_mono (hneg i)).trans (hsheet i))
      (n.isSimplyConnected_preimage.2 (sheet_facts i).2.1.2.1)).isPathConnected)
    (fun i => (isSimplyConnected_preimage_val ((preimage_mono (hpos i)).trans (hsheet i))
      (n.isSimplyConnected_preimage.2 (sheet_facts i).2.1.2.2)).isPathConnected)
    (y₀ := ⟨(corner, corner), hr corner⟩) ⟨neg_corner_ne.1, neg_corner_ne.1⟩
  have hval : ∀ (i : Fin 2) (f : C(Circle, ↥Zᶜ)), (∀ x, x ≠ -1 → (f x).1 ∈ n ⁻¹' square) →
      (∀ x : Circle, (x : ℂ).re < 0 → (f x).1 ∈ n ⁻¹' sheet i) →
      (∀ x : Circle, (x : ℂ).re < 0 → 0 < (x : ℂ).im → (f x).1 ∈ n ⁻¹' negSide i) →
      (∀ x : Circle, (x : ℂ).re < 0 → (x : ℂ).im < 0 → (f x).1 ∈ n ⁻¹' posSide i) →
      Ψ _ _ (fullCircle.map f.continuous) = op (.of i) := by
    intro i f hf1 hf2 hf3 hf4
    let u : I := ⟨1 / 4, by norm_num, by norm_num⟩
    let v : I := ⟨3 / 4, by norm_num, by norm_num⟩
    have hu := leftHalf_facts u
    have hv := leftHalf_facts v
    have huniq : ∀ i j (x : ↥Zᶜ), -x.1 ∈ sheet i → -x.1 ∈ sheet j → i = j := fun i j x hi hj => by
      by_contra hij
      exact (hdisj i j hij).le_bot ⟨hi, hj⟩
    have e1 : sideValue (fun i => (Subtype.val ⁻¹' (n ⁻¹' posSide i) : Set ↥Zᶜ)) (f (leftHalf v)) =
        .of i := sideValue_of_mem (fun j k x hj hk => huniq j k x (hpos j hj) (hpos k hk))
          (hf4 _ (hv.2.1 ⟨by norm_num [v], le_rfl⟩) (hv.2.2.2 rfl))
    have hm := hf3 _ (hu.2.1 ⟨le_rfl, by norm_num [u]⟩) (hu.2.2.1 rfl)
    have e2 : sideValue (fun i => (Subtype.val ⁻¹' (n ⁻¹' posSide i) : Set ↥Zᶜ)) (f (leftHalf u)) =
        1 := sideValue_of_forall_notMem fun j hj => by
      obtain rfl := huniq i j _ (hneg i hm) (hpos j hj)
      fin_cases i <;> exact lt_asymm (α := ℝ) hm.2 hj.2
    rw [fullCircle, Path.map_trans, h1, h3 (rightHalf.symm.map f.continuous) fun t =>
      hf1 _ (rightHalf_ne _), mul_one, value_eq_subpath h1 h2 h3 _ (u := u) (v := v), h4 i]
    · show op (sideValue _ (f (leftHalf v)) * (sideValue _ (f (leftHalf u)))⁻¹) = _
      rw [e1, e2, inv_one, mul_one]
    · exact VanKampen.subpath_mem_of_le _ (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num) fun t ht =>
        hf2 _ ((leftHalf_facts t).2.1 ⟨ht.1, ht.2⟩)
    · intro t ht
      refine hf1 _ fun h => ?_
      have h' : (t : ℝ) ≤ 1 / 4 := ht
      rw [(leftHalf_facts t).1.1 h] at h'
      norm_num at h'
    · intro t ht
      refine hf1 _ fun h => ?_
      have h' : 3 / 4 ≤ (t : ℝ) := ht
      rw [(leftHalf_facts t).1.1 h] at h'
      norm_num at h'
  have hre : ∀ x : Circle, (x : ℂ).re < 0 → ((-corner : Circle) : ℂ).re < ((-x : Circle) : ℂ).re := by
    intro x hx
    simpa [coe_corner] using hx
  have him : ∀ x : Circle, ((-x : Circle) : ℂ).im = -(x : ℂ).im := fun x => by simp
  refine ⟨ψ, (h5 _).trans (congrArg unop (hval 0 (rowIn hr) ?_ ?_ ?_ ?_)),
    (h5 _).trans (congrArg unop (hval 1 (columnIn hc) ?_ ?_ ?_ ?_))⟩
  · exact fun x hx => ⟨fun h => hx (neg_eq_iff_eq_neg.1 h), neg_corner_ne.1⟩
  · exact hre
  · exact fun x hx hx' => ⟨hre x hx, (him x).trans_lt (neg_lt_zero.2 hx')⟩
  · exact fun x hx hx' => ⟨hre x hx, (neg_pos.2 hx').trans_eq (him x).symm⟩
  · exact fun x hx => ⟨neg_corner_ne.1, fun h => hx (neg_eq_iff_eq_neg.1 h)⟩
  · exact hre
  · exact fun x hx hx' => ⟨hre x hx, (him x).trans_lt (neg_lt_zero.2 hx')⟩
  · exact fun x hx hx' => ⟨hre x hx, (neg_pos.2 hx').trans_eq (him x).symm⟩

open Surface.puncturedTorus in
theorem isPathConnected_compl {Z : Set (Circle × Circle)} (hZ1 : -1 ∈ Z)
    (hZd : ∀ p ∈ Z, (p.1 : ℂ).re = (p.2 : ℂ).re)
    (hsc : IsSimplyConnected ({p : Circle × Circle | p.1 ≠ -1 ∧ p.2 ≠ -1} \ Z)) :
    IsPathConnected Zᶜ := by
  let n : Circle × Circle ≃ₜ Circle × Circle := Homeomorph.neg _
  have hsheet : ∀ i, n ⁻¹' sheet i ⊆ Zᶜ := fun i p hp h => re_ne_of_neg_mem_sheet hp (hZd p h)
  obtain ⟨o, ho⟩ := hsc.nonempty
  refine ⟨o, ho.2, fun {p} hp => ?_⟩
  have hsub : {p : Circle × Circle | p.1 ≠ -1 ∧ p.2 ≠ -1} \ Z ⊆ Zᶜ := fun p hp => hp.2
  have hsq : ∀ q, n q ∈ square → q ∉ Z → JoinedIn Zᶜ o q := fun q hq hqZ =>
    (hsc.isPathConnected.joinedIn o ho q ⟨⟨fun h => hq.1 (neg_eq_iff_eq_neg.2 h),
      fun h => hq.2 (neg_eq_iff_eq_neg.2 h)⟩, hqZ⟩).mono hsub
  rcases mem_square_or_sheet (p := n p) (fun h => hp (neg_eq_iff_eq_neg.1 h ▸ hZ1)) with h | ⟨i, h⟩
  · exact hsq p h hp
  · obtain ⟨q, hq⟩ := (sheet_facts i).2.1.2.1.isPathConnected.nonempty
    have hq' := (sheet_facts i).2.2.2.symm.subset (Or.inl hq)
    have hnq : n (n.symm q) = q := n.apply_symm_apply q
    have h1 : n.symm q ∈ n ⁻¹' sheet i := show n (n.symm q) ∈ sheet i from hnq.symm ▸ hq'.1
    exact (hsq (n.symm q) (hnq.symm ▸ hq'.2) (hsheet i h1)).trans
      (((n.isSimplyConnected_preimage.2 (sheet_facts i).2.1.1).isPathConnected.joinedIn _ h1 p h).mono
        (hsheet i))

/-! ### The slit -/

theorem range_exp_arctan : range (fun x : ℝ => Circle.exp (2 * Real.arctan x)) = {x | x ≠ -1} := by
  ext x
  constructor
  · rintro ⟨x, rfl⟩ h
    exact torusBall_ne (⟨x, x⟩, 0) (Prod.ext h h)
  · intro hx
    refine ⟨Real.tan (Complex.arg x / 2), ?_⟩
    have h1 := Complex.neg_pi_lt_arg (x : ℂ)
    have h2 : Complex.arg x < Real.pi := (Complex.arg_le_pi _).lt_of_ne fun h => hx ?_
    · show Circle.exp (2 * Real.arctan (Real.tan (Complex.arg x / 2))) = x
      rw [Real.arctan_tan (by linarith) (by linarith), mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]
    · rw [← Circle.exp_arg x, h]
      exact Circle.ext (by simp)

/-- The points of the torus with no coordinate `-1`, with coordinates in the plane. -/
def squareChart (z : ℂ) : Circle × Circle := (torusBall (z, 0)).1

theorem isOpenEmbedding_squareChart : IsOpenEmbedding squareChart :=
  (isOpenEmbedding_exp_arctan.prodMap isOpenEmbedding_exp_arctan).comp
    Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding

theorem mem_range_squareChart (p : Circle × Circle) :
    p ∈ range squareChart ↔ p.1 ≠ -1 ∧ p.2 ≠ -1 := by
  have h1 := Set.ext_iff.1 range_exp_arctan p.1
  have h2 := Set.ext_iff.1 range_exp_arctan p.2
  rw [mem_ofPred_eq] at h1 h2
  rw [← h1, ← h2]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨z.re, rfl⟩, ⟨z.im, rfl⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨⟨x, y⟩, Prod.ext hx hy⟩

/-- The part of the diagonal from `(1, 1)` to `(-1, -1)` through `(-i, -i)`. -/
def slit : Set (Circle × Circle) := {p | p.1 = p.2 ∧ (p.1 : ℂ).im ≤ 0}

theorem isClosed_slit : IsClosed slit :=
  (isClosed_eq continuous_fst continuous_snd).inter
    (isClosed_le (f := fun p : Circle × Circle => (p.1 : ℂ).im) (by fun_prop) continuous_const)

/-- The slit in the coordinates of the plane is a ray. -/
theorem squareChart_mem_slit (z : ℂ) : squareChart z ∈ slit ↔ z.re = z.im ∧ z.re ≤ 0 := by
  have h : squareChart z = (Circle.exp (2 * Real.arctan z.re), Circle.exp (2 * Real.arctan z.im)) := rfl
  rw [slit, mem_ofPred_eq, h, isOpenEmbedding_exp_arctan.injective.eq_iff]
  refine and_congr_right fun _ => ?_
  show (Circle.exp (2 * Real.arctan z.re) : ℂ).im ≤ 0 ↔ _
  have h1 := Real.neg_pi_div_two_lt_arctan z.re
  have h2 := Real.arctan_lt_pi_div_two z.re
  rw [Circle.im_exp]
  constructor
  · intro h
    by_contra h'
    have h3 := Real.arctan_strictMono (not_le.1 h')
    rw [Real.arctan_zero] at h3
    exact h.not_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · intro h
    have h3 := Real.arctan_strictMono.monotone h
    rw [Real.arctan_zero] at h3
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

/-- The plane without a closed ray is star-shaped. -/
theorem starConvex_ray_compl :
    StarConvex ℝ (⟨1, 1⟩ : ℂ) {z : ℂ | ¬(z.re = z.im ∧ z.re ≤ 0)} := by
  rintro z hz a c ha hc hac ⟨h1, h2⟩
  have e1 : (a • (⟨1, 1⟩ : ℂ) + c • z).re = a + c * z.re := by simp
  have e2 : (a • (⟨1, 1⟩ : ℂ) + c • z).im = a + c * z.im := by simp
  rw [e1, e2] at h1
  rw [e1] at h2
  rcases hc.eq_or_lt with rfl | hc
  · linarith
  · have h3 : z.re = z.im := mul_left_cancel₀ hc.ne' (by linarith)
    have h4 : 0 < z.re := not_le.1 fun h => hz ⟨h3, h⟩
    linarith [mul_pos hc h4]

theorem isSimplyConnected_of_starConvex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {x : E} {s : Set E} (h : StarConvex ℝ x s) (hx : x ∈ s) :
    IsSimplyConnected s :=
  have := h.contractibleSpace ⟨x, hx⟩
  SimplyConnectedSpace.ofContractible s

theorem isSimplyConnected_square_diff_slit :
    IsSimplyConnected ({p : Circle × Circle | p.1 ≠ -1 ∧ p.2 ≠ -1} \ slit) := by
  have : {p : Circle × Circle | p.1 ≠ -1 ∧ p.2 ≠ -1} \ slit =
      squareChart '' {z | ¬(z.re = z.im ∧ z.re ≤ 0)} := by
    ext p
    constructor
    · rintro ⟨h, h'⟩
      obtain ⟨z, rfl⟩ := (mem_range_squareChart p).2 h
      exact ⟨z, fun hz => h' ((squareChart_mem_slit z).2 hz), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(mem_range_squareChart _).1 ⟨z, rfl⟩, fun h => hz ((squareChart_mem_slit z).1 h)⟩
  rw [this, isOpenEmbedding_squareChart.isEmbedding.isSimplyConnected_image]
  exact isSimplyConnected_of_starConvex starConvex_ray_compl fun h => by
    have := h.2
    norm_num at this

theorem isSimplyConnected_square_diff_singleton :
    IsSimplyConnected ({p : Circle × Circle | p.1 ≠ -1 ∧ p.2 ≠ -1} \ {-1}) := by
  have : {p : Circle × Circle | p.1 ≠ -1 ∧ p.2 ≠ -1} \ {-1} = squareChart '' univ := by
    rw [image_univ]
    ext p
    rw [mem_range_squareChart]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => h.1 (congrArg Prod.fst h')⟩⟩
  rw [this, isOpenEmbedding_squareChart.isEmbedding.isSimplyConnected_image]
  exact isSimplyConnected_of_starConvex (starConvex_univ 0) (mem_univ _)

end FurtherTheory.LagrangianFloer.TorusSum

end
