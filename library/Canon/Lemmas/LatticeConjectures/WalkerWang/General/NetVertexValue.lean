import Canon.Lemmas.LatticeConjectures.Modular.RingCapValues
import Canon.Lemmas.LatticeConjectures.Modular.SheetBlocks
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.CornerChain
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetWeight

/-!
# The value of a root between rings

For a nondegenerate braiding the open vertex of a root, closed by the rings of its edges and summed
over the labels of its legs, is `D⁴` times the weight of the root: killing leaves the three corners
projected onto their vacuum summands, in each sheet a sum over chains, and the caps of the corners
keep on the legs only the chains of the rings and leave the couplings of the corners.

## Main results

* `LatticeConjectures.Modular.couplingProduct_eq_chainCoupling`: a product of couplings is the
  coupling of the chains.
* `LatticeConjectures.Modular.netVertexSum_eq_netWeight`: the value of a root.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB Functor.LaxMonoidal
  Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The product of the couplings at the points of a corner is the coupling of its chains. -/
theorem couplingProduct_eq_chainCoupling (B : T.Braiding) {α : Type*} [DecidableEq α]
    {pt : α → M × Bool} {σ : α → α} (hinj : Function.Injective σ) {w : List α} (hw : w.Nodup)
    {g' h' g h : M} (cb : Chain T pt w g' h') (ct : Chain T pt (w.map σ) g h) :
    couplingProduct σ (junctionCoupling B) w cb ct = chainCoupling B σ cb ct := by
  rw [chainCoupling_eq_prod B hinj hw]
  refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
  cases junctionAt cb x <;> cases junctionAt ct (σ x) <;> rfl

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {act : P → Bool} {dir : E → D} {lab : P → M}

/-- The scales of the rings, the vacuum summands and the caps at a root are its rim factor. -/
theorem rimFactor_identity {gR hR gA hA gB hB : ℝ} (h₁ : 0 < gR) (h₂ : 0 < hR) (h₃ : 0 < gA)
    (h₄ : 0 < hA) (h₅ : 0 < gB) (h₆ : 0 < hB) :
    hR * (√(hR / gR) * gR) / (gR * hA * hB) ^ 2 *
        (√(hA / gA) * gR * (√(hB / gB) * hA) * hB) =
      hR ^ 2 / √(gR * hR * (gA * hA) * (gB * hB)) := by
  rw [Real.sqrt_div h₂.le, Real.sqrt_div h₄.le, Real.sqrt_div h₆.le,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul h₁.le,
    Real.sqrt_mul h₃.le, Real.sqrt_mul h₅.le]
  have := Real.sqrt_pos.2 h₁
  have := Real.sqrt_pos.2 h₂
  have := Real.sqrt_pos.2 h₃
  have := Real.sqrt_pos.2 h₄
  have := Real.sqrt_pos.2 h₅
  have := Real.sqrt_pos.2 h₆
  field_simp
  simp only [Real.sq_sqrt h₂.le, Real.sq_sqrt h₄.le, Real.sq_sqrt h₆.le]

/-- The scales and phases at a root, times the weights of the sheets and the corners, in the two
orders in which the value of the root and its weight name them. -/
theorem rootScale_identity (gR hR gA hA gB hB : M) (W W' C₀ C₁ C₂ θR θA θB : ℂ) :
    ((T.qdim hR ^ 2 / √(T.qdim gR * T.qdim hR * (T.qdim gA * T.qdim hA) *
      (T.qdim gB * T.qdim hB)) : ℝ) : ℂ) * (star θR * (θA * θB)) *
      (W * W' * (C₀ * C₁ * C₂)) =
    ((T.qdim hR * (√(T.qdim hR / T.qdim gR) * T.qdim gR) /
        (T.qdim gR * T.qdim hA * T.qdim hB) ^ 2 : ℝ) : ℂ) * (W * W') *
      (θA * (√(T.qdim hA / T.qdim gA) : ℂ) * (C₀ * (star θR * (T.qdim gR : ℂ))) *
        (θB * (√(T.qdim hB / T.qdim gB) : ℂ) * (C₁ * (T.qdim hA : ℂ))) *
          (C₂ * (T.qdim hB : ℂ))) := by
  rw [← rimFactor_identity (T.qdim_pos gR) (T.qdim_pos hR) (T.qdim_pos gA) (T.qdim_pos hA)
    (T.qdim_pos gB) (T.qdim_pos hB)]
  push_cast
  ring

/-- The chains of a corner, capped on the rim and evaluated. -/
theorem chainVec_comp_pairCap_rimCap (B : T.Braiding) {α : Type*} {pt : α → M × Bool} {σ : α → α}
    (hσ : ∀ a, pt (σ a) = opposite (pt a)) {w : List α} {g h : M}
    (tb : Chain T pt w (T.dual g) (T.dual h)) (tt : Chain T pt (w.map σ) g h) :
    letI := B.braidedCategory
    (tensor T.Obj).map (X := rimPair T g)
        (Y := (pointsObj T pt w, pointsObj T pt (w.map σ)) ⊗ rimPair T h)
        (chainVec tb, chainVec tt) ≫ pairCap (rimCap hσ B w) (labelEvaluation h) =
      chainCoupling B σ tb tt • labelEvaluation g := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have := chainVec_comp_rimCap B hσ tb tt
  rw [gapCap_dual, gapCap_dual] at this
  exact this

/-- **The value of a root.** -/
theorem netVertexSum_eq_netWeight {B : T.Braiding} (hB : B.IsNondegenerate)
    (hdir : Γ.IsBranching dir) {r : D} (hr : Γ.IsRoot dir r) {out : Bool}
    (hout : dir (Γ.edge r) = r ↔ out = true) (σ : ∀ e, NetRingIndex L act dir T lab e) :
    netVertexSum L act dir lab B r out σ =
      ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) ^ 2 *
        netWeight L act dir lab r out σ B (junctionCoupling B) := by
  classical
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [netVertexSum_eq]
  set eA := Γ.edge (Γ.firstLeg dir r)
  set eB := Γ.edge (Γ.secondLeg dir r)
  set gR := (σ (Γ.edge r)).1
  set hR := (σ (Γ.edge r)).2.1
  set gA := (σ eA).1
  set hA := (σ eA).2.1
  set gB := (σ eB).1
  set hB' := (σ eB).2.1
  let _ := rimPairing (T := T) hA
  let _ := rimPairing (T := T) hB'
  have hcups := fun t => isCups_vertexCups (T := T) (L := L) (act := act) (lab := lab) hdir hr
      hout t
  set hσ := pointLabel_joinPoint (L := L) lab
  set cR := σ (Γ.edge r)
  set cA := σ eA
  set cB := σ eB
  have key := sum_qdim_mul_qtrace_ringVertex B hB (qA := leftRim T hA) (qB := leftRim T hB')
    (ringWord (pb := pointLabel L lab) (pt := pointLabel L lab) gR hR cR.2.2.1 cR.2.2.2)
    (labelEvaluation (T.dual gR)) (labelEvaluation hR) (vertexCups L act dir lab r out)
    (rimCap hσ B (cornerWord L act r out 0)) (rimCap hσ B (cornerWord L act r out 1))
    (rimCap hσ B (cornerWord L act r out 2))
    (ev := ((nestedCap hσ (bundleWord L act dir (Γ.edge r) false) [],
      nestedCap hσ (bundleWord L act dir (Γ.edge r) true) []) :
      sheetPair L T lab (bundleWord L act dir (Γ.edge r)) ⊗
        sheetPair L T lab (fun top => ((bundleWord L act dir (Γ.edge r) top).map joinPoint).reverse)
          ⟶ 𝟙_ (T.Obj × T.Obj)))
    (pairAdjoint (ringWord (pb := pointLabel L lab) (pt := pointLabel L lab) gA hA cA.2.2.1
        cA.2.2.2))
    (adjointHom (labelEvaluation (T.dual gA))) (adjointHom (labelEvaluation hA))
    (pairAdjoint (ringWord (pb := pointLabel L lab) (pt := pointLabel L lab) gB hB' cB.2.2.1
        cB.2.2.2))
    (adjointHom (labelEvaluation (T.dual gB))) (adjointHom (labelEvaluation hB'))
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  rw [← pow_two]
  refine congrArg (_ * ·) ?_
  simp only [pairCap_eq]
  refine (qtrace_caps_ringVertex (pointLabel_joinPoint (L := L) lab)
    (pointLabel_vertexChord lab out) B (involutive_vertexChord out)
    (wR := bundleWord L act dir (Γ.edge r)) (w0 := cornerSheet L act r out 0)
    (wA' := bundleWord L act dir eA) (w1 := cornerSheet L act r out 1)
    (wB' := bundleWord L act dir eB) (w2 := cornerSheet L act r out 2)
    (fun t => (hcups t).1) (fun t => wordCups (pointLabel_vertexChord lab out) _)
    (fun t => (hcups t).2) gR hR hA hB' (σ (Γ.edge r)).2.2.1 (σ (Γ.edge r)).2.2.2 _ _ _).trans ?_
  clear key hcups
  simp only [← pairCap_eq]
  have hκ : ∀ (w : List (Γ.SidePoint L.mid L.corner)) (g h : M)
      (tb : Chain T (pointLabel L lab) w (T.dual g) (T.dual h))
      (tt : Chain T (pointLabel L lab) (w.map joinPoint) g h), _ := fun _ _ _ tb tt =>
    chainVec_comp_pairCap_rimCap B hσ tb tt
  rw [netWeight, Finset.mul_sum, ← Fintype.sum_prod_type']
  let e : CornerChains L act dir lab r out σ →
      (ChainPair T (pointLabel L lab) (cornerSheet L act r out 0 false)
          (bundleWord L act dir eA false) (T.dual gR) (T.dual hA) ×
        ChainPair T (pointLabel L lab) (cornerSheet L act r out 1 false)
          (bundleWord L act dir eB false) (T.dual hA) (T.dual hB') ×
          Chain T (pointLabel L lab) (cornerSheet L act r out 2 false) (T.dual hB') (T.dual hR)) ×
      (ChainPair T (pointLabel L lab) (cornerSheet L act r out 0 true)
          (bundleWord L act dir eA true) gR hA ×
        ChainPair T (pointLabel L lab) (cornerSheet L act r out 1 true)
          (bundleWord L act dir eB true) hA hB' ×
          Chain T (pointLabel L lab) (cornerSheet L act r out 2 true) hB' hR) := fun χ =>
    ((⟨T.dual gA, χ.1.1, cA.2.2.1⟩, ⟨T.dual gB, χ.2.1.1, cB.2.2.1⟩, χ.2.2.1),
      (⟨gA, χ.1.2, cA.2.2.2⟩, ⟨gB, χ.2.1.2, cB.2.2.2⟩, χ.2.2.2))
  have h₀ := fun {kb kt : M} => qtrace_firstCap B (kb := kb) (kt := kt)
    (rimCap hσ B (cornerWord L act r out 0))
    (fun tb tt => chainCoupling B joinPoint tb tt) (hκ _ gR gA) cA.2.2.1 cA.2.2.2
  have h₁ := fun {kb kt : M} => qtrace_middleCap B (kb := kb) (kt := kt)
    (rimCap hσ B (cornerWord L act r out 1))
    (fun tb tt => chainCoupling B joinPoint tb tt) (hκ _ hA gB) cB.2.2.1 cB.2.2.2
  have h₂ := qtrace_lastCap B (rimCap hσ B (cornerWord L act r out 2))
    (fun tb tt => chainCoupling B joinPoint tb tt) (hκ _ hB' hR)
  refine (Fintype.sum_of_injective e ?_ _ _ ?_ ?_).symm
  · rintro ⟨⟨a, a'⟩, ⟨c, c'⟩, d, d'⟩ ⟨⟨a₁, a₁'⟩, ⟨c₁, c₁'⟩, d₁, d₁'⟩ h
    simp only [e, Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and, and_true] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := h
    rfl
  · rintro ⟨⟨⟨kb, tb, ab⟩, ⟨kb', tb', ab'⟩, t₂⟩, ⟨kt, tt, at'⟩, ⟨kt', tt', at''⟩, t₂'⟩ hne
    refine by_contra fun hne0 => hne ?_
    have hcaps := left_ne_zero_of_mul (right_ne_zero_of_mul hne0)
    have k₀ := ne_of_eq_of_ne (h₀ tb ab tt at').symm (left_ne_zero_of_mul hcaps)
    have k₁ := ne_of_eq_of_ne (h₁ tb' ab' tt' at'').symm (right_ne_zero_of_mul hcaps)
    obtain ⟨⟨rfl, rfl⟩, k₀⟩ := dite_ne_right_iff.1 k₀
    obtain ⟨⟨rfl, rfl⟩, k₁⟩ := dite_ne_right_iff.1 k₁
    obtain ⟨⟨rfl, rfl⟩, -⟩ := ite_ne_right_iff.1 k₀
    obtain ⟨⟨rfl, rfl⟩, -⟩ := ite_ne_right_iff.1 k₁
    exact ⟨((tb, tt), (tb', tt'), t₂, t₂'), rfl⟩
  · intro χ
    have q₀ := ((h₀ χ.1.1 cA.2.2.1 χ.1.2 cA.2.2.2).trans ((dif_pos ⟨rfl, rfl⟩).trans
      (if_pos ⟨rfl, rfl⟩))).symm
    have q₁ := ((h₁ χ.2.1.1 cB.2.2.1 χ.2.1.2 cB.2.2.2).trans ((dif_pos ⟨rfl, rfl⟩).trans
      (if_pos ⟨rfl, rfl⟩))).symm
    refine Eq.trans ?_ (congrArg₂ (HMul.hMul : ℂ → ℂ → ℂ) rfl (congrArg₂ (HMul.hMul : ℂ → ℂ → ℂ)
      (congrArg₂ (HMul.hMul : ℂ → ℂ → ℂ) q₀ q₁) (h₂ χ.2.2.1 χ.2.2.2).symm))
    have hj := L.isCurveFamily.involutive_join.injective
    erw [couplingProduct_eq_chainCoupling B hj ((nodup_sideWord _ _ _ _).filter _),
      couplingProduct_eq_chainCoupling B hj ((nodup_sideWord _ _ _ _).filter _),
      couplingProduct_eq_chainCoupling B hj ((nodup_sideWord _ _ _ _).filter _)]
    have hw : ∀ (p q : Prop) [Decidable p] [Decidable q] (x y : ℂ),
        (if p ∧ q then x * y else 0) = (if p then x else 0) * (if q then y else 0) := by
      intro p q _ _ x y
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
    rw [hw]
    exact rootScale_identity (T := T) gR hR gA hA gB hB' _ _ _ _ _ _ _ _

end LatticeConjectures.Modular
