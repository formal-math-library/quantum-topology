/-
The square of the boundary operator on a boundary of dimension zero.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.PointKernel

/-!
# The square of the boundary operator of a boundary of points

On functionals that vanish where a variable is zero the boundary operator of a boundary of points
is the sum of the collapses to one field and to a constant, up to each order.  It anticommutes with
the Laplacian and with odd derivations in the residual fields, and its square has only the collapses
of an image of a collapse.

## Main definitions

* `FurtherTheorems.BVBFVGluing.KillsZeros`: the functional vanishes where a variable is zero.
* `FurtherTheorems.BVBFVGluing.pointOperator`: the boundary operator up to an order.

## Main results

* `FurtherTheorems.BVBFVGluing.agreeUpTo_boundaryOperator_of_dim_zero`
* `FurtherTheorems.BVBFVGluing.coeff_boundaryOperator_boundaryOperator_of_dim_zero`: the square.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV

/-- The functional vanishes where a variable is zero. -/
def KillsZeros {W : GradedSpace.{0}} {R : Type*} [CommRing R] (f : List W.Point → R) : Prop :=
  ∀ l : List W.Point, (∃ x ∈ l, x.2 = 0) → f l = 0

/-- A formal functional vanishes where a variable is zero. -/
theorem killsZeros_of_mem_formalFunctionals {W : GradedSpace.{0}} {R : Type*} [CommRing R]
    [Algebra ℝ R] {f : List W.Point → R} (hf : f ∈ formalFunctionals W R) : KillsZeros f := by
  rintro l ⟨⟨i, v⟩, hx, h0⟩
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
  have h := hf.2.1 pre post i 0 v
  rw [zero_smul, zero_smul] at h
  exact (congrArg (fun v => f (pre ++ ⟨i, v⟩ :: post)) h0).trans h

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- In dimension zero there is no differential of the composite fields. -/
theorem boundaryDeRhamOperator_of_dim_zero (hn : n = 0)
    {f : List (G.variables ι).Point → StateRing} (hf : KillsZeros f) :
    boundaryDeRhamOperator G f = 0 := by
  have h : ∀ l pre, boundaryDeRhamAux G f pre l = 0 := by
    intro l
    induction l with
    | nil => intro pre; rfl
    | cons x l ih =>
      intro pre
      rw [boundaryDeRhamAux, ih, add_zero]
      refine mul_eq_zero_of_right _ (List.sum_eq_zero fun t ht => ?_)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
      refine hf _ ⟨y, by simp, ?_⟩
      rcases x with ⟨_ | ⟨inA, I, q⟩, α⟩
      · exact absurd hy List.not_mem_nil
      · obtain rfl := List.mem_singleton.1 hy
        refine Subtype.ext (funext fun z => ?_)
        exact ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin n))
          (by rw [finrank_euclideanSpace_fin, hn]; exact Nat.succ_pos q) _
  exact funext fun l => (congrArg (_ * ·) (h l [])).trans (mul_zero _)

variable [T2Space N] [CompactSpace N] (V : Interaction n M ι) (oN : Manifold.Orientation (𝓡 n) N)
  [Fintype N]

variable (G) in
/-- The boundary operator of a boundary of points up to the order `K`. -/
def pointOperator (K : ℕ) : (List (G.variables ι).Point → StateRing) →ₗ[StateRing]
    List (G.variables ι).Point → StateRing where
  toFun f := collapseField (wordKernel V G oN K) f +
    constantCollapse (pointConstant V G oN K) (offPoint G) f
  map_add' f g := by
    funext l
    simp only [collapseField, constantCollapse, Pi.add_apply, listKernelValue_add, mul_add,
      Finset.sum_add_distrib, splitSum_add]
    ring
  map_smul' a f := by
    funext l
    simp only [collapseField, constantCollapse, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      listKernelValue_const_mul, mul_left_comm _ a, ← Finset.mul_sum, splitSum_const_mul, mul_add,
      RingHom.id_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The values of the operator. -/
theorem pointOperator_apply (K : ℕ) (f : List (G.variables ι).Point → StateRing)
    (l : List (G.variables ι).Point) :
    pointOperator G V oN K f l = collapseField (wordKernel V G oN K) f l +
      constantCollapse (pointConstant V G oN K) (offPoint G) f l := rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The boundary operator on a boundary of dimension zero** up to an order. -/
theorem agreeUpTo_boundaryOperator_of_dim_zero (hn : n = 0)
    {f : List (G.variables ι).Point → StateRing} (hf : KillsZeros f) (K : ℕ)
    (l : List (G.variables ι).Point) :
    AgreeUpTo K (boundaryOperator V G oN f l) (pointOperator G V oN K f l) := fun j hj => by
  rw [boundaryOperator, boundaryDeRhamOperator_of_dim_zero hn hf, zero_add,
    coeff_perturbativeBoundaryOperator_of_dim_zero V G oN hn hj]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype N] in
/-- A variable that is zero stays zero off a point. -/
theorem offPoint_eq_zero (y : N) {x : (G.variables ι).Point} (hx : x.2 = 0) :
    (offPoint G y x).2 = 0 := by
  classical
  rcases x with ⟨c | c, α⟩
  · exact hx
  · unfold offPoint
    dsimp only
    split_ifs with h
    · refine Subtype.ext (funext fun z => ?_)
      show (if z = y then 0 else α.1 z) = 0
      rw [show α.1 z = 0 from congrFun (congrArg Subtype.val hx) z, ite_self]
    · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype N] in
/-- The order of two points does not matter. -/
theorem offPoint_comm (hn : n = 0) (y y' : N) (x : (G.variables ι).Point) :
    offPoint G y (offPoint G y' x) = offPoint G y' (offPoint G y x) := by
  classical
  rcases x with ⟨c | c, α⟩
  · rfl
  have hmem : ∀ (y : N) (β : sideForms n N (bif c.1 then G.aPart else G.aPartᶜ) c.2.2),
      (fun z => if z = y then 0 else β.1 z) ∈
        sideForms n N (bif c.1 then G.aPart else G.aPartᶜ) c.2.2 := fun y β =>
    ⟨isSmoothForm_of_dim_zero hn _, fun z hz => by
      show (if z = y then 0 else β.1 z) = 0
      rw [β.2.2 z hz, ite_self]⟩
  have hoff : ∀ (y : N) (β : sideForms n N (bif c.1 then G.aPart else G.aPartᶜ) c.2.2),
      offPoint G y (⟨Sum.inr c, β⟩ : (G.variables ι).Point) =
        ⟨Sum.inr c, (⟨_, hmem y β⟩ :
          sideForms n N (bif c.1 then G.aPart else G.aPartᶜ) c.2.2)⟩ := fun y β =>
    congrArg (Sigma.mk (β := (G.variables ι).space) (Sum.inr c)) (dif_pos (hmem y β))
  refine (congrArg (offPoint G y) (hoff y' α)).trans ((hoff y _).trans (Eq.trans ?_
    ((congrArg (offPoint G y') (hoff y α)).trans (hoff y' _)).symm))
  refine congrArg (Sigma.mk (β := (G.variables ι).space) (Sum.inr c))
    (Subtype.ext (funext fun z => ?_))
  show (if z = y then 0 else if z = y' then 0 else α.1 z) =
    if z = y' then 0 else if z = y then 0 else α.1 z
  split_ifs <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The boundary operator keeps** the functionals that vanish where a variable is zero. -/
theorem KillsZeros.boundaryOperator (hn : n = 0) {f : List (G.variables ι).Point → StateRing}
    (hf : KillsZeros f) : KillsZeros (boundaryOperator V G oN f) := by
  intro l hl
  ext1 K
  rw [agreeUpTo_boundaryOperator_of_dim_zero V oN hn hf K l K le_rfl, map_zero, pointOperator_apply,
    collapseField, constantCollapse, ← splitSum_add,
    splitSum_eq_zero_of_mem (p := fun x : (G.variables ι).Point => x.2 = 0) (fun S T h => ?_) hl,
    map_zero]
  obtain ⟨x, hx, h0⟩ := h
  rcases List.mem_append.1 hx with hx | hx
  · rw [listKernelValue_eq_zero _ fun c hc => ?_, zero_add]
    · refine Finset.sum_eq_zero fun y _ => mul_eq_zero_of_left ?_ _
      by_contra hy
      obtain ⟨-, -, -, -, h⟩ := exists_face_of_pointConstant_ne_zero hy
      exact h x hx h0
    · obtain ⟨w, hw, -, hz⟩ := exists_of_mem_wordKernel hc
      exact hf _ ⟨w, by simp [hw], hz ⟨x, hx, h0⟩⟩
  · rw [listKernelValue_eq_zero _ fun c hc => ?_, zero_add]
    · exact Finset.sum_eq_zero fun y _ => mul_eq_zero_of_right _
        (hf _ ⟨_, List.mem_map_of_mem hx, offPoint_eq_zero y h0⟩)
    · exact hf _ ⟨x, List.mem_append_right _ hx, h0⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Agreement to an order is kept by the operator. -/
theorem agreeUpTo_pointOperator (K : ℕ) {f g : List (G.variables ι).Point → StateRing}
    (h : ∀ l, AgreeUpTo K (f l) (g l)) (l : List (G.variables ι).Point) :
    AgreeUpTo K (pointOperator G V oN K f l) (pointOperator G V oN K g l) := by
  intro j hj
  have h₁ := AgreeUpTo.collapseField (wordKernel V G oN K) h l j hj
  have h₂ : AgreeUpTo K (constantCollapse (pointConstant V G oN K) (offPoint G) f l)
      (constantCollapse (pointConstant V G oN K) (offPoint G) g l) :=
    AgreeUpTo.list_sum _ fun s _ => AgreeUpTo.mul_left (fun i hi => by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun y _ => (h _).mul_left _ i hi) _
  simp only [pointOperator_apply, map_add, h₁, h₂ j hj]

section Residual

variable [Fintype ι]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype N] in
/-- A linear operator that anticommutes with the second derivatives in the pairs of residual
coordinates anticommutes with the Laplacian. -/
theorem residualLaplacian_add_of_pairs (T : (List (G.variables ι).Point → StateRing) →ₗ[StateRing]
    List (G.variables ι).Point → StateRing) {f : List (G.variables ι).Point → StateRing}
    {l : List (G.variables ι).Point}
    (h : ∀ i r, T f (residualPoint G false i r :: residualPoint G true i r :: l) +
      T (fun k => f (residualPoint G false i r :: residualPoint G true i r :: k)) l = 0) :
    T (residualLaplacian G f) l + residualLaplacian G (T f) l = 0 := by
  have hsum : residualLaplacian G f = ∑ i : ι, ∑ r : G.Res,
      koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg r : ℤ))) •
        fun k => f (residualPoint G false i r :: residualPoint G true i r :: k) := by
    funext k
    simp [residualLaplacian, Finset.sum_apply]
  rw [hsum, map_sum, residualLaplacian]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
  rw [← mul_add, add_comm (T _ l), h, mul_zero]

variable {V oN} {K : ℕ} {f : List (G.variables ι).Point → StateRing}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype N] [Fintype ι] in
/-- The collapses to one field are odd. -/
theorem isOddKernel_wordKernel (hf : f ∈ formalFunctionals (G.variables ι) StateRing) :
    IsOddKernel (wordKernel V G oN K) f := fun S c hc => by
  obtain ⟨w, hw, hdeg, -⟩ := exists_of_mem_wordKernel hc
  refine ⟨by simp [hw], hdeg.imp (fun h => ?_) fun h pre post => ?_⟩
  · simpa [hw, GradedSpace.listDegree] using h
  · exact killsZeros_of_mem_formalFunctionals hf _ ⟨w, by simp [hw], h⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype N] [Fintype ι] in
/-- There is no constant for a list with a residual variable. -/
theorem pointConstant_eq_zero_of_residual {S : List (G.variables ι).Point}
    (h : ∃ x ∈ S, CompositeIndex.block? x.1 = none) (y : N) : pointConstant V G oN K S y = 0 := by
  by_contra hy
  obtain ⟨inA, hS, -⟩ := exists_face_of_pointConstant_ne_zero hy
  obtain ⟨x, hx, hb⟩ := h
  obtain ⟨J, hJ⟩ := hS x hx
  exact absurd (hb.symm.trans hJ) (Option.some_ne_none _).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The Laplacian anticommutes with the operator.** -/
theorem pointOperator_residualLaplacian (hf : f ∈ formalFunctionals (G.variables ι) StateRing)
    (l : List (G.variables ι).Point) :
    pointOperator G V oN K (residualLaplacian G f) l +
      residualLaplacian G (pointOperator G V oN K f) l = 0 := by
  refine residualLaplacian_add_of_pairs _ fun i r => ?_
  have hodd : Odd ((G.variables ι).degree (residualPoint G false i r).1 +
      (G.variables ι).degree (residualPoint G true i r).1) := by
    rw [FieldTheoryResults.BVBFV.degree_residualPoint_add]
    exact odd_neg_one
  have hnil : ∀ b S, wordKernel V G oN K (residualPoint G b i r :: S) = [] := fun b S => by
    rw [wordKernel, operatorKernel_eq_nil_of_mem V G oN K ⟨_, List.mem_cons_self, rfl⟩]
    rfl
  have h₁ := collapseField_insertion_insertion hf (isOddKernel_wordKernel (V := V) (oN := oN)
    (K := K) hf) hodd (hnil false) (hnil true) l
  have h₂ := constantCollapse_insertion_insertion (C := pointConstant V G oN K) (φ := offPoint G)
    (fun S y h => by
      obtain ⟨-, -, -, h, -⟩ := exists_face_of_pointConstant_ne_zero h
      exact h)
    (fun S y => pointConstant_eq_zero_of_residual ⟨_, List.mem_cons_self, rfl⟩ y)
    (fun S y => pointConstant_eq_zero_of_residual ⟨_, List.mem_cons_self, rfl⟩ y) hodd
    (fun y => offPoint_of_block_eq_none y rfl) (fun y => offPoint_of_block_eq_none y rfl) f l
  simp only [pointOperator_apply]
  linear_combination h₁ + h₂

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **A derivation in the residual fields anticommutes with the operator.** -/
theorem pointOperator_derivation (hf : f ∈ formalFunctionals (G.variables ι) StateRing)
    {L : GradedMap (G.variables ι) (G.variables ι) (-1)} (hL : FieldTheoryResults.BVBFV.IsResidualField L)
    (l : List (G.variables ι).Point) :
    pointOperator G V oN K (derivation L f) l + derivation L (pointOperator G V oN K f) l = 0 := by
  have h₁ : derivation L (collapseField (wordKernel V G oN K) f) l +
      collapseField (wordKernel V G oN K) (derivation L f) l = 0 := by
    rw [derivation_add_collapseField odd_neg_one L (isOddKernel_wordKernel hf) l]
    refine (splitSum_congr (Ψ := fun _ _ => 0) fun S T _ => ?_).trans (by simp [splitSum])
    rw [FieldTheoryResults.BVBFV.derivation_eq_zero_of_marked
      (p := fun x => CompositeIndex.block? x.1 = none) L (fun x _ y hy => hL.apply.1 x y hy)
      (fun x hx => hL.apply.2 x hx) (fun m hm => by
        rw [wordKernel, operatorKernel_eq_nil_of_mem V G oN K hm, List.filter_nil,
          listKernelValue_nil]), zero_add]
    refine listKernelValue_eq_zero _ fun e he => ?_
    rcases shape_of_mem_operatorKernel V G oN K (List.mem_filter.1 he).1 with
      h | ⟨inA, J, q, α, h⟩ <;> simp only [h]
    simp [hL.apply.2 (wordPoint inA J q α) (Option.some_ne_none _)]
  have h₂ := derivation_add_constantCollapse (C := pointConstant V G oN K) (φ := offPoint G)
    (fun y x => congrArg (G.variables ι).degree (fst_offPoint y x))
    (fun S y h => by
      obtain ⟨-, -, -, h, -⟩ := exists_face_of_pointConstant_ne_zero h
      exact h) odd_neg_one L (fun y l => ?_) (fun y x => ?_) f l
  · rw [show (pointOperator G V oN K f : List (G.variables ι).Point → StateRing) =
      collapseField (wordKernel V G oN K) f +
        constantCollapse (pointConstant V G oN K) (offPoint G) f from rfl, derivation_add,
      pointOperator_apply, Pi.add_apply]
    linear_combination h₁ + h₂
  · exact FieldTheoryResults.BVBFV.derivation_eq_zero_of_marked
      (p := fun x => CompositeIndex.block? x.1 = none) L (fun x _ y hy => hL.apply.1 x y hy)
      (fun x hx => hL.apply.2 x hx) (fun m hm => pointConstant_eq_zero_of_residual hm y) l
  · by_cases hx : CompositeIndex.block? x.1 = none
    · rw [offPoint_of_block_eq_none y hx]
      exact ((List.map_congr_left fun z hz =>
        offPoint_of_block_eq_none y (hL.apply.1 x z hz)).trans (List.map_id _)).symm
    · rw [hL.apply.2 x hx, hL.apply.2 _ (by rwa [fst_offPoint])]
      rfl

end Residual

section Square

variable {V oN} {K : ℕ} {f : List (G.variables ι).Point → StateRing}
  (hn : n = 0) (hf : f ∈ formalFunctionals (G.variables ι) StateRing)

include hn hf

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The square of the operator** has only the collapses of the image of a collapse. -/
theorem pointOperator_pointOperator (l : List (G.variables ι).Point) :
    pointOperator G V oN K (pointOperator G V oN K f) l =
      splitSum (fun U T => nestedValue (wordKernel V G oN K) U (fun m => f (m ++ T)) +
        ∑ y, nestedConstant (wordKernel V G oN K) (pointConstant V G oN K) U y *
          f (T.map (offPoint G y))) l := by
  classical
  have hφ : ∀ (y : N) (x : (G.variables ι).Point),
      (G.variables ι).degree (offPoint G y x).1 = (G.variables ι).degree x.1 :=
    fun y x => congrArg (G.variables ι).degree (fst_offPoint y x)
  have hC : ∀ S y, pointConstant V G oN K S y ≠ 0 → (G.variables ι).listDegree S = 1 :=
    fun S y h => by
      obtain ⟨-, -, -, h, -⟩ := exists_face_of_pointConstant_ne_zero h
      exact h
  have h₁ := collapseField_collapseField hf
    (isOddKernel_wordKernel (V := V) (oN := oN) (K := K) hf) l
  have h₂ := collapseField_add_constantCollapse hφ hC (κ := wordKernel V G oN K) (f := f)
    (fun S c hc => by
      obtain ⟨w, hw, hdeg, -⟩ := exists_of_mem_wordKernel hc
      exact ⟨w, hw, hdeg.imp_right fun h y T => killsZeros_of_mem_formalFunctionals hf _
        ⟨_, List.mem_cons_self, offPoint_eq_zero y h⟩⟩)
    (fun S y h S' g => listKernelValue_wordKernel_map_offPoint hn
      (mem_aPart_of_pointConstant_ne_zero hn h) g) l
  have h₃ := constantCollapse_constantCollapse hφ hC (fun y y' x => ?_)
    (fun S y y' => pointConstant_map_offPoint hn y' y) f l
  · rw [splitSum_add, ← h₁, ← h₂]
    have e : (pointOperator G V oN K f : List (G.variables ι).Point → StateRing) =
      collapseField (wordKernel V G oN K) f +
        constantCollapse (pointConstant V G oN K) (offPoint G) f := rfl
    rw [e, map_add, Pi.add_apply, pointOperator_apply, pointOperator_apply]
    linear_combination h₃
  · exact offPoint_comm hn y y' x

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The square of the boundary operator** on a boundary of dimension zero, up to an order. -/
theorem coeff_boundaryOperator_boundaryOperator_of_dim_zero {j : ℕ} (hjK : j ≤ K)
    (l : List (G.variables ι).Point) :
    PowerSeries.coeff j (boundaryOperator V G oN (boundaryOperator V G oN f) l) =
      PowerSeries.coeff j (splitSum (fun U T =>
        nestedValue (wordKernel V G oN K) U (fun m => f (m ++ T)) +
          ∑ y, nestedConstant (wordKernel V G oN K) (pointConstant V G oN K) U y *
            f (T.map (offPoint G y))) l) := by
  have hf0 := killsZeros_of_mem_formalFunctionals hf
  rw [agreeUpTo_boundaryOperator_of_dim_zero V oN hn (hf0.boundaryOperator V oN hn) K l j hjK,
    agreeUpTo_pointOperator V oN K (agreeUpTo_boundaryOperator_of_dim_zero V oN hn hf0 K) l j hjK,
    pointOperator_pointOperator hn hf]

omit hn hf

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype N] in
/-- An image of a list with a residual variable does not collapse. -/
theorem nested_eq_zero_of_residual {U : List (G.variables ι).Point}
    (hU : ∃ x ∈ U, CompositeIndex.block? x.1 = none) (g : List (G.variables ι).Point → StateRing) :
    nestedValue (wordKernel V G oN K) U g = 0 ∧
      ∀ y, nestedConstant (wordKernel V G oN K) (pointConstant V G oN K) U y = 0 := by
  have hnil : ∀ S : List (G.variables ι).Point, (∃ x ∈ S, CompositeIndex.block? x.1 = none) →
      wordKernel V G oN K S = [] := fun S hS => by
    rw [wordKernel, operatorKernel_eq_nil_of_mem V G oN K hS]
    rfl
  refine ⟨splitSum_eq_zero_of_mem (fun S T ⟨x, hx, hb⟩ => ?_) hU,
    fun y => splitSum_eq_zero_of_mem (fun S T ⟨x, hx, hb⟩ => ?_) hU⟩ <;>
    rcases List.mem_append.1 hx with hx | hx
  · rw [hnil S ⟨x, hx, hb⟩]
    rfl
  · refine listKernelValue_eq_zero _ fun c _ => ?_
    obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := c
    · rfl
    · show listKernelValue _ _ = 0
      rw [hnil _ ⟨x, List.mem_cons_of_mem _ hx, hb⟩]
      rfl
    · rfl
  · rw [hnil S ⟨x, hx, hb⟩]
    rfl
  · exact listKernelValue_eq_zero _ fun c _ =>
      pointConstant_eq_zero_of_residual ⟨x, List.mem_append_right _ hx, hb⟩ y

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype N] in
/-- Off the part with `A`-fields the image of a collapse gives no constant. -/
theorem nestedConstant_eq_zero (hn : n = 0) {z : N} (hz : z ∉ G.aPart)
    (U : List (G.variables ι).Point) :
    nestedConstant (wordKernel V G oN K) (pointConstant V G oN K) U z = 0 := by
  have h : ∀ S, pointConstant V G oN K S z = 0 := fun S => by
    by_contra h
    exact hz (mem_aPart_of_pointConstant_ne_zero hn h)
  simp [nestedConstant, h, listKernelValue, splitSum]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype N] in
open Classical in
/-- **The constants of fields taken off a point.** -/
theorem nestedConstant_map_offPoint (hn : n = 0) {z : N} (hz : z ∈ G.aPart) (y : N)
    (U : List (G.variables ι).Point) :
    nestedConstant (wordKernel V G oN K) (pointConstant V G oN K) (U.map (offPoint G z)) y =
      if y = z then 0 else nestedConstant (wordKernel V G oN K) (pointConstant V G oN K) U y := by
  rw [nestedConstant, splitSum_map _ fun x => congrArg (G.variables ι).degree (fst_offPoint z x)]
  simp only [listKernelValue_wordKernel_map_offPoint hn hz, ← List.map_append,
    pointConstant_map_offPoint hn]
  split_ifs with hy
  · simp [listKernelValue, splitSum]
  · rfl

end Square

section Inclusion

variable (G) {V oN} {K : ℕ} [Fintype ι] (S : List ((G.boundaryData G.eta).variables ι).Point)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype N] in
/-- The collapses to one field do not see residual fields. -/
theorem listKernelValue_wordKernel_inclusion (F : List (G.variables ι).Point → StateRing) :
    listKernelValue (wordKernel V G oN K (S.map (boundaryInclusion G G.eta))) F =
      listKernelValue (wordKernel V (G.boundaryData G.eta) oN K S)
        fun m => F (m.map (boundaryInclusion G G.eta)) := by
  have h : ∀ {W : GradedSpace.{0}} (p : List (StateRing × List W.Point))
      (g : List W.Point → StateRing), listKernelValue (p.filter fun c => !c.2.isEmpty) g =
        listKernelValue p fun m => if m.isEmpty then 0 else g m := by
    intro W p g
    induction p with
    | nil => rfl
    | cons c p ih =>
      simp only [listKernelValue] at ih ⊢
      rw [List.map_cons, List.sum_cons, ← ih, List.filter_cons]
      cases c.2.isEmpty <;> simp
  rw [wordKernel, wordKernel, h, h, listKernelValue_operatorKernel_inclusion]
  simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype N] [Fintype ι] in
/-- The constants do not see residual fields. -/
theorem pointConstant_inclusion (y : N) :
    pointConstant V G oN K (S.map (boundaryInclusion G G.eta)) y =
      pointConstant V (G.boundaryData G.eta) oN K S y := by
  classical
  have hentry : ∀ (J : List ι) (z z' : Σ q, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ),
      z = z' → entryConstant oN J z.2 y = entryConstant oN J z'.2 y := by
    rintro J z _ rfl
    rfl
  refine Finset.sum_congr rfl fun inA _ => ?_
  by_cases h : IsOnPart (G.boundaryData G.eta) inA S
  · rw [if_pos h, if_pos ((isOnPart_inclusion_iff G S inA).2 h)]
    refine Finset.sum_congr rfl fun k' _ => congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
    refine (Finset.sum_equiv (inclusionJoins V G S τ) (fun P => ?_) fun P _ => ?_).symm
    · simp [isCollapsedGraph_inclusionJoins]
    · rw [collapseScalar_inclusionJoins, externalWord_inclusionJoins]
      exact congrArg (_ * ·) (hentry _ ⟨_, _⟩ ⟨_, _⟩
        (boundaryFaceForm_inclusionJoins G S P oN inA).symm)
  · rw [if_neg h, if_neg fun h' => h ((isOnPart_inclusion_iff G S inA).1 h')]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype N] in
/-- The collapses of an image do not see residual fields. -/
theorem nestedValue_wordKernel_inclusion (F : List (G.variables ι).Point → StateRing) :
    nestedValue (wordKernel V G oN K) (S.map (boundaryInclusion G G.eta)) F =
      nestedValue (wordKernel V (G.boundaryData G.eta) oN K) S
        fun m => F (m.map (boundaryInclusion G G.eta)) := by
  rw [nestedValue, splitSum_map _ fun x => (degree_boundaryInclusion G x).1]
  refine splitSum_congr fun S' T _ => ?_
  rw [listKernelValue_wordKernel_inclusion]
  refine listKernelValue_congr fun c _ => ?_
  obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := c
  · rfl
  · simp only [List.map_cons, List.map_nil]
    rw [← listKernelValue_wordKernel_inclusion G (y :: T) F, List.map_cons]
  · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype N] in
/-- Nor do the collapses of an image to a constant. -/
theorem nestedConstant_inclusion (y : N) :
    nestedConstant (wordKernel V G oN K) (pointConstant V G oN K)
        (S.map (boundaryInclusion G G.eta)) y =
      nestedConstant (wordKernel V (G.boundaryData G.eta) oN K)
        (pointConstant V (G.boundaryData G.eta) oN K) S y := by
  rw [nestedConstant, splitSum_map _ fun x => (degree_boundaryInclusion G x).1]
  refine splitSum_congr fun S' T _ => ?_
  rw [listKernelValue_wordKernel_inclusion]
  refine listKernelValue_congr fun c _ => ?_
  rw [← List.map_append, pointConstant_inclusion]

end Inclusion

end FurtherTheorems.BVBFVGluing

end
