/-
The commutator of two entries of the graph algebra.
-/
import Canon.Lemmas.FockRosly.FirstOrder

/-!
# The commutator of two entries

* `exists_commutator_ne`, `exists_commutator_self`: the commutator divided by `X`, reduced, as
  sums over the crossings of the two orders.
* `exists_commutator`: for an invariant symmetric part of `r` it is the sum over the ends of the
  two edges of the coupling on the derivatives.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep
  TensorProduct Combinatorics LinearAlgebraicGroup

open Combinatorics.CiliatedGraph (EntrySpace freeEntry RelationAlgebra)

namespace FockRoslyModel

variable {V H : Type} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {S : Set H} [DecidableEq S]
  [Fintype S] {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]
  {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {D : ClassicalData Λ B α G}
  {dr : ∀ W, lieAlgebra G →ₗ[ℂ] Module.End ℂ (D.V W)} {r : lieAlgebra G ⊗[ℂ] lieAlgebra G}
  (hS : Γ.IsOrientation S)

/-- The reduction of a product of two entries. -/
theorem reductionHom_gaMul (g : S → G) (e f : S) (W W' : HadicWeightRep Λ B α)
    (z : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') :
    (reductionHom D hS (gaMul Γ S e f W W' z)).1 g =
      constantCoeff (pairVal D (g e) (g f) W W' z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Subalgebra.coe_add, Pi.add_apply, ha, hb]
  | tmul a b =>
    induction a using TensorProduct.induction_on with
    | zero => simp [TensorProduct.zero_tmul]
    | add a a' ha ha' =>
      simp only [TensorProduct.add_tmul, map_add, Subalgebra.coe_add, Pi.add_apply, ha, ha']
    | tmul φ v =>
      induction b using TensorProduct.induction_on with
      | zero => simp [TensorProduct.tmul_zero]
      | add b b' hb hb' =>
        simp only [TensorProduct.tmul_add, map_add, Subalgebra.coe_add, Pi.add_apply, hb, hb']
      | tmul ψ w =>
        rw [gaMul_tmul, map_mul]
        exact (congrArg₂ (· * ·) (reductionHom_freeEntry D hS g e W φ v)
          (reductionHom_freeEntry D hS g f W' ψ w)).trans (map_mul constantCoeff _ _).symm

omit [Fintype S] [DecidableEq S] [Finite V] [Finite H] in
/-- The derivatives of the two factors exchanged. -/
theorem pairDeriv_comm (a b : Bool) (g h : G) {W W' : HadicWeightRep Λ B α}
    (φ : (dual W).M) (v : W.M) (ψ : (dual W').M) (w : W'.M)
    (t : lieAlgebra G ⊗[ℂ] lieAlgebra G) :
    pairDeriv D dr b a h g ψ w φ v (TensorProduct.comm ℂ _ _ t) =
      pairDeriv D dr a b g h φ v ψ w t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [pairDeriv, mul_comm]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The sum over a list of crossings of `r₂₁` on the derivatives. -/
def crossSum (D : ClassicalData Λ B α G) (dr : ∀ W, lieAlgebra G →ₗ[ℂ] Module.End ℂ (D.V W))
    (t : lieAlgebra G ⊗[ℂ] lieAlgebra G) (g h : G) {W W' : HadicWeightRep Λ B α}
    (φ : (dual W).M) (v : W.M) (ψ : (dual W').M) (w : W'.M) (l : List (Bool × Bool)) : ℂ :=
  (l.map fun p => pairDeriv D dr p.1 p.2 g h φ v ψ w t).sum

omit [Fintype S] [DecidableEq S] [Finite V] [Finite H] in
theorem crossSum_swap (g h : G) {W W' : HadicWeightRep Λ B α} (φ : (dual W).M) (v : W.M)
    (ψ : (dual W').M) (w : W'.M) (l : List (Bool × Bool)) :
    crossSum D dr (TensorProduct.comm ℂ _ _ r) h g ψ w φ v l =
      crossSum D dr r g h φ v ψ w (l.map Prod.swap) := by
  rw [crossSum, crossSum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  exact pairDeriv_comm p.2 p.1 g h φ v ψ w r

/-- The commutator of entries of two edges. -/
theorem exists_commutator_ne (hD : D.IsFirstOrder dr r) (g : S → G) {e f : S} (hef : e ≠ f)
    {W W' : HadicWeightRep Λ B α} (φ : (dual W).M) (v : W.M) (ψ : (dual W').M) (w : W'.M) :
    ∃ c, gaEntry Γ S e W (φ ⊗ₜ[ℂ⟦X⟧] v) * gaEntry Γ S f W' (ψ ⊗ₜ[ℂ⟦X⟧] w) -
          gaEntry Γ S f W' (ψ ⊗ₜ[ℂ⟦X⟧] w) * gaEntry Γ S e W (φ ⊗ₜ[ℂ⟦X⟧] v) =
        (X : ℂ⟦X⟧) • c ∧
      (reductionHom D hS c).1 g =
        crossSum D dr r (g e) (g f) φ v ψ w ((Γ.crossingList f.1 e.1).map Prod.swap) -
          crossSum D dr (TensorProduct.comm ℂ _ _ r) (g e) (g f) φ v ψ w
            (Γ.crossingList e.1 f.1) := by
  obtain ⟨ρ, hρ, hval⟩ := exists_reorder_first_order Γ hD e.1 f.1 (g e) (g f) φ v ψ w
  obtain ⟨ρ', hρ', hval'⟩ := exists_reorder_first_order Γ hD f.1 e.1 (g f) (g e) ψ w φ v
  refine ⟨gaMul Γ S f e W' W ρ' - gaMul Γ S e f W W' ρ, ?_, ?_⟩
  · have hx := gaMul_exchange Γ S hef W W' (φ ⊗ₜ[ℂ⟦X⟧] v) (ψ ⊗ₜ[ℂ⟦X⟧] w)
    rw [hρ, hρ', map_add, map_smul, map_add, map_smul, gaMul_tmul, gaMul_tmul] at hx
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, hx, add_comm]
  · rw [map_sub, Subalgebra.coe_sub, Pi.sub_apply, reductionHom_gaMul, reductionHom_gaMul, hval,
      hval', ← crossSum_swap]
    rfl

/-- The commutator of entries of one edge. -/
theorem exists_commutator_self (hD : D.IsFirstOrder dr r) (g : S → G) (e : S)
    {W W' : HadicWeightRep Λ B α} (φ : (dual W).M) (v : W.M) (ψ : (dual W').M) (w : W'.M) :
    ∃ c, gaEntry Γ S e W (φ ⊗ₜ[ℂ⟦X⟧] v) * gaEntry Γ S e W' (ψ ⊗ₜ[ℂ⟦X⟧] w) -
          gaEntry Γ S e W' (ψ ⊗ₜ[ℂ⟦X⟧] w) * gaEntry Γ S e W (φ ⊗ₜ[ℂ⟦X⟧] v) =
        (X : ℂ⟦X⟧) • c ∧
      (reductionHom D hS c).1 g =
        pairDeriv D dr false false (g e) (g e) φ v ψ w r -
            pairDeriv D dr true true (g e) (g e) φ v ψ w r +
          (crossSum D dr r (g e) (g e) φ v ψ w ((Γ.crossingList e.1 e.1).map Prod.swap) -
            crossSum D dr (TensorProduct.comm ℂ _ _ r) (g e) (g e) φ v ψ w
              (Γ.crossingList e.1 e.1)) := by
  let φ₁ : Module.Dual ℂ⟦X⟧ W.M := φ
  let ψ₁ : Module.Dual ℂ⟦X⟧ W'.M := ψ
  obtain ⟨ρ, hρ, hval⟩ := exists_reorder_first_order Γ hD e.1 e.1 (g e) (g e) φ v ψ w
  obtain ⟨ρ', hρ', hval'⟩ := exists_reorder_first_order Γ hD e.1 e.1 (g e) (g e) ψ w φ v
  choose ζ hζ hζval using hD.braiding W W'
  let Ψ : Module.Dual ℂ⟦X⟧ (W' ⊗ W).M :=
    TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M (ψ₁ ⊗ₜ[ℂ⟦X⟧] φ₁)
  let Φ : Module.Dual ℂ⟦X⟧ (W ⊗ W').M :=
    TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ₁ ⊗ₜ[ℂ⟦X⟧] ψ₁)
  let F := LinearMap.dualMap (β_ W W').hom.hom Ψ
  have hF : ∀ (a : W.M) (b : W'.M), F (a ⊗ₜ[ℂ⟦X⟧] b) = Φ (a ⊗ₜ[ℂ⟦X⟧] b) +
      X * TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M (ψ₁ ⊗ₜ[ℂ⟦X⟧] φ₁) (ζ a b) := fun a b => by
    refine (congrArg Ψ (hζ a b)).trans ?_
    refine (map_add (TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M (ψ₁ ⊗ₜ[ℂ⟦X⟧] φ₁)) _ _).trans ?_
    rw [map_smul, smul_eq_mul]
    exact congrArg (· + _) (mul_comm (ψ₁ b) (φ₁ a))
  obtain ⟨χ, hχ⟩ := exists_dual_eq_smul (F - Φ) fun c => by
    revert c
    intro (c : W.M ⊗[ℂ⟦X⟧] W'.M)
    induction c using TensorProduct.induction_on with
    | zero => erw [map_zero, map_zero]
    | add a b ha hb => erw [map_add, map_add, ha, hb, add_zero]
    | tmul a b =>
      erw [LinearMap.sub_apply, hF a b, add_sub_cancel_left]
      rw [map_mul, constantCoeff_X, zero_mul]
  have hχval : ∀ (a : W.M) (b : W'.M), constantCoeff (χ (a ⊗ₜ[ℂ⟦X⟧] b)) =
      TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
        (D.formRed W φ₁ ∘ₗ (dr W).flip (D.π W a))
        (D.formRed W' ψ₁ ∘ₗ (dr W').flip (D.π W' b))) r := fun a b => by
    have h1 : (F - Φ) (a ⊗ₜ[ℂ⟦X⟧] b) = (X : ℂ⟦X⟧) * χ (a ⊗ₜ[ℂ⟦X⟧] b) :=
      LinearMap.congr_fun hχ (a ⊗ₜ[ℂ⟦X⟧] b)
    erw [LinearMap.sub_apply, hF a b, add_sub_cancel_left] at h1
    rw [← mul_left_cancel₀ X_ne_zero h1]
    exact hζval a b φ₁ ψ₁
  have key : gaEntry Γ S e (W ⊗ W') (Φ ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w)) +
      (X : ℂ⟦X⟧) • gaEntry Γ S e (W ⊗ W') (χ ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w)) =
        gaEntry Γ S e (W' ⊗ W) (Ψ ⊗ₜ[ℂ⟦X⟧] (w ⊗ₜ[ℂ⟦X⟧] v)) +
          (X : ℂ⟦X⟧) • gaEntry Γ S e (W' ⊗ W) (Ψ ⊗ₜ[ℂ⟦X⟧] ζ v w) := by
    let L := gaEntry Γ S e (W ⊗ W') ∘ₗ
      (TensorProduct.mk ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ (W ⊗ W').M) (W ⊗ W').M).flip (v ⊗ₜ[ℂ⟦X⟧] w)
    let L' := gaEntry Γ S e (W' ⊗ W) ∘ₗ
      TensorProduct.mk ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ (W' ⊗ W).M) (W' ⊗ W).M Ψ
    change L Φ + (X : ℂ⟦X⟧) • L χ = L' _ + (X : ℂ⟦X⟧) • L' _
    rw [← map_smul, ← map_add, ← hχ, add_sub_cancel]
    refine (gaEntry_natural Γ S e (β_ W W').hom Ψ (v ⊗ₜ[ℂ⟦X⟧] w)).trans ?_
    refine Eq.trans ?_ (congrArg (L' (w ⊗ₜ[ℂ⟦X⟧] v) + ·) (map_smul L' (X : ℂ⟦X⟧) (ζ v w)))
    refine Eq.trans ?_ (map_add L' _ _)
    exact congrArg L' (hζ v w)
  refine ⟨gaEntry Γ S e (W' ⊗ W) (Ψ ⊗ₜ[ℂ⟦X⟧] ζ v w) -
      gaEntry Γ S e (W ⊗ W') (χ ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w)) +
        (gaMul Γ S e e W' W ρ' - gaMul Γ S e e W W' ρ), ?_, ?_⟩
  · have h1 := gaMul_self Γ S e W W' φ₁ v ψ₁ w
    have h2 := gaMul_self Γ S e W' W ψ₁ w φ₁ v
    rw [hρ, map_add, map_smul, gaMul_tmul] at h1
    rw [hρ', map_add, map_smul, gaMul_tmul] at h2
    rw [eq_sub_of_add_eq h1, eq_sub_of_add_eq h2]
    rw [smul_add, smul_sub, smul_sub, eq_sub_of_add_eq key]
    abel
  · have hχE : (reductionHom D hS
        (gaEntry Γ S e (W ⊗ W') (χ ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w)))).1 g =
        pairDeriv D dr true true (g e) (g e) φ v ψ w r := by
      refine (reductionHom_freeEntry D hS g e (W ⊗ W') χ (v ⊗ₜ[ℂ⟦X⟧] w)).trans ?_
      refine ((D.dual_congr χ (D.π_lift_tmul (g e) W W' v w)).trans (hχval _ _)).trans ?_
      refine LinearMap.congr_fun (TensorProduct.ext' fun p q => ?_) r
      simp [pairDeriv, endDeriv, D.π_lift, φ₁, ψ₁]
    have hζE : (reductionHom D hS (gaEntry Γ S e (W' ⊗ W) (Ψ ⊗ₜ[ℂ⟦X⟧] ζ v w))).1 g =
        pairDeriv D dr false false (g e) (g e) φ v ψ w r := by
      refine (reductionHom_freeEntry D hS g e (W' ⊗ W) Ψ (ζ v w)).trans ?_
      have hlift : ∀ z : W'.M ⊗[ℂ⟦X⟧] W.M, constantCoeff (Ψ (D.lift (g e) (W' ⊗ W) z)) =
          constantCoeff (TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M
            ((ψ₁ ∘ₗ D.lift (g e) W') ⊗ₜ[ℂ⟦X⟧] (φ₁ ∘ₗ D.lift (g e) W)) z) := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => erw [map_zero, map_zero]
        | add a b ha hb => erw [map_add, map_add, map_add, map_add, map_add, ha, hb]
        | tmul a b => exact D.dual_congr Ψ (D.π_lift_tmul (g e) W' W a b)
      refine ((hlift _).trans (hζval v w (φ₁ ∘ₗ D.lift (g e) W) (ψ₁ ∘ₗ D.lift (g e) W'))).trans ?_
      refine LinearMap.congr_fun (TensorProduct.ext' fun p q => ?_) r
      exact congrArg₂ (· * ·) (formRed_end_src D dr (g e) φ₁ v p)
        (formRed_end_src D dr (g e) ψ₁ w q)
    rw [map_add, map_sub, map_sub, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_sub,
      Pi.add_apply, Pi.sub_apply, Pi.sub_apply, hχE, hζE, reductionHom_gaMul, reductionHom_gaMul,
      hval, hval', ← crossSum_swap]
    rfl

section Coupling

variable (Γ) in
omit [DecidableEq S] [Fintype S] in
/-- The members of the list of crossings. -/
theorem mem_crossingList {e f : H} {p : Bool × Bool} :
    p ∈ Γ.crossingList e f ↔ Γ.Before (Γ.edgeEnd f p.2) (Γ.edgeEnd e p.1) ∨
      (p.2 = true ∧ Γ.edgeEnd f p.2 = Γ.edgeEnd e p.1) := by
  classical
  obtain ⟨a, b⟩ := p
  simp only [CiliatedGraph.crossingList, List.mem_flatMap, List.mem_map, List.mem_filter,
    Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨b', -, a', ⟨-, h⟩, rfl, rfl⟩
    exact h
  · intro h
    exact ⟨b, by split <;> cases b <;> simp, a, ⟨by split <;> cases a <;> simp, h⟩, rfl, rfl⟩

variable (Γ) in
omit [DecidableEq S] [Fintype S] in
theorem nodup_crossingList (e f : H) : (Γ.crossingList e f).Nodup := by
  classical
  simp only [CiliatedGraph.crossingList]
  refine List.nodup_flatMap.2 ⟨fun b _ => List.Nodup.map (fun a a' h => (Prod.mk.inj h).1)
    (List.Nodup.filter _ (by split <;> decide)), ?_⟩
  refine (show List.Nodup _ by split <;> decide : List.Nodup (if Γ.Before (Γ.edgeEnd f false)
    (Γ.edgeEnd f true) then [true, false] else [false, true])).imp fun {b b'} hbb p hp hp' => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
  obtain ⟨a', -, h⟩ := List.mem_map.1 hp'
  exact hbb (Prod.mk.inj h).2.symm

theorem list_sum_eq_sum_ite {l : List (Bool × Bool)} (hl : l.Nodup) (F : Bool × Bool → ℂ) :
    (l.map F).sum = ∑ p, if p ∈ l then F p else 0 := by
  rw [← List.sum_toFinset F hl, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

open Classical in
/-- **The commutator of two entries** is the coupling on the derivatives at their ends, for a
tensor `r` whose symmetric part is invariant. -/
theorem exists_commutator (hD : D.IsFirstOrder dr r)
    (hinv : ∀ (h : G) (W W' : HadicWeightRep Λ B α) (φ : (dual W).M) (v : W.M)
      (ψ : (dual W').M) (w : W'.M),
        pairDeriv D dr true true h h φ v ψ w (r + TensorProduct.comm ℂ _ _ r) =
          pairDeriv D dr false false h h φ v ψ w (r + TensorProduct.comm ℂ _ _ r))
    (g : S → G) (e f : S) {W W' : HadicWeightRep Λ B α} (φ : (dual W).M) (v : W.M)
    (ψ : (dual W').M) (w : W'.M) :
    ∃ c, gaEntry Γ S e W (φ ⊗ₜ[ℂ⟦X⟧] v) * gaEntry Γ S f W' (ψ ⊗ₜ[ℂ⟦X⟧] w) -
          gaEntry Γ S f W' (ψ ⊗ₜ[ℂ⟦X⟧] w) * gaEntry Γ S e W (φ ⊗ₜ[ℂ⟦X⟧] v) =
        (X : ℂ⟦X⟧) • c ∧
      (reductionHom D hS c).1 g = ∑ a : Bool, ∑ b : Bool,
        pairDeriv D dr a b (g e) (g f) φ v ψ w
          (Γ.coupling G r (Γ.edgeEnd e.1 a) (Γ.edgeEnd f.1 b)) := by
  let P := fun a b => pairDeriv D dr a b (g e) (g f) φ v ψ w
  let r' := TensorProduct.comm ℂ _ _ r
  have hsum : crossSum D dr r (g e) (g f) φ v ψ w ((Γ.crossingList f.1 e.1).map Prod.swap) -
      crossSum D dr r' (g e) (g f) φ v ψ w (Γ.crossingList e.1 f.1) =
        ∑ a : Bool, ∑ b : Bool,
          ((if Γ.Before (Γ.edgeEnd e.1 a) (Γ.edgeEnd f.1 b) ∨
              (a = true ∧ Γ.edgeEnd e.1 a = Γ.edgeEnd f.1 b) then P a b r else 0) -
            if Γ.Before (Γ.edgeEnd f.1 b) (Γ.edgeEnd e.1 a) ∨
              (b = true ∧ Γ.edgeEnd f.1 b = Γ.edgeEnd e.1 a) then P a b r' else 0) := by
    rw [crossSum, crossSum,
        list_sum_eq_sum_ite ((nodup_crossingList Γ _ _).map Prod.swap_injective),
      list_sum_eq_sum_ite (nodup_crossingList Γ _ _), ← Finset.sum_sub_distrib,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    refine congrArg₂ (· - ·) (if_congr ?_ rfl rfl) (if_congr (mem_crossingList Γ) rfl rfl)
    rw [← mem_crossingList Γ (e := f.1) (f := e.1) (p := (b, a))]
    exact ⟨fun h => by obtain ⟨q, hq, hqe⟩ := List.mem_map.1 h; rwa [← show q = (b, a) from
      Prod.swap_injective hqe], fun h => List.mem_map.2 ⟨(b, a), h, rfl⟩⟩
  by_cases hef : e = f
  · subst hef
    obtain ⟨c, hc, hv⟩ := exists_commutator_self hS hD g e φ v ψ w
    refine ⟨c, hc, ?_⟩
    rw [hv, hsum]
    have hne : Γ.edgeEnd e.1 false ≠ Γ.edgeEnd e.1 true := fun h => Γ.flip_ne e.1 h.symm
    have hi := hinv (g e) W W' φ v ψ w
    simp only [map_add] at hi
    simp only [Fintype.sum_bool, CiliatedGraph.coupling, hne, hne.symm, before_irrefl, P, r',
      if_false, if_true, false_or, and_true, and_false, or_false, sub_zero, map_smul, map_sub,
      smul_eq_mul, Bool.false_eq_true, false_and]
    by_cases h1 : Γ.Before (Γ.edgeEnd e.1 false) (Γ.edgeEnd e.1 true)
    · have h2 := before_asymm h1
      simp only [h1, h2, if_true, if_false, map_neg]
      linear_combination (-(1 / 2 : ℂ)) * hi
    · by_cases h2 : Γ.Before (Γ.edgeEnd e.1 true) (Γ.edgeEnd e.1 false)
      · simp only [h1, h2, if_true, if_false, map_neg]
        linear_combination (-(1 / 2 : ℂ)) * hi
      · simp only [h1, h2, if_false, map_zero]
        linear_combination (-(1 / 2 : ℂ)) * hi
  · obtain ⟨c, hc, hv⟩ := exists_commutator_ne hS hD g hef φ v ψ w
    refine ⟨c, hc, hv.trans (hsum.trans ?_)⟩
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hne : Γ.edgeEnd e.1 a ≠ Γ.edgeEnd f.1 b := fun h =>
      hef (congrArg Prod.fst (legEnd_injective hS (a₁ := (e, a)) (a₂ := (f, b)) h))
    simp only [CiliatedGraph.coupling, hne, hne.symm, and_false, or_false, if_false, P, r']
    by_cases h1 : Γ.Before (Γ.edgeEnd e.1 a) (Γ.edgeEnd f.1 b)
    · simp only [h1, before_asymm h1, if_true, if_false, sub_zero]
    · by_cases h2 : Γ.Before (Γ.edgeEnd f.1 b) (Γ.edgeEnd e.1 a)
      · simp only [h1, h2, if_true, if_false, map_neg, zero_sub]
      · simp only [h1, h2, if_false, map_zero, sub_zero]

end Coupling

end FockRoslyModel
