/-
The kernel of the reduction of the graph algebra.
-/
import Canon.Lemmas.FockRosly.GraphMod

/-!
# The kernel of the reduction

Modulo `X` every element of the graph algebra is a sum of products of one entry for each edge.
If such a sum has zero value everywhere then it is zero: the vectors of the entries of one edge
are images of one vector, which a morphism projects to the span of its orbit, and the forms of
that edge then vanish on the orbit.

* `IsMon`: the sums of products over a list of edges.
* `eq_zero_of_isMon`: the vanishing.
* `reductionHom_eq_zero_iff`: the kernel of the reduction is the multiples of `X`.
* `mem_powIdeal_of_X_smul_eq_zero`: the torsion is divisible by every power of `X`.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep
  TensorProduct Combinatorics LinearAlgebraicGroup

open Combinatorics.CiliatedGraph (EntrySpace freeEntry RelationAlgebra)

namespace FockRoslyModel

variable {V H : Type} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {S : Set H}
  {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]

variable (Γ) in
/-- An entry of the edge `e` modulo `X`. -/
def modEntry (e : S) (a : Σ W : HadicWeightRep Λ B α, Module.Dual ℂ⟦X⟧ W.M × W.M) :
    gaMod (Λ := Λ) (B := B) (α := α) Γ S :=
  modMap (gaEntry Γ S e a.1 (a.2.1 ⊗ₜ[ℂ⟦X⟧] a.2.2))

/-- A scalar modulo `X`. -/
def modScalar (r : ℂ⟦X⟧) : gaMod (Λ := Λ) (B := B) (α := α) Γ S :=
  modMap (algebraMap ℂ⟦X⟧ _ r)

theorem modScalar_comm (r : ℂ⟦X⟧) (x : gaMod (Λ := Λ) (B := B) (α := α) Γ S) :
    modScalar r * x = x * modScalar r := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  change modMap (algebraMap ℂ⟦X⟧ _ r) * modMap s = modMap s * modMap (algebraMap ℂ⟦X⟧ _ r)
  rw [← map_mul, ← map_mul, Algebra.commutes]

variable (Γ) in
/-- The sums of products, modulo `X`, of one entry for each edge of a list. -/
def IsMon : List S → gaMod (Λ := Λ) (B := B) (α := α) Γ S → Prop
  | [], x => ∃ r, x = modScalar r
  | e :: L, x => ∃ l : List ((Σ W : HadicWeightRep Λ B α, Module.Dual ℂ⟦X⟧ W.M × W.M) ×
      gaMod (Λ := Λ) (B := B) (α := α) Γ S),
    (∀ a ∈ l, IsMon L a.2) ∧ x = (l.map fun a => modEntry Γ e a.1 * a.2).sum

theorem isMon_zero : ∀ L : List S, IsMon (Λ := Λ) (B := B) (α := α) Γ L 0
  | [] => ⟨0, by rw [modScalar, map_zero, map_zero]⟩
  | _ :: _ => ⟨[], fun _ h => absurd h List.not_mem_nil, rfl⟩

theorem isMon_add : ∀ (L : List S) {x y : gaMod (Λ := Λ) (B := B) (α := α) Γ S},
    IsMon Γ L x → IsMon Γ L y → IsMon Γ L (x + y)
  | [], _, _, ⟨r, hr⟩, ⟨r', hr'⟩ =>
    ⟨r + r', by rw [hr, hr', modScalar, modScalar, modScalar, map_add, map_add]⟩
  | _ :: _, _, _, ⟨l, hl, hx⟩, ⟨l', hl', hy⟩ =>
    ⟨l ++ l', fun a ha => (List.mem_append.1 ha).elim (hl a) (hl' a), by
      rw [hx, hy, List.map_append, List.sum_append]⟩

theorem isMon_sum (L : List S) {κ : Type*} (l : List κ)
    {f : κ → gaMod (Λ := Λ) (B := B) (α := α) Γ S} (h : ∀ a ∈ l, IsMon Γ L (f a)) :
    IsMon Γ L (l.map f).sum := by
  induction l with
  | nil => exact isMon_zero L
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact isMon_add L (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The entry in the trivial representation at the unit is one. -/
theorem modEntry_trivial (e : S) :
    modEntry (Λ := Λ) (B := B) (α := α) Γ e
      ⟨trivial Λ B α, ((LinearMap.id : ℂ⟦X⟧ →ₗ[ℂ⟦X⟧] ℂ⟦X⟧), (1 : ℂ⟦X⟧))⟩ = 1 := by
  rw [modEntry, gaEntry_trivial]
  exact (congrArg modMap (map_one (algebraMap ℂ⟦X⟧ _))).trans (map_one modMap)

theorem isMon_one : ∀ L : List S, IsMon (Λ := Λ) (B := B) (α := α) Γ L 1
  | [] => ⟨1, by rw [modScalar, map_one, map_one]⟩
  | e :: L => ⟨[(⟨trivial Λ B α, ((LinearMap.id : ℂ⟦X⟧ →ₗ[ℂ⟦X⟧] ℂ⟦X⟧), (1 : ℂ⟦X⟧))⟩, 1)],
      fun a ha => by rw [List.mem_singleton.1 ha]; exact isMon_one L, by
      simp [modEntry_trivial]⟩

theorem isMon_scalar_mul : ∀ (L : List S) (r : ℂ⟦X⟧)
    {x : gaMod (Λ := Λ) (B := B) (α := α) Γ S}, IsMon Γ L x → IsMon Γ L (modScalar r * x)
  | [], r, _, ⟨r', hr⟩ => ⟨r * r', by rw [hr, modScalar, modScalar, modScalar, map_mul, map_mul]⟩
  | e :: L, r, _, ⟨l, hl, hx⟩ => by
    refine ⟨l.map fun a => (a.1, modScalar r * a.2), fun a ha => ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact isMon_scalar_mul L r (hl b hb)
    · rw [hx, ← List.sum_map_mul_left, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
      simp only [Function.comp_apply]
      rw [← mul_assoc, modScalar_comm, mul_assoc]

theorem isMon_mul (hflat : FlatCrossings Λ B α) : ∀ (L : List S)
    {x y : gaMod (Λ := Λ) (B := B) (α := α) Γ S}, IsMon Γ L x → IsMon Γ L y → IsMon Γ L (x * y)
  | [], _, _, ⟨r, hr⟩, hy => by rw [hr]; exact isMon_scalar_mul [] r hy
  | e :: L, _, _, ⟨l, hl, hx⟩, ⟨l', hl', hy⟩ => by
    rw [hx, hy, ← List.sum_map_mul_right]
    refine isMon_sum (e :: L) l fun a ha => ?_
    rw [← List.sum_map_mul_left]
    refine isMon_sum (e :: L) l' fun b hb => ?_
    obtain ⟨⟨W, φ, v⟩, t⟩ := a
    obtain ⟨⟨W', ψ, w⟩, t'⟩ := b
    refine ⟨[(⟨W ⊗ W', (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ),
      v ⊗ₜ[ℂ⟦X⟧] w)⟩, t * t')], fun c hc => ?_, ?_⟩
    · rw [List.mem_singleton.1 hc]
      exact isMon_mul hflat L (hl _ ha) (hl' _ hb)
    · have hc : Commute t (modEntry Γ e ⟨W', ψ, w⟩) := by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
        exact modMap_comm hflat s _
      rw [List.map_singleton, List.sum_singleton]
      change modEntry Γ e ⟨W, φ, v⟩ * t * (modEntry Γ e ⟨W', ψ, w⟩ * t') = _
      rw [hc.mul_mul_mul_comm]
      refine congrArg (· * (t * t')) ?_
      exact modMap_mul_self hflat e W W' φ v ψ w

theorem isMon_entry : ∀ {L : List S} {e : S}, e ∈ L →
    ∀ a : Σ W : HadicWeightRep Λ B α, Module.Dual ℂ⟦X⟧ W.M × W.M,
      IsMon Γ L (modEntry Γ e a)
  | e' :: L, e, he, a => by
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨[(a, 1)], fun c hc => by rw [List.mem_singleton.1 hc]; exact isMon_one L, by simp⟩
    · exact ⟨[(⟨trivial Λ B α, ((LinearMap.id : ℂ⟦X⟧ →ₗ[ℂ⟦X⟧] ℂ⟦X⟧), (1 : ℂ⟦X⟧))⟩,
        modEntry Γ e a)], fun c hc => by rw [List.mem_singleton.1 hc]; exact isMon_entry he a, by
        simp [modEntry_trivial]⟩

/-- Every element is a sum of products of one entry for each edge. -/
theorem isMon_all (hflat : FlatCrossings Λ B α) {L : List S} (hL : ∀ e, e ∈ L)
    (s : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) : IsMon Γ L (modMap s) := by
  induction s using graphAlgebra_induction with
  | hC r =>
    have h := isMon_scalar_mul L r (isMon_one (Λ := Λ) (B := B) (α := α) (Γ := Γ) L)
    rwa [mul_one] at h
  | he e W φ v => exact isMon_entry (hL e) ⟨W, φ, v⟩
  | ha a b iha ihb => rw [map_add]; exact isMon_add L iha ihb
  | hm a b iha ihb => rw [map_mul]; exact isMon_mul hflat L iha ihb

variable [DecidableEq S] [Fintype S] {n : Type} [Fintype n] [DecidableEq n]
  {G : Subgroup (GL n ℂ)} (D : ClassicalData Λ B α G) (hS : Γ.IsOrientation S)

/-- The value of the graph algebra modulo `X` at a family of elements of the group. -/
def valAt (g : S → G) : gaMod (Λ := Λ) (B := B) (α := α) Γ S →+* ℂ :=
  Ideal.Quotient.lift _ (Red.toComplex.comp (pointHom D hS g).toRingHom) fun s hs => by
    obtain ⟨t, rfl⟩ := (Hadic.mem_powIdeal ℂ _).1 hs
    change Red.toComplex (pointHom D hS g ((X ^ 1 : ℂ⟦X⟧) • t)) = 0
    rw [map_smul, Algebra.smul_def, pow_one, Red.algebraMap_X, zero_mul, map_zero]

theorem valAt_modScalar (g : S → G) (r : ℂ⟦X⟧) :
    valAt D hS g (modScalar r) = constantCoeff r := by
  change Red.toComplex (pointHom D hS g (algebraMap ℂ⟦X⟧ _ r)) = _
  rw [AlgHom.commutes, Red.toComplex_algebraMap]

theorem valAt_modEntry (g : S → G) (e : S)
    (a : Σ W : HadicWeightRep Λ B α, Module.Dual ℂ⟦X⟧ W.M × W.M) :
    valAt D hS g (modEntry Γ e a) = constantCoeff (a.2.1 (D.lift (g e) a.1 a.2.2)) :=
  pointHom_freeEntry D hS g e a.1 a.2.1 a.2.2

/-- The value of a sum of products does not depend on the other edges. -/
theorem valAt_update {e : S} (h : G) : ∀ {L : List S}, e ∉ L →
    ∀ {x : gaMod (Λ := Λ) (B := B) (α := α) Γ S}, IsMon Γ L x → ∀ g : S → G,
      valAt D hS (Function.update g e h) x = valAt D hS g x
  | [], _, _, ⟨r, hr⟩, g => by rw [hr, valAt_modScalar, valAt_modScalar]
  | e' :: L, he, _, ⟨l, hl, hx⟩, g => by
    rw [List.mem_cons, not_or] at he
    rw [hx, map_list_sum, map_list_sum, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    simp only [Function.comp_apply, map_mul, valAt_modEntry,
      Function.update_of_ne (Ne.symm he.1), valAt_update h he.2 (hl a ha) g]

omit [DecidableEq S] [Fintype S] in
/-- Modulo `X` an entry depends on the vector modulo `X` alone. -/
theorem modEntry_congr {W : HadicWeightRep Λ B α} (e : S) (φ : Module.Dual ℂ⟦X⟧ W.M)
    {v v' : W.M} (h : D.π W v = D.π W v') :
    modEntry Γ e ⟨W, φ, v⟩ = modEntry Γ e ⟨W, φ, v'⟩ := by
  obtain ⟨w, rfl⟩ := D.exists_of_π_eq h
  exact modMap_map_add_smul
    (gaEntry Γ S e W ∘ₗ TensorProduct.mk ℂ⟦X⟧ (dual W).M W.M φ) v' w

omit [DecidableEq S] [Fintype S] in
/-- An entry expanded in the dual of a basis of the representation. -/
theorem modEntry_expand {W : HadicWeightRep Λ B α} (e : S) (Φ : Module.Dual ℂ⟦X⟧ W.M) (u : W.M) :
    modEntry Γ e ⟨W, Φ, u⟩ =
        ((Finset.univ : Finset (Module.Free.ChooseBasisIndex ℂ⟦X⟧ W.M)).toList.map
      fun i => modEntry Γ e ⟨W, (Module.Free.chooseBasis ℂ⟦X⟧ W.M).coord i, u⟩ *
        modScalar (Φ (Module.Free.chooseBasis ℂ⟦X⟧ W.M i))).sum := by
  let b := Module.Free.chooseBasis ℂ⟦X⟧ W.M
  let F : Module.Dual ℂ⟦X⟧ W.M →ₗ[ℂ⟦X⟧] RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S :=
    gaEntry Γ S e W ∘ₗ (TensorProduct.mk ℂ⟦X⟧ (dual W).M W.M).flip u
  rw [Finset.sum_map_toList]
  change modMap (F Φ) = ∑ i, modMap (F (b.coord i)) * modMap (algebraMap ℂ⟦X⟧ _ (Φ (b i)))
  conv_lhs => rw [← b.sum_dual_apply_smul_coord Φ]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Algebra.smul_def, Algebra.commutes, map_mul]

/-- A sum of products with value zero everywhere is zero. -/
theorem eq_zero_of_isMon : ∀ {L : List S}, L.Nodup →
    ∀ {x : gaMod (Λ := Λ) (B := B) (α := α) Γ S}, IsMon Γ L x →
      (∀ g, valAt D hS g x = 0) → x = 0
  | [], _, _, ⟨r, hr⟩, hval => by
    have h := hval fun _ => 1
    rw [hr, valAt_modScalar] at h
    obtain ⟨r', rfl⟩ := X_dvd_iff.2 h
    rw [hr, modScalar, map_mul, Algebra.commutes, ← Algebra.commutes, ← Algebra.smul_def,
      modMap_smul_X]
  | e :: L, hnd, x, ⟨l, hl, hx⟩, hval => by
    obtain ⟨heL, hndL⟩ := List.nodup_cons.1 hnd
    let toVec : (Σ W : HadicWeightRep Λ B α, Module.Dual ℂ⟦X⟧ W.M × W.M) ×
        gaMod (Λ := Λ) (B := B) (α := α) Γ S → Σ W : HadicWeightRep Λ B α, W.M :=
      fun a => ⟨a.1.1, a.1.2.2⟩
    have hfam := D.exists_family (l.map toVec)
    obtain ⟨W, u, hu⟩ := hfam
    let U : Submodule ℂ (D.V W) := Submodule.span ℂ (Set.range fun g : G => D.R W g (D.π W u))
    have hU : ∀ g, ∀ y ∈ U, D.R W g y ∈ U := fun g y hy => by
      refine (Submodule.span_le.2 ?_ : U ≤ U.comap (D.R W g)) hy
      rintro _ ⟨g', rfl⟩
      refine Submodule.subset_span ⟨g * g', ?_⟩
      simp only [map_mul]
      rfl
    obtain ⟨f, hf, hf'⟩ := D.exists_projection W U hU
    have hfu : D.π W (f.hom u) = D.π W u :=
      hf' u (Submodule.subset_span ⟨1, by simp only [map_one]; rfl⟩)
    have hq : ∀ a : {a // a ∈ l}, ∃ q : W ⟶ a.1.1.1,
        D.π a.1.1.1 (q.hom u) = D.π a.1.1.1 a.1.1.2.2 :=
      fun a => hu ⟨a.1.1.1, a.1.1.2.2⟩ (List.mem_map.2 ⟨a.1, a.2, rfl⟩)
    choose q hq using hq
    let b := Module.Free.chooseBasis ℂ⟦X⟧ W.M
    let Φ : {a // a ∈ l} → Module.Dual ℂ⟦X⟧ W.M := fun a =>
      LinearMap.dualMap f.hom (LinearMap.dualMap (q a).hom a.1.1.2.1)
    have hE : ∀ a : {a // a ∈ l}, modEntry Γ e a.1.1 = modEntry Γ e ⟨W, Φ a, u⟩ := fun a =>
      ((modEntry_congr D e a.1.1.2.1 (hq a)).symm.trans
        (congrArg modMap (gaEntry_natural Γ S e (q a) a.1.1.2.1 u).symm)).trans
        ((modEntry_congr D e _ hfu).symm.trans
          (congrArg modMap (gaEntry_natural Γ S e f _ u).symm))
    let T : Module.Free.ChooseBasisIndex ℂ⟦X⟧ W.M → gaMod (Λ := Λ) (B := B) (α := α) Γ S :=
      fun i => (l.attach.map fun a => modScalar (Φ a (b i)) * a.1.2).sum
    have hT : ∀ i, IsMon Γ L (T i) := fun i =>
      isMon_sum L _ fun a _ => isMon_scalar_mul L _ (hl a.1 a.2)
    have hxT : x = ∑ i, modEntry Γ e ⟨W, b.coord i, u⟩ * T i := by
      rw [hx, ← List.attach_map_val (l := l) (f := fun a => modEntry Γ e a.1 * a.2)]
      simp only [T, ← List.sum_map_mul_left]
      have hswap : ∀ (l' : List {a // a ∈ l}),
          (l'.map fun a => modEntry Γ e a.1.1 * a.1.2).sum = ∑ i,
            (l'.map fun a => modEntry Γ e ⟨W, b.coord i, u⟩ *
              (modScalar (Φ a (b i)) * a.1.2)).sum := by
        intro l'
        induction l' with
        | nil => simp
        | cons a l' ih =>
          simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
          refine congrArg (· + _) ?_
          rw [hE, modEntry_expand, Finset.sum_map_toList, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      exact hswap _
    suffices h0 : ∀ i, T i = 0 by
      rw [hxT]
      exact Finset.sum_eq_zero fun i _ => by rw [h0, mul_zero]
    intro i
    refine eq_zero_of_isMon hndL (hT i) fun g => ?_
    let P' : D.V W → ℂ := fun y =>
      (l.attach.map fun a => D.formRed W (LinearMap.dualMap (q a).hom a.1.1.2.1) y *
        valAt D hS g a.1.2).sum
    have hadd : ∀ y y', P' (y + y') = P' y + P' y' := fun y y' => by
      simp only [P', map_add, add_mul, List.sum_map_add]
    have hsmul : ∀ (c : ℂ) y, P' (c • y) = c * P' y := fun c y => by
      simp only [P', map_smul, smul_eq_mul, mul_assoc, List.sum_map_mul_left]
    have hgen : ∀ h : G, P' (D.R W h (D.π W u)) = 0 := fun h => by
      have hv := hval (Function.update g e h)
      rw [hx, ← List.attach_map_val (l := l) (f := fun a => modEntry Γ e a.1 * a.2), map_list_sum,
        List.map_map] at hv
      refine Eq.trans (congrArg List.sum (List.map_congr_left fun a _ => ?_)) hv
      simp only [Function.comp_apply, map_mul, valAt_modEntry, Function.update_self]
      rw [valAt_update D hS h heL (hl a.1 a.2) g, ← D.π_lift, D.formRed_π]
      refine congrArg (· * valAt D hS g a.1.2) ?_
      refine D.dual_congr a.1.1.2.1 ?_
      rw [D.π_hom_lift (q a) h u, D.π_lift, D.π_lift, hq a]
    have hU0 : ∀ y ∈ U, P' y = 0 := fun y hy => by
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨h, rfl⟩ := hy; exact hgen h
      | zero => simp [P', List.map_const']
      | add y y' _ _ hy hy' => rw [hadd, hy, hy', add_zero]
      | smul c y _ hy => rw [hsmul, hy, mul_zero]
    have hval_i := hU0 _ (hf (b i))
    simp only [T, map_list_sum, List.map_map]
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun a _ => ?_)) hval_i
    simp only [Function.comp_apply, map_mul, valAt_modScalar, D.formRed_π]
    rfl

/-- The kernel of the reduction is the multiples of `X`. -/
theorem reductionHom_eq_zero_iff (s : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) :
    reductionHom D hS s = 0 ↔ ∃ t, (X : ℂ⟦X⟧) • t = s := by
  constructor
  · intro h
    refine modMap_eq_zero.1 (eq_zero_of_isMon D hS (Finset.nodup_toList Finset.univ)
      (isMon_all (flatCrossings D) (fun e => Finset.mem_toList.2 (Finset.mem_univ e)) s) fun g =>
          ?_)
    exact congrFun (congrArg Subtype.val h) g
  · rintro ⟨t, rfl⟩
    refine Subtype.ext (funext fun g => ?_)
    rw [reductionHom_apply, map_smul, Algebra.smul_def, Red.algebraMap_X, zero_mul, map_zero]
    rfl

include D hS in
/-- The torsion is divisible by every power of `X`. -/
theorem mem_powIdeal_of_X_smul_eq_zero (s : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S)
    (h : (X : ℂ⟦X⟧) • s = 0) (m : ℕ) : s ∈ Hadic.powIdeal ℂ _ m := by
  suffices key : ∀ (m : ℕ) (s : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) (k : ℕ),
      (X ^ k : ℂ⟦X⟧) • s = 0 → s ∈ Hadic.powIdeal ℂ _ m from
    key m s 1 (by rwa [pow_one])
  intro m
  induction m with
  | zero => exact fun s _ _ => (Hadic.mem_powIdeal ℂ _).2 ⟨s, by rw [pow_zero, one_smul]⟩
  | succ m ih =>
    intro s k hk
    obtain ⟨t, rfl⟩ := (reductionHom_eq_zero_iff D hS s).1
      (reductionHom_eq_zero_of_pow_smul D hS hk)
    obtain ⟨y, rfl⟩ := (Hadic.mem_powIdeal ℂ _).1 (ih t (k + 1) (by rwa [pow_succ, mul_smul]))
    exact (Hadic.mem_powIdeal ℂ _).2 ⟨y, by rw [pow_succ', mul_smul]⟩

end FockRoslyModel
