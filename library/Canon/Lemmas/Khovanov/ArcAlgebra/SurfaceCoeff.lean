import Canon.Khovanov.ArcAlgebra.Surface
import Canon.Lemmas.Khovanov.ArcAlgebra.LabelTensor
import Canon.Lemmas.Khovanov.ArcAlgebra.SurfaceMap

/-!
# Coefficients of surface maps

The merge-and-multiply map of a presented surface, read on labellings, is the matrix of values
`ε ((2 X) ^ g X ^ t)` over its components.  So these matrices compose as the surfaces do and are
homogeneous of the negated Euler characteristic.

## Main results

* `EdgeProduct.Presentation.evalAt_map_eq_surfaceCoeff`: the map of a presentation on labellings.
* `EdgeProduct.Presentation.sum_surfaceCoeff_comp`, `…_cylinder_left`, `…_cylinder_right`:
  composites, also next to a cylinder.
* `EdgeProduct.Presentation.degree_of_surfaceCoeff_ne_zero`: the degree of the matrix.
-/

noncomputable section

open scoped TensorProduct Classical
open Finset KhovanovArc

namespace EdgeProduct

variable {κ : Type*}

/-- A component of a graph has at most one vertex more than it has edges. -/
theorem card_joined_le [Fintype κ] (G : Multiset (κ × κ)) (u : κ) :
    (univ.filter fun v => Joined G u v).card ≤ componentEdges G u + 1 := by
  induction hn : G.card using Nat.strong_induction_on generalizing G u with
  | _ n IH =>
    by_cases hloop : ∀ e ∈ G, e.1 = e.2
    · refine le_trans (Finset.card_le_card (t := {u}) fun v hv => ?_) (by simp)
      exact Finset.mem_singleton.2
        ((Finset.mem_filter.1 hv).2.eq_of_loops fun e he _ => hloop e he)
    · push Not at hloop
      obtain ⟨⟨w, x⟩, hmem, hne⟩ := hloop
      obtain ⟨H, rfl⟩ := Multiset.exists_cons_of_mem hmem
      have hxw : x ≠ w := fun h => hne h.symm
      have main : ∀ u, u ≠ w → (univ.filter fun v => Joined ((w, x) ::ₘ H) u v).card ≤
          componentEdges ((w, x) ::ₘ H) u + 1 := by
        intro u hu
        have hIH := IH _ (by simp [← hn, contract]) (contract w x H) u rfl
        have hsub : (univ.filter fun v => Joined ((w, x) ::ₘ H) u v) ⊆
            (univ.filter fun v => Joined (contract w x H) u v) ∪
              if Joined ((w, x) ::ₘ H) w u then {w} else ∅ := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
          by_cases hvw : v = w
          · subst hvw
            have hwu : Joined ((v, x) ::ₘ H) v u := Relation.EqvGen.symm _ _ hv
            exact .inr (by rw [if_pos hwu]; simp)
          · exact .inl ((joined_contract_iff hxw hu hvw).2 hv)
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        rw [componentEdges_cons_eq_contract hxw H hu]
        split_ifs <;> simp <;> omega
      rcases eq_or_ne u w with rfl | hu
      · have hj : Joined ((u, x) ::ₘ H) u x := .rel _ _ (Multiset.mem_cons_self _ _)
        have hclass : (univ.filter fun v => Joined ((u, x) ::ₘ H) u v) =
            univ.filter fun v => Joined ((u, x) ::ₘ H) x v := by
          refine Finset.filter_congr fun v _ => ⟨fun h => hj.symm.trans _ _ _ h, hj.trans _ _ _⟩
        have hedges : componentEdges ((u, x) ::ₘ H) u = componentEdges ((u, x) ::ₘ H) x :=
          Multiset.countP_congr rfl fun e _ => propext
            ⟨fun h => h.trans _ _ _ hj, fun h => h.trans _ _ _ hj.symm⟩
        rw [hclass, hedges]
        exact main x hxw
      · exact main u hu

/-- The product along a union of graphs. -/
theorem prod_finset_sum [DecidableEq κ] {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (d : A ⊗[R] A)
    {I : Type*} (s : Finset I) (F : I → Multiset (κ × κ)) :
    prod d (∑ k ∈ s, F k) = ∏ k ∈ s, prod d (F k) := by
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, prod_add, ih]

/-- A sum over the fibres. -/
theorem sum_comp_eq_sum_card {T K : Type*} [Fintype T] [Fintype K] [DecidableEq K] (f : T → K)
    (w : K → ℤ) : ∑ i, w (f i) = ∑ k, ((univ.filter fun i => f i = k).card : ℤ) * w k := by
  rw [← Finset.sum_fiberwise univ f]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
    nsmul_eq_mul]

/-- The points with a property, counted by fibres. -/
theorem sum_card_filter_and {T K : Type*} [Fintype T] [Fintype K] [DecidableEq K] (f : T → K)
    (p : T → Prop) [DecidablePred p] :
    ∑ k, (univ.filter fun i => f i = k ∧ p i).card = (univ.filter p).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) fun i _ => Finset.mem_univ _]
  simp only [Finset.filter_filter, and_comm]

namespace Presentation

variable {A B Γ : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype Γ]
  [DecidableEq Γ] {a : A → Γ} {b : B → Γ} {s : Γ → ℕ}

omit [DecidableEq A] [DecidableEq B] in
/-- The genus of a component from its number of saddles and of boundary circles. -/
theorem two_mul_genus (S : Presentation a b s) (k : Γ) :
    2 * genusOfSaddles a b s k +
        ((univ.filter fun x => a x = k).card + (univ.filter fun y => b y = k).card) = 2 + s k := by
  obtain ⟨o, ho⟩ := S.surjective k
  have hE := componentEdges_eq_sum S.joined_iff o
  have he := S.euler fun γ => if γ = k then 1 else 0
  rw [ho] at hE
  rw [← hE] at he
  simp only [Finset.sum_boole, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at he
  have hc := card_joined_le S.graph o
  rw [show (univ.filter fun v => Joined S.graph o v) = univ.filter fun y => b y = k from
    Finset.filter_congr fun v _ => (S.joined_iff o v).trans (by rw [ho, eq_comm])] at hc
  have hpos : 0 < (univ.filter fun y => b y = k).card :=
    Finset.card_pos.2 ⟨o, Finset.mem_filter.2 ⟨Finset.mem_univ _, ho⟩⟩
  simp only [genusOfSaddles] at he ⊢
  omega

end Presentation

end EdgeProduct

namespace LabelTensor

variable {A : Type*} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
/-- A coefficient is a top coefficient after multiplication with the dual basis vector. -/
theorem evalAt_eq_evalAt_top (ℓ : A → Bool) (x : ⨂[ℤ] _ : A, DualNumber ℤ) :
    evalAt ℓ x = evalAt (fun _ => true) (x * pure fun a => !ℓ a) := by
  have h : ∀ (b : Bool) (z : DualNumber ℤ), coeff b z = coeff true (z * vec (!b)) := fun b z => by
    cases b <;> simp [coeff, vec]
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r y =>
    simp only [map_smul, smul_mul_assoc, pure, PiTensorProduct.tprod_mul_tprod, evalAt_tprod,
      Pi.mul_apply]
    exact congrArg _ (Finset.prod_congr rfl fun a _ => h _ _)
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

omit [Fintype A] in
/-- The copy of the comultiplication of `1` along an edge. -/
theorem edge_comulOne (p q : A) : EdgeProduct.edge comulOne (p, q) =
    PiTensorProduct.tprod ℤ (Pi.mulSingle q DualNumber.eps) +
      PiTensorProduct.tprod ℤ (Pi.mulSingle p DualNumber.eps) := by
  simp [EdgeProduct.edge, comulOne, Algebra.TensorProduct.productMap_apply_tmul,
    PiTensorProduct.singleAlgHom_apply]

/-- Edges from free vertices to other ones put the generator on the free vertices in the top
coefficient. -/
theorem evalAt_top_mul_star (S : Finset A) (root : A → A) (hroot : ∀ o ∈ S, root o ∉ S)
    (y : A → DualNumber ℤ) (hy : ∀ o ∈ S, y o = 1) :
    evalAt (fun _ => true)
        (PiTensorProduct.tprod ℤ y * ∏ o ∈ S, EdgeProduct.edge comulOne (o, root o)) =
      evalAt (fun _ => true) (PiTensorProduct.tprod ℤ (S.piecewise (fun _ => DualNumber.eps) y)) := by
  induction S using Finset.induction generalizing y with
  | empty => simp
  | insert o S ho ih =>
    have hoS : ∀ u ∈ S, u ≠ o := fun u hu e => ho (e ▸ hu)
    have hro : root o ∉ insert o S := hroot o (Finset.mem_insert_self _ _)
    have hroot' : ∀ u ∈ S, root u ∉ S := fun u hu e =>
      hroot u (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem e)
    rw [Finset.prod_insert ho, ← mul_assoc, edge_comulOne, mul_add, add_mul, map_add,
      PiTensorProduct.tprod_mul_tprod, PiTensorProduct.tprod_mul_tprod,
      ih hroot' _ fun u hu => ?_, ih hroot' _ fun u hu => ?_]
    · have h0 : evalAt (fun _ => true) (PiTensorProduct.tprod ℤ
          (S.piecewise (fun _ => DualNumber.eps) (y * Pi.mulSingle (root o) DualNumber.eps))) =
          0 := by
        rw [evalAt_tprod]
        refine Finset.prod_eq_zero (Finset.mem_univ o) ?_
        have : o ≠ root o := fun e => hro (e ▸ Finset.mem_insert_self _ _)
        simp [Finset.piecewise_eq_of_notMem _ _ _ ho, Pi.mulSingle_eq_of_ne this,
          hy o (Finset.mem_insert_self _ _), coeff]
      rw [h0, zero_add]
      congr 2
      funext u
      by_cases hu : u = o
      · subst hu
        simp [Finset.piecewise_eq_of_notMem _ _ _ ho, hy u (Finset.mem_insert_self _ _)]
      · by_cases huS : u ∈ S
        · simp [huS, Finset.mem_insert_of_mem huS]
        · simp [huS, hu]
    · simp [hy u (Finset.mem_insert_of_mem hu), Pi.mulSingle_eq_of_ne (hoS u hu)]
    · have : u ≠ root o := fun e => hro (e ▸ Finset.mem_insert_of_mem hu)
      simp [hy u (Finset.mem_insert_of_mem hu), Pi.mulSingle_eq_of_ne this]

omit [DecidableEq A] [Fintype A] in
/-- A product of basis vectors is a power of the generator. -/
theorem prod_vec (s : Finset A) (ℓ : A → Bool) :
    ∏ i ∈ s, vec (ℓ i) = DualNumber.eps ^ (s.filter fun i => ℓ i = true).card := by
  simp [vec, Finset.prod_ite]

/-- The trace of the handle element to a power times a power of the generator. -/
theorem coeff_true_pow (g t : ℕ) :
    coeff true ((2 * DualNumber.eps : DualNumber ℤ) ^ g * DualNumber.eps ^ t) = pieceValue g t := by
  rw [mul_pow, mul_assoc, ← pow_add, pieceValue]
  have h2 : (2 : DualNumber ℤ) ^ g = algebraMap ℤ (DualNumber ℤ) (2 ^ g) := by simp
  rw [h2, ← Algebra.smul_def, map_smul]
  match g + t with
  | 0 => simp [coeff]
  | 1 => simp [coeff]
  | n + 2 => simp [pow_succ, mul_assoc, DualNumber.eps_mul_eps]

end LabelTensor

namespace EdgeProduct.Presentation

open LabelTensor

variable {A B C E Γ Γ₁ Γ₂ : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype E] [DecidableEq A]
  [DecidableEq B] [DecidableEq C] [DecidableEq E] [Fintype Γ] [Fintype Γ₁] [Fintype Γ₂]
  [DecidableEq Γ] [DecidableEq Γ₁] [DecidableEq Γ₂] {a : A → Γ} {b : B → Γ} {s : Γ → ℕ}

omit [DecidableEq A] in
/-- The map of a presentation on labellings is the product of the values of its components. -/
theorem evalAt_map_eq_surfaceCoeff (S : Presentation a b s) (ℓ : A → Bool) (ℓ' : B → Bool) :
    evalAt ℓ' (S.map comulOne (LabelTensor.pure ℓ)) =
      surfaceCoeff a b (genusOfSaddles a b s) ℓ ℓ' := by
  let g := genusOfSaddles a b s
  let root : Γ → B := Function.surjInv S.surjective
  have hroot : ∀ k, b (root k) = k := Function.surjInv_eq S.surjective
  let N : Finset B := univ.filter fun o => o ≠ root (b o)
  let G : Multiset (B × B) := N.val.map (fun o => (o, root (b o))) +
    ∑ k : Γ, Multiset.replicate (g k) (root k, root k)
  have hto : ∀ o, Joined G o (root (b o)) := fun o => by
    by_cases ho : o = root (b o)
    · exact ho ▸ .refl _
    · exact .rel _ _ (Multiset.mem_add.2 (.inl (Multiset.mem_map.2
        ⟨o, by simp [N, ho], rfl⟩)))
  let S₀ : Presentation a b s :=
    { mergeMap := root ∘ a
      graph := G
      component_mergeMap := fun i => hroot _
      surjective := S.surjective
      joined_iff := fun o o' => by
        refine ⟨fun h => ?_, fun h => (hto o).trans _ _ _ (h ▸ (hto o').symm)⟩
        induction h with
        | rel u v hm =>
          rcases Multiset.mem_add.1 hm with hm | hm
          · obtain ⟨w, -, he⟩ := Multiset.mem_map.1 hm
            obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 he
            exact (hroot _).symm
          · obtain ⟨k, -, hk⟩ := Multiset.mem_sum.1 hm
            obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 (Multiset.eq_of_mem_replicate hk)
            rfl
        | refl u => rfl
        | symm u v _ ih => exact ih.symm
        | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      euler := fun w => by
        have hsum : (G.map fun e => w (b e.1)).sum =
            ∑ o ∈ N, w (b o) + ∑ k, (g k : ℤ) * w k := by
          simp only [G, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
          congr 1
          rw [← Multiset.coe_mapAddMonoidHom, _root_.map_sum, ← Multiset.coe_sumAddMonoidHom,
            _root_.map_sum]
          simp [Multiset.map_replicate, hroot]
        have hN : ∑ o ∈ N, w (b o) + ∑ k, w k = ∑ o, w (b o) := by
          rw [← Finset.sum_filter_add_sum_filter_not univ fun o => o ≠ root (b o)]
          congr 1
          refine Finset.sum_nbij' root b (fun k _ => by simp [hroot]) (fun o _ => Finset.mem_univ _)
            (fun k _ => hroot k) (fun o ho => ?_) fun k _ => by rw [hroot]
          simpa [eq_comm] using ho
        have hg : ∑ k, (2 * (g k : ℤ) + ((univ.filter fun x => a x = k).card +
            (univ.filter fun y => b y = k).card)) * w k = ∑ k, (2 + (s k : ℤ)) * w k :=
          Finset.sum_congr rfl fun k _ => by
            congr 1
            exact_mod_cast S.two_mul_genus k
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hg
        rw [← sum_comp_eq_sum_card a w, ← sum_comp_eq_sum_card b w] at hg
        rw [hsum]
        linarith }
  have hslide := push_mul_prod_congr isBalanced_comulOne (g := root ∘ b) (f := id) hto
    (LabelTensor.pure fun o => !ℓ' o)
  rw [push_id] at hslide
  rw [S.map_eq isBalanced_comulOne S₀, map_apply, evalAt_eq_evalAt_top, mul_assoc,
    mul_comm (EdgeProduct.prod _ _) (LabelTensor.pure _), hslide, ← mul_assoc,
    LabelTensor.pure, LabelTensor.pure, push_tprod_eq, push_tprod_eq,
    PiTensorProduct.tprod_mul_tprod]
  simp only [S₀, G, prod_add]
  rw [prod_finset_sum comulOne univ fun k => Multiset.replicate (g k) (root k, root k)]
  have hloops : ∏ k, EdgeProduct.prod comulOne (Multiset.replicate (g k) (root k, root k)) =
      PiTensorProduct.tprod ℤ (∏ k, Pi.mulSingle (root k) ((2 * DualNumber.eps) ^ g k)) := by
    rw [PiTensorProduct.tprod_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [EdgeProduct.prod, Multiset.map_replicate, Multiset.prod_replicate, edge_comulOne]
    simp only [← MonoidHom.mulSingle_apply, ← PiTensorProduct.singleAlgHom_apply, ← two_mul]
    rw [map_pow, map_mul, map_ofNat]
  rw [hloops, mul_left_comm, mul_comm, mul_assoc, mul_comm (PiTensorProduct.tprod ℤ (∏ k, _))]
  rw [← mul_assoc, mul_right_comm, PiTensorProduct.tprod_mul_tprod]
  have hprodN : EdgeProduct.prod comulOne (N.val.map fun o => (o, root (b o))) =
      ∏ o ∈ N, EdgeProduct.edge comulOne (o, root (b o)) := by
    rw [EdgeProduct.prod, Multiset.map_map]
    rfl
  have hfree : ∀ k, root k ∉ N := fun k => by simp [N, hroot]
  have hrootinj : Function.Injective root := Function.LeftInverse.injective hroot
  rw [hprodN, evalAt_top_mul_star N (fun o => root (b o)) (fun o _ => hfree _) _ fun o ho => ?_]
  · rw [evalAt_tprod, ← Finset.prod_subset (s₁ := univ.image root) (Finset.subset_univ _)
      fun o _ ho => ?_, Finset.prod_image fun k _ k' _ h => hrootinj h]
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [Finset.piecewise_eq_of_notMem _ _ _ (hfree k)]
      simp only [Pi.mul_apply, Finset.prod_apply, Pi.mulSingle_apply, hrootinj.eq_iff,
        Finset.prod_ite_eq, Finset.mem_univ, if_true, Function.comp_apply, prod_vec, ← pow_add,
        Finset.filter_filter, Bool.not_eq_true']
      rw [mul_comm, coeff_true_pow]
    · have : o ∈ N := by
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun e => ho (Finset.mem_image.2 ⟨_, Finset.mem_univ _, e.symm⟩)
      simp [this, coeff]
  · have hne : ∀ k, o ≠ root k := fun k e => hfree k (e ▸ ho)
    simp [fun k => (hne k).symm]

omit [DecidableEq A] [DecidableEq B] in
/-- The labellings with non-zero coefficient differ in degree by the number of saddles. -/
theorem degree_of_surfaceCoeff_ne_zero (S : Presentation a b s) {ℓ : A → Bool} {ℓ' : B → Bool}
    (h : surfaceCoeff a b (genusOfSaddles a b s) ℓ ℓ' ≠ 0) :
    ((univ.filter fun y => ℓ' y = true).card : ℤ) - (univ.filter fun y => ℓ' y = false).card =
      (univ.filter fun x => ℓ x = true).card - (univ.filter fun x => ℓ x = false).card +
        ∑ k, (s k : ℤ) := by
  have hk : ∀ k, genusOfSaddles a b s k + ((univ.filter fun x => a x = k ∧ ℓ x = true).card +
      (univ.filter fun y => b y = k ∧ ℓ' y = false).card) = 1 := fun k => by
    by_contra hne
    exact h (Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hne))
  have e₁ := Finset.sum_congr (s₁ := (univ : Finset Γ)) rfl fun k _ => hk k
  have e₂ := Finset.sum_congr (s₁ := (univ : Finset Γ)) rfl fun k _ => S.two_mul_genus k
  simp only [Finset.sum_add_distrib] at e₁ e₂
  rw [sum_card_filter_and a fun x => ℓ x = true, sum_card_filter_and b fun y => ℓ' y = false]
    at e₁
  rw [← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (a i)),
    ← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (b i)), ← Finset.mul_sum]
    at e₂
  have cA := Finset.card_filter_add_card_filter_not (s := (univ : Finset A)) fun x => ℓ x = true
  have cB := Finset.card_filter_add_card_filter_not (s := (univ : Finset B)) fun y => ℓ' y = true
  simp only [Bool.not_eq_true] at cA cB
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ] at e₁ e₂ cA cB
  push_cast [← Nat.cast_sum]
  omega

variable {a₁ : A → Γ₁} {b₁ : B → Γ₁} {s₁ : Γ₁ → ℕ}

/-- The coefficient expansion of a composite. -/
theorem sum_evalAt_mul {Γ' : Type*} [Fintype Γ'] {a₂ : B → Γ'} {b₂ : C → Γ'} {s₂ : Γ' → ℕ}
    [DecidableEq Γ'] (S₂ : Presentation a₂ b₂ s₂) (x : ⨂[ℤ] _ : B, DualNumber ℤ)
    (ℓ' : C → Bool) :
    ∑ u, evalAt u x * surfaceCoeff a₂ b₂ (genusOfSaddles a₂ b₂ s₂) u ℓ' =
      evalAt ℓ' (S₂.map comulOne x) := by
  conv_rhs => rw [← LabelTensor.sum_evalAt_smul_pure x]
  simp only [_root_.map_sum, map_smul, smul_eq_mul, evalAt_map_eq_surfaceCoeff]

/-- The labelling of a disjoint union. -/
theorem pure_sum (ℓ : A → Bool) (ℓ' : E → Bool) :
    LabelTensor.pure (Sum.elim ℓ ℓ') =
      push ℤ (DualNumber ℤ) Sum.inl (LabelTensor.pure ℓ) *
        push ℤ (DualNumber ℤ) Sum.inr (LabelTensor.pure ℓ') := by
  rw [LabelTensor.pure, LabelTensor.pure, LabelTensor.pure, push_tprod_eq, push_tprod_eq,
    PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext x
  rcases x with x | x <;> simp [Finset.filter_eq']

/-- The matrices of composable surfaces multiply to that of the glued surface. -/
theorem sum_surfaceCoeff_comp {a₂ : B → Γ₂} {b₂ : C → Γ₂} {s₂ : Γ₂ → ℕ}
    (S₁ : Presentation a₁ b₁ s₁) (S₂ : Presentation a₂ b₂ s₂) (φ₁ : Γ₁ → Γ) (φ₂ : Γ₂ → Γ)
    (hφ : ∀ m, φ₁ (b₁ m) = φ₂ (a₂ m)) (hsurj : Function.Surjective φ₂)
    (hgen : ∀ γ γ', φ₂ γ = φ₂ γ' →
      Relation.EqvGen (fun p q => ∃ m m', b₁ m = b₁ m' ∧ a₂ m = p ∧ a₂ m' = q) γ γ')
    (ℓ : A → Bool) (ℓ' : C → Bool) :
    ∑ u, surfaceCoeff a₁ b₁ (genusOfSaddles a₁ b₁ s₁) ℓ u *
        surfaceCoeff a₂ b₂ (genusOfSaddles a₂ b₂ s₂) u ℓ' =
      surfaceCoeff (φ₁ ∘ a₁) (φ₂ ∘ b₂)
        (genusOfSaddles (φ₁ ∘ a₁) (φ₂ ∘ b₂) (gluedSaddles φ₁ φ₂ s₁ s₂)) ℓ ℓ' := by
  rw [← evalAt_map_eq_surfaceCoeff (S₁.comp S₂ φ₁ φ₂ hφ hsurj hgen), map_comp,
    LinearMap.comp_apply, ← sum_evalAt_mul S₂]
  simp only [evalAt_map_eq_surfaceCoeff]

/-- Composite with a cylinder next to the first surface, on the left. -/
theorem sum_surfaceCoeff_cylinder_left {a₂ : E ⊕ B → Γ₂} {b₂ : C → Γ₂} {s₂ : Γ₂ → ℕ}
    (S₁ : Presentation a₁ b₁ s₁) (S₂ : Presentation a₂ b₂ s₂) (φ₁ : E ⊕ Γ₁ → Γ) (φ₂ : Γ₂ → Γ)
    (hφ : ∀ m, φ₁ (Sum.map id b₁ m) = φ₂ (a₂ m)) (hsurj : Function.Surjective φ₂)
    (hgen : ∀ γ γ', φ₂ γ = φ₂ γ' → Relation.EqvGen
      (fun p q => ∃ m m', Sum.map id b₁ m = Sum.map id b₁ m' ∧ a₂ m = p ∧ a₂ m' = q) γ γ')
    (ℓE : E → Bool) (ℓ : A → Bool) (ℓ' : C → Bool) :
    ∑ u, surfaceCoeff a₁ b₁ (genusOfSaddles a₁ b₁ s₁) ℓ u *
        surfaceCoeff a₂ b₂ (genusOfSaddles a₂ b₂ s₂) (Sum.elim ℓE u) ℓ' =
      surfaceCoeff (φ₁ ∘ Sum.map id a₁) (φ₂ ∘ b₂)
        (genusOfSaddles (φ₁ ∘ Sum.map id a₁) (φ₂ ∘ b₂)
          (gluedSaddles φ₁ φ₂ (Sum.elim 0 s₁) s₂)) (Sum.elim ℓE ℓ) ℓ' := by
  let S : Presentation (Sum.map id a₁) (Sum.map id b₁) (Sum.elim (0 : E → ℕ) s₁) :=
    (Presentation.cylinder (Equiv.refl E)).sum S₁
  have hS : ∀ x y, S.map comulOne
      (push ℤ (DualNumber ℤ) Sum.inl x * push ℤ (DualNumber ℤ) Sum.inr y) =
        push ℤ (DualNumber ℤ) Sum.inl x * push ℤ (DualNumber ℤ) Sum.inr (S₁.map comulOne y) :=
    fun x y => ((Presentation.cylinder (Equiv.refl E)).map_sum S₁ x y).trans
      (by rw [map_cylinder, Equiv.coe_refl, push_id])
  rw [← evalAt_map_eq_surfaceCoeff (S.comp S₂ φ₁ φ₂ hφ hsurj hgen), map_comp,
    LinearMap.comp_apply, pure_sum, hS]
  conv_rhs => rw [← LabelTensor.sum_evalAt_smul_pure (S₁.map comulOne _)]
  simp only [_root_.map_sum, map_smul, Finset.mul_sum, mul_smul_comm, ← pure_sum, smul_eq_mul,
    evalAt_map_eq_surfaceCoeff]

/-- Composite with a cylinder next to the first surface, on the right. -/
theorem sum_surfaceCoeff_cylinder_right {a₂ : B ⊕ E → Γ₂} {b₂ : C → Γ₂} {s₂ : Γ₂ → ℕ}
    (S₁ : Presentation a₁ b₁ s₁) (S₂ : Presentation a₂ b₂ s₂) (φ₁ : Γ₁ ⊕ E → Γ) (φ₂ : Γ₂ → Γ)
    (hφ : ∀ m, φ₁ (Sum.map b₁ id m) = φ₂ (a₂ m)) (hsurj : Function.Surjective φ₂)
    (hgen : ∀ γ γ', φ₂ γ = φ₂ γ' → Relation.EqvGen
      (fun p q => ∃ m m', Sum.map b₁ id m = Sum.map b₁ id m' ∧ a₂ m = p ∧ a₂ m' = q) γ γ')
    (ℓE : E → Bool) (ℓ : A → Bool) (ℓ' : C → Bool) :
    ∑ u, surfaceCoeff a₁ b₁ (genusOfSaddles a₁ b₁ s₁) ℓ u *
        surfaceCoeff a₂ b₂ (genusOfSaddles a₂ b₂ s₂) (Sum.elim u ℓE) ℓ' =
      surfaceCoeff (φ₁ ∘ Sum.map a₁ id) (φ₂ ∘ b₂)
        (genusOfSaddles (φ₁ ∘ Sum.map a₁ id) (φ₂ ∘ b₂)
          (gluedSaddles φ₁ φ₂ (Sum.elim s₁ 0) s₂)) (Sum.elim ℓ ℓE) ℓ' := by
  let S : Presentation (Sum.map a₁ id) (Sum.map b₁ id) (Sum.elim s₁ (0 : E → ℕ)) :=
    S₁.sum (Presentation.cylinder (Equiv.refl E))
  have hS : ∀ x y, S.map comulOne
      (push ℤ (DualNumber ℤ) Sum.inl x * push ℤ (DualNumber ℤ) Sum.inr y) =
        push ℤ (DualNumber ℤ) Sum.inl (S₁.map comulOne x) * push ℤ (DualNumber ℤ) Sum.inr y :=
    fun x y => (S₁.map_sum (Presentation.cylinder (Equiv.refl E)) x y).trans
      (by rw [map_cylinder, Equiv.coe_refl, push_id])
  rw [← evalAt_map_eq_surfaceCoeff (S.comp S₂ φ₁ φ₂ hφ hsurj hgen), map_comp,
    LinearMap.comp_apply, pure_sum, hS]
  conv_rhs => rw [← LabelTensor.sum_evalAt_smul_pure (S₁.map comulOne _)]
  simp only [_root_.map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, ← pure_sum, smul_eq_mul,
    evalAt_map_eq_surfaceCoeff]

end EdgeProduct.Presentation

namespace KhovanovArc

variable {C C' C'' K : Type*} [Fintype C] [Fintype C'] [Fintype C''] [DecidableEq C]
  [DecidableEq C'] [DecidableEq C''] [Fintype K] [DecidableEq K]

omit [DecidableEq C] [DecidableEq C'] [DecidableEq C''] in
/-- Renumbering the incoming circles changes no coefficient. -/
theorem surfaceCoeff_genusOfSaddles_comp (e : C ≃ C') (ι : C' → K) (ο : C'' → K) (s : K → ℕ)
    (ℓ : C' → Bool) (ℓ' : C'' → Bool) :
    surfaceCoeff (ι ∘ e) ο (genusOfSaddles (ι ∘ e) ο s) (ℓ ∘ e) ℓ' =
      surfaceCoeff ι ο (genusOfSaddles ι ο s) ℓ ℓ' := by
  have h : ∀ (p : C' → Prop) [DecidablePred p],
      (univ.filter fun x => p (e x)).card = (univ.filter p).card := fun p _ => by
    refine Finset.card_bij (fun x _ => e x) (fun x hx => by simpa using hx)
      (fun _ _ _ _ h => e.injective h) fun y hy => ⟨e.symm y, by simpa using hy, by simp⟩
  simp only [surfaceCoeff, genusOfSaddles, Function.comp_apply]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [h fun y => ι y = k ∧ ℓ y = true, h fun y => ι y = k]

end KhovanovArc
