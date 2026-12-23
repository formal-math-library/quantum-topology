/-
The algebra of the torsion along a ribbon movie.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange

/-!
# The state of a ribbon movie

A level of a ribbon movie gives a module with an endomorphism `v` and one endomorphism `f t` for
each component.  After `b` births and `s` saddles from a knot with the module `(M₀, v₀)` there are
maps `Φ` to the level and `E`, `J` back to `M₀` with `f t Φ = 0` for the components `t` other than
the root, `v ^ s Q = v ^ b Φ E`, `J Φ = v₀ ^ s` and `J Q = v₀ ^ b E`, where `Q` is the product of
the `f t` over these components.  Isomorphisms, births and joins keep this, and for a level of one
component it makes `v ^ b Φ` and `E` inverse to each other up to `v ^ b`.

## Main definitions and results

* `KnotFloer.nonRootProd`: the product `Q`.
* `KnotFloer.IsRibbonState`: the state.
* `KnotFloer.IsRibbonState.base`, `KnotFloer.IsRibbonState.congr`,
  `KnotFloer.IsRibbonState.birth`, `KnotFloer.IsRibbonState.join`: the steps.
* `KnotFloer.IsRibbonState.exists_inverse`: the conclusion.
-/

namespace KnotFloer

variable {k : Type*} [CommRing k] {M₀ M M' : Type*} [AddCommGroup M₀] [Module k M₀]
  [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M'] {l l' b s : ℕ}

/-- The product of the operators of the components other than the root. -/
def nonRootProd (f : Fin l → Module.End k M) (root : Fin l) : Module.End k M :=
  (((List.finRange l).filter fun t => t ≠ root).map f).prod

/-- Two listings of the components other than the root give the same product. -/
theorem nonRootProd_eq {f : Fin l → Module.End k M} {root : Fin l}
    (hf : ∀ a c, a ≠ root → c ≠ root → Commute (f a) (f c)) {L : List (Fin l)} (hL : L.Nodup)
    (hmem : ∀ t, t ∈ L ↔ t ≠ root) : nonRootProd f root = (L.map f).prod := by
  have h : ((List.finRange l).filter fun t => t ≠ root).Perm L :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange l).filter _) hL).2 fun t => by
      simp [hmem]
  refine (h.map f).prod_eq'
    (List.pairwise_map.2 (((List.nodup_finRange l).filter _).imp_of_mem fun ha hc _ => ?_))
  simp only [List.mem_filter, decide_eq_true_eq] at ha hc
  exact hf _ _ ha.2 hc.2

/-- A product of operators passes a map that passes each of them. -/
theorem map_prod_apply {ι : Type*} (L : List ι) (h : ι → Module.End k M) (g : ι → Module.End k M')
    (φ : M →ₗ[k] M') (hφ : ∀ i ∈ L, ∀ x, φ (h i x) = g i (φ x)) (x : M) :
    φ ((L.map h).prod x) = (L.map g).prod (φ x) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [hφ i (List.mem_cons_self ..), ih fun j hj => hφ j (List.mem_cons_of_mem _ hj)]

/-- A power of an endomorphism passes a map that passes the endomorphism. -/
theorem map_pow_apply {v : Module.End k M} {v' : Module.End k M'} (φ : M →ₗ[k] M')
    (hφ : ∀ x, φ (v x) = v' (φ x)) (j : ℕ) (x : M) : φ ((v ^ j) x) = (v' ^ j) (φ x) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hφ, ih]

/-- The state after `b` births and `s` joins. -/
def IsRibbonState (v₀ : Module.End k M₀) (v : Module.End k M) (f : Fin l → Module.End k M)
    (root : Fin l) (b s : ℕ) : Prop :=
  ∃ (Φ : M₀ →ₗ[k] M) (E J : M →ₗ[k] M₀),
    (∀ x, Φ (v₀ x) = v (Φ x)) ∧ (∀ y, E (v y) = v₀ (E y)) ∧ (∀ y, J (v y) = v₀ (J y)) ∧
    (∀ t, t ≠ root → ∀ x, f t (Φ x) = 0) ∧
    (∀ y, (v ^ s) (nonRootProd f root y) = (v ^ b) (Φ (E y))) ∧
    (∀ x, J (Φ x) = (v₀ ^ s) x) ∧
    ∀ y, J (nonRootProd f root y) = (v₀ ^ b) (E y)

namespace IsRibbonState

variable {v₀ : Module.End k M₀} {v : Module.End k M} {v' : Module.End k M'}

/-- The start of a movie. -/
theorem base (e : M₀ ≃ₗ[k] M) (he : ∀ x, e (v₀ x) = v (e x)) (f : Fin 1 → Module.End k M) :
    IsRibbonState v₀ v f 0 0 0 := by
  have hQ : nonRootProd f 0 = 1 := by simp [nonRootProd, List.finRange_succ]
  have he' : ∀ y, e.symm (v y) = v₀ (e.symm y) := fun y => e.injective (by simp [he])
  exact ⟨e, e.symm, e.symm, he, he', he', fun t ht => absurd (Subsingleton.elim t 0) ht,
    fun y => by simp [hQ], fun x => by simp, fun y => by simp [hQ]⟩

/-- An isomorphism of levels, with another numbering of the components, keeps the state. -/
theorem congr {f : Fin l → Module.End k M} {root : Fin l} (h : IsRibbonState v₀ v f root b s)
    (e : M ≃ₗ[k] M') {f' : Fin l → Module.End k M'} (hv : ∀ y, e (v y) = v' (e y))
    (hf : ∀ t, t ≠ root → ∀ y, e (f t y) = f' t (e y)) : IsRibbonState v₀ v' f' root b s := by
  obtain ⟨Φ, E, J, hΦ, hE, hJ, hk, h1, h2, h3⟩ := h
  have hv' : ∀ y, e.symm (v' y) = v (e.symm y) := fun y => e.injective (by simp [hv])
  have hQ : ∀ y, nonRootProd f' root y = e (nonRootProd f root (e.symm y)) := by
    intro y
    conv_lhs => rw [← e.apply_symm_apply y]
    refine (map_prod_apply _ f f' (e : M →ₗ[k] M') (fun t ht x => ?_) _).symm
    simp only [List.mem_filter, decide_eq_true_eq] at ht
    exact hf t ht.2 x
  refine ⟨(e : M →ₗ[k] M') ∘ₗ Φ, E ∘ₗ (e.symm : M' →ₗ[k] M), J ∘ₗ (e.symm : M' →ₗ[k] M),
    fun x => by simp [hΦ, hv], fun y => by simp [hv', hE], fun y => by simp [hv', hJ],
    fun t ht x => by simp [← hf t ht, hk t ht], fun y => ?_, fun x => by simp [h2],
    fun y => by simp [hQ, h3]⟩
  have hp : ∀ j x, e ((v ^ j) x) = (v' ^ j) (e x) := map_pow_apply (e : M →ₗ[k] M') hv
  simp only [hQ, LinearMap.comp_apply, LinearEquiv.coe_coe, ← hp, h1]

/-- **A birth**: a component `j₀` is added, split from the others, with the insertion `β`, the
projection `E'` to its lower half and the left inverse `D` of `β`. -/
theorem birth {f : Fin l → Module.End k M} {root : Fin l} (h : IsRibbonState v₀ v f root b s)
    {f' : Fin (l + 1) → Module.End k M'} (j₀ : Fin (l + 1)) (β : M →ₗ[k] M')
    (E' D : M' →ₗ[k] M) (hβ : ∀ x, β (v x) = v' (β x)) (hE' : ∀ y, E' (v' y) = v (E' y))
    (hD : ∀ y, D (v' y) = v (D y)) (hDβ : ∀ x, D (β x) = x) (hkill : ∀ x, f' j₀ (β x) = 0)
    (hj₀ : ∀ y, f' j₀ y = v' (β (E' y)))
    (hfβ : ∀ t, t ≠ root → ∀ x, β (f t x) = f' (j₀.succAbove t) (β x))
    (hfE : ∀ t, t ≠ root → ∀ y, E' (f' (j₀.succAbove t) y) = f t (E' y))
    (hcomm : ∀ a c, a ≠ j₀.succAbove root → c ≠ j₀.succAbove root → Commute (f' a) (f' c)) :
    IsRibbonState v₀ v' f' (j₀.succAbove root) (b + 1) s := by
  obtain ⟨Φ, E, J, hΦ, hE, hJ, hk, h1, h2, h3⟩ := h
  set L := (List.finRange l).filter fun t => t ≠ root with hL
  have hmem : ∀ t, t ∈ L ↔ t ≠ root := fun t => by simp [hL]
  have hne : j₀ ≠ j₀.succAbove root := (Fin.succAbove_ne _ _).symm
  have hQ : nonRootProd f' (j₀.succAbove root) =
      f' j₀ * ((L.map j₀.succAbove).map f').prod := by
    rw [nonRootProd_eq hcomm (L := j₀ :: L.map j₀.succAbove) ?_ fun t => ?_, List.map_cons,
      List.prod_cons]
    · refine List.nodup_cons.2 ⟨fun h => ?_, ((List.nodup_finRange l).filter _).map
        Fin.succAbove_right_injective⟩
      obtain ⟨t, -, ht⟩ := List.mem_map.1 h
      exact Fin.succAbove_ne _ _ ht
    · rcases Fin.eq_self_or_eq_succAbove j₀ t with rfl | ⟨t, rfl⟩
      · simp [hne]
      · simp [Fin.succAbove_ne, hmem]
  have hEQ : ∀ y, E' (((L.map j₀.succAbove).map f').prod y) = nonRootProd f root (E' y) := by
    intro y
    rw [List.map_map]
    exact map_prod_apply L (f' ∘ j₀.succAbove) f E' (fun t ht x => hfE t ((hmem t).1 ht) x) y
  refine ⟨β ∘ₗ Φ, E ∘ₗ E', J ∘ₗ D, fun x => by simp [hΦ, hβ], fun y => by simp [hE', hE],
    fun y => by simp [hD, hJ], fun t ht x => ?_, fun y => ?_, fun x => by simp [hDβ, h2],
    fun y => ?_⟩
  · rcases Fin.eq_self_or_eq_succAbove j₀ t with rfl | ⟨t, rfl⟩
    · exact hkill _
    · have ht' : t ≠ root := fun e => ht (by rw [e])
      rw [LinearMap.comp_apply, ← hfβ t ht', hk t ht', map_zero]
  · rw [hQ, Module.End.mul_apply, hj₀, hEQ, LinearMap.comp_apply, LinearMap.comp_apply, pow_succ',
      Module.End.mul_apply, ← map_pow_apply β hβ b, ← h1, map_pow_apply β hβ]
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
  · rw [hQ, Module.End.mul_apply, hj₀, hEQ, LinearMap.comp_apply, LinearMap.comp_apply, hD, hDβ,
      hJ, h3, pow_succ', Module.End.mul_apply]

/-- **A join** of the component `q`, which is not the root, to the component `p`, with the maps
`F` and `G` of the saddle. -/
theorem join {f : Fin (l + 1) → Module.End k M} {root : Fin (l + 1)}
    (h : IsRibbonState v₀ v f root b s) {f' : Fin l → Module.End k M'}
    {π : Fin (l + 1) → Fin l} (hπ : Function.Surjective π) {p q : Fin (l + 1)} (hpq : p ≠ q)
    (hπpq : π p = π q) (hq : q ≠ root) (F : M →ₗ[k] M') (G : M' →ₗ[k] M)
    (hF : ∀ y, F (v y) = v' (F y)) (hG : ∀ x, G (v' x) = v (G x))
    (hfv : ∀ y, f q (v y) = v (f q y))
    (hcomm : ∀ a c, a ≠ root → c ≠ root → Commute (f a) (f c))
    (hsq : ∀ y, f q (f q y) = 0) (hFfG : ∀ x, F (f q (G x)) = v' x)
    (hGF : ∀ y, G (F (f q y)) + f q (G (F y)) = v y)
    (hfF : ∀ t, t ≠ π root → ∀ y, f' t (F y) = F (∑ c with π c = t, f c y))
    (hfG : ∀ t, t ≠ π root → ∀ x, ∑ c with π c = t, f c (G x) = G (f' t x)) :
    IsRibbonState v₀ v' f' (π root) b (s + 1) := by
  obtain ⟨Φ, E, J, hΦ, hE, hJ, hk, h1, h2, h3⟩ := h
  obtain ⟨σ, hσ, hσq⟩ : ∃ σ : Fin l → Fin (l + 1), (∀ t, π (σ t) = t) ∧ ∀ t, σ t ≠ q := by
    have h' : ∀ t, ∃ c, π c = t ∧ c ≠ q := fun t => by
      obtain ⟨c, rfl⟩ := hπ t
      rcases eq_or_ne c q with rfl | hc
      exacts [⟨p, hπpq, hpq⟩, ⟨c, rfl, hc⟩]
    choose σ hσ using h'
    exact ⟨σ, fun t => (hσ t).1, fun t => (hσ t).2⟩
  have hbij : Function.Bijective fun t : Fin l => (⟨σ t, hσq t⟩ : {c : Fin (l + 1) // c ≠ q}) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a c hac => ?_, by simp⟩
    simp only [Subtype.mk.injEq] at hac
    rw [← hσ a, ← hσ c, hac]
  have hcover : ∀ c, c ≠ q → σ (π c) = c := fun c hc => by
    obtain ⟨t, ht⟩ := hbij.2 ⟨c, hc⟩
    obtain rfl : σ t = c := congrArg Subtype.val ht
    rw [hσ]
  set g : Fin l → Module.End k M := fun t => ∑ c with π c = t, f c with hg
  have hgσ : ∀ t, g t = f (σ t) + if π q = t then f q else 0 := by
    intro t
    rw [hg]
    simp only
    rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ q), add_comm]
    congr 1
    refine Finset.sum_eq_single_of_mem (σ t)
      (Finset.mem_erase.2 ⟨hσq t, Finset.mem_univ _⟩) (fun c hc hct => if_neg fun e => ?_)
      |>.trans (if_pos (hσ t))
    exact hct (by rw [← hcover c (Finset.ne_of_mem_erase hc), e])
  set L := (List.finRange l).filter fun t => t ≠ π root with hL
  have hmem : ∀ t, t ∈ L ↔ t ≠ π root := fun t => by simp [hL]
  have hσr : ∀ t, t ≠ π root → σ t ≠ root := fun t ht e => ht (by rw [← e, hσ])
  have hQ : nonRootProd f root = f q * (L.map g).prod := by
    rw [nonRootProd_eq hcomm (L := q :: L.map σ) ?_ fun c => ?_, List.map_cons, List.prod_cons,
      List.map_map]
    · have key : ∀ L' : List (Fin l), (∀ t ∈ L', t ≠ π root) →
          f q * (L'.map (f ∘ σ)).prod = f q * (L'.map g).prod := by
        intro L' hL'
        induction L' with
        | nil => rfl
        | cons t L' ih =>
          have ht := hσr t (hL' t (List.mem_cons_self ..))
          have hc : Commute (f q) (f (σ t)) := hcomm _ _ hq ht
          have hqg : f q * g t = f q * f (σ t) := by
            rw [hgσ, mul_add]
            split_ifs
            · rw [show f q * f q = 0 from LinearMap.ext hsq, add_zero]
            · rw [mul_zero, add_zero]
          simp only [List.map_cons, List.prod_cons, Function.comp_apply]
          rw [← mul_assoc, ← mul_assoc, hqg, hc.eq, mul_assoc, mul_assoc,
            ih fun x hx => hL' x (List.mem_cons_of_mem _ hx)]
      exact key L fun t ht => (hmem t).1 ht
    · refine List.nodup_cons.2 ⟨fun h => ?_, ((List.nodup_finRange l).filter _).map
        fun a c hac => by rw [← hσ a, ← hσ c, hac]⟩
      obtain ⟨t, -, ht⟩ := List.mem_map.1 h
      exact hσq t ht
    · rcases eq_or_ne c q with rfl | hc
      · simp [hq]
      · simp only [List.mem_cons, hc, List.mem_map, hmem, false_or]
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact hσr t ht
        · intro hcr
          refine ⟨π c, fun e => hcr ?_, hcover c hc⟩
          rcases eq_or_ne root q with h' | h'
          · exact absurd h'.symm hq
          · rw [← hcover c hc, e, hcover root h']
  have hQG : ∀ x, nonRootProd f root (G x) = f q (G (nonRootProd f' (π root) x)) := fun x => by
    rw [hQ, Module.End.mul_apply, nonRootProd, map_prod_apply L f' g G fun t ht y => ?_]
    simp only [hg, LinearMap.sum_apply]
    exact (hfG t ((hmem t).1 ht) y).symm
  refine ⟨F ∘ₗ Φ, E ∘ₗ G, J ∘ₗ f q ∘ₗ G, fun x => by simp [hΦ, hF], fun y => by simp [hG, hE],
    fun y => by simp [hG, hfv, hJ], fun t ht x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [LinearMap.comp_apply, hfF t ht, Finset.sum_eq_zero, map_zero]
    intro c hc
    exact hk c (fun e => ht (by rw [← (Finset.mem_filter.1 hc).2, e])) x
  · rw [pow_succ, Module.End.mul_apply, ← hFfG, ← hQG, LinearMap.comp_apply, LinearMap.comp_apply,
      ← map_pow_apply F hF, ← map_pow_apply F hF, h1]
  · have hfΦ := hk q hq x
    have h' := hGF (Φ x)
    rw [hfΦ, map_zero, map_zero, zero_add] at h'
    simp only [LinearMap.comp_apply]
    rw [h', hJ, h2, pow_succ', Module.End.mul_apply]
  · simp only [LinearMap.comp_apply]
    rw [← hQG, h3]

/-- **The conclusion**: for one component the two maps invert each other up to `v ^ b`. -/
theorem exists_inverse {f : Fin 1 → Module.End k M} (h : IsRibbonState v₀ v f 0 b b) :
    ∃ (Φ : M₀ →ₗ[k] M) (E : M →ₗ[k] M₀), (∀ x, Φ (v₀ x) = v (Φ x)) ∧
      (∀ y, E (v y) = v₀ (E y)) ∧ (∀ x, (v₀ ^ b) (E (Φ x)) = (v₀ ^ b) x) ∧
      ∀ y, (v ^ b) (Φ (E y)) = (v ^ b) y := by
  obtain ⟨Φ, E, J, hΦ, hE, -, -, h1, h2, h3⟩ := h
  have hQ : nonRootProd f 0 = 1 := by simp [nonRootProd, List.finRange_succ]
  simp only [hQ, Module.End.one_apply] at h1 h3
  exact ⟨Φ, E, hΦ, hE, fun x => (h3 _).symm.trans (h2 x), fun y => (h1 y).symm⟩

end IsRibbonState

end KnotFloer
