/-
Maps over the polynomials read on the full knot complex and on its quotient complexes.
-/
import Canon.KnotFloer.MappingCone

/-!
# Maps over `F₂[U]` on the full knot complex

An endomorphism of the free module over `F₂[U]` on the generators induces, by
`KnotFloer.infinityDifferential`, one of the full complex with the basis `[x, a]`.  This is
functorial and injective, and a map that lets nothing from outside a region into it passes to the
quotient complexes.

## Main results

* `KnotFloer.toInfinity_apply`, `KnotFloer.infinityDifferential_injective`: the entries.
* `KnotFloer.infinityDifferential_comp`, `KnotFloer.infinityShift_comp_infinityMap`: functoriality
  and equivariance.
* `KnotFloer.isHomogeneous_projection`, `KnotFloer.projection_comp_of_closed`: passing to regions.
-/

noncomputable section

namespace KnotFloer

open Finsupp

variable {G : Type*}

/-- The coefficient of `[y, a - k]` of an element read at the place `a` is that of `U ^ k · y`. -/
theorem toInfinity_apply (a : ℤ) (v : G →₀ MvPolynomial (Fin 1) (ZMod 2)) (y : G) (k : ℕ) :
    toInfinity a v (y, a - k) = (v y).coeff (single 0 k) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [map_add, hu, hw]
  | single x f =>
    induction f using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [toInfinity_single_monomial]
      by_cases hx : x = y
      · subst hx
        have hm : m = single 0 (m 0) := Finsupp.ext fun j => by simp [Subsingleton.elim j 0]
        rw [single_eq_same, MvPolynomial.coeff_monomial, single_apply]
        refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
        · simp only [Prod.mk.injEq, true_and] at h
          rw [hm]
          congr 1
          omega
        · simp [h]
      · rw [single_eq_of_ne (fun h => hx (Prod.ext_iff.1 h).1.symm),
          single_eq_of_ne (Ne.symm hx), MvPolynomial.coeff_zero]
    | add f g hf hg =>
      simp only [single_add, map_add, Finsupp.add_apply, MvPolynomial.coeff_add, hf, hg]

/-- An element read at the place `a` meets only places `a - k` for exponents `k` of its entries. -/
theorem exists_of_mem_support_toInfinity {a : ℤ} {v : G →₀ MvPolynomial (Fin 1) (ZMod 2)}
    {q : G × ℤ} (h : q ∈ (toInfinity a v).support) :
    ∃ m ∈ (v q.1).support, q.2 = a - (m 0 : ℤ) := by
  classical
  simp only [toInfinity, liftAddHom_apply] at h
  obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum h)
  obtain ⟨m, hm, hq⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hy)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
  exact ⟨m, hm, rfl⟩

/-- Reading at a place is injective. -/
theorem toInfinity_injective (a : ℤ) : Function.Injective (toInfinity (G := G) a) := by
  intro v w h
  refine Finsupp.ext fun y => MvPolynomial.ext _ _ fun m => ?_
  rw [show m = single 0 (m 0) from Finsupp.ext fun j => by simp [Subsingleton.elim j 0],
    ← toInfinity_apply a, ← toInfinity_apply a, h]

/-- Shifting the places by `s` commutes with reading at a place. -/
theorem infinityShift_toInfinity (s a : ℤ) (v : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    infinityShift G s (toInfinity a v) = toInfinity (a - s) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]
  | single y f =>
    induction f using MvPolynomial.induction_on' with
    | monomial m c => simp [infinityShift, toInfinity_single_monomial, sub_right_comm]
    | add f g hf hg => simp only [single_add, map_add, hf, hg]

variable (f g : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
  (G →₀ MvPolynomial (Fin 1) (ZMod 2)))

/-- Two maps of the full complex agree once they agree on the basis. -/
theorem lhom_ext_one {B V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {u w : (B →₀ ZMod 2) →ₗ[ZMod 2] V} (h : ∀ b, u (single b 1) = w (single b 1)) : u = w :=
  Finsupp.lhom_ext fun b c => by rw [← smul_single_one b c, map_smul, map_smul, h b]

/-- A composite of maps over `F₂[U]` induces the composite. -/
theorem infinityDifferential_comp :
    infinityDifferential (f ∘ₗ g) = infinityDifferential f ∘ₗ infinityDifferential g := by
  refine lhom_ext_one fun p => ?_
  simp only [LinearMap.comp_apply, infinityDifferential_single, infinityDifferential_toInfinity]

/-- A sum of maps over `F₂[U]` induces the sum. -/
theorem infinityDifferential_add :
    infinityDifferential (f + g) = infinityDifferential f + infinityDifferential g := by
  refine lhom_ext_one fun p => ?_
  simp only [LinearMap.add_apply, infinityDifferential_single, map_add]

/-- The identity induces the identity. -/
theorem infinityDifferential_id :
    infinityDifferential (LinearMap.id : (G →₀ MvPolynomial (Fin 1) (ZMod 2))
      →ₗ[MvPolynomial (Fin 1) (ZMod 2)] _) = LinearMap.id := by
  refine lhom_ext_one fun p => ?_
  rw [infinityDifferential_single, LinearMap.id_apply, LinearMap.id_apply,
    show (single p.1 (1 : MvPolynomial (Fin 1) (ZMod 2))) =
      single p.1 (MvPolynomial.monomial 0 1) from rfl, toInfinity_single_monomial]
  simp

/-- Only the zero map induces the zero map. -/
theorem infinityDifferential_injective {f g : (G →₀ MvPolynomial (Fin 1) (ZMod 2))
    →ₗ[MvPolynomial (Fin 1) (ZMod 2)] (G →₀ MvPolynomial (Fin 1) (ZMod 2))}
    (h : infinityDifferential f = infinityDifferential g) : f = g := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (toInfinity_injective 0 ?_)
  have := LinearMap.congr_fun h (single (x, (0 : ℤ)) 1)
  rwa [infinityDifferential_single, infinityDifferential_single] at this

/-- An induced map commutes with the powers of `U`. -/
theorem infinityShift_comp_infinityMap (s : ℤ) :
    infinityShift G s ∘ₗ infinityDifferential f = infinityDifferential f ∘ₗ infinityShift G s := by
  refine lhom_ext_one fun p => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    show infinityShift G s (single p 1) = single (p.1, p.2 - s) 1 by simp [infinityShift],
    infinityDifferential_single, infinityDifferential_single, infinityShift_toInfinity]

/-- An entry of an induced map that is not zero lowers the place by an exponent. -/
theorem exists_of_mem_support_infinityDifferential {p q : G × ℤ}
    (h : q ∈ (infinityDifferential f (single p 1)).support) :
    ∃ m ∈ (f (single p.1 1) q.1).support, q.2 = p.2 - (m 0 : ℤ) := by
  rw [infinityDifferential_single] at h
  exact exists_of_mem_support_toInfinity h

variable {u w : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {P Q R : Set (G × ℤ)}

/-- The blocks compose when the second map lets nothing from outside `Q` into `R`. -/
theorem projection_comp_of_closed (h : ∀ q ∉ Q, ∀ r ∈ R, w (single q 1) r = 0) :
    projection w Q R ∘ₗ projection u P Q = projection (w ∘ₗ u) P R :=
  projection_comp w u P Q R fun _ _ q hq r hr => Or.inr (h q hq r hr)

/-- A block of a sum of maps. -/
theorem projection_add : projection (u + w) P Q = projection u P Q + projection w P Q := by
  simp only [projection, LinearMap.add_comp, LinearMap.comp_add]

/-- The block of the identity on one set is the identity. -/
theorem projection_id : projection (LinearMap.id : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] _) P P =
    LinearMap.id := by
  classical
  refine lhom_ext_one fun p => Finsupp.ext fun q => ?_
  rw [projection_apply_single, LinearMap.id_apply, LinearMap.id_apply, single_apply, single_apply]
  exact if_congr Subtype.ext_iff.symm rfl rfl

/-- A block is homogeneous when the map is. -/
theorem isHomogeneous_projection (d d' : G × ℤ → ℤ) (c : ℤ)
    (h : ∀ p q, q ∈ (u (single p 1)).support → d' q = d p + c) :
    IsHomogeneous (fun p : P => d p.1) (fun q : Q => d' q.1) c (projection u P Q) :=
  fun p q hq => h p.1 q.1 (by rwa [mem_support_iff, projection_apply_single,
    ← mem_support_iff] at hq)

variable (C : KnotComplex G) {S T : Set (ℤ × ℤ)} {c : ℤ}

/-- Nothing from outside a region closed upwards maps into it under multiplication by `U`. -/
theorem infinityShift_closed (hS : IsUpperSet S) (A : G → ℤ) :
    ∀ q ∉ regionBasis A S, ∀ r ∈ regionBasis A S, infinityShift G 1 (single q 1) r = 0 :=
  fun _ hq _ hr => by_contra fun hne => hq (hS (level_le_of_infinityShift_ne_zero A hne) hr)

/-- Nothing from outside a region closed upwards maps into it under the differential. -/
theorem KnotComplex.infinityDifferential_closed (hS : IsUpperSet S) :
    ∀ q ∉ regionBasis C.alexander S, ∀ r ∈ regionBasis C.alexander S,
      infinityDifferential C.differential (single q 1) r = 0 :=
  fun _ hq _ hr => by_contra fun hne =>
    hq (hS (C.mem_support_infinityDifferential (mem_support_iff.2 hne)).1 hr)

/-- An equivariant homogeneous chain map of the full complex that lets nothing from outside `S`
into `T` induces a graded chain map of the quotient complexes. -/
theorem KnotComplex.isGradedChainMap_projection (hS : IsUpperSet S) (hT : IsUpperSet T)
    (hcl : ∀ q ∉ regionBasis C.alexander S, ∀ r ∈ regionBasis C.alexander T, u (single q 1) r = 0)
    (hd : ∀ v, u (infinityDifferential C.differential v) =
      infinityDifferential C.differential (u v))
    (hU : ∀ v, u (infinityShift G 1 v) = infinityShift G 1 (u v))
    (hg : ∀ p q, q ∈ (u (single p 1)).support →
      infinityGrading C.maslov q = infinityGrading C.maslov p + c) :
    IsGradedChainMap (region C S hS.ordConnected) (region C T hT.ordConnected) c
      (projection u _ _) := by
  refine ⟨?_, ?_, isHomogeneous_projection _ _ c hg⟩
  · rw [projection_comp_of_closed hcl,
      projection_comp_of_closed (C.infinityDifferential_closed hT)]
    exact congrArg (fun t => projection t _ _) (LinearMap.ext hd)
  · rw [projection_comp_of_closed hcl, projection_comp_of_closed (infinityShift_closed hT _)]
    exact congrArg (fun t => projection t _ _) (LinearMap.ext hU)

/-- An equivariant homogeneous homotopy on the full complex that lets nothing from outside `S`
into it induces one on the quotient complex, between a map and the identity. -/
theorem KnotComplex.isHomotopic_projection (hS : IsUpperSet S)
    (hcl : ∀ q ∉ regionBasis C.alexander S, ∀ r ∈ regionBasis C.alexander S, u (single q 1) r = 0)
    (hU : ∀ v, u (infinityShift G 1 v) = infinityShift G 1 (u v))
    (hg : ∀ p q, q ∈ (u (single p 1)).support →
      infinityGrading C.maslov q = infinityGrading C.maslov p + (0 + 1))
    (hw : ∀ v, w v + v = u (infinityDifferential C.differential v) +
      infinityDifferential C.differential (u v)) :
    IsHomotopic (region C S hS.ordConnected) (region C S hS.ordConnected) 0
      (projection w _ _) LinearMap.id := by
  refine ⟨projection u _ _, ?_, isHomogeneous_projection _ _ _ hg, ?_⟩
  · rw [projection_comp_of_closed hcl, projection_comp_of_closed (infinityShift_closed hS _)]
    exact congrArg (fun t => projection t _ _) (LinearMap.ext hU)
  · rw [projection_comp_of_closed hcl,
      projection_comp_of_closed (C.infinityDifferential_closed hS), ← projection_id,
      ← projection_add, ← projection_add]
    exact congrArg (fun t => projection t _ _) (LinearMap.ext hw)

end KnotFloer

end
