/-
The untwisted complex has a free cycle when the totally twisted one has the homology of a point.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour
import Canon.Lemmas.FurtherNotions.PlusHomology.TranslationQuotient
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Forgetting the twist

The totally twisted complex is spanned by triples `(y, i, P)` of a generator, a level and a function
from a coset of a group `Λ`.  When its homology is `ℤ[U, U⁻¹]`, with `Λ` acting trivially, the
complex of the pairs `(y, i)` has a cycle that no polynomial in `U` makes a boundary.

## Main results

* `FurtherNotions.PlusHomology.IsShiftComplex.hasFreeCycle`: the cycle.
-/

open HeegaardFloer Polynomial

noncomputable section

namespace FurtherNotions.PlusHomology

variable {X S : Type*}

/-- The shift of the triples that lowers the level by `n` and adds `Q`. -/
def tripleShift (n : ℤ) (Q : S → ℤ) (t : X × ℤ × (S → ℤ)) : X × ℤ × (S → ℤ) :=
  (t.1, t.2.1 - n, t.2.2 + Q)

theorem tripleShift_tripleShift (m n : ℤ) (P Q : S → ℤ) (t : X × ℤ × (S → ℤ)) :
    tripleShift m P (tripleShift n Q t) = tripleShift (n + m) (Q + P) t := by
  simp only [tripleShift, add_assoc, sub_sub]

theorem mapDomain_tripleShift (m n : ℤ) (P Q : S → ℤ) (v : X × ℤ × (S → ℤ) →₀ ℤ) :
    Finsupp.mapDomain (tripleShift m P) (Finsupp.mapDomain (tripleShift n Q) v) =
      Finsupp.mapDomain (tripleShift (n + m) (Q + P)) v := by
  rw [← Finsupp.mapDomain_comp]
  exact congrArg (fun f => Finsupp.mapDomain f v) (funext (tripleShift_tripleShift m n P Q))

/-- The complex of the triples in `V` with the shifts by the elements of `Λ`. -/
structure IsShiftComplex (δ : Module.End ℤ (X × ℤ × (S → ℤ) →₀ ℤ)) (V : Set (X × ℤ × (S → ℤ)))
    (Λ : AddSubgroup (S → ℤ)) : Prop where
  /-- The differential keeps the triples. -/
  mem : ∀ v ∈ Finsupp.supported ℤ ℤ V, δ v ∈ Finsupp.supported ℤ ℤ V
  /-- The square of the differential is zero. -/
  square : ∀ v ∈ Finsupp.supported ℤ ℤ V, δ (δ v) = 0
  /-- The shifts keep the triples. -/
  shift_mem : ∀ n, ∀ Q ∈ Λ, ∀ t ∈ V, tripleShift n Q t ∈ V
  /-- The differential commutes with the shifts. -/
  shift_comm : ∀ n, ∀ Q ∈ Λ, ∀ v ∈ Finsupp.supported ℤ ℤ V,
    δ (Finsupp.mapDomain (tripleShift n Q) v) = Finsupp.mapDomain (tripleShift n Q) (δ v)

theorem mapDomain_tripleShift_zero (v : X × ℤ × (S → ℤ) →₀ ℤ) :
    Finsupp.mapDomain (tripleShift 0 0) v = v := by
  rw [show (tripleShift 0 0 : X × ℤ × (S → ℤ) → _) = id from funext fun t => by simp [tripleShift],
    Finsupp.mapDomain_id]

variable {δ : Module.End ℤ (X × ℤ × (S → ℤ) →₀ ℤ)} {V : Set (X × ℤ × (S → ℤ))}
  {Λ : AddSubgroup (S → ℤ)}

theorem IsShiftComplex.mapDomain_mem (h : IsShiftComplex δ V Λ) (n : ℤ) {Q : S → ℤ} (hQ : Q ∈ Λ)
    {v : X × ℤ × (S → ℤ) →₀ ℤ} (hv : v ∈ Finsupp.supported ℤ ℤ V) :
    Finsupp.mapDomain (tripleShift n Q) v ∈ Finsupp.supported ℤ ℤ V := by
  classical
  refine (Finsupp.mem_supported ℤ _).2 fun t ht => ?_
  obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ht)
  exact h.shift_mem n Q hQ t' (hv ht')

theorem IsShiftComplex.mapDomain_mem_ker (h : IsShiftComplex δ V Λ) (n : ℤ) {Q : S → ℤ} (hQ : Q ∈ Λ)
    {v : X × ℤ × (S → ℤ) →₀ ℤ} (hv : v ∈ LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V) :
    Finsupp.mapDomain (tripleShift n Q) v ∈ LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V :=
  ⟨LinearMap.mem_ker.2 (by rw [h.shift_comm n Q hQ v hv.2, LinearMap.mem_ker.1 hv.1,
    Finsupp.mapDomain_zero]), h.mapDomain_mem n hQ hv.2⟩

variable {R : (X × ℤ × (S → ℤ) → X × ℤ × (S → ℤ)) → ℤ → Prop}

/-- The homology in which `Λ` acts trivially. -/
theorem IsShiftComplex.exists_hom (h : IsShiftComplex δ V Λ) 
    (hL : ∃ e : ↥(LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V) →ₗ[ℤ] (ℤ →₀ ℤ), Function.Surjective e ∧
      (∀ v, e v = 0 ↔ (v : X × ℤ × (S → ℤ) →₀ ℤ) ∈ (Finsupp.supported ℤ ℤ V).map δ) ∧
      ∀ t k, R t k → ∀ v w : ↥(LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V),
        (w : X × ℤ × (S → ℤ) →₀ ℤ) = Finsupp.mapDomain t v →
          e w = Finsupp.mapDomain (fun m : ℤ => m + k) (e v))
    (hU : R (tripleShift 1 0) 1) (hΛ : ∀ Q ∈ Λ, ∃ n, R (tripleShift n Q) n) :
    ∃ e : ↥(LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V) →ₗ[ℤ] (ℤ →₀ ℤ), Function.Surjective e ∧
      (∀ v, e v = 0 ↔ (v : X × ℤ × (S → ℤ) →₀ ℤ) ∈ (Finsupp.supported ℤ ℤ V).map δ) ∧
      ∀ n, ∀ Q ∈ Λ, ∀ v w : ↥(LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V),
        (w : X × ℤ × (S → ℤ) →₀ ℤ) = Finsupp.mapDomain (tripleShift n Q) v →
          e w = Finsupp.mapDomain (fun m => m + n) (e v) := by
  obtain ⟨e, he, hker, hR⟩ := hL
  have hadd : ∀ (m n : ℤ) (v : ℤ →₀ ℤ), Finsupp.mapDomain (fun k => k + m)
      (Finsupp.mapDomain (fun k => k + n) v) = Finsupp.mapDomain (fun k => k + (n + m)) v :=
    fun m n v => by
      rw [← Finsupp.mapDomain_comp]
      exact congrArg (fun f => Finsupp.mapDomain f v) (funext fun k => add_assoc _ _ _)
  have hid : ∀ v : ℤ →₀ ℤ, Finsupp.mapDomain (fun m => m + 0) v = v := fun v => by
    simp only [add_zero]
    exact Finsupp.mapDomain_id
  have hnat : ∀ (n : ℕ) (v w : ↥(LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V)),
      (w : X × ℤ × (S → ℤ) →₀ ℤ) = Finsupp.mapDomain (tripleShift n 0) v →
          e w = Finsupp.mapDomain (fun m => m + (n : ℤ)) (e v) := by
    intro n
    induction n with
    | zero =>
      intro v w hw
      obtain rfl : w = v := Subtype.ext (hw.trans (mapDomain_tripleShift_zero _))
      exact (hid _).symm
    | succ n ih =>
      intro v w hw
      rw [hR _ 1 hU ⟨_, h.mapDomain_mem_ker n Λ.zero_mem v.2⟩ w, ih v _ rfl, hadd]
      · push_cast
        rfl
      · rw [hw, mapDomain_tripleShift, add_zero]
        push_cast
        rfl
  have hint : ∀ (n : ℤ) (v w : ↥(LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V)),
      (w : X × ℤ × (S → ℤ) →₀ ℤ) = Finsupp.mapDomain (tripleShift n 0) v →
          e w = Finsupp.mapDomain (fun m => m + n) (e v) := by
    intro n v w hw
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact hnat m v w hw
    · rw [hnat m w v (by rw [hw, mapDomain_tripleShift, neg_add_cancel, add_zero,
        mapDomain_tripleShift_zero]), hadd, add_neg_cancel, hid]
  refine ⟨e, he, hker, fun n Q hQ v w hw => ?_⟩
  obtain ⟨k, hk⟩ := hΛ Q hQ
  have h₁ := hR _ k hk v ⟨_, h.mapDomain_mem_ker k hQ v.2⟩ rfl
  rw [hint (n - k) ⟨_, h.mapDomain_mem_ker k hQ v.2⟩ w, h₁, hadd]
  · simp
  · rw [hw, mapDomain_tripleShift]
    simp

/-- The polynomials in `U` act freely on the class of `1` in `ℤ[U, U⁻¹]`. -/
theorem aeval_single_ne_zero {f : ℤ[X]} (hf : f ≠ 0) :
    aeval (Finsupp.lmapDomain ℤ ℤ fun m : ℤ => m + 1) f (Finsupp.single (0 : ℤ) (1 : ℤ)) ≠ 0 := by
  have key : ∀ (f : ℤ[X]) (n : ℕ), aeval (Finsupp.lmapDomain ℤ ℤ fun m : ℤ => m + 1) f
      (Finsupp.single (0 : ℤ) (1 : ℤ)) n = f.coeff n := fun f n => by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, LinearMap.add_apply, Finsupp.add_apply, hf, hg, coeff_add]
    | monomial k a =>
      have hpow : ∀ k : ℕ, ((Finsupp.lmapDomain ℤ ℤ fun m : ℤ => m + 1 : Module.End ℤ (ℤ →₀ ℤ)) ^ k)
          (Finsupp.single (0 : ℤ) (1 : ℤ)) = Finsupp.single (k : ℤ) 1 := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Module.End.mul_apply, ih]; simp
      simp [aeval_monomial, hpow, coeff_monomial, Finsupp.single_apply]
  exact fun h => hf (Polynomial.ext fun n => by rw [← key, h]; simp)

/-- **Forgetting the twist.**  Let the functions of the triples at each generator `y` in `G` be the
coset `P₀ y + Λ`, where `Λ` is free of finite rank and acts trivially on the homology `ℤ[U, U⁻¹]`.
Then the complex of the pairs `(y, i)` has a free cycle. -/
theorem IsShiftComplex.hasFreeCycle (h : IsShiftComplex δ V Λ) 
    (hL : ∃ e : ↥(LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V) →ₗ[ℤ] (ℤ →₀ ℤ), Function.Surjective e ∧
      (∀ v, e v = 0 ↔ (v : X × ℤ × (S → ℤ) →₀ ℤ) ∈ (Finsupp.supported ℤ ℤ V).map δ) ∧
      ∀ t k, R t k → ∀ v w : ↥(LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V),
        (w : X × ℤ × (S → ℤ) →₀ ℤ) = Finsupp.mapDomain t v →
          e w = Finsupp.mapDomain (fun m : ℤ => m + k) (e v))
    (hU : R (tripleShift 1 0) 1) (hΛ : ∀ Q ∈ Λ, ∃ n, R (tripleShift n Q) n)
    [Module.Finite ℤ Λ] {G : Set X} (P₀ : G → S → ℤ)
    (hV : ∀ t, t ∈ V ↔ ∃ hG : t.1 ∈ G, t.2.2 - P₀ ⟨t.1, hG⟩ ∈ Λ)
    {δ' : Module.End ℤ (G × Flavour.infinity.levels →₀ ℤ)}
    (hδ' : ∀ t (ht : t ∈ V), Finsupp.mapDomain (fun u => (u.1, u.2.1)) (δ (Finsupp.single t 1)) =
      Finsupp.mapDomain (fun p => ((p.1 : X), (p.2 : ℤ)))
        (δ' (Finsupp.single (⟨t.1, ((hV t).1 ht).1⟩, ⟨t.2.1, trivial⟩) 1))) :
    HasFreeCycle (lowerLevel ℤ G Flavour.infinity.levels) δ' := by
  have : Module.Free ℤ Λ := inferInstance
  let b := Module.finrank ℤ Λ
  let B : Module.Basis (Fin b) ℤ Λ := Module.finBasis ℤ Λ
  let E : (Fin b → ℤ) × (G × Flavour.infinity.levels) → X × ℤ × (S → ℤ) := fun p =>
    (p.2.1, p.2.2, P₀ p.2.1 + (B.equivFun.symm p.1 : S → ℤ))
  have hE : Function.Injective E := by
    rintro ⟨f, y, i⟩ ⟨f', y', i'⟩ h
    obtain rfl : y = y' := Subtype.ext (congrArg Prod.fst h)
    obtain rfl : i = i' := Subtype.ext (congrArg (fun t => t.2.1) h)
    exact Prod.ext (B.equivFun.symm.injective (Subtype.ext
      (add_left_cancel (congrArg (fun t => t.2.2) h)))) rfl
  have hEV : ∀ t, t ∈ V ↔ ∃ p, E p = t := fun t => by
    rw [hV]
    constructor
    · rintro ⟨hG, hP⟩
      refine ⟨(B.equivFun ⟨_, hP⟩, ⟨t.1, hG⟩, ⟨t.2.1, trivial⟩), Prod.ext rfl (Prod.ext rfl ?_)⟩
      simp only [E, LinearEquiv.symm_apply_apply, add_sub_cancel]
    · rintro ⟨p, rfl⟩
      refine ⟨p.2.1.2, ?_⟩
      simpa only [E, Subtype.coe_eta, add_sub_cancel_left] using (B.equivFun.symm p.1).2
  let ι := Finsupp.lmapDomain ℤ ℤ E
  have hι : Function.Injective ι := Finsupp.mapDomain_injective hE
  have hιV : ∀ w, ι w ∈ Finsupp.supported ℤ ℤ V := fun w => by
    classical
    refine (Finsupp.mem_supported ℤ _).2 fun t ht => ?_
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ht)
    exact (hEV _).2 ⟨p, rfl⟩
  have hVι : ∀ v ∈ Finsupp.supported ℤ ℤ V, ∃ w, ι w = v := fun v hv =>
    ⟨Finsupp.comapDomain E v hE.injOn, Finsupp.mapDomain_comapDomain E hE v fun t ht =>
      (hEV t).1 (hv ht)⟩
  let δB : Module.End ℤ ((Fin b → ℤ) × (G × Flavour.infinity.levels) →₀ ℤ) :=
    Finsupp.lcomapDomain E hE ∘ₗ δ ∘ₗ ι
  have hδB : ∀ w, ι (δB w) = δ (ι w) := fun w =>
    Finsupp.mapDomain_comapDomain E hE _ fun t ht => (hEV t).1 (h.mem _ (hιV w) ht)
  let u : G × Flavour.infinity.levels → G × Flavour.infinity.levels := fun p =>
    (p.1, ⟨p.2 - 1, trivial⟩)
  let UB : Module.End ℤ ((Fin b → ℤ) × (G × Flavour.infinity.levels) →₀ ℤ) :=
    Finsupp.lmapDomain ℤ ℤ (Prod.map id u)
  have hu : lowerLevel ℤ G Flavour.infinity.levels = Finsupp.lmapDomain ℤ ℤ u :=
    Finsupp.lhom_ext fun p n => by
      simp only [lowerLevel, u, Finsupp.linearCombination_single, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
      rw [dif_pos (show (p.2 : ℤ) - 1 ∈ Flavour.infinity.levels from trivial),
        Finsupp.smul_single, smul_eq_mul, mul_one]
  have hιU : ∀ w, ι (UB w) = Finsupp.mapDomain (tripleShift 1 0) (ι w) := fun w => by
    simp only [ι, UB, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    exact congrArg (fun f => Finsupp.mapDomain f w) (funext fun p => by
      simp [E, u, tripleShift])
  have hιT : ∀ i w, ι (Finsupp.lmapDomain ℤ ℤ (translate i) w) =
      Finsupp.mapDomain (tripleShift 0 (B i : S → ℤ)) (ι w) := fun i w => by
    simp only [ι, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    exact congrArg (fun f => Finsupp.mapDomain f w) (funext fun p => by
      have hB : B.equivFun.symm (Pi.single i 1) = B i := by
        rw [LinearEquiv.symm_apply_eq]
        funext j
        simp [Pi.single_apply, eq_comm]
      simp only [E, translate, tripleShift, Function.comp_apply, map_add, sub_zero, hB,
        AddSubgroup.coe_add, add_assoc])
  obtain ⟨e, he, hker, hshift⟩ := h.exists_hom hL hU hΛ
  have hcyc : ∀ w : LinearMap.ker δB, ι w ∈ LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V := fun w =>
    ⟨LinearMap.mem_ker.2 (by rw [← hδB, LinearMap.mem_ker.1 w.2, map_zero]), hιV _⟩
  let eB : LinearMap.ker δB →ₗ[ℤ] (ℤ →₀ ℤ) :=
    e ∘ₗ (ι ∘ₗ (LinearMap.ker δB).subtype).codRestrict _ hcyc
  have heB : ∀ w : LinearMap.ker δB, eB w = 0 → (w : _ →₀ ℤ) ∈ LinearMap.range δB := fun w hw => by
    obtain ⟨v, hv, hvw⟩ := (hker _).1 hw
    obtain ⟨z, rfl⟩ := hVι v hv
    exact ⟨z, hι ((hδB z).trans hvw)⟩
  have heB' : ∀ w : LinearMap.ker δB, (w : _ →₀ ℤ) ∈ LinearMap.range δB → eB w = 0 := by
    rintro w ⟨z, hz⟩
    exact (hker _).2 ⟨ι z, hιV z, by rw [← hδB, hz]; rfl⟩
  have hcomm : ∀ n, ∀ Q ∈ Λ,
      ∀ {T : Module.End ℤ ((Fin b → ℤ) × (G × Flavour.infinity.levels) →₀ ℤ)},
      (∀ w, ι (T w) = Finsupp.mapDomain (tripleShift n Q) (ι w)) → Commute T δB :=
    fun n Q hQ T hT => LinearMap.ext fun w => hι (by
      rw [Module.End.mul_apply, Module.End.mul_apply, hT, hδB, hδB, hT,
        h.shift_comm n Q hQ _ (hιV w)])
  have hUδ : Commute UB δB := hcomm 1 0 Λ.zero_mem hιU
  rw [hu]
  refine HasFreeCycle.of_translations (δ := δB) ?_ (fun w => hι ?_) hUδ
    (fun i => hcomm 0 _ (B i).2 (hιT i)) (fun i => ⟨1, fun w hw => ?_⟩) fun w => ?_
  · obtain ⟨v, hv⟩ := he (Finsupp.single 0 1)
    obtain ⟨w, hw⟩ := hVι v v.2.2
    have hw0 : δB w = 0 := hι (by rw [hδB, hw, map_zero]; exact v.2.1)
    have hUK : ∀ w ∈ LinearMap.ker δB, UB w ∈ LinearMap.ker δB := fun w hw => by
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← hUδ.eq, Module.End.mul_apply,
        LinearMap.mem_ker.1 hw, map_zero]
    refine ⟨w, hw0, fun f hf hmem => aeval_single_ne_zero hf ?_⟩
    have hk : eB ⟨w, hw0⟩ = Finsupp.single 0 1 := (congrArg e (Subtype.ext hw)).trans hv
    rw [← hk, ← map_aeval (q := eB) (U := UB.restrict hUK) fun k =>
      hshift 1 0 Λ.zero_mem _ _ (hιU k)]
    refine heB' _ ?_
    rwa [← Submodule.subtype_apply, map_aeval (q := (LinearMap.ker δB).subtype) (U' := UB)
      fun _ => rfl]
  · rw [hδB, hδB, h.square _ (hιV w), map_zero]
  · have hT : δB (Finsupp.lmapDomain ℤ ℤ (translate i) w) = 0 := by
      rw [← Module.End.mul_apply, ← (hcomm 0 _ (B i).2 (hιT i)).eq, Module.End.mul_apply, hw,
        map_zero]
    have := heB (⟨_, hT⟩ - ⟨w, hw⟩) (by
      rw [map_sub, sub_eq_zero]
      refine (hshift 0 _ (B i).2 ⟨ι w, hcyc ⟨w, hw⟩⟩ _ (hιT i w)).trans ?_
      simp only [add_zero]
      exact Finsupp.mapDomain_id)
    simpa using this
  · induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single p n =>
      rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul]
      congr 1
      refine Finsupp.mapDomain_injective
        (f := fun p : G × Flavour.infinity.levels => ((p.1 : X), (p.2 : ℤ))) (fun p p' h =>
          Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))) ?_
      have h₁ := hδ' (E p) ((hEV _).2 ⟨p, rfl⟩)
      have h₂ := hδB (Finsupp.single p 1)
      rw [show ι (Finsupp.single p 1) = Finsupp.single (E p) 1 from Finsupp.mapDomain_single] at h₂
      rw [← h₂] at h₁
      simp only [ι, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
        Finsupp.mapDomain_single] at h₁ ⊢
      exact h₁

end FurtherNotions.PlusHomology
