/-
Differentials on an assembled map with given restrictions to the parts.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyForms

/-!
# Differentials with given coordinates

The regular differentials of the curve of an assembled map with values in the pull back of a line
bundle of positive degree have arbitrary restrictions to the curves of the vertices, arbitrary
residues at the points where two covers meet, and arbitrary inner coefficients on the covers.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.bijective_formCoordinates`
-/

open Filter Function Set Topology Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- Multiples of differentials with values in a line bundle. -/
theorem HasLinePoles.smul {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {φ : Y → OnePoint ℂ}
    {l : ℤ} {θ : Bool → atlas ℂ Y → ℂ → ℂ} {S : Set Y} {a : Bool → Y → ℂ}
    (h : HasLinePoles φ l θ S a) (c : ℂ) : HasLinePoles φ l (c • θ) S (c • a) :=
  ⟨fun b => Submodule.smul_mem (formsOn _) c (h.isForm b), fun e z hz w hw hzw => by
    simp only [Pi.smul_apply, smul_eq_mul, h.eq_zpow_mul e z hz w hw hzw, mul_left_comm],
    fun b x hx hb => ((h.hasSimpleResidue b x hx hb).const_mul c).congr fun z => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩

/-- **A differential on a cover with given coefficients**, and its residues at the ends. -/
theorem exists_hasLinePoles_sum {d L : ℕ} (hd : d ≠ 0) {l : ℤ} (hL : (L : ℤ) = l * d) (γ : ℕ → ℂ) :
    ∃ σ a, HasLinePoles (OnePoint.map fun z : ℂ => z ^ d) l σ {((0 : ℂ) : OnePoint ℂ), ∞} a ∧
      (∀ z ≠ 0, σ false ⟨chartZero, chartZero_mem_atlas⟩ z =
        (∑ r ∈ Finset.range (L + 1), Polynomial.monomial r (γ r)).eval z / z) ∧
      a false ((0 : ℂ) : OnePoint ℂ) = γ 0 ∧ a true ∞ = -γ L := by
  have h : ∀ r : ℕ, ∃ σ a, r ∈ Finset.range (L + 1) →
      HasLinePoles (OnePoint.map fun z : ℂ => z ^ d) l σ {((0 : ℂ) : OnePoint ℂ), ∞} a ∧
        ∀ z ≠ 0, σ false ⟨chartZero, chartZero_mem_atlas⟩ z = z ^ r / z := fun r => by
    by_cases hr : r ∈ Finset.range (L + 1)
    · obtain ⟨σ, a, h⟩ := exists_hasLinePoles_pow hd (l := l) (i := r) (j := L - r) (by
        have := Finset.mem_range.1 hr
        omega)
      exact ⟨σ, a, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hr⟩
  choose σ a h using h
  have hσ := HasLinePoles.sum (s := Finset.range (L + 1)) fun r hr => ((h r hr).1.smul (γ r))
  have hz : ∀ z ≠ 0, (∑ r ∈ Finset.range (L + 1), γ r • σ r) false
      ⟨chartZero, chartZero_mem_atlas⟩ z =
        (∑ r ∈ Finset.range (L + 1), Polynomial.monomial r (γ r)).eval z / z := fun z hz => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial, Finset.sum_div]
    exact Finset.sum_congr rfl fun r hr => by rw [(h r hr).2 z hz, mul_div_assoc]
  obtain ⟨p, hp, -, hp0, hpL⟩ := hσ.exists_polynomial hd
  have hpσ : p = ∑ r ∈ Finset.range (L + 1), Polynomial.monomial r (γ r) :=
    eq_of_eval_div fun z hz' => (hp z hz').symm.trans (hz z hz')
  have hcoeff : ∀ r ∈ Finset.range (L + 1), p.coeff r = γ r := fun r hr => by
    rw [hpσ, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem r hr fun r' _ hr' => by
      rw [Polynomial.coeff_monomial, if_neg hr'], Polynomial.coeff_monomial, if_pos rfl]
  refine ⟨_, _, hσ, hz, ?_, ?_⟩
  · rw [← hp0, hcoeff 0 (by simp)]
  · rw [← hcoeff L (by simp), hpL L hL, neg_neg]

/-- **A differential on a contracted curve** as one with values in a line bundle. -/
theorem hasLinePoles_of_mem_poleForms {X κ : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {ψ : X → OnePoint ℂ} {s : Bool} (hψ : ∀ x, ψ x = endPoint s) {node : κ → X × X} {S : Set X}
    {η : atlas ℂ X → ℂ → ℂ} (hη : η ∈ poleForms node S) {α : X → ℂ}
    (hα : ∀ x ∈ branches node ∪ S, HasSimpleResidue η x (α x)) (l : ℤ) :
    HasLinePoles ψ l (fun b => if b = s then η else 0) (branches node ∪ S) fun _ => α := by
  have hs : ∀ {b x}, ψ x ≠ framePole b → b = s := fun {b x} h => by
    by_contra hb
    refine h ((hψ x).trans ((framePole_not s).symm.trans (congrArg _ ?_)))
    cases b <;> cases s <;> simp_all
  refine ⟨fun b => ?_, fun e z hz c hc hcz => ?_, fun b x hx hb => ?_⟩
  · by_cases hb : b = s
    · subst hb
      have hset : (branches node ∪ S ∪ ψ ⁻¹' {framePole b})ᶜ = (branches node ∪ S)ᶜ := by
        rw [show ψ ⁻¹' {framePole b} = ∅ from eq_empty_of_forall_notMem fun x hx =>
          endPoint_ne_framePole b ((hψ x).symm.trans hx), union_empty]
      rw [if_pos rfl, hset]
      exact hη.1
    · rw [if_neg hb]
      exact zero_mem (formsOn _)
  · rw [hψ] at hcz
    cases s
    exacts [absurd (OnePoint.coe_injective hcz).symm hc, absurd hcz (OnePoint.infty_ne_coe c)]
  · rw [if_pos (hs hb)]
    exact hα x hx

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ} {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)} {f : StableMap g (h + n) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier} {l : ℤ}

/-- **The residues at the ends of the covers** that belong to given differentials on the curves of
the vertices and given residues at the points where two covers meet. -/
theorem exists_endResidues (hN : ∀ v, ¬ IsPoint Γ m v → (slots Γ m v).length = N v)
    (η : ∀ v : {v // ¬ IsPoint Γ m v}, poleForms (C v).node ((C v).mark '' endMarks Γ m v (N v)))
    (c : Crossing Γ m → ℂ) : ∃ ρ : Fin e × Bool → ℂ,
      (∀ v (hv : ¬ IsPoint Γ m v) (x : Fin (N v)) s, (slots Γ m v)[(x : ℕ)]? = some (.inl s) →
        HasSimpleResidue (η ⟨v, hv⟩ : atlas ℂ (C v).carrier → ℂ → ℂ) ((C v).mark x) (-ρ s)) ∧
      (∀ s t (hst : IsCrossing Γ m s t), ρ s = c ⟨(s, t), hst⟩ ∧ ρ t = -c ⟨(s, t), hst⟩) ∧
      ∀ s, IsPoint Γ m (slotVertex Γ m (.inl s)) →
        (∀ t, s ≠ t → slotVertex Γ m (.inl s) ≠ slotVertex Γ m (.inl t)) → ρ s = 0 := by
  have h : ∀ s : Fin e × Bool, ∃ r : ℂ,
      (∀ v (hv : ¬ IsPoint Γ m v) (x : Fin (N v)), (slots Γ m v)[(x : ℕ)]? = some (.inl s) →
        HasSimpleResidue (η ⟨v, hv⟩ : atlas ℂ (C v).carrier → ℂ → ℂ) ((C v).mark x) (-r)) ∧
      (∀ t (hst : IsCrossing Γ m s t), r = c ⟨(s, t), hst⟩) ∧
      (∀ t (hst : IsCrossing Γ m t s), r = -c ⟨(t, s), hst⟩) ∧
      (IsPoint Γ m (slotVertex Γ m (.inl s)) →
        (∀ t, s ≠ t → slotVertex Γ m (.inl s) ≠ slotVertex Γ m (.inl t)) → r = 0) := fun s => by
    by_cases hs : IsPoint Γ m (slotVertex Γ m (.inl s))
    · have h0 : ∀ v, ¬ IsPoint Γ m v → ∀ x : ℕ, (slots Γ m v)[x]? ≠ some (.inl s) :=
        fun v hv x hx => hv (slotVertex_of_getElem? hx ▸ hs)
      by_cases h1 : ∃ t, IsCrossing Γ m s t
      · obtain ⟨t, ht⟩ := h1
        refine ⟨c ⟨(s, t), ht⟩, fun v hv x hx => absurd hx (h0 v hv x), fun t' ht' => ?_,
          fun t' ht' => absurd ht' ht.not_isCrossing,
          fun _ h => absurd ht.slotVertex_eq.symm (h t ht.ne)⟩
        obtain rfl := ht.eq ht'
        rfl
      by_cases h2 : ∃ t, IsCrossing Γ m t s
      · obtain ⟨t, ht⟩ := h2
        refine ⟨-c ⟨(t, s), ht⟩, fun v hv x hx => absurd hx (h0 v hv x),
          fun t' ht' => absurd ⟨t', ht'⟩ h1, fun t' ht' => ?_,
          fun _ h => absurd ht.slotVertex_eq (h t ht.ne.symm)⟩
        obtain rfl : t = t' := by
          have h3 := ht.2.symm.trans ((congrArg (slots Γ m)
            (ht.slotVertex_eq.symm.trans ht'.slotVertex_eq)).trans ht'.2)
          simpa using h3
        rfl
      · exact ⟨0, fun v hv x hx => absurd hx (h0 v hv x), fun t ht => absurd ⟨t, ht⟩ h1,
          fun t ht => absurd ⟨t, ht⟩ h2, fun _ _ => rfl⟩
    · obtain ⟨x, hx, hsx⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inl s)
      rw [hN _ hs] at hx
      obtain ⟨r, hr⟩ := (η ⟨_, hs⟩).2.2.2 ((C _).mark ⟨x, hx⟩)
        ⟨⟨x, hx⟩, mem_endMarks.2 ⟨s, hsx⟩, rfl⟩
      refine ⟨-r, fun v hv x' hx' => ?_, fun t ht => absurd ht.1 hs,
        fun t ht => absurd (ht.slotVertex_eq ▸ ht.1) hs, fun h => absurd h hs⟩
      obtain rfl := slotVertex_of_getElem? hx'
      obtain rfl : x' = ⟨x, hx⟩ := Fin.ext ((List.getElem?_inj (by rw [hN _ hs]; exact x'.2)
        nodup_slots).1 (hx'.trans hsx.symm))
      rwa [neg_neg]
  choose ρ h1 h2 h3 h4 using h
  exact ⟨ρ, fun v hv x s hs => h1 s v hv x hs, fun s t hst => ⟨h2 s t hst, h3 t s hst⟩, h4⟩

/-- **Differentials on the parts** of an assembled map are the restrictions of one differential. -/
theorem IsAssembly.exists_hasLinePoles (hA : IsAssembly Γ m C f i j)
    {S : Set f.curve.carrier} (hS : IsClosed S)
    {τ : ∀ v : {v // ¬ IsPoint Γ m v}, Bool → atlas ℂ (C v).carrier → ℂ → ℂ}
    {β : ∀ v : {v // ¬ IsPoint Γ m v}, Bool → (C v).carrier → ℂ}
    (hτ : ∀ v : {v // ¬ IsPoint Γ m v},
      HasLinePoles (f.toFun ∘ i v) l (τ v) (i v ⁻¹' S) (β v))
    {σ : Fin e → Bool → atlas ℂ (OnePoint ℂ) → ℂ → ℂ} {α : Fin e → Bool → OnePoint ℂ → ℂ}
    (hσ : ∀ k, HasLinePoles (f.toFun ∘ j k) l (σ k) (j k ⁻¹' S) (α k)) :
    ∃ θ A, HasLinePoles f.toFun l θ S A ∧
      (∀ (v : {v // ¬ IsPoint Γ m v}) b, pullForm (i v) (θ b) = τ v b) ∧
      (∀ k b, pullForm (j k) (θ b) = σ k b) ∧
      (∀ (v : {v // ¬ IsPoint Γ m v}) b x, A b (i v x) = β v b x) ∧
      ∀ k b z, A b (j k z) = α k b z := by
  classical
  have hc := f.mdifferentiable.continuous
  have hv : ∀ v : {v // ¬ IsPoint Γ m v}, ∃ θ, HasLinePoles f.toFun l θ S
      (fun b => extend (i v) (β v b) 0) ∧ (∀ b, pullForm (i v) (θ b) = τ v b) ∧
      ∀ b (e : atlas ℂ f.curve.carrier) z, e.1.symm z ∉ range (i v) → θ b e z = 0 := fun v => by
    obtain ⟨h1, h2, -⟩ := hA.curve v v.2
    have := nonempty_carrier (C v)
    have := (C v).compactSpace
    exact (hτ v).exists_pullForm_eq rfl hS hc h2 h1 (isCompact_range h2.continuous).isClosed
  have hk : ∀ k, ∃ θ, HasLinePoles f.toFun l θ S (fun b => extend (j k) (α k b) 0) ∧
      (∀ b, pullForm (j k) (θ b) = σ k b) ∧
      ∀ b (e : atlas ℂ f.curve.carrier) z, e.1.symm z ∉ range (j k) → θ b e z = 0 := fun k => by
    obtain ⟨h1, h2, -⟩ := hA.cover k
    exact (hσ k).exists_pullForm_eq rfl hS hc h2 h1 (isCompact_range h2.continuous).isClosed
  choose θ₁ h1 h2 h3 using hv
  choose θ₂ h4 h5 h6 using hk
  have hsum := HasLinePoles.sum (s := Finset.univ) (θ := Sum.elim θ₁ θ₂)
    (a := Sum.elim (fun v b => extend (i v) (β v b) 0) fun k b => extend (j k) (α k b) 0)
    (by rintro (v | k) -; exacts [h1 v, h4 k])
  have hvv {v v' : {v // ¬ IsPoint Γ m v}} {x x'} (h : i v x = i v' x') : v = v' :=
    Subtype.ext (congrArg Sigma.fst (hA.curve_injective v.2 v'.2 h))
  refine ⟨_, _, hsum, fun v b => ?_, fun k b => ?_, fun v b x => ?_, fun k b z => ?_⟩
  · rw [Finset.sum_apply, map_sum, Finset.sum_eq_single_of_mem (.inl v) (Finset.mem_univ _)]
    · exact h2 v b
    · rintro (v' | k) - hv'
      · exact pullForm_eq_zero (R := range (i v')) (fun x ⟨x', hx'⟩ =>
          hv' (congrArg Sum.inl (hvv hx'))) (h3 v' b)
      · exact pullForm_eq_zero (R := range (j k)) (fun x ⟨x', hx'⟩ =>
          hA.curve_ne_cover v.2 x k x' hx'.symm) (h6 k b)
  · rw [Finset.sum_apply, map_sum, Finset.sum_eq_single_of_mem (.inr k) (Finset.mem_univ _)]
    · exact h5 k b
    · rintro (v | k') - hk'
      · exact pullForm_eq_zero (R := range (i v)) (fun x ⟨x', hx'⟩ =>
          hA.curve_ne_cover v.2 x' k x hx') (h3 v b)
      · exact pullForm_eq_zero (R := range (j k')) (fun x ⟨x', hx'⟩ =>
          hk' (congrArg Sum.inr (hA.cover_injective hx').1)) (h6 k' b)
  · rw [Finset.sum_apply, Finset.sum_apply,
      Finset.sum_eq_single_of_mem (.inl v) (Finset.mem_univ _)]
    · exact (hA.curve v v.2).2.1.injective.extend_apply _ _ x
    · rintro (v' | k) - hv'
      · exact extend_apply' _ _ _ fun ⟨x', hx'⟩ => hv' (congrArg Sum.inl (hvv hx'))
      · exact extend_apply' _ _ _ fun ⟨x', hx'⟩ => hA.curve_ne_cover v.2 x k x' hx'.symm
  · rw [Finset.sum_apply, Finset.sum_apply,
      Finset.sum_eq_single_of_mem (.inr k) (Finset.mem_univ _)]
    · exact (hA.cover k).2.1.injective.extend_apply _ _ z
    · rintro (v | k') - hk'
      · exact extend_apply' _ _ _ fun ⟨x', hx'⟩ => hA.curve_ne_cover v.2 x' k z hx'
      · exact extend_apply' _ _ _ fun ⟨x', hx'⟩ =>
          hk' (congrArg Sum.inr (hA.cover_injective hx').1)

/-- The residues of a differential with simple poles, as a function. -/
theorem exists_residues_of_mem_poleForms {X κ : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {node : κ → X × X} {S : Set X} {η : atlas ℂ X → ℂ → ℂ} (hη : η ∈ poleForms node S) :
    ∃ β : X → ℂ, ∀ x ∈ branches node ∪ S, HasSimpleResidue η x (β x) := by
  have h : ∀ x, ∃ r, x ∈ branches node ∪ S → HasSimpleResidue η x r := fun x => by
    by_cases hx : x ∈ branches node ∪ S
    · obtain (⟨k, rfl⟩ | ⟨k, rfl⟩) | hx := hx
      · exact (hη.2.1 k).imp fun r h _ => h.1
      · obtain ⟨r, h⟩ := hη.2.1 k
        exact ⟨-r, fun _ => h.2⟩
      · exact (hη.2.2 x hx).imp fun r h _ => h
    · exact ⟨0, fun h => absurd h hx⟩
  choose β hβ using h
  exact ⟨β, hβ⟩

namespace IsAssembly

/-- A frame that is defined at the end of a cover is determined by the end. -/
theorem eq_of_toFun_endPoint_ne (hA : IsAssembly Γ m C f i j) {s : Fin e × Bool} {b : Bool}
    (hb : f.toFun (j s.1 (endPoint s.2)) ≠ framePole b) : b = s.2 := by
  by_contra h
  refine hb ((hA.toFun_endPoint s).trans ((framePole_not _).symm.trans (congrArg _ ?_)))
  cases b <;> cases hs : s.2 <;> simp_all

/-- **Residues that fit together** are opposite at the nodes. -/
theorem exists_add_eq_zero (hA : IsAssembly Γ m C f i j)
    {η : ∀ v : {v // ¬ IsPoint Γ m v}, poleForms (C v).node ((C v).mark '' endMarks Γ m v (N v))}
    {β : ∀ v : {v // ¬ IsPoint Γ m v}, (C v).carrier → ℂ}
    (hβ : ∀ v : {v // ¬ IsPoint Γ m v},
      ∀ x ∈ branches (C v).node ∪ (C v).mark '' endMarks Γ m v (N v),
        HasSimpleResidue (η v : atlas ℂ (C v).carrier → ℂ → ℂ) x (β v x))
    {ρ : Fin e × Bool → ℂ}
    (hρ1 : ∀ v (hv : ¬ IsPoint Γ m v) (x : Fin (N v)) s, (slots Γ m v)[(x : ℕ)]? = some (.inl s) →
      HasSimpleResidue (η ⟨v, hv⟩ : atlas ℂ (C v).carrier → ℂ → ℂ) ((C v).mark x) (-ρ s))
    (hρ2 : ∀ s t, IsCrossing Γ m s t → ρ s + ρ t = 0) {A : Bool → f.curve.carrier → ℂ}
    (hAv : ∀ (v : {v // ¬ IsPoint Γ m v}) b x, A b (i v x) = β v x)
    (hAs : ∀ s : Fin e × Bool, A s.2 (j s.1 (endPoint s.2)) = ρ s) (b : Bool)
    {w : Sym2 f.curve.carrier} (hw : w ∈ f.curve.nodePairs) :
    ∃ x y, w = s(x, y) ∧ (f.toFun x ≠ framePole b → A b x + A b y = 0) := by
  obtain ⟨v, hv, _, ⟨k, rfl⟩, rfl⟩ | ⟨v, x, s, hv, hs, rfl⟩ | ⟨s, t, hst, hvt, hs, rfl⟩ :=
    (hA.mem_nodePairs w).1 hw
  · refine ⟨i v ((C v).node k).1, i v ((C v).node k).2, rfl, fun _ => ?_⟩
    obtain ⟨r, h1, h2⟩ := (η ⟨v, hv⟩).2.2.1 k
    rw [hAv ⟨v, hv⟩, hAv ⟨v, hv⟩, (hβ ⟨v, hv⟩ _ (.inl (.inl ⟨k, rfl⟩))).unique h1,
      (hβ ⟨v, hv⟩ _ (.inl (.inr ⟨k, rfl⟩))).unique h2, add_neg_cancel]
  · refine ⟨_, _, rfl, fun hb => ?_⟩
    obtain rfl := hA.eq_of_toFun_endPoint_ne (s := s) (by
      rwa [hA.toFun_endPoint, ← isRight_slotVertex (Γ := Γ) (m := m) s, slotVertex_of_getElem? hs,
        ← (hA.curve v hv).2.2 ((C v).mark x)])
    rw [hAv ⟨v, hv⟩, hAs, (hβ ⟨v, hv⟩ _ (.inr ⟨x, mem_endMarks.2 ⟨s, hs⟩, rfl⟩)).unique
      (hρ1 v hv x s hs), neg_add_cancel]
  · refine ⟨_, _, rfl, fun hb => ?_⟩
    have hst' : s.2 = t.2 := by
      rw [← isRight_slotVertex (Γ := Γ) (m := m) s, ← isRight_slotVertex (Γ := Γ) (m := m) t, hvt]
    obtain rfl := hA.eq_of_toFun_endPoint_ne hb
    rw [hAs, hst', hAs]
    obtain h | h := isCrossing_or hst hvt hs
    · exact hρ2 s t h
    · rw [add_comm]
      exact hρ2 t s h

/-- **A regular differential with given restrictions** to the curves of the vertices and to the
covers, if their residues fit together. -/
theorem exists_vertexForm_eq (hA : IsAssembly Γ m C f i j)
    (η : ∀ v : {v // ¬ IsPoint Γ m v}, poleForms (C v).node ((C v).mark '' endMarks Γ m v (N v)))
    {ρ : Fin e × Bool → ℂ}
    (hρ1 : ∀ v (hv : ¬ IsPoint Γ m v) (x : Fin (N v)) s, (slots Γ m v)[(x : ℕ)]? = some (.inl s) →
      HasSimpleResidue (η ⟨v, hv⟩ : atlas ℂ (C v).carrier → ℂ → ℂ) ((C v).mark x) (-ρ s))
    (hρ2 : ∀ s t, IsCrossing Γ m s t → ρ s + ρ t = 0)
    (hρ3 : ∀ s, IsPoint Γ m (slotVertex Γ m (.inl s)) →
      (∀ t, s ≠ t → slotVertex Γ m (.inl s) ≠ slotVertex Γ m (.inl t)) → ρ s = 0)
    {σ : Fin e → Bool → atlas ℂ (OnePoint ℂ) → ℂ → ℂ} {α : Fin e → Bool → OnePoint ℂ → ℂ}
    (hσ : ∀ k, HasLinePoles (OnePoint.map fun z : ℂ => z ^ (Γ.degree k : ℕ)) l (σ k)
      {((0 : ℂ) : OnePoint ℂ), ∞} (α k))
    (hα : ∀ s : Fin e × Bool, α s.1 s.2 (endPoint s.2) = ρ s) :
    ∃ θ : lineForms f.curve.node f.toFun l, (∀ v : {v // ¬ IsPoint Γ m v},
      hA.vertexForm l v.2 θ = η v) ∧ (∀ s, hA.endResidue l s θ = ρ s) ∧ ∀ k, ∀ z ≠ 0,
        pullForm (j k) ((θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) false)
          ⟨chartZero, chartZero_mem_atlas⟩ z = σ k false ⟨chartZero, chartZero_mem_atlas⟩ z := by
  have hc := f.mdifferentiable.continuous
  choose β hβ using fun v => exists_residues_of_mem_poleForms (η v).2
  obtain ⟨θ, A, hθ, hθv, hθk, hAv, hAk⟩ := hA.exists_hasLinePoles
    (finite_endSet (f := f) (j := j)).isClosed
    (fun v => (hA.mem_endSet_curve v.2).symm ▸
      hasLinePoles_of_mem_poleForms (hA.curve v v.2).2.2 (η v).2 (hβ v) l)
    fun k => by
      rw [hA.mem_endSet_cover, show f.toFun ∘ j k = _ from funext (hA.cover k).2.2]
      exact hσ k
  have hAs : ∀ s : Fin e × Bool, A s.2 (j s.1 (endPoint s.2)) = ρ s := fun s =>
    (hAk ..).trans (hα s)
  obtain ⟨θ', hθ', heq⟩ := hθ.exists_mem_lineForms (node := f.curve.node) finite_endSet hc
    subset_union_left (fun x hx => hA.exists_toFun_eq_framePole hx) f.toFun_node (fun b k hk => by
      obtain ⟨x, y, hxy, h⟩ := hA.exists_add_eq_zero hβ hρ1 hρ2 hAv hAs b ⟨k, rfl⟩
      obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 hxy
      · rw [h1] at hk
        rw [h1, h2]
        exact eq_neg_of_add_eq_zero_right (h hk)
      · rw [f.toFun_node, h2] at hk
        rw [h1, h2]
        exact eq_neg_of_add_eq_zero_left (h hk)) fun b x hx hb => by
      obtain ⟨s, rfl⟩ := hx.1.resolve_left hx.2
      have h1 := hA.mem_branches_cover.not.1 hx.2
      push Not at h1
      obtain rfl := hA.eq_of_toFun_endPoint_ne hb
      rw [hAs]
      exact hρ3 s h1.1 h1.2
  refine ⟨⟨θ', hθ'⟩, fun v => Subtype.ext (funext₂ fun e' z => ?_), fun s => ?_, fun k z hz => ?_⟩
  · by_cases hz : z ∈ e'.1.target ∩
        e'.1.symm ⁻¹' (branches (C v).node ∪ (C v).mark '' endMarks Γ m v (N v))ᶜ
    · rw [hA.coe_vertexForm v.2, ← show pullForm (i v) (θ v.1.isRight) = η v from
        (hθv v _).trans (if_pos rfl)]
      refine pullForm_congr fun e'' he'' => heq _ e'' _ (e''.1.map_source he'') ?_
      rw [e''.1.left_inv he'', ← mem_preimage, hA.mem_endSet_curve v.2]
      exact hz.2
    · exact (((hA.vertexForm l v.2 _).2.1 e' e').2.1 hz).trans (((η v).2.1 e' e').2.1 hz).symm
  · refine (hA.hasSimpleResidue_endResidue ⟨θ', hθ'⟩ s).unique
      (hasSimpleResidue_congr finite_endSet (heq s.2) ?_)
    rw [← hAs]
    exact hθ.hasSimpleResidue s.2 _ (.inr ⟨s, rfl⟩) (hA.toFun_endPoint_ne s)
  · refine (pullForm_congr fun e' he' => heq false e' _ (e'.1.map_source he') ?_).trans
      (congrFun (congrFun (hθk k false) _) z)
    rw [e'.1.left_inv he', ← mem_preimage, hA.mem_endSet_cover]
    exact not_or.2 ⟨fun h => hz (OnePoint.coe_injective h), OnePoint.coe_ne_infty z⟩

/-- **The coordinates of a differential are arbitrary**, if the line bundle has a positive degree
or the map is constant. -/
theorem bijective_formCoordinates (hA : IsAssembly Γ m C f i j) (hl : e = 0 ∨ 0 < l) :
    Bijective (hA.formCoordinates l) := by
  refine ⟨hA.injective_formCoordinates, fun ⟨η, c, q⟩ => ?_⟩
  have hpos (k : Fin e) : 0 < l * (Γ.degree k : ℕ) :=
    mul_pos (hl.resolve_left fun h => (h ▸ k).elim0) (Int.natCast_pos.2 (Γ.degree_pos k))
  obtain ⟨L, hL⟩ : ∃ L : Fin e → ℕ, ∀ k, (L k : ℤ) = l * (Γ.degree k : ℕ) :=
    ⟨_, fun k => Int.toNat_of_nonneg (hpos k).le⟩
  have hL0 : ∀ k, L k ≠ 0 := fun k h => (hpos k).ne' (by rw [← hL, h, Nat.cast_zero])
  obtain ⟨ρ, hρ1, hρ2, hρ3⟩ := exists_endResidues hA.length_slots η c
  let γ : Fin e → ℕ → ℂ := fun k r => if r = 0 then ρ (k, false) else if r = L k then -ρ (k, true)
    else if h : (r : ℤ) ∈ Finset.Ioo (0 : ℤ) (l * (Γ.degree k : ℕ)) then q k ⟨r, h⟩ else 0
  choose σ α hσ hσz hσ0 hσL using fun k =>
    exists_hasLinePoles_sum (Γ.degree_pos k).ne' (hL k) (γ k)
  obtain ⟨θ, h1, h2, h3⟩ := hA.exists_vertexForm_eq η hρ1
    (fun s t h => by rw [(hρ2 s t h).1, (hρ2 s t h).2, add_neg_cancel]) hρ3 hσ (by
      rintro ⟨k, _ | _⟩
      · exact (hσ0 k).trans (if_pos rfl)
      · refine (hσL k).trans ?_
        simp only [γ, if_neg (hL0 k), if_true, neg_neg])
  refine ⟨θ, Prod.ext (funext h1) (Prod.ext (funext fun p => ?_) (funext₂ fun k r => ?_))⟩
  · exact (h2 _).trans (hρ2 _ _ p.2).1
  · have hr := Finset.mem_Ioo.1 r.2
    have hr' : ((r : ℤ).toNat : ℤ) = r := Int.toNat_of_nonneg hr.1.le
    have hrL : (r : ℤ).toNat < L k :=
      Int.ofNat_lt.1 (hr'.trans_lt (hr.2.trans_eq (hL k).symm))
    change (hA.formPolynomial l k θ).coeff (r : ℤ).toNat = q k r
    rw [(hA.formPolynomial_eq_iff θ k).2 fun z hz => (h3 k z hz).trans (hσz k z hz),
      Polynomial.finsetSum_coeff, Finset.sum_eq_single (r : ℤ).toNat]
    · rw [Polynomial.coeff_monomial, if_pos rfl]
      simp only [γ]
      rw [if_neg (by omega), if_neg hrL.ne, dif_pos (by rw [hr']; exact r.2)]
      congr 1
      exact Subtype.ext hr'
    · exact fun r' _ hr' => by rw [Polynomial.coeff_monomial, if_neg hr']
    · exact fun h => absurd (Finset.mem_range.2 (hrL.trans (Nat.lt_succ_self _))) h

end IsAssembly

end GromovWitten.FixedMaps
