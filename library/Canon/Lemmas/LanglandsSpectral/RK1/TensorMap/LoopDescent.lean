import Canon.Lemmas.LanglandsSpectral.HK.RootCoordinates

/-!
# Invertible modules with prescribed monodromy along a line

Let a ring `B₁` have an inclusion of `B` and two retractions `e₀, e₁` to it and an element with
values `0` and `1`, as the polynomials have, and let `D ⊆ B₁` be where the retractions agree.  The
elements of an invertible `B₁`-module, extended from `B`, whose value at the second end is the
image under an automorphism of that at the first form an invertible `D`-module, which spans.

See more: Swan, *On seminormality*, J. Algebra 67 (1980), 210–229.

## Main definitions and results

* `LanglandsSpectral.monodromyElements`.
* `LanglandsSpectral.invertible_monodromyElements`: they form an invertible module and span.
-/

universe u

open scoped TensorProduct

noncomputable section

namespace LanglandsSpectral

variable {B B₁ M N : Type u} [CommRing B] [CommRing B₁]
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B₁ N]

/-- The elements whose value at the second end is the image of that at the first. -/
def monodromyElements (ε₀ ε₁ : N →+ M) (a : M →+ M) : AddSubgroup N :=
  (ε₁ - a.comp ε₀).ker

omit [Module B M] [Module B₁ N] in
/-- An element has the monodromy `a` iff its second end value is `a` of the first. -/
theorem mem_monodromyElements {ε₀ ε₁ : N →+ M} {a : M →+ M} {n : N} :
    n ∈ monodromyElements ε₀ ε₁ a ↔ ε₁ n = a (ε₀ n) :=
  AddMonoidHom.mem_ker.trans sub_eq_zero

/-- The path from `1` to `v`. -/
abbrev pathElement (i : B →+* B₁) (t : B₁) (v : B) : B₁ := 1 - t + i v * t

variable [Module.Invertible B M] [Module.Invertible B₁ N]
  {i : B →+* B₁} {e₀ e₁ : B₁ →+* B} (h₀ : ∀ b, e₀ (i b) = b) (h₁ : ∀ b, e₁ (i b) = b)
  {t : B₁} (ht₀ : e₀ t = 0) (ht₁ : e₁ t = 1)
  {iN : M →+ N} (hiN : ∀ b m, iN (b • m) = i b • iN m)
  (hspan : Submodule.span B₁ (Set.range iN) = ⊤)
  {ε₀ ε₁ : N →+ M} (hε₀ : ∀ b n, ε₀ (b • n) = e₀ b • ε₀ n) (hε₁ : ∀ b n, ε₁ (b • n) = e₁ b • ε₁ n)
  (hi₀ : ∀ m, ε₀ (iN m) = m) (hi₁ : ∀ m, ε₁ (iN m) = m) (a : M ≃ₗ[B] M)

include hiN hspan hε₀ hε₁ hi₀ hi₁

omit [Module.Invertible B M] [Module.Invertible B₁ N] hiN hε₀ hε₁ hi₀ hi₁ in
/-- A form extended from `B` takes at either end the value of the form. -/
theorem apply_end_extended {e : B₁ →+* B} {ε : N →+ M} (he : ∀ b, e (i b) = b)
    (hε : ∀ b n, ε (b • n) = e b • ε n) (hi : ∀ m, ε (iN m) = m) {φ : Module.Dual B₁ N}
    {ψ : Module.Dual B M} (hφ : ∀ m, φ (iN m) = i (ψ m)) (n : N) : e (φ n) = ψ (ε n) := by
  have hn : n ∈ Submodule.span B₁ (Set.range iN) := hspan ▸ Submodule.mem_top
  induction hn using Submodule.span_induction with
  | mem n hn =>
    obtain ⟨m, rfl⟩ := hn
    rw [hφ, he, hi]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  | smul b y _ hy => rw [map_smul, smul_eq_mul, map_mul, hy, hε, map_smul, smul_eq_mul]

omit hε₀ hε₁ hi₀ hi₁ in
/-- Generators of `M` with forms of contraction one have extended forms. -/
theorem exists_extended_forms :
    ∃ (n : ℕ) (m : Fin n → M) (ψ : Fin n → Module.Dual B M) (φ : Fin n → Module.Dual B₁ N),
      (∑ q, ψ q (m q) = 1) ∧ (∀ q y, φ q (iN y) = i (ψ q y)) ∧
        ∀ y, ∑ q, φ q y • iN (m q) = y := by
  classical
  obtain ⟨n, m, ψ, hψ⟩ := exists_invertible_coordinates (R := B) (M := M)
  have hx : ∀ y, ∑ q, ψ q y • m q = y := sum_apply_smul_eq hψ
  have hgen : Submodule.span B₁ (Set.range fun q => iN (m q)) = ⊤ := by
    refine top_unique (hspan.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨y, rfl⟩
    rw [← hx y, map_sum]
    exact Submodule.sum_mem _ fun q _ => hiN _ _ ▸
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  obtain ⟨z, hz⟩ := (Module.Invertible.bijective (R := B₁) (M := N)).2 1
  have hex : ∀ z : Module.Dual B₁ N ⊗[B₁] N, ∃ φ' : Fin n → Module.Dual B₁ N,
      contractLeft B₁ N z = ∑ q, φ' q (iN (m q)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add z z' hz hz' =>
      obtain ⟨φ', hφ⟩ := hz
      obtain ⟨φ'', hφ'⟩ := hz'
      exact ⟨φ' + φ'', by simp [map_add, hφ, hφ', Finset.sum_add_distrib]⟩
    | tmul θ y =>
      have hy : y ∈ Submodule.span B₁ (Set.range fun q => iN (m q)) := hgen ▸ Submodule.mem_top
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B₁).1 hy
      exact ⟨fun q => c q • θ, by simp [map_sum]⟩
  obtain ⟨φ', hφ'⟩ := hex z
  rw [hz] at hφ'
  let φ : Fin n → Module.Dual B₁ N := fun q => ∑ l, i (ψ q (m l)) • φ' l
  have hφ : ∀ q y, φ q (iN y) = i (ψ q y) := fun q y => by
    calc φ q (iN y) = ∑ l, φ' l (iN (ψ q (m l) • y)) := by simp [φ, hiN]
      _ = ∑ l, φ' l (iN (ψ q y • m l)) :=
          Finset.sum_congr rfl fun l _ => by rw [Module.Invertible.apply_smul_eq_swap]
      _ = i (ψ q y) := by simp [hiN, ← Finset.mul_sum, ← hφ']
  refine ⟨n, m, ψ, φ, hψ, hφ, fun y => ?_⟩
  have hy : y ∈ Submodule.span B₁ (Set.range iN) := hspan ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, rfl⟩ := hy
    conv_rhs => rw [← hx y, map_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [hφ, hiN]
  | zero => simp
  | add y y' _ _ hy hy' => simp [add_smul, Finset.sum_add_distrib, hy, hy']
  | smul b y _ hy => simp [mul_smul, ← Finset.smul_sum, hy]

omit [Module.Invertible B₁ N] hε₀ hε₁ hi₀ hi₁ hiN hspan in
/-- An automorphism of an invertible module is multiplication by a unit. -/
theorem exists_unit_apply_eq : ∃ v : Bˣ, ∀ x, a x = (v : B) • x := by
  obtain ⟨v, hv⟩ := (Module.Invertible.toModuleEnd_bijective (R := B) (M := M)).2 a.toLinearMap
  obtain ⟨w, hw⟩ :=
    (Module.Invertible.toModuleEnd_bijective (R := B) (M := M)).2 a.symm.toLinearMap
  have hv' : ∀ x, a x = v • x := fun x => (LinearMap.congr_fun hv x).symm
  have hw' : ∀ x, a.symm x = w • x := fun x => (LinearMap.congr_fun hw x).symm
  have h : v * w = 1 := (Module.Invertible.toModuleEnd_bijective (R := B) (M := M)).1
    (LinearMap.ext fun x => by
      change (v * w) • x = (1 : B) • x
      rw [one_smul, mul_smul, ← hw' x, ← hv', a.apply_symm_apply])
  exact ⟨⟨v, w, h, (mul_comm w v).trans h⟩, hv'⟩

include h₀ h₁ ht₀ ht₁

/-- **The elements with prescribed monodromy form an invertible module over the subring where
the ends agree, and span.** -/
theorem invertible_monodromyElements {D : Type u} [CommRing D] {j : D →+* B₁}
    (hj : Function.Injective j)
    (hrange : ∀ z, e₀ z = e₁ z → z ∈ Set.range j)
    [Module D (monodromyElements ε₀ ε₁ a.toAddMonoidHom)]
    (hsmul : ∀ (d : D) (n : monodromyElements ε₀ ε₁ a.toAddMonoidHom),
      ((d • n : monodromyElements ε₀ ε₁ a.toAddMonoidHom) : N) = j d • (n : N)) :
    Module.Invertible D (monodromyElements ε₀ ε₁ a.toAddMonoidHom) ∧
      Submodule.span B₁ (monodromyElements ε₀ ε₁ a.toAddMonoidHom : Set N) = ⊤ := by
  obtain ⟨v, hv⟩ := exists_unit_apply_eq a
  obtain ⟨n, m, ψ, φ, hψ, hφ, hexp⟩ := exists_extended_forms hiN hspan
  let P := pathElement i t (v : B)
  let P' := pathElement i t ((v⁻¹ : Bˣ) : B)
  let E := 1 - P * P'
  let f : Bool → B₁ := fun b => cond b P E
  let g : Bool → B₁ := fun b => cond b (P' * (1 + E)) E
  have hP₀ : e₀ P = 1 ∧ e₀ P' = 1 := by simp [P, P', ht₀]
  have hP₁ : e₁ P = v ∧ e₁ P' = ((v⁻¹ : Bˣ) : B) := by simp [P, P', ht₁, h₁]
  have hE₀ : e₀ E = 0 := by simp [E, hP₀]
  have hE₁ : e₁ E = 0 := by simp [E, hP₁]
  have hf : ∀ b, e₁ (f b) = (v : B) * e₀ (f b) := fun b => by
    cases b <;> simp [f, hP₀, hP₁, hE₀, hE₁]
  have hg : ∀ b, e₁ (g b) = ((v⁻¹ : Bˣ) : B) * e₀ (g b) := fun b => by
    cases b <;> simp [g, hP₀, hP₁, hE₀, hE₁]
  have hfg : f true * g true + f false * g false = 1 := by
    simp only [f, g, cond, E]
    ring
  let Q := monodromyElements ε₀ ε₁ a.toAddMonoidHom
  let x : ULift.{u} (Bool × Fin n) → Q := fun q => ⟨f q.down.1 • iN (m q.down.2),
    mem_monodromyElements.2 (by
      change _ = a _
      rw [hε₀, hε₁, hi₀, hi₁, hv, smul_smul, hf])⟩
  have hmem : ∀ (q : Bool × Fin n) (y : Q), g q.1 * φ q.2 y ∈ Set.range j := fun q y => by
    refine hrange _ ?_
    have hy : ε₁ (y : N) = a (ε₀ (y : N)) := mem_monodromyElements.1 y.2
    rw [map_mul, map_mul, hg, apply_end_extended hspan h₀ hε₀ hi₀ (hφ q.2),
      apply_end_extended hspan h₁ hε₁ hi₁ (hφ q.2), hy, hv, map_smul,
      smul_eq_mul, mul_mul_mul_comm, Units.inv_mul, one_mul]
  choose c hc using hmem
  let χ : ULift.{u} (Bool × Fin n) → Module.Dual D Q := fun q =>
    { toFun := fun y => c q.down y
      map_add' := fun y y' => hj (by simp only [map_add, hc, AddSubgroup.coe_add, mul_add])
      map_smul' := fun d y => hj (by
        simp only [RingHom.id_apply, smul_eq_mul, map_mul, hc, hsmul, map_smul]
        ring) }
  have hχ : ∀ q (y : Q), j (χ q y) = g q.down.1 * φ q.down.2 y := fun q y => hc q.down y
  refine ⟨invertible_of_coordinates x χ (hj ?_) (fun y => Subtype.ext ?_)
    (fun q y y' => Subtype.ext ?_), ?_⟩
  · rw [map_sum, map_one, Fintype.sum_equiv Equiv.ulift _ (fun p : Bool × Fin n =>
      g p.1 * φ p.2 (f p.1 • iN (m p.2))) fun q => hχ q _]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [map_smul, smul_eq_mul, hφ, ← mul_assoc, ← Finset.mul_sum]
    rw [← map_sum, hψ, map_one, mul_one, mul_one, mul_comm (g true), mul_comm (g false), hfg]
  · refine (map_sum Q.subtype _ _).trans ?_
    rw [Fintype.sum_equiv Equiv.ulift _ (fun p : Bool × Fin n =>
      (g p.1 * φ p.2 y) • (f p.1 • iN (m p.2))) fun q => by
        rw [AddSubgroup.coe_subtype, hsmul, hχ]; rfl]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    conv_rhs => rw [← hexp (y : N)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    calc _ = (f true * g true + f false * g false) * φ p y := by ring
      _ = _ := by rw [hfg, one_mul]
  · rw [hsmul, hsmul, hχ, hχ, mul_smul, mul_smul, Module.Invertible.apply_smul_eq_swap]
  · refine top_unique (fun y _ => ?_)
    rw [← hexp y]
    refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
    rw [show iN (m p) = g true • f true • iN (m p) + g false • f false • iN (m p) by
      rw [smul_smul, smul_smul, ← add_smul, mul_comm, mul_comm (g false), hfg, one_smul]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (x ⟨true, p⟩).2))
      (Submodule.smul_mem _ _ (Submodule.subset_span (x ⟨false, p⟩).2))

end LanglandsSpectral

end
