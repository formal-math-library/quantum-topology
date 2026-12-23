/-
Vanishing of first cohomology over the division closure of a group with a chain.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.Acyclicity
import Canon.Lemmas.GroupTheory.VirtualFibring.Approximation
import Canon.Lemmas.GroupTheory.VirtualFibring.RowFiltration
import Mathlib.GroupTheory.Schreier

/-!
# First cohomology over the division closure

Let a group `Γ` with a chain act on the free chains of a simply connected complex whose first two
homology groups vanish and whose Euler characteristic is not negative.  Suppose that for an
integral character of a subgroup of finite index high cycles of degree one bound high chains.
Every cycle of degree two over the division closure has coordinates that are approximable at a
nonzero integral character of some term, so it is a boundary, and first cohomology with
coefficients in modules over the division closure vanishes.

## Main results

* `VirtualFibring.IsChain.exists_vecMul_eq`: exactness in degree two over the division closure.
* `VirtualFibring.IsChain.exists_eq_smul_sub`: crossed homomorphisms are principal.
-/

open MonoidAlgebra
open scoped Matrix

universe u

namespace VirtualFibring

variable {Γ : Type*} [Group Γ] {D : Type*} [DivisionRing D] {ι : Γ →* D}

/-- A group element other than the identity has image other than one. -/
theorem CosetIndependent.map_ne_one (hι : CosetIndependent ι) {g : Γ} (hg : g ≠ 1) : ι g ≠ 1 := by
  classical
  intro h
  have := hι ⊥ {g, 1} (fun k => if k = g then 1 else -1)
    (fun k _ => by split_ifs; exacts [one_mem _, neg_mem (one_mem _)])
    (fun a _ b _ hab => by rwa [Subgroup.mem_bot, inv_mul_eq_one] at hab)
    (by rw [Finset.sum_pair hg]; simp [h, Ne.symm hg]) g (Finset.mem_insert_self _ _)
  simp at this

variable {G : ℕ → Subgroup Γ}

/-- The homomorphism of the rational group algebra into the division closure of the first term. -/
noncomputable def IsChain.toClosure (h0 : G 0 = ⊤) (J : MonoidAlgebra ℚ Γ →+* D)
    (hJ : ∀ g, J (of ℚ Γ g) = ι g) : MonoidAlgebra ℚ Γ →+* divClosure ι (G 0) :=
  J.codRestrict (divClosure ι (G 0)) fun a =>
    cosetSpan_le_divClosure bot_le (map_mem_cosetSpan_bot J hJ fun g _ => by simp [h0])

variable [Group.FG Γ] [Infinite Γ] {I₀ I₁ I₂ I₃ : Type*} [Fintype I₀] [Fintype I₁] [Fintype I₂]
  [Fintype I₃]

omit [Fintype I₀] in
/-- **Exactness in degree two over the division closure.** -/
theorem IsChain.exists_vecMul_eq (hι : CosetIndependent ι) (h : IsChain G) (h0 : G 0 = ⊤)
    (J : MonoidAlgebra ℚ Γ →+* D) (hJ : ∀ g, J (of ℚ Γ g) = ι g)
    (M₁ : Matrix I₁ I₀ (MonoidAlgebra ℚ Γ)) (M₂ : Matrix I₂ I₁ (MonoidAlgebra ℚ Γ))
    (M₃ : Matrix I₃ I₂ (MonoidAlgebra ℚ Γ)) (h₂₁ : M₂ * M₁ = 0)
    (hexact : ∀ z, z ᵥ* M₂ = 0 → ∃ u, u ᵥ* M₃ = z)
    (hfill : ∀ N : Subgroup Γ, N.Normal → N.FiniteIndex →
      ∀ χ : N →* Multiplicative ℤ, Function.Surjective χ →
      ∀ φ : Γ → ℝ, (∀ (k : N) (g : Γ), φ (k * g) = (χ k).toAdd + φ g) →
      ∀ r : ℝ, ∃ r' : ℝ, ∀ z, z ᵥ* M₁ = 0 → (∀ p, ∀ g ∈ (z p).coeff.support, r' ≤ φ g) →
        ∃ w, w ᵥ* M₂ = z ∧ ∀ q, ∀ g ∈ (w q).coeff.support, r ≤ φ g)
    {x : I₂ → divClosure ι (G 0)} (hx : x ᵥ* M₂.map (toClosure h0 J hJ) = 0) :
    ∃ u, u ᵥ* M₃.map (toClosure h0 J hJ) = x := by
  classical
  have hinf : Infinite (G 0) := h0 ▸ Subgroup.topEquiv.toEquiv.infinite_iff.2 ‹_›
  obtain ⟨n, A, hA, -, hcl, happ⟩ := h.exists_isOpen_forall_isApproximable hι
    (Finset.univ.image fun q => (x q : D)) fun y hy => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hy
      exact (x q).2
  have hne : A.Nonempty := by
    by_contra hA'
    simpa [Set.not_nonempty_iff_eq_empty.1 hA'] using
      hcl ⟨fun _ => 0, fun _ _ => (add_zero 0).symm⟩
  obtain ⟨ψ₀, hψ₀, g₀, hg₀⟩ := exists_ne_zero_mem hA hne (h.exists_ne_zero n)
  have hfin : (G n).FiniteIndex := by
    have := h.finiteIndex n
    refine ⟨fun hi => this.index_ne_zero ?_⟩
    show (G n).relIndex (G 0) = 0
    rw [h0, Subgroup.relIndex_top_right, hi]
  have hnor : (G n).Normal := ⟨fun k hk g => h.normalised n g (by simp [h0]) k hk⟩
  have : (G n).FiniteIndex := hfin
  obtain ⟨c, χ, hc, hχ, hψ⟩ := exists_ofInt_mem hA hψ₀ hg₀
  set ψ := RealChars.ofInt c χ
  let R := h.transversal n
  -- heights from representatives
  choose rep hrep hrepN using fun g => R.exists_rep g (h0 ▸ Subgroup.mem_top g)
  let φ : Γ → ℝ := fun g => (χ ⟨g * (rep g)⁻¹, hrepN g⟩).toAdd
  have hφ : ∀ (k : G n) (g : Γ), φ (k * g) = (χ k).toAdd + φ g := fun k g => by
    have e : rep (k * g) = rep g := R.eq_of_mem _ (hrep _) _ (hrep _) (by
      have := (G n).mul_mem ((G n).inv_mem (hrepN (k * g)))
        ((G n).mul_mem k.2 (hrepN g))
      simpa [mul_assoc] using this)
    have e' : (⟨k * g * (rep (k * g))⁻¹, hrepN _⟩ : G n) = k * ⟨g * (rep g)⁻¹, hrepN g⟩ :=
      Subtype.ext (by simp [e, mul_assoc])
    simp [φ, e']
  have hmemF : ∀ (r : ℝ) (a : MonoidAlgebra ℚ Γ),
      J a ∈ R.rowFiltration hι ψ r ↔ ∀ g ∈ a.coeff.support, r ≤ c * φ g := fun r a => by
    rw [R.map_mem_rowFiltration_iff hι J hJ (fun g _ => by simp [h0])]
    refine forall₂_congr fun g _ => ⟨fun hg => ?_, fun hg u hu hu' => ?_⟩
    · have := hg _ (hrep g) (hrepN g)
      rwa [charEval_of_mem ψ (hrepN g)] at this
    · obtain rfl : u = rep g := R.eq_of_mem u hu _ (hrep g) (by
        simpa [mul_assoc] using (G n).mul_mem ((G n).inv_mem hu') (hrepN g))
      rw [charEval_of_mem ψ hu']
      exact hg
  let F : ℕ → AddSubgroup (divClosure ι (G 0)) := fun r =>
    (R.rowFiltration hι ψ (r : ℝ)).comap (divClosure ι (G 0)).subtype.toAddMonoidHom
  refine exists_vecMul_eq_of_dense (toClosure h0 J hJ) M₂ M₁ M₃ h₂₁ hexact F
    (fun r r' hr y hy => R.rowFiltration_mono hι (Nat.cast_le.2 hr) hy)
    (fun y hy => Subtype.ext (R.eq_zero_of_forall_mem_rowFiltration hι fun r =>
      R.rowFiltration_mono hι (Nat.le_ceil r) (hy _))) (fun y r => ?_) (fun r => ?_) hx fun q r => ?_
  · obtain ⟨e, he⟩ := R.exists_coe_le_cosetVal (ι := ι) (ψ := ψ) (y : D)
    exact ⟨⌈(r : ℝ) - e⌉₊, fun z hz => R.rowFiltration_mono hι
      (by linarith [Nat.le_ceil ((r : ℝ) - e)]) (R.mul_mem_rowFiltration hι hz y.2 he)⟩
  · obtain ⟨r'', hr''⟩ := hfill (G n) hnor hfin χ hχ φ hφ ((r : ℝ) / c)
    refine ⟨⌈c * r''⌉₊, fun z hz hzF => ?_⟩
    obtain ⟨w, hw, hwr⟩ := hr'' z hz fun p g hg => by
      have := (hmemF _ (z p)).1 (hzF p) g hg
      exact le_of_mul_le_mul_left ((Nat.le_ceil _).trans this) hc
    refine ⟨w, hw, fun p => (hmemF _ (w p)).2 fun g hg => ?_⟩
    exact (div_le_iff₀' hc).1 (hwr p g hg)
  · obtain ⟨a, -, ha⟩ := R.exists_sub_map_mem_rowFiltration hι J hJ
      (happ _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)) ψ hψ) R.one_mem_reps (r : ℝ)
    rw [map_one, one_mul] at ha
    exact ⟨a, ha⟩

/-- **First cohomology over the division closure vanishes.** -/
theorem IsChain.exists_eq_smul_sub [Nonempty I₀] [DecidableEq I₀] (hι : CosetIndependent ι)
    (h : IsChain G) (h0 : G 0 = ⊤)
    (J : MonoidAlgebra ℚ Γ →+* D) (hJ : ∀ g, J (of ℚ Γ g) = ι g)
    (M₁ : Matrix I₁ I₀ (MonoidAlgebra ℚ Γ)) (M₂ : Matrix I₂ I₁ (MonoidAlgebra ℚ Γ))
    (M₃ : Matrix I₃ I₂ (MonoidAlgebra ℚ Γ)) (h₂₁ : M₂ * M₁ = 0)
    (haug : ∀ p, MonoidAlgebra.lift ℚ ℚ Γ 1 (∑ v, M₁ p v) = 0)
    (hconn : ∀ g v, ∃ a, a ᵥ* M₁ = Pi.single v (MonoidAlgebra.of ℚ Γ g - 1))
    (hexact : ∀ z, z ᵥ* M₂ = 0 → ∃ u, u ᵥ* M₃ = z)
    (hcard : Fintype.card I₁ + Fintype.card I₃ ≤ Fintype.card I₀ + Fintype.card I₂)
    (hfill : ∀ N : Subgroup Γ, N.Normal → N.FiniteIndex →
      ∀ χ : N →* Multiplicative ℤ, Function.Surjective χ →
      ∀ φ : Γ → ℝ, (∀ (k : N) (g : Γ), φ (k * g) = (χ k).toAdd + φ g) →
      ∀ r : ℝ, ∃ r' : ℝ, ∀ z, z ᵥ* M₁ = 0 → (∀ p, ∀ g ∈ (z p).coeff.support, r' ≤ φ g) →
        ∃ w, w ᵥ* M₂ = z ∧ ∀ q, ∀ g ∈ (w q).coeff.support, r ≤ φ g)
    {V : Type u} [AddCommGroup V] [Module (divClosure ι (G 0)) V] (d : Γ → V)
    (hd : ∀ g k, d (g * k) = d g +
      (⟨ι g, map_mem_divClosure (h0 ▸ Subgroup.mem_top g)⟩ : divClosure ι (G 0)) • d k) :
    ∃ v : V, ∀ g, d g =
      (⟨ι g, map_mem_divClosure (h0 ▸ Subgroup.mem_top g)⟩ : divClosure ι (G 0)) • v - v := by
  have he : ∀ g, toClosure h0 J hJ (of ℚ Γ g) =
      (⟨ι g, map_mem_divClosure (h0 ▸ Subgroup.mem_top g)⟩ : divClosure ι (G 0)) :=
    fun g => Subtype.ext (hJ g)
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  obtain ⟨v, hv⟩ := exists_eq_smul_sub_of_complex (toClosure h0 J hJ) M₁ M₂ M₃ h₂₁ haug hconn
    ⟨g, fun e => hι.map_ne_one hg (by
      rw [he] at e
      exact congrArg Subtype.val e)⟩
    (fun x hx => h.exists_vecMul_eq hι h0 J hJ M₁ M₂ M₃ h₂₁ hexact hfill hx) hcard d
    fun g k => by rw [he]; exact hd g k
  exact ⟨v, fun g => by rw [hv g, he]⟩

end VirtualFibring
