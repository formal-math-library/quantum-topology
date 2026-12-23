/-
Orbit sums and a normal subgroup with finite quotient.
-/
import Canon.Lemmas.Covering.OrbitCount
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Index

/-!
# Orbit sums and a normal subgroup with finite quotient

Let a group `Γ` act on a set `A` with finitely many orbits and finite stabilisers.  The sum over
the orbits of an invariant function divided by the order of the stabiliser does not change,
up to the factor `#S`, when `Γ` is replaced by the kernel of a surjective homomorphism
`ψ : Γ →* S` to a finite group.  The groups may be infinite.

## Main results

* `MulAction.card_stabilizer_eq_card_stabilizer_mul_card_map`: the stabiliser of a point in `Γ`
  is an extension of its image in `S` by the stabiliser in the kernel.
* `MulAction.finsum_orbit_eq_finsum_orbit_div_card`: passing to a normal subgroup with finite
  quotient `S` multiplies the sum over the orbits by `#S`.
-/

open Function

namespace MulAction

variable {Γ Γ₁ S A A₁ : Type*} [Group Γ] [Group Γ₁] [Group S]

/-- Moving a point by a group element does not change the order of the image of its stabiliser
under a homomorphism. -/
theorem card_map_stabilizer_smul [MulAction Γ A] (ψ : Γ →* S) (g : Γ) (a : A) :
    Nat.card ((stabilizer Γ (g • a)).map ψ) = Nat.card ((stabilizer Γ a).map ψ) := by
  have h : ψ.comp (MulAut.conj g).toMonoidHom = (MulAut.conj (ψ g)).toMonoidHom.comp ψ := by
    ext x
    simp
  rw [stabilizer_smul_eq_stabilizer_map_conj, Subgroup.map_map, h, ← Subgroup.map_map]
  exact Subgroup.card_map_of_injective (MulAut.conj (ψ g)).injective

/-- Let the kernel of `ψ : Γ →* S` be the image of an injective homomorphism `ι : Γ₁ →* Γ`,
and let `Γ₁` act on `A₁`, identified with `A` by a bijection `glue` which carries the action of
`Γ₁` to the action of its image.  Then the order of the stabiliser of a point in `Γ` is the
order of its stabiliser in `Γ₁` times the order of the image in `S` of its stabiliser in
`Γ`. -/
theorem card_stabilizer_eq_card_stabilizer_mul_card_map [MulAction Γ A] [MulAction Γ₁ A₁]
    (ι : Γ₁ →* Γ) (ψ : Γ →* S) (hι : Injective ι) (hιψ : ι.range = ψ.ker) (glue : A₁ ≃ A)
    (hglue : ∀ (g₁ : Γ₁) (a₁ : A₁), glue (g₁ • a₁) = ι g₁ • glue a₁) (a₁ : A₁) :
    Nat.card (stabilizer Γ (glue a₁)) =
      Nat.card (stabilizer Γ₁ a₁) * Nat.card ((stabilizer Γ (glue a₁)).map ψ) := by
  let f : stabilizer Γ (glue a₁) →* S := ψ.comp (stabilizer Γ (glue a₁)).subtype
  have h1 : Nat.card f.ker * Nat.card f.range = Nat.card (stabilizer Γ (glue a₁)) := by
    rw [← Subgroup.index_ker]
    exact Subgroup.card_mul_index _
  have h2 : f.range = (stabilizer Γ (glue a₁)).map ψ := by
    rw [← MonoidHom.map_range, Subgroup.range_subtype]
  have hmem : ∀ g₁ : stabilizer Γ₁ a₁, ι g₁ ∈ stabilizer Γ (glue a₁) := fun g₁ => by
    rw [mem_stabilizer_iff, ← hglue, g₁.2]
  have hker : ∀ g₁ : stabilizer Γ₁ a₁, (⟨ι g₁, hmem g₁⟩ : stabilizer Γ (glue a₁)) ∈ f.ker :=
    fun g₁ => by
      have h : ι g₁ ∈ ψ.ker := hιψ ▸ ⟨g₁, rfl⟩
      exact MonoidHom.mem_ker.2 (MonoidHom.mem_ker.1 h)
  have h3 : Nat.card (stabilizer Γ₁ a₁) = Nat.card f.ker := by
    refine Nat.card_eq_of_bijective
      (fun g₁ : stabilizer Γ₁ a₁ => (⟨⟨ι g₁, hmem g₁⟩, hker g₁⟩ : f.ker)) ⟨?_, ?_⟩
    · intro x y hxy
      exact Subtype.ext (hι (congrArg (fun z : f.ker => ((z : stabilizer Γ (glue a₁)) : Γ)) hxy))
    · rintro ⟨⟨g, hg⟩, hgker⟩
      have hg' : g ∈ ψ.ker := MonoidHom.mem_ker.2 (MonoidHom.mem_ker.1 hgker)
      rw [← hιψ] at hg'
      obtain ⟨g₁, rfl⟩ := hg'
      refine ⟨⟨g₁, ?_⟩, rfl⟩
      rw [mem_stabilizer_iff]
      apply glue.injective
      rw [hglue]
      exact hg
  rw [h3, ← h2, h1]

/-- In the situation of `MulAction.card_stabilizer_eq_card_stabilizer_mul_card_map`, with `S`
finite and the stabilisers in `Γ` finite, two points of `A₁` whose images in `A` lie in one
orbit of `Γ` have stabilisers of the same order in `Γ₁`. -/
theorem card_stabilizer_eq_of_glue_eq_smul [Finite S] [MulAction Γ A] [MulAction Γ₁ A₁]
    (ι : Γ₁ →* Γ) (ψ : Γ →* S) (hι : Injective ι) (hιψ : ι.range = ψ.ker) (glue : A₁ ≃ A)
    (hglue : ∀ (g₁ : Γ₁) (a₁ : A₁), glue (g₁ • a₁) = ι g₁ • glue a₁) (a₁ a₁' : A₁) (g : Γ)
    (h : glue a₁' = g • glue a₁) :
    Nat.card (stabilizer Γ₁ a₁') = Nat.card (stabilizer Γ₁ a₁) := by
  have h1 := card_stabilizer_eq_card_stabilizer_mul_card_map ι ψ hι hιψ glue hglue a₁
  have h2 := card_stabilizer_eq_card_stabilizer_mul_card_map ι ψ hι hιψ glue hglue a₁'
  rw [h, card_map_stabilizer_smul,
    Nat.card_congr (stabilizerEquivStabilizer (g := g) (a := glue a₁) rfl).symm.toEquiv, h1] at h2
  exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h2).symm

/-- **Integration over the orbits of a normal subgroup with finite quotient.**  Let `Γ` act on
`A` with finitely many orbits and finite stabilisers, let `ψ : Γ →* S` be a surjective
homomorphism to a finite group, and let the kernel of `ψ` be given as the image of an injective
homomorphism `ι : Γ₁ →* Γ`, where `Γ₁` acts on a set `A₁` identified with `A` by a bijection
`glue` which carries the action of `Γ₁` to the action of its image.  Then for every
`Γ`-invariant function `F`, the sum of `F / #stabilizer` over the orbits of `Γ` is the sum of
`F / #stabilizer` over the orbits of `Γ₁`, divided by the order of `S`. -/
theorem finsum_orbit_eq_finsum_orbit_div_card (K : Type*) [Field K] [CharZero K] [Finite S]
    [MulAction Γ A] [MulAction Γ₁ A₁] (ι : Γ₁ →* Γ) (ψ : Γ →* S) (hι : Injective ι)
    (hψ : Surjective ψ) (hιψ : ι.range = ψ.ker) (glue : A₁ ≃ A)
    (hglue : ∀ (g₁ : Γ₁) (a₁ : A₁), glue (g₁ • a₁) = ι g₁ • glue a₁)
    [Finite (orbitRel.Quotient Γ A)] (hstab : ∀ a : A, Finite (stabilizer Γ a))
    (F : A → K) (hF : ∀ (g : Γ) (a : A), F (g • a) = F a)
    (r : orbitRel.Quotient Γ A → A) (hr : LeftInverse Quotient.mk'' r)
    (r₁ : orbitRel.Quotient Γ₁ A₁ → A₁) (hr₁ : LeftInverse Quotient.mk'' r₁) :
    ∑ᶠ c, F (r c) / (Nat.card (stabilizer Γ (r c)) : K) =
      (∑ᶠ e, F (glue (r₁ e)) / (Nat.card (stabilizer Γ₁ (r₁ e)) : K)) / (Nat.card S : K) := by
  classical
  -- a section of `ψ`
  set σ : S → Γ := surjInv hψ with hσdef
  have hσ : ∀ s, ψ (σ s) = s := surjInv_eq hψ
  have hkerι : ∀ g₁ : Γ₁, ψ (ι g₁) = 1 := fun g₁ => by
    have h : ι g₁ ∈ ψ.ker := hιψ ▸ ⟨g₁, rfl⟩
    exact MonoidHom.mem_ker.1 h
  have hιker : ∀ g : Γ, ψ g = 1 → ∃ g₁, ι g₁ = g := fun g hg => by
    have h : g ∈ ι.range := hιψ ▸ MonoidHom.mem_ker.2 hg
    exact h
  -- equality of two orbits of `Γ₁`, read in `A`
  have hmk : ∀ a₁ a₁' : A₁, (Quotient.mk'' a₁ : orbitRel.Quotient Γ₁ A₁) = Quotient.mk'' a₁' ↔
      ∃ g₁ : Γ₁, ι g₁ • glue a₁' = glue a₁ := by
    intro a₁ a₁'
    rw [Quotient.eq'', orbitRel_apply, mem_orbit_iff]
    constructor
    · rintro ⟨g₁, hg₁⟩
      exact ⟨g₁, by rw [← hglue, hg₁]⟩
    · rintro ⟨g₁, hg₁⟩
      exact ⟨g₁, glue.injective (by rw [hglue, hg₁])⟩
  -- two chosen points in one orbit of `Γ` belong to the same class
  have horb : ∀ (c c' : orbitRel.Quotient Γ A) (g : Γ), g • r c' = r c → c = c' := by
    intro c c' g h
    rw [← hr c, ← hr c']
    exact Quotient.sound' ⟨g, h⟩
  -- the orbits of `Γ₁` are parametrised by the orbits of `Γ` and the elements of `S`
  let Φ : orbitRel.Quotient Γ A × S → orbitRel.Quotient Γ₁ A₁ :=
    fun x => Quotient.mk'' (glue.symm (σ x.2 • r x.1))
  have hΦ : ∀ (c c' : orbitRel.Quotient Γ A) (s s' : S), Φ (c', s') = Φ (c, s) ↔
      c' = c ∧ s⁻¹ * s' ∈ (stabilizer Γ (r c)).map ψ := by
    intro c c' s s'
    simp only [Φ, hmk, Equiv.apply_symm_apply]
    constructor
    · rintro ⟨g₁, hg₁⟩
      have hcc : c' = c := by
        refine horb c' c ((σ s')⁻¹ * ι g₁ * σ s) ?_
        rw [mul_smul, mul_smul, hg₁, inv_smul_smul]
      subst hcc
      refine ⟨rfl, (σ s)⁻¹ * (ι g₁)⁻¹ * σ s', ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_stabilizer_iff, mul_smul, mul_smul, ← hg₁, inv_smul_smul,
          inv_smul_smul]
      · simp [hσ, hkerι]
    · rintro ⟨rfl, h, hh, hψh⟩
      obtain ⟨g₁, hg₁⟩ := hιker (σ s' * h⁻¹ * (σ s)⁻¹) (by
        rw [map_mul, map_mul, map_inv, map_inv, hψh, hσ, hσ]
        group)
      refine ⟨g₁, ?_⟩
      rw [hg₁, mul_smul, mul_smul, inv_smul_smul]
      rw [SetLike.mem_coe, mem_stabilizer_iff] at hh
      rw [inv_smul_eq_iff.2 hh.symm]
  have hsurj : Surjective Φ := by
    intro e
    induction e using Quotient.inductionOn' with
    | h a₁ =>
      obtain ⟨c, g, hg⟩ : ∃ (c : orbitRel.Quotient Γ A) (g : Γ), g • r c = glue a₁ := by
        have h := hr (Quotient.mk'' (glue a₁))
        rw [Quotient.eq'', orbitRel_apply, mem_orbit_iff] at h
        obtain ⟨g, hg⟩ := h
        exact ⟨_, g⁻¹, by rw [← hg, inv_smul_smul]⟩
      obtain ⟨g₁, hg₁⟩ := hιker (g * (σ (ψ g))⁻¹) (by rw [map_mul, map_inv, hσ, mul_inv_cancel])
      refine ⟨(c, ψ g), ?_⟩
      simp only [Φ, hmk, Equiv.apply_symm_apply]
      refine ⟨g₁⁻¹, ?_⟩
      rw [map_inv, hg₁, ← hg, ← mul_smul]
      congr 1
      group
  -- finiteness
  have := Fintype.ofFinite S
  have := Fintype.ofFinite (orbitRel.Quotient Γ A)
  have hfinE : Finite (orbitRel.Quotient Γ₁ A₁) := Finite.of_surjective Φ hsurj
  have := Fintype.ofFinite (orbitRel.Quotient Γ₁ A₁)
  -- the orders of the stabilisers
  let T : orbitRel.Quotient Γ A → ℕ := fun c => Nat.card (stabilizer Γ₁ (glue.symm (r c)))
  let m : orbitRel.Quotient Γ A → ℕ := fun c => Nat.card ((stabilizer Γ (r c)).map ψ)
  have hTm : ∀ c, Nat.card (stabilizer Γ (r c)) = T c * m c := fun c => by
    have h := card_stabilizer_eq_card_stabilizer_mul_card_map ι ψ hι hιψ glue hglue
      (glue.symm (r c))
    rwa [Equiv.apply_symm_apply] at h
  have hpos : ∀ c, T c * m c ≠ 0 := fun c => by
    rw [← hTm]
    have := hstab (r c)
    exact Nat.card_pos.ne'
  have hT : ∀ c, (T c : K) ≠ 0 := fun c => by
    exact_mod_cast (mul_ne_zero_iff.1 (hpos c)).1
  have hm : ∀ c, (m c : K) ≠ 0 := fun c => by
    exact_mod_cast (mul_ne_zero_iff.1 (hpos c)).2
  have hS : (Nat.card S : K) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := S)).ne'
  -- the value of the summand on the orbit with parameters `(c, s)`
  have hval : ∀ (c : orbitRel.Quotient Γ A) (s : S),
      F (glue (r₁ (Φ (c, s)))) / (Nat.card (stabilizer Γ₁ (r₁ (Φ (c, s)))) : K) =
        F (r c) / (T c : K) := by
    intro c s
    obtain ⟨g, hg⟩ : ∃ g : Γ, glue (r₁ (Φ (c, s))) = g • r c := by
      have h := hr₁ (Φ (c, s))
      simp only [Φ, hmk, Equiv.apply_symm_apply] at h
      obtain ⟨g₁, hg₁⟩ := h
      exact ⟨ι g₁ * σ s, by rw [mul_smul, hg₁]⟩
    rw [hg, hF, card_stabilizer_eq_of_glue_eq_smul ι ψ hι hιψ glue hglue
      (glue.symm (r c)) (r₁ (Φ (c, s))) g (by rw [Equiv.apply_symm_apply, hg])]
  -- the number of parameters of one orbit
  have hcard : ∀ (c : orbitRel.Quotient Γ A) (s : S),
      (Finset.univ.filter fun y : orbitRel.Quotient Γ A × S => Φ y = Φ (c, s)).card = m c := by
    intro c s
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    symm
    refine Nat.card_eq_of_bijective
      (fun t : (stabilizer Γ (r c)).map ψ =>
        (⟨(c, s * t), (hΦ c c s (s * t)).2 ⟨rfl, by rw [inv_mul_cancel_left]; exact t.2⟩⟩ :
          {y : orbitRel.Quotient Γ A × S // Φ y = Φ (c, s)})) ⟨?_, ?_⟩
    · intro t t' htt
      have h : s * (t : S) = s * (t' : S) := congrArg (fun y => y.1.2) htt
      exact Subtype.ext (mul_left_cancel h)
    · rintro ⟨⟨c', s'⟩, hy⟩
      obtain ⟨rfl, hs⟩ := (hΦ c c' s s').1 hy
      exact ⟨⟨s⁻¹ * s', hs⟩, Subtype.ext (by simp)⟩
  -- the sum over the orbits of `Γ₁`, as a sum over the parameters
  have hsum : ∑ e, F (glue (r₁ e)) / (Nat.card (stabilizer Γ₁ (r₁ e)) : K) =
      ∑ x : orbitRel.Quotient Γ A × S, F (r x.1) / ((T x.1 : K) * (m x.1 : K)) := by
    rw [← Finset.image_univ_of_surjective hsurj]
    refine Finset.sum_image' _ fun x _ => ?_
    obtain ⟨c, s⟩ := x
    rw [hval, Finset.sum_congr rfl (g := fun _ => F (r c) / ((T c : K) * (m c : K)))
      (fun y hy => by
        obtain ⟨c', s'⟩ := y
        obtain ⟨rfl, -⟩ := (hΦ c c' s s').1 (Finset.mem_filter.1 hy).2
        rfl),
      Finset.sum_const, hcard, nsmul_eq_mul, ← mul_div_assoc, mul_comm (m c : K),
      mul_div_mul_right _ _ (hm c)]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [← Finset.mul_sum, mul_div_right_comm, div_self hS, one_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hTm, Nat.cast_mul]

end MulAction
