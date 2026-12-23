/-
The Euler classes of the sections and obstructions with given values at the discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BraneIntegral
import Canon.Lemmas.GromovWitten.FixedMaps.CentredSequence
import Canon.Lemmas.GromovWitten.FixedMaps.CentreLine

/-!
# Euler classes of sections with given values at the discs

Let discs be joined to the domain `C` of a stable map `f` to the resolved conifold `X`, and let `E`
be the sheaf of the sections of `f^*TX` with values in a space `V` at the discs.  On the fixed
stable maps with a numbered graph we compare the Euler classes of the bundles with the fibres
`H⁰(C, E)` and `H¹(C, E)` with those of `H⁰(C, f^*TX)` and `H¹(C, f^*TX)`.

## Main results

* `GromovWitten.FixedMaps.TorusBundle.HasFibres.isCompl_ker_range`: the action of the torus is
  semisimple.
* `GromovWitten.FixedMaps.eulerClass_moving_centredObstructions`,
  `GromovWitten.FixedMaps.eulerClass_fixed_centredObstructions`: the moving and the fixed parts.
* `GromovWitten.FixedMaps.eulerClass_moving_centreLine`,
  `GromovWitten.FixedMaps.eulerClass_fixed_centreLine`: the same for invariant discs whose boundary
  lies on the brane of a torus knot.
-/

open Function GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

namespace TorusBundle.HasFibres

variable {E E' : NaturalRepresentation Γ m}
  {B B' : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}

/-- The space of a natural representation with a torus bundle is the sum of the part that the torus
fixes and the part that it moves. -/
theorem isCompl_ker_range (hB : B.HasFibres E) (A : AssembledMap Γ m) :
    IsCompl (LinearMap.ker (E.action A)) (LinearMap.range (E.action A)) := by
  classical
  obtain ⟨ε, h1, -, -⟩ := hB
  have h2 (x i) : ε A (E.action A x) i = B.weight i • ε A x i := congrFun (h1 A x) i
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · rintro _ hx ⟨y, rfl⟩
    refine (ε A).map_eq_zero_iff.1 (funext fun i => ?_)
    have h3 := h2 (E.action A y) i
    rw [LinearMap.mem_ker.1 hx, map_zero] at h3
    rcases smul_eq_zero.1 h3.symm with h4 | h4
    · rw [h2, h4, zero_smul]
      rfl
    · exact h4
  · refine Submodule.mem_sup.2 ⟨(ε A).symm fun i => if B.weight i = 0 then ε A x i else 0, ?_,
      _, ⟨(ε A).symm fun i => (B.weight i)⁻¹ • ε A x i, rfl⟩,
      (ε A).injective (funext fun i => ?_)⟩
    · refine LinearMap.mem_ker.2 ((ε A).map_eq_zero_iff.1 (funext fun i => ?_))
      rw [h2, LinearEquiv.apply_symm_apply]
      split_ifs with h3
      · rw [h3, zero_smul]
        rfl
      · exact smul_zero _
    · rw [map_add]
      refine (congrArg₂ (· + ·) (congrFun ((ε A).apply_symm_apply _) i) (h2 _ i)).trans ?_
      rw [LinearEquiv.apply_symm_apply]
      by_cases h3 : B.weight i = 0
      · rw [if_pos h3, h3, zero_smul, add_zero]
      · rw [if_neg h3, smul_inv_smul₀ h3, zero_add]

/-- A vector that the torus fixes and that comes from some vector comes from one that the torus
fixes. -/
theorem exists_fixed_eq (hB : B.HasFibres E) (hB' : B'.HasFibres E') {A : AssembledMap Γ m}
    {f : E.space A →ₗ[ℂ] E'.space A} (hf : ∀ x, f (E.action A x) = E'.action A (f x))
    {x : E.space A} (hx : E'.action A (f x) = 0) : ∃ y, E.action A y = 0 ∧ f y = f x := by
  obtain ⟨y, hy, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((hB.isCompl_ker_range A).sup_eq_top.ge (Submodule.mem_top (x := x)))
  refine ⟨y, hy, ?_⟩
  have h1 : E'.action A (f (E.action A z)) = 0 := by
    rw [map_add, map_add, ← hf y, LinearMap.mem_ker.1 hy, map_zero, zero_add] at hx
    exact hx
  rw [map_add, left_eq_add, hf]
  exact Submodule.disjoint_def.1 (hB'.isCompl_ker_range A).disjoint _ (by rwa [← hf]) ⟨_, rfl⟩

end TorusBundle.HasFibres

/-- No tangent vector at the centre of a disc is fixed modulo the line of its movements. -/
theorem centreWeights_ne_zero {P Q : ℕ} (hP : 0 < P) (k : Fin 2) :
    ![(max P Q : ℕ) * (1 : ℂ), -(P + Q) * 1] k ≠ 0 := by
  have h : ((max P Q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (lt_max_of_lt_left hP).ne'
  have h' : (P + Q : ℂ) ≠ 0 := by exact_mod_cast (Nat.add_pos_left hP Q).ne'
  fin_cases k
  exacts [mul_ne_zero h one_ne_zero, mul_ne_zero (neg_ne_zero.2 h') one_ne_zero]

section

variable [Nonempty (AssembledMap Γ m)] (hg : ∀ v, 2 < 2 * (Γ.genus v : ℕ) + numPoints Γ m v)
  {κ : Type} [Fintype κ] {t : ℂ} {α : Fin 3 → ℂ} {V : Submodule ℂ (Fin 3 → ℂ)}
  (hV : ∀ v ∈ V, (fun i => α i.rev * v i) ∈ V) {q : (Fin 3 → ℂ) →ₗ[ℂ] κ → ℂ} (hq : Surjective q)
  (hqV : LinearMap.ker q = V) {β : κ → ℂ} (hβ : ∀ v k, q (fun i => α i.rev * v i) k = β k * q v k)
  (hβ0 : ∀ k, β k ≠ 0) {B₀ B₁ B₃ B₄ : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
  (h₀ : B₀.HasFibres (.centredSections Γ m t α V hV)) (h₁ : B₁.HasFibres (.tangentSections Γ m t α))
  (h₃ : B₃.HasFibres (.centredObstructions Γ m t α V hV))
  (h₄ : B₄.HasFibres (.tangentObstructions Γ m t α))

include hq hqV hβ hβ0

include h₀ h₁ h₃ h₄ in
/-- **The moving parts**: the Euler classes of the sections with given values at the discs. -/
theorem eulerClass_moving_centredObstructions :
    B₁.moving.eulerClass hg * B₃.moving.eulerClass hg =
      (∏ k, β k) ^ h • (B₀.moving.eulerClass hg * B₄.moving.eulerClass hg) := by
  obtain ⟨f₀, f₁, f₂, f₃, hf₀, hf₁, hf₂, hf₃, hi, e₁, e₂, e₃, hs⟩ :=
    exists_centredSequence (Γ := Γ) (m := m) (t := t) hV hq hqV hβ
  have h₂ := TorusBundle.HasFibres.pi fun i : Fin h => TorusBundle.HasFibres.pi fun k =>
    TorusBundle.hasFibres_line Γ m (.inl (Γ.leg i)) (β k)
  refine (TorusBundle.HasFibres.eulerClass_mul_eq_mul hg h₀ h₁ h₂ h₃ h₄ hf₀ hf₁ hf₂ hf₃ hi e₁ e₂ e₃
    hs (· ≠ 0)).trans ?_
  rw [mul_right_comm, Algebra.smul_def, mul_comm]
  refine congrArg (· * _) ((TorusBundle.eulerClass_moving_pi hg _).trans ?_)
  simp only [TorusBundle.eulerClass_moving_pi, TorusBundle.eulerClass_moving_line, hβ0, if_false]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_prod, map_pow]

include h₃ h₄ in
/-- **The fixed parts**: the torus fixes no vector of the quotient by `V`, so the obstructions do
not change. -/
theorem eulerClass_fixed_centredObstructions : B₃.fixed.eulerClass hg = B₄.fixed.eulerClass hg := by
  obtain ⟨-, -, f₂, f, -, -, hf₂, hf, -, -, -, e₃, hs⟩ :=
    exists_centredSequence (Γ := Γ) (m := m) (t := t) hV hq hqV hβ
  have h₂ := TorusBundle.HasFibres.pi fun i : Fin h => TorusBundle.HasFibres.pi fun k =>
    TorusBundle.hasFibres_line Γ m (.inl (Γ.leg i)) (β k)
  have key := h₃.fixed.eulerClass_eq_of_exact hg h₄.fixed
    (f := fun A => (f A).restrict fun x hx => by
      rw [LinearMap.mem_ker, ← hf.action, LinearMap.mem_ker.1 hx, map_zero]) (f' := fun A => 0)
    ⟨fun A x => map_zero _, fun I x => Subtype.ext (hf.map I x.1), fun H _ _ hx => hf.tendsTo H hx⟩
    ⟨fun A x => rfl, fun I x => (map_zero _).symm, fun H _ _ _ => h₃.fixed.tendsTo_zero H⟩
    (fun A y => ⟨fun _ => ?_, fun _ => rfl⟩) (fun A x => ⟨fun hx => ⟨0, ?_⟩, ?_⟩) fun _ => True
  · have htop (B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)) :
        (B.restrict fun _ => True).eulerClass hg = B.eulerClass hg :=
      (B.eulerClass_restrict hg _).trans (Finset.prod_congr rfl fun _ _ => if_pos trivial)
    exact (htop _).symm.trans (key.trans (htop _))
  · obtain ⟨x, hx⟩ := hs A y.1
    obtain ⟨z, hz, h5⟩ := h₃.exists_fixed_eq h₄ (hf.action A) (x := x) (by rw [hx]; exact y.2)
    exact ⟨⟨z, hz⟩, Subtype.ext (h5.trans hx)⟩
  · obtain ⟨y, hy⟩ := (e₃ A x.1).1 (congrArg Subtype.val hx)
    obtain ⟨z, hz, h5⟩ := h₂.exists_fixed_eq h₃ (hf₂.action A) (x := y) (by rw [hy]; exact x.2)
    obtain rfl : z = 0 := funext₂ fun j k =>
      (smul_eq_zero.1 (congrFun₂ hz j k)).resolve_left (hβ0 k)
    exact Subtype.ext ((map_zero (f₂ A)).symm.trans (h5.trans hy))
  · rintro ⟨y, rfl⟩
    exact map_zero _

end

variable [Nonempty (AssembledMap Γ m)] {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q)
  {hV : ∀ v ∈ centreLine P Q, (fun i => braneWeights P Q 1 i.rev * v i) ∈ centreLine P Q}
  {S W : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
  (hS : S.HasFibres (.centredSections Γ m (-(P + Q)) (braneWeights P Q 1) (centreLine P Q) hV))
  (hW : W.HasFibres (.centredObstructions Γ m (-(P + Q)) (braneWeights P Q 1) (centreLine P Q) hV))

include hP hQ hW

include hS in
/-- **The moving parts**, for the circle that fixes the brane of a torus knot and the sections whose
values at the discs are those of deformations of the discs. -/
theorem eulerClass_moving_centreLine :
    (conifoldSections Γ m (-(P + Q)) (braneWeights P Q 1)).moving.eulerClass
        (two_lt_numPoints Γ m) * W.moving.eulerClass (two_lt_numPoints Γ m) =
      (∏ _j : Fin h, (-(P + Q) * max P Q : ℂ)) • (S.moving.eulerClass (two_lt_numPoints Γ m) *
        (conifoldObstructions Γ m (-(P + Q)) (braneWeights P Q 1)).moving.eulerClass
          (two_lt_numPoints Γ m)) := by
  obtain ⟨q, hq, hqV, hβ⟩ := exists_centreQuotient hP hQ 1
  rw [eulerClass_moving_centredObstructions _ hV hq hqV hβ (centreWeights_ne_zero hP) hS
    (hasFibres_conifoldSections Γ m _ _) hW (hasFibres_conifoldObstructions Γ m (mul_one _)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.prod_univ_two]
  congr 2
  change (max P Q : ℕ) * (1 : ℂ) * (-(P + Q) * 1) = _
  ring

/-- **The fixed parts**, for the circle that fixes the brane of a torus knot and the sections whose
values at the discs are those of deformations of the discs. -/
theorem eulerClass_fixed_centreLine : W.fixed.eulerClass (two_lt_numPoints Γ m) =
    (conifoldObstructions Γ m (-(P + Q)) (braneWeights P Q 1)).fixed.eulerClass
      (two_lt_numPoints Γ m) := by
  obtain ⟨q, hq, hqV, hβ⟩ := exists_centreQuotient hP hQ 1
  exact eulerClass_fixed_centredObstructions _ hV hq hqV hβ (centreWeights_ne_zero hP) hW
    (hasFibres_conifoldObstructions Γ m (mul_one _))

end GromovWitten.FixedMaps
