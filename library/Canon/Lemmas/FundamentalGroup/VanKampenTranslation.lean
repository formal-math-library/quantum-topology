/-
Extending a family of homomorphisms into a commutative group across a two-sided collar.
-/
import Canon.Lemmas.FundamentalGroup.VanKampenSeparating

/-!
# Extending a family of homomorphisms across a collar

Let `Φ` be an open embedding of `B × ℝ` into a space `X` and `U` an open
set whose complement is the image of the height `0`.  A family of homomorphisms from the
fundamental groups of `U` into a commutative group that takes equal values on the two push-offs
of every loop of `B` extends to a family of homomorphisms from the fundamental groups of `X`.
None of `X`, `U` and `B` has to be connected or simply connected.

## Main results

* `VanKampen.exists_family_extension_of_collar`.
-/

open Set unitInterval Topology

namespace VanKampen

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {H : Type*} [CommGroup H]
  {Φ : B × ℝ → X} {U : Set X}

/-- A multiplicative, homotopy invariant function on paths, with values in a commutative group,
gives a family of homomorphisms of the fundamental groups that is compatible with the changes of
base point. -/
theorem exists_family_of_pathFunction {Ψ : ∀ a b : X, Path a b → H}
    (hmul : ∀ {a b c : X} (p : Path a b) (q : Path b c), Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (hhom : ∀ {a b : X} (p q : Path a b), p.Homotopic q → Ψ _ _ p = Ψ _ _ q) :
    ∃ φ : ∀ x : X, FundamentalGroup X x →* H,
      (∀ {x y : X} (p : Path x y) (g : FundamentalGroup X x),
        φ y (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) = φ x g) ∧
      ∀ {x : X} (p : Path x x),
        φ x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = Ψ _ _ p := by
  let val : ∀ x : X, FundamentalGroup X x → H := fun x c =>
    Quotient.liftOn c (fun l : Path x x => Ψ _ _ l) fun l l' hl => hhom l l' hl
  have hvmul : ∀ (x : X) (c c' : FundamentalGroup X x), val x (c * c') = val x c * val x c' := by
    intro x c c'
    obtain ⟨l, rfl⟩ : ∃ l : Path x x,
        c = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) :=
      Quotient.inductionOn c fun l => ⟨l, rfl⟩
    obtain ⟨l', rfl⟩ : ∃ l' : Path x x,
        c' = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l') :=
      Quotient.inductionOn c' fun l' => ⟨l', rfl⟩
    rw [FundamentalGroup.mul_def]
    show Ψ _ _ (l'.trans l) = Ψ _ _ l * Ψ _ _ l'
    rw [hmul, mul_comm]
  refine ⟨fun x => MonoidHom.mk' (val x) (hvmul x), fun {x y} p g => ?_, fun p => rfl⟩
  obtain ⟨l, rfl⟩ : ∃ l : Path x x,
      g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) :=
    Quotient.inductionOn g fun l => ⟨l, rfl⟩
  have h := FundamentalGroup.mk_trans_trans_symm p.symm l
  rw [Path.symm_symm] at h
  rw [← h]
  show Ψ _ _ ((p.symm.trans l).trans p) = Ψ _ _ l
  rw [hmul, hmul, mul_right_comm, ← hmul, hhom _ _ (Path.Homotopic.symm_trans _),
    map_refl_of_mul hmul, one_mul]

/-- **A family of homomorphisms extends across a collar.**  Let `Φ` be an open embedding of
`B × ℝ` into a space `X` and `U` an open set whose complement is the
image of the height `0`.  Let `f u`, for every point `u` of `U`, be a homomorphism from the
fundamental group of `U` at `u` to a commutative group, compatible with the changes of base
point, and suppose that for every loop of `B` the values on its push-offs to the heights
`-1` and `1` agree.  Then there is a compatible family on the fundamental groups of `X` that
restricts to `f`. -/
theorem exists_family_extension_of_collar
    (hΦ : IsOpenEmbedding Φ) (hU : IsOpen U) (hcut : Uᶜ = Φ '' {z : B × ℝ | z.2 = 0})
    (f : ∀ u : U, FundamentalGroup U u →* H)
    (hf : ∀ {u u' : U} (p : Path u u') (g : FundamentalGroup U u),
      f u' (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) = f u g)
    (ip im : C(B, U)) (hip : ∀ b, (ip b : X) = Φ (b, 1)) (him : ∀ b, (im b : X) = Φ (b, -1))
    (h : ∀ (b₀ : B) (g : FundamentalGroup B b₀),
      f (im b₀) (FundamentalGroup.map im b₀ g) = f (ip b₀) (FundamentalGroup.map ip b₀ g)) :
    ∃ φ : ∀ x : X, FundamentalGroup X x →* H,
      (∀ {x y : X} (p : Path x y) (g : FundamentalGroup X x),
        φ y (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) = φ x g) ∧
      ∀ (u : U) (g : FundamentalGroup U u),
        φ u (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u g) = f u g := by
  classical
  obtain ⟨Λ, hmul, hhom, hloop⟩ := exists_pathFunction_of_family f hf
  set Λ' : ∀ a b : X, Path a b → H := fun a b p =>
    if hp : ∀ t, p t ∈ U then Λ _ _ (p.subtypeMk hp) else 1 with hΛ'
  have hΛ'val : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ U),
      Λ' a b p = Λ _ _ (p.subtypeMk hp) := fun p hp => dif_pos hp
  have hcoc : IsCocycleOn U Λ' := by
    refine ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩
    · rw [hΛ'val _ (Path.trans_mem hp hq), hΛ'val p hp, hΛ'val q hq,
        Path.subtypeMk_trans p q hp hq, hmul]
    · rw [hΛ'val p hp, hΛ'val q hq]
      exact hhom _ _ hpq
  -- the quotient of the values on the two push-offs of a path of `B`
  set D : ∀ b b' : B, Path b b' → H := fun b b' β =>
    (Λ _ _ (β.map ip.continuous))⁻¹ * Λ _ _ (β.map im.continuous) with hD
  have hDmul : ∀ {b b' b'' : B} (β : Path b b') (β' : Path b' b''),
      D _ _ (β.trans β') = D _ _ β * D _ _ β' := by
    intro b b' b'' β β'
    simp only [hD, Path.map_trans, hmul, mul_inv_rev]
    ac_rfl
  have hDhom : ∀ {b b' : B} (β β' : Path b b'), β.Homotopic β' → D _ _ β = D _ _ β' := by
    intro b b' β β' hββ'
    simp only [hD]
    rw [hhom _ _ (hββ'.map im), hhom _ _ (hββ'.map ip)]
  have hDloop : ∀ (b₀ : B) (l : Path b₀ b₀), D _ _ l = 1 := by
    intro b₀ l
    simp only [hD]
    rw [hloop, hloop, inv_mul_eq_one]
    exact (h b₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).symm
  obtain ⟨rep, β₀, hrep⟩ := exists_pathComponent_representatives B
  have hDends : ∀ {a b : B} (p q : Path a b), D _ _ p = D _ _ q := by
    intro a b p q
    have hh : p.Homotopic ((p.trans q.symm).trans q) := by
      rw [← Path.Homotopic.Quotient.eq]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
    rw [hDhom _ _ hh, hDmul, hDloop, one_mul]
  have hcast : ∀ {a a' b : B} (p : Path a b) (q : Path a' b), a = a' → D _ _ p = D _ _ q := by
    rintro a a' b p q rfl
    exact hDends p q
  have hkey : ∀ {b b' : B} (β : Path b b'), D _ _ (β₀ b) * D _ _ β = D _ _ (β₀ b') := by
    intro b b' β
    rw [← hDmul]
    exact hcast _ _ (hrep b b' ⟨β⟩)
  have hτ : ∀ {b b' : B} (β : Path b b'),
      Λ' _ _ ((levelPath (-1) β).map hΦ.continuous) =
        (D _ _ (β₀ b))⁻¹ * Λ' _ _ ((levelPath 1 β).map hΦ.continuous) * D _ _ (β₀ b') := by
    intro b b' β
    have hm : ∀ t, ((levelPath (-1) β).map hΦ.continuous) t ∈ U := fun t => by
      have e : ((levelPath (-1) β).map hΦ.continuous) t = im (β t) := (him (β t)).symm
      rw [e]
      exact (im (β t)).2
    have hp : ∀ t, ((levelPath 1 β).map hΦ.continuous) t ∈ U := fun t => by
      have e : ((levelPath 1 β).map hΦ.continuous) t = ip (β t) := (hip (β t)).symm
      rw [e]
      exact (ip (β t)).2
    have em : Λ _ _ (((levelPath (-1) β).map hΦ.continuous).subtypeMk hm) =
        Λ _ _ (β.map im.continuous) :=
      congr_of_forall_eq Λ _ _ fun t =>
        Subtype.ext (show Φ (β t, -1) = (im (β t) : X) from (him (β t)).symm)
    have ep : Λ _ _ (((levelPath 1 β).map hΦ.continuous).subtypeMk hp) =
        Λ _ _ (β.map ip.continuous) :=
      congr_of_forall_eq Λ _ _ fun t =>
        Subtype.ext (show Φ (β t, 1) = (ip (β t) : X) from (hip (β t)).symm)
    rw [hΛ'val _ hm, hΛ'val _ hp, em, ep, ← hkey β]
    simp only [hD]
    rw [mul_mul_mul_comm]
    simp [mul_comm, mul_left_comm]
  obtain ⟨Ψ, h1, -, h3, h4⟩ := exists_extension_of_collar (L := H) hΦ hU hcut
    (τ := fun b => D _ _ (β₀ b)) hcoc hτ
  obtain ⟨φ, hφ, hφv⟩ := exists_family_of_pathFunction h3 h4
  refine ⟨φ, hφ, fun u g => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p : Path u u,
      g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
    Quotient.inductionOn g fun p => ⟨p, rfl⟩
  have hpU : ∀ t, (p.map continuous_subtype_val) t ∈ U := fun t => (p t).2
  have e : Λ _ _ ((p.map continuous_subtype_val).subtypeMk hpU) = Λ _ _ p :=
    congr_of_forall_eq Λ _ _ fun t => rfl
  show φ u (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (p.map continuous_subtype_val))) = _
  rw [hφv, h1 _ hpU, hΛ'val _ hpU, e, hloop]

end VanKampen
