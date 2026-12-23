import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.Lift

/-!
# A criterion for planar elements

An element of the stabiliser of the surface word that maps every side into the group of the sides
and every circle to a conjugate of a circle, in either direction, is planar.  A word in the sides
conjugate in the whole group to a circle is, by retraction of the levels of the first generators,
conjugate among such words to one of its sides, and the surface word fixes the directions.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_conj_side_of_conj_genA`: conjugates
  of circles among the words in the sides.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_braid_of_classes`: the braid of an
  endomorphism.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.mem_planarStabilizer_of_classes`: the
  criterion. -/

open FreeGroup hiding map_mul map_inv map_one

open Braid

open FurtherProofs.DInvariant.Surface.Johnson (genA genB wordStabilizer)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {g : ℕ}

/-- A word in the sides conjugate to a power of a circle is, among such words, conjugate to the
power of one of its sides, the second reversed. -/
theorem exists_conj_side_of_conj_genA {z : FreeGroup (Fin (g * 2))}
    {w : FreeGroup (Fin g ⊕ Fin g)} {i : Fin g} {n : ℤ}
    (h : sideHom g z = w * genA i ^ n * w⁻¹) (hz : z ≠ 1) :
    ∃ u, z = u * of (sideA i) ^ n * u⁻¹ ∨ z = u * of (sideB i) ^ (-n) * u⁻¹ := by
  let φ : Multiplicative ℤ →* MulAut (FreeGroup (Fin g × ℤ)) :=
    zpowersHom _ (freeGroupCongr ((Equiv.refl (Fin g)).prodCongr (Equiv.addRight (1 : ℤ))))
  let ψ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g × ℤ) ⋊[φ] Multiplicative ℤ :=
    FreeGroup.lift (Sum.elim (fun j => .inl (of (j, 0))) fun _ => .inr (Multiplicative.ofAdd 1))
  let θ : FreeGroup (Fin (g * 2)) →* FreeGroup (Fin g × ℤ) := FreeGroup.lift fun k =>
    if (finProdFinEquiv.symm k).2 = 0 then of ((finProdFinEquiv.symm k).1, 0)
    else (of ((finProdFinEquiv.symm k).1, 1))⁻¹
  let ρ : FreeGroup (Fin g × ℤ) →* FreeGroup (Fin (g * 2)) := FreeGroup.lift fun p =>
    if p.2 = 0 then of (sideA p.1) else if p.2 = 1 then (of (sideB p.1))⁻¹ else 1
  have hshift : ∀ (m : Multiplicative ℤ) (p : Fin g × ℤ),
      φ m (of p) = of (p.1, p.2 + m.toAdd) := by
    intro m p
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective m
    simp only [φ, zpowersHom_apply, toAdd_ofAdd]
    induction m generalizing p with
    | zero => simp
    | succ m ih =>
      rw [zpow_add_one, MulAut.mul_apply,
        show (freeGroupCongr ((Equiv.refl (Fin g)).prodCongr (Equiv.addRight (1 : ℤ)))) (of p) =
          of (p.1, p.2 + 1) by simp [Prod.map_def], ih]
      rw [add_assoc, add_comm 1 (m : ℤ)]
    | pred m ih =>
      rw [zpow_sub_one, MulAut.mul_apply, MulAut.inv_apply,
        show (freeGroupCongr ((Equiv.refl (Fin g)).prodCongr (Equiv.addRight (1 : ℤ)))).symm
          (of p) = of (p.1, p.2 - 1) by simp [Prod.map_def, sub_eq_add_neg], ih]
      rw [sub_add, sub_eq_add_neg]
      congr 2
      ring
  have hψ : ∀ y, ψ (sideHom g y) = SemidirectProduct.inl (θ y) := fun y =>
    DFunLike.congr_fun (f := ψ.comp (sideHom g)) (g := SemidirectProduct.inl.comp θ)
      (ext_hom _ _ fun k => by
        obtain ⟨j, rfl | rfl⟩ := exists_eq_sideA_or_sideB k
        · simp only [MonoidHom.comp_apply, sideHom_of, sideWord_sideA, ψ, θ, genA, lift_apply_of,
            Sum.elim_inl, symm_sideA, if_true]
        · simp only [MonoidHom.comp_apply, sideHom_of, sideWord_sideB, ψ, θ, genA, genB, map_mul,
            map_inv, lift_apply_of, Sum.elim_inl, Sum.elim_inr, symm_sideB,
            if_neg (by decide : (1 : Fin 2) ≠ 0)]
          rw [← map_inv SemidirectProduct.inl, ← map_inv SemidirectProduct.inl,
            ← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut, map_inv (φ _), hshift]
          simp) y
  have hρ : ∀ y, ρ (θ y) = y := fun y =>
    DFunLike.congr_fun (f := ρ.comp θ) (g := MonoidHom.id _) (ext_hom _ _ fun k => by
      obtain ⟨j, rfl | rfl⟩ := exists_eq_sideA_or_sideB k <;>
        simp only [ρ, θ, MonoidHom.comp_apply, MonoidHom.id_apply, lift_apply_of, symm_sideA,
          symm_sideB, if_true, map_inv, one_ne_zero, if_false, inv_inv]) y
  set l := (ψ w).left
  set m := (ψ w).right
  have hθ : θ z = l * of (i, m.toAdd) ^ n * l⁻¹ := by
    have e := congrArg ψ h
    rw [hψ, map_mul, map_mul, map_zpow, map_inv,
      show ψ (genA i) = SemidirectProduct.inl (of (i, 0)) from lift_apply_of ..,
      show ψ w = SemidirectProduct.inl l * SemidirectProduct.inr m from
        ((ψ w).inl_left_mul_inr_right).symm,
      ← map_zpow] at e
    refine SemidirectProduct.inl_injective (e.trans ?_)
    rw [mul_inv_rev, ← map_inv (SemidirectProduct.inr (φ := φ))]
    calc SemidirectProduct.inl l * SemidirectProduct.inr m *
          SemidirectProduct.inl (of (i, (0 : ℤ)) ^ n) *
            (SemidirectProduct.inr m⁻¹ * (SemidirectProduct.inl l)⁻¹)
        = SemidirectProduct.inl l * (SemidirectProduct.inr m *
          SemidirectProduct.inl (of (i, (0 : ℤ)) ^ n) * SemidirectProduct.inr m⁻¹) *
            (SemidirectProduct.inl l)⁻¹ := by group
      _ = _ := by rw [← SemidirectProduct.inl_aut, map_zpow (φ m), hshift]; simp
  have e := hρ z
  rw [hθ, map_mul, map_mul, map_zpow, map_inv] at e
  refine ⟨ρ l, ?_⟩
  by_cases h0 : m.toAdd = 0
  · left
    rw [← e]
    simp [ρ, h0]
  by_cases h1 : m.toAdd = 1
  · right
    rw [← e]
    simp [ρ, h1]
  · exact absurd (e.symm.trans (by simp [ρ, h0, h1])) hz

/-- **The braid of an endomorphism known by classes**: an endomorphism that fixes the surface
word, sends sides to words in the sides and circles to conjugates of circles in either direction
acts on the sides by a braid. -/
theorem exists_braid_of_classes {h : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g)}
    (hrel : h (Surface.surfaceRelator g) = Surface.surfaceRelator g)
    (hP : ∀ k, h (sideWord k) ∈ (sideHom g).range)
    (hA : ∀ i, ∃ (w : FreeGroup (Fin g ⊕ Fin g)) (j : Fin g) (n : ℤ), (n = 1 ∨ n = -1) ∧
      h (genA i) = w * genA j ^ n * w⁻¹) :
    ∃ β, ∀ y, h (sideHom g y) = sideHom g (artinRepresentation (g * 2) β y) := by
  classical
  choose z hz using hP
  have hconj : ∀ k, ∃ (u : FreeGroup (Fin (g * 2))) (k' : Fin (g * 2)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      z k = u * of k' ^ ε * u⁻¹ := fun k => by
    obtain ⟨i, hk⟩ := exists_eq_sideA_or_sideB k
    obtain ⟨w, j, n, hn, hw⟩ := hA i
    obtain ⟨v, m, hm, hv⟩ :
        ∃ v, ∃ m : ℤ, (m = 1 ∨ m = -1) ∧ sideHom g (z k) = v * genA j ^ m * v⁻¹ := by
      rcases hk with rfl | rfl
      · exact ⟨w, n, hn, by rw [hz, sideWord_sideA, hw]⟩
      · refine ⟨h (genB i) * w, -n, by omega, ?_⟩
        rw [hz, sideWord_sideB, map_mul, map_mul, map_inv, map_inv, hw, zpow_neg]
        group
    have hne : z k ≠ 1 := fun e => by
      rw [e, map_one, eq_comm, conj_eq_one_iff] at hv
      rcases hm with rfl | rfl <;> simp [genA] at hv
    obtain ⟨u, e | e⟩ := exists_conj_side_of_conj_genA hv hne
    · exact ⟨u, _, m, hm, e⟩
    · exact ⟨u, _, -m, by omega, e⟩
  choose u π ε hε he using hconj
  let f : FreeGroup (Fin (g * 2)) →* FreeGroup (Fin (g * 2)) := FreeGroup.lift z
  have hf : ∀ y, sideHom g (f y) = h (sideHom g y) := fun y =>
    DFunLike.congr_fun (f := (sideHom g).comp f) (g := h.comp (sideHom g))
      (ext_hom _ _ fun k => by simp [f, hz]) y
  have hprod : f (List.ofFn fun k => of k).prod = (List.ofFn fun k => of k).prod :=
    sideHom_injective (by rw [hf, sideHom_prod, hrel])
  -- the directions: every side is reached once, forwards
  have hsum : ∀ c, ∑ k, (if π k = c then ε k else 0) = (1 : ℤ) := fun c => by
    let χ : FreeGroup (Fin (g * 2)) →* Multiplicative ℤ :=
      FreeGroup.lift fun k => Multiplicative.ofAdd (if k = c then (1 : ℤ) else 0)
    have hχ : ∀ F : Fin (g * 2) → FreeGroup (Fin (g * 2)),
        (χ (List.ofFn F).prod).toAdd = ∑ k, (χ (F k)).toAdd := fun F => by
      rw [map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod]
      rfl
    have e := congrArg (fun y => (χ y).toAdd) hprod
    simp only [map_list_prod f, List.map_ofFn, hχ, Function.comp_apply, f, lift_apply_of] at e
    simpa [he, χ, toAdd_zpow] using e
  have hπ : Function.Surjective π := fun c => by
    by_contra hc
    simpa [not_exists.1 hc] using hsum c
  have h1 : ∀ k, ε k = 1 := fun k => by
    have := hsum (π k)
    rw [Finset.sum_eq_single k (fun k' _ hne => if_neg fun e =>
      hne ((Finite.injective_iff_surjective.2 hπ) e)) (by simp), if_pos rfl] at this
    exact this
  obtain ⟨β, hβ⟩ := exists_artinRepresentation_eq f π (fun k => isConj_iff.2 ⟨u k, by
    rw [show f (of k) = z k from lift_apply_of .., he k, h1 k, zpow_one]⟩) hprod
  exact ⟨β, fun y => by rw [← hf, hβ]⟩

/-- **The criterion by classes**: sides go to words in the sides and circles to conjugates of
circles in either direction. -/
theorem mem_planarStabilizer_of_classes {x : wordStabilizer g}
    (hP : ∀ k, (x : MulAut (FreeGroup (Fin g ⊕ Fin g))) (sideWord k) ∈ (sideHom g).range)
    (hA : ∀ i, ∃ (w : FreeGroup (Fin g ⊕ Fin g)) (j : Fin g) (n : ℤ), (n = 1 ∨ n = -1) ∧
      (x : MulAut (FreeGroup (Fin g ⊕ Fin g))) (genA i) = w * genA j ^ n * w⁻¹) :
    x ∈ planarStabilizer g :=
  exists_braid_of_classes (h := (x : MulAut (FreeGroup (Fin g ⊕ Fin g))).toMonoidHom) x.2 hP hA

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
