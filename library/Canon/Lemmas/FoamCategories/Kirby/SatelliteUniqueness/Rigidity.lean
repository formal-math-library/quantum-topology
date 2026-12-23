import Canon.Lemmas.FoamCategories.Kirby.SatelliteUniqueness.Intertwining

/-!
# Rigidity of functors of tuples of shifted tensor powers

Two functors of tuples, linear in each place, with isomorphic objects, such that in each place
cups and caps correspond up to invertible scalars and the dots by a scalar that depends only on
the place and the numbers of strands, are naturally isomorphic. The scalar of the dots is absorbed
by a weight on the shifts.

## Main results

* `FoamCat.nonempty_iso_of_generators`.
-/

noncomputable section

open CategoryTheory

namespace FoamCat

open ShiftedDottedTL

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {C : Type*} [Category C] [Preadditive C]
  [Linear k C] {Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ C}

/-- **Rigidity**: functors linear in each place with isomorphic objects that agree on cups and
caps up to scalars, and on dots up to a scalar depending on the place and the numbers of strands,
are naturally isomorphic. -/
theorem nonempty_iso_of_generators (hΦ : LinearInEach Φ) (hΦ' : LinearInEach Φ')
    (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ Φ'.obj (powerTuple k t m))
    (δ : Fin r → (Fin r → ℕ) → kˣ)
    (hturn : ∀ (g : DottedTLGen) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (a b : ℕ)
      (hn : a + g.dom + b = m i), g ≠ .dot → ∃ c : kˣ,
        Φ.map (tupleGen g t m i a b hn) ≫ (e _ _).hom =
          (c : k) • ((e t m).hom ≫ Φ'.map (tupleGen g t m i a b hn)))
    (hdot : ∀ (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (a b : ℕ)
      (hn : a + DottedTLGen.dot.dom + b = m i),
        Φ.map (tupleGen .dot t m i a b hn) ≫ (e _ _).hom =
          (δ i m : k) •
            ((e t m).hom ≫ Φ'.map (tupleGen .dot t m i a b hn))) :
    Nonempty (Φ ≅ Φ') := by
  choose T M hTM using exists_eq_powerTuple (k := k) (r := r)
  let weight (t : Fin r → ℤ) (m : Fin r → ℕ) : kˣ :=
    ∏ j, δ j m ^ (t j / 2)
  let e₀ (t : Fin r → ℤ) (m : Fin r → ℕ) : Φ.obj (powerTuple k t m) ≅ Φ'.obj (powerTuple k t m) :=
    ⟨(weight t m : k) • (e t m).hom, ((weight t m)⁻¹ : kˣ).val • (e t m).inv,
      by simp [smul_smul], by simp [smul_smul]⟩
  let e' (X : Fin r → ShiftedDottedTL k) : Φ.obj X ≅ Φ'.obj X :=
    Φ.mapIso (eqToIso (hTM X)) ≪≫ e₀ (T X) (M X) ≪≫ Φ'.mapIso (eqToIso (hTM X).symm)
  have he' : ∀ t m, e' (powerTuple k t m) = e₀ t m := by
    intro t m
    have key : ∀ (T M) (h : powerTuple k t m = powerTuple k T M),
        Φ.mapIso (eqToIso h) ≪≫ e₀ T M ≪≫ Φ'.mapIso (eqToIso h.symm) = e₀ t m := by
      intro T M h
      obtain ⟨rfl, rfl⟩ := powerTuple_inj h
      simp
    exact key _ _ (hTM _)
  have change_e : ∀ {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
      {f : powerTuple k t m ⟶ powerTuple k t' m'} {c d : k},
      Φ.map f ≫ (e t' m').hom = c • ((e t m).hom ≫ Φ'.map f) →
        d * weight t m = weight t' m' * c → Intertwines e' f d := by
    intro t t' m m' f c d hc hd
    simp only [Intertwines, he', e₀, Linear.comp_smul, Linear.smul_comp, smul_smul]
    rw [hc, smul_smul, hd]
  refine nonempty_iso_of_dots_exact hΦ hΦ' e' (fun i g a b t t' m m' hn hm hd ho hg => ?_)
    fun i a b t t' m m' hn hm hd ho => ?_
  · obtain rfl : t' = Function.update t i (t i - g.degree) := funext fun j => by
      rcases eq_or_ne j i with rfl | h
      · rw [Function.update_self, hd, sub_sub_cancel]
      · rw [Function.update_of_ne h]; exact (ho j h).1.symm
    obtain rfl : m' = Function.update m i (a + g.cod + b) := funext fun j => by
      rcases eq_or_ne j i with rfl | h
      · rw [Function.update_self]; exact hm.symm
      · rw [Function.update_of_ne h]; exact (ho j h).2.symm
    rw [genAt_eq_tupleGen]
    obtain ⟨c, hc⟩ := hturn g t m i a b hn hg
    refine ⟨weight (Function.update t i (t i - g.degree)) (Function.update m i (a + g.cod + b)) *
      c * (weight t m)⁻¹, change_e hc ?_⟩
    rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
  · obtain rfl : t' = Function.update t i (t i - DottedTLGen.dot.degree) := funext fun j => by
      rcases eq_or_ne j i with rfl | h
      · rw [Function.update_self, hd, sub_sub_cancel]
      · rw [Function.update_of_ne h]; exact (ho j h).1.symm
    obtain rfl : m' = Function.update m i (a + DottedTLGen.dot.cod + b) := funext fun j => by
      rcases eq_or_ne j i with rfl | h
      · rw [Function.update_self]; exact hm.symm
      · rw [Function.update_of_ne h]; exact (ho j h).2.symm
    rw [genAt_eq_tupleGen]
    refine change_e (hdot t m i a b hn) ?_
    have hm' : Function.update m i (a + DottedTLGen.dot.cod + b) = m :=
      Function.update_eq_self_iff.2 hn
    rw [hm', one_mul, ← Units.val_mul]
    congr 1
    simp only [weight]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    have ht : t i / 2 = (t i - DottedTLGen.dot.degree) / 2 + 1 := by
      change t i / 2 = (t i - 2) / 2 + 1
      omega
    have hrest : ∀ j ∈ Finset.univ.erase i,
        δ j m ^
            (Function.update t i (t i - DottedTLGen.dot.degree) j / 2) =
          δ j m ^ (t j / 2) := fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [ht, zpow_add_one, Finset.prod_congr rfl hrest]
    exact mul_right_comm _ _ _

end FoamCat
