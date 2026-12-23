import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.Rigidity
import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.TorsorTransport
import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.FirstOrder

/-!
# First order data extend to exactly one crystal

In an étale coordinate and characteristic zero, a lift of the coordinate vector field to `R`
gives a crystal structure by Taylor transport, and a first order structure gives such a lift at
its universal pair of points over the dual numbers. So connections are crystals.

## Main results

* `DeRhamCrystal.exists_crystal_of_derivation`: the crystal of a lifted vector field.
* `DeRhamCrystal.FirstOrder.existsUnique_crystal`: connections are crystals.
-/

open Polynomial DerivedGeometry.DeRhamLine

universe u

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : Type u} [CommRing B] [Algebra k B]
  [Algebra k[X] B] [IsScalarTower k k[X] B] [Algebra.FormallyEtale k[X] B]
  [Algebra.FiniteType k B]
  {R : Type u} [CommRing R] [Algebra k R] [Algebra B R] [IsScalarTower k B R]

/-- **A lift of the coordinate vector field gives a crystal structure**, which to first order
moves a point by the lift. -/
theorem exists_crystal_of_derivation (D : Derivation k B B) (hD : D (algebraMap k[X] B X) = 1)
    (E : Derivation k R R) (hext : ∀ b, E (algebraMap B R b) = algebraMap B R (D b)) :
    ∃ c : Crystal k B R, ∀ {A : Type u} [CommRing A] [Algebra k A] (F : R →ₐ[k] A)
      (g : B →ₐ[k] A) (h), IsFirstOrderClose (base k B R F) g → ∀ r, c.map F g h r =
        F r + (g (algebraMap k[X] B X) - base k B R F (algebraMap k[X] B X)) * F (E r) := by
  set t := algebraMap k[X] B X
  let alg : ∀ (A : Type u) [CommRing A] [Algebra k A], Algebra ℚ A := fun A _ _ =>
    ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  have htr : ∀ (A : Type u) [CommRing A] [Algebra k A] (F : R →ₐ[k] A) (g : B →ₐ[k] A),
      IsNilClose (base k B R F) g → ∃ T : R →ₐ[k] A, (letI := alg A; ∀ r, T r =
        taylor (E : R →ₗ[k] R) (g t - base k B R F t) F.toLinearMap r) ∧
          base k B R T = g := fun A _ _ F g h => by
    let := alg A
    obtain ⟨T, hT⟩ := exists_algHom_eq_taylor E F (h t)
    refine ⟨T, hT, AlgHom.ext fun b => ?_⟩
    rw [eq_taylor_of_isNilpotent_sub hD (fun b => h.symm b) b]
    refine (hT _).trans ?_
    exact LinearMap.congr_fun (taylor_comp (d := (D : B →ₗ[k] B)) (d' := (E : R →ₗ[k] R))
      (IsScalarTower.toAlgHom k B R).toLinearMap (fun b => (hext b).symm)
      (g t - base k B R F t) F.toLinearMap) b
  choose T hT hbase using htr
  refine ⟨{
    map := fun {A} _ _ F g h => T A F g h
    base_map := fun {A} _ _ F g h => hbase A F g h
    comp_map := fun {A A'} _ _ _ _ φ F g h h' => AlgHom.ext fun r => ?_
    map_self := fun {A} _ _ F h => AlgHom.ext fun r => ?_
    map_map := fun {A} _ _ F g g' h h' h'' => AlgHom.ext fun r => ?_ },
    fun {A} _ _ F g h hfirst r => ?_⟩
  · let := alg A
    let := alg A'
    rw [AlgHom.comp_apply, hT, hT]
    have he := LinearMap.congr_fun (map_taylor φ.toRingHom φ.toLinearMap
      (fun a x => map_mul φ a x) (E : R →ₗ[k] R) (h t) F.toLinearMap) r
    simpa using he
  · let := alg A
    rw [hT, sub_self, DerivedGeometry.DeRhamLine.taylor_zero]
    rfl
  · let := alg A
    have hlin : (T A F g h).toLinearMap =
        taylor (E : R →ₗ[k] R) (g t - base k B R F t) F.toLinearMap := LinearMap.ext (hT A F g h)
    have h₂ : IsNilClose g g' := by simpa [hbase A F g h] using h'
    rw [hT, hT, hlin, hbase, DerivedGeometry.DeRhamLine.taylor_taylor _ (h t) (h₂ t), add_comm,
      sub_add_sub_cancel]
  · let := alg A
    change T A F g h r = _
    rw [hT, DerivedGeometry.DeRhamLine.taylor_apply _
      (show (g t - base k B R F t) ^ 2 = 0 by rw [pow_two]; exact hfirst t t)]
    simp [Finset.sum_range_succ, dividedPow]

/-- **First order data extend to exactly one crystal.** -/
theorem FirstOrder.existsUnique_crystal (c₁ : FirstOrder k B R) :
    ∃! c : Crystal k B R, ∀ {A : Type u} [CommRing A] [Algebra k A] (F : R →ₐ[k] A)
      (g : B →ₐ[k] A) (h : IsFirstOrderClose (base k B R F) g),
      c.map F g h.isNilClose = c₁.map F g h := by
  obtain ⟨D, hD, -⟩ := existsUnique_derivation_coordinate (k := k) (B := B)
  set t := algebraMap k[X] B X
  -- the universal first order pair
  let i : R →ₐ[k] DualNumber R :=
    { TrivSqZeroExt.inlHom R R with commutes' := fun r => rfl }
  obtain ⟨gD, hgD⟩ := Derivation.exists_algHom_dualNumber D
  let ι := IsScalarTower.toAlgHom k B R
  let mapε : DualNumber B →+* DualNumber R :=
    { toFun := fun x => TrivSqZeroExt.inl (ι x.fst) + TrivSqZeroExt.inr (ι x.snd)
      map_one' := by ext <;> simp
      map_mul' := fun x y => by ext <;> simp [mul_comm]
      map_zero' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp }
  let g₀ : B →ₐ[k] DualNumber R :=
    { mapε.comp gD.toRingHom with
      commutes' := fun r => by
        ext <;> simp [mapε, hgD, TrivSqZeroExt.algebraMap_eq_inl', ← IsScalarTower.algebraMap_apply,
          ι] }
  have hg₀ : ∀ b, g₀ b = TrivSqZeroExt.inl (algebraMap B R b) +
      TrivSqZeroExt.inr (algebraMap B R (D b)) := fun b => by
    change mapε (gD b) = _
    ext <;> simp [mapε, hgD, ι]
  have h₀ : IsFirstOrderClose (base k B R i) g₀ := fun a b => by
    simp [hg₀, i, base, add_sub_cancel_left]
  let fstk : DualNumber R →ₐ[k] R := (TrivSqZeroExt.fstHom R R R).restrictScalars k
  have hfst : ∀ r, TrivSqZeroExt.fst (c₁.map i g₀ h₀ r) = r := fun r => by
    have hi : fstk.comp i = AlgHom.id k R := AlgHom.ext fun x => by simp [fstk, i]
    have hg : fstk.comp g₀ = base k B R (AlgHom.id k R) := AlgHom.ext fun x => by
      simp [fstk, hg₀]
    have h := DFunLike.congr_fun ((c₁.comp_map fstk i g₀ h₀ (h₀.comp fstk)).trans
      ((c₁.map_congr (h' := by simp [IsFirstOrderClose]) hi hg).trans (c₁.map_self _ _))) r
    simpa [fstk] using h
  obtain ⟨E, ⟨hE, hext⟩, -⟩ := Derivation.exists_of_algHom_dualNumber D (c₁.map i g₀ h₀) hfst
    fun b => (DFunLike.congr_fun (c₁.base_map i g₀ h₀) b).trans (hg₀ b)
  obtain ⟨c, hc⟩ := exists_crystal_of_derivation D hD E hext
  have hext₁ : ∀ {A : Type u} [CommRing A] [Algebra k A] (F : R →ₐ[k] A)
      (g : B →ₐ[k] A) (h : IsFirstOrderClose (base k B R F) g),
      c.map F g h.isNilClose = c₁.map F g h := fun {A} _ _ F g h => by
    let e := g t - base k B R F t
    have he : e * e = 0 := h t t
    let ψ : DualNumber R →ₐ[k] A :=
      { toFun := fun x => F x.fst + e * F x.snd
        map_one' := by simp
        map_mul' := fun x y => by
          simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, map_mul, map_add]
          linear_combination (-(F x.snd * F y.snd)) * he
        map_zero' := by simp
        map_add' := fun x y => by simp [mul_add]; ring
        commutes' := fun r => by simp [TrivSqZeroExt.algebraMap_eq_inl'] }
    have hψi : ψ.comp i = F := AlgHom.ext fun r => by simp [ψ, i]
    have hψg : ψ.comp g₀ = g := by
      refine algHom_ext_of_isNilpotent_sub (fun b => ?_) (by simp [ψ, hg₀, hD, e, t])
      have h₂ : IsNilClose g (ψ.comp g₀) := by
        refine h.isNilClose.symm.trans ?_
        have := (h₀.comp ψ).isNilClose
        rwa [base, ← AlgHom.comp_assoc, hψi] at this
      exact h₂ b
    refine AlgHom.ext fun r => ?_
    rw [hc F g _ h r,
      ← (c₁.comp_map ψ i g₀ h₀ (h₀.comp ψ)).trans (c₁.map_congr hψi hψg)]
    simp [ψ, hE, e, t]
  refine ⟨c, hext₁, fun c' hc' => ?_⟩
  refine Crystal.ext ?_
  funext A _ _ F g h
  exact c.map_comp_of_firstOrder c' (AlgHom.id k R) rfl
    (fun F g h h' hfirst => (hc' F g hfirst).trans (hext₁ F g hfirst).symm) F g h h

end DeRhamCrystal
