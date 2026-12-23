import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.Basic
import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.DiagonalTruncation
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.Displacement

/-!
# A crystal is determined by its first order part

In an étale coordinate and characteristic zero a map of algebras that commutes with two crystal
structures on first order close points commutes with them on all close points: a displacement of
order `n + 2` is, after an injective extension of scalars, one of order `n + 1` followed by one
of first order. So maps of bundles with connection are maps of crystals.

## Main results

* `DeRhamCrystal.Crystal.map_comp_of_firstOrder`: the rigidity.
-/

open Polynomial

universe u

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : Type u} [CommRing B] [Algebra k B]
  [Algebra k[X] B] [IsScalarTower k k[X] B] [Algebra.FormallyEtale k[X] B]
  [Algebra.FiniteType k B]
  {R R' : Type u} [CommRing R] [Algebra k R] [Algebra B R] [IsScalarTower k B R]
  [CommRing R'] [Algebra k R'] [Algebra B R'] [IsScalarTower k B R']

omit [Algebra ℚ k] [Algebra k[X] B] [IsScalarTower k k[X] B] [Algebra.FormallyEtale k[X] B]
  [Algebra.FiniteType k B] in
/-- The base point of a composite. -/
theorem base_comp {A : Type u} [CommRing A] [Algebra k A] {φ : R' →ₐ[k] R}
    (hφ : base k B R' φ = IsScalarTower.toAlgHom k B R) (F : R →ₐ[k] A) :
    base k B R' (F.comp φ) = base k B R F := by
  rw [base, AlgHom.comp_assoc]
  exact congrArg F.comp hφ

/-- **A map commuting with two crystal structures to first order commutes with them.** -/
theorem Crystal.map_comp_of_firstOrder (c : Crystal k B R) (c' : Crystal k B R')
    (φ : R' →ₐ[k] R) (hφ : base k B R' φ = IsScalarTower.toAlgHom k B R)
    (h₁ : ∀ {A : Type u} [CommRing A] [Algebra k A] (F : R →ₐ[k] A) (g : B →ₐ[k] A) (h h'),
      IsFirstOrderClose (base k B R F) g → c'.map (F.comp φ) g h' = (c.map F g h).comp φ)
    {A : Type u} [CommRing A] [Algebra k A] (F : R →ₐ[k] A) (g : B →ₐ[k] A) (h h') :
    c'.map (F.comp φ) g h' = (c.map F g h).comp φ := by
  set t := algebraMap k[X] B X
  suffices key : ∀ (n : ℕ) {A : Type u} [CommRing A] [Algebra k A] (F : R →ₐ[k] A)
      (g : B →ₐ[k] A) (h h'), (g t - base k B R F t) ^ (n + 1) = 0 →
      c'.map (F.comp φ) g h' = (c.map F g h).comp φ by
    obtain ⟨p, hp⟩ := h t
    exact key p F g h h' (by rw [pow_succ, hp, zero_mul])
  intro n
  induction n with
  | zero =>
    intro A _ _ F g h h' he
    obtain rfl : g = base k B R F := DerivedGeometry.DeRhamLine.algHom_ext_of_isNilpotent_sub h
      (sub_eq_zero.1 (by simpa using he))
    rw [c.map_self]
    exact (c'.map_congr rfl (base_comp hφ F).symm).trans (c'.map_self (F.comp φ) (.refl _))
  | succ n ih =>
    intro A _ _ F g h h' he
    let : Algebra ℚ R := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
    let I := Ideal.span {(X : R[X]) ^ (n + 1 + 1)}
    let J := Ideal.span {(X : R[X]) ^ (n + 1)}
    let A₀ := R[X] ⧸ I
    let : Algebra ℚ A₀ := ((algebraMap k A₀).comp (algebraMap ℚ k)).toAlgebra
    let F₀ : R →ₐ[k] A₀ := (Ideal.Quotient.mkₐ k I).comp (IsScalarTower.toAlgHom k R R[X])
    set s : A₀ := Ideal.Quotient.mk I X
    have hs : s ^ (n + 1 + 1) = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    obtain ⟨g₀, hg₀t, hg₀⟩ := DerivedGeometry.DeRhamLine.exists_algHom_transport
      (base k B R F₀) ⟨_, hs⟩
    have hclose : IsNilClose (base k B R F₀) g₀ := fun b => by
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (hg₀ b)
      rw [hy]
      exact (Commute.all _ _).isNilpotent_mul_right ⟨_, hs⟩
    -- specialisation to the given points
    let e := g t - base k B R F t
    let evF : R[X] →ₐ[k] A :=
      { Polynomial.eval₂RingHom F.toRingHom e with
        commutes' := fun r => by simp [Polynomial.algebraMap_apply] }
    let ψ : A₀ →ₐ[k] A := Ideal.Quotient.liftₐ _ evF fun x hx => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
      have hX : evF X = e := Polynomial.eval₂_X _ _
      rw [map_mul evF, map_pow evF, hX, he, zero_mul]
    have hψF : ψ.comp F₀ = F := AlgHom.ext fun r => Polynomial.eval₂_C _ _
    have hψg : ψ.comp g₀ = g := by
      refine DerivedGeometry.DeRhamLine.algHom_ext_of_isNilpotent_sub (fun b => ?_) ?_
      · have h₀ := ((hclose.comp ψ).symm.trans ?_ : IsNilClose (ψ.comp g₀) g) b
        · rw [← neg_sub]; exact h₀.neg
        · rw [base, ← AlgHom.comp_assoc, hψF]; exact h
      · have hs' : ψ s = e := Polynomial.eval₂_X _ _
        rw [AlgHom.comp_apply, hg₀t, map_add, hs', base, AlgHom.comp_apply,
          ← AlgHom.comp_apply ψ F₀, hψF]
        simp [e, t]
    -- it suffices to treat the universal points
    suffices huniv : c'.map (F₀.comp φ) g₀ (by rwa [base_comp hφ]) =
        (c.map F₀ g₀ hclose).comp φ by
      calc c'.map (F.comp φ) g h'
          = ψ.comp (c'.map (F₀.comp φ) g₀ (by rwa [base_comp hφ])) := by
            rw [c'.comp_map ψ _ _ _ (by
              rw [← AlgHom.comp_assoc, hψF, hψg]; exact h')]
            exact c'.map_congr (by rw [← AlgHom.comp_assoc, hψF]) hψg.symm
        _ = (c.map F g h).comp φ := by
            rw [huniv, ← AlgHom.comp_assoc, c.comp_map ψ _ _ _ (by rw [hψF, hψg]; exact h)]
            exact congrArg (fun G : R →ₐ[k] A => G.comp φ) (c.map_congr hψF hψg)
    -- an injective extension of scalars splits the universal displacement
    obtain ⟨Q, T, _, _, _, _, low, i, ι₁, hinj, hιC, hsq, hlow⟩ :=
      exists_injective_algHom_dualNumber (k := k) (R := R) n
    refine AlgHom.ext fun r => hinj ?_
    change (ι₁.comp (c'.map (F₀.comp φ) g₀ _)) r = (ι₁.comp ((c.map F₀ g₀ hclose).comp φ)) r
    -- the intermediate point
    let gm := i.comp (low.comp g₀)
    let F₁ := ι₁.comp F₀
    have hF₁ : F₁ = i.comp (low.comp F₀) := AlgHom.ext fun a => hιC a
    have hbase : base k B R F₁ = i.comp (low.comp (base k B R F₀)) := by
      rw [base, hF₁]; rfl
    have hm : IsNilClose (base k B R F₁) gm := by
      rw [hbase]; exact (hclose.comp low).comp i
    have hfirst : IsFirstOrderClose gm (ι₁.comp g₀) := fun a b => hsq (g₀ a) (g₀ b)
    have hm' : (gm t - base k B R F₁ t) ^ (n + 1) = 0 := by
      rw [hbase]
      simp only [gm, AlgHom.comp_apply, ← map_sub, ← map_pow, t, hg₀t, add_sub_cancel_left]
      rw [map_pow, map_pow, ← map_pow i, hlow, map_zero]
    have hφ₁ : base k B R' (F₁.comp φ) = base k B R F₁ := base_comp hφ F₁
    have hlast : IsNilClose (base k B R (c.map F₁ gm hm)) (ι₁.comp g₀) := by
      rw [c.base_map]; exact hfirst.isNilClose
    have hlast' : IsNilClose (base k B R' (c'.map (F₁.comp φ) gm (by rwa [hφ₁])))
        (ι₁.comp g₀) := by
      rw [c'.base_map]; exact hfirst.isNilClose
    have hend : IsNilClose (base k B R F₁) (ι₁.comp g₀) := hclose.comp ι₁
    rw [← AlgHom.comp_assoc, c'.comp_map ι₁ _ _ _ (by
        rw [← AlgHom.comp_assoc, base_comp hφ]; exact hend),
      c.comp_map ι₁ _ _ _ hend]
    refine DFunLike.congr_fun ?_ r
    calc c'.map (ι₁.comp (F₀.comp φ)) (ι₁.comp g₀) _
        = c'.map (F₁.comp φ) (ι₁.comp g₀) (by rwa [hφ₁]) := c'.map_congr rfl rfl
      _ = c'.map (c'.map (F₁.comp φ) gm (by rwa [hφ₁])) (ι₁.comp g₀) hlast' :=
          (c'.map_map ..).symm
      _ = c'.map ((c.map F₁ gm hm).comp φ) (ι₁.comp g₀) (by
            rwa [base_comp hφ]) := c'.map_congr (ih F₁ gm hm _ hm') rfl
      _ = (c.map (c.map F₁ gm hm) (ι₁.comp g₀) hlast).comp φ :=
          h₁ _ _ hlast _ (by rwa [c.base_map])
      _ = (c.map F₁ (ι₁.comp g₀) hend).comp φ :=
          congrArg (fun G : R →ₐ[k] T => G.comp φ) (c.map_map ..)

end DeRhamCrystal
