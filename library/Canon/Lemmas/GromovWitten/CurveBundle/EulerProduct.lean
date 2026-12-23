/-
Maps from pairs of vectors of two curve bundles.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EulerMap
import Canon.Lemmas.GromovWitten.Orbibundle.Product

/-!
# Euler classes over products of moduli spaces

A map from a product of two moduli spaces to a third, such as the gluing at a separating node, pulls
a curve bundle back.  If the pairs of vectors of two curve bundles have an equivariant map to it
that vanishes on the zero section alone, then the pull-back of its equivariant Euler class is the
product of those of the two.

## Main results

* `GromovWitten.CurveBundle.map_eulerPolynomial_prod`: the product formula.
-/

open Set Topology AlgebraicTopology StableMappingClass StableMappingClass.Moduli Polynomial
open StableMappingClass.Recon

noncomputable section

namespace GromovWitten.CurveBundle

open StableNodalCurve (Moduli)

/-- A pull-back passes through a homeomorphic space. -/
private theorem map_pullback {M P : Type 1} {B : Type} [TopologicalSpace M] [TopologicalSpace P]
    [TopologicalSpace B] (τ : P ≃ₜ B) (f : C(P, M)) (p : (ComplexCohomology M)[X]) :
    p.map (ComplexCohomology.pullback f).toRingHom =
      (p.map (cohomologyRingTransport ℂ (f.comp (τ.symm : C(B, P)))).toRingHom).map
        (cohomologyRingTransport ℂ (τ : C(P, B))).toRingHom := by
  rw [Polynomial.map_map]
  refine congrArg (p.map ·) (RingHom.ext fun a => ?_)
  refine (DFunLike.congr_fun (cohomologyRingTransport_eq_map f) a).symm.trans (Eq.trans ?_
    (cohomologyRingTransport_cohomologyRingTransport _ _ a).symm)
  exact congrArg (cohomologyRingTransport ℂ · a) (ContinuousMap.ext fun x =>
    congrArg f (τ.symm_apply_apply x).symm)

variable {g n g₁ n₁ g₂ n₂ : ℕ} {ι ι₁ ι₂ : Type} [Fintype ι] [Fintype ι₁] [Fintype ι₂] {w : ι → ℕ}
  {w₁ : ι₁ → ℕ} {w₂ : ι₂ → ℕ} {V : CurveBundle g n w} {V₁ : CurveBundle g₁ n₁ w₁}
  {V₂ : CurveBundle g₂ n₂ w₂} (hw : ∀ i, 0 < w i) (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i)
  (hg : 2 < 2 * g + n) (hg₁ : 2 < 2 * g₁ + n₁) (hg₂ : 2 < 2 * g₂ + n₂)

omit [Fintype ι] in
/-- The pull-back of an Euler class to a space in `Type`. -/
private theorem map_eulerPolynomial_eq [Finite ι] [Nonempty (SmallModuli g n)] {m : ℕ}
    (e : Fin (m + 1) ≃ ι) {B : Type} [TopologicalSpace B] (f : C(B, Moduli g n)) :
    (V.eulerPolynomial hw hg).map (cohomologyRingTransport ℂ f).toRingHom =
      ((V.reindex e).smallOrbibundle (fun _ => hw _) hg).eulerPolynomial.map
        (ComplexCohomology.pullback ((toSmallModuli g n : C(_, SmallModuli g n)).comp f)).toRingHom
          := by
  rw [eulerPolynomial_eq e, Polynomial.map_map]
  exact congrArg (Polynomial.map · _) (RingHom.ext fun a =>
    (cohomologyRingTransport_cohomologyRingTransport _ f a).trans
      (DFunLike.congr_fun (cohomologyRingTransport_eq_map _) a))

/-- **The product formula** for equivariant maps from an orbibundle to two curve bundles that vanish
together on the zero section alone. -/
theorem map_eulerPolynomial_mul_orbibundle {B : Type} [TopologicalSpace B] [CompactSpace B]
    [Nonempty B] [T2Space B] {D s : ℕ} {chart : B → OrbifoldChart D B} {u : Fin (s + 1) → ℕ}
    (S : Orbibundle chart u) {f₁ : C(B, Moduli g₁ n₁)} {f₂ : C(B, Moduli g₂ n₂)}
    {φ₁ : C(S.Total, V₁.Total)} {φ₂ : C(S.Total, V₂.Total)}
    (hp₁ : ∀ x, Total.proj (φ₁ x) = f₁ (S.proj x)) (hp₂ : ∀ x, Total.proj (φ₂ x) = f₂ (S.proj x))
    (hs₁ : ∀ t x, φ₁ (S.scale t x) = t • φ₁ x) (hs₂ : ∀ t x, φ₂ (S.scale t x) = t • φ₂ x)
    (h0 : ∀ x, φ₁ x ∈ range V₁.zeroSection → φ₂ x ∈ range V₂.zeroSection → x ∈ range S.zero)
    (hc : Fintype.card ι₁ + Fintype.card ι₂ = s + 1)
    (hW : (∏ i, w₁ i) * ∏ i, w₂ i = ∏ i, u i) :
    (V₁.eulerPolynomial hw₁ hg₁).map (cohomologyRingTransport ℂ f₁).toRingHom *
      (V₂.eulerPolynomial hw₂ hg₂).map (cohomologyRingTransport ℂ f₂).toRingHom =
        S.eulerPolynomial := by
  have := nonempty_moduli hg₁
  have := nonempty_moduli hg₂
  have : Nonempty (SmallModuli g₁ n₁) := (toSmallModuli g₁ n₁).symm.nonempty
  have : Nonempty (SmallModuli g₂ n₂) := (toSmallModuli g₂ n₂).symm.nonempty
  match h₁ : Fintype.card ι₁, h₂ : Fintype.card ι₂ with
  | 0, _ =>
    have := Fintype.card_eq_zero_iff.1 h₁
    rw [eulerPolynomial_of_isEmpty, Polynomial.map_one, one_mul]
    exact map_eulerPolynomial_orbibundle S (Fintype.equivFinOfCardEq (by omega)).symm hw₂ hg₂ φ₂ hp₂
      hs₂ (fun x => h0 x (mem_range_zeroSection_of_isEmpty hg₁ _))
      ((Equiv.prod_comp _ _).trans (by simpa using hW))
  | _, 0 =>
    have := Fintype.card_eq_zero_iff.1 h₂
    rw [eulerPolynomial_of_isEmpty (V := V₂), Polynomial.map_one, mul_one]
    exact map_eulerPolynomial_orbibundle S (Fintype.equivFinOfCardEq (by omega)).symm hw₁ hg₁ φ₁ hp₁
      hs₁ (fun x h => h0 x h (mem_range_zeroSection_of_isEmpty hg₂ _))
      ((Equiv.prod_comp _ _).trans (by simpa using hW))
  | m₁ + 1, m₂ + 1 =>
    let e₁ := (Fintype.equivFinOfCardEq h₁).symm
    let e₂ := (Fintype.equivFinOfCardEq h₂).symm
    obtain ⟨i₁, hi₁, his₁, hi0₁⟩ := V₁.exists_homeomorph_small e₁ hw₁ hg₁
    obtain ⟨i₂, hi₂, his₂, hi0₂⟩ := V₂.exists_homeomorph_small e₂ hw₂ hg₂
    rw [map_eulerPolynomial_eq hw₁ hg₁ e₁, map_eulerPolynomial_eq hw₂ hg₂ e₂]
    refine Orbibundle.map_eulerPolynomial_mul _ S _ (φ₁ := (i₁ : C(V₁.Total, _)).comp φ₁)
      (φ₂ := (i₂ : C(V₂.Total, _)).comp φ₂) (fun x => ?_) (fun x => ?_) (fun t x => ?_)
      (fun t x => ?_) (fun x h h' => ?_) (by omega)
      ((congrArg₂ _ (e₁.prod_comp _) (e₂.prod_comp _)).trans hW)
    · exact (hi₁ _).trans (congrArg _ (hp₁ x))
    · exact (hi₂ _).trans (congrArg _ (hp₂ x))
    · exact (congrArg i₁ (hs₁ t x)).trans (his₁ t _).symm
    · exact (congrArg i₂ (hs₂ t x)).trans (his₂ t _).symm
    · exact h0 x ((hi0₁ _).1 h) ((hi0₂ _).1 h')

/-- **The product formula** for an equivariant map from pairs of vectors that vanishes on the zero
section alone. -/
theorem map_eulerPolynomial_prod {f : C(Moduli g₁ n₁ × Moduli g₂ n₂, Moduli g n)}
    {φ : C(V₁.Total × V₂.Total, V.Total)}
    (hp : ∀ x y, Total.proj (φ (x, y)) = f (Total.proj x, Total.proj y))
    (hs : ∀ (t : ℂ) x y, φ (t • x, t • y) = t • φ (x, y))
    (h0 : ∀ x y, φ (x, y) ∈ range V.zeroSection →
      x ∈ range V₁.zeroSection ∧ y ∈ range V₂.zeroSection)
    (hc : Fintype.card ι₁ + Fintype.card ι₂ = Fintype.card ι)
    (hW : (∏ i, w₁ i) * ∏ i, w₂ i = ∏ i, w i) :
    (V.eulerPolynomial hw hg).map (ComplexCohomology.pullback f).toRingHom =
      (V₁.eulerPolynomial hw₁ hg₁).map (pullFst (Y := Moduli g₂ n₂)).toRingHom *
        (V₂.eulerPolynomial hw₂ hg₂).map (pullSnd (X := Moduli g₁ n₁)).toRingHom := by
  have := nonempty_moduli hg₁
  have := nonempty_moduli hg₂
  have : Nonempty (SmallModuli g₁ n₁) := (toSmallModuli g₁ n₁).symm.nonempty
  have : Nonempty (SmallModuli g₂ n₂) := (toSmallModuli g₂ n₂).symm.nonempty
  let τ := (toSmallModuli g₁ n₁).prodCongr (toSmallModuli g₂ n₂)
  let e₁ := (Fintype.equivFin ι₁).symm
  let e₂ := (Fintype.equivFin ι₂).symm
  obtain ⟨i₁, hi₁, his₁, hi0₁⟩ := V₁.exists_homeomorph_small e₁ hw₁ hg₁
  obtain ⟨i₂, hi₂, his₂, hi0₂⟩ := V₂.exists_homeomorph_small e₂ hw₂ hg₂
  obtain ⟨r, u, D, chart, S, j, hr, hu, hj, hjs, hj0⟩ : ∃ (r : ℕ) (u : Fin r → ℕ) (D : ℕ)
      (chart : SmallModuli g₁ n₁ × SmallModuli g₂ n₂ → OrbifoldChart D _) (S : Orbibundle chart u)
      (j : V₁.Total × V₂.Total ≃ₜ S.Total), r = Fintype.card ι ∧ ∏ i, u i = ∏ i, w i ∧
      (∀ x, S.proj (j x) = τ (Total.proj x.1, Total.proj x.2)) ∧
      (∀ (t : ℂ) x, S.scale t (j x) = j (t • x.1, t • x.2)) ∧
      ∀ x, x.1 ∈ range V₁.zeroSection → x.2 ∈ range V₂.zeroSection → j x ∈ range S.zero := by
    refine ⟨_, _, _, _, ((V₁.reindex e₁).smallOrbibundle (fun _ => hw₁ _) hg₁).prod
      ((V₂.reindex e₂).smallOrbibundle (fun _ => hw₂ _) hg₂), i₁.prodCongr i₂, hc, ?_,
      fun x => Prod.ext (hi₁ x.1) (hi₂ x.2), fun t x => Prod.ext (his₁ t x.1) (his₂ t x.2),
      fun x h₁ h₂ => ?_⟩
    · rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      exact (congrArg₂ _ (e₁.prod_comp _) (e₂.prod_comp _)).trans hW
    · obtain ⟨b₁, h₁⟩ := (hi0₁ x.1).2 h₁
      obtain ⟨b₂, h₂⟩ := (hi0₂ x.2).2 h₂
      exact ⟨(b₁, b₂), Prod.ext h₁ h₂⟩
  match r with
  | 0 =>
    have := Fintype.card_eq_zero_iff.1 hr.symm
    have := Fintype.card_eq_zero_iff.1 (show Fintype.card ι₁ = 0 by omega)
    have := Fintype.card_eq_zero_iff.1 (show Fintype.card ι₂ = 0 by omega)
    rw [eulerPolynomial_of_isEmpty, eulerPolynomial_of_isEmpty, eulerPolynomial_of_isEmpty]
    simp
  | s + 1 =>
    rw [map_pullback τ, map_pullback τ, map_pullback τ, ← Polynomial.map_mul]
    let j' : C(S.Total, V₁.Total × V₂.Total) := j.symm
    have hj' : ∀ x, τ.symm (S.proj x) = (Total.proj (j' x).1, Total.proj (j' x).2) :=
      j.surjective.forall.2 fun x => by simp [hj, j']
    have hjs' : ∀ t x, j' (S.scale t x) = (t • (j' x).1, t • (j' x).2) := fun t =>
      j.surjective.forall.2 fun x => by simp [hjs, j']
    have hj0' : ∀ x, (j' x).1 ∈ range V₁.zeroSection → (j' x).2 ∈ range V₂.zeroSection →
        x ∈ range S.zero := j.surjective.forall.2 fun x => by simpa [j'] using hj0 x
    let e := (Fintype.equivFinOfCardEq hr.symm).symm
    refine congrArg (Polynomial.map _) ((map_eulerPolynomial_orbibundle S e hw hg (φ.comp j')
      (fun x => ?_) (fun t x => ?_) (fun x hx => ?_) ((e.prod_comp w).trans hu.symm)).trans
        (map_eulerPolynomial_mul_orbibundle hw₁ hw₂ hg₁ hg₂ S (φ₁ := ContinuousMap.fst.comp j')
          (φ₂ := ContinuousMap.snd.comp j') (fun x => ?_) (fun x => ?_) (fun t x => ?_)
          (fun t x => ?_) hj0' (hc.trans hr.symm) (hW.trans hu.symm)).symm)
    · exact (hp _ _).trans (congrArg f (hj' x).symm)
    · exact (congrArg φ (hjs' t x)).trans (hs t _ _)
    · exact hj0' x (h0 _ _ hx).1 (h0 _ _ hx).2
    · exact (congrArg Prod.fst (hj' x)).symm
    · exact (congrArg Prod.snd (hj' x)).symm
    · exact congrArg Prod.fst (hjs' t x)
    · exact congrArg Prod.snd (hjs' t x)

end GromovWitten.CurveBundle
