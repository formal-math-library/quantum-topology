/-
Maps of curve bundles and their Euler classes.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Euler
import Canon.Lemmas.GromovWitten.Orbibundle.Whitney

/-!
# Euler classes of curve bundles and maps

The equivariant Euler class of a curve bundle is natural and does not depend on the names of the
coordinates.  Two equivariant maps to other curve bundles which vanish together on the zero section
alone give a product formula, when the ranks add up and the products of the weights multiply.

## Main definitions

* `GromovWitten.CurveBundle.reindexHomeomorph`: the total space does not depend on the names.
* `GromovWitten.CurveBundle.smallHomeomorph`: the total space is that of the small copy.

## Main results

* `GromovWitten.CurveBundle.map_eulerPolynomial_orbibundle`,
  `GromovWitten.CurveBundle.map_eulerPolynomial`: naturality.
* `GromovWitten.CurveBundle.eulerPolynomial_eq`: the equivariant Euler class in any coordinates.
* `GromovWitten.CurveBundle.eulerPolynomial_eq_of_map`: invariance under equivariant maps.
* `GromovWitten.CurveBundle.eulerPolynomial_reindex`: other names of the coordinates.
* `GromovWitten.CurveBundle.eulerPolynomial_mul`: the product formula.
-/

open Set Topology AlgebraicTopology StableMappingClass StableMappingClass.Moduli Polynomial

noncomputable section

namespace GromovWitten.CurveBundle

open StableNodalCurve (Moduli)

variable {g n : ℕ} {ι : Type} {w : ι → ℕ} (V : CurveBundle g n w)

/-- The total space does not depend on the names of the coordinates. -/
def reindexHomeomorph {κ : Type} (e : κ ≃ ι) : V.Total ≃ₜ (V.reindex e).Total where
  toFun := Total.map (fun _ v => v) fun _ _ _ _ _ => rfl
  invFun := Total.map (fun _ v => v) fun _ _ _ _ _ => rfl
  left_inv x := Quotient.inductionOn x fun _ => rfl
  right_inv x := Quotient.inductionOn x fun _ => rfl
  continuous_toFun := Total.continuous_map (fun _ _ => subset_rfl) fun F hN =>
    (by fun_prop : Continuous fun q : (Fin F.paramDim → ℂ) × (ι → ℂ) =>
      fun i => q.2 (e i)).continuousOn.congr fun q _ => funext fun i =>
        congrFun ((V.frame F hN q.1).apply_symm_apply q.2) (e i)
  continuous_invFun := Total.continuous_map (fun _ _ => subset_rfl) fun F hN =>
    (by fun_prop : Continuous fun q : (Fin F.paramDim → ℂ) × (κ → ℂ) =>
      fun i => q.2 (e.symm i)).continuousOn.congr fun q _ =>
        (V.frame F hN q.1).apply_symm_apply _

section

variable {r : ℕ} {w : Fin r → ℕ} (V : CurveBundle g n w) (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n)

/-- The total space is that of the small copy. -/
def smallHomeomorph : V.Total ≃ₜ (V.smallOrbibundle hw hg).Total :=
  have := (V.orbibundle hw hg).small_total
  Shrink.homeomorph.{0} (V.orbibundle hw hg).Total

@[simp]
theorem proj_smallHomeomorph (x : V.Total) : (V.smallOrbibundle hw hg).proj
    (V.smallHomeomorph hw hg x) = toSmallModuli g n (Total.proj x) :=
  congrArg (fun x => toSmallModuli g n (Total.proj x))
    ((V.smallHomeomorph hw hg).symm_apply_apply x)

@[simp]
theorem scale_smallHomeomorph (t : ℂ) (x : V.Total) : (V.smallOrbibundle hw hg).scale t
    (V.smallHomeomorph hw hg x) = V.smallHomeomorph hw hg (t • x) :=
  congrArg (fun x => V.smallHomeomorph hw hg (t • x)) ((V.smallHomeomorph hw hg).symm_apply_apply x)

@[simp]
theorem smallHomeomorph_mem_range_zero (x : V.Total) : V.smallHomeomorph hw hg x ∈
    range (V.smallOrbibundle hw hg).zero ↔ x ∈ range V.zeroSection := by
  have h : range (V.smallOrbibundle hw hg).zero = V.smallHomeomorph hw hg '' range V.zeroSection :=
    ((toSmallModuli g n).symm.surjective.range_comp _).trans (range_comp _ _)
  rw [h]
  exact (V.smallHomeomorph hw hg).injective.mem_set_image

end

/-- The total space is that of the small copy, for all names of the coordinates. -/
theorem exists_homeomorph_small {m : ℕ} (e : Fin m ≃ ι) (hw : ∀ i, 0 < w i)
    (hg : 2 < 2 * g + n) :
    let E := (V.reindex e).smallOrbibundle (fun _ => hw _) hg
    ∃ i : V.Total ≃ₜ E.Total, (∀ x, E.proj (i x) = toSmallModuli g n (Total.proj x)) ∧
      (∀ t x, E.scale t (i x) = i (t • x)) ∧
      ∀ x, i x ∈ range E.zero ↔ x ∈ range V.zeroSection := by
  refine ⟨(V.reindexHomeomorph e).trans ((V.reindex e).smallHomeomorph (fun _ => hw _) hg),
    fun x => ?_, fun t x => ?_, fun x => ?_⟩ <;> obtain ⟨C, v, rfl⟩ := Total.exists_mk x
  · exact (V.reindex e).proj_smallHomeomorph _ hg _
  · exact (V.reindex e).scale_smallHomeomorph _ hg t _
  · exact ((V.reindex e).smallHomeomorph_mem_range_zero _ hg _).trans
      ((Total.mk_mem_range_zeroSection (V := V.reindex e)).trans
        Total.mk_mem_range_zeroSection.symm)

variable {V}

/-- In a bundle of rank zero all vectors vanish. -/
theorem mem_range_zeroSection_of_isEmpty [IsEmpty ι] (hg : 2 < 2 * g + n) (x : V.Total) :
    x ∈ range V.zeroSection := by
  have hw : ∀ i, 0 < w i := isEmptyElim
  let e := Equiv.equivOfIsEmpty (Fin 0) ι
  let E := (V.reindex e).smallOrbibundle (fun _ => hw _) hg
  obtain ⟨i, -, -, h⟩ := V.exists_homeomorph_small e hw hg
  obtain ⟨y, hy⟩ := E.exists_eq (i x)
  rw [Subsingleton.elim y 0, ← E.zero_apply _ 0 (E.chartAt _).zero_mem] at hy
  exact (h x).1 ⟨_, hy⟩

/-- The equivariant Euler class of the bundle of rank zero. -/
theorem eulerPolynomial_of_isEmpty [IsEmpty ι] (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n) :
    V.eulerPolynomial hw hg = 1 := by
  unfold eulerPolynomial
  split
  · rfl
  · rename_i h
    simp at h

/-- **The equivariant Euler class is natural** for maps from orbibundles over other spaces. -/
theorem map_eulerPolynomial_orbibundle [Finite ι] {B : Type} [TopologicalSpace B] [CompactSpace B]
    [Nonempty B] [T2Space B] {d m : ℕ} {chart : B → OrbifoldChart d B} {u : Fin (m + 1) → ℕ}
    (S : Orbibundle chart u) (e : Fin (m + 1) ≃ ι) (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n)
    {f : C(B, Moduli g n)} (φ : C(S.Total, V.Total)) (hp : ∀ x, Total.proj (φ x) = f (S.proj x))
    (hs : ∀ t x, φ (S.scale t x) = t • φ x)
    (h0 : ∀ x, φ x ∈ range V.zeroSection → x ∈ range S.zero) (hW : ∏ i, w (e i) = ∏ i, u i) :
    (V.eulerPolynomial hw hg).map (cohomologyRingTransport ℂ f).toRingHom = S.eulerPolynomial := by
  have := nonempty_moduli hg
  have : Nonempty (SmallModuli g n) := (toSmallModuli g n).symm.nonempty
  have hc : Nat.card ι = m + 1 := (Nat.card_congr e).symm.trans (Nat.card_fin _)
  unfold eulerPolynomial
  split
  · omega
  · rename_i k h
    obtain rfl : k = m := by omega
    obtain ⟨i, hi, his, hi0⟩ := V.exists_homeomorph_small (Finite.equivFinOfCardEq h).symm hw hg
    have h1 := ((V.reindex (Finite.equivFinOfCardEq h).symm).smallOrbibundle
      (fun _ => hw _) hg).map_eulerPolynomial S (f := (toSmallModuli g n : C(Moduli g n, _)).comp f)
        (φ := (i : C(V.Total, _)).comp φ) ?_ ?_ ?_ rfl ?_
    · rw [← h1, Polynomial.map_map]
      exact congrArg (Polynomial.map · _) (RingHom.ext fun a =>
        (cohomologyRingTransport_cohomologyRingTransport _ f a).trans
          (DFunLike.congr_fun (cohomologyRingTransport_eq_map _) a))
    · exact fun x => (hi _).trans (congrArg _ (hp x))
    · exact fun t x => (congrArg i (hs t x)).trans (his t _).symm
    · exact fun x hx => h0 x ((hi0 _).1 hx)
    · rw [← hW, ← ((Finite.equivFinOfCardEq h).symm.trans e.symm).prod_comp fun i => w (e i)]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Function.comp_apply]

/-- The identity gives the identity of polynomials over the cohomology. -/
private theorem map_pullback_id {X : Type*} [TopologicalSpace X] (P : (ComplexCohomology X)[X]) :
    P.map (ComplexCohomology.pullback (.id X)).toRingHom = P :=
  (congrArg (P.map ·) (congrArg AlgHom.toRingHom (singularCohomologyRingMap_id ℂ))).trans
    Polynomial.map_id

variable {g' n' : ℕ} {ι' : Type} {w' : ι' → ℕ} {V' : CurveBundle g' n' w'}

section

variable {m : ℕ} [Nonempty (SmallModuli g n)]

/-- The equivariant Euler class is natural, in coordinates. -/
private theorem map_eulerPolynomial_small [Finite ι'] (e : Fin (m + 1) ≃ ι) (e' : Fin (m + 1) ≃ ι')
    (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i) (hg : 2 < 2 * g + n) (hg' : 2 < 2 * g' + n')
    {f : C(Moduli g n, Moduli g' n')} (φ : C(V.Total, V'.Total))
    (hp : ∀ x, Total.proj (φ x) = f (Total.proj x)) (hs : ∀ (t : ℂ) x, φ (t • x) = t • φ x)
    (h0 : ∀ x, φ x ∈ range V'.zeroSection → x ∈ range V.zeroSection)
    (hW : ∏ i, w' (e' i) = ∏ i, w (e i)) :
    (V'.eulerPolynomial hw' hg').map (ComplexCohomology.pullback f).toRingHom =
      (((V.reindex e).smallOrbibundle (fun _ => hw _) hg).eulerPolynomial).map
        (cohomologyRingTransport ℂ (toSmallModuli g n : C(Moduli g n, SmallModuli g n))).toRingHom
        := by
  obtain ⟨i, hi, his, hi0⟩ := V.exists_homeomorph_small e hw hg
  rw [← map_eulerPolynomial_orbibundle _ e' hw' hg'
    (f := f.comp ((toSmallModuli g n).symm : C(_, Moduli g n))) (φ.comp (i.symm : C(_, V.Total)))
    (i.surjective.forall.2 fun x => by simp [hi, hp])
    (fun t => i.surjective.forall.2 fun x => by simp [his, hs])
    (i.surjective.forall.2 fun x => by simpa [hi0] using h0 x) hW, Polynomial.map_map]
  refine congrArg (Polynomial.map · _) (RingHom.ext fun a => ?_)
  refine Eq.trans ?_ (cohomologyRingTransport_cohomologyRingTransport _ _ a).symm
  refine (DFunLike.congr_fun (cohomologyRingTransport_eq_map f) a).symm.trans
    (congrArg (cohomologyRingTransport ℂ · a) (ContinuousMap.ext fun x => ?_))
  exact congrArg f ((toSmallModuli g n).symm_apply_apply x).symm

/-- **The equivariant Euler class in any coordinates.** -/
theorem eulerPolynomial_eq [Finite ι] (e : Fin (m + 1) ≃ ι) (hw : ∀ i, 0 < w i)
    (hg : 2 < 2 * g + n) : V.eulerPolynomial hw hg =
      (((V.reindex e).smallOrbibundle (fun _ => hw _) hg).eulerPolynomial).map
        (cohomologyRingTransport ℂ (toSmallModuli g n : C(Moduli g n, SmallModuli g n))).toRingHom
        :=
  (map_pullback_id _).symm.trans (map_eulerPolynomial_small (f := .id _) e e hw hw hg hg (.id _)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => id) rfl)

end

variable [Fintype ι] [Fintype ι']

/-- **The equivariant Euler class is natural**: it is pulled back along equivariant maps, over maps
of the moduli spaces, that vanish on the zero section alone. -/
theorem map_eulerPolynomial (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i) (hg : 2 < 2 * g + n)
    (hg' : 2 < 2 * g' + n') {f : C(Moduli g n, Moduli g' n')} (φ : C(V.Total, V'.Total))
    (hp : ∀ x, Total.proj (φ x) = f (Total.proj x)) (hs : ∀ (t : ℂ) x, φ (t • x) = t • φ x)
    (h0 : ∀ x, φ x ∈ range V'.zeroSection → x ∈ range V.zeroSection)
    (hc : Fintype.card ι' = Fintype.card ι) (hW : ∏ i, w' i = ∏ i, w i) :
    (V'.eulerPolynomial hw' hg').map (ComplexCohomology.pullback f).toRingHom =
      V.eulerPolynomial hw hg := by
  have := nonempty_moduli hg
  have : Nonempty (SmallModuli g n) := (toSmallModuli g n).symm.nonempty
  match h : Fintype.card ι with
  | 0 =>
    have := Fintype.card_eq_zero_iff.1 h
    have := Fintype.card_eq_zero_iff.1 (hc.trans h)
    rw [eulerPolynomial_of_isEmpty, eulerPolynomial_of_isEmpty, Polynomial.map_one]
  | m + 1 =>
    let e := (Fintype.equivFinOfCardEq h).symm
    let e' := (Fintype.equivFinOfCardEq (hc.trans h)).symm
    exact (map_eulerPolynomial_small e e' hw hw' hg hg' φ hp hs h0 ((e'.prod_comp w').trans
      (hW.trans (e.prod_comp w).symm))).trans (eulerPolynomial_eq e hw hg).symm

variable {V' : CurveBundle g n w'} (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i) (hg : 2 < 2 * g + n)

/-- **The equivariant Euler class is invariant** under equivariant maps that vanish on the zero
section alone. -/
theorem eulerPolynomial_eq_of_map (φ : C(V.Total, V'.Total))
    (hp : ∀ x, Total.proj (φ x) = Total.proj x) (hs : ∀ (t : ℂ) x, φ (t • x) = t • φ x)
    (h0 : ∀ x, φ x ∈ range V'.zeroSection → x ∈ range V.zeroSection)
    (hc : Fintype.card ι' = Fintype.card ι) (hW : ∏ i, w' i = ∏ i, w i) :
    V'.eulerPolynomial hw' hg = V.eulerPolynomial hw hg := by
  rw [← map_eulerPolynomial hw hw' hg hg (f := .id _) φ hp hs h0 hc hW, map_pullback_id]

variable (V) in
/-- The names of the coordinates do not matter. -/
theorem eulerPolynomial_reindex (e : ι' ≃ ι) :
    (V.reindex e).eulerPolynomial (fun _ => hw _) hg = V.eulerPolynomial hw hg := by
  refine eulerPolynomial_eq_of_map hw (fun _ => hw _) hg (V.reindexHomeomorph e : C(V.Total, _))
    (fun x => ?_) (fun t x => ?_) (fun x => ?_) (Fintype.card_congr e) (e.prod_comp w) <;>
    obtain ⟨C, v, rfl⟩ := Total.exists_mk x
  · rfl
  · rfl
  · exact fun h => Total.mk_mem_range_zeroSection.2
      ((Total.mk_mem_range_zeroSection (V := V.reindex e)).1 h)

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {w₁ : ι₁ → ℕ} {w₂ : ι₂ → ℕ}
  {V₁ : CurveBundle g n w₁} {V₂ : CurveBundle g n w₂} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i)

/-- **The product formula** for two equivariant maps that vanish together on the zero section
alone. -/
theorem eulerPolynomial_mul (φ₁ : C(V.Total, V₁.Total)) (φ₂ : C(V.Total, V₂.Total))
    (hp₁ : ∀ x, Total.proj (φ₁ x) = Total.proj x) (hp₂ : ∀ x, Total.proj (φ₂ x) = Total.proj x)
    (hs₁ : ∀ (t : ℂ) x, φ₁ (t • x) = t • φ₁ x) (hs₂ : ∀ (t : ℂ) x, φ₂ (t • x) = t • φ₂ x)
    (h0 : ∀ x, φ₁ x ∈ range V₁.zeroSection → φ₂ x ∈ range V₂.zeroSection → x ∈ range V.zeroSection)
    (hc : Fintype.card ι₁ + Fintype.card ι₂ = Fintype.card ι)
    (hW : (∏ i, w₁ i) * ∏ i, w₂ i = ∏ i, w i) :
    V₁.eulerPolynomial hw₁ hg * V₂.eulerPolynomial hw₂ hg = V.eulerPolynomial hw hg := by
  have := nonempty_moduli hg
  have : Nonempty (SmallModuli g n) := (toSmallModuli g n).symm.nonempty
  match h₁ : Fintype.card ι₁, h₂ : Fintype.card ι₂ with
  | 0, _ =>
    have := Fintype.card_eq_zero_iff.1 h₁
    rw [eulerPolynomial_of_isEmpty, one_mul]
    exact eulerPolynomial_eq_of_map hw hw₂ hg φ₂ hp₂ hs₂
      (fun x => h0 x (mem_range_zeroSection_of_isEmpty hg _)) (by omega) (by simpa using hW)
  | _, 0 =>
    have := Fintype.card_eq_zero_iff.1 h₂
    rw [eulerPolynomial_of_isEmpty (V := V₂), mul_one]
    exact eulerPolynomial_eq_of_map hw hw₁ hg φ₁ hp₁ hs₁
      (fun x h => h0 x h (mem_range_zeroSection_of_isEmpty hg _)) (by omega) (by simpa using hW)
  | m₁ + 1, m₂ + 1 =>
    have h : Fintype.card ι = m₁ + 1 + m₂ + 1 := by omega
    let e := (Fintype.equivFinOfCardEq h).symm
    let e₁ := (Fintype.equivFinOfCardEq h₁).symm
    let e₂ := (Fintype.equivFinOfCardEq h₂).symm
    obtain ⟨i, hi, his, hi0⟩ := V.exists_homeomorph_small e hw hg
    obtain ⟨i₁, hi₁, his₁, hi0₁⟩ := V₁.exists_homeomorph_small e₁ hw₁ hg
    obtain ⟨i₂, hi₂, his₂, hi0₂⟩ := V₂.exists_homeomorph_small e₂ hw₂ hg
    rw [eulerPolynomial_eq e, eulerPolynomial_eq e₁, eulerPolynomial_eq e₂, ← Polynomial.map_mul]
    have h := ((V₁.reindex e₁).smallOrbibundle (fun _ => hw₁ _) hg).map_eulerPolynomial_mul
      ((V.reindex e).smallOrbibundle (fun _ => hw _) hg)
      ((V₂.reindex e₂).smallOrbibundle (fun _ => hw₂ _) hg) (f₁ := .id _) (f₂ := .id _)
      (φ₁ := ((i₁ : C(V₁.Total, _)).comp φ₁).comp (i.symm : C(_, V.Total)))
      (φ₂ := ((i₂ : C(V₂.Total, _)).comp φ₂).comp (i.symm : C(_, V.Total)))
      ?_ ?_ ?_ ?_ ?_ rfl ?_
    · rw [map_pullback_id, map_pullback_id] at h
      rw [h]
    · exact i.surjective.forall.2 fun x => by simp [hi, hi₁, hp₁]
    · exact i.surjective.forall.2 fun x => by simp [hi, hi₂, hp₂]
    · exact fun t => i.surjective.forall.2 fun x => by simp [his, his₁, hs₁]
    · exact fun t => i.surjective.forall.2 fun x => by simp [his, his₂, hs₂]
    · exact i.surjective.forall.2 fun x => by simpa [hi0, hi0₁, hi0₂] using h0 x
    · exact ((congrArg₂ _ (e₁.prod_comp _) (e₂.prod_comp _)).trans hW).trans (e.prod_comp _).symm

end GromovWitten.CurveBundle
