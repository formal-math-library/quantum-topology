import Canon.Lemmas.DerivedGeometry.Covectors.DualNumbers
import Canon.Lemmas.DerivedGeometry.Covectors.TangentVectors

/-!
# Unramified charts

A chart of a prestack is unramified at a point of it with values in a field if no vector other than
zero moves it within the class of the point. If the chart has coordinates and is smooth over the
prestack, this depends on the class and on the number of coordinates only.

## Main definition

* `DerivedGeometry.ClassicalPrestack.IsUnramifiedAt`: charts that are unramified at a point.

## Main result

* `DerivedGeometry.ClassicalPrestack.IsUnramifiedAt.of_coordinates`: the points of one class, of
  two charts with equally many coordinates.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry

section Algebra

variable {k R K : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing K] [Algebra k K] {n : ℕ}

/-- Maps of a trivial thickening with `n` parameters are given by the values of these. -/
private theorem exists_of_parameters (q : K →ₐ[k] R) {ν : Fin n → R} (hν : ∀ j l, ν j * ν l = 0) :
    ∃ β : TrivSqZeroExt K (Fin n → K) →ₐ[k] R, ∀ x, β x = q x.fst + ∑ j, q (x.snd j) * ν j :=
  ⟨TrivSqZeroExt.lift q
    { toFun := fun v => ∑ j, q (v j) * ν j
      map_add' := fun v v' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [Finset.smul_sum] }
    (fun v v' => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul_sum]
      exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => by
        rw [mul_mul_mul_comm, hν, mul_zero])
    (fun a v => by simp [Finset.mul_sum, mul_assoc])
    (fun a v => by simp [Finset.mul_sum, mul_comm, mul_left_comm]), fun x => rfl⟩

/-- Several tangent vectors at a point are a map to a trivial thickening. -/
private theorem exists_of_tangentVectors (q : R →ₐ[k] K) (d : Fin n → tangentVectors q) :
    ∃ α : R →ₐ[k] TrivSqZeroExt K (Fin n → K), ∀ a, α a = .inl (q a) + .inr fun j => (d j).1 a := by
  have h1 (j) : (d j).1 1 = 0 := by simpa using (d j).2 1 1
  exact ⟨{
    toFun := fun a => .inl (q a) + .inr fun j => (d j).1 a
    map_one' := by ext <;> simp [h1]
    map_mul' := fun a b => by
      ext
      · simp
      · simp [(d _).2 a b]
    map_zero' := by ext <;> simp
    map_add' := fun a b => by ext <;> simp
    commutes' := fun a => by
      rw [Algebra.algebraMap_eq_smul_one]
      ext <;> simp [h1, Algebra.algebraMap_eq_smul_one] }, fun a => rfl⟩

end Algebra

namespace ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {w y : X.obj}

/-- A map `f : w ⟶ y` is *unramified* if the maps from `w` to trivial thickenings of `y` that extend
`f` have the functions of the constant extension. -/
def IsUnramifiedAt (f : w ⟶ y) : Prop :=
  ∀ ⦃t : X.obj⦄ (i : y ⟶ t) (r : t ⟶ y), i ≫ r = 𝟙 y →
    (∀ a b, (X.p.map r).hom a = 0 → (X.p.map r).hom b = 0 → a * b = 0) →
      ∀ g : w ⟶ t, g ≫ r = f → X.p.map g = X.p.map (f ≫ i)

section Class

variable {w' : X.obj} {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n))
  (c' : CoordinateSystem k (X.p.obj w') (Fin n)) {f : w ⟶ y} {f' : w' ⟶ y}

include c' in
/-- The tangent vectors at the second of two points of one class that belong to the coordinates at
the first one. No trivial thickening is given by a combination of them. -/
private theorem exists_tangentVectors (hw : X.HasInfinitesimalLifting w) (hf' : IsUnramifiedAt f')
    (f : w ⟶ y) : ∃ δ : Fin n → tangentVectors (X.p.map f).hom,
      ∀ ⦃t : X.obj⦄ (i : y ⟶ t) (r : t ⟶ y), i ≫ r = 𝟙 y →
        (∀ a b, (X.p.map r).hom a = 0 → (X.p.map r).hom b = 0 → a * b = 0) →
        ∀ g : w ⟶ t, g ≫ r = f → ∀ ν : Fin n → X.p.obj t, (∀ j, (X.p.map r).hom (ν j) = 0) →
          (∀ a, (X.p.map g).hom a = (X.p.map i).hom ((X.p.map f).hom a) +
            ∑ j, (X.p.map i).hom ((δ j).1 a) * ν j) → ν = 0 := by
  classical
  let K := X.p.obj y
  obtain ⟨α, hα⟩ := exists_of_tangentVectors (X.p.map f').hom (c'.tangentVector (X.p.map f').hom)
  obtain ⟨v, m, e, hm⟩ := X.exists_lift_iso w'
    (S := .of k (TrivSqZeroExt K (Fin n → K))) (CommAlgCat.ofHom α)
  have he : e.hom ≫ e.inv = 𝟙 _ := e.hom_inv_id
  obtain ⟨ρ, hρ, hmρ⟩ := X.exists_factor m f'
    (e.inv ≫ CommAlgCat.ofHom (TrivSqZeroExt.fstHom k K (Fin n → K))) (by
      rw [hm, Category.assoc, reassoc_of% he]
      ext a
      simp [hα])
  have hρ' (x) : (X.p.map ρ).hom x = (e.inv.hom x).fst := by rw [hρ]; rfl
  have hinv (x) : e.inv.hom (e.hom.hom x) = x := congrArg (fun h => h.hom x) he
  obtain ⟨g', hg'⟩ := hw ρ (fun x => ⟨e.hom.hom (.inl x), by rw [hρ', hinv]; rfl⟩)
    (fun x z hx hz => (CommAlgCat.algEquivOfIso e).symm.injective (by
      change e.inv.hom (x * z) = e.inv.hom 0
      rw [hρ'] at hx hz
      rw [map_mul, map_zero]
      ext <;> simp [hx, hz])) f
  have hg'f (a) : (e.inv.hom ((X.p.map g').hom a)).fst = (X.p.map f).hom a := by
    rw [← hρ', ← hg', Functor.map_comp]
    rfl
  let δ (j : Fin n) : tangentVectors (X.p.map f).hom := ⟨
    { toFun := fun a => (e.inv.hom ((X.p.map g').hom a)).snd j
      map_add' := fun a b => by simp
      map_smul' := fun a b => by simp }, fun a b => by simp [hg'f]⟩
  refine ⟨δ, fun t i r hir hz g hg ν hν h => ?_⟩
  have hir' (a) : (X.p.map r).hom ((X.p.map i).hom a) = a := by
    have := congrArg (fun h => (X.p.map h).hom a) hir
    rwa [Functor.map_comp, CategoryTheory.Functor.map_id] at this
  obtain ⟨β, hβ⟩ := exists_of_parameters (X.p.map i).hom fun j l => hz _ _ (hν j) (hν l)
  obtain ⟨χ, hχ, hgχ⟩ := X.exists_factor g' g (e.inv ≫ CommAlgCat.ofHom β) (by
    ext a
    rw [h]
    change _ = β (e.inv.hom ((X.p.map g').hom a))
    rw [hβ, hg'f]
    rfl)
  have hχr : χ ≫ r = ρ := X.hom_ext_of_factor g' (by
    ext a
    rw [Functor.map_comp, hχ, hρ']
    change (X.p.map r).hom (β (e.inv.hom a)) = _
    rw [hβ]
    simp [hir', hν]) (by rw [← Category.assoc, hgχ, hg, hg'])
  have h1 := hf' i r hir hz (m ≫ χ) (by rw [Category.assoc, hχr, hmρ])
  funext l
  have h2 := congrArg (fun h => h.hom (c'.coord l)) h1
  rw [Functor.map_comp, Functor.map_comp, hχ, hm, Category.assoc, reassoc_of% he] at h2
  change β (α (c'.coord l)) = (X.p.map i).hom ((X.p.map f').hom (c'.coord l)) at h2
  rw [hβ, hα] at h2
  simpa [CoordinateSystem.tangentVector, c'.deriv_coord, apply_ite] using h2

/-- These tangent vectors are a basis. -/
private theorem isUnit_det (hy : IsField (X.p.obj y)) {δ : Fin n → tangentVectors (X.p.map f).hom}
    (hδ : ∀ ⦃t : X.obj⦄ (i : y ⟶ t) (r : t ⟶ y), i ≫ r = 𝟙 y →
      (∀ a b, (X.p.map r).hom a = 0 → (X.p.map r).hom b = 0 → a * b = 0) →
      ∀ g : w ⟶ t, g ≫ r = f → ∀ ν : Fin n → X.p.obj t, (∀ j, (X.p.map r).hom (ν j) = 0) →
        (∀ a, (X.p.map g).hom a = (X.p.map i).hom ((X.p.map f).hom a) +
          ∑ j, (X.p.map i).hom ((δ j).1 a) * ν j) → ν = 0) :
    IsUnit (Matrix.of fun l j => (δ j).1 (c.coord l)).det := by
  let := hy.toField
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  obtain ⟨a, ha, hMa⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨t, i, r, e, hir, hi, hr⟩ := X.exists_dualNumber y
  have h1 := hδ i r hir (fun x z hx hz => by
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [hr] at hx hz
    rw [← map_mul, show x * z = 0 by ext <;> simp [hx, hz], map_zero]) (f ≫ i)
    (by rw [Category.assoc, hir, Category.comp_id]) (fun j => e (.inr (a j)))
    (fun j => by rw [hr, TrivSqZeroExt.fst_inr]) fun b => ?_
  · exact ha (funext fun j => TrivSqZeroExt.inr_injective (e.injective
      ((congrFun h1 j).trans (by simp))))
  · have hD : ∑ j, a j • δ j = 0 := by
      rw [c.eq_sum_tangentVector _ (∑ j, a j • δ j)]
      refine Finset.sum_eq_zero fun l _ => ?_
      have h2 : (∑ j, a j • δ j).1 (c.coord l) = 0 := by
        simpa [Matrix.mulVec, dotProduct, LinearMap.sum_apply, mul_comm] using congrFun hMa l
      rw [h2, zero_smul]
    have h3 : ∑ j, (δ j).1 b * a j = 0 := by
      simpa [LinearMap.sum_apply, mul_comm] using congrArg (fun D => D.1 b) hD
    have h4 : ∑ j, (X.p.map i).hom ((δ j).1 b) * e (.inr (a j)) = 0 := by
      simp only [hi, ← map_mul, TrivSqZeroExt.inl_mul_inr, smul_eq_mul]
      rw [← map_sum, ← TrivSqZeroExt.inr_sum, h3, TrivSqZeroExt.inr_zero, map_zero]
    rw [h4, add_zero, Functor.map_comp]
    rfl

include c c' in
/-- **If one of two smooth charts with equally many coordinates is unramified at a point, the other
one is unramified at all points of the class of this point.** -/
theorem IsUnramifiedAt.of_coordinates (hw : X.HasInfinitesimalLifting w)
    (hy : IsField (X.p.obj y)) (hf' : IsUnramifiedAt f') (f : w ⟶ y) : IsUnramifiedAt f := by
  classical
  obtain ⟨δ, hδ⟩ := exists_tangentVectors c' hw hf' f
  have hM := isUnit_det c hy hδ
  set M := Matrix.of fun l j => (δ j).1 (c.coord l)
  intro t i r hir hz g hg
  have hir' (a) : (X.p.map r).hom ((X.p.map i).hom a) = a := by
    have := congrArg (fun h => (X.p.map h).hom a) hir
    rwa [Functor.map_comp, CategoryTheory.Functor.map_id] at this
  let q := (X.p.map i).hom.comp (X.p.map f).hom
  have hgq (a) : (X.p.map r).hom ((X.p.map g).hom a - q a) = 0 := by
    have h1 := congrArg (fun h => (X.p.map h).hom a) hg
    rw [Functor.map_comp] at h1
    rw [map_sub, sub_eq_zero]
    exact h1.trans (hir' _).symm
  let E₁ : tangentVectors q := ⟨(X.p.map g).hom.toLinearMap - q.toLinearMap, fun a b => by
    have := hz _ _ (hgq a) (hgq b)
    simp only [LinearMap.sub_apply, AlgHom.toLinearMap_apply, map_mul]
    linear_combination this⟩
  let ν (j : Fin n) : X.p.obj t := ∑ l, (X.p.map i).hom (M⁻¹ j l) * E₁.1 (c.coord l)
  let E₂ : tangentVectors q := ∑ j, ν j • ⟨(X.p.map i).hom.toLinearMap ∘ₗ (δ j).1, fun a b => by
    simp [(δ j).2 a b, q]⟩
  have hE₂ (a) : E₂.1 a = ∑ j, (X.p.map i).hom ((δ j).1 a) * ν j := by
    simp only [E₂, Submodule.coe_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hE : E₁ = E₂ := by
    rw [c.eq_sum_tangentVector q E₁, c.eq_sum_tangentVector q E₂]
    refine Finset.sum_congr rfl fun l _ => congrArg (· • _) ?_
    have h1 (l') : ∑ j, M l j * M⁻¹ j l' = if l = l' then 1 else 0 := by
      rw [← Matrix.mul_apply, M.mul_nonsing_inv hM, Matrix.one_apply]
    rw [hE₂]
    simp only [ν, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum]
    change _ = ∑ l', (X.p.map i).hom (∑ j, M l j * M⁻¹ j l') * E₁.1 (c.coord l')
    simp [h1, apply_ite]
  have hν := hδ i r hir hz g hg ν (fun j => by
    simp only [ν, map_sum, map_mul]
    exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (hgq _))
    (fun a => by
      rw [← hE₂, ← hE]
      exact (add_sub_cancel (q a) _).symm)
  ext a
  have h1 := hE₂ a
  rw [← hE, hν] at h1
  rw [Functor.map_comp]
  exact sub_eq_zero.1 (h1.trans (by simp))

end Class

end ClassicalPrestack

end DerivedGeometry
