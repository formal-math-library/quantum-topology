import Canon.Lemmas.LanglandsStatement.Whittaker.UnramifiedPoint

/-!
# Unramified charts and one parameter

A chart is unramified at a point with values in a field if it is so for movements of the point with
one parameter.

## Main result

* `DerivedGeometry.ClassicalPrestack.isUnramifiedAt_of_dualNumber`
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {w y : X.obj}

/-- **A map to a point over a field is unramified** if it is so along the trivial thickening with
one parameter. -/
theorem isUnramifiedAt_of_dualNumber (hy : IsField (X.p.obj y)) {f : w ⟶ y}
    (h : ∀ ⦃t : X.obj⦄ (i : y ⟶ t) (r : t ⟶ y) (e : DualNumber (X.p.obj y) ≃ₐ[k] X.p.obj t),
      i ≫ r = 𝟙 y → (∀ a, (X.p.map i).hom a = e (.inl a)) →
        (∀ x, (X.p.map r).hom (e x) = x.fst) → ∀ g : w ⟶ t, g ≫ r = f →
          X.p.map g = X.p.map (f ≫ i)) : IsUnramifiedAt f := by
  intro t i r hir hz g hg
  let K := X.p.obj y
  let F := hy.toField
  let A : Algebra K (X.p.obj t) := (X.p.map i).hom.toAlgebra
  have hri (a) : (X.p.map r).hom ((X.p.map i).hom a) = a := by
    have := congrArg (fun h => (X.p.map h).hom a) hir
    rwa [Functor.map_comp, CategoryTheory.Functor.map_id] at this
  ext a
  by_contra hne
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero K (sub_ne_zero.2 hne)
  -- the functions of the thickening, up to the form `l`
  let p (x : X.p.obj t) : K := (X.p.map r).hom x
  let d (x : X.p.obj t) : X.p.obj t := x - (X.p.map i).hom (p x)
  have hd (x) : (X.p.map r).hom (d x) = 0 := by simp [d, p, hri]
  have hl' (x : K) (z) : l ((X.p.map i).hom x * z) = x * l z := l.map_smul x z
  let φ : X.p.obj t →ₐ[k] DualNumber K :=
    { toFun x := .inl (p x) + .inr (l (d x))
      map_one' := by ext <;> simp [p, d]
      map_mul' x z := by
        have h1 : d (x * z) = (X.p.map i).hom (p x) * d z + (X.p.map i).hom (p z) * d x := by
          have h2 := hz _ _ (hd x) (hd z)
          simp only [d, p, map_mul] at h2 ⊢
          linear_combination h2
        ext
        · simp [p]
        · simp [h1, hl', mul_comm]
      map_zero' := by ext <;> simp [p, d]
      map_add' x z := by
        have h1 : d (x + z) = d x + d z := by
          simp only [d, p, map_add]
          ring
        ext <;> simp [p, h1]
      commutes' x := by ext <;> simp [p, d, Algebra.algebraMap_eq_smul_one] }
  obtain ⟨t', q, e, hq⟩ := X.exists_lift_iso t (S := .of k (DualNumber K)) (CommAlgCat.ofHom φ)
  have he : e.hom ≫ e.inv = 𝟙 _ := e.hom_inv_id
  obtain ⟨r', hr', hqr⟩ := X.exists_factor q r
    (e.inv ≫ CommAlgCat.ofHom (TrivSqZeroExt.fstHom k K K)) (by
      rw [hq, Category.assoc, reassoc_of% he]
      ext x
      simp [φ, p])
  have h1 := h (i ≫ q) r' (CommAlgCat.algEquivOfIso e) (by rw [Category.assoc, hqr, hir])
    (fun x => by
      rw [Functor.map_comp, hq]
      refine congrArg e.hom.hom (?_ : φ ((X.p.map i).hom x) = _)
      ext <;> simp [φ, p, d, hri])
    (fun x => by
      rw [hr']
      exact congrArg (fun h => (h.hom x).fst) he) (g ≫ q) (by rw [Category.assoc, hqr, hg])
  have h2 (j : w ⟶ t) : e.inv.hom ((X.p.map (j ≫ q)).hom a) = φ ((X.p.map j).hom a) := by
    rw [Functor.map_comp, hq]
    exact congrArg (fun h => h.hom (φ ((X.p.map j).hom a))) he
  have h3 : φ ((X.p.map g).hom a) = φ ((X.p.map (f ≫ i)).hom a) := by
    rw [← h2, ← h2, h1, Category.assoc]
  have h4 : p ((X.p.map g).hom a) = p ((X.p.map (f ≫ i)).hom a) := by
    simpa [φ] using congrArg TrivSqZeroExt.fst h3
  have h5 : l (d ((X.p.map g).hom a)) = l (d ((X.p.map (f ≫ i)).hom a)) := by
    simpa [φ] using congrArg TrivSqZeroExt.snd h3
  refine hl ?_
  rw [show (X.p.map g).hom a - (X.p.map (f ≫ i)).hom a =
    d ((X.p.map g).hom a) - d ((X.p.map (f ≫ i)).hom a) by simp [d, h4], map_sub, h5, sub_self]

end DerivedGeometry.ClassicalPrestack
