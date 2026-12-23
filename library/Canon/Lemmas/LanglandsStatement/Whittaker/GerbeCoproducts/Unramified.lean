import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Coproduct

/-!
# Coproducts of points of the gerbe of square roots are unramified

Two points of the gerbe of square roots of a line have a coproduct over an algebra over that of the
coproduct of the points below them.  If `2` is invertible, this algebra is unramified, as an
isomorphism of square roots has at most one lift along a square-zero thickening.

## Main results

* `LanglandsStatement.SquareRootPoint.hom_eq_of_comp_eq`: unique lifts.
* `LanglandsStatement.SquareRootPoint.formallyUnramified_of_coproduct`: the coproduct.
-/

universe u

open CategoryTheory TensorProduct DerivedGeometry

namespace LanglandsStatement.SquareRootPoint

variable {k : Type u} [CommRing k] (h2 : IsUnit (2 : k)) {X : ClassicalPrestack k} {L : StackLine X}

include h2

/-- Two morphisms of points of the gerbe over one morphism of points that are equal on a square-zero
thickening are equal, if `2` is invertible. -/
theorem hom_eq_of_comp_eq {Q Y Y₀ : SquareRootPoint L} {f f' : Q ⟶ Y} (h : f.point = f'.point)
    (q : Y ⟶ Y₀)
    (hq : ∀ x y, (X.p.map q.point).hom x = 0 → (X.p.map q.point).hom y = 0 → x * y = 0)
    (hfq : f ≫ q = f' ≫ q) : f = f' := by
  obtain ⟨l, ⟨hl, hlf⟩, -⟩ := existsUnique_semilinear_factor (τ := RingHom.id _) f.root f.root_smul
    f.span_range_root f'.root fun r x ↦ by rw [h]; exact f'.root_smul r x
  -- the maps differ by a function
  obtain ⟨ε, hε⟩ := (Module.Invertible.toModuleEnd_bijective (X.p.obj Y.point) Y.root).surjective
    { toFun := l, map_add' := l.map_add, map_smul' := hl }
  have hf (x) : f'.root x = ε • f.root x := (hlf x).symm.trans (DFunLike.congr_fun hε _).symm
  have h₁ : (X.p.map q.point).hom ε = 1 := by
    refine FaithfulSMul.eq_of_smul_eq_smul (α := Y₀.root) (DFunLike.congr_fun (semilinear_ext
      (τ := RingHom.id _) (f ≫ q).span_range_root (g := DistribSMul.toAddMonoidHom _ _)
        (h := DistribSMul.toAddMonoidHom _ _) (fun r y ↦ smul_comm _ r y)
          (fun r y ↦ smul_comm _ r y) ?_))
    rintro _ ⟨x, rfl⟩
    change (X.p.map q.point).hom ε • q.root (f.root x) = (1 : X.p.obj Y₀.point) • (f ≫ q).root x
    rw [← q.root_smul, ← hf, one_smul, hfq]
    rfl
  have h₂ : ε * ε = 1 := by
    refine FaithfulSMul.eq_of_smul_eq_smul (α := L.module Y.point) (DFunLike.congr_fun
      (semilinear_ext (τ := RingHom.id _) (L.span_range_map f.point)
        (g := DistribSMul.toAddMonoidHom _ _) (h := DistribSMul.toAddMonoidHom _ _)
          (fun r y ↦ smul_comm _ r y) (fun r y ↦ smul_comm _ r y) ?_))
    rintro _ ⟨l, rfl⟩
    obtain ⟨w, rfl⟩ := Q.square_surjective l
    change (ε * ε) • L.map f.point _ = (1 : X.p.obj Y.point) • L.map f.point _
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
    | tmul a b =>
      rw [lift.tmul, one_smul, f.map_square, mul_smul, ← map_smul, ← LinearMap.map_smul₂, ← hf,
        ← hf, ← f'.map_square, ← f.map_square, h]
  have h₃ := hq (ε - 1) (ε - 1) (by rw [map_sub, h₁, map_one, sub_self])
    (by rw [map_sub, h₁, map_one, sub_self])
  obtain ⟨c, hc⟩ := (show IsUnit (2 : X.p.obj Y.point) by
    have h := h2.map (algebraMap k (X.p.obj Y.point))
    rwa [map_ofNat] at h).exists_right_inv
  have h₄ : ε = 1 := by linear_combination c * h₂ - c * h₃ - (ε - 1) * hc
  exact Hom.ext h (AddMonoidHom.ext fun x ↦ by rw [hf, h₄, one_smul])

/-- **Coproducts in the gerbe are unramified** over the coproducts below it, if `2` is
invertible. -/
theorem formallyUnramified_of_coproduct {Qa Qb C : SquareRootPoint L} {M : Qa ⟶ C} {N : Qb ⟶ C}
    (hC : ∀ {Y : SquareRootPoint L} (f : Qa ⟶ Y) (g : Qb ⟶ Y), ∃! t : C ⟶ Y,
      M ≫ t = f ∧ N ≫ t = g) {c : X.obj} {m : Qa.point ⟶ c} {n : Qb.point ⟶ c} {π : c ⟶ C.point}
    (hm : m ≫ π = M.point) (hn : n ≫ π = N.point) :
    (X.p.map π).hom.toRingHom.FormallyUnramified := by
  let := (X.p.map π).hom.toRingHom.toAlgebra
  refine Algebra.FormallyUnramified.iff_comp_injective.2 fun B _ _ I hI g g' hg ↦ ?_
  let _ : Algebra k B := ((algebraMap (X.p.obj c) B).comp (algebraMap k (X.p.obj c))).toAlgebra
  have : IsScalarTower k (X.p.obj c) B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k (X.p.obj c) (X.p.obj C.point) :=
    .of_algebraMap_eq fun r ↦ ((X.p.map π).hom.commutes r).symm
  let γ : X.p.obj C.point ⟶ .of k B := CommAlgCat.ofHom (g.restrictScalars k)
  let γ' : X.p.obj C.point ⟶ .of k B := CommAlgCat.ofHom (g'.restrictScalars k)
  have hπ : X.p.map π ≫ γ = X.p.map π ≫ γ' := by
    ext r
    exact (g.commutes r).trans (g'.commutes r).symm
  have hM : X.p.map M.point ≫ γ = X.p.map M.point ≫ γ' := by
    rw [← hm, Functor.map_comp, Category.assoc, hπ, Category.assoc]
  -- two points over the thickening
  obtain ⟨Y, φ, e, hφ⟩ := C.exists_lift_iso γ
  obtain ⟨φ', hφ', hMφ⟩ : ∃ φ' : C ⟶ Y, X.p.map φ'.point = γ' ≫ e.hom ∧ M ≫ φ' = M ≫ φ :=
    (squareRootGerbe L).exists_factor M (M ≫ φ) (γ' ≫ e.hom) (by
      change X.p.map (M.point ≫ φ.point) = X.p.map M.point ≫ _
      rw [Functor.map_comp, hφ, reassoc_of% hM]
      rfl)
  obtain ⟨Y₀, q, e₀, hq⟩ := Y.exists_lift_iso (e.inv ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))
  have hφq : φ ≫ q = φ' ≫ q := by
    refine (squareRootGerbe L).hom_ext_of_factor M ?_ ?_
    · change X.p.map (φ.point ≫ q.point) = X.p.map (φ'.point ≫ q.point)
      have h : γ ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) =
          γ' ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) := by
        ext r
        exact AlgHom.congr_fun hg r
      rw [Functor.map_comp, Functor.map_comp, hφ, hφ', hq]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [reassoc_of% h]
    · exact (Category.assoc M φ q).symm.trans ((congrArg (· ≫ q) hMφ.symm).trans
        (Category.assoc M φ' q))
  have hNφ : N ≫ φ = N ≫ φ' := by
    refine hom_eq_of_comp_eq h2 ?_ q (fun x y hx hy ↦ ?_) ?_
    · have h : π ≫ φ.point = π ≫ φ'.point := by
        refine X.hom_ext_of_factor m ?_ ?_
        · rw [Functor.map_comp, Functor.map_comp, hφ, hφ', reassoc_of% hπ]
        · rw [← Category.assoc, hm, ← Category.assoc, hm]
          exact congrArg Hom.point hMφ.symm
      change N.point ≫ φ.point = N.point ≫ φ'.point
      rw [← hn, Category.assoc, h, Category.assoc]
    · have hI' {z} (hz : (X.p.map q.point).hom z = 0) : e.inv.hom z ∈ I := by
        rw [hq] at hz
        exact Ideal.Quotient.eq_zero_iff_mem.1
          ((map_eq_zero_iff _ (CommAlgCat.algEquivOfIso e₀).injective).1 hz)
      refine (map_eq_zero_iff _ (CommAlgCat.algEquivOfIso e).symm.injective).1 ?_
      rw [map_mul]
      exact Ideal.mem_bot.1 (hI ▸ sq I ▸ Ideal.mul_mem_mul (hI' hx) (hI' hy))
    · exact (Category.assoc N φ q).trans ((congrArg (N ≫ ·) hφq).trans
        (Category.assoc N φ' q).symm)
  obtain rfl : φ = φ' := (hC (M ≫ φ) (N ≫ φ)).unique ⟨rfl, rfl⟩ ⟨hMφ, hNφ.symm⟩
  have h : γ = γ' := (cancel_mono e.hom).1 (hφ.symm.trans hφ')
  exact AlgHom.ext fun r ↦ AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h) r

end LanglandsStatement.SquareRootPoint
