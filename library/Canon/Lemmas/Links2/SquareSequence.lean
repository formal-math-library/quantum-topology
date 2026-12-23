import Canon.Lemmas.Links2.SplitSquare
import Canon.Lemmas.SingularHomology.CycleClass
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The long exact sequence of a square of chain complexes

For a square of chain complexes of modules whose sequence `0 → P → A ⊕ B → T → 0`, with the maps
`(a, -b)` and `c + d`, is exact, this file writes the long exact sequence of homology in terms of
the homology of `A` and of `B`, and its connecting homomorphism in terms of cycles.
-/

universe w v u

open CategoryTheory Limits HomologicalComplex AlgebraicTopology

namespace Published2.SplitSquare

section Exact

variable {R : Type v} [Ring R] {P A B T : ChainComplex (ModuleCat.{w} R) ℕ}

variable (A B) in
/-- The homology of a direct sum is the product of the homologies. -/
noncomputable def homologyProdEquiv (n : ℕ) :
    (A ⊞ B).homology n ≃ₗ[R] A.homology n × B.homology n :=
  LinearEquiv.ofLinearMap
    ((homologyMap (biprod.fst : A ⊞ B ⟶ A) n).hom.prod
      (homologyMap (biprod.snd : A ⊞ B ⟶ B) n).hom)
    ((homologyMap (biprod.inl : A ⟶ A ⊞ B) n).hom.coprod
      (homologyMap (biprod.inr : B ⟶ A ⊞ B) n).hom)
    (by
      have h₁ : homologyMap (biprod.inl : A ⟶ A ⊞ B) n ≫ homologyMap biprod.fst n = 𝟙 _ := by
        rw [← homologyMap_comp, biprod.inl_fst, homologyMap_id]
      have h₂ : homologyMap (biprod.inl : A ⟶ A ⊞ B) n ≫ homologyMap biprod.snd n = 0 := by
        rw [← homologyMap_comp, biprod.inl_snd, homologyMap_zero]
      have h₃ : homologyMap (biprod.inr : B ⟶ A ⊞ B) n ≫ homologyMap biprod.fst n = 0 := by
        rw [← homologyMap_comp, biprod.inr_fst, homologyMap_zero]
      have h₄ : homologyMap (biprod.inr : B ⟶ A ⊞ B) n ≫ homologyMap biprod.snd n = 𝟙 _ := by
        rw [← homologyMap_comp, biprod.inr_snd, homologyMap_id]
      rw [LinearMap.comp_coprod, LinearMap.prod_comp, LinearMap.prod_comp,
        ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
        h₁, h₂, h₃, h₄]
      exact LinearMap.coprod_inl_inr)
    (by
      have h : homologyMap (biprod.fst : A ⊞ B ⟶ A) n ≫ homologyMap biprod.inl n +
          homologyMap (biprod.snd : A ⊞ B ⟶ B) n ≫ homologyMap biprod.inr n = 𝟙 _ := by
        rw [← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add, biprod.total,
          homologyMap_id]
      exact congrArg (fun f => f.hom) h)

/-- The map `x ↦ (a x, -b x)` from the homology of `P` to that of `A` and of `B`. -/
noncomputable def toProd (a : P ⟶ A) (b : P ⟶ B) (n : ℕ) :
    P.homology n →ₗ[R] A.homology n × B.homology n :=
  (homologyMap a n).hom.prod (-(homologyMap b n).hom)

/-- The map `(x, y) ↦ c x + d y` from the homology of `A` and of `B` to that of `T`. -/
noncomputable def ofProd (c : A ⟶ T) (d : B ⟶ T) (n : ℕ) :
    A.homology n × B.homology n →ₗ[R] T.homology n :=
  (homologyMap c n).hom.coprod (homologyMap d n).hom

/-- The map to the homology of the direct sum, in terms of that of the summands. -/
theorem homologyProdEquiv_comp_lift (a : P ⟶ A) (b : P ⟶ B) (n : ℕ) :
    (homologyProdEquiv A B n).toLinearMap ∘ₗ (homologyMap (biprod.lift a (-b)) n).hom =
      toProd a b n := by
  have h₁ : homologyMap (biprod.lift a (-b)) n ≫ homologyMap biprod.fst n = homologyMap a n := by
    rw [← homologyMap_comp, biprod.lift_fst]
  have h₂ : homologyMap (biprod.lift a (-b)) n ≫ homologyMap biprod.snd n = -homologyMap b n := by
    rw [← homologyMap_comp, biprod.lift_snd, homologyMap_neg]
  exact LinearMap.ext fun x => Prod.ext (congrArg (fun f => f.hom x) h₁)
    (congrArg (fun f => f.hom x) h₂)

/-- The map from the homology of the direct sum, in terms of that of the summands. -/
theorem ofProd_comp_homologyProdEquiv (c : A ⟶ T) (d : B ⟶ T) (n : ℕ) :
    ofProd c d n ∘ₗ (homologyProdEquiv A B n).toLinearMap =
      (homologyMap (biprod.desc c d) n).hom := by
  have h : homologyMap (biprod.fst : A ⊞ B ⟶ A) n ≫ homologyMap c n +
      homologyMap (biprod.snd : A ⊞ B ⟶ B) n ≫ homologyMap d n =
        homologyMap (biprod.desc c d) n := by
    rw [← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add]
    refine congrArg (homologyMap · n) (biprod.hom_ext' _ _ ?_ ?_) <;> simp
  exact congrArg (fun f => f.hom) h

variable {a : P ⟶ A} {b : P ⟶ B} {c : A ⟶ T} {d : B ⟶ T}
  {w : biprod.lift a (-b) ≫ biprod.desc c d = 0} (hS : (ShortComplex.mk _ _ w).ShortExact) (n : ℕ)

include hS in
/-- Exactness at the homology of `A` and of `B`, for a module `M` isomorphic to the homology of
`T`. -/
theorem exact_toProd_ofProd {M : ModuleCat.{w} R} (θ : T.homology n ≅ M) :
    Function.Exact (toProd a b n) (θ.hom.hom ∘ₗ ofProd c d n) :=
  (LinearEquiv.postcomp_exact_iff_exact (e := θ.toLinearEquiv)).2
    (Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := .refl R _)
      (e₂ := homologyProdEquiv A B n) (e₃ := .refl R _) (homologyProdEquiv_comp_lift a b n).symm
      (ofProd_comp_homologyProdEquiv c d n)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hS.homology_exact₂ n)))

/-- Exactness at the homology of `P`, for a module `M` isomorphic to the homology of `T`. -/
theorem exact_δ_toProd {M : ModuleCat.{w} R} (θ : T.homology (n + 1) ≅ M) :
    Function.Exact (θ.inv ≫ hS.δ (n + 1) n rfl).hom (toProd a b n) :=
  (LinearEquiv.precomp_exact_iff_exact (e := θ.symm.toLinearEquiv)).2
    (Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := .refl R _) (e₂ := .refl R _)
      (e₃ := homologyProdEquiv A B n) rfl (homologyProdEquiv_comp_lift a b n).symm
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (hS.homology_exact₁ (n + 1) n rfl)))

/-- Exactness at a module `M` isomorphic to the homology of `T`. -/
theorem exact_ofProd_δ {M : ModuleCat.{w} R} (θ : T.homology (n + 1) ≅ M) :
    Function.Exact (θ.hom.hom ∘ₗ ofProd c d (n + 1)) (θ.inv ≫ hS.δ (n + 1) n rfl).hom :=
  (LinearEquiv.conj_exact_iff_exact _ _ θ.toLinearEquiv).2
    (Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := homologyProdEquiv A B (n + 1))
      (e₂ := .refl R _) (e₃ := .refl R _) (ofProd_comp_homologyProdEquiv c d (n + 1)) rfl
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (hS.homology_exact₃ (n + 1) n rfl)))

end Exact

section Cycles

variable {R : Type v} [CommRing R] {P A B T : ChainComplex (ModuleCat.{max u v} R) ℕ}
  {a : P ⟶ A} {b : P ⟶ B} {c : A ⟶ T} {d : B ⟶ T}
  {w : biprod.lift a (-b) ≫ biprod.desc c d = 0} (hS : (ShortComplex.mk _ _ w).ShortExact) (n : ℕ)

/-- For a chain `x` of `A` and a chain `y` of `B`, and a chain `z` of `P` with `a z = ∂x` and
`b z = -∂y`, the boundary of `(x, y)` in the direct sum is the image `(a z, -b z)` of `z`. -/
theorem lift_f_apply_eq_d (x : A.X (n + 1)) (y : B.X (n + 1)) (z : P.X n)
    (hx : (a.f n).hom z = (A.d (n + 1) n).hom x) (hy : (b.f n).hom z = -(B.d (n + 1) n).hom y) :
    ((biprod.lift a (-b)).f n).hom z = ((A ⊞ B).d (n + 1) n).hom
      (((biprod.inl : A ⟶ A ⊞ B).f (n + 1)).hom x +
        ((biprod.inr : B ⟶ A ⊞ B).f (n + 1)).hom y) := by
  have h₁ : (biprod.lift a (-b)).f n = a.f n ≫ (biprod.inl : A ⟶ A ⊞ B).f n -
      b.f n ≫ (biprod.inr : B ⟶ A ⊞ B).f n := by
    rw [biprod.lift_eq, Preadditive.neg_comp, ← sub_eq_add_neg, sub_f_apply, comp_f, comp_f]
  have h₂ := congrArg (fun f => f.hom x) ((biprod.inl : A ⟶ A ⊞ B).comm (n + 1) n)
  have h₃ := congrArg (fun f => f.hom y) ((biprod.inr : B ⟶ A ⊞ B).comm (n + 1) n)
  refine (congrArg (fun f => f.hom z) h₁).trans ?_
  refine Eq.trans ?_ (map_add _ _ _).symm
  refine Eq.trans ?_ (congrArg₂ (· + ·) h₂ h₃).symm
  change ((biprod.inl : A ⟶ A ⊞ B).f n).hom ((a.f n).hom z) -
    ((biprod.inr : B ⟶ A ⊞ B).f n).hom ((b.f n).hom z) = _
  rw [hx, hy, map_neg, sub_neg_eq_add]
  rfl

/-- The image of the pair `(x, y)` under `c + d`, followed by a chain map `φ`. -/
theorem desc_comp_f_apply {K : ChainComplex (ModuleCat.{max u v} R) ℕ} (c : A ⟶ T) (d : B ⟶ T)
    (φ : T ⟶ K) (m : ℕ) (x : A.X m) (y : B.X m) :
    ((c ≫ φ).f m).hom x + ((d ≫ φ).f m).hom y =
      (φ.f m).hom (((biprod.desc c d).f m).hom
        (((biprod.inl : A ⟶ A ⊞ B).f m).hom x + ((biprod.inr : B ⟶ A ⊞ B).f m).hom y)) := by
  have h₁ : (biprod.inl : A ⟶ A ⊞ B).f m ≫ (biprod.desc c d).f m ≫ φ.f m = (c ≫ φ).f m := by
    rw [← comp_f, ← comp_f, biprod.inl_desc_assoc]
  have h₂ : (biprod.inr : B ⟶ A ⊞ B).f m ≫ (biprod.desc c d).f m ≫ φ.f m = (d ≫ φ).f m := by
    rw [← comp_f, ← comp_f, biprod.inr_desc_assoc]
  refine Eq.trans (congrArg₂ (· + ·) (congrArg (fun f => f.hom x) h₁).symm
    (congrArg (fun f => f.hom y) h₂).symm) ?_
  exact (map_add ((biprod.desc c d).f m ≫ φ.f m).hom _ _).symm

variable {K : ChainComplex (ModuleCat.{max u v} R) ℕ} (φ : T ⟶ K)
  (θ : T.homology (n + 1) ≅ K.homology (n + 1)) (hθ : θ.hom = homologyMap φ (n + 1))

include hθ in
/-- The connecting homomorphism on cycles.  Let `φ : T ⟶ K` be a chain map that induces an
isomorphism `θ` on homology.  For chains `x` of `A` and `y` of `B` and a chain `z` of `P` with
`a z = ∂x` and `b z = -∂y`, the class of the cycle `φ (c x + d y)` goes to the class of `z`. -/
theorem inv_δ_cycleClass (x : A.X (n + 1)) (y : B.X (n + 1)) (z : P.X n)
    (hx : (a.f n).hom z = (A.d (n + 1) n).hom x) (hy : (b.f n).hom z = -(B.d (n + 1) n).hom y) :
    (θ.inv ≫ hS.δ (n + 1) n rfl).hom (cycleClass R K (n + 1)
        (((c ≫ φ).f (n + 1)).hom x + ((d ≫ φ).f (n + 1)).hom y)) =
      cycleClass R P n z := by
  have hp := lift_f_apply_eq_d n x y z hx hy
  have hθ' := homologyMap_cycleClass R φ (n + 1) _
    (isCycle_map_of_map_eq_d R (S := .mk _ _ w) n _ z hp)
  rw [desc_comp_f_apply, ← hθ', ← hθ]
  refine Eq.trans ?_ (δ_cycleClass R hS n _ z hp)
  exact congrArg (hS.δ (n + 1) n rfl).hom (θ.toLinearEquiv.symm_apply_apply _)

include hS hθ in
/-- Let `φ : T ⟶ K` be a chain map that induces an isomorphism on homology.  Every homology class of
`K` in a positive degree is the class of a cycle `φ (c x + d y)`, where `x` is a chain of `A` and
`y` is a chain of `B`, and there is a cycle `z` of `P` with `a z = ∂x` and `b z = -∂y`. -/
theorem exists_cycleClass_add (t : K.homology (n + 1)) :
    ∃ (x : A.X (n + 1)) (y : B.X (n + 1)) (z : P.X n), (a.f n).hom z = (A.d (n + 1) n).hom x ∧
      (b.f n).hom z = -(B.d (n + 1) n).hom y ∧ IsCycle R P n z ∧
      IsCycle R K (n + 1) (((c ≫ φ).f (n + 1)).hom x + ((d ≫ φ).f (n + 1)).hom y) ∧
      cycleClass R K (n + 1) (((c ≫ φ).f (n + 1)).hom x + ((d ≫ φ).f (n + 1)).hom y) = t := by
  obtain ⟨s, hs, hst⟩ := exists_cycleClass R (n + 1) (θ.inv.hom t)
  have hs' := (isCycle_succ_iff R n s).1 hs
  have hn (k : ℕ) := hS.map_of_exact (HomologicalComplex.eval _ _ k)
  obtain ⟨p, hp⟩ := (hn (n + 1)).moduleCat_surjective_g s
  obtain ⟨z, hz⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (hn n).exact (((A ⊞ B).d (n + 1) n).hom p)).1 (by
      have h := congrArg (fun f => f.hom p) ((biprod.desc c d).comm (n + 1) n)
      exact h.symm.trans ((congrArg (T.d (n + 1) n).hom hp).trans hs'))
  let x : A.X (n + 1) := ((biprod.fst : A ⊞ B ⟶ A).f (n + 1)).hom p
  let y : B.X (n + 1) := ((biprod.snd : A ⊞ B ⟶ B).f (n + 1)).hom p
  have hxy : ((biprod.inl : A ⟶ A ⊞ B).f (n + 1)).hom x +
      ((biprod.inr : B ⟶ A ⊞ B).f (n + 1)).hom y = p := by
    have h : (biprod.fst : A ⊞ B ⟶ A).f (n + 1) ≫ (biprod.inl : A ⟶ A ⊞ B).f (n + 1) +
        (biprod.snd : A ⊞ B ⟶ B).f (n + 1) ≫ (biprod.inr : B ⟶ A ⊞ B).f (n + 1) = 𝟙 _ := by
      rw [← comp_f, ← comp_f, ← add_f_apply, biprod.total, id_f]
    exact congrArg (fun f => f.hom p) h
  have hx : (a.f n).hom z = (A.d (n + 1) n).hom x := by
    have h₁ : (biprod.lift a (-b)).f n ≫ (biprod.fst : A ⊞ B ⟶ A).f n = a.f n := by
      rw [← comp_f, biprod.lift_fst]
    have h₂ := congrArg (fun f => f.hom p) ((biprod.fst : A ⊞ B ⟶ A).comm (n + 1) n)
    exact (congrArg (fun f => f.hom z) h₁).symm.trans
      ((congrArg ((biprod.fst : A ⊞ B ⟶ A).f n).hom hz).trans h₂.symm)
  have hy : (b.f n).hom z = -(B.d (n + 1) n).hom y := by
    have h₁ : (biprod.lift a (-b)).f n ≫ (biprod.snd : A ⊞ B ⟶ B).f n = -b.f n := by
      rw [← comp_f, biprod.lift_snd, neg_f_apply]
    have h₂ := congrArg (fun f => f.hom p) ((biprod.snd : A ⊞ B ⟶ B).comm (n + 1) n)
    have h₃ : -(b.f n).hom z = (B.d (n + 1) n).hom y :=
      (congrArg (fun f => f.hom z) h₁).symm.trans
        ((congrArg ((biprod.snd : A ⊞ B ⟶ B).f n).hom hz).trans h₂.symm)
    exact neg_eq_iff_eq_neg.1 h₃
  have hφ : ((c ≫ φ).f (n + 1)).hom x + ((d ≫ φ).f (n + 1)).hom y = (φ.f (n + 1)).hom s := by
    rw [desc_comp_f_apply, hxy]
    exact congrArg _ hp
  refine ⟨x, y, z, hx, hy, isCycle_of_map_eq_d R hS n p z hz, ?_, ?_⟩
  · rw [hφ]
    exact isCycle_map R φ (n + 1) s hs
  · rw [hφ, ← homologyMap_cycleClass R φ (n + 1) s hs, hst, ← hθ]
    exact θ.toLinearEquiv.apply_symm_apply t

end Cycles

end Published2.SplitSquare
