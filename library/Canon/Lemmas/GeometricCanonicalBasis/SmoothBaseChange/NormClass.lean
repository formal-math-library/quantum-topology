/-
Push-forward of torsion classes of degree one along finite free algebras, by norms.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Descent
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Acyclic
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Integral
import Canon.Lemmas.StatementNotions.EtaleCohomology.TorsionComplex
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Norms of torsion classes

Let `R` be a finite free algebra over `k`, and `N` an integer that is invertible. The norm of roots
of unity of order `N` gives a homomorphism from `H¹(A ⊗ R, μ_N)` to `H¹(A, μ_N)` for every algebra
`A` over `k`. It is constructed here for one cocycle: over an étale cover `S` of `A` the cocycle is
a coboundary, and its differences on `S ⊗ S` are roots of unity, of which one takes the norms.

## Main results

* `exists_norm_cochain`: the norm of a cochain on a cover.
* `exists_norm_class`: the norm of a class, and its restriction to a point.
-/

universe u v

open CategoryTheory TensorProduct StatementNotions StatementNotions.EtaleCohomology
open Algebra.TensorProduct (includeLeft includeRight)

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The norm of a finite free algebra commutes with extensions of scalars. -/
theorem norm_map_id {k R E E' : Type*} [CommRing k] [CommRing R] [CommRing E] [CommRing E']
    [Algebra k R] [Algebra k E] [Algebra k E'] [Module.Finite k R] [Module.Free k R]
    (f : E →ₐ[k] E') (x : E ⊗[k] R) :
    Algebra.norm E' (Algebra.TensorProduct.map f (AlgHom.id k R) x) = f (Algebra.norm E x) := by
  classical
  let b := Module.Free.chooseBasis k R
  rw [Algebra.norm_eq_matrix_det (Algebra.TensorProduct.basis E' b),
    Algebra.norm_eq_matrix_det (Algebra.TensorProduct.basis E b), AlgHom.map_det]
  congr 1
  ext i j
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul]
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, Finsupp.add_apply, hx, hy]
  | tmul e r =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.basis_apply,
      Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, Algebra.TensorProduct.basis_repr_tmul,
      Algebra.TensorProduct.basis_repr_tmul]
    simp

variable {k : Type u} [CommRing k] (J : UnitsResolution.{u, v} k) {N : ℕ} {R : Type u} [CommRing R]
  [Algebra k R] [Module.Finite k R]

/-- Torsion classes of degree one of a finite algebra over `A` vanish on an étale cover of `A`. -/
theorem exists_cover_finite (hN0 : N ≠ 0) {A : Type u} [CommRing A] [Algebra k A]
    (hN : IsUnit (N : A)) {x : J.obj 1 (A ⊗[k] R)} (hNx : N • x = 0) (hx : J.d 1 _ x = 0) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra A S) (_ : IsScalarTower k A S)
      (_ : Algebra.Etale A S) (_ : Module.FaithfullyFlat A S) (y : J.obj 0 (S ⊗[k] R)), N • y = 0 ∧
      J.d 0 _ y = J.map 1
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A S) (AlgHom.id k R)) x := by
  have hF (n : ℕ) := ((J.isFlasque n).torsion N).tensorRight (.of k R)
  have := (hF 0).preservesFilteredColimits
  have := (hF 1).preservesFilteredColimits
  obtain ⟨S, _, _, _, _, _, _, y, hy⟩ := exists_etale_app_eq_of_forall_isStrictLocalization
    (Functor.whiskerLeft (MonoidalCategory.tensorRight (CommAlgCat.of k R)) (J.torsionD N 0))
    (fun A _ _ => (FunctorComplex.bijective_pi_of_isFlasque (hF 0) A).2)
    (fun A _ _ => (FunctorComplex.bijective_pi_of_isFlasque (hF 1) A).1) ⟨x, hNx⟩
    fun C _ _ _ _ hC m hm hCm => by
      have := hC.isLocalRing
      have := hC.hasEtaleSections
      have := HasEtaleSections.of_finite C (C ⊗[k] R)
      have hNC : IsUnit (N : C ⊗[k] R) := by
        simpa using (hN.map (algebraMap A C)).map (algebraMap C (C ⊗[k] R))
      obtain ⟨y, hNy, hy⟩ := J.exists_nsmul_eq_zero_and_d_eq_of_hasEtaleSections hN0 hNC
        (x := J.map 1 (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A C) (AlgHom.id k R)) x)
        (by rw [J.d_map, hx, map_zero]) (by rw [← map_nsmul, hNx, map_zero])
      exact ⟨⟨y, hNy⟩, Subtype.ext hy⟩
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, y.1, y.2, congr_arg Subtype.val hy⟩

/-- Torsion cocycles of a cover are coboundaries of torsion elements. -/
theorem exists_torsion_map_sub_map_eq (hN0 : N ≠ 0) {A S : Type u} [CommRing A] [CommRing S]
    [Algebra k A] [Algebra A S] [Algebra k S] [IsScalarTower k A S] [Algebra.Etale A S]
    [Module.FaithfullyFlat A S] {n : ℕ} {x : J.obj n (S ⊗[A] S)} (hNx : N • x = 0)
    (hx : J.map n ((Algebra.TensorProduct.map (includeLeft : S →ₐ[A] S ⊗[A] S)
      (AlgHom.id A S)).restrictScalars k) x =
      J.map n (includeLeft : S ⊗[A] S →ₐ[k] (S ⊗[A] S) ⊗[A] S) x +
        J.map n ((Algebra.TensorProduct.map (includeRight : S →ₐ[A] S ⊗[A] S)
      (AlgHom.id A S)).restrictScalars k) x) :
    ∃ y : J.obj n S, N • y = 0 ∧ J.map n (includeLeft : S →ₐ[k] S ⊗[A] S) y -
      J.map n ((includeRight : S →ₐ[A] S ⊗[A] S).restrictScalars k) y = x := by
  obtain ⟨y, rfl⟩ := J.exists_map_sub_map_eq n hx
  obtain ⟨v, hv⟩ := J.exists_map_eq n (R := A) (x := N • y) (by
    rw [smul_sub, sub_eq_zero] at hNx
    rw [map_nsmul, map_nsmul, hNx])
  obtain ⟨v, rfl⟩ := J.exists_nsmul_eq hN0 v
  have h : (includeLeft : S →ₐ[k] S ⊗[A] S).comp (IsScalarTower.toAlgHom k A S) =
      ((includeRight : S →ₐ[A] S ⊗[A] S).restrictScalars k).comp (IsScalarTower.toAlgHom k A S) :=
    AlgHom.ext fun a => Algebra.TensorProduct.tmul_one_eq_one_tmul a
  refine ⟨y - J.map n (IsScalarTower.toAlgHom k A S) v, ?_, ?_⟩
  · rw [smul_sub, ← map_nsmul, hv, sub_self]
  · rw [map_sub, map_sub, ← J.map_comp, ← J.map_comp, h, sub_sub_sub_cancel_right]

variable [Module.Free k R]

/-- The norm of a cochain of degree zero on a cover, whose differential comes from the base. -/
theorem exists_norm_cochain (hN0 : N ≠ 0) {A S : Type u} [CommRing A] [CommRing S] [Algebra k A]
    [Algebra A S] [Algebra k S] [IsScalarTower k A S] [Algebra.Etale A S]
    [Module.FaithfullyFlat A S] {x : J.obj 1 (A ⊗[k] R)} {y : J.obj 0 (S ⊗[k] R)} (hNy : N • y = 0)
    (hy : J.d 0 _ y = J.map 1
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A S) (AlgHom.id k R)) x) :
    ∃ y' : J.obj 0 S, N • y' = 0 ∧ ∀ (E : Type u) [CommRing E] [Algebra k E] (f g : S →ₐ[k] E),
      f.comp (IsScalarTower.toAlgHom k A S) = g.comp (IsScalarTower.toAlgHom k A S) →
        ∃ ζ : (E ⊗[k] R)ˣ, ζ ^ N = 1 ∧
          J.ε _ (.ofMul ζ) = J.map 0 (Algebra.TensorProduct.map f (AlgHom.id k R)) y -
            J.map 0 (Algebra.TensorProduct.map g (AlgHom.id k R)) y ∧
          J.ε E (.ofMul (Units.map (Algebra.norm E) ζ)) = J.map 0 f y' - J.map 0 g y' := by
  let T {E E' : Type u} [CommRing E] [CommRing E'] [Algebra k E] [Algebra k E'] (f : E →ₐ[k] E') :
      E ⊗[k] R →ₐ[k] E' ⊗[k] R := Algebra.TensorProduct.map f (AlgHom.id k R)
  have hT {E E' E'' : Type u} [CommRing E] [CommRing E'] [CommRing E''] [Algebra k E] [Algebra k E']
      [Algebra k E''] (f : E →ₐ[k] E') (g : E' →ₐ[k] E'') : (T g).comp (T f) = T (g.comp f) :=
    Algebra.TensorProduct.ext' fun _ _ => rfl
  let i₁ : S →ₐ[k] S ⊗[A] S := includeLeft
  let i₂ : S →ₐ[k] S ⊗[A] S := (includeRight : S →ₐ[A] S ⊗[A] S).restrictScalars k
  have hi : i₁.comp (IsScalarTower.toAlgHom k A S) = i₂.comp (IsScalarTower.toAlgHom k A S) :=
    AlgHom.ext fun a => Algebra.TensorProduct.tmul_one_eq_one_tmul a
  obtain ⟨ζ, hζ, hζy⟩ := J.exists_ε_eq_of_nsmul_eq_zero
    (x := J.map 0 (T i₁) y - J.map 0 (T i₂) y) (N := N)
    (by rw [smul_sub, ← map_nsmul, ← map_nsmul, hNy, map_zero, map_zero, sub_zero])
    (by rw [map_sub, J.d_map, J.d_map, hy, ← J.map_comp, ← J.map_comp]
        change J.map 1 ((T i₁).comp (T _)) x - J.map 1 ((T i₂).comp (T _)) x = 0
        rw [hT, hT, hi, sub_self])
  let n : (S ⊗[A] S)ˣ := Units.map (Algebra.norm (S ⊗[A] S)) ζ
  have hn : n ^ N = 1 := by rw [← map_pow, hζ, map_one]
  let U {E : Type u} [CommRing E] [Algebra k E] (p : S ⊗[A] S →ₐ[k] E) : (E ⊗[k] R)ˣ :=
    Units.map (T p : _ →* E ⊗[k] R) ζ
  have hp {E : Type u} [CommRing E] [Algebra k E] (p : S ⊗[A] S →ₐ[k] E) :
      J.map 0 p (J.ε _ (.ofMul n)) = J.ε E (.ofMul (Units.map (Algebra.norm E) (U p))) := by
    rw [J.map_ε]
    exact congr_arg (fun u => J.ε E (.ofMul u))
      (Units.ext (norm_map_id p (ζ : (S ⊗[A] S) ⊗[k] R)).symm)
  have hp' {E : Type u} [CommRing E] [Algebra k E] (p : S ⊗[A] S →ₐ[k] E) :
      J.ε (E ⊗[k] R) (.ofMul (U p)) =
        J.map 0 (T (p.comp i₁)) y - J.map 0 (T (p.comp i₂)) y := by
    rw [← hT, ← hT, J.map_comp, J.map_comp, ← map_sub, ← hζy, J.map_ε]
  let p₁₂ : S ⊗[A] S →ₐ[k] (S ⊗[A] S) ⊗[A] S := includeLeft
  let p₁₃ : S ⊗[A] S →ₐ[k] (S ⊗[A] S) ⊗[A] S := (Algebra.TensorProduct.map
    (includeLeft : S →ₐ[A] S ⊗[A] S) (AlgHom.id A S)).restrictScalars k
  let p₂₃ : S ⊗[A] S →ₐ[k] (S ⊗[A] S) ⊗[A] S := (Algebra.TensorProduct.map
    (includeRight : S →ₐ[A] S ⊗[A] S) (AlgHom.id A S)).restrictScalars k
  obtain ⟨y', hNy', hy'⟩ := exists_torsion_map_sub_map_eq J hN0 (A := A) (S := S)
    (x := J.ε (S ⊗[A] S) (.ofMul n)) (by rw [← map_nsmul, ← ofMul_pow, hn, ofMul_one, map_zero]) (by
      have h : U p₁₃ = U p₁₂ * U p₂₃ := by
        refine congr_arg Additive.toMul (J.ε_injective _ ?_ :
          Additive.ofMul (U p₁₃) = .ofMul (U p₁₂ * U p₂₃))
        rw [ofMul_mul, map_add, hp', hp', hp']
        have h1 : p₁₃.comp i₁ = p₁₂.comp i₁ := by ext; simp [p₁₃, p₁₂, i₁]
        have h2 : p₁₃.comp i₂ = p₂₃.comp i₂ := by ext; simp [p₁₃, p₂₃, i₂]
        have h3 : p₁₂.comp i₂ = p₂₃.comp i₁ := by ext; simp [p₁₂, p₂₃, i₁, i₂]
        rw [h1, h2, h3, sub_add_sub_cancel]
      refine (hp p₁₃).trans (Eq.trans ?_ (congr_arg₂ (· + ·) (hp p₁₂) (hp p₂₃)).symm)
      rw [h, map_mul, ofMul_mul, map_add])
  refine ⟨y', hNy', fun E _ _ f g hfg => ?_⟩
  let : Algebra A E := (f.comp (IsScalarTower.toAlgHom k A S)).toRingHom.toAlgebra
  have : IsScalarTower k A E := .of_algebraMap_eq fun c => by
    exact ((f.comp (IsScalarTower.toAlgHom k A S)).commutes c).symm
  let q : S ⊗[A] S →ₐ[k] E := (Algebra.TensorProduct.lift (⟨f.toRingHom, fun _ => rfl⟩ : S →ₐ[A] E)
    ⟨g.toRingHom, fun a => (DFunLike.congr_fun hfg a).symm⟩ fun _ _ => .all _ _).restrictScalars k
  have hq₁ : q.comp i₁ = f := AlgHom.ext fun s => by simp [q, i₁]
  have hq₂ : q.comp i₂ = g := AlgHom.ext fun s => by simp [q, i₂]
  refine ⟨U q, by rw [← map_pow, hζ, map_one], by rw [hp', hq₁, hq₂], ?_⟩
  rw [← hp, ← hy', map_sub, ← J.map_comp, ← J.map_comp]
  exact congr_arg₂ (fun p p' => J.map 0 p y' - J.map 0 p' y') hq₁ hq₂

/-- **Push-forward of torsion classes of degree one** along a finite free algebra, by the norm of
roots of unity. The push-forward commutes with extensions of scalars, and it is the restriction to a
point if norms of roots of unity are the values at this point. -/
theorem exists_norm_class (hN0 : N ≠ 0) {A : Type u} [CommRing A] [Algebra k A]
    (hN : IsUnit (N : A)) {x : J.obj 1 (A ⊗[k] R)} (hNx : N • x = 0) (hx : J.d 1 _ x = 0) :
    ∃ x' : J.obj 1 A, N • x' = 0 ∧ J.d 1 A x' = 0 ∧
      ∀ (D : Type u) [CommRing D] [Algebra k D] (f : A →ₐ[k] D) (z : R →ₐ[k] D),
        (∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra D E] [IsScalarTower k D E]
          (ζ : E ⊗[k] R), ζ ^ N = 1 → Algebra.norm E ζ = Algebra.TensorProduct.lift (AlgHom.id E E)
            ((IsScalarTower.toAlgHom k D E).comp z) (fun _ _ => .all _ _) ζ) →
        J.IsTorsionBoundary N 1 (J.map 1 f x' -
          J.map 1 (Algebra.TensorProduct.lift f z fun _ _ => .all _ _) x) := by
  obtain ⟨S, _, _, _, _, _, _, y, hNy, hy⟩ := exists_cover_finite J hN0 hN hNx hx
  obtain ⟨y', hNy', H'⟩ := exists_norm_cochain J hN0 (A := A) (S := S) hNy hy
  obtain ⟨x', hx'⟩ := J.exists_map_eq 1 (R := A) (x := J.d 0 S y') (by
    obtain ⟨ζ, -, -, hζ⟩ := H' (S ⊗[A] S) includeLeft
      ((includeRight : S →ₐ[A] S ⊗[A] S).restrictScalars k)
      (AlgHom.ext fun a => Algebra.TensorProduct.tmul_one_eq_one_tmul a)
    have h := congr_arg (J.d 0 _) hζ
    rwa [(J.d_eq_zero_iff _).2 ⟨_, rfl⟩, map_sub, J.d_map, J.d_map, eq_comm, sub_eq_zero] at h)
  refine ⟨x', J.map_algebraMap_injective 1 (R := A) (S := S) ?_,
    J.map_algebraMap_injective 2 (R := A) (S := S) ?_, fun D _ _ f z H => ?_⟩
  · rw [map_nsmul, hx', ← map_nsmul, hNy', map_zero, map_zero]
  · rw [← J.d_map, hx', J.d_d, map_zero]
  let : Algebra A D := f.toRingHom.toAlgebra
  have : IsScalarTower k A D := .of_algebraMap_eq fun c => (f.commutes c).symm
  let fS : S →ₐ[k] D ⊗[A] S := (includeRight : S →ₐ[A] D ⊗[A] S).restrictScalars k
  let gS : S ⊗[k] R →ₐ[k] D ⊗[A] S := Algebra.TensorProduct.lift fS
    ((IsScalarTower.toAlgHom k D (D ⊗[A] S)).comp z) fun _ _ => .all _ _
  have hfS : fS.comp (IsScalarTower.toAlgHom k A S) =
      (IsScalarTower.toAlgHom k D (D ⊗[A] S)).comp f :=
    AlgHom.ext fun a => (Algebra.TensorProduct.tmul_one_eq_one_tmul a).symm
  obtain ⟨v, hv⟩ := J.exists_map_eq 0 (R := D) (x := J.map 0 fS y' - J.map 0 gS y) (by
    let E := (D ⊗[A] S) ⊗[D] (D ⊗[A] S)
    let j₁ : D ⊗[A] S →ₐ[k] E := includeLeft
    let j₂ : D ⊗[A] S →ₐ[k] E := (includeRight : D ⊗[A] S →ₐ[D] E).restrictScalars k
    let G : E ⊗[k] R →ₐ[k] E := (Algebra.TensorProduct.lift (AlgHom.id E E)
      ((IsScalarTower.toAlgHom k D E).comp z) fun _ _ => .all _ _).restrictScalars k
    have hj : j₁.comp (IsScalarTower.toAlgHom k D _) = j₂.comp (IsScalarTower.toAlgHom k D _) :=
      AlgHom.ext fun a => Algebra.TensorProduct.tmul_one_eq_one_tmul a
    obtain ⟨ζ, hζ, hζ₁, hζ₂⟩ := H' E (j₁.comp fS) (j₂.comp fS) (by
      rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hfS, ← AlgHom.comp_assoc, hj, AlgHom.comp_assoc])
    have hG : J.map 0 G (J.ε _ (.ofMul ζ)) = J.ε E (.ofMul (Units.map (Algebra.norm E) ζ)) := by
      rw [J.map_ε]
      exact congr_arg (fun u => J.ε E (.ofMul u)) (Units.ext (H E ζ congr($hζ)).symm)
    have hG₁ : G.comp (Algebra.TensorProduct.map (j₁.comp fS) (AlgHom.id k R)) = j₁.comp gS :=
      Algebra.TensorProduct.ext' fun s r => (map_mul j₁ (fS s) (algebraMap D _ (z r))).symm
    have hG₂ : G.comp (Algebra.TensorProduct.map (j₂.comp fS) (AlgHom.id k R)) = j₂.comp gS :=
      Algebra.TensorProduct.ext' fun s r => Eq.symm <|
        (map_mul j₂ (fS s) (algebraMap D _ (z r))).trans
          congr(j₂ (fS s) * $((AlgHom.congr_fun hj (z r)).symm))
    rw [hζ₁, hζ₂, map_sub, ← J.map_comp, ← J.map_comp, hG₁, hG₂, J.map_comp, J.map_comp, J.map_comp,
      J.map_comp] at hG
    change J.map 0 j₁ _ = J.map 0 j₂ _
    rw [map_sub, map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact hG.symm)
  refine ⟨v, J.map_algebraMap_injective 0 (R := D) (S := D ⊗[A] S) ?_,
    J.map_algebraMap_injective 1 (R := D) (S := D ⊗[A] S) ?_⟩
  · rw [map_nsmul, hv, smul_sub, ← map_nsmul, ← map_nsmul, hNy', hNy, map_zero, map_zero, map_zero,
      sub_zero]
  · rw [← J.d_map, hv, map_sub, J.d_map, J.d_map, hy, ← hx', map_sub, ← J.map_comp, ← J.map_comp,
      ← J.map_comp, ← J.map_comp, hfS]
    congr 3
    exact Algebra.TensorProduct.ext' fun a r =>
      congr($(AlgHom.congr_fun hfS a) * algebraMap D (D ⊗[A] S) (z r)).trans
        (map_mul (algebraMap D (D ⊗[A] S)) (f a) (z r)).symm

end ComparisonTheorems.GeometricCanonicalBasis
