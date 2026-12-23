import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.AffineSpace
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedCover
import Canon.Lemmas.StatementNotions.EtaleCohomology.LineInvariance
import Canon.Lemmas.StatementNotions.EtaleCohomology.LocalEquiv
import Canon.Lemmas.StatementNotions.EtaleCohomology.RestrictScalars

/-!
# Products with strictly local schemes

Over an algebraically closed field, the product of a smooth scheme `P` with a strictly local scheme
has the cohomology of roots of unity of `P`. So the fibre of the product of `P` with a scheme over a
strictly local scheme has the same cohomology as the part over a nonempty closed subscheme. In terms
of cocycles, this holds over an étale neighbourhood of every point of a closed subscheme.

## Main results

* `EtaleCohomology.UnitsResolution.isTorsionEquiv_includeLeft_of_hasEtaleSections`: products with
  strictly local schemes.
* `EtaleCohomology.UnitsResolution.isTorsionEquiv_includeLeft_tensorProduct`: closed subschemes.
* `EtaleCohomology.UnitsResolution.exists_etale_map_eq_zero` and
  `EtaleCohomology.UnitsResolution.exists_etale_map_d_eq`: étale neighbourhoods.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct ComparisonTheorems.GeometricCanonicalBasis
open Algebra.TensorProduct (includeLeft includeRight)

noncomputable section

namespace StatementNotions.EtaleCohomology.UnitsResolution

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}
  (hN : (N : k) ≠ 0)

include hN

/-- The product of a smooth scheme with a strictly local one has the cohomology of the smooth
scheme. -/
theorem isTorsionEquiv_includeLeft_of_hasEtaleSections (P C : Type u) [CommRing P] [Algebra k P]
    [Algebra.Smooth k P] [CommRing C] [Algebra k C] [IsLocalRing C] [HasEtaleSections C] :
    J.IsTorsionEquiv N (includeLeft : P →ₐ[k] P ⊗[k] C) := by
  refine FlasqueComplex.isTorsionEquiv_of_isStrictLocalization (A := P) (A' := P ⊗[k] C)
    fun E S _ _ _ _ _ _ _ _ _ hS _ _ _ ↦ ?_
  have := hS.isLocalRing
  have := hS.hasEtaleSections
  have := weaklyEtale_of_ind_etaleAlgebras hS.ind_etaleAlgebras
  let : Algebra k E := ((algebraMap P E).comp (algebraMap k P)).toAlgebra
  have : IsScalarTower k P E := .of_algebraMap_eq' rfl
  have : IsScalarTower k E S := .to₁₃₄ k P E S
  have : Algebra.Smooth k E := .comp k P E
  let e : C ⊗[k] S ≃ₐ[k] S ⊗[P] (P ⊗[k] C) := (Algebra.TensorProduct.comm k C S).trans
    ((Algebra.TensorProduct.cancelBaseChange k P S S C).symm.restrictScalars k)
  have h₁ := (FlasqueComplex.isTorsionEquiv_algEquiv e).comp
    ((isTorsionEquiv_includeLeft_of_isLocalHom J hN (A := k) C E S).comp
      (J.isTorsionEquiv_ofId_of_isLocalRing hN C))
  refine .of_comp_right (J.isTorsionEquiv_ofId_of_isLocalRing hN S) ?_
  convert h₁ using 1
  exact Subsingleton.elim _ _

/-- The product of a smooth scheme with a strictly local one has the same cohomology as the product
with a strictly local scheme over it. -/
theorem isTorsionEquiv_map_of_hasEtaleSections (P : Type u) [CommRing P] [Algebra k P]
    [Algebra.Smooth k P] {C C' : Type u} [CommRing C] [Algebra k C] [IsLocalRing C]
    [HasEtaleSections C] [CommRing C'] [Algebra k C'] [IsLocalRing C'] [HasEtaleSections C']
    (f : C →ₐ[k] C') : J.IsTorsionEquiv N (Algebra.TensorProduct.map (.id k P) f) := by
  refine .of_comp_right (J.isTorsionEquiv_includeLeft_of_hasEtaleSections hN P C) ?_
  convert J.isTorsionEquiv_includeLeft_of_hasEtaleSections hN P C' using 1
  exact AlgHom.ext fun p ↦ by simp

/-- Let `B` be the product of a smooth algebra with `R`. The fibres of `B` over strictly local
`R`-algebras have the same cohomology. -/
theorem isTorsionEquiv_map_tensorProduct {P R B C C' : Type u} [CommRing P] [Algebra k P]
    [Algebra.Smooth k P] [CommRing R] [Algebra k R] [CommRing B] [Algebra R B]
    (e : R ⊗[k] P ≃ₐ[R] B) [CommRing C] [Algebra k C] [Algebra R C] [IsScalarTower k R C]
    [IsLocalRing C] [HasEtaleSections C] [CommRing C'] [Algebra k C'] [Algebra R C']
    [IsScalarTower k R C'] [IsLocalRing C'] [HasEtaleSections C'] (f : C →ₐ[R] C') :
    J.IsTorsionEquiv N ((Algebra.TensorProduct.map f (.id R B)).restrictScalars k) := by
  let θ (X : Type u) [CommRing X] [Algebra k X] [Algebra R X] [IsScalarTower k R X] :
      X ⊗[R] B ≃ₐ[k] P ⊗[k] X :=
    ((Algebra.TensorProduct.congr (S := R) (.refl : X ≃ₐ[R] X) e.symm).restrictScalars k).trans
      (((Algebra.TensorProduct.cancelBaseChange k R X X P).restrictScalars k).trans
        (Algebra.TensorProduct.comm k X P))
  have hθ (X : Type u) [CommRing X] [Algebra k X] [Algebra R X] [IsScalarTower k R X] (x : X)
      (r : R) (p : P) : θ X (x ⊗ₜ e (r ⊗ₜ p)) = p ⊗ₜ (r • x) := by simp [θ]
  refine .of_algEquiv (J.isTorsionEquiv_map_of_hasEtaleSections hN P (f.restrictScalars k))
    (θ C).symm (θ C').symm (AlgHom.ext fun x ↦ (θ C').eq_symm_apply.2 ?_)
  obtain ⟨x, rfl⟩ := (θ C).surjective x
  change θ C' (Algebra.TensorProduct.map f (.id R B) ((θ C).symm (θ C x))) =
    Algebra.TensorProduct.map (.id k P) (f.restrictScalars k) (θ C x)
  rw [AlgEquiv.symm_apply_apply]
  induction x with
  | zero => simp
  | add x y hx hy => simpa using congr($hx + $hy)
  | tmul x b =>
    obtain ⟨b, rfl⟩ := e.surjective b
    induction b with
    | zero => simp
    | add b c hb hc => simpa [TensorProduct.tmul_add] using congr($hb + $hc)
    | tmul r p => simp [hθ]

/-- Let `B` be the product of a smooth algebra with `R`. A nonempty closed subscheme of a strictly
local `R`-scheme does not change the cohomology of the fibre of `B`. -/
theorem isTorsionEquiv_includeLeft_tensorProduct {P R A B C : Type u} [CommRing P] [Algebra k P]
    [Algebra.Smooth k P] [CommRing R] [Algebra k R] [CommRing B] [Algebra R B]
    (e : R ⊗[k] P ≃ₐ[R] B) [CommRing C] [Algebra k C] [Algebra R C] [IsScalarTower k R C]
    [IsLocalRing C] [HasEtaleSections C] [CommRing A] [Algebra R A]
    (hA : Function.Surjective (algebraMap R A)) [Nontrivial (C ⊗[R] A)] :
    J.IsTorsionEquiv N (includeLeft : C ⊗[R] B →ₐ[k] (C ⊗[R] B) ⊗[R] A) := by
  have hs : Function.Surjective (includeLeft : C →ₐ[R] C ⊗[R] A) :=
    Algebra.TensorProduct.includeLeft_surjective R C hA
  have : IsLocalRing (C ⊗[R] A) := .of_surjective' (includeLeft : C →ₐ[R] C ⊗[R] A).toRingHom hs
  have : HasEtaleSections (C ⊗[R] A) :=
    hasEtaleSections_of_surjective _ (f := (includeLeft : C →ₐ[R] C ⊗[R] A).toRingHom) hs
  let ρ : (C ⊗[R] A) ⊗[R] B ≃ₐ[R] (C ⊗[R] B) ⊗[R] A :=
    (Algebra.TensorProduct.assoc R R R C A B).trans ((Algebra.TensorProduct.congr .refl
      (Algebra.TensorProduct.comm R A B)).trans (Algebra.TensorProduct.assoc R R R C B A).symm)
  have h₁ := (J.isTorsionEquiv_map_tensorProduct hN e (includeLeft : C →ₐ[R] C ⊗[R] A))
  refine .of_algEquiv h₁ .refl (ρ.restrictScalars k) (AlgHom.ext fun x ↦ ?_)
  induction x with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy => exact (map_add _ _ _).trans (congr($hx + $hy).trans (map_add _ _ _).symm)
  | tmul c b => rfl

end StatementNotions.EtaleCohomology.UnitsResolution

namespace StatementNotions.EtaleCohomology.FlasqueComplex

open FunctorComplex

variable {R : Type u} [CommRing R] {J : FlasqueComplex.{u, v} R} {N : ℕ} {B A C : Type u}
  [CommRing B] [Algebra R B] [CommRing A] [Algebra R A] [CommRing C] [Algebra R C]
  (hC : IsStrictLocalization R C) {p : PrimeSpectrum R}
  (hp : ∀ r, IsUnit (algebraMap R C r) ↔ r ∉ p.asIdeal)
  (h : J.IsTorsionEquiv N (includeLeft : C ⊗[R] B →ₐ[R] (C ⊗[R] B) ⊗[R] A))

include hC hp h

/-- Let `A` be a quotient of `R` that does not change the cohomology of the fibre of `B` over a
strict localisation. Then a cocycle of `B` that becomes a coboundary over `A` is one over an étale
neighbourhood. -/
theorem exists_etale_isEquivAt {n : ℤ} {x : (J.torsionComplex N).obj (n + 1 + 1) (.of R B)}
    {y : (J.torsionComplex N).obj (n + 1) (.of R (B ⊗[R] A))}
    (hx : (J.torsionComplex N).d _ _ x = 0)
    (hxy : (J.torsionComplex N).map _ (CommAlgCat.ofHom includeLeft) x =
      (J.torsionComplex N).d _ _ y) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Etale R E),
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R E)) ∧
        ∃ (w : (J.torsionComplex N).obj (n + 1) (.of R (E ⊗[R] B)))
          (v : (J.torsionComplex N).obj n (.of R ((E ⊗[R] B) ⊗[R] A))),
          (J.torsionComplex N).d _ _ w =
            (J.torsionComplex N).map _ (CommAlgCat.ofHom includeRight) x ∧
          (J.torsionComplex N).map _ (CommAlgCat.ofHom includeLeft) w -
            (J.torsionComplex N).d _ _ v = (J.torsionComplex N).map _ (CommAlgCat.ofHom
              (Algebra.TensorProduct.map includeRight (.id R A))) y := by
  let S := tensorRight (CommAlgCat.of R B)
  let D := (J.torsionComplex N).cone (Functor.whiskerLeft S (toTensorRight (.of R A)))
  have hD (n : ℤ) : IsFlasque (D.X n) :=
    ((J.isFlasque_torsionComplex N (n + 1)).tensorRight _).prod
      (((J.isFlasque_torsionComplex N n).tensorRight _).tensorRight _)
  have := (hD n).preservesFilteredColimits
  have := (hD (n + 1)).preservesFilteredColimits
  have hDC : D.IsExactAt n (.of R C) := (isExactAt_cone_iff _).2 (isTorsionEquiv_iff.1 h n)
  let i (E : Type u) [CommRing E] [Algebra R E] : B →ₐ[R] E ⊗[R] B := includeRight
  let G := J.torsionComplex N
  let z : D.obj (n + 1) (.of R R) := (G.map _ (CommAlgCat.ofHom (i R)) x,
    G.map _ (CommAlgCat.ofHom (Algebra.TensorProduct.map (i R) (.id R A))) y)
  have hz : D.d (n + 1) _ z = 0 := by
    refine Prod.ext ((G.d_map _ _ _).trans ((congrArg _ hx).trans (map_zero _))) (sub_eq_zero.2 ?_)
    refine Eq.trans ?_ (G.d_map _ _ _).symm
    refine Eq.trans ?_ (congrArg _ hxy)
    refine (G.map_comp _ _ _ _).symm.trans (Eq.trans ?_ (G.map_comp _ _ _ _))
    exact congrArg (G.map _ · x) (CommAlgCat.hom_ext (AlgHom.ext fun b ↦ rfl))
  obtain ⟨E, _, j, j', t, _, hE, ⟨w, v⟩, hy⟩ := hC.exists_etale_app_eq (D.differential n) (x := z)
    hp (hDC (D.map _ _ z) (by rw [FunctorComplex.d_map, hz, map_zero]))
  obtain rfl : j = j' := Algebra.algebra_ext _ _
    (@IsScalarTower.algebraMap_apply R R E _ _ _ _ j' j t)
  refine ⟨E, inferInstance, inferInstance, inferInstance, hE, w, v, (congrArg Prod.fst hy).trans ?_,
    (congrArg Prod.snd hy).trans ?_⟩
  · refine (G.map_comp _ _ _ _).symm.trans (congrArg (G.map _ · x) ?_)
    exact CommAlgCat.hom_ext (AlgHom.ext fun b ↦ congrArg (· ⊗ₜ b) (map_one (algebraMap R E)))
  · refine (G.map_comp _ _ _ _).symm.trans (congrArg (G.map _ · y) ?_)
    exact CommAlgCat.hom_ext (Algebra.TensorProduct.ext
      (AlgHom.ext fun b ↦ congrArg (fun c ↦ (c ⊗ₜ b) ⊗ₜ 1) (map_one (algebraMap R E)))
      (AlgHom.ext fun a ↦ congrArg (fun c ↦ (c ⊗ₜ 1) ⊗ₜ a) (map_one (algebraMap R E))))

/-- The case of degree zero. -/
theorem exists_etale_eq_zero {x : J.obj 0 B} (hNx : N • x = 0) (hx : J.d 0 B x = 0)
    (hxA : J.map 0 (includeLeft : B →ₐ[R] B ⊗[R] A) x = 0) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Etale R E),
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R E)) ∧
        J.map 0 (includeRight : B →ₐ[R] E ⊗[R] B) x = 0 := by
  obtain ⟨E, _, _, _, hE, w, v, hw, -⟩ := exists_etale_isEquivAt hC hp h (n := .negSucc 1)
    (x := ⟨x, hNx⟩) (y := 0) (Subtype.ext hx) (Subtype.ext hxA)
  exact ⟨E, _, _, inferInstance, hE, (congrArg Subtype.val hw).symm⟩

/-- The case of positive degrees. -/
theorem exists_etale_d_eq {n : ℕ} {x : J.obj (n + 1) B} {y : J.obj n (B ⊗[R] A)} (hNx : N • x = 0)
    (hx : J.d _ B x = 0) (hNy : N • y = 0)
    (hxy : J.map _ (includeLeft : B →ₐ[R] B ⊗[R] A) x = J.d _ _ y) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Etale R E),
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R E)) ∧ ∃ w : J.obj n (E ⊗[R] B),
        N • w = 0 ∧ J.d _ _ w = J.map _ includeRight x ∧ J.IsTorsionBoundary N n
          (J.map n (includeLeft : _ →ₐ[R] (E ⊗[R] B) ⊗[R] A) w -
            J.map n (Algebra.TensorProduct.map includeRight (.id R A)) y) := by
  cases n with
  | zero =>
    obtain ⟨E, _, _, _, hE, w, v, hw, hv⟩ := exists_etale_isEquivAt hC hp h (n := .negSucc 0)
      (x := ⟨x, hNx⟩) (y := ⟨y, hNy⟩) (Subtype.ext hx) (Subtype.ext hxy)
    exact ⟨E, _, _, inferInstance, hE, w.1, w.2, congrArg Subtype.val hw,
      sub_eq_zero.2 ((sub_zero _).symm.trans (congrArg Subtype.val hv))⟩
  | succ n =>
    obtain ⟨E, _, _, _, hE, w, v, hw, hv⟩ := exists_etale_isEquivAt hC hp h (n := .ofNat n)
      (x := ⟨x, hNx⟩) (y := ⟨y, hNy⟩) (Subtype.ext hx) (Subtype.ext hxy)
    exact ⟨E, _, _, inferInstance, hE, w.1, w.2, congrArg Subtype.val hw, v.1, v.2,
      (sub_sub_cancel _ _).symm.trans (congrArg (_ - ·) (congrArg Subtype.val hv))⟩

end StatementNotions.EtaleCohomology.FlasqueComplex

namespace StatementNotions.EtaleCohomology.UnitsResolution

variable {k F : Type u} [Field k] [Field F] [IsAlgClosed F] [Algebra k F]
  (J : UnitsResolution.{u, v} k) {N : ℕ} (hN : (N : F) ≠ 0) {P R A B : Type u} [CommRing P]
  [Algebra F P] [Algebra.Smooth F P] [CommRing R] [Algebra F R] [Algebra k R] [IsScalarTower k F R]
  [CommRing B] [Algebra R B] [Algebra k B] [IsScalarTower k R B] (e : R ⊗[F] P ≃ₐ[R] B) [CommRing A]
  [Algebra R A] (hA : Function.Surjective (algebraMap R A)) {p : PrimeSpectrum R}
  (hp : ∀ a, algebraMap R A a = 0 → a ∈ p.asIdeal)

include hN e hA hp

omit [Algebra k B] [IsScalarTower k R B] in
/-- Let `B` be the product of a smooth algebra with `R`. At a point of the closed subscheme of `A`,
the fibre of `B` over a strict localisation has the same cohomology as its part over `A`. -/
theorem exists_isTorsionEquiv : ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C),
    IsStrictLocalization R C ∧ (∀ r, IsUnit (algebraMap R C r) ↔ r ∉ p.asIdeal) ∧
      (J.toFlasqueComplex.restrictScalars R).IsTorsionEquiv N
        (includeLeft : C ⊗[R] B →ₐ[R] (C ⊗[R] B) ⊗[R] A) := by
  obtain ⟨C, _, _, hC, hpC⟩ := exists_isStrictLocalization p.asIdeal
  refine ⟨C, inferInstance, inferInstance, hC, hpC, ?_⟩
  have := hC.isLocalRing
  have := hC.hasEtaleSections
  let : Algebra F C := ((algebraMap R C).comp (algebraMap F R)).toAlgebra
  have : IsScalarTower F R C := .of_algebraMap_eq' rfl
  let : Algebra k C := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R C := .of_algebraMap_eq' rfl
  have : Nontrivial (C ⊗[R] A) :=
    nontrivial_tensorProduct_of_surjective hA fun a ha h ↦ (hpC a).1 h (hp a ha)
  have : IsScalarTower k F C := .to₁₂₄ k F R C
  have h := (FlasqueComplex.isTorsionEquiv_restrictScalars_iff (k := k) (R := F)
    (J := J.toFlasqueComplex)).1 ((J.restrictScalars F).isTorsionEquiv_includeLeft_tensorProduct hN
      e (C := C) hA)
  exact FlasqueComplex.isTorsionEquiv_restrictScalars_iff.2 h

/-- Let `B` be the product of a smooth algebra with `R`. A cocycle of degree zero that vanishes over
a closed subscheme vanishes over an étale neighbourhood of each of its points. -/
theorem exists_etale_map_eq_zero {x : J.obj 0 B} (hNx : N • x = 0) (hx : J.d 0 B x = 0)
    (hxA : J.map 0 (includeLeft : B →ₐ[k] B ⊗[R] A) x = 0) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Etale R E),
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R E)) ∧
        ∀ (X : Type u) [CommRing X] [Algebra k X] [Algebra R X] [IsScalarTower k R X]
          (_ : E →ₐ[R] X) (β : B →ₐ[R] X), J.map 0 (β.restrictScalars k) x = 0 := by
  obtain ⟨C, _, _, hC, hpC, h⟩ := J.exists_isTorsionEquiv hN e hA hp
  let J' := J.toFlasqueComplex.restrictScalars R
  let ε (X : Type u) [CommRing X] [Algebra k X] [Algebra R X] [IsScalarTower k R X] (n : ℕ) :
      J'.obj n X ≃+ J.obj n X := J.restrictScalarsEquiv R X n
  obtain ⟨x, rfl⟩ := (ε B 0).surjective x
  obtain ⟨E, _, _, _, hE, h₁⟩ := FlasqueComplex.exists_etale_eq_zero hC hpC h (x := x)
    ((ε B 0).injective (by rw [map_nsmul, hNx, map_zero]))
    ((ε B 1).injective ((FlasqueComplex.restrictScalarsEquiv_d x).trans (hx.trans
      (map_zero (ε B 1)).symm)))
    ((ε _ 0).injective ((FlasqueComplex.restrictScalarsEquiv_map _ x).trans (hxA.trans
      (map_zero (ε _ 0)).symm)))
  refine ⟨E, _, _, inferInstance, hE, fun X _ _ _ _ μ β ↦ ?_⟩
  have h₂ : J'.map 0 β x = 0 := by
    rw [show β = (Algebra.TensorProduct.productMap μ β).comp includeRight by ext; simp, J'.map_comp,
      h₁, map_zero]
  exact (FlasqueComplex.restrictScalarsEquiv_map β x).symm.trans
    ((congrArg _ h₂).trans (map_zero (ε X 0)))

/-- Let `B` be the product of a smooth algebra with `R`. A cocycle that becomes a coboundary over a
closed subscheme is a coboundary over an étale neighbourhood of each of its points. -/
theorem exists_etale_map_d_eq {n : ℕ} {x : J.obj (n + 1) B} {y : J.obj n (B ⊗[R] A)}
    (hNx : N • x = 0) (hx : J.d _ B x = 0) (hNy : N • y = 0)
    (hxy : J.map _ (includeLeft : B →ₐ[k] B ⊗[R] A) x = J.d _ _ y) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Etale R E),
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R E)) ∧
        ∀ (X Y : Type u) [CommRing X] [Algebra k X] [Algebra R X] [IsScalarTower k R X] [CommRing Y]
          [Algebra k Y] [Algebra R Y] [IsScalarTower k R Y] (_ : E →ₐ[R] X) (β : B →ₐ[R] X)
          (γ : X →ₐ[R] Y) (α : A →ₐ[R] Y), ∃ w : J.obj n X, N • w = 0 ∧
            J.d n X w = J.map _ (β.restrictScalars k) x ∧ J.IsTorsionBoundary N n
              (J.map n (γ.restrictScalars k) w - J.map n
                ((Algebra.TensorProduct.productMap (γ.comp β) α).restrictScalars k) y) := by
  obtain ⟨C, _, _, hC, hpC, h⟩ := J.exists_isTorsionEquiv hN e hA hp
  let J' := J.toFlasqueComplex.restrictScalars R
  let ε (X : Type u) [CommRing X] [Algebra k X] [Algebra R X] [IsScalarTower k R X] (n : ℕ) :
      J'.obj n X ≃+ J.obj n X := J.restrictScalarsEquiv R X n
  obtain ⟨x, rfl⟩ := (ε B _).surjective x
  obtain ⟨y, rfl⟩ := (ε _ _).surjective y
  obtain ⟨E, _, _, _, hE, w, hNw, hw, hv⟩ := FlasqueComplex.exists_etale_d_eq hC hpC h (x := x)
    (y := y) ((ε B _).injective (by rw [map_nsmul, hNx, map_zero]))
    ((ε B _).injective ((FlasqueComplex.restrictScalarsEquiv_d x).trans (hx.trans
      (map_zero (ε B _)).symm)))
    ((ε _ _).injective (by rw [map_nsmul, hNy, map_zero]))
    ((ε _ _).injective ((FlasqueComplex.restrictScalarsEquiv_map _ x).trans (hxy.trans
      (FlasqueComplex.restrictScalarsEquiv_d y).symm)))
  refine ⟨E, _, _, inferInstance, hE, fun X Y _ _ _ _ _ _ _ _ μ β γ α ↦ ?_⟩
  let π := Algebra.TensorProduct.productMap μ β
  have hπ : π.comp includeRight = β := by ext; simp [π]
  refine ⟨ε X n (J'.map n π w), ?_, ?_, ?_⟩
  · rw [← map_nsmul, ← map_nsmul, hNw, map_zero, map_zero]
  · refine (FlasqueComplex.restrictScalarsEquiv_d _).symm.trans (Eq.trans (congrArg _ ?_)
      (FlasqueComplex.restrictScalarsEquiv_map β x))
    rw [J'.d_map, hw, ← J'.map_comp, hπ]
  · let ρ := Algebra.TensorProduct.productMap (γ.comp π) α
    have h₁ : ρ.comp includeLeft = γ.comp π := by ext <;> simp [ρ]
    have h₂ : ρ.comp (Algebra.TensorProduct.map includeRight (.id R A)) =
        Algebra.TensorProduct.productMap (γ.comp β) α := by
      rw [← hπ]
      ext <;> simp [ρ]
    convert (hv.map ρ).restrictScalarsEquiv using 1
    rw [map_sub, ← J'.map_comp, ← J'.map_comp, h₁, h₂, map_sub, J'.map_comp]
    exact congrArg₂ _ (FlasqueComplex.restrictScalarsEquiv_map γ _).symm
      (FlasqueComplex.restrictScalarsEquiv_map _ _).symm

end StatementNotions.EtaleCohomology.UnitsResolution
