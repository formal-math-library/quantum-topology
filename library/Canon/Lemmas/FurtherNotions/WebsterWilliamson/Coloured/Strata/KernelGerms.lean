import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.KernelRing
import Canon.Lemmas.StatementNotions.EtaleCohomology.RestrictScalars

/-!
# Germs of the cohomology of varieties of projectors

Let the images of projectors lie in the kernels of square matrices over a variety. Near a closed
point, the cohomology of roots of unity of the variety of these projectors has a basis of global
classes, if the cohomology of the projectors in the kernels at the point has one.

## Main definitions

* `StatementNotions.EtaleCohomology.FlasqueComplex.IsTorsionBasis J N n c T`: the cocycles `c i` for
  `i` in `T` are a basis of the cohomology of the elements killed by `N`.

## Main results

* `WebsterWilliamson.BlockProjector.isTorsionBasis_kernelUniversal`: the classes over a strictly
  local ring.
* `WebsterWilliamson.BlockProjector.isTorsionBasis_germ`: the classes near a closed point.
-/

open Matrix MvPolynomial StatementNotions StatementNotions.EtaleCohomology

noncomputable section

namespace StatementNotions.EtaleCohomology.FlasqueComplex

universe u v

variable {k : Type u} [CommRing k] {J : FlasqueComplex.{u, v} k} {N n : ℕ} {R S : Type u}
  [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] {Λ : Type*} {c c' : Λ → J.obj n R}
  {T : Finset Λ}

theorem IsTorsionBoundary.sum_zsmul (h : ∀ i ∈ T, J.IsTorsionBoundary N n (c i)) (a : Λ → ℤ) :
    J.IsTorsionBoundary N n (∑ i ∈ T, a i • c i) := by
  let B : AddSubgroup (J.obj n R) := ⟨⟨⟨{x | J.IsTorsionBoundary N n x}, .add⟩, .zero⟩, .neg⟩
  exact B.sum_mem fun i hi ↦ B.zsmul_mem (h i hi) (a i)

variable (J) in
/-- Cocycles that are a basis of the cohomology of the elements killed by `N`, over `ℤ/N`.  That the
`c i` are cocycles and killed by `N` is no field: it is a hypothesis where it is needed. -/
structure IsTorsionBasis (N n : ℕ) (c : Λ → J.obj n R) (T : Finset Λ) : Prop where
  exists_sub (z : J.obj n R) : N • z = 0 → J.d n R z = 0 →
    ∃ a : Λ → ℤ, J.IsTorsionBoundary N n (z - ∑ i ∈ T, a i • c i)
  dvd (a : Λ → ℤ) : J.IsTorsionBoundary N n (∑ i ∈ T, a i • c i) → ∀ i ∈ T, (N : ℤ) ∣ a i

/-- Cocycles with the same classes are bases at the same time. -/
theorem IsTorsionBasis.of_sub (h : J.IsTorsionBasis N n c T)
    (h' : ∀ i ∈ T, J.IsTorsionBoundary N n (c i - c' i)) : J.IsTorsionBasis N n c' T := by
  have h₁ (a : Λ → ℤ) := IsTorsionBoundary.sum_zsmul h' a
  simp only [smul_sub, Finset.sum_sub_distrib] at h₁
  refine ⟨fun z hz hz' ↦ ?_, fun a ha ↦ h.dvd a (by simpa using ha.add (h₁ a))⟩
  obtain ⟨a, ha⟩ := h.exists_sub z hz hz'
  exact ⟨a, by simpa using ha.add (h₁ a)⟩

/-- Equivalences respect bases. -/
theorem IsTorsionEquiv.isTorsionBasis_iff {f : R →ₐ[k] S} (hf : J.IsTorsionEquiv N f)
    (hc : ∀ i, N • c i = 0) (hc' : ∀ i, J.d n R (c i) = 0) :
    J.IsTorsionBasis N n (fun i ↦ J.map n f (c i)) T ↔ J.IsTorsionBasis N n c T := by
  have h (a : Λ → ℤ) : ∑ i ∈ T, a i • J.map n f (c i) = J.map n f (∑ i ∈ T, a i • c i) := by
    simp only [map_sum, map_zsmul]
  have h₁ (a : Λ → ℤ) : N • ∑ i ∈ T, a i • c i = 0 := by
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [smul_comm, hc, smul_zero]
  have h₂ (a : Λ → ℤ) : J.d n R (∑ i ∈ T, a i • c i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_zsmul, hc', smul_zero]
  refine ⟨fun hT ↦ ⟨fun z hz hz' ↦ ?_, fun a ha ↦ hT.dvd a (h a ▸ ha.map f)⟩, fun hT ↦
    ⟨fun z hz hz' ↦ ?_, fun a ha ↦ hT.dvd a (hf.injective n _ (h₁ a) (h₂ a) (h a ▸ ha))⟩⟩
  · obtain ⟨a, ha⟩ := hT.exists_sub (J.map n f z) (by rw [← map_nsmul, hz, map_zero])
      (by rw [J.d_map, hz', map_zero])
    rw [h, ← map_sub] at ha
    exact ⟨a, hf.injective n _ (by rw [smul_sub, hz, h₁, sub_zero])
      (by rw [map_sub, hz', h₂, sub_zero]) ha⟩
  · obtain ⟨w, hw, hw', hzw⟩ := hf.surjective n z hz hz'
    obtain ⟨a, ha⟩ := hT.exists_sub w hw hw'
    have h₃ := hzw.add (ha.map f)
    rw [map_sub, sub_add_sub_cancel, ← h] at h₃
    exact ⟨a, h₃⟩

end StatementNotions.EtaleCohomology.FlasqueComplex

namespace WebsterWilliamson

/-- The residue field of the strict localisation at a closed point of a variety over an
algebraically closed field. -/
theorem exists_algHom_of_isStrictLocalization {F A C : Type} [Field F] [IsAlgClosed F] [CommRing A]
    [Algebra F A] [Algebra.FiniteType F A] [CommRing C] [Algebra A C] [Algebra F C]
    [IsScalarTower F A C] (hC : IsStrictLocalization A C) {P : Ideal A} [P.IsMaximal]
    (hP : ∀ a, IsUnit (algebraMap A C a) ↔ a ∉ P) :
    ∃ ρ : C →ₐ[F] F, ∀ a ∈ P, ρ (algebraMap A C a) = 0 := by
  have := hC.isLocalRing
  have := ComparisonTheorems.GeometricCanonicalBasis.weaklyEtale_of_ind_etaleAlgebras hC.ind_etaleAlgebras
  let := Ideal.Quotient.field P
  obtain ⟨ε⟩ := QuotientStack.IsPoint.nonempty_algHom F (A ⧸ P)
  let ε' := ε.comp (Ideal.Quotient.mkₐ F P)
  have hε (a) : ε' a = 0 ↔ a ∈ P := (map_eq_zero ε).trans Ideal.Quotient.eq_zero_iff_mem
  let := ε'.toRingHom.toAlgebra
  have : IsScalarTower F A F := .of_algebraMap_eq fun c ↦ (ε'.commutes c).symm
  obtain ⟨q, -⟩ := FurtherNotions.WebsterWilliamson.exists_algHom_of_surjective (A := A) (K := F)
    (B := C) (fun c ↦ ⟨algebraMap F A c, ε'.commutes c⟩) fun a ha ↦
      isUnit_iff_ne_zero.2 ((hε a).not.2 ((hP a).1 ha))
  exact ⟨q.restrictScalars F, fun a ha ↦ (q.commutes a).trans ((hε a).2 ha)⟩

/-- Matrices that differ by the order of the basis are conjugate. -/
theorem exists_submatrix_eq_mul {m : ℕ} {τ : Type*} [Fintype τ] [DecidableEq τ] (e e' : Fin m ≃ τ)
    (A : Type*) [CommRing A] : ∃ U : GL (Fin m) A, ∀ M : Matrix τ τ A,
      M.submatrix e e = U.1 * M.submatrix e' e' * (U⁻¹).1 := by
  refine ⟨⟨(1 : Matrix τ τ A).submatrix e e', (1 : Matrix τ τ A).submatrix e' e, ?_, ?_⟩,
    fun M ↦ ?_⟩
  · rw [submatrix_mul_equiv, one_mul, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, one_mul, submatrix_one_equiv]
  · change _ = (1 : Matrix τ τ A).submatrix e e' * _ * (1 : Matrix τ τ A).submatrix e' e
    rw [submatrix_mul_equiv, submatrix_mul_equiv, one_mul, mul_one]

/-- Every invertible matrix is the block of a block diagonal matrix. -/
theorem blockSubgroup.exists_submatrix_eq {N m : ℕ} {b : Fin N → Fin N} {c : Fin m ↪ Fin N}
    (hc : ∀ i q, b (c i) = b q ↔ q ∈ Set.range c) {A : Type*} [CommRing A] (V : GL (Fin m) A) :
    ∃ g : blockSubgroup b A, g.1.1.submatrix c c = V.1 := by
  classical
  let e : Fin m ⊕ ↥(Set.range c)ᶜ ≃ Fin N :=
    ((Equiv.ofInjective c c.injective).sumCongr (.refl _)).trans (Equiv.Set.sumCompl _)
  let G (V : GL (Fin m) A) : Matrix (Fin N) (Fin N) A :=
    (fromBlocks V.1 0 0 1).submatrix e.symm e.symm
  have hG (V : GL (Fin m) A) : G V * G V⁻¹ = 1 := by
    rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp
  refine ⟨⟨⟨G V, G V⁻¹, hG V, by simpa using hG V⁻¹⟩, fun i j hij ↦ ?_⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    change fromBlocks V.1 0 0 1 (e.symm (e i)) (e.symm (e j)) = 0
    rw [e.symm_apply_apply, e.symm_apply_apply]
    obtain i | i := i <;> obtain j | j := j
    · exact absurd ((hc i _).2 ⟨j, rfl⟩) hij
    · rfl
    · rfl
    · exact one_apply_ne fun h ↦ hij (by rw [h])
  · ext i j
    have h (i) : e.symm (c i) = .inl i := e.symm_apply_eq.2 rfl
    simp [G, h]

namespace BlockProjector

variable {N : ℕ} {E ι : Type} {m : ι → ℕ} {x : ι → E} {col : ∀ t, Fin (m t) ↪ Fin N}
  {b : E → Fin N → Fin N} {I r s : ι → ℕ} {e : ∀ t, Fin (m t) ≃ Fin (r t) ⊕ Fin (s t)}

theorem comp_lift {D : E → Set (Fin N)} {A R R' : Type} [CommRing A] [CommRing R] [CommRing R']
    [Algebra A R] [Algebra A R'] {f : R →ₐ[A] R'} {p : ∀ y, BlockProjector (b y) (D y) R}
    {p' : ∀ y, BlockProjector (b y) (D y) R'} (h : ∀ y, (p y).map f.toRingHom = p' y) :
    f.comp (lift A p) = lift A p' :=
  hom_ext fun y ↦ ((congrArg (map f.toRingHom) (map_lift_universal p y)).trans (h y)).trans
    (map_lift_universal p' y).symm

/-- Changes of the bases make the first columns those on which the square matrices vanish, and act
on the columns by block diagonal matrices. -/
theorem exists_mul_submatrix_eq (hx : Function.Injective x)
    (hcol : ∀ t i q, b (x t) (col t i) = b (x t) q ↔ q ∈ Set.range (col t))
    (e : ∀ t, Fin (m t) ≃ Fin (r t) ⊕ Fin (s t)) {A : Type*} [CommRing A]
    (U V : ∀ t, GL (Fin (m t)) A) :
    ∃ (e' : ∀ t, Fin (m t) ≃ Fin (r t) ⊕ Fin (s t)) (U' : ∀ t, GL (Fin (m t)) A)
      (g : ∀ y, blockSubgroup (b y) A), (∀ t i, (∃ j, e' t i = .inr j) ↔ (i : ℕ) < s t) ∧
        ∀ t (Y : Matrix (Fin (r t) ⊕ Fin (s t)) (Fin (r t) ⊕ Fin (s t)) A),
          (U t).1 * Y.submatrix (e t) (e t) * (V t).1 =
            (U' t).1 * Y.submatrix (e' t) (e' t) * (g (x t)).1.1.submatrix (col t) (col t) := by
  have he (t) : ∃ e' : Fin (m t) ≃ Fin (r t) ⊕ Fin (s t),
      ∀ i, (∃ j, e' i = .inr j) ↔ (i : ℕ) < s t := by
    have h : s t + r t = m t := by simpa [add_comm] using (Fintype.card_congr (e t)).symm
    refine ⟨(finCongr h.symm).trans (finSumFinEquiv.symm.trans (.sumComm _ _)), fun i ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (finCongr h).surjective i
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> simp
  choose e' he using he
  choose W hW using fun t ↦ exists_submatrix_eq_mul (e t) (e' t) A
  have hV (y) : ∃ g : blockSubgroup (b y) A, ∀ t, x t = y →
      g.1.1.submatrix (col t) (col t) = ((W t)⁻¹ * V t).1 := by
    by_cases h : ∃ t, x t = y
    · obtain ⟨t, rfl⟩ := h
      obtain ⟨g, hg⟩ := blockSubgroup.exists_submatrix_eq (hcol t) ((W t)⁻¹ * V t)
      exact ⟨g, fun t' ht' ↦ hx ht' ▸ hg⟩
    · exact ⟨1, fun t ht ↦ absurd ⟨t, ht⟩ h⟩
  choose g hV using hV
  refine ⟨e', fun t ↦ U t * W t, g, he, fun t Y ↦ ?_⟩
  rw [hW, hV _ _ rfl]
  simp only [Units.val_mul, mul_assoc]

variable {k F : Type} [CommRing k] [Field F] [IsAlgClosed F] [Algebra k F]
  (J : UnitsResolution.{0, 0} k) {n : ℕ} (hn : (n : F) ≠ 0)

include hn

/-- Over a strictly local ring, the cohomology of the projectors killed by the square matrices has
the basis of the cohomology of the projectors in the kernels at the point. -/
theorem isTorsionBasis_kernelUniversal [Finite ι] (hx : Function.Injective x)
    (hcol : ∀ t i q, b (x t) (col t i) = b (x t) q ↔ q ∈ Set.range (col t))
    (hI : ∀ t, I t ≤ s t) {σ : Type} [Finite σ] {C : Type} [CommRing C] [Algebra k C] [Algebra F C]
    [IsScalarTower k F C] [IsLocalRing C] [HasEtaleSections C]
    [Algebra (MvPolynomial (σ ⊕ Σ t, Fin (s t) × Fin (s t)) F) C]
    [IsScalarTower F (MvPolynomial (σ ⊕ Σ t, Fin (s t) × Fin (s t)) F) C]
    [Algebra.WeaklyEtale (MvPolynomial (σ ⊕ Σ t, Fin (s t) × Fin (s t)) F) C] (ρ : C →ₐ[F] F)
    {Y : ∀ t, Matrix (Fin (s t)) (Fin (s t)) C}
    (hY : ∀ t i j, algebraMap (MvPolynomial (σ ⊕ Σ t, Fin (s t) × Fin (s t)) F) C
      (X (.inr ⟨t, i, j⟩)) = Y t i j) (hρ : ∀ t i j, ρ (Y t i j) = 0)
    (he : ∀ t i, (∃ j, e t i = .inr j) ↔ (i : ℕ) < s t)
    {U : ∀ t, GL (Fin (m t)) C} {g : ∀ y, blockSubgroup (b y) C}
    {M : ∀ t, Matrix (Fin (m t)) (Fin (m t)) C}
    (hM : ∀ t, M t = (U t).1 * (fromBlocks 1 0 0 (Y t)).submatrix (e t) (e t) *
      (g (x t)).1.1.submatrix (col t) (col t))
    {j : ℕ} {Λ : Type*} {T : Finset Λ}
    {c : Λ → J.obj j (UniversalRing b (firstColumns x col I) F)} (hc : ∀ i, n • c i = 0)
    (hc' : ∀ i, J.d j _ (c i) = 0)
    (hg : ∀ i, J.IsTorsionBoundary n j
      (J.map j ((lift F fun y ↦ blockSubgroup.map (b y)
          (algebraMap C (KernelRing x col b (firstColumns x col I) M)) (g y) •
            kernelUniversal x col b _ M y).restrictScalars k) (c i) -
        J.map j ((lift F (kernelUniversal x col b _ M)).restrictScalars k) (c i)))
    {f' : UniversalRing b (firstColumns x col I) F →ₐ[F]
      UniversalRing (fun y ↦ refinedBlocks (b y) (firstColumns x col s y))
        (firstColumns x col I) F}
    (hf' : ∀ y, ((universal b (firstColumns x col I) F y).map f'.toRingHom).matrix =
      (universal (fun y ↦ refinedBlocks (b y) (firstColumns x col s y))
        (firstColumns x col I) F y).matrix)
    (hT : J.IsTorsionBasis n j (fun i ↦ J.map j (f'.restrictScalars k) (c i)) T) :
    J.IsTorsionBasis n j
      (fun i ↦ J.map j ((lift F (kernelUniversal x col b _ M)).restrictScalars k) (c i)) T := by
  obtain ⟨P, _, _, π, f, f₀, hf, hf₀, h, h'⟩ :=
    exists_isTorsionEquiv (J.restrictScalars F) hn hx hcol hI ρ hY hρ he hM
  let : Algebra k P := ((algebraMap F P).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F P := .of_algebraMap_eq' rfl
  replace hf := FlasqueComplex.isTorsionEquiv_restrictScalars_iff.1 hf
  replace hf₀ := FlasqueComplex.isTorsionEquiv_restrictScalars_iff.1 hf₀
  have h₁ : (f₀.restrictScalars k).comp (π.restrictScalars k) = f'.restrictScalars k :=
    congrArg (·.restrictScalars k) (hom_ext fun y ↦ BlockProjector.ext ((h' y).trans (hf' y).symm))
  let D := firstColumns x col I
  let q (y) := blockSubgroup.map (b y) (algebraMap C (KernelRing x col b D M)) (g y) •
    kernelUniversal x col b D M y
  have h₂ : (f.restrictScalars k).comp (π.restrictScalars k) = (lift F q).restrictScalars k :=
    congrArg (·.restrictScalars k) (hom_ext fun y ↦ (h y).trans (map_lift_universal q y).symm)
  have hπ (i) : n • J.map j (π.restrictScalars k) (c i) = 0 := by rw [← map_nsmul, hc, map_zero]
  have hπ' (i) : J.d j _ (J.map j (π.restrictScalars k) (c i)) = 0 := by
    rw [J.d_map, hc', map_zero]
  refine ((hf.isTorsionBasis_iff hπ hπ').2 ((hf₀.isTorsionBasis_iff hπ hπ').1 ?_)).of_sub
    fun i _ ↦ by
      rw [← J.map_comp, h₂]
      exact hg i
  simpa only [← J.map_comp, h₁] using hT

open TensorProduct in
/-- Near a closed point, the cohomology of the projectors killed by the square matrices has the
basis of the cohomology of the projectors in the kernels at the point. -/
theorem isTorsionBasis_germ [Finite ι] (hx : Function.Injective x)
    (hcol : ∀ t i q, b (x t) (col t i) = b (x t) q ↔ q ∈ Set.range (col t))
    (hI : ∀ t, I t ≤ s t) {A : Type} [CommRing A] [Algebra k A] [Algebra F A] [IsScalarTower k F A]
    [Algebra.FiniteType F A] {σ : Type} [Finite σ]
    (θ : MvPolynomial (σ ⊕ Σ t, Fin (s t) × Fin (s t)) F →ₐ[F] A)
    (hθ : θ.toRingHom.Etale) (P : PrimeSpectrum A) (hP : IsClosed {P})
    (hθP : ∀ i, θ (X (.inr i)) ∈ P.asIdeal) {U V : ∀ t, GL (Fin (m t)) A}
    {M : ∀ t, Matrix (Fin (m t)) (Fin (m t)) A}
    (hM : ∀ t, M t = (U t).1 * (fromBlocks 1 0 0 (.of fun i j ↦ θ (X (.inr ⟨t, i, j⟩)))).submatrix
      (e t) (e t) * (V t).1)
    {D D' : E → Set (Fin N)} (hD : firstColumns x col I = D) (hD' : firstColumns x col s = D')
    {j : ℕ} {Λ : Type*} (T : Finset Λ) (c : Λ → J.obj j (UniversalRing b D F))
    (hc : ∀ i, n • c i = 0) (hc' : ∀ i, J.d j _ (c i) = 0)
    (hg : ∀ (g : ∀ y, blockSubgroup (b y) A) (i), J.IsTorsionBoundary n j
      (J.map j ((lift F fun y ↦ blockSubgroup.map (b y) (algebraMap A (UniversalRing b D A)) (g y) •
          universal b D A y).restrictScalars k) (c i) -
        J.map j ((lift F (universal b D A)).restrictScalars k) (c i)))
    (f' : UniversalRing b D F →ₐ[F] UniversalRing (fun y ↦ refinedBlocks (b y) (D' y)) D F)
    (hf' : ∀ y, ((universal b D F y).map f'.toRingHom).matrix =
      (universal (fun y ↦ refinedBlocks (b y) (D' y)) D F y).matrix)
    (hT : J.IsTorsionBasis n j (fun i ↦ J.map j (f'.restrictScalars k) (c i)) T) :
    (∀ z : J.obj j (KernelRing x col b D M), n • z = 0 → J.d j _ z = 0 →
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B),
        P ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) ∧
        ∀ [Algebra k B] [Algebra F B] [IsScalarTower k F B] [IsScalarTower F A B]
          (ψ : KernelRing x col b D M →ₐ[k]
            KernelRing x col b D fun t ↦ (M t).map (algebraMap A B)),
          (∀ a, ψ (algebraMap A _ a) = algebraMap B _ (algebraMap A B a)) →
          (∀ y, (kernelUniversal x col b _ M y).map ψ.toRingHom = kernelUniversal x col b _ _ y) →
          ∃ a : Λ → ℤ, J.IsTorsionBoundary n j (J.map j ψ z - ∑ i ∈ T, a i •
            J.map j ((lift F (kernelUniversal x col b _ _)).restrictScalars k) (c i))) ∧
    ∀ a : Λ → ℤ, J.IsTorsionBoundary n j (∑ i ∈ T, a i •
        J.map j ((lift F (kernelUniversal x col b _ M)).restrictScalars k) (c i)) →
      ∀ i ∈ T, (n : ℤ) ∣ a i := by
  subst hD hD'
  -- the strict localisation at the point
  have := (PrimeSpectrum.isClosed_singleton_iff_isMaximal P).1 hP
  obtain ⟨C, _, _, hC, hPC⟩ := exists_isStrictLocalization P.asIdeal
  have := hC.isLocalRing
  have := hC.hasEtaleSections
  have := ComparisonTheorems.GeometricCanonicalBasis.weaklyEtale_of_ind_etaleAlgebras hC.ind_etaleAlgebras
  let := ((algebraMap A C).comp (algebraMap F A)).toAlgebra
  have : IsScalarTower F A C := .of_algebraMap_eq' rfl
  let := ((algebraMap F C).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F C := .of_algebraMap_eq' rfl
  let S := MvPolynomial (σ ⊕ Σ t, Fin (s t) × Fin (s t)) F
  let : Algebra S A := θ.toRingHom.toAlgebra
  let : Algebra S C := ((algebraMap A C).comp (algebraMap S A)).toAlgebra
  have : IsScalarTower S A C := .of_algebraMap_eq' rfl
  have : IsScalarTower F S A := .of_algebraMap_eq fun a ↦ (θ.commutes a).symm
  have : IsScalarTower F S C := .of_algebraMap_eq fun a ↦
    congrArg (algebraMap A C) (θ.commutes a).symm
  have : Algebra.Etale S A := hθ
  have : Algebra.WeaklyEtale S C := .trans S A C
  obtain ⟨ρ, hρ⟩ := exists_algHom_of_isStrictLocalization (F := F) hC hPC
  obtain ⟨e', U', g, he, hM'⟩ := exists_mul_submatrix_eq hx hcol e U V
  -- the projectors over the strict localisation
  let D := firstColumns x col I
  let M' (t) := (M t).map (algebraMap A C)
  let K := KernelRing x col b D M
  let K' := KernelRing x col b D M'
  let p' := kernelUniversal x col b D M'
  let ψ : K →ₐ[A] K' := kernelLift p' (mul_kernelUniversal (M := M'))
  have hψ (y) : (kernelUniversal x col b D M y).map ψ.toRingHom = p' y := map_kernelLift ..
  have hB : J.IsTorsionBasis n j (fun i ↦ J.map j ((lift F p').restrictScalars k) (c i)) T := by
    refine isTorsionBasis_kernelUniversal J hn hx hcol hI ρ (σ := σ)
      (Y := fun t ↦ .of fun i j ↦ algebraMap S C (X (.inr ⟨t, i, j⟩))) (fun _ _ _ ↦ rfl)
      (fun t i j ↦ hρ _ (hθP _)) he (U := fun t ↦ GeneralLinearGroup.map (algebraMap A C) (U' t))
      (g := fun y ↦ blockSubgroup.map (b y) (algebraMap A C) (g y)) (fun t ↦ ?_) hc hc' (fun i ↦ ?_)
      hf' hT
    · change (M t).map (algebraMap A C) = _
      rw [hM, hM', Matrix.map_mul, Matrix.map_mul, map_submatrix_fromBlocks]
      rfl
    · let χ := (ψ.restrictScalars F).comp (Ideal.Quotient.mkₐ F (kernelIdeal x col _ _))
      let q (y) := blockSubgroup.map (b y) (algebraMap A (UniversalRing b D A)) (g y) •
        universal b D A y
      let q' (y) := blockSubgroup.map (b y) (algebraMap C K')
        (blockSubgroup.map (b y) (algebraMap A C) (g y)) • p' y
      have h₁ := congrArg (·.restrictScalars k) (comp_lift (f := χ) (p := universal b D A) hψ)
      have h₂ := congrArg (·.restrictScalars k) (comp_lift (f := χ) (p := q) (p' := q') fun y ↦
        (map_smul ..).trans (congrArg₂ (· • ·)
          (Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ψ.commutes _))) (hψ y)))
      have h := (hg g i).map (χ.restrictScalars k)
      rw [map_sub, ← J.map_comp, ← J.map_comp] at h
      exact h₁ ▸ h₂ ▸ h
  have hL {R : Type} [CommRing R] [Algebra k R] [Algebra F R] [IsScalarTower k F R] (f : K →ₐ[F] R)
      (p : ∀ y, BlockProjector (b y) (D y) R)
      (h : ∀ y, (kernelUniversal x col b D M y).map f.toRingHom = p y) (a : Λ → ℤ) :
      J.map j (f.restrictScalars k) (∑ i ∈ T, a i •
          J.map j ((lift F (kernelUniversal x col b D M)).restrictScalars k) (c i)) =
        ∑ i ∈ T, a i • J.map j ((lift F p).restrictScalars k) (c i) := by
    simp only [map_sum, map_zsmul, ← J.map_comp]
    rw [← comp_lift h]
    rfl
  refine ⟨fun z hz hz' ↦ ?_, fun a ha ↦ hB.dvd a ?_⟩
  · obtain ⟨a, ha⟩ := hB.exists_sub (J.map j ((ψ.restrictScalars F).restrictScalars k) z)
      (by rw [← map_nsmul, hz, map_zero]) (by rw [J.d_map, hz', map_zero])
    rw [← hL (ψ.restrictScalars F) p' hψ, ← map_sub] at ha
    let : Algebra C (K ⊗[A] C) := Algebra.TensorProduct.rightAlgebra
    have : IsScalarTower A C (K ⊗[A] C) := .of_algebraMap_eq fun c ↦
      ((Algebra.TensorProduct.includeRight : C →ₐ[A] K ⊗[A] C).commutes c).symm
    have : IsScalarTower F C (K ⊗[A] C) := .of_algebraMap_eq fun c ↦
      (IsScalarTower.algebraMap_apply F A (K ⊗[A] C) c).trans
        (IsScalarTower.algebraMap_apply A C (K ⊗[A] C) _)
    let inl : K →ₐ[A] K ⊗[A] C := Algebra.TensorProduct.includeLeft
    let ξ : K' →ₐ[C] K ⊗[A] C :=
      kernelLift (fun y ↦ (kernelUniversal x col b D M y).map inl.toRingHom) fun t ↦ by
        have h := map_mul_submatrix inl (M t) (col t) (kernelUniversal x col b D M (x t))
        rw [mul_kernelUniversal, IsScalarTower.algebraMap_eq A C (K ⊗[A] C)] at h
        exact h.symm.trans (Matrix.map_zero _ (map_zero inl))
    have hξ : (ξ.restrictScalars A).comp ψ = inl := kernelRing_hom_ext fun y ↦
      (congrArg (map ξ.toRingHom) (hψ y)).trans (map_kernelLift ..)
    replace ha := ha.map ((ξ.restrictScalars F).restrictScalars k)
    rw [← J.map_comp, show ((ξ.restrictScalars F).restrictScalars k).comp
      ((ψ.restrictScalars F).restrictScalars k) = inl.restrictScalars k from
        AlgHom.ext fun a ↦ congr($hξ a)] at ha
    obtain ⟨B, _, _, hB, hPB, h⟩ := ha.isTorsionBoundaryAt hC hPC
    refine ⟨B, inferInstance, inferInstance, hB, hPB, fun {_ _ _ _} f hf hf' ↦ ⟨a, ?_⟩⟩
    let φ : K →ₐ[F] KernelRing x col b D fun t ↦ (M t).map (algebraMap A B) :=
      { f with
        commutes' := fun r ↦ (hf (algebraMap F A r)).trans
          (congrArg _ (IsScalarTower.algebraMap_apply F A B r).symm) }
    replace h := h f (algebraMap B _) hf
    rw [map_sub] at h
    rwa [← hL φ _ hf']
  · rw [← hL (ψ.restrictScalars F) p' hψ]
    exact ha.map _

end BlockProjector

end WebsterWilliamson
