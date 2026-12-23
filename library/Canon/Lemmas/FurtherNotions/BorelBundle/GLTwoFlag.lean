import Canon.ClassicalLanglands.Representation.Character
import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.MultiplicativeGroup
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedAdditive
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunBundle
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.LanglandsSpectral.HK.BundleSectionsBaseChange
import Canon.Lemmas.FurtherNotions.BorelBundle.InducedFamilies
import Canon.Lemmas.StatementNotions.InducedBundle.AssociatedBundle

/-!
# Bundles of the upper triangular matrices and extensions of line bundles

The first coordinate vector spans a line in the standard representation of `GL₂` that the upper
triangular matrices preserve. So a torsor of the upper triangular matrices gives a vector bundle of
rank two with a line subbundle; the subbundle and the quotient are those of the induced torsor of
the diagonal torus.

## Main definitions

* `FurtherNotions.BorelBundle.standardRep`: the standard representation of `GL₂`.

## Main results

* `FurtherNotions.BorelBundle.exists_torusProjection_glTwo`: the projection reads the diagonal entries.
* `FurtherNotions.BorelBundle.exists_shortExact_glTwo`: the exact sequence of vector bundles.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  AddMonoidAlgebra HopfPoint
open AlgebraicGeometry.SchemeTorsor HopfAlgebra.GLTwoBorelTorus LanglandsTheory.BunPicard
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped TensorProduct

namespace FurtherNotions.BorelBundle

section Representation

variable {k : Type u} [Field k] {A B : Type u} [Semiring A] [Bialgebra k A] [Semiring B]
  [Bialgebra k B] {d : ℕ}

/-- A homomorphism takes a matrix of coefficients to one. -/
theorem isComatrix_map (φ : A →ₗc[k] B) {c : Fin d → Fin d → A}
    (hc : FDComod.IsComatrix (k := k) c) : FDComod.IsComatrix (k := k) fun i j => φ (c i j) :=
  ⟨fun i j => by
    rw [← CoalgHomClass.map_comp_comul_apply, hc.1, map_sum]
    rfl, fun i j => by rw [CoalgHomClass.counit_comp_apply, hc.2]⟩

/-- The restriction of the representation of a matrix is that of the image of the matrix. -/
theorem restrict_ofMatrix (φ : A →ₗc[k] B) {c : Fin d → Fin d → A}
    (hc : FDComod.IsComatrix (k := k) c) :
    (FDComod.ofMatrix c hc).restrict φ =
      FDComod.ofMatrix (fun i j => φ (c i j)) (isComatrix_map φ hc) := by
  have h : φ.toLinearMap.lTensor (Fin d → k) ∘ₗ FDComod.matrixCoact c =
      FDComod.matrixCoact fun i j => φ (c i j) :=
    (Pi.basisFun k (Fin d)).ext fun j => by simp [FDComod.matrixCoact_single]
  unfold FDComod.restrict FDComod.ofMatrix
  congr 2

/-- A representation with the same space and the same coaction is the same. -/
theorem mk_eq (M : FDComod k A) {c : M →ₗ[k] M ⊗[k] A} (hc : c = M.coact) (h₁ h₂) :
    ({ carrier := M, coact := c, coassoc := h₁, counit := h₂ } : FDComod k A) = M := by
  subst hc
  rfl

/-- Restriction along the identity changes nothing. -/
theorem restrict_id (M : FDComod k A) : M.restrict (CoalgHom.id k A) = M :=
  mk_eq M (LinearMap.ext fun _ => LinearMap.lTensor_id_apply _ _ _) _ _

/-- The restriction of a character along a homomorphism of tori is a character. -/
theorem restrict_character {X Y : Type} [AddCommMonoid X] [AddCommMonoid Y] (f : X →+ Y) (χ : X) :
    (FDComod.character k χ).restrict (mapDomainBialgHom k f).toCoalgHom =
      FDComod.character k (f χ) := by
  refine mk_eq (FDComod.character k (f χ)) (LinearMap.ext fun (x : k) => ?_) _ _
  exact congrArg (x ⊗ₜ[k] ·) (mapDomainBialgHom_single f χ 1)

variable {X : Type u} [AddCommMonoid X] {φ : AddMonoidAlgebra k X →ₗc[k] B} {χ : X}
  {c : Fin d → Fin d → B} (hc : FDComod.IsComatrix (k := k) c) (i : Fin d)

/-- If the `i`-th column has one entry, the `i`-th coordinate vector spans a subrepresentation. -/
def coordinateSub (h : ∀ j, j ≠ i → c j i = 0) (hχ : φ (single χ 1) = c i i) :
    (FDComod.character k χ).restrict φ ⟶ FDComod.ofMatrix c hc :=
  FDComod.ofHom (M := (FDComod.character k χ).restrict φ) (N := FDComod.ofMatrix c hc)
    (LinearMap.toSpanSingleton k (Fin d → k) (Pi.single i 1)) <| by
    have (x : k) : FDComod.matrixCoact c (x • (Pi.single i 1 : Fin d → k)) =
        (x • (Pi.single i 1 : Fin d → k)) ⊗ₜ φ (single χ 1) := by
      rw [map_smul, FDComod.matrixCoact_single, Finset.sum_eq_single i
        (fun j _ hj => by rw [h j hj, TensorProduct.tmul_zero]) (by simp),
        TensorProduct.smul_tmul', hχ]
    exact LinearMap.ext this

/-- If the `i`-th row has one entry, the `i`-th coordinate is a quotient representation. -/
def coordinateQuotient (h : ∀ j, j ≠ i → c i j = 0) (hχ : φ (single χ 1) = c i i) :
    FDComod.ofMatrix c hc ⟶ (FDComod.character k χ).restrict φ :=
  FDComod.ofHom (LinearMap.proj i : (Fin d → k) →ₗ[k] k) <| by
    refine (Pi.basisFun k (Fin d)).ext fun j => ?_
    rw [Pi.basisFun_apply]
    change (Pi.single j 1 : Fin d → k) i ⊗ₜ φ (single χ 1) =
      (LinearMap.proj i : (Fin d → k) →ₗ[k] k).rTensor B (FDComod.matrixCoact c (Pi.single j 1))
    rw [FDComod.matrixCoact_single, map_sum, Finset.sum_eq_single i
      (fun l _ hl => by simp [hl.symm]) (by simp), hχ]
    obtain rfl | hj := eq_or_ne j i
    · simp
    · simp [h j hj, hj.symm]

variable {c : Fin 2 → Fin 2 → B} (hc : FDComod.IsComatrix (k := k) c) {ψ : X}

/-- If the matrix is upper triangular, the first coordinate vector and the second coordinate give a
short exact sequence. -/
theorem shortExact_flag (h : c 1 0 = 0) (hχ : φ (single χ 1) = c 0 0)
    (hψ : φ (single ψ 1) = c 1 1) :
    ∃ w, (ShortComplex.mk (coordinateSub hc 0 (by simp [h]) hχ)
      (coordinateQuotient hc 1 (by simp [h]) hψ) w).ShortExact := by
  have h₀ (x : k) : (x • (Pi.single 0 1 : Fin 2 → k)) 1 = 0 := by simp
  have h₁ (x y : k) (hxy : x • (Pi.single 0 1 : Fin 2 → k) = y • (Pi.single 0 1 : Fin 2 → k)) :
      x = y := by simpa using congrFun hxy 0
  have h₂ (x : k) : ∃ v : Fin 2 → k, v 1 = x := ⟨fun _ => x, rfl⟩
  have h₃ : LinearMap.range (LinearMap.toSpanSingleton k (Fin 2 → k) (Pi.single 0 1)) =
      LinearMap.ker (LinearMap.proj 1 : (Fin 2 → k) →ₗ[k] k) := by
    refine le_antisymm ?_ fun v hv => ⟨v 0, funext fun i => ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact h₀ x
    · have hv : v 1 = 0 := hv
      fin_cases i <;> simp [hv]
  exact ⟨FDComod.hom_ext (LinearMap.ext h₀), FDComod.shortExact_of_range_eq_ker _ _ _ h₁ h₂ h₃⟩

end Representation

variable (k : Type) [Field k]

/-- The functions `xᵢⱼ` on `GL₂` are a matrix of coefficients. -/
theorem isComatrix_x :
    FDComod.IsComatrix (k := k) fun i j : Fin 2 => (1 : k) ⊗ₜ[k] (GLTwo.x i j : GLTwo k) :=
  ⟨GLTwo.comul_one_tmul_x, fun i j => by
    rw [TensorProduct.counit_tmul, GLTwo.counit_x]
    simp⟩

/-- The standard representation of `GL₂` on column vectors. -/
def standardRep : FDComod k (G k) := .ofMatrix _ (isComatrix_x k)

variable [IsAlgClosed k] [CharZero k]

/-- For `GL₂` the projection `B → T` reads the diagonal entries of an upper triangular matrix. -/
theorem exists_torusProjection_glTwo :
    ∃ r : AddMonoidAlgebra k (ℤ × ℤ) →ₐc[k] G k ⧸ (glTwo k).borel,
      torusProjection (glTwo k) (LanglandsSatake.isReductive_glTwo k) =
        BorelTorus.borelProjection r ∧
      ∀ i, r (single (e i) 1) = Ideal.Quotient.mk _ ((1 : k) ⊗ₜ GLTwo.x i i) := by
  obtain ⟨hinj, r, hr⟩ := exists_retraction (LanglandsSatake.isReductive_glTwo k) (glTwo k)
  refine ⟨r, torusProjection_eq _ hr, fun i => hinj ?_⟩
  rw [hr, BorelTorus.productHom, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    Bialgebra.Quotient.comul_mk, GLTwo.comul_one_tmul_x]
  have h₁ (j l : Fin 2) : BorelTorus.torusRestriction (glTwo k)
      (Ideal.Quotient.mk (glTwo k).borel ((1 : k) ⊗ₜ GLTwo.x j l)) = diagEntry k j l :=
    diagAlgHom_x k j l
  have h₂ : BorelTorus.radicalRestriction (glTwo k)
      (Ideal.Quotient.mk (glTwo k).borel ((1 : k) ⊗ₜ GLTwo.x i i)) = 1 := by
    refine Ideal.Quotient.eq.2 ?_
    rw [Algebra.TensorProduct.one_def, ← TensorProduct.tmul_sub]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (by fin_cases i <;> simp))
  fin_cases i <;> simp_all [Fin.sum_univ_two, diagEntry]

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k} {C : Over (Spec (CommRingCat.of k))}

/-- A torsor of the upper triangular matrices gives a vector bundle of rank two with a line
subbundle. The subbundle and the quotient are the lines of the induced torsor of the diagonal
torus. -/
theorem exists_shortExact_glTwo (b : Bun C (glTwo k).borelGroup) :
    ∃ S : ShortComplex (C ⊗ b.base).left.Modules, S.ShortExact ∧
      Nonempty (S.X₁ ≅ ((borelToTorus (glTwo k) C
        (LanglandsSatake.isReductive_glTwo k)).obj b).torsor.associatedBundle
          (FDComod.character k (e 0))) ∧
      Nonempty (S.X₂ ≅ ((borelToGroup (glTwo k) C).obj b).torsor.associatedBundle
        (standardRep k)) ∧
      Nonempty (S.X₃ ≅ ((borelToTorus (glTwo k) C
        (LanglandsSatake.isReductive_glTwo k)).obj b).torsor.associatedBundle
          (FDComod.character k (e 1))) := by
  obtain ⟨r, hr, hr'⟩ := exists_torusProjection_glTwo k
  let φ := Bialgebra.Quotient.mkBialgHom (R := k) (glTwo k).borel
  obtain ⟨w, hS⟩ := shortExact_flag (isComatrix_map φ.toCoalgHom (isComatrix_x k))
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)))
    (φ := r.toCoalgHom) (hr' 0) (hr' 1)
  have ht (V : FDComod k (AddMonoidAlgebra k (ℤ × ℤ))) :
      Nonempty (((borelToTorus (glTwo k) C
        (LanglandsSatake.isReductive_glTwo k)).obj b).torsor.associatedBundle V ≅
          b.torsor.associatedBundle (V.restrict r.toCoalgHom)) := by
    have key {π : (glTwo k).borelGroup ⟶ (glTwo k).torusGroup} [IsMonHom π]
        (h : π = BorelTorus.borelProjection r) :
        Nonempty ((inducedAlong π b.torsor).associatedBundle V ≅
          b.torsor.associatedBundle (V.restrict r.toCoalgHom)) := by
      subst h
      exact StatementNotions.nonempty_associatedBundle_inducedAlong r b.torsor V
    exact key hr
  have hg : Nonempty (((borelToGroup (glTwo k) C).obj b).torsor.associatedBundle (standardRep k) ≅
      b.torsor.associatedBundle ((standardRep k).restrict φ.toCoalgHom)) :=
    StatementNotions.nonempty_associatedBundle_inducedAlong φ b.torsor (standardRep k)
  refine ⟨_, Bun.shortExact_associatedBundle b _ hS, (ht _).map Iso.symm, ?_, (ht _).map Iso.symm⟩
  rw [standardRep, restrict_ofMatrix] at hg
  exact hg.map Iso.symm

/-- The vector bundles of the torsor induced from an object of `Bun_{N,F}` are the inverse images of
those of `F`. -/
theorem nonempty_associatedBundle_fixed {F : SchemeTorsor (glTwo k).torusGroup C}
    (y : (glTwo k).BunFixedTorus C F) (V : FDComod k (AddMonoidAlgebra k (ℤ × ℤ))) :
    Nonempty ((Scheme.Modules.pullback (fst C y.bundle.base).left).obj (F.associatedBundle V) ≅
      ((borelToTorus (glTwo k) C
        (LanglandsSatake.isReductive_glTwo k)).obj y.bundle).torsor.associatedBundle V) := by
  obtain ⟨h₁, h₂⟩ := (inducesTorusTorsor_iff (LanglandsSatake.isReductive_glTwo k)).1 y.induces
  obtain ⟨θ, -, hθ, ha⟩ := exists_factor h₁ h₂
  let m : SchemeTorsor.MapOver (fst C y.bundle.base) (inducedAlong _ y.bundle.torsor) F :=
    ⟨θ, isPullback_of_equivariant _ hθ ha, ha⟩
  exact ⟨@asIso _ _ _ _ _ (LanglandsSpectral.isIso_pullbackComparison m V)⟩

attribute [local instance] Abelian.hasFiniteBiproducts

omit [CharZero k] in
/-- The vector bundle of a torsor of the diagonal torus is the sum of two line bundles. -/
theorem nonempty_associatedBundle_torusToGroup (a : Bun C (glTwo k).torusGroup) :
    Nonempty (((torusToGroup (glTwo k) C).obj a).torsor.associatedBundle (standardRep k) ≅
      (a.torsor.associatedBundle (FDComod.character k (e 0)) ⊞
        a.torsor.associatedBundle (FDComod.character k (e 1)) :
          (C ⊗ a.base).left.Modules)) := by
  have hg : Nonempty (((torusToGroup (glTwo k) C).obj a).torsor.associatedBundle (standardRep k) ≅
      a.torsor.associatedBundle ((standardRep k).restrict (diagTorus k).toCoalgHom)) := by
    have key {π : (glTwo k).torusGroup ⟶ (glTwo k).ambientGroup} [IsMonHom π]
        (h : π = algHomEquivSpec (diagTorus k : G k →ₐ[k] _)) :
        Nonempty ((inducedAlong π a.torsor).associatedBundle (standardRep k) ≅
          a.torsor.associatedBundle ((standardRep k).restrict (diagTorus k).toCoalgHom)) := by
      subst h
      exact StatementNotions.nonempty_associatedBundle_inducedAlong (diagTorus k) a.torsor _
    exact key (algHomEquivSpec_comp _ _).symm
  rw [standardRep, restrict_ofMatrix] at hg
  have hc := isComatrix_map (diagTorus k).toCoalgHom (isComatrix_x k)
  have hd (i j : Fin 2) : (diagTorus k).toCoalgHom ((1 : k) ⊗ₜ GLTwo.x i j) = diagEntry k i j :=
    diagAlgHom_x k i j
  have h₀ (i j : Fin 2) (h : j ≠ i) : (diagTorus k).toCoalgHom ((1 : k) ⊗ₜ GLTwo.x i j) = 0 :=
    (hd i j).trans (if_neg h.symm)
  have h₁ (i : Fin 2) : CoalgHom.id k _ (single (e i) 1) =
      (diagTorus k).toCoalgHom ((1 : k) ⊗ₜ GLTwo.x i i) :=
    ((hd i i).trans (if_pos rfl)).symm
  let s (i : Fin 2) := coordinateSub hc i (fun j hj => h₀ j i hj.symm) (h₁ i)
  let q (i : Fin 2) := coordinateQuotient hc i (h₀ i) (h₁ i)
  rw [← restrict_id (FDComod.character k (e 0)), ← restrict_id (FDComod.character k (e 1))]
  have h₂ (i j : Fin 2) (h : i ≠ j) : s i ≫ q j = 0 := by
    have (x : k) : (x • (Pi.single i 1 : Fin 2 → k)) j = 0 := by simp [h.symm]
    exact FDComod.hom_ext (LinearMap.ext this)
  have h₃ (i : Fin 2) : s i ≫ q i = 𝟙 _ := by
    have (x : k) : (x • (Pi.single i 1 : Fin 2 → k)) i = x := by simp
    exact FDComod.hom_ext (LinearMap.ext this)
  have h₄ : q 0 ≫ s 0 + q 1 ≫ s 1 = 𝟙 _ := by
    have (v : Fin 2 → k) : v 0 • (Pi.single 0 1 : Fin 2 → k) + v 1 • Pi.single 1 1 = v :=
      funext fun i => by fin_cases i <;> simp
    exact FDComod.hom_ext (LinearMap.ext this)
  exact hg.map (· ≪≫ SquareRoot.directSumIso _ _ _ _ (q 0) (q 1) (s 0) (s 1) (h₃ 0)
    (h₂ 0 1 (by decide)) (h₂ 1 0 (by decide)) (h₃ 1) h₄)

omit [CharZero k] in
/-- A torsor of the multiplicative group gives torsors of the diagonal torus, whose lines are any
two powers of its line. -/
theorem exists_torsor_powers {Y : Over (Spec (CommRingCat.of k))}
    (Q : SchemeTorsor (multiplicativeGroup k) Y) (m n : ℤ) :
    ∃ E : SchemeTorsor (glTwo k).torusGroup Y,
      Nonempty (E.associatedBundle (FDComod.character k (e 0)) ≅
        Q.associatedBundle (FDComod.character k m)) ∧
      Nonempty (E.associatedBundle (FDComod.character k (e 1)) ≅
        Q.associatedBundle (FDComod.character k n)) := by
  let f : ℤ × ℤ →+ ℤ := (zmultiplesHom ℤ m).coprod (zmultiplesHom ℤ n)
  let φ := mapDomainBialgHom k f
  have h (χ : ℤ × ℤ) := StatementNotions.nonempty_associatedBundle_inducedAlong φ Q
    (FDComod.character k χ)
  refine ⟨inducedAlong (algHomEquivSpec (φ : AddMonoidAlgebra k (ℤ × ℤ) →ₐ[k] _)) Q, ?_, ?_⟩
  · have := h (e 0)
    rwa [restrict_character, show f (e 0) = m by simp [f, e]] at this
  · have := h (e 1)
    rwa [restrict_character, show f (e 1) = n by simp [f, e]] at this

end FurtherNotions.BorelBundle

end
