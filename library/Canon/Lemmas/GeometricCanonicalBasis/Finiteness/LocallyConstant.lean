/-
Cohomology classes over weakly étale algebras are locally constant functions.
-/
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Olivier
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.ValuationProduct
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.WeaklyEtaleField
import Canon.Lemmas.StatementNotions.EtaleCohomology.Curve.Localization
import Canon.Lemmas.StatementNotions.EtaleCohomology.FunctorComplex

/-!
# Cohomology classes are locally constant functions

Let `V` be an integrally closed domain with algebraically closed field of fractions `K`, let `B` be
a weakly étale `V`-algebra and let `G` be a complex of flasque functors whose cohomology does not
change from `B` to `B ⊗ K`. Then the cohomology of `G(B)` consists of the locally constant functions
on the space of the points `B → K` with values in the cohomology of `G(K)`.

## Main results

* `exists_d_eq_of_forall_map`: a class that vanishes at every point vanishes.
* `exists_isIdempotentElem_map`: the value of a class at a point is a locally constant function.
* `exists_map_eq`: every class of `G(K)` is a value, on every open and closed set of points.
-/

universe u v

open CategoryTheory TensorProduct StatementNotions.EtaleCohomology

namespace ComparisonTheorems.GeometricCanonicalBasis

section Boundary

variable {V : Type u} [CommRing V] {G : FunctorComplex.{v} (CommAlgCat.{u} V)} {n : ℤ}
  {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra V A] [Algebra V B] [Algebra V C]

/-- The image of an element of a complex of functors is a boundary. -/
def IsBoundaryAlong (x : G.obj (n + 1) (.of V A)) (f : A →ₐ[V] B) : Prop :=
  ∃ y, G.d n _ y = G.map _ (CommAlgCat.ofHom f) x

namespace IsBoundaryAlong

variable {x : G.obj (n + 1) (.of V A)} {f : A →ₐ[V] B}

/-- What becomes a boundary along a homomorphism stays one under every further homomorphism. -/
theorem comp (h : IsBoundaryAlong x f) (g : B →ₐ[V] C) : IsBoundaryAlong x (g.comp f) := by
  obtain ⟨y, hy⟩ := h
  exact ⟨G.map _ (CommAlgCat.ofHom g) y, by rw [G.d_map, hy, ← G.map_comp]; rfl⟩

/-- If an element becomes a boundary modulo `e`, then it becomes a boundary in all algebras in which
`e` is zero. -/
theorem of_apply_eq_zero {e : A} (h : IsBoundaryAlong x (Ideal.Quotient.mkₐ V (Ideal.span {e})))
    (he : f e = 0) : IsBoundaryAlong x f := by
  have h1 := h.comp (Ideal.Quotient.liftₐ (Ideal.span {e}) f fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, he, mul_zero])
  rwa [Ideal.Quotient.liftₐ_comp] at h1

variable (hG : ∀ n, IsFlasque (G.X n))

include hG

/-- For a complex of flasque functors, what becomes a boundary along two homomorphisms becomes one
in the product of their targets. -/
theorem prod (h : IsBoundaryAlong x f) {g : A →ₐ[V] C} (h' : IsBoundaryAlong x g) :
    IsBoundaryAlong x (f.prod g) := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨z, hz⟩ := h'
  obtain ⟨w, hw⟩ := ((hG n).bijective_prod B C).2 (y, z)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
  refine ⟨w, ((hG (n + 1)).bijective_prod B C).1 (Prod.ext ?_ ?_)⟩
  · refine (G.d_map n (CommAlgCat.ofHom (AlgHom.fst V B C)) w).symm.trans ?_
    refine (congrArg (G.d n _) h1).trans (hy.trans ?_)
    exact G.map_comp _ (CommAlgCat.ofHom (f.prod g)) (CommAlgCat.ofHom (AlgHom.fst V B C)) x
  · refine (G.d_map n (CommAlgCat.ofHom (AlgHom.snd V B C)) w).symm.trans ?_
    refine (congrArg (G.d n _) h2).trans (hz.trans ?_)
    exact G.map_comp _ (CommAlgCat.ofHom (f.prod g)) (CommAlgCat.ofHom (AlgHom.snd V B C)) x

/-- Flasque functors vanish at the zero ring. -/
theorem of_subsingleton [Subsingleton B] : IsBoundaryAlong x f := by
  refine ⟨0, ?_⟩
  obtain ⟨c, hc⟩ := ((hG (n + 1)).bijective_prod B B).2 (G.map _ (CommAlgCat.ofHom f) x, 0)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hc
  rw [map_zero]
  refine h2.symm.trans (Eq.trans ?_ h1)
  exact congrArg (fun g ↦ G.map _ (CommAlgCat.ofHom g) c) (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)

/-- An element that becomes a boundary in a localisation becomes one as soon as one denominator is
invertible. -/
theorem exists_away (M : Submonoid A) [Algebra A B] [IsScalarTower V A B] [IsLocalization M B]
    (h : IsBoundaryAlong x (IsScalarTower.toAlgHom V A B)) :
    ∃ m ∈ M, IsBoundaryAlong x (IsScalarTower.toAlgHom V A (Localization.Away m)) := by
  let J : FlasqueComplex V :=
    { X | 0 => G.X n
        | _ + 1 => G.X (n + 1)
      differential | 0 => G.differential n
                   | _ + 1 => 0
      differential_comp _ := Limits.comp_zero
      isFlasque | 0 => hG n
                | _ + 1 => hG (n + 1) }
  obtain ⟨y, hy⟩ := h
  exact J.exists_d_eq_away (M := M) 0 B (x := x) (y := y) hy

end IsBoundaryAlong

end Boundary

section Field

variable {V : Type u} [CommRing V] {G : FunctorComplex.{v} (CommAlgCat.{u} V)}
  (hG : ∀ n, IsFlasque (G.X n)) {n : ℤ} {K F : Type u} [Field K] [IsSepClosed K] [CommRing F]
  [Algebra K F] [Algebra.WeaklyEtale K F] [Algebra V K] [Algebra V F] [IsScalarTower V K F]

variable (K) in
/-- The local rings of a weakly étale algebra over a separably closed field are the field. -/
theorem bijective_algebraMap_atPrime (q : Ideal F) [q.IsPrime] :
    Function.Bijective (algebraMap K (Localization.AtPrime q)) := by
  have := WeaklyEtale.of_isLocalization (S := Localization.AtPrime q) q.primeCompl
  have : Algebra.WeaklyEtale K (Localization.AtPrime q) := .trans K F _
  exact WeaklyEtale.bijective_of_forall_isIdempotentElem K _
    fun e he => WeaklyEtale.eq_zero_or_one_of_isIdempotentElem he

variable (K) in
/-- Every prime is the kernel of a point. -/
theorem exists_algHom_of_isPrime (q : Ideal F) [q.IsPrime] :
    ∃ φ : F →ₐ[K] K, ∀ a, φ a = 0 → a ∈ q := by
  let e := AlgEquiv.ofBijective (Algebra.ofId K (Localization.AtPrime q))
    (bijective_algebraMap_atPrime K q)
  refine ⟨e.symm.toAlgHom.comp (IsScalarTower.toAlgHom K F _), fun a ha => by_contra fun h => ?_⟩
  have h1 : algebraMap F (Localization.AtPrime q) a = 0 :=
    e.symm.injective (ha.trans (map_zero _).symm)
  have h2 := IsLocalization.map_units (Localization.AtPrime q) (⟨a, h⟩ : q.primeCompl)
  rw [h1] at h2
  exact not_isUnit_zero h2

variable {x : G.obj (n + 1) (.of V F)}

include hG

/-- A class that vanishes at a point vanishes in a neighbourhood. -/
theorem exists_isIdempotentElem_isBoundaryAlong (φ : F →ₐ[K] K)
    (h : IsBoundaryAlong x (φ.restrictScalars V)) : ∃ e : F, IsIdempotentElem e ∧ φ e = 0 ∧
      IsBoundaryAlong x (Ideal.Quotient.mkₐ V (Ideal.span {e})) := by
  let q := RingHom.ker φ
  have : q.IsPrime := RingHom.ker_isPrime _
  have h1 : IsBoundaryAlong x (IsScalarTower.toAlgHom V F (Localization.AtPrime q)) := by
    have h2 : IsScalarTower.toAlgHom V F (Localization.AtPrime q) =
        (IsScalarTower.toAlgHom V K (Localization.AtPrime q)).comp (φ.restrictScalars V) := by
      refine AlgHom.ext fun a => ?_
      obtain ⟨k, hk⟩ := (bijective_algebraMap_atPrime K q).2 (algebraMap F _ a)
      have hk' := hk
      rw [IsScalarTower.algebraMap_apply K F, IsLocalization.eq_iff_exists q.primeCompl] at hk'
      obtain ⟨⟨c, hc⟩, hk'⟩ := hk'
      have hka : φ (algebraMap K F k) = φ a := mul_left_cancel₀ hc (by simpa using congrArg φ hk')
      rw [AlgHom.commutes, Algebra.algebraMap_self_apply] at hka
      exact hk.symm.trans (congrArg (algebraMap K _) hka)
    exact h2 ▸ h.comp (IsScalarTower.toAlgHom V K (Localization.AtPrime q))
  obtain ⟨s, hs, h2⟩ := h1.exists_away hG q.primeCompl
  obtain ⟨z, hz⟩ := WeaklyEtale.exists_mul_mul_eq K F s
  have he : IsIdempotentElem (s * z) := by rw [IsIdempotentElem, ← mul_assoc, mul_comm _ s, hz]
  refine ⟨1 - s * z, he.one_sub, ?_, ?_⟩
  · have h3 : φ s * φ (s * z) = φ s * 1 := by rw [← map_mul, hz, mul_one]
    rw [map_sub, map_one, mul_left_cancel₀ hs h3, sub_self]
  · have := IsLocalization.Away.quotient_of_isIdempotentElem he
    have hs : IsUnit (algebraMap F (F ⧸ Ideal.span {1 - s * z}) s) := by
      have h3 := IsLocalization.Away.algebraMap_isUnit (S := F ⧸ Ideal.span {1 - s * z}) (s * z)
      rw [map_mul] at h3
      exact isUnit_of_mul_isUnit_left h3
    let f : Localization.Away s →ₐ[F] F ⧸ Ideal.span {1 - s * z} := IsLocalization.liftAlgHom
      (M := .powers s) (f := Algebra.ofId F _) (by
        rintro ⟨_, n, rfl⟩
        simpa [Algebra.ofId_apply] using hs.pow n)
    have h3 : Ideal.Quotient.mkₐ V (Ideal.span {1 - s * z}) =
        (f.restrictScalars V).comp (IsScalarTower.toAlgHom V F (Localization.Away s)) :=
      AlgHom.ext fun a => (f.commutes a).symm
    exact h3 ▸ h2.comp (f.restrictScalars V)

/-- A class that vanishes at every point vanishes. -/
theorem exists_d_eq_of_forall_isBoundaryAlong
    (h : ∀ φ : F →ₐ[K] K, IsBoundaryAlong x (φ.restrictScalars V)) : ∃ y, G.d n _ y = x := by
  let S : Submonoid F :=
    { carrier := {e | IsIdempotentElem e ∧
        IsBoundaryAlong x (Ideal.Quotient.mkₐ V (Ideal.span {e}))}
      one_mem' := by
        refine ⟨.one, ?_⟩
        have : Subsingleton (F ⧸ Ideal.span {(1 : F)}) :=
          Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_one)
        exact .of_subsingleton hG
      mul_mem' := by
        rintro e e' ⟨he, h1⟩ ⟨he', h2⟩
        refine ⟨he.mul he', ?_⟩
        let π := Ideal.Quotient.mkₐ V (Ideal.span {e * e'})
        have hπ : IsIdempotentElem (π e) := he.map π
        let E := AlgEquiv.prodQuotientOfIsIdempotentElem V hπ hπ.one_sub (add_sub_cancel _ _)
          hπ.mul_one_sub_self
        have h3 : IsBoundaryAlong x ((Ideal.Quotient.mkₐ V (Ideal.span {π e})).comp π) :=
          h1.of_apply_eq_zero (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
        have h4 : IsBoundaryAlong x ((Ideal.Quotient.mkₐ V (Ideal.span {1 - π e})).comp π) := by
          refine h2.of_apply_eq_zero (Ideal.Quotient.eq_zero_iff_mem.2
            (Ideal.mem_span_singleton'.2 ⟨π e', ?_⟩))
          have h5 : π (e * e') = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
          rw [mul_comm (π e'), sub_mul, one_mul, ← map_mul, h5, sub_zero]
          rfl
        have h5 := (h3.prod hG h4).comp E.symm.toAlgHom
        have h6 : E.symm.toAlgHom.comp (((Ideal.Quotient.mkₐ V (Ideal.span {π e})).comp π).prod
            ((Ideal.Quotient.mkₐ V (Ideal.span {1 - π e})).comp π)) = π :=
          AlgHom.ext fun a => E.symm_apply_apply (π a)
        rwa [h6] at h5 }
  by_cases h0 : (0 : F) ∈ S
  · obtain ⟨y, hy⟩ := h0.2.of_apply_eq_zero (f := AlgHom.id V F) rfl
    exact ⟨y, hy.trans (G.map_id _ x)⟩
  · obtain ⟨q, hq, -, hqS⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal F) S (by
      rw [Set.disjoint_left]
      rintro _ rfl
      exact h0)
    obtain ⟨φ, hφ⟩ := exists_algHom_of_isPrime K q
    obtain ⟨e, he, he0, h1⟩ := exists_isIdempotentElem_isBoundaryAlong hG φ (h φ)
    exact absurd ⟨he, h1⟩ (Set.disjoint_left.1 hqS (hφ e he0))

end Field

open Algebra.TensorProduct

variable {V : Type u} [CommRing V] {G : FunctorComplex.{v} (CommAlgCat.{u} V)}
  (hG : ∀ n, IsFlasque (G.X n)) {B : Type u} [CommRing B] [Algebra V B]
  (hB : ∀ n, G.IsEquivAt n
    (CommAlgCat.ofHom (includeLeft : B →ₐ[V] B ⊗[V] FractionRing V))) {n : ℤ}

include hB in
/-- The hypothesis on the inclusion of `B` as left factor also holds for that as right factor. -/
theorem isEquivAt_includeRight (n : ℤ) : G.IsEquivAt n
    (CommAlgCat.ofHom (includeRight : B →ₐ[V] FractionRing V ⊗[V] B)) :=
  (hB n).of_iso (Iso.refl _)
    (CommAlgCat.isoMk (Algebra.TensorProduct.comm V B (FractionRing V))) rfl

include hG hB

/-- Every class of the generic fibre occurs, on every open and closed set of points. -/
theorem exists_map_eq {y : G.obj (n + 1) (.of V (FractionRing V))} (hy : G.d _ _ y = 0) {b : B}
    (hb : IsIdempotentElem b) : ∃ x : G.obj (n + 1) (.of V B), G.d _ _ x = 0 ∧
      ∀ φ : B →ₐ[V] FractionRing V,
        (φ b = 1 → ∃ z, G.d n _ z = G.map _ (CommAlgCat.ofHom φ) x - y) ∧
        (φ b = 0 → ∃ z, G.d n _ z = G.map _ (CommAlgCat.ofHom φ) x) := by
  let K := FractionRing V
  let ι : B →ₐ[V] K ⊗[V] B := includeRight
  let e := ι b
  have he : e * e = e := hb.map ι
  let k : K × K →ₐ[V] K ⊗[V] B :=
    { toFun p := algebraMap K _ p.1 * e + algebraMap K _ p.2 * (1 - e)
      map_one' := by
        change algebraMap K (K ⊗[V] B) 1 * e + algebraMap K _ 1 * (1 - e) = 1
        rw [map_one, one_mul, one_mul, add_sub_cancel]
      map_mul' p q := by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        linear_combination (-(algebraMap K (K ⊗[V] B) p.1 - algebraMap K _ p.2) *
          (algebraMap K _ q.1 - algebraMap K _ q.2)) * he
      map_zero' := by simp
      map_add' p q := by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        ring
      commutes' v := by
        change algebraMap K (K ⊗[V] B) (algebraMap V K v) * e + algebraMap K _ (algebraMap V K v) *
          (1 - e) = algebraMap V _ v
        rw [← mul_add, add_sub_cancel, mul_one, ← IsScalarTower.algebraMap_apply] }
  obtain ⟨z, hz⟩ := ((hG (n + 1)).bijective_prod K K).2 (y, 0)
  have h1 : G.map _ (CommAlgCat.ofHom (AlgHom.fst V K K)) z = y := congrArg Prod.fst hz
  have h2 : G.map _ (CommAlgCat.ofHom (AlgHom.snd V K K)) z = 0 := congrArg Prod.snd hz
  have hz0 : G.d _ _ z = 0 := by
    refine ((hG (n + 1 + 1)).bijective_prod K K).1 (Prod.ext ?_ ?_)
    · refine (G.d_map (n + 1) (CommAlgCat.ofHom (AlgHom.fst V K K)) z).symm.trans ?_
      exact (congrArg (G.d _ _) h1).trans (hy.trans (map_zero (G.map _ _)).symm)
    · refine (G.d_map (n + 1) (CommAlgCat.ofHom (AlgHom.snd V K K)) z).symm.trans ?_
      exact (congrArg (G.d _ _) h2).trans ((map_zero _).trans (map_zero (G.map _ _)).symm)
  obtain ⟨w, v, hw, hv⟩ := isEquivAt_includeRight hB n 0 (G.map _ (CommAlgCat.ofHom k) z)
    (map_zero _) (by rw [map_zero, G.d_map, hz0, map_zero])
  refine ⟨w, hw, fun φ => ?_⟩
  let ψ : K ⊗[V] B →ₐ[V] K := lift (.id V K) φ fun _ _ => .all _ _
  have hψ : ψ.comp ι = φ := by
    ext
    simp [ψ, ι]
  have h3 : G.d n _ (G.map _ (CommAlgCat.ofHom ψ) v) =
      G.map _ (CommAlgCat.ofHom φ) w - G.map _ (CommAlgCat.ofHom (ψ.comp k)) z := by
    rw [G.d_map, ← sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add.1 hv), map_sub, ← G.map_comp,
      ← G.map_comp, ← hψ]
    rfl
  have hψK (a : K) : ψ (algebraMap K _ a) = a := by
    change ψ (a ⊗ₜ 1) = a
    simp [ψ]
  have h4 (p : K × K) : ψ (k p) = p.1 * φ b + p.2 * (1 - φ b) := by
    have h5 : ψ e = φ b := DFunLike.congr_fun hψ b
    change ψ (algebraMap K _ p.1 * e + algebraMap K _ p.2 * (1 - e)) = _
    rw [map_add, map_mul, map_mul, map_sub, map_one, hψK, hψK, h5]
  constructor
  · intro hφ
    have h5 : ψ.comp k = AlgHom.fst V K K := AlgHom.ext fun p => (h4 p).trans (by simp [hφ])
    exact ⟨_, h3.trans (by rw [h5, h1])⟩
  · intro hφ
    have h5 : ψ.comp k = AlgHom.snd V K K := AlgHom.ext fun p => (h4 p).trans (by simp [hφ])
    exact ⟨_, h3.trans (by rw [h5, h2, sub_zero])⟩

variable [IsDomain V] [IsAlgClosed (FractionRing V)] [Algebra.WeaklyEtale V B]

/-- A class that is zero at every point of the generic fibre is zero. -/
theorem exists_d_eq_of_forall_map {x : G.obj (n + 1) (.of V B)} (hx : G.d _ _ x = 0)
    (h : ∀ φ : B →ₐ[V] FractionRing V, ∃ y, G.d n _ y = G.map _ (CommAlgCat.ofHom φ) x) :
    ∃ y, G.d n _ y = x := by
  let ι : B →ₐ[V] FractionRing V ⊗[V] B := includeRight
  obtain ⟨y, hy⟩ := exists_d_eq_of_forall_isBoundaryAlong (K := FractionRing V) hG
    (x := G.map _ (CommAlgCat.ofHom ι) x) fun φ => by
      obtain ⟨y, hy⟩ := h ((φ.restrictScalars V).comp ι)
      exact ⟨y, hy.trans (G.map_comp _ (CommAlgCat.ofHom ι) _ x)⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨w, -, hw, -⟩ := isEquivAt_includeRight hB n x y hx hy.symm
  exact ⟨w, hw⟩

/-- Classes are locally constant functions of the point. -/
theorem exists_isIdempotentElem_map [IsIntegrallyClosed V] {x : G.obj (n + 1) (.of V B)}
    (hx : G.d _ _ x = 0) (φ : B →ₐ[V] FractionRing V) : ∃ b : B, IsIdempotentElem b ∧ φ b = 1 ∧
      ∀ ψ : B →ₐ[V] FractionRing V, ψ b = 1 →
        ∃ y, G.d n _ y = G.map _ (CommAlgCat.ofHom ψ) x - G.map _ (CommAlgCat.ofHom φ) x := by
  let K := FractionRing V
  let ι : B →ₐ[V] K ⊗[V] B := includeRight
  obtain ⟨x₀, -, hx₀⟩ := exists_map_eq hG hB (y := G.map _ (CommAlgCat.ofHom φ) x)
    (by rw [G.d_map, hx, map_zero]) (.one (M := B))
  let e (ψ : B →ₐ[V] K) : K ⊗[V] B →ₐ[K] K := lift (.id K K) ψ fun _ _ => .all _ _
  have he (ψ : B →ₐ[V] K) (c : B) : e ψ (ι c) = ψ c := by simp [e, ι]
  have hx₁ (ψ : B →ₐ[V] K) : G.map _ (CommAlgCat.ofHom ((e ψ).restrictScalars V))
      (G.map _ (CommAlgCat.ofHom ι) (x - x₀)) =
        G.map _ (CommAlgCat.ofHom ψ) x - G.map _ (CommAlgCat.ofHom ψ) x₀ := by
    rw [← G.map_comp, ← CommAlgCat.ofHom_comp, map_sub]
    congr <;> exact AlgHom.ext (he ψ)
  obtain ⟨z, hz⟩ := (hx₀ φ).1 (map_one φ)
  obtain ⟨a, ha, ha0, h2⟩ := exists_isIdempotentElem_isBoundaryAlong hG
    (x := G.map _ (CommAlgCat.ofHom ι) (x - x₀)) (e φ)
    ⟨-z, by rw [hx₁, map_neg, hz, neg_sub]⟩
  obtain ⟨b, hba⟩ := WeaklyEtale.exists_one_tmul_eq ha.one_sub
  have hba : ι b = 1 - a := hba
  have hb (ψ : B →ₐ[V] K) : ψ b = 1 - e ψ a := by
    rw [← he, hba, map_sub, map_one]
  refine ⟨b, ?_, by rw [hb, ha0, sub_zero], fun ψ hψ => ?_⟩
  · refine includeRight_injective (IsFractionRing.injective V K) ((map_mul ι b b).trans ?_)
    rw [hba]
    exact ha.one_sub
  · obtain ⟨y, hy⟩ := h2.of_apply_eq_zero (f := (e ψ).restrictScalars V) (by
      rw [hb] at hψ
      exact sub_eq_self.1 hψ)
    obtain ⟨z, hz⟩ := (hx₀ ψ).1 (map_one ψ)
    exact ⟨y + z, by rw [map_add, hy, hz, hx₁, sub_add_sub_cancel]⟩

end ComparisonTheorems.GeometricCanonicalBasis
