import Canon.Lemmas.GeometricCanonicalBasis.ClosedCondition
import Canon.Lemmas.GeometricCanonicalBasis.LineAction

/-!
# Gysin maps of homomorphisms between lines

Let `b` be a homomorphism between two lines on an affine scheme `X`. Outside the closed subscheme
`Z` of its zeros the lines are isomorphic. So the difference of their classes acts on the direct
image of the constant sheaf of `X` through the restriction to `Z`.

## Main results

* `exists_inverse_of_iSup_basicOpen`: a homomorphism without zeros is an isomorphism.
* `LineClass.IsInvariant.exists_gysin`: the Gysin map.
* `LineClass.IsInvariant.exists_gysin_pow`: the Gysin map of several homomorphisms.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Fractions with the denominators `s i` that agree come from a function if the `s i` have no
common zero. -/
theorem exists_mul_eq {X : Scheme.{u}} {ι : Type*} {s r : ι → Γ(X, ⊤)}
    (hs : ⨆ i, X.basicOpen (s i) = ⊤) (h : ∀ i j, r i * s j = r j * s i) :
    ∃ v : Γ(X, ⊤), ∀ i, v * s i = r i := by
  have key {R : Type u} [CommRing R] {r r' s s' t : R} (e : t * s' = 1) (e' : r * s' = r' * s) :
      r' * t * s = r := by
    linear_combination r * e - t * e'
  let ρ (V : X.Opens) : Γ(X, ⊤) →+* Γ(X, V) := (X.presheaf.map (homOfLE le_top).op).hom
  have hρ {V W : X.Opens} (e : V ≤ W) (x : Γ(X, ⊤)) :
      X.presheaf.map (homOfLE e).op (ρ W x) = ρ V x :=
    (ConcreteCategory.congr_hom (X.presheaf.map_comp _ _) x).symm
  have hu (i : ι) : IsUnit (ρ (X.basicOpen (s i)) (s i)) :=
    RingedSpace.isUnit_res_basicOpen X.toRingedSpace (s i)
  choose t ht using fun i => (hu i).exists_left_inv
  have h' (V : X.Opens) (i j : ι) : ρ V (r i) * ρ V (s j) = ρ V (r j) * ρ V (s i) := by
    rw [← map_mul, h, map_mul]
  have h₁ {i : ι} {V : X.Opens} (e : V ≤ X.basicOpen (s i)) :
      X.presheaf.map (homOfLE e).op (ρ _ (r i) * t i) * ρ V (s i) = ρ V (r i) := by
    rw [map_mul, hρ, mul_assoc, ← hρ e (s i), ← map_mul, ht, map_one, mul_one]
  obtain ⟨v, hv, -⟩ := X.sheaf.existsUnique_gluing' (fun i => X.basicOpen (s i)) ⊤
    (fun i => homOfLE le_top) hs.ge (fun i => ρ _ (r i) * t i) fun i j => by
      have e₁ : X.basicOpen (s i) ⊓ X.basicOpen (s j) ≤ X.basicOpen (s i) := inf_le_left
      have e₂ : X.basicOpen (s i) ⊓ X.basicOpen (s j) ≤ X.basicOpen (s j) := inf_le_right
      have h₂ : IsUnit (ρ (X.basicOpen (s i) ⊓ X.basicOpen (s j)) (s i * s j)) := by
        rw [map_mul, ← hρ e₁, ← hρ e₂ (s j)]
        exact ((hu i).map (X.presheaf.map (homOfLE e₁).op).hom).mul
          ((hu j).map (X.presheaf.map (homOfLE e₂).op).hom)
      refine h₂.mul_right_cancel ?_
      rw [map_mul]
      exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (h₁ e₁)).trans
        ((h' _ i j).trans ((congrArg (· * _) (h₁ e₂).symm).trans
          ((mul_assoc _ _ _).trans (congrArg (_ * ·) (mul_comm _ _))))))
  refine ⟨v, fun i => X.sheaf.eq_of_locally_eq' (fun i => X.basicOpen (s i)) ⊤
    (fun i => homOfLE le_top) hs.ge _ _ fun j => ?_⟩
  exact (map_mul _ _ _).trans ((congrArg (· * _) (hv j)).trans (key (ht j) (h' _ i j)))

/-- The common zeros of finitely many functions on an affine scheme. -/
theorem exists_isClosedImmersion_isCompl {X : Scheme.{u}} [IsAffine X] {σ : Type*} [Finite σ]
    (s : σ → Γ(X, ⊤)) : ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsClosedImmersion i ∧ IsAffine Z ∧
      (∀ a, i.appTop (s a) = 0) ∧
      IsCompl (Set.range i) (Set.range (⨆ a, X.basicOpen (s a)).ι) ∧
      QuasiCompact (⨆ a, X.basicOpen (s a)).ι := by
  obtain ⟨Z, i, hi, h⟩ := (isClosedCondition_forall fun a =>
    isClosedCondition_eq (s a) 0).exists_isClosedImmersion
  have h₀ (a : σ) : i.appTop (s a) = 0 :=
    ((h Z i).1 ⟨𝟙 Z, Category.id_comp i⟩ a).trans (map_zero _)
  refine ⟨Z, i, hi, isAffine_of_isAffineHom i, h₀, ?_, ?_⟩
  · rw [Scheme.Opens.range_ι, isCompl_iff, Set.disjoint_left, codisjoint_iff_le_sup]
    refine ⟨?_, fun x _ => ?_⟩
    · rintro _ ⟨z, rfl⟩ ha
      obtain ⟨a, ha⟩ := Opens.mem_iSup.1 ha
      have h₁ : z ∈ i ⁻¹ᵁ X.basicOpen (s a) := ha
      rw [Scheme.preimage_basicOpen_top, h₀, Scheme.basicOpen_zero] at h₁
      exact h₁
    · by_cases hx : ∃ a, x ∈ X.basicOpen (s a)
      · exact Or.inr (Opens.mem_iSup.2 hx)
      · obtain ⟨g, hg⟩ := (h _ (X.fromSpecResidueField x)).2 fun a => by
          refine Eq.trans ?_ (map_zero _).symm
          refine (basicOpen_eq_bot_iff _).1 ?_
          refine (Scheme.preimage_basicOpen_top _ _).symm.trans (Opens.ext ?_)
          refine Set.eq_empty_of_forall_notMem fun y hy => hx ⟨a, ?_⟩
          rw [← X.fromSpecResidueField_apply x y]
          exact hy
        obtain ⟨y⟩ : Nonempty (Spec (X.residueField x)) := inferInstance
        exact Or.inl ⟨g y, by rw [← Scheme.Hom.comp_apply, hg, X.fromSpecResidueField_apply]⟩
  · rw [quasiCompact_iff_compactSpace]
    refine isCompact_iff_compactSpace.1 ?_
    rw [Opens.coe_iSup]
    exact isCompact_iUnion fun a => isCompact_basicOpen X isCompact_univ (s a)

/-- A homomorphism between two lines that does not vanish at any point is an isomorphism. -/
theorem exists_inverse_of_iSup_basicOpen {X : Scheme.{u}} {ι : Type*} [Fintype ι]
    {f g b : Matrix ι ι Γ(X, ⊤)} (hf : IsLine f) (hg : IsLine g) (h : g * b * f = b)
    (hb : ⨆ p : ι × ι, X.basicOpen (b p.1 p.2) = ⊤) :
    ∃ a : Matrix ι ι Γ(X, ⊤), a * b = f ∧ b * a = g := by
  have key (i j p q p' q') : f i q * g p j * b p' q' = f i q' * g p' j * b p q := by
    have hb' (p q) : b p q = ∑ d, ∑ c, g p c * b c d * f d q := by
      conv_lhs => rw [← h, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [hb' p' q', hb' p q, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    linear_combination g p j * g p' c * b c d * hf.hasRankLEOne i d q q' +
      f i q' * f d q * b c d * hg.hasRankLEOne p p' j c
  choose a ha using fun i j => exists_mul_eq hb (r := fun p => f i p.2 * g p.1 j) fun p p' =>
    key i j p.1 p.2 p'.1 p'.2
  refine ⟨.of a, Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
  · rw [Matrix.mul_apply]
    exact (Finset.sum_congr rfl fun c _ => ha i c (c, j)).trans ((Finset.mul_sum _ _ _).symm.trans
      ((congrArg (f i j * ·) hg.trace_eq).trans (mul_one _)))
  · rw [Matrix.mul_apply]
    exact (Finset.sum_congr rfl fun c _ => (mul_comm _ _).trans (ha c j (i, c))).trans
      ((Finset.sum_mul _ _ _).symm.trans ((congrArg (· * g i j) hf.trace_eq).trans (one_mul _)))

attribute [local instance] HasDerivedCategory.standard

open AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {ι : Type} [Fintype ι] {c : LineClass ℓ k ι}

namespace LineClass

/-- Two lines have the same class if there is a homomorphism between them without zeros. -/
theorem IsInvariant.cls_eq (hc : c.IsInvariant) {X : Scheme.{u}} (t : X ⟶ Spec (.of k))
    {f g b : Matrix ι ι Γ(X, ⊤)} (hf : IsLine f) (hg : IsLine g) (h : g * b * f = b)
    (hb : ⨆ p : ι × ι, X.basicOpen (b p.1 p.2) = ⊤) : c.cls t f = c.cls t g := by
  obtain ⟨a, ha, ha'⟩ := exists_inverse_of_iSup_basicOpen hf hg h hb
  have h₁ := hc t f b a hf (by rw [Matrix.mul_assoc, ha, hf.mul_self])
  rwa [← h, Matrix.mul_assoc (g * b), hf.mul_self, h, ha', eq_comm] at h₁

variable {S X : Scheme.{u}} [IsAffine X] (t : X ⟶ Spec (.of k)) {n : ℕ}

/-- **The Gysin map of the zeros of a homomorphism between two lines.** -/
theorem IsInvariant.exists_gysin (hc : c.IsInvariant) {f g b : Matrix ι ι Γ(X, ⊤)} (hf : IsLine f)
    (hg : IsLine g) (h : g * b * f = b) : ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsAffine Z ∧
      b.map i.appTop = 0 ∧ ∀ {p : X ⟶ S} {q : Z ⟶ S} (w : i ≫ p = q),
        ∃ γ : ShiftedHom (direct ℓ q) (direct ℓ p) (2 : ℤ),
          directMap i w ≫ γ =
            (c.cls t f).map (pushforward ℓ p) - (c.cls t g).map (pushforward ℓ p) := by
  obtain ⟨Z, i, hi, hZ, h₀, hZ', hU⟩ := exists_isClosedImmersion_isCompl fun p : ι × ι => b p.1 p.2
  refine ⟨Z, i, hZ, Matrix.ext fun p q => h₀ (p, q), fun {p q} w => ?_⟩
  have h₁ : (c.cls t f).map (pushforward ℓ p) - (c.cls t g).map (pushforward ℓ p) =
      (c.cls t f - c.cls t g).map (pushforward ℓ p) := by
    simp [ShiftedHom.map, Functor.map_sub]
  rw [h₁]
  refine exists_directMap_comp_eq hZ' w ?_
  rw [pullbackClass_sub, c.pullbackClass_cls _ _ hf, c.pullbackClass_cls _ _ hg, sub_eq_zero]
  let j := (⨆ p : ι × ι, X.basicOpen (b p.1 p.2)).ι
  refine hc.cls_eq _ (hf.map _) (hg.map _) (b := b.map j.appTop.hom) ?_ ?_
  · rw [← Matrix.map_mul, ← Matrix.map_mul, h]
  · refine Eq.trans ?_ (Scheme.Opens.ι_preimage_self _)
    rw [Scheme.Hom.preimage_iSup]
    exact iSup_congr fun p => (Scheme.preimage_basicOpen_top j _).symm

/-- The Gysin map of the zeros of several homomorphisms between two lines, on polynomials in the
classes of lines. -/
theorem IsInvariant.exists_gysin_pow (hc : c.IsInvariant) {X : Scheme.{u}} [IsAffine X]
    (t : X ⟶ Spec (.of k)) {f : Fin n → Matrix ι ι Γ(X, ⊤)} (hf : ∀ r, IsLine (f r)) (a a' : Fin n)
    {q : ℕ} {b : Fin q → Matrix ι ι Γ(X, ⊤)} (hb : ∀ j, f a' * b j * f a = b j) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X), (∀ j, (b j).map i.appTop = 0) ∧
      ∀ {p : X ⟶ S} {p' : Z ⟶ S} (_ : i ≫ p = p'),
        ∃ γ : ShiftedHom (direct ℓ p') (direct ℓ p) (2 * q : ℤ),
          ∀ P (m m' : ℤ) (e : 2 * q + m = m'),
            (c.lineAction (i ≫ t) p' (fun r => (f r).map i.appTop) P m).comp γ e =
              c.lineAction t p f ((MvPolynomial.X a - MvPolynomial.X a') ^ q * P) m' := by
  induction q generalizing X with
  | zero =>
    refine ⟨X, 𝟙 X, fun j => j.elim0, fun {p p'} w => ?_⟩
    obtain rfl : p = p' := by rw [← w, Category.id_comp]
    refine ⟨ShiftedHom.mk₀ _ (by simp) (𝟙 _), fun P m m' e => ?_⟩
    obtain rfl : m = m' := by simpa using e
    rw [ShiftedHom.comp_mk₀_id, pow_zero, one_mul, Category.id_comp]
    rfl
  | succ q ih =>
    obtain ⟨Z, i, hZ, h₀, h⟩ := hc.exists_gysin (S := S) t (hf a) (hf a') (hb 0)
    obtain ⟨Z', i', h₀', h'⟩ := ih (i ≫ t) (fun r => (hf r).map i.appTop.hom)
      (b := fun j => (b j.succ).map i.appTop.hom) fun j => by
        rw [← Matrix.map_mul, ← Matrix.map_mul, hb]
    refine ⟨Z', i' ≫ i, fun j => ?_, fun {p p'} w => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact (congrArg (Matrix.map · i'.appTop) h₀).trans (Matrix.map_zero _ (map_zero _))
      · exact h₀' j
    · obtain ⟨γ, hγ⟩ := h (p := p) rfl
      obtain ⟨γ', hγ'⟩ := h' (p := i ≫ p) (p' := p') (by rw [← w, Category.assoc])
      refine ⟨γ'.comp γ (by push_cast; ring), fun P m m' e => ?_⟩
      push_cast at e
      have h₁ : (c.lineAction ((i' ≫ i) ≫ t) p' (fun r => (f r).map (i' ≫ i).appTop) P m).comp γ'
          rfl = c.lineAction (i ≫ t) (i ≫ p) (fun r => (f r).map i.appTop.hom)
            ((MvPolynomial.X a - MvPolynomial.X a') ^ q * P) (2 * q + m) := by
        rw [← hγ' P m _ rfl, Category.assoc]
        rfl
      rw [← ShiftedHom.comp_assoc _ _ _ rfl _ (by omega), h₁,
        ← c.lineAction_directMap t p f i rfl hf, ← ShiftedHom.comp_mk₀ _ 0 rfl,
        ShiftedHom.comp_assoc _ _ _ (zero_add _) (add_zero 2) (by omega), ShiftedHom.mk₀_comp,
        hγ.trans (sub_eq_add_neg _ _), ShiftedHom.comp_add, ShiftedHom.comp_neg, lineAction_comp,
        lineAction_comp, ← sub_eq_add_neg, ← Pi.sub_apply, ← map_sub, ← sub_mul, ← mul_assoc,
        ← pow_succ']

end LineClass

end ComparisonTheorems.GeometricCanonicalBasis
