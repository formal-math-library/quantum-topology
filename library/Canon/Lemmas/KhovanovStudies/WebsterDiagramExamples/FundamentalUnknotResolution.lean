import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.FundamentalUnknotCup
import Canon.Lemmas.FloerLinks.Webster.DerivedShift
import Canon.Lemmas.FloerLinks.Webster.BelowBounded
import Canon.Lemmas.KhovanovStudies.WebsterDerived.ProjectiveValue

/-!
# The resolution of the simple module without a loop

Over a two-step block the simple module at the idempotent `e`, spanned by an element of degree
`0` that the arrow `a` kills, has the resolution `A e → A f → A e` by right multiplications with
`b` and with `a`, whose terms are shifted by the degrees of the arrows.

## Main definitions

* `KhovanovStudies.WebsterDiagram.threeTerm`: a complex in the degrees `-2`, `-1`, `0`.

## Main results

* `KhovanovStudies.WebsterDiagram.exists_simple_resolution`: the resolution.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace KhovanovStudies.WebsterDiagram

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open FloerLinks.Webster (IsProjectiveCplx projObj projElem projVal projVal_mul_idem
  projElem_projVal scaledComplexes_of_isZero projective_gradingShift_obj)
open TensorProductAlgebra (idem idem_mem_grading)
open WebsterDerived (isZero_fdZero)

section Coordinates

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  {P Pe Pf M : (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory}

/-- A coordinate that makes a graded module the left ideal `A e`. -/
structure IsIdealCoord (e : A) (v : P.obj →ₗ[A] A) : Prop where
  /-- The coordinate determines the element. -/
  injective : Function.Injective v
  /-- The coordinates are fixed by `e` from the right. -/
  mul_eq : ∀ x, v x * e = v x
  /-- The coordinate keeps the degree. -/
  mem : ∀ {n x}, x ∈ P.obj.deg n → v x ∈ 𝒜 n
  /-- Every element fixed by `e` from the right is a coordinate. -/
  surjective : ∀ {y}, y * e = y → ∃ x, v x = y
  /-- A homogeneous one is the coordinate of an element of its degree. -/
  surjective_deg : ∀ {n y}, y ∈ 𝒜 n → y * e = y → ∃ x ∈ P.obj.deg n, v x = y

/-- The map out of a shifted left ideal given by an element of the degree of the shift. -/
def coordMap {e : A} {v : P.obj →ₗ[A] A} (hv : IsIdealCoord e v) {m : M.obj} {a : ℤ}
    (hm : m ∈ M.obj.deg a) : (GradedModuleCatB.finiteShift a).obj P ⟶ M :=
  ObjectProperty.homMk (GradedModuleCatB.ofLinearMap ((LinearMap.toSpanSingleton A M.obj m).comp v)
    fun n x hx => by
      have h := M.obj.smul_mem (hv.mem (n := n - a) hx) hm
      rwa [sub_add_cancel] at h)

variable (T : WebsterCapValue.TwoStep k A)

omit [GradedAlgebra 𝒜] in
/-- An element fixed by `e` from the right is a combination of `e` and `a`. -/
theorem exists_eq_of_mul_e {y : A} (hy : y * T.e = y) :
    ∃ α β : k, y = α • T.e + β • T.a := by
  obtain ⟨α, β, γ, δ, ε, rfl⟩ := T.spans y
  refine ⟨α, β, hy.symm.trans ?_⟩
  have hbe : T.b * T.e = 0 := by rw [← T.b_f, mul_assoc, T.f_e, mul_zero]
  simp only [add_mul, smul_mul_assoc, T.e_e, T.a_e, hbe, T.f_e, mul_assoc, mul_zero, smul_zero,
    add_zero]

omit [GradedAlgebra 𝒜] in
/-- An element fixed by `f` from the right is a combination of `b`, `f` and the loop. -/
theorem exists_eq_of_mul_f {y : A} (hy : y * T.f = y) :
    ∃ γ δ ε : k, y = γ • T.b + δ • T.f + ε • (T.a * T.b) := by
  obtain ⟨α, β, γ, δ, ε, rfl⟩ := T.spans y
  refine ⟨γ, δ, ε, hy.symm.trans ?_⟩
  have haf : T.a * T.f = 0 := by rw [← T.a_e, mul_assoc, T.e_f, mul_zero]
  simp only [add_mul, smul_mul_assoc, T.e_f, haf, T.b_f, T.f_f, mul_assoc, smul_zero, zero_add]

/-- **The maps of the resolution.** For a module spanned by an element of degree `0` that `e`
fixes and `a` kills, right multiplications with `b` and `a` and the map onto the module form an
exact sequence. -/
theorem exists_exact_maps {ve : Pe.obj →ₗ[A] A} (hve : IsIdealCoord T.e ve)
    {vf : Pf.obj →ₗ[A] A} (hvf : IsIdealCoord T.f vf) {d : ℤ} (ha : T.a ∈ 𝒜 d) (hb : T.b ∈ 𝒜 d)
    {x : M.obj} (hx : x ∈ M.obj.deg 0) (hex : T.e • x = x) (hx0 : x ≠ 0) (hax : T.a • x = 0)
    (hspan : ∀ n, ∃ y : A, y • x = n) :
    ∃ (d₂ : (GradedModuleCatB.finiteShift (d + d)).obj Pe ⟶
        (GradedModuleCatB.finiteShift d).obj Pf)
      (d₁ : (GradedModuleCatB.finiteShift d).obj Pf ⟶ (GradedModuleCatB.finiteShift 0).obj Pe)
      (g : (GradedModuleCatB.finiteShift 0).obj Pe ⟶ M),
      d₂ ≫ d₁ = 0 ∧ d₁ ≫ g = 0 ∧ Function.Surjective g.hom.1 ∧
        (∀ z, g.hom.1 z = 0 → ∃ z', d₁.hom.1 z' = z) ∧
          (∀ z, d₁.hom.1 z = 0 → ∃ z', d₂.hom.1 z' = z) ∧ ∀ z, d₂.hom.1 z = 0 → z = 0 := by
  obtain ⟨ea, hea, hvea⟩ := hve.surjective_deg ha T.a_e
  obtain ⟨fb, hfb, hvfb⟩ := hvf.surjective_deg hb T.b_f
  have hea' : ea ∈ ((GradedModuleCatB.finiteShift 0).obj Pe).obj.deg d := by
    show ea ∈ Pe.obj.deg (d - 0)
    rwa [sub_zero]
  have hfb' : fb ∈ ((GradedModuleCatB.finiteShift d).obj Pf).obj.deg (d + d) := by
    show fb ∈ Pf.obj.deg (d + d - d)
    rwa [add_sub_cancel_right]
  have hd₁ : ∀ z : Pf.obj, ve (vf z • ea) = vf z * T.a := fun z => by
    rw [map_smul, smul_eq_mul, hvea]
  have hd₂ : ∀ z : Pe.obj, vf (ve z • fb) = ve z * T.b := fun z => by
    rw [map_smul, smul_eq_mul, hvfb]
  have hscalar : ∀ (α : k) (m : M.obj), (α • (1 : A)) • m = 0 → α ≠ 0 → m = 0 := fun α m h hα => by
    have h' : ((α⁻¹ • (1 : A)) * (α • (1 : A))) • m = 0 := by rw [mul_smul, h, smul_zero]
    rwa [smul_one_mul, smul_smul, inv_mul_cancel₀ hα, one_smul, one_smul] at h'
  have ha0 : T.a ≠ 0 := fun h => by
    simpa using (T.indep 0 1 (by rw [h, zero_mul, smul_zero, zero_smul, add_zero])).2
  refine ⟨coordMap hve hfb', coordMap hvf hea', coordMap hve hx,
    ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun z => hve.injective ?_),
    ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun z => ?_), fun n => ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz => hve.injective ?_⟩
  · obtain ⟨z, rfl⟩ : ∃ z' : Pe.obj, z' = z := ⟨z, rfl⟩
    show ve (vf (ve z • fb) • ea) = ve 0
    rw [hd₁, hd₂, mul_assoc, T.b_a, mul_zero, map_zero]
  · obtain ⟨z, rfl⟩ : ∃ z' : Pf.obj, z' = z := ⟨z, rfl⟩
    show ve (vf z • ea) • x = 0
    rw [hd₁, mul_smul, hax, smul_zero]
  · obtain ⟨y, rfl⟩ := hspan n
    obtain ⟨z, hz⟩ := hve.surjective (y := y * T.e) (by rw [mul_assoc, T.e_e])
    refine ⟨z, ?_⟩
    show ve z • x = y • x
    rw [hz, mul_smul, hex]
  · obtain ⟨z, rfl⟩ : ∃ z' : Pe.obj, z' = z := ⟨z, rfl⟩
    obtain ⟨α, β, hy⟩ := exists_eq_of_mul_e T (hve.mul_eq z)
    replace hz : ve z • x = 0 := hz
    have hα : α = 0 := by
      by_contra hα
      refine hx0 (hscalar α x ?_ hα)
      rwa [hy, add_smul, ← smul_one_mul β T.a, mul_smul, hax, smul_zero, add_zero,
        ← smul_one_mul α T.e, mul_smul, hex] at hz
    obtain ⟨z', hz'⟩ := hvf.surjective (y := β • T.f) (by rw [smul_mul_assoc, T.f_f])
    refine ⟨z', hve.injective ?_⟩
    show ve (vf z' • ea) = ve z
    rw [hd₁, hz', hy, hα, zero_smul, zero_add, smul_mul_assoc, T.f_a]
  · obtain ⟨z, rfl⟩ : ∃ z' : Pf.obj, z' = z := ⟨z, rfl⟩
    obtain ⟨γ, δ, ε, hy⟩ := exists_eq_of_mul_f T (hvf.mul_eq z)
    replace hz : vf z • ea = 0 := hz
    have h : vf z * T.a = 0 := by rw [← hd₁, hz, map_zero]
    have hδ : δ = 0 := by
      rw [hy] at h
      simp only [add_mul, smul_mul_assoc, T.b_a, T.f_a, mul_assoc, mul_zero, smul_zero, zero_add,
        add_zero] at h
      exact (smul_eq_zero.1 h).resolve_right ha0
    obtain ⟨z', hz'⟩ := hve.surjective (y := γ • T.e + ε • T.a) (by
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, T.e_e, T.a_e])
    refine ⟨z', hvf.injective ?_⟩
    show vf (ve z' • fb) = vf z
    rw [hd₂, hz', hy, hδ, zero_smul, add_zero, add_mul, smul_mul_assoc, smul_mul_assoc, T.e_b]
  · obtain ⟨z, rfl⟩ : ∃ z' : Pe.obj, z' = z := ⟨z, rfl⟩
    obtain ⟨α, β, hy⟩ := exists_eq_of_mul_e T (hve.mul_eq z)
    replace hz : ve z • fb = 0 := hz
    have h : ve z * T.b = 0 := by rw [← hd₂, hz, map_zero]
    rw [hy, add_mul, smul_mul_assoc, smul_mul_assoc, T.e_b] at h
    obtain ⟨hα, hβ⟩ := T.indep α β h
    rw [hy, hα, hβ, zero_smul, zero_smul, add_zero]
    exact (map_zero ve).symm

end Coordinates

variable {I k : Type u} {C : CartanDatum I} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {D : ℕ} [Fact (IsParameterPolynomials C Q)] {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- The coordinate of the projective module of a triple, as a linear map. -/
def projCoord (t : StendhalTriple ls ν) :
    (projObj C Q D t).obj.carrier →ₗ[TensorProductAlgebra Q ls ν] TensorProductAlgebra Q ls ν where
  toFun x := projVal x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- It makes that module the left ideal of the idempotent of the triple. -/
theorem isIdealCoord_projCoord (t : StendhalTriple ls ν) :
    IsIdealCoord (P := projObj C Q D t) (idem Q ls t) (projCoord (C := C) (D := D) t) where
  injective x y h := by
    rw [← projElem_projVal x, ← projElem_projVal y]
    exact congrArg (projElem t) h
  mul_eq x := projVal_mul_idem x
  mem {n x} hx := by
    have h := hx ()
    rwa [sub_zero] at h
  surjective {y} hy := ⟨projElem t y, hy⟩
  surjective_deg {n y} hy hye := ⟨projElem t y, fun _ => by
    show y * idem Q ls t ∈ grading C Q D ls ν (n - 0)
    rw [sub_zero, hye]
    exact hy, hye⟩

section ThreeTerm

variable {X₂ X₁ X₀ : Mod C Q D ls ν} (d₂ : X₂ ⟶ X₁) (d₁ : X₁ ⟶ X₀) (w : d₂ ≫ d₁ = 0)

/-- The terms of a complex in the degrees `-2`, `-1`, `0`. -/
def threeTermX (X₂ X₁ X₀ : Mod C Q D ls ν) : ℤ → Mod C Q D ls ν
  | .negSucc 1 => X₂
  | .negSucc 0 => X₁
  | .ofNat 0 => X₀
  | _ => GradedModuleCatB.fdZero k _

/-- Its differentials. -/
def threeTermD : ∀ p, threeTermX X₂ X₁ X₀ p ⟶ threeTermX X₂ X₁ X₀ (p + 1)
  | .negSucc 1 => d₂
  | .negSucc 0 => d₁
  | _ => 0

omit w in
/-- Outside those degrees its terms are zero. -/
theorem isZero_threeTermX : ∀ {p : ℤ}, p ≠ -2 → p ≠ -1 → p ≠ 0 →
    IsZero (threeTermX X₂ X₁ X₀ p)
  | .negSucc 1, h, _, _ => absurd rfl h
  | .negSucc 0, _, h, _ => absurd rfl h
  | .ofNat 0, _, _, h => absurd rfl h
  | .negSucc (_ + 2), _, _, _ => isZero_fdZero
  | .ofNat (_ + 1), _, _, _ => isZero_fdZero

include w in
/-- Its differentials compose to zero. -/
theorem threeTermD_comp : ∀ p, threeTermD d₂ d₁ p ≫ threeTermD d₂ d₁ (p + 1) = 0
  | .negSucc 1 => w
  | .negSucc 0 => comp_zero
  | .negSucc (_ + 2) => zero_comp
  | .ofNat _ => zero_comp

/-- A complex in the degrees `-2`, `-1`, `0`. -/
def threeTerm : Cplx C Q D ls ν :=
  ⟨CochainComplex.of (threeTermX X₂ X₁ X₀) (threeTermD d₂ d₁) (threeTermD_comp d₂ d₁ w),
    scaledComplexes_of_isZero _ (-2) 1 fun _ hp =>
      isZero_threeTermX (by omega) (by omega) (by omega)⟩

variable (K : Cplx C Q D ls ν) (g : X₀ ⟶ K.obj.X 0)

/-- The components of a map to a complex given in degree `0`. -/
def augmentF : ∀ p, threeTermX X₂ X₁ X₀ p ⟶ K.obj.X p
  | .ofNat 0 => g
  | _ => 0

/-- The map to a complex without other terms given in degree `0`. -/
def augment (hK : ∀ p, p ≠ 0 → IsZero (K.obj.X p)) (hg : d₁ ≫ g = 0) : threeTerm d₂ d₁ w ⟶ K :=
  ObjectProperty.homMk
    { f := augmentF K g
      comm' := fun p q hpq => by
        obtain rfl : p + 1 = q := hpq
        by_cases hp : p = -1
        · subst hp
          have e : (threeTerm d₂ d₁ w).obj.d (-1) (-1 + 1) = threeTermD d₂ d₁ (-1) :=
            CochainComplex.of_d (threeTermX X₂ X₁ X₀) (threeTermD d₂ d₁) _
          exact zero_comp.trans ((congrArg (· ≫ augmentF K g (-1 + 1)) e).trans hg).symm
        · exact (hK (p + 1) (by omega)).eq_of_tgt _ _ }

/-- An augmented complex that is exact at every term gives a quasi-isomorphism. -/
theorem scaledQuasiIso_augment (hK : ∀ p, p ≠ 0 → IsZero (K.obj.X p)) (hg : d₁ ≫ g = 0)
    (hs : Function.Surjective g.hom.1) (h₀ : ∀ x, g.hom.1 x = 0 → ∃ y, d₁.hom.1 y = x)
    (h₁ : ∀ x, d₁.hom.1 x = 0 → ∃ y, d₂.hom.1 y = x) (h₂ : ∀ x, d₂.hom.1 x = 0 → x = 0) :
    scaledQuasiIso C Q D ls ν (augment d₂ d₁ w K g hK hg) := by
  let F := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν
  let S := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (threeTerm d₂ d₁ w).obj
  let T := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj
  show QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
    (augment d₂ d₁ w K g hK hg).hom)
  refine ⟨fun p => ?_⟩
  by_cases hp : p = 0
  · subst hp
    rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp),
      ShortComplex.quasiIso_iff_of_zeros' _
        ((F.map_isZero (isZero_threeTermX (X₂ := X₂) (X₁ := X₁) (X₀ := X₀) (p := 1)
          (by decide) (by decide) (by decide))).eq_of_tgt _ _)
        ((F.map_isZero (hK (-1) (by decide))).eq_of_src _ _)
        ((F.map_isZero (hK 1 (by decide))).eq_of_tgt _ _)]
    refine ⟨?_, (ModuleCat.epi_iff_surjective _).2 hs⟩
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨y, hy⟩ := h₀ x hx
    refine ⟨y, ?_⟩
    have e : (threeTerm d₂ d₁ w).obj.d (-1) (-1 + 1) = threeTermD d₂ d₁ (-1) :=
      CochainComplex.of_d (threeTermX X₂ X₁ X₀) (threeTermD d₂ d₁) _
    exact (DFunLike.congr_fun (congrArg (fun f => (F.map f).hom) e) y).trans hy
  have hT : T.ExactAt p := ShortComplex.exact_of_isZero_X₂ _ (F.map_isZero (hK p hp))
  rw [quasiIsoAt_iff_exactAt' _ p hT]
  by_cases h2 : p = -2
  · subst h2
    rw [HomologicalComplex.exactAt_iff' _ (-3) (-2) (-1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    refine ⟨0, (map_zero _).trans (h₂ x ?_).symm⟩
    have e : (threeTerm d₂ d₁ w).obj.d (-2) (-2 + 1) = threeTermD d₂ d₁ (-2) :=
      CochainComplex.of_d (threeTermX X₂ X₁ X₀) (threeTermD d₂ d₁) _
    exact (DFunLike.congr_fun (congrArg (fun f => (F.map f).hom) e) x).symm.trans hx
  by_cases h1 : p = -1
  · subst h1
    rw [HomologicalComplex.exactAt_iff' _ (-2) (-1) 0 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    have e : (threeTerm d₂ d₁ w).obj.d (-1) (-1 + 1) = threeTermD d₂ d₁ (-1) :=
      CochainComplex.of_d (threeTermX X₂ X₁ X₀) (threeTermD d₂ d₁) _
    have e' : (threeTerm d₂ d₁ w).obj.d (-2) (-2 + 1) = threeTermD d₂ d₁ (-2) :=
      CochainComplex.of_d (threeTermX X₂ X₁ X₀) (threeTermD d₂ d₁) _
    obtain ⟨y, hy⟩ := h₁ x
      ((DFunLike.congr_fun (congrArg (fun f => (F.map f).hom) e) x).symm.trans hx)
    exact ⟨y, (DFunLike.congr_fun (congrArg (fun f => (F.map f).hom) e') y).trans hy⟩
  exact ShortComplex.exact_of_isZero_X₂ _ (F.map_isZero (isZero_threeTermX h2 h1 hp))

end ThreeTerm

section Simple

variable (T : WebsterCapValue.TwoStep k (TensorProductAlgebra Q ls ν)) {te tf : StendhalTriple ls ν}

/-- **The resolution of the simple module at the idempotent without a loop.**  For a complex in
degree `0` whose term is spanned by an element of degree `0` fixed by `e` and killed by `a`, the
three projective modules `A e`, `A f`, `A e` give a quasi-isomorphism to it. -/
theorem exists_simple_resolution (hTe : T.e = idem Q ls te) (hTf : T.f = idem Q ls tf) {d : ℤ}
    (ha : T.a ∈ grading C Q D ls ν d) (hb : T.b ∈ grading C Q D ls ν d) {K : Cplx C Q D ls ν}
    (hK : ∀ p, p ≠ 0 → IsZero (K.obj.X p)) {x : (K.obj.X 0).obj} (hx : x ∈ (K.obj.X 0).obj.deg 0)
    (hex : T.e • x = x) (hx0 : x ≠ 0) (hax : T.a • x = 0)
    (hspan : ∀ n, ∃ y : TensorProductAlgebra Q ls ν, y • x = n) :
    ∃ R : Cplx C Q D ls ν, ∃ φ : R ⟶ K, scaledQuasiIso C Q D ls ν φ ∧ IsProjectiveCplx R ∧
      R.obj.X 0 = (gradingShift C Q D ls ν 0).obj (projObj C Q D te) ∧
      R.obj.X (-1) = (gradingShift C Q D ls ν d).obj (projObj C Q D tf) ∧
      R.obj.X (-2) = (gradingShift C Q D ls ν (d + d)).obj (projObj C Q D te) ∧
      ∀ p, p ≠ -2 → p ≠ -1 → p ≠ 0 → IsZero (R.obj.X p) := by
  obtain ⟨d₂, d₁, g, w, hg, hs, h₀, h₁, h₂⟩ := exists_exact_maps (M := K.obj.X 0) T
    (hTe ▸ isIdealCoord_projCoord (C := C) (D := D) te)
    (hTf ▸ isIdealCoord_projCoord (C := C) (D := D) tf) ha hb hx hex hx0 hax hspan
  refine ⟨threeTerm d₂ d₁ w, augment d₂ d₁ w K g hK hg,
    scaledQuasiIso_augment d₂ d₁ w K g hK hg hs h₀ h₁ h₂, fun p => ?_, rfl, rfl, rfl,
    fun p => isZero_threeTermX⟩
  have hP : ∀ (a : ℤ) (t : StendhalTriple ls ν),
      Projective ((gradingShift C Q D ls ν a).obj (projObj C Q D t)) := fun a t =>
    projective_gradingShift_obj C Q D ls ν a _ ((FloerLinks.Webster.projective_iff _).2
      (TensorProductAlgebra.projModule (form C D) (symmetrizer C D) Q ls t).property.2)
  show Projective (threeTermX _ _ _ p)
  rcases em (p = -2) with rfl | h2
  · exact hP _ _
  rcases em (p = -1) with rfl | h1
  · exact hP _ _
  rcases em (p = 0) with rfl | h0
  · exact hP _ _
  exact (isZero_threeTermX h2 h1 h0).projective

end Simple

end KhovanovStudies.WebsterDiagram
