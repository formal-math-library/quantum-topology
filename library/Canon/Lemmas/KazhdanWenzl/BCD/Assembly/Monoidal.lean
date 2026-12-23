import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Classical
import Canon.Lemmas.KazhdanWenzl.BCD.BoxSquare
import Canon.Lemmas.KazhdanWenzl.BCD.InvertibleTwist
import Canon.Lemmas.KazhdanWenzl.BCD.MonoidalInvariants
import Canon.Lemmas.Grothendieck.SimpleSpan
import Canon.Lemmas.TensorCat.Functor

/-!
# Tensor equivalent categories have eigenvalues in one orbit

For a classical ring: if a categorification with pairwise different eigenvalues is tensor
equivalent to another, the eigenvalues of the other are those of the first up to a common sign and
a common inversion. The equivalence induces an automorphism of the ring, which fixes two marks
and fixes the third up to an element `D` of order two.

* `TubaWenzl.orbit_of_isTensorEquivalent`: this statement, from the first clause of the
  classification, one labelling and the automorphisms of the ring.
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl

namespace TubaWenzl

universe w v u

/-- Iterated powers have as classes the powers of the class. -/
theorem mk_lpow {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C] [MonoidalCategory C]
    (X : C) : ∀ m, (GrothendieckRing.mk (lpow X m) : GrothendieckRing C) =
      GrothendieckRing.mk X ^ m
  | 0 => by rw [pow_zero]; exact GrothendieckRing.mk_unit
  | m + 1 => by rw [pow_succ, ← mk_lpow X m, ← GrothendieckRing.mk_tensor, lpow_succ]

/-- A monoidal equivalence induces an isomorphism of Grothendieck rings by its action on
objects, which matches the classes of simple objects. -/
theorem exists_ringEquiv_map {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C]
    [MonoidalCategory C] {D : Type u} [Category.{v} D] [Limits.HasZeroMorphisms D]
    [MonoidalCategory D] (F : C ⥤ D) [hF : F.Monoidal] [F.PreservesZeroMorphisms]
    [F.IsEquivalence] :
    ∃ φ : GrothendieckRing C ≃+* GrothendieckRing D,
      φ '' GrothendieckRing.simpleClasses C = GrothendieckRing.simpleClasses D ∧
        ∀ X, φ (GrothendieckRing.mk X) = GrothendieckRing.mk (F.obj X) := by
  let e := F.asEquivalence
  let : e.functor.Monoidal := hF
  let : e.inverse.Monoidal := e.inverseMonoidal
  have : e.functor.PreservesZeroMorphisms := ‹F.PreservesZeroMorphisms›
  have : e.inverse.PreservesZeroMorphisms := inferInstance
  have h1 : (GrothendieckRing.map F).comp (GrothendieckRing.map e.inverse) = RingHom.id _ :=
    GrothendieckRing.ringHom_ext fun Y => by
      rw [RingHom.comp_apply, GrothendieckRing.map_mk, GrothendieckRing.map_mk, RingHom.id_apply]
      exact GrothendieckRing.mk_eq_of_iso (e.counitIso.app Y)
  have h2 : (GrothendieckRing.map e.inverse).comp (GrothendieckRing.map F) = RingHom.id _ :=
    GrothendieckRing.ringHom_ext fun X => by
      rw [RingHom.comp_apply, GrothendieckRing.map_mk, GrothendieckRing.map_mk, RingHom.id_apply]
      exact GrothendieckRing.mk_eq_of_iso (e.unitIso.app X).symm
  refine ⟨RingEquiv.ofRingHom _ _ h1 h2, ?_, GrothendieckRing.map_mk F⟩
  ext y
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨e.functor.obj X, simple_obj e.functor X, GrothendieckRing.map_mk F X⟩
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨GrothendieckRing.mk (e.inverse.obj Y),
      ⟨e.inverse.obj Y, simple_obj e.inverse Y, rfl⟩, ?_⟩
    exact (GrothendieckRing.map_mk F _).trans
      (GrothendieckRing.mk_eq_of_iso (e.counitIso.app Y))

/-- A square with three simple summands passes along isomorphisms. -/
theorem HasThreeSummandSquare.of_iso {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] {X A B X' A' B' : C} (h : HasThreeSummandSquare X A B) (e : X ≅ X')
    (f : A ≅ A') (g : B ≅ B') : HasThreeSummandSquare X' A' B' where
  simple := have := h.simple; Simple.of_iso e.symm
  simple_left := have := h.simple_left; Simple.of_iso f.symm
  simple_right := have := h.simple_right; Simple.of_iso g.symm
  unit_left := ⟨fun i => h.unit_left.false (i ≪≫ f.symm)⟩
  unit_right := ⟨fun i => h.unit_right.false (i ≪≫ g.symm)⟩
  left_right := ⟨fun i => h.left_right.false (f ≪≫ i ≪≫ g.symm)⟩
  mk_sq := by
    rw [← GrothendieckRing.mk_eq_of_iso (tensorIso e e), h.mk_sq,
      GrothendieckRing.mk_eq_of_iso f, GrothendieckRing.mk_eq_of_iso g]

variable {A : Type w} [Ring A] {B : Set A}

/-- Tensoring a marked object with an object whose class has square one multiplies the
eigenvalues by a sign, when that object occurs in an even power. -/
theorem exists_sign_of_tensor (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) {X Y Z G : 𝒞.C}
    [Simple G] [Simple (X ⊗ G)] (u : G ⊗ G ≅ 𝟙_ 𝒞.C) {N : ℕ} (hN : Even N)
    {s : G ⟶ lpow X N} (hs : s ≠ 0) {a b c : ℂ} (he : HasEigenvalues X Y Z a b c) :
    ∃ l : ℂ, (l = 1 ∨ l = -1) ∧ HasEigenvalues (X ⊗ G) Y Z (l * a) (l * b) (l * c) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := 𝒞.C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := 𝒞.C)
  have := IsLocallyFinite.hasKernels ℂ 𝒞.C
  have : Simple (𝟙_ 𝒞.C) := TensorCat.simple_unit ℂ
  have : Simple (G ⊗ G) := Simple.of_iso u
  obtain ⟨m, hm⟩ := FSymbol.exists_eq_smul_id_of_simple (k := ℂ) _
    ((β_ X G).hom ≫ (β_ G X).hom)
  obtain ⟨g, hg⟩ := FSymbol.exists_eq_smul_id_of_simple (k := ℂ) _ (β_ G G).hom
  have hm' : (β_ G X).hom ≫ (β_ X G).hom = m • 𝟙 _ := by
    rw [← cancel_epi (β_ X G).hom, ← Category.assoc, hm]
    simp
  have faith : ∀ {T T' : 𝒞.C} (t : T ⟶ T'), t ≠ 0 → G ◁ t ≠ 0 := fun {T T'} t ht h0 => by
    have h1 : (G ⊗ G) ◁ t = 0 := by
      rw [tensor_whiskerLeft, h0]; simp
    have h2 : 𝟙_ 𝒞.C ◁ t = 0 := by
      rw [← cancel_epi (u.hom ▷ T), Limits.comp_zero, ← whisker_exchange, h1, Limits.zero_comp]
    exact ht (by simpa using h2)
  have hpow : ∀ j, (β_ G (lpow X j)).hom ≫ (β_ (lpow X j) G).hom = m ^ j • 𝟙 _ := by
    intro j
    induction j with
    | zero => rw [pow_zero]; exact double_braiding_unit
    | succ j ih => rw [pow_succ]; exact double_braiding_tensor ih hm'
  obtain ⟨t, ht⟩ := @exists_ne _ he.2.2.1 (0 : 𝟙_ 𝒞.C ⟶ X ⊗ X)
  have hm2 : m * m = 1 :=
    (double_braiding_eq double_braiding_unit (double_braiding_tensor hm' hm') (faith t ht)).symm
  have hg2 : g * g = 1 := by
    have e : (β_ G G).hom ≫ (β_ G G).hom = (g * g) • 𝟙 _ := by
      rw [hg, Linear.smul_comp, Category.id_comp, smul_smul]
    obtain ⟨j, rfl⟩ := hN
    rw [double_braiding_eq e (hpow _) (faith s hs), ← two_mul, pow_mul, sq, hm2, one_pow]
  exact ⟨m * g, mul_self_eq_one_iff.1 (by linear_combination g * g * hm2 + hg2),
    he.tensor_invertible u hm hg⟩

variable {x : A × A × A} {ε : ℂ} {n : ℕ}

/-- An element that is a summand of a power of a mark gives a morphism into the power. -/
theorem exists_hom_of_pow_eq (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) {X G : 𝒞.C}
    [Simple G] {y z ρ : A} {N : ℕ} (hX : 𝒞.iso.1 z = GrothendieckRing.mk X)
    (hG : 𝒞.iso.1 y = GrothendieckRing.mk G) (hρ : ρ ∈ AddSubmonoid.closure B)
    (e : z ^ N = y + ρ) : ∃ s : G ⟶ lpow X N, s ≠ 0 := by
  have := IsLocallyFinite.hasKernels ℂ 𝒞.C
  obtain ⟨μ, hμ⟩ := GrothendieckRing.exists_addMonoidHom_finrank_hom ℂ G
  have hnn : 0 ≤ μ (𝒞.iso.1 ρ) := by
    clear e
    induction hρ using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨V, -, hV⟩ := 𝒞.iso.2.le ⟨y, hy, rfl⟩
      rw [hV, hμ]
      exact Int.natCast_nonneg _
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, map_add]; omega
  have h := hμ (lpow X N)
  rw [mk_lpow, ← hX, ← map_pow, e, map_add, map_add, hG, hμ, finrank_end_simple ℂ G] at h
  have : Nontrivial (G ⟶ lpow X N) := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  exact exists_ne 0

/-- A basis element times a sum of basis elements is a sum of basis elements. -/
theorem mul_mem_closure (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) {y ρ : A} (hy : y ∈ B)
    (hρ : ρ ∈ AddSubmonoid.closure B) : y * ρ ∈ AddSubmonoid.closure B := by
  induction hρ using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨V, -, hV⟩ := 𝒞.iso.2.le ⟨y, hy, rfl⟩
    obtain ⟨W, -, hW⟩ := 𝒞.iso.2.le ⟨z, hz, rfl⟩
    have h := GrothendieckRing.mk_mem_closure_simpleClasses (C := 𝒞.C)
      (IsLocallyFinite.hasFiniteLength (k := ℂ) (V ⊗ W))
    rw [GrothendieckRing.mk_tensor, ← hV, ← hW, ← map_mul] at h
    have hc : AddSubmonoid.closure (GrothendieckRing.simpleClasses 𝒞.C) =
        (AddSubmonoid.closure B).map 𝒞.iso.1.toAddEquiv.toAddMonoidHom :=
      (congrArg AddSubmonoid.closure 𝒞.iso.2.symm).trans (AddMonoidHom.map_mclosure _ _).symm
    rw [hc] at h
    obtain ⟨t, ht, e⟩ := h
    rwa [← 𝒞.iso.1.injective e]
  | zero => simp
  | add z z' _ _ h h' => rw [mul_add]; exact add_mem h h'

/-- Elements of classes of objects commute. -/
theorem mul_comm_of_mk (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) {y z : A} {V W : 𝒞.C}
    (hy : 𝒞.iso.1 y = GrothendieckRing.mk V) (hz : 𝒞.iso.1 z = GrothendieckRing.mk W) :
    y * z = z * y :=
  𝒞.iso.1.injective (by
    rw [map_mul, map_mul, hy, hz, ← GrothendieckRing.mk_tensor, ← GrothendieckRing.mk_tensor,
      GrothendieckRing.mk_eq_of_iso (β_ V W)])

/-- A triple with pairwise different eigenvalues has a `q` that is not a root of unity. -/
theorem not_isOfFinOrder_of_distinct {q r γ : ℂ} (hε : ε ^ 2 = 1) (hq : IsClassicalValue q)
    (hr : r = ε * q ^ n ∨ Even n ∧ r = -(ε * q ^ n)) (hac : γ * q ≠ γ * r⁻¹)
    (hbc : -γ * q⁻¹ ≠ γ * r⁻¹) : ¬IsOfFinOrder q := by
  have hr2 : q * q = 1 → r = 1 ∨ r = -1 := fun hqq => by
    refine mul_self_eq_one_iff.1 ?_
    have h1 : (q ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, sq q, hqq, one_pow]
    rcases hr with rfl | ⟨-, rfl⟩ <;> linear_combination (q ^ n) ^ 2 * hε + h1
  rcases hq with rfl | rfl | h
  · rcases hr2 (one_mul 1) with rfl | rfl
    · exact (hac (by simp)).elim
    · exact (hbc (by simp)).elim
  · rcases hr2 (by norm_num) with rfl | rfl
    · exact (hbc (by simp)).elim
    · exact (hac (by simp)).elim
  · exact h

/-- **Tensor equivalent categories have eigenvalues in one orbit.** -/
theorem orbit_of_isTensorEquivalent (hε : ε ^ 2 = 1) (hn : 2 ≤ n) (h3 : n = 3 → ε = 1)
    (hclause : ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      ∃ q r γ : ℂ, (q ≠ 0 ∧ r ≠ 0 ∧ (γ = 1 ∨ γ = Complex.I) ∧ IsClassicalValue q ∧
          (r = ε * q ^ n ∨ Even n ∧ r = -(ε * q ^ n))) ∧
        HasEigenvalues X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹))
    (𝒞₀ : BraidedCategorification.{0, w, v, u} ℂ B) {S : Set YoungDiagram}
    {X₀ : YoungDiagram → 𝒞₀.C} (h₀ : IsBoxRuleLabelling S X₀) (h₂ : twoRow ∈ S)
    (h₁₁ : twoCol ∈ S)
    (hx₀ : 𝒞₀.iso.1 x.1 = GrothendieckRing.mk (X₀ oneBox) ∧
      𝒞₀.iso.1 x.2.1 = GrothendieckRing.mk (X₀ twoRow) ∧
      𝒞₀.iso.1 x.2.2 = GrothendieckRing.mk (X₀ twoCol))
    {D : A} {N : ℕ} (hD : D ∈ B) (hDD : D * D = 1)
    (hDN : ∃ ρ ∈ AddSubmonoid.closure B, x.1 ^ N = D + ρ)
    (hσ : ∀ σ : A ≃+* A, σ '' B = B →
      σ x.2.1 = x.2.1 ∧ σ x.2.2 = x.2.2 ∧ (σ x.1 = x.1 ∨ σ x.1 = x.1 * D))
    {𝒞 : BraidedCategorification.{0, w, v, u} ℂ B} {X Y Z : 𝒞.C}
    {𝒞' : BraidedCategorification.{0, w, v, u} ℂ B} {X' Y' Z' : 𝒞'.C} {a b c a' b' c' : ℂ}
    (hm : 𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk Y ∧
      𝒞.iso.1 x.2.2 = GrothendieckRing.mk Z)
    (hm' : 𝒞'.iso.1 x.1 = GrothendieckRing.mk X' ∧ 𝒞'.iso.1 x.2.1 = GrothendieckRing.mk Y' ∧
      𝒞'.iso.1 x.2.2 = GrothendieckRing.mk Z')
    (he : HasEigenvalues X Y Z a b c) (he' : HasEigenvalues X' Y' Z' a' b' c') (hac : a ≠ c)
    (hbc : b ≠ c) (hequiv : IsTensorEquivalent ℂ 𝒞.C 𝒞'.C) :
    a' = a ∧ b' = b ∧ c' = c ∨ a' = a⁻¹ ∧ b' = b⁻¹ ∧ c' = c⁻¹ ∨
      a' = -a ∧ b' = -b ∧ c' = -c ∨ a' = -a⁻¹ ∧ b' = -b⁻¹ ∧ c' = -c⁻¹ := by
  obtain ⟨F, hF, hten, hE⟩ := hequiv
  have := hten.1
  have := hten.2.1
  have := hten.2.2.1
  obtain ⟨φ, hφ, hφmk⟩ := exists_ringEquiv_map F
  let σ : A ≃+* A := 𝒞.iso.1.trans (φ.trans 𝒞'.iso.1.symm)
  have hσB : σ '' B = B := by
    calc σ '' B = 𝒞'.iso.1.symm '' (φ '' (𝒞.iso.1 '' B)) := by
          rw [Set.image_image, Set.image_image]; rfl
      _ = 𝒞'.iso.1.symm '' GrothendieckRing.simpleClasses 𝒞'.C := by rw [𝒞.iso.2, hφ]
      _ = 𝒞'.iso.1.symm '' (𝒞'.iso.1 '' B) := congrArg _ 𝒞'.iso.2.symm
      _ = B := by simp [Set.image_image]
  have hval : ∀ {y : A} {W : 𝒞.C}, 𝒞.iso.1 y = GrothendieckRing.mk W →
      𝒞'.iso.1 (σ y) = GrothendieckRing.mk (F.obj W) := fun {y W} hy => by
    simp [σ, hy, hφmk]
  obtain ⟨hY, hZ, hX⟩ := hσ σ hσB
  let 𝒞'' : BraidedCategorification.{0, w, v, u} ℂ B :=
    { 𝒞' with iso := ⟨σ.trans 𝒞'.iso.1, by
      rw [show ⇑(σ.trans 𝒞'.iso.1) = ⇑𝒞'.iso.1 ∘ ⇑σ from rfl, Set.image_comp, hσB]
      exact 𝒞'.iso.2⟩ }
  obtain ⟨q, r, γ, ⟨hq0, -, hγ, hq, hr⟩, hev⟩ := hclause 𝒞 X Y Z hm
  obtain ⟨rfl, rfl, rfl⟩ := hev.unique he
  obtain ⟨q', r', γ', ⟨hq'0, -, hγ', hq', hr'⟩, hev'⟩ :=
    hclause 𝒞'' (F.obj X) (F.obj Y) (F.obj Z) ⟨hval hm.1, hval hm.2.1, hval hm.2.2⟩
  have hev' : HasEigenvalues (C := 𝒞'.C) (F.obj X) (F.obj Y) (F.obj Z)
      (γ' * q') (-γ' * q'⁻¹) (γ' * r'⁻¹) := hev'
  have hne : ∀ {q γ : ℂ}, q ≠ 0 → (γ = 1 ∨ γ = Complex.I) → IsClassicalValue q →
      γ ^ 4 = 1 ∧ γ * q ≠ -γ * q⁻¹ := fun {q γ} h0 hγ hq => by
    refine ⟨by rcases hγ with rfl | rfl <;> simp, fun e => ?_⟩
    have e2 : q ^ 2 = -1 := by
      rcases hγ with rfl | rfl <;> field_simp at e <;> linear_combination e
    rcases hq with rfl | rfl | hq
    · norm_num at e2
    · norm_num at e2
    · exact hq (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, by
        linear_combination (q ^ 2 - 1) * e2⟩)
  obtain ⟨Y₀, hY₀, ⟨i⟩, ⟨i₂⟩, ⟨i₁₁⟩⟩ := 𝒞₀.exists_labelling_marks 𝒞 h₀ h₂ h₁₁ hx₀ hm
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := 𝒞.C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := 𝒞.C)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := 𝒞'.C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := 𝒞'.C)
  have hsq := (IsBoxRuleLabelling.hasThreeSummandSquare ℂ hY₀ h₂ h₁₁).of_iso i i₂ i₁₁
  obtain ⟨d, G', H, hI, hI'⟩ := exists_shared_invariants F hsq (hne hq0 hγ hq).1
    (hne hq'0 hγ' hq').1 (hne hq0 hγ hq).2 (hne hq'0 hγ' hq').2 he hev'
  obtain ⟨σ₁, hσ₁, h3', rfl⟩ : ∃ s : ℂ, s ^ 2 = 1 ∧ (n = 3 → s = 1) ∧ r = s * q ^ n := by
    rcases hr with h | ⟨hev, h⟩
    · exact ⟨ε, hε, h3, h⟩
    · exact ⟨-ε, by rw [neg_sq, hε], fun e => absurd hev (by rw [e]; decide),
        by rw [h, neg_mul]⟩
  obtain ⟨σ₂, hσ₂, rfl⟩ : ∃ s : ℂ, s ^ 2 = 1 ∧ r' = s * q' ^ n := by
    rcases hr' with h | ⟨-, h⟩
    · exact ⟨ε, hε, h⟩
    · exact ⟨-ε, by rw [neg_sq, hε], by rw [h, neg_mul]⟩
  have horb := hI.orbit hI' (not_isOfFinOrder_of_distinct hε hq hr hac hbc) hn hσ₁ hσ₂ h3' rfl rfl
  suffices ∃ l : ℂ, (l = 1 ∨ l = -1) ∧ γ' * q' = l * a' ∧ -γ' * q'⁻¹ = l * b' ∧
      γ' * (σ₂ * q' ^ n)⁻¹ = l * c' by
    obtain ⟨l, hl, e1, e2, e3⟩ := this
    rw [e1, e2, e3] at horb
    rcases hl with rfl | rfl
    · simpa only [one_mul] using horb
    · simp only [neg_one_mul] at horb
      rcases horb with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inr (Or.inl
          ⟨by linear_combination -h1, by linear_combination -h2, by linear_combination -h3⟩))
      · exact Or.inr (Or.inr (Or.inr
          ⟨by linear_combination -h1, by linear_combination -h2, by linear_combination -h3⟩))
      · exact Or.inl
          ⟨by linear_combination -h1, by linear_combination -h2, by linear_combination -h3⟩
      · exact Or.inr (Or.inl
          ⟨by linear_combination -h1, by linear_combination -h2, by linear_combination -h3⟩)
  obtain ⟨f₂⟩ := 𝒞'.nonempty_iso_of_iso_eq_mk (by rw [← hval hm.2.1, hY]) hm'.2.1
  obtain ⟨f₁₁⟩ := 𝒞'.nonempty_iso_of_iso_eq_mk (by rw [← hval hm.2.2, hZ]) hm'.2.2
  rcases hX with hX | hX
  · obtain ⟨f⟩ := 𝒞'.nonempty_iso_of_iso_eq_mk (by rw [← hval hm.1, hX]) hm'.1
    obtain ⟨e1, e2, e3⟩ := (hev'.of_iso f f₂ f₁₁).unique he'
    exact ⟨1, Or.inl rfl, by simpa using e1, by simpa using e2, by simpa using e3⟩
  obtain ⟨G, hG, hDG⟩ := 𝒞'.iso.2.le ⟨D, hD, rfl⟩
  obtain ⟨u⟩ : Nonempty (G ⊗ G ≅ 𝟙_ 𝒞'.C) := GrothendieckRing.nonempty_iso_of_mk_eq ℂ (by
    rw [GrothendieckRing.mk_tensor, GrothendieckRing.mk_unit, ← hDG, ← map_mul, hDD, map_one])
  obtain ⟨f⟩ : Nonempty (F.obj X ≅ X' ⊗ G) := GrothendieckRing.nonempty_iso_of_mk_eq ℂ (by
    rw [← hval hm.1, hX, map_mul, hDG, hm'.1, GrothendieckRing.mk_tensor])
  have := hG
  have := hsq.simple
  have : Simple (F.obj X) := simple_obj F X
  have : Simple (X' ⊗ G) := Simple.of_iso f.symm
  obtain ⟨ρ, hρ, hxN⟩ := hDN
  have hNev : Even N := by
    by_contra hodd
    obtain ⟨j, rfl⟩ : Odd N := Nat.not_even_iff_odd.1 hodd
    have hc : ρ * D = D * ρ := by
      clear hxN
      induction hρ using AddSubmonoid.closure_induction with
      | mem y hy =>
        obtain ⟨V, -, hV⟩ := 𝒞'.iso.2.le ⟨y, hy, rfl⟩
        exact mul_comm_of_mk 𝒞' hV hDG
      | zero => rw [zero_mul, mul_zero]
      | add y z _ _ h h' => rw [add_mul, mul_add, h, h']
    have hpow : x.1 ^ (2 * j + 1) = 1 + σ.symm (D * ρ) := σ.injective (by
      rw [map_pow, hX, (show Commute x.1 D from mul_comm_of_mk 𝒞' hm'.1 hDG).mul_pow, hxN, pow_succ
        D, pow_mul, sq,
        hDD, one_pow, one_mul, add_mul, hDD, map_add, map_one, RingEquiv.apply_symm_apply,
        hc])
    have hρ' : σ.symm (D * ρ) ∈ AddSubmonoid.closure B := by
      have h := AddSubmonoid.mem_map_of_mem σ.symm.toAddEquiv.toAddMonoidHom
        (mul_mem_closure 𝒞' hD hρ)
      rw [AddMonoidHom.map_mclosure] at h
      refine AddSubmonoid.closure_mono ?_ h
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, e⟩ := hσB.ge hy
      subst e
      simpa using hz
    have : Simple (𝟙_ 𝒞.C) := TensorCat.simple_unit ℂ
    obtain ⟨s, hs⟩ := exists_hom_of_pow_eq 𝒞 (G := 𝟙_ 𝒞.C) hm.1
      (by rw [map_one, GrothendieckRing.mk_unit]) hρ' hpow
    obtain ⟨e⟩ : Nonempty (lpow X (2 * j + 1) ≅ lpow (Y₀ oneBox) (2 * j + 1)) :=
      GrothendieckRing.nonempty_iso_of_mk_eq ℂ (by
        rw [mk_lpow, mk_lpow, GrothendieckRing.mk_eq_of_iso i])
    have := IsLocallyFinite.hasKernels ℂ 𝒞.C
    have hfin := fun V W : 𝒞.C => IsLocallyFinite.finite_hom (k := ℂ) V W
    have h0 := hom_lpow_eq_zero_of_not_modEq ℂ hY₀ (m := 0) (m' := 2 * j + 1)
      (by simp [Nat.ModEq, Nat.add_mod]) (s ≫ e.hom)
    exact hs (by rw [← cancel_mono e.hom, h0, Limits.zero_comp])
  have := hG
  obtain ⟨s, hs⟩ := exists_hom_of_pow_eq 𝒞' hm'.1 hDG hρ hxN
  obtain ⟨l, hl, hel⟩ := exists_sign_of_tensor 𝒞' u hNev hs he'
  obtain ⟨e1, e2, e3⟩ := (hev'.of_iso f f₂ f₁₁).unique hel
  exact ⟨l, hl, e1, e2, e3⟩

end TubaWenzl
