/-
The relations between the self-extensions of the residue field of `k[x]/(x^N)`.
-/
import Canon.Lemmas.FurtherTheory.TruncatedExt

/-!
# Products of self-extensions of the residue field of a truncated polynomial algebra

Let `S` be the residue field of `R = k[x]/(x^N)`, `N ≥ 2`, and `Ω = x R`.  The short exact sequences
`0 → Ω → R → S → 0` and `0 → S → R → Ω → 0` have a composite `η` in `Ext²(S, S)`, by which
multiplication is bijective in every degree.  The first sequence and the map `Ω → S` that sends `x`
to `1` give a class `ξ` in `Ext¹(S, S)`.  So the monomials `η^m` and `η^m ξ` form a basis.  Moreover
`ξ` and `η` commute, and the square of `ξ` is `η` for `N = 2` and `0` for `N ≥ 3`.
-/

noncomputable section

universe t w v u

open CategoryTheory Abelian Limits

namespace FurtherTheory

section Periodic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (k : Type t) [CommRing k]
  [Linear k C] {S Ω P : C} [Projective P] {i : Ω ⟶ P} {p : P ⟶ S} {j : S ⟶ P} {q : P ⟶ Ω}
  {w₁ : i ≫ p = 0} {w₂ : j ≫ q = 0}

/-- Let an object `S` with scalar endomorphisms have a minimal resolution of period two by a
projective object `P`, with the maps `P → Ω → P` and `P → S → P` in turn.  Then a class `ξ` spans
its extensions of degree one, and multiplication by a class `η` of degree two is bijective.  If the
second map is the first one before or after an endomorphism `t` of `P` that lifts the scalar `c` on
`S`, then `ξ` commutes with `η` and has the square `c η`. -/
theorem exists_ext_generators (h₁ : (ShortComplex.mk i p w₁).ShortExact)
    (h₂ : (ShortComplex.mk j q w₂).ShortExact) (hi : ∀ f : P ⟶ S, i ≫ f = 0)
    (hj : ∀ f : P ⟶ S, j ≫ f = 0) (hk : Function.Bijective fun r : k => r • 𝟙 S)
    {t : P ⟶ P} (ht₁ : t ≫ q ≫ i = p ≫ j) (ht₂ : q ≫ i ≫ t = p ≫ j) {c : k}
    (hc : t ≫ p = c • p) :
    ∃ (ξ : Ext S S 1) (η : Ext S S 2), (Function.Bijective fun r : k => r • ξ) ∧
      (∀ n, Function.Bijective fun f : Ext S S n => η.comp f (add_comm 2 n)) ∧
      ξ.comp η (add_comm 1 2) = η.comp ξ (add_comm 2 1) ∧
      ξ.comp ξ (add_comm 1 1) = c • η := by
  have : Mono i := h₁.mono_f
  have : Mono j := h₂.mono_f
  have : Epi p := h₁.epi_g
  have : Epi q := h₂.epi_g
  obtain ⟨π, hπ⟩ : ∃ π : Ω ⟶ S, q ≫ π = p := ⟨h₂.exact.desc p (hj p), h₂.exact.g_desc p (hj p)⟩
  obtain ⟨g, hg⟩ : ∃ g : S ⟶ Ω, g ≫ i = j := ⟨h₁.exact.lift j (hj p), h₁.exact.lift_f j (hj p)⟩
  have hb₁ := fun n => TruncatedExt.bijective_precomp_extClass k h₁ S hi n
  have hb₂ := fun n => TruncatedExt.bijective_precomp_extClass k h₂ S hj n
  -- the two maps between the short exact sequences
  have e₁ : h₂.extClass.comp (Ext.mk₀ g) (add_zero 1) =
      (Ext.mk₀ π).comp h₁.extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality h₂ h₁
      { τ₁ := g, τ₂ := 𝟙 P, τ₃ := π, comm₁₂ := by simp [hg], comm₂₃ := by simp [hπ] }
  have hit : i ≫ t = π ≫ j := by rw [← cancel_epi q, ht₂, reassoc_of% hπ]
  have htq : t ≫ q = p ≫ g := by rw [← cancel_mono i, Category.assoc, ht₁, Category.assoc, hg]
  have e₂ : h₁.extClass.comp (Ext.mk₀ π) (add_zero 1) =
      (Ext.mk₀ g).comp h₂.extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality h₁ h₂
      { τ₁ := π, τ₂ := t, τ₃ := g, comm₁₂ := hit.symm, comm₂₃ := htq }
  let η : Ext S S 2 := h₁.extClass.comp h₂.extClass rfl
  let ξ : Ext S S 1 := h₁.extClass.comp (Ext.mk₀ π) (add_zero 1)
  have hgπ : g ≫ π = c • 𝟙 S := (cancel_epi p).1 <| by
    rw [← reassoc_of% htq, hπ, hc, Linear.comp_smul, Category.comp_id]
  -- what follows `ξ` goes past the first sequence
  have hξ : ∀ {n m : ℕ} (α : Ext Ω S n) (h : 1 + (1 + n) = m),
      ξ.comp (h₁.extClass.comp α rfl) h =
        η.comp ((Ext.mk₀ g).comp α (zero_add n)) (by omega) := fun {n m} α h => by
    rw [Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc (Ext.mk₀ π) _ α (zero_add 1) rfl rfl,
      ← e₁, Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc _ _ _ rfl rfl (by omega)]
  refine ⟨ξ, η, ⟨fun r s hrs => hk.1 ?_, fun f => ?_⟩, fun n => ?_, ?_, ?_⟩
  · have h : h₁.extClass.comp (r • Ext.mk₀ π) (add_zero 1) =
        h₁.extClass.comp (s • Ext.mk₀ π) (add_zero 1) := by
      rw [Ext.comp_smul, Ext.comp_smul]
      exact hrs
    have h' := (hb₁ 0).1 h
    rw [← Ext.mk₀_smul, ← Ext.mk₀_smul] at h'
    have h'' := congrArg (fun f => q ≫ f) ((Ext.mk₀_bijective _ _).1 h')
    simp only [Linear.comp_smul, hπ] at h''
    exact (cancel_epi p).1 (by simpa only [Linear.comp_smul, Category.comp_id] using h'')
  · obtain ⟨α, rfl⟩ := (hb₁ 0).2 f
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 α
    obtain ⟨r, hr⟩ := hk.2 (h₁.exact.desc (q ≫ φ) (hi _))
    have hφ : φ = r • π := (cancel_epi q).1 <| by
      rw [Linear.comp_smul, hπ, ← Category.comp_id p, ← Linear.comp_smul]
      exact (h₁.exact.g_desc _ _).symm.trans (congrArg (fun z => p ≫ z) hr.symm)
    exact ⟨r, by rw [hφ, Ext.mk₀_smul, map_smul]; rfl⟩
  · convert (hb₁ (n + 1)).comp (hb₂ n) using 1
    exact funext fun f => Ext.comp_assoc _ _ _ rfl (add_comm 1 n) (by omega)
  · exact (hξ _ rfl).trans (congrArg (fun z => η.comp z (add_comm 2 1)) e₂.symm)
  · refine (hξ _ rfl).trans ?_
    rw [Ext.mk₀_comp_mk₀, hgπ, Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id]

end Periodic

open DirectSum in
/-- Elements that span the summands of a direct sum freely form a basis of it. -/
theorem exists_basis_directSum {k : Type*} [CommRing k] {M : ℕ → Type*}
    [∀ n, AddCommGroup (M n)] [∀ n, Module k (M n)] (c : ∀ n, M n)
    (hc : ∀ n, Function.Bijective fun r : k => r • c n) :
    ∃ b : Module.Basis ℕ k (⨁ n, M n), ∀ n, b n = DirectSum.of M n (c n) := by
  classical
  let e : ∀ n, k ≃ₗ[k] M n := fun n =>
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (c n)) (hc n)
  refine ⟨.ofRepr ((finsuppLequivDFinsupp k).trans (DFinsupp.mapRange.linearEquiv e)).symm,
    fun n => ?_⟩
  show DFinsupp.mapRange.linearEquiv e (Finsupp.toDFinsupp (Finsupp.single n 1)) = _
  rw [Finsupp.toDFinsupp_single]
  refine (DFinsupp.mapRange_single (hf := fun i => map_zero (e i))).trans ?_
  exact congrArg (DFinsupp.single n) (one_smul k (c n))

section Truncated

open Polynomial TruncatedExt

variable {k : Type u} [Field k] {N : ℕ}

/-- The endomorphisms of the residue field of a character are the scalars. -/
theorem bijective_smul_id_residue {R : Type u} [CommRing R] [Algebra k R] (ε : R →ₐ[k] k) :
    Function.Bijective fun r : k => r • 𝟙 (residue ε) := by
  let e : residue ε := (1 : k)
  have hs : ∀ (r : k) (c : residue ε), toField (algebraMap k R r • c) = r * toField c := fun r c =>
    (toField_smul _ c).trans (congrArg (· * toField c) (ε.commutes r))
  have he : ∀ c : residue ε, algebraMap k R (toField c) • e = c := fun c =>
    toField_injective ((hs _ e).trans (mul_one _))
  refine ⟨fun r s hrs => ?_, fun f => ⟨toField (f.hom e), ?_⟩⟩
  · have h : toField (algebraMap k R r • e) = toField (algebraMap k R s • e) :=
      congrArg (fun f => toField (f.hom e)) hrs
    rw [hs, hs] at h
    exact mul_right_cancel₀ one_ne_zero h
  · refine ModuleCat.hom_ext (LinearMap.ext fun c => toField_injective ?_)
    refine (hs _ c).trans (Eq.trans ?_ (congrArg (fun z => toField (f.hom z)) (he c)))
    rw [map_smul, hs, mul_comm]

/-- The residue field of a character `ε` of `R` whose kernel is generated by an element `x` with
annihilator generated by `y = z x`, has a class of degree one and one of degree two that generate
its self-extensions. -/
theorem exists_ext_generators_residue {R : Type u} [CommRing R] [Algebra k R] (ε : R →ₐ[k] k)
    {x y z : R} (hx : ∀ a, ε a = 0 → ∃ b, b * x = a) (hy : ∀ a, a * x = 0 → ∃ b, b * y = a)
    (hxy : y * x = 0) (hεx : ε x = 0) (hεy : ε y = 0) (hy0 : y ≠ 0) (hz : z * x = y) :
    ∃ (ξ : Ext (residue ε) (residue ε) 1) (η : Ext (residue ε) (residue ε) 2),
      (Function.Bijective fun r : k => r • ξ) ∧
      (∀ n, Function.Bijective fun f : Ext (residue ε) (residue ε) n =>
        η.comp f (add_comm 2 n)) ∧
      ξ.comp η (add_comm 1 2) = η.comp ξ (add_comm 2 1) ∧
      ξ.comp ξ (add_comm 1 1) = ε z • η := by
  have hy1 : ∀ a, algebraMap k R (ε a) * y = a * y := fun a => by
    obtain ⟨b, hb⟩ := hx (a - algebraMap k R (ε a)) (by rw [map_sub, ε.commutes]; exact sub_self _)
    rw [← sub_eq_zero, ← neg_sub, ← sub_mul, ← hb, mul_assoc, mul_comm x, hxy, mul_zero, neg_zero]
  let P : ModuleCat.{u} R := ModuleCat.of R R
  let m : R → R →ₗ[R] R := LinearMap.toSpanSingleton R R
  let Ω : ModuleCat.{u} R := ModuleCat.of R (LinearMap.range (m x))
  let i : Ω ⟶ P := ModuleCat.ofHom (LinearMap.range (m x)).subtype
  let q : P ⟶ Ω := ModuleCat.ofHom (m x).rangeRestrict
  let p : P ⟶ residue ε := ConcreteCategory.ofHom (C := ModuleCat.{u} R)
    ({ toFun := fun a => (ε a : k), map_add' := map_add ε, map_smul' := map_mul ε } :
      R →ₗ[R] residue ε)
  let j : residue ε ⟶ P := ConcreteCategory.ofHom (C := ModuleCat.{u} R)
    ({ toFun := fun c => algebraMap k R (toField c) * y
       map_add' := fun c d =>
         (congrArg (· * y) (map_add (algebraMap k R) _ _)).trans (add_mul _ _ _)
       map_smul' := fun a c => by
         rw [toField_smul, map_mul, mul_right_comm, hy1, mul_right_comm, mul_assoc]
         rfl } : residue ε →ₗ[R] R)
  have w₁ : i ≫ p = 0 := ModuleCat.hom_ext (LinearMap.ext fun ⟨v, b, hb⟩ => toField_injective <| by
    show ε v = 0
    rw [← hb]
    exact (map_mul ε b x).trans (by rw [hεx, mul_zero]))
  have w₂ : j ≫ q = 0 := ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext <| by
    show algebraMap k R (toField c) * y * x = 0
    rw [mul_assoc, hxy, mul_zero])
  have h₁ : (ShortComplex.mk i p w₁).ShortExact := by
    refine ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).2
      fun (a : R) (ha : ε a = 0) => ⟨⟨a, hx a ha⟩, rfl⟩) ((ModuleCat.mono_iff_injective _).2
      Subtype.val_injective) ((ModuleCat.epi_iff_surjective _).2 fun (c : k) =>
      ⟨algebraMap k R c, ε.commutes c⟩)
  have h₂ : (ShortComplex.mk j q w₂).ShortExact := by
    refine ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).2
      fun (a : R) (ha : (m x).rangeRestrict a = 0) => ?_) ((ModuleCat.mono_iff_injective _).2
      ?_) ((ModuleCat.epi_iff_surjective _).2 (LinearMap.surjective_rangeRestrict _))
    · obtain ⟨b, hb⟩ := hy a (congrArg Subtype.val ha)
      exact ⟨(ε b : k), (hy1 b).trans hb⟩
    · refine (injective_iff_map_eq_zero j.hom).2 fun c hc => toField_injective ?_
      by_contra hc0
      exact hy0 (((IsUnit.mk0 _ hc0).map (algebraMap k R)).mul_right_eq_zero.1 hc)
  have hP : Projective P := (IsProjective.iff_projective (R := R) R).1 Module.Projective.of_free
  have hf : ∀ (f : P ⟶ residue ε) (a b : R), ε b = 0 → f.hom (a * b) = 0 := fun f a b hb => by
    have h := f.hom.map_smul b a
    refine (congrArg f.hom (mul_comm a b)).trans (h.trans (toField_injective ?_))
    rw [toField_smul, hb, zero_mul]
    rfl
  refine exists_ext_generators k h₁ h₂ (fun f => ?_) (fun f => ?_) (bijective_smul_id_residue ε)
    (t := ModuleCat.ofHom (m z)) ?_ ?_ ?_
  · refine ModuleCat.hom_ext (LinearMap.ext fun ⟨v, b, hb⟩ => ?_)
    exact (congrArg f.hom hb.symm).trans (hf f b x hεx)
  · exact ModuleCat.hom_ext (LinearMap.ext fun c => hf f _ y hεy)
  · refine ModuleCat.hom_ext (LinearMap.ext fun (a : R) => ?_)
    show a * z * x = algebraMap k R (ε a) * y
    rw [hy1, mul_assoc, hz]
  · refine ModuleCat.hom_ext (LinearMap.ext fun (a : R) => ?_)
    show a * x * z = algebraMap k R (ε a) * y
    rw [hy1, mul_assoc, mul_comm x, hz]
  · refine ModuleCat.hom_ext (LinearMap.ext fun (a : R) => toField_injective ?_)
    refine (map_mul ε a z).trans ((mul_comm _ _).trans ?_)
    exact ((toField_smul _ _).trans (congrArg (· * ε a) (ε.commutes (ε z)))).symm

/-- A character of `k[x]/(x^N)` sends the root to zero. -/
theorem character_root (ε : AdjoinRoot (X ^ N : k[X]) →ₐ[k] k) : ε (AdjoinRoot.root _) = 0 :=
  IsReduced.eq_zero _ ⟨N, by
    rw [← map_pow, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self, map_zero]⟩

/-- **The self-extensions of the residue field of `k[x]/(x^N)`**, `N ≥ 2`: a class `ξ` of degree one
spans those of degree one, multiplication by a class `η` of degree two is bijective in every degree,
`ξ` commutes with `η`, and its square is `η` for `N = 2` and zero otherwise. -/
theorem exists_ext_generators_truncated (hN : 2 ≤ N) (ε : AdjoinRoot (X ^ N : k[X]) →ₐ[k] k) :
    (Function.Bijective fun r : k => r • 𝟙 (residue ε)) ∧
    ∃ (ξ : Ext (residue ε) (residue ε) 1) (η : Ext (residue ε) (residue ε) 2),
      (Function.Bijective fun r : k => r • ξ) ∧
      (∀ n, Function.Bijective fun f : Ext (residue ε) (residue ε) n =>
        η.comp f (add_comm 2 n)) ∧
      ξ.comp η (add_comm 1 2) = η.comp ξ (add_comm 2 1) ∧
      ξ.comp ξ (add_comm 1 1) = if N = 2 then η else 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  let mk : k[X] →+* AdjoinRoot (X ^ (M + 2) : k[X]) := AdjoinRoot.mk _
  have hε : ε (mk X) = 0 := character_root ε
  have hmk : ∀ q : k[X], mk q = mk q.divX * mk X + algebraMap k _ (q.coeff 0) := fun q =>
    (congrArg mk q.divX_mul_X_add.symm).trans (by rw [map_add, map_mul]; rfl)
  have hε0 : ∀ q : k[X], ε (mk q) = q.coeff 0 := fun q => by
    rw [hmk, map_add, map_mul, hε, mul_zero, zero_add, ε.commutes]
    rfl
  have hx : ∀ a, ε a = 0 → ∃ b, b * mk X = a := fun a ha => by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
    exact ⟨mk q.divX, ((hmk q).trans (by rw [← hε0, show ε (mk q) = 0 from ha, map_zero,
      add_zero])).symm⟩
  have hy : ∀ a, a * mk X = 0 → ∃ b, b * mk (X ^ (M + 1)) = a := fun a ha => by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨r, hr⟩ := AdjoinRoot.mk_eq_zero.1 ((map_mul mk q X).trans ha)
    refine ⟨mk r, (map_mul mk r _).symm.trans (congrArg mk (mul_right_cancel₀ X_ne_zero ?_))⟩
    rw [hr, mul_assoc, ← pow_succ, mul_comm]
  have hyx : mk (X ^ (M + 1)) * mk X = 0 :=
    (map_mul mk _ _).symm.trans (by rw [← pow_succ]; exact AdjoinRoot.mk_self)
  have hy0 : mk (X ^ (M + 1)) ≠ 0 := fun h => by
    have := (pow_dvd_pow_iff X_ne_zero not_isUnit_X).1 (AdjoinRoot.mk_eq_zero.1 h)
    omega
  obtain ⟨ξ, η, h1, h2, h3, h4⟩ := exists_ext_generators_residue ε hx hy hyx hε
    (by rw [hε0, coeff_X_pow, if_neg (by omega)]) hy0
    ((map_mul mk _ _).symm.trans (congrArg mk (pow_succ X M).symm))
  refine ⟨bijective_smul_id_residue ε, ξ, η, h1, h2, h3, h4.trans ?_⟩
  rw [hε0, coeff_X_pow]
  rcases M with _ | M <;> simp

end Truncated

end FurtherTheory
