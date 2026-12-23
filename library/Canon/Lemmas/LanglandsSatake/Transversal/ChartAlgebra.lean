/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Transversal.ExtOne
import Canon.Lemmas.LanglandsStatement.Semipurity.HorizontalLocal

/-!
# The degree beyond the strict bound, for modules over operators

For commuting fields `w` dual to functions the quotient `B = D / ∑ D w` of the operators has a
regular resolution by right multiplications, so the functions constant along the fields act
locally nilpotently on the extensions of `B` by a module torsion along them. So a module generated
by horizontal vectors, whose relations come from a slice over which it has neither maps nor
extensions to torsion modules, has no extensions one degree beyond the strict bound.

## Main results

* `LanglandsSatake.Transversal.exists_pow_extAction_eq_zero`: local nilpotence on the extensions.
* `LanglandsSatake.Transversal.subsingleton_ext_succ_of_transversal`: the vanishing.
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Abelian TensorProduct Semipurity CochainComplex

namespace LanglandsSatake.Transversal

section Nilpotent

variable {k : Type*} [Field k] {D : Type u} [Ring D] [Algebra k D] [HasExt.{w} (ModuleCat.{u} D)]

/-- The powers of a precomposition are the precompositions with the powers. -/
theorem extPrecomp_pow_succ_apply {M L : ModuleCat.{u} D} (x : M ⟶ M) (i m : ℕ)
    (α : Ext.{w} M L i) :
    ((extPrecomp k x L i) ^ (m + 1)) α = extPrecomp k x L i (((extPrecomp k x L i) ^ m) α) := by
  rw [pow_succ', Module.End.mul_apply]

/-- An endomorphism acting locally nilpotently on the extensions of a module acts so on those of
its quotient by a regular family commuting with it. -/
theorem exists_pow_extPrecomp_eq_zero_of_regular :
    ∀ (n : ℕ) {M N : ModuleCat.{u} D} (f : Fin n → (M ⟶ M))
      (_ : ∀ i l, (f i).hom ∘ₗ (f l).hom = (f l).hom ∘ₗ (f i).hom) (a : M ⟶ N),
      IsRegularFamily (fun i => (f i).hom) a.hom → ∀ (x : M ⟶ M) (y : N ⟶ N),
      (∀ i, x ≫ f i = f i ≫ x) → x ≫ a = a ≫ y → ∀ (L : ModuleCat.{u} D),
      (∀ (i : ℕ) (α : Ext.{w} M L i), ∃ m : ℕ, ((extPrecomp k x L i) ^ m) α = 0) →
      ∀ (i : ℕ) (α : Ext.{w} N L i), ∃ m : ℕ, ((extPrecomp k y L i) ^ m) α = 0
  | 0, M, N, f, _, a, ⟨hs, hk, _⟩, x, y, _, hxy, L, hM, i, α => by
    have hinj : Function.Injective a.hom := by
      rw [← LinearMap.ker_eq_bot, hk, iSup_eq_bot]
      exact fun i => i.elim0
    have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).2 ⟨hinj, hs⟩
    obtain ⟨m, hm⟩ := hM i (extPrecomp k a L i α)
    have hcomm : ∀ m, ((extPrecomp k x L i) ^ m) (extPrecomp k a L i α) =
        extPrecomp k a L i (((extPrecomp k y L i) ^ m) α) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [extPrecomp_pow_succ_apply, ih, extPrecomp_pow_succ_apply, extPrecomp_comp,
          extPrecomp_comp, hxy]
    refine ⟨m, ?_⟩
    have h := congrArg (extPrecomp k (inv a) L i) ((hcomm m).symm.trans hm)
    rw [extPrecomp_comp, IsIso.inv_hom_id, map_zero] at h
    exact (Ext.mk₀_id_comp _).symm.trans h
  | n + 1, M, N, f, hf, a, hreg, x, y, hxf, hxy, L, hM, i, α => by
    obtain ⟨hinj, a', ha', hreg'⟩ := isRegularFamily_quotientEndo hf hreg
    have hS := shortExact_cutSequence f hinj
    let q : M ⟶ cutQuotient f := ModuleCat.ofHom (LinearMap.range (f 0).hom).mkQ
    let x' : cutQuotient f ⟶ cutQuotient f := ModuleCat.ofHom (Submodule.mapQ _ _ x.hom (by
      rintro _ ⟨z, rfl⟩
      exact ⟨x.hom z, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hxf 0)) z⟩))
    have hqa : q ≫ ModuleCat.ofHom a' = a := ModuleCat.hom_ext ha'
    refine exists_pow_extPrecomp_eq_zero_of_regular n (cutEndo f hf) (cutEndo_comm f hf)
      (ModuleCat.ofHom a') hreg' x' y
      (fun l => ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun z =>
        congrArg Submodule.Quotient.mk
          (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hxf l.succ)) z))))
      (ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_))) L
      (fun j γ => ?_) i α
    · have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hxy) z
      rw [← hqa] at h
      exact h
    have hcomm : ∀ m, ((extPrecomp k x L j) ^ m) (extPrecomp k q L j γ) =
        extPrecomp k q L j (((extPrecomp k x' L j) ^ m) γ) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [extPrecomp_pow_succ_apply, ih, extPrecomp_pow_succ_apply, extPrecomp_comp,
          extPrecomp_comp]
        rfl
    obtain ⟨m, hm⟩ := hM j (extPrecomp k q L j γ)
    rw [hcomm] at hm
    cases j with
    | zero =>
      refine ⟨m, ?_⟩
      have := hS.epi_g
      exact Ext.precomp_mk₀_injective_of_epi L q
        (hm.trans (Ext.comp_zero (Ext.mk₀ q) L 0 0 (zero_add 0)).symm)
    | succ j =>
      obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hS L _ hm (add_comm 1 j)
      let φ : cutSequence f ⟶ cutSequence f :=
        { τ₁ := x, τ₂ := x, τ₃ := x', comm₁₂ := hxf 0, comm₂₃ := rfl }
      have hnat : ∀ β' : Ext.{w} M L j,
          extPrecomp k x' L (j + 1) (hS.extClass.comp β' (add_comm 1 j)) =
            hS.extClass.comp (extPrecomp k x L j β') (add_comm 1 j) := fun β' => by
        change (Ext.mk₀ x').comp (hS.extClass.comp β' (add_comm 1 j)) (zero_add (j + 1)) = _
        refine (Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 j) (by omega)).symm.trans ?_
        refine (congrArg (fun e => Ext.comp e β' (add_comm 1 j))
          (ShortComplex.ShortExact.extClass_naturality hS hS φ).symm).trans ?_
        exact Ext.comp_assoc _ _ _ (add_zero 1) (zero_add j) (by omega)
      have hiter : ∀ m', ((extPrecomp k x' L (j + 1)) ^ m') (hS.extClass.comp β (add_comm 1 j)) =
          hS.extClass.comp (((extPrecomp k x L j) ^ m') β) (add_comm 1 j) := fun m' => by
        induction m' with
        | zero => simp
        | succ m' ih => rw [extPrecomp_pow_succ_apply, ih, hnat, extPrecomp_pow_succ_apply]
      obtain ⟨m', hm'⟩ := hM j β
      refine ⟨m' + m, ?_⟩
      rw [pow_add, Module.End.mul_apply, ← hβ, hiter, hm']
      exact Ext.comp_zero _ _ _ _ _

end Nilpotent

section Split

variable {W : Type u} [Ring W] {n : ℕ} {M₀ : Type u} [AddCommGroup M₀] [Module W M₀]
  {m₀ : Fin n → M₀} (hm₀ : Submodule.span W (Set.range m₀) = ⊤) {ι : Type*} (x : ι → W)

include hm₀ in
/-- Maps on the relations of generators extend when surjections onto the module with torsion
kernel split. -/
theorem exists_extension_of_split
    (hsplit : ∀ (E : Type u) [AddCommGroup E] [Module W E] (q : E →ₗ[W] M₀),
      Function.Surjective q → (∀ l (y : E), q y = 0 → ∃ a : ℕ, x l ^ a • y = 0) →
        ∃ t : M₀ →ₗ[W] E, q ∘ₗ t = LinearMap.id)
    {T : Type u} [AddCommGroup T] [Module W T] (hT : ∀ l (y : T), ∃ a : ℕ, x l ^ a • y = 0)
    (φ : LinearMap.ker (Fintype.linearCombination W m₀) →ₗ[W] T) :
    ∃ ψ : (Fin n → W) →ₗ[W] T,
      ∀ P : LinearMap.ker (Fintype.linearCombination W m₀), ψ P = φ P := by
  classical
  let lc := Fintype.linearCombination W m₀
  let g : LinearMap.ker lc →ₗ[W] T × (Fin n → W) := φ.prod (-(LinearMap.ker lc).subtype)
  let G := LinearMap.range g
  have hG : G ≤ LinearMap.ker (lc ∘ₗ LinearMap.snd W T (Fin n → W)) := by
    rintro _ ⟨P, rfl⟩
    change lc (-(P : Fin n → W)) = 0
    rw [map_neg, LinearMap.mem_ker.1 P.2, neg_zero]
  let q := G.liftQ (lc ∘ₗ LinearMap.snd W T (Fin n → W)) hG
  let inT : T →ₗ[W] (T × (Fin n → W)) ⧸ G := G.mkQ ∘ₗ LinearMap.inl W T (Fin n → W)
  let inP : (Fin n → W) →ₗ[W] (T × (Fin n → W)) ⧸ G := G.mkQ ∘ₗ LinearMap.inr W T (Fin n → W)
  have hinT : Function.Injective inT := (injective_iff_map_eq_zero _).2 fun t ht => by
    obtain ⟨P, hP⟩ := (Submodule.Quotient.mk_eq_zero G).1 ht
    have h2 : -(P : Fin n → W) = 0 := congrArg Prod.snd hP
    have h1 : φ P = t := congrArg Prod.fst hP
    rw [← h1, Subtype.ext (neg_eq_zero.1 h2) (a2 := (0 : LinearMap.ker lc)), map_zero]
  have hrel : ∀ P : LinearMap.ker lc, inP P = inT (φ P) := fun P => by
    refine ((Submodule.Quotient.eq G).2 ?_).symm
    exact ⟨P, Prod.ext (by simp [g]) (by simp [g])⟩
  have hker : ∀ y, q y = 0 → y ∈ LinearMap.range inT := fun y hy => by
    obtain ⟨⟨t, P⟩, rfl⟩ := G.mkQ_surjective y
    refine ⟨t + φ ⟨P, hy⟩, ?_⟩
    rw [map_add, ← hrel ⟨P, hy⟩]
    change G.mkQ (t, 0) + G.mkQ (0, P) = G.mkQ (t, P)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  obtain ⟨s, hs⟩ := hsplit _ q (fun m => by
    obtain ⟨P, rfl⟩ : ∃ P, lc P = m := by
      rw [← LinearMap.mem_range, Fintype.range_linearCombination, hm₀]; exact Submodule.mem_top
    exact ⟨inP P, rfl⟩) (fun l y hy => by
    obtain ⟨t, rfl⟩ := hker y hy
    exact (hT l t).imp fun a ha => by rw [← map_smul, ha, map_zero])
  let F : (Fin n → W) →ₗ[W] (T × (Fin n → W)) ⧸ G := inP - s ∘ₗ lc
  have hF : ∀ P, F P ∈ LinearMap.range inT := fun P => hker _ (by
    change q (inP P - s (lc P)) = 0
    rw [map_sub, show q (s (lc P)) = lc P from LinearMap.congr_fun hs _, sub_eq_zero]
    rfl)
  refine ⟨(LinearEquiv.ofInjective inT hinT).symm.toLinearMap ∘ₗ F.codRestrict _ hF, fun P => ?_⟩
  refine (LinearEquiv.ofInjective inT hinT).symm_apply_eq.2 (Subtype.ext ?_)
  change inP (P : Fin n → W) - s (lc P) = inT (φ P)
  rw [LinearMap.mem_ker.1 P.2, map_zero, sub_zero, hrel]

end Split

variable {k : Type u} [Field k] {R D : Type u} [CommRing R] [Ring D] [Algebra k D] {ψ : R →+* D}
  [Module R D] [SMulCommClass R D D] (hright : ∀ (a : R) (P : D), a • P = P * ψ a) {d : ℕ}
  {w : Fin d → D} {δ : Fin d → Derivation ℤ R R}
  (hw : ∀ i a, w i * ψ a = ψ a * w i + ψ (δ i a)) (hwc : ∀ i j, Commute (w i) (w j))
  (hψ : Function.Injective ψ)
  {Bd : Type*} (bd : Module.Basis (Bd × (Fin d →₀ ℕ)) R D)
  (hbd : ∀ β α j, bd (β, α + Finsupp.single j 1) = bd (β, α) * w j)

include hright hw hwc hψ hbd in
omit [Algebra k D] in
/-- The right multiplications by the fields form a regular family with quotient `D / ∑ D w`. -/
theorem isRegularFamily_rightMul :
    IsRegularFamily (fun j => LinearMap.toSpanSingleton D D (w j))
      (Submodule.span D (Set.range w)).mkQ := by
  classical
  let dR : Fin d → R →+ R := fun j => (δ j).toLinearMap.toAddMonoidHom
  have hdR : ∀ j a m, dR j (a • m) = a • dR j m + δ j a • m := fun j a m => by
    change δ j (a * m) = a * δ j m + δ j a * m
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm m]
  have hdRc : ∀ i j m, dR i (dR j m) = dR j (dR i m) := fun i j m => hψ (by
    have h1 : ∀ i a, ψ (δ i a) = w i * ψ a - ψ a * w i := fun i a => by
      rw [hw, add_sub_cancel_left]
    change ψ (δ i (δ j m)) = ψ (δ j (δ i m))
    rw [h1, h1, h1, h1]
    have h := (hwc i j).eq
    simp only [mul_sub, sub_mul, mul_assoc, h, fun y => (hwc i j).left_comm y]
    abel)
  have hreg := isRegularFamily_inducedEnd hright hw hdR hwc hdRc bd hbd
  let Φ : (D ⊗[R] R) ≃ₗ[D] D :=
    { (TensorProduct.rid R D).toAddEquiv with
      map_smul' := fun P y => by
        change TensorProduct.rid R D (P • y) = P • TensorProduct.rid R D y
        induction y using TensorProduct.induction_on with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | tmul Q c =>
          rw [smul_tmul', TensorProduct.rid_tmul, TensorProduct.rid_tmul, hright, hright,
            smul_eq_mul, smul_eq_mul, mul_assoc]
        | add y y' hy hy' => rw [smul_add, map_add, map_add, hy, hy', smul_add] }
  have hΦ : ∀ j y, Φ (inducedEnd hright hw hdR j y) = Φ y * w j := fun j y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul Q c =>
      rw [inducedEnd_tmul]
      change TensorProduct.rid R D (_ - _) = TensorProduct.rid R D (Q ⊗ₜ c) * w j
      rw [map_sub, TensorProduct.rid_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul, hright,
        hright, hright]
      change Q * w j * ψ c - Q * ψ (δ j c) = Q * ψ c * w j
      rw [mul_assoc Q (w j), hw, mul_add, add_sub_cancel_right, mul_assoc]
    | add y y' hy hy' => rw [map_add, map_add, map_add, hy, hy', add_mul]
  have hrange : ∀ j, (LinearMap.range (inducedEnd hright hw hdR j)).map Φ.toLinearMap =
      LinearMap.range (LinearMap.toSpanSingleton D D (w j)) := fun j => by
    refine Submodule.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨Φ y, (hΦ j y).symm⟩
    · rintro ⟨P, rfl⟩
      exact ⟨_, ⟨Φ.symm P, rfl⟩, (hΦ j _).trans (congrArg (· * w j) (Φ.apply_symm_apply P))⟩
  obtain ⟨-, -, hj⟩ := hreg
  refine ⟨Submodule.mkQ_surjective _, ?_, fun j m hm => ?_⟩
  · rw [Submodule.ker_mkQ, Submodule.span_range_eq_iSup]
    simp only [LinearMap.span_singleton_eq_range]
  · obtain ⟨y, rfl⟩ := Φ.surjective m
    simp only [← hrange, ← Submodule.map_iSup] at hm ⊢
    refine Submodule.mem_map_of_mem (hj j y ?_)
    obtain ⟨y', hy', he⟩ := hm
    rwa [show inducedEnd hright hw hdR j y = y' from Φ.injective ((hΦ j y).trans he.symm)]

variable [HasExt.{w} (ModuleCat.{u} D)] {W : Type u} [Ring W] (π : W →+* D)
  (hπw : ∀ P i, Commute (π P) (w i)) {L : ModuleCat.{u} D}

include k hright hw hwc hψ hbd in
/-- An element of the slice torsion on `L` acts locally nilpotently on the extensions of the
quotient by the fields. -/
theorem exists_pow_extAction_eq_zero {x : W} (hx : ∀ ℓ : L, ∃ a : ℕ, π x ^ a • ℓ = 0)
    (i : ℕ) (α : Ext.{w} (ModuleCat.of D (orbitQuotient w)) L i) :
    ∃ a : ℕ, extAction π w hπw L i (x ^ a) α = 0 := by
  let rm : D → (ModuleCat.of D D ⟶ ModuleCat.of D D) := fun P =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton D D P)
  have hcomm : ∀ P Q, Commute P Q → rm P ≫ rm Q = rm Q ≫ rm P := fun P Q h =>
    ModuleCat.hom_ext (LinearMap.ext_ring (by
      change (1 * P) * Q = (1 * Q) * P
      rw [one_mul, one_mul, h.eq]))
  have hbase : ∀ (j : ℕ) (β : Ext.{w} (ModuleCat.of D D) L j),
      ∃ a : ℕ, ((extPrecomp k (rm (π x)) L j) ^ a) β = 0 := by
    intro j β
    cases j with
    | succ j => exact ⟨0, Ext.eq_zero_of_projective _⟩
    | zero =>
      obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 β
      obtain ⟨a, ha⟩ := hx (φ.hom (1 : D))
      have key : ∀ a : ℕ, ((extPrecomp k (rm (π x)) L 0) ^ a) (Ext.mk₀ φ) =
          Ext.mk₀ (rm (π x ^ a) ≫ φ) := fun a => by
        induction a with
        | zero =>
          rw [pow_zero, pow_zero, Module.End.one_apply,
            show rm 1 = 𝟙 _ from ModuleCat.hom_ext (LinearMap.ext fun y => mul_one y),
            Category.id_comp]
        | succ a ih =>
          rw [extPrecomp_pow_succ_apply, ih]
          change (Ext.mk₀ _).comp (Ext.mk₀ _) (zero_add 0) = _
          rw [Ext.mk₀_comp_mk₀, ← Category.assoc, show rm (π x) ≫ rm (π x ^ a) = rm (π x ^ (a + 1))
            from ModuleCat.hom_ext (LinearMap.ext fun y => (mul_assoc y _ _).trans
              (congrArg (y * ·) (pow_succ' (π x) a).symm))]
      refine ⟨a, ?_⟩
      rw [key, show rm (π x ^ a) ≫ φ = 0 from ModuleCat.hom_ext (LinearMap.ext_ring ?_),
        Ext.mk₀_zero]
      change φ.hom ((1 : D) * π x ^ a) = 0
      rw [one_mul, ← mul_one (π x ^ a), ← smul_eq_mul, map_smul]
      exact ha
  obtain ⟨m, hm⟩ := exists_pow_extPrecomp_eq_zero_of_regular (k := k) d (fun j => rm (w j))
    (fun i l => congrArg ModuleCat.Hom.hom (hcomm _ _ (hwc l i)))
    (ModuleCat.ofHom (Submodule.span D (Set.range w)).mkQ)
    (isRegularFamily_rightMul hright hw hwc hψ bd hbd) (rm (π x)) (rightEnd π w hπw x)
    (fun j => hcomm _ _ (hπw x j)) (ModuleCat.hom_ext rfl) L hbase i α
  refine ⟨m, Eq.trans ?_ hm⟩
  clear hm
  induction m with
  | zero => rw [pow_zero, map_one]; rfl
  | succ m ih =>
    rw [pow_succ', map_mul, extPrecomp_pow_succ_apply, ← ih]
    rfl

variable {e : ℕ} (f : Fin e ↪ Fin d)
  (hfin : ∀ s : Finset D, ∃ (q : ℕ) (T : Fin q → D), (∀ P ∈ s, P ∈ (combination ψ T).range) ∧
    (∀ j a, w (f j) * T a - T a * w (f j) ∈ (combination ψ T).range) ∧
    ∀ a x, T a * ψ x ∈ (combination ψ T).range)

omit [Algebra k D] [Module R D] [SMulCommClass R D D] [HasExt.{w} (ModuleCat.{u} D)] in
include hfin in
/-- The powers of the quotient by the fields are lattice modules for any subfamily. -/
theorem isLatticeModule_orbitPower (q : ℕ) :
    IsLatticeModule ψ (fun j => w (f j)) (Fin q → orbitQuotient w) := by
  classical
  refine ⟨inferInstance, fun s => ?_⟩
  choose c hc using fun (y : Fin q → orbitQuotient w) l => Submodule.Quotient.mk_surjective _ (y l)
  obtain ⟨r, T, hT, hTw, -⟩ :=
    hfin (s.biUnion fun y => Finset.univ.image fun l => c y l)
  let N : Fin (r * q) → Fin q → orbitQuotient w := fun i =>
    Pi.single (finProdFinEquiv.symm i).2 (Submodule.Quotient.mk (T (finProdFinEquiv.symm i).1))
  have hN : ∀ P ∈ (combination ψ T).range, ∀ l,
      (Pi.single l (Submodule.Quotient.mk P) : Fin q → orbitQuotient w) ∈
        (combination ψ N).range := by
    rintro _ ⟨a, rfl⟩ l
    rw [combination_apply, ← LinearMap.single_apply D (fun _ => orbitQuotient w),
      ← Submodule.mkQ_apply, map_sum, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, map_smul]
    refine smul_mem_range_combination ψ _ ?_
    have := self_mem_range_combination ψ N (finProdFinEquiv (i, l))
    simpa only [N, Equiv.symm_apply_apply, LinearMap.single_apply, Submodule.mkQ_apply] using this
  refine ⟨r * q, N, fun y hy => ?_, fun j i => ?_⟩
  · rw [← Finset.univ_sum_single y]
    refine sum_mem fun l _ => ?_
    rw [← hc y l]
    exact hN _ (hT _ (Finset.mem_biUnion.2
      ⟨y, hy, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩)) l
  · obtain ⟨⟨a, l⟩, rfl⟩ := finProdFinEquiv.surjective i
    have h : w (f j) • N (finProdFinEquiv (a, l)) =
        Pi.single l (Submodule.Quotient.mk (w (f j) * T a - T a * w (f j))) := by
      simp only [N, Equiv.symm_apply_apply]
      rw [← Pi.single_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_sub,
        show (Submodule.Quotient.mk (T a * w (f j)) : orbitQuotient w) = 0 from
          (Submodule.Quotient.mk_eq_zero _).2
            (Submodule.smul_mem _ (T a) (Submodule.subset_span (Set.mem_range_self (f j)))),
        sub_zero]
    rw [h]
    exact hN _ (hTw j a) l

variable {B : Type*} (b : Module.Basis (B × (Fin e →₀ ℕ)) R D)
  (hb : ∀ β α j, b (β, α + Finsupp.single j 1) = b (β, α) * w (f j))
  {z : Fin e → R} (hdual : ∀ i j, δ (f j) (z i) = if i = j then 1 else 0)
  [CharZero k] [IsNoetherianRing R] [IsNoetherianRing D]
  (hL : ∀ j (ℓ : L), ∃ a : ℕ, ψ (z j ^ a) • ℓ = 0)

include k hright hw hwc hψ hbd hπw hfin hb hdual hL in
/-- **The vanishing one degree beyond the strict bound.** -/
theorem subsingleton_ext_succ_of_transversal {ι : Type*} (x : ι → W)
    (hx : ∀ l (ℓ : L), ∃ a : ℕ, π (x l) ^ a • ℓ = 0) {M : ModuleCat.{u} D} {n : ℕ} (m : Fin n → M)
    (hgen : Submodule.span D (Set.range m) = ⊤) (hm : ∀ a i, w i • m a = 0)
    {M₀ : Type u} [AddCommGroup M₀] [Module W M₀] {m₀ : Fin n → M₀}
    (hm₀ : Submodule.span W (Set.range m₀) = ⊤)
    (hrel : ∀ P : Fin n → W, ∑ a, P a • m₀ a = 0 → ∑ a, π (P a) • m a = 0)
    (hpres : ∀ y : Fin n → D, ∑ a, y a • m a = 0 →
      (fun a => (Submodule.Quotient.mk (y a) : orbitQuotient w)) ∈ Submodule.span D
        (Set.range fun P : LinearMap.ker (Fintype.linearCombination W m₀) =>
          fun a => (Submodule.Quotient.mk (π ((P : Fin n → W) a)) : orbitQuotient w)))
    (hM₀ : ∀ (N : Type w) [AddCommGroup N] [Module W N],
      (∀ l (y : N), ∃ a : ℕ, x l ^ a • y = 0) → ∀ g : M₀ →ₗ[W] N, g = 0)
    (hext : ∀ (T : Type w) [AddCommGroup T] [Module W T],
      (∀ l (y : T), ∃ a : ℕ, x l ^ a • y = 0) →
        ∀ φ : LinearMap.ker (Fintype.linearCombination W m₀) →ₗ[W] T,
          ∃ ψ' : (Fin n → W) →ₗ[W] T,
            ∀ P : LinearMap.ker (Fintype.linearCombination W m₀), ψ' P = φ P) :
    Subsingleton (Ext.{w} M L (e + 1)) := by
  classical
  refine subsingleton_ext_succ π w hπw m hm (Set.range x) hgen
    (LinearMap.ker (Fintype.linearCombination W m₀)) (fun P hP => hrel P hP) hpres
    (fun q K i hi => subsingleton_ext_of_isLatticeModule k hright (w := fun j => w (f j))
      (δ := fun j => δ (f j)) (fun j a => hw (f j) a) (fun _ _ => hwc _ _) hfin b hb
      (fun i j => hdual i j) hL i (M := ModuleCat.of D K)
      ((isLatticeModule_orbitPower f hfin q).submodule (fun j a => hw (f j) a) K) hi)
    (fun i _ ⟨l, hl⟩ α => ?_) (fun T _ _ hT φ hφ => ?_) (fun T _ _ hT φ => ?_)
  · subst hl
    exact exists_pow_extAction_eq_zero (k := k) hright hw hwc hψ bd hbd π hπw (hx l) i α
  · have hq : Function.Surjective (Fintype.linearCombination W m₀) := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hm₀]
    have h := hM₀ T (fun l => hT _ ⟨l, rfl⟩)
      ((LinearMap.ker (Fintype.linearCombination W m₀)).liftQ φ (fun P hP => hφ ⟨P, hP⟩) ∘ₗ
        ((Fintype.linearCombination W m₀).quotKerEquivOfSurjective hq).symm.toLinearMap)
    refine LinearMap.ext fun P => Eq.trans ?_
      (LinearMap.congr_fun h (Fintype.linearCombination W m₀ P))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  · exact hext T (fun l => hT _ ⟨l, rfl⟩) φ

end LanglandsSatake.Transversal
