import Canon.Lemmas.ClassicalLanglands.Exponential.Pullback

/-!
# The universal property of the pullback of a D-module

A map of D-modules from the pullback `F^* M` is a map from `M` that follows the functions and the
vector fields by the chain rule. This determines the pullback, and the pullback along a composite
is the composite of the pullbacks.

## Main results

* `FurtherNotions.LanglandsTests.existsUnique_pullback_hom`: the universal property.
* `FurtherNotions.LanglandsTests.exists_pullback_comp_iso`: the pullback along a composite.
-/

noncomputable section

open CategoryTheory AffineDModule

open MvPolynomial (pderiv aeval)

universe u

namespace FurtherNotions.LanglandsTests

variable {k : Type u} [CommRing k] {σ τ : Type} [Fintype τ] (F : τ → MvPolynomial σ k)
  (M : ModuleCat.{u} (WeylAlgebra k τ))

/-- The functions act on the pullback through the first factor. -/
theorem ofPolynomial_smul_tmul (q p : MvPolynomial σ k) (m : functions M) :
    WeylAlgebra.ofPolynomial q • (show pullback F M from pullbackTmul F M p m) =
      (show pullback F M from pullbackTmul F M (q * p) m) :=
  (Connection.ofPolynomial_smul_section _ q (pullbackTmul F M p m)).trans
    (smul_pullbackTmul F M q p m)

/-- The sections of the pullback are generated over the functions by the inverse images of
sections. -/
theorem pullback_section_induction {P : pullback F M → Prop} (x : pullback F M) (zero : P 0)
    (smul : ∀ (p : MvPolynomial σ k) (m : M),
      P (WeylAlgebra.ofPolynomial p • pullbackSection F M m))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  refine pullback_induction F M (P := P) x zero (fun p m => ?_) add
  have h := smul p m
  rwa [show WeylAlgebra.ofPolynomial p • pullbackSection F M m =
    (show pullback F M from pullbackTmul F M p m) from
      (ofPolynomial_smul_tmul F M p 1 m).trans (by rw [mul_one])] at h

/-- The chain rule on inverse images of sections. -/
theorem D_smul_pullbackSection (i : σ) (m : M) :
    (WeylAlgebra.D i : WeylAlgebra k σ) • pullbackSection F M m =
      ∑ j, WeylAlgebra.ofPolynomial (pderiv i (F j)) •
        pullbackSection F M ((WeylAlgebra.D j : WeylAlgebra k τ) • m) := by
  let n : functions M := m
  have h : pullbackDel F M i (pullbackTmul F M 1 n) =
      ∑ j, pullbackTmul F M (pderiv i (F j) * 1) (del M j n) := by
    rw [pullbackDel_tmul, Derivation.map_one_eq_zero, zero_pullbackTmul, zero_add]
    simp only [one_mul, mul_one]
  refine (Connection.D_smul_section _ i (pullbackTmul F M 1 n)).trans (h.trans ?_)
  exact Finset.sum_congr rfl fun j _ => (ofPolynomial_smul_tmul F M _ 1 _).symm

variable {M} in
/-- An additive map from `M` to a module over the functions on the source that turns functions into
their composites with `F` extends to the pullback. -/
theorem exists_pullback_addHom {N : Type*} [AddCommGroup N] [Module (MvPolynomial σ k) N]
    (f : M →+ N) (hO : ∀ (q : MvPolynomial τ k) (m : M),
      f (WeylAlgebra.ofPolynomial q • m) = aeval F q • f m) :
    ∃ h : pullback F M →+ N, (∀ m : M, h (pullbackSection F M m) = f m) ∧
      ∀ (p : MvPolynomial σ k) (x : pullback F M),
        h (WeylAlgebra.ofPolynomial p • x) = p • h x := by
  let := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  let b : MvPolynomial σ k →+ functions M →+ N :=
    { toFun := fun p => (DistribSMul.toAddMonoidHom N p).comp f
      map_zero' := AddMonoidHom.ext fun m => zero_smul _ (f m)
      map_add' := fun p q => AddMonoidHom.ext fun m => add_smul p q (f m) }
  have hb : ∀ (q : MvPolynomial τ k) (p : MvPolynomial σ k) (m : functions M),
      b (aeval F q * p) m = b p (q • m) := fun q p m => by
    show (aeval F q * p) • f m = p • f (WeylAlgebra.ofPolynomial q • (show M from m))
    rw [hO, smul_smul, mul_comm]
  let h : pullback F M →+ N := TensorProduct.liftAddHom b hb
  have hh : ∀ (p : MvPolynomial σ k) (m : M),
      h (WeylAlgebra.ofPolynomial p • pullbackSection F M m) = p • f m :=
    fun p m => (congrArg h ((ofPolynomial_smul_tmul F M p 1 m).trans (by rw [mul_one]))).trans rfl
  refine ⟨h, fun m => ?_, fun p x => ?_⟩
  · have e := hh 1 m
    rwa [map_one, one_smul, one_smul] at e
  · induction x using pullback_section_induction with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | smul q m => rw [smul_smul, ← map_mul, hh, hh, mul_smul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

variable {M} in
/-- **The universal property of the pullback**: an additive map `f` from `M` to a D-module on the
source which turns functions into their composites with `F` and satisfies the chain rule
`∂_i (f m) = ∑_j (∂_i F_j) f (∂_j m)` comes from exactly one map of D-modules from `F^* M`. -/
theorem existsUnique_pullback_hom {N : ModuleCat.{u} (WeylAlgebra k σ)} (f : M →+ N)
    (hO : ∀ (q : MvPolynomial τ k) (m : M),
      f (WeylAlgebra.ofPolynomial q • m) = WeylAlgebra.ofPolynomial (aeval F q) • f m)
    (hD : ∀ (i : σ) (m : M), (WeylAlgebra.D i : WeylAlgebra k σ) • f m =
      ∑ j, WeylAlgebra.ofPolynomial (pderiv i (F j)) •
        f ((WeylAlgebra.D j : WeylAlgebra k τ) • m)) :
    ∃! g : pullback F M ⟶ N, ∀ m : M, g.hom (pullbackSection F M m) = f m := by
  obtain ⟨h, h1, hp⟩ : ∃ h : pullback F M →+ N, (∀ m : M, h (pullbackSection F M m) = f m) ∧
      ∀ (p : MvPolynomial σ k) (x : pullback F M),
        h (WeylAlgebra.ofPolynomial p • x) = WeylAlgebra.ofPolynomial p • h x :=
    exists_pullback_addHom F (N := functions N) f hO
  have hlin : ∀ (a : WeylAlgebra k σ) x, h (a • x) = a • h x := by
    refine ExponentialPullback.map_smul_of_generators h hp fun i x => ?_
    induction x using pullback_section_induction with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | smul p m =>
      rw [smul_smul, WeylAlgebra.D_mul_ofPolynomial, add_smul, map_add, mul_smul,
        D_smul_pullbackSection, hp, hp, hp, map_sum, h1, smul_smul, WeylAlgebra.D_mul_ofPolynomial,
        add_smul, mul_smul, hD]
      simp only [hp, h1]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  refine ⟨ModuleCat.ofHom (X := pullback F M) (Y := N)
    { toFun := h
      map_add' := h.map_add
      map_smul' := hlin }, h1, fun g hg => ?_⟩
  ext x
  induction x using pullback_section_induction with
  | zero => rw [map_zero, map_zero]
  | smul p m =>
    rw [map_smul, map_smul, hg]
    exact congrArg _ (h1 m).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The inverse image of sections, as an additive map. -/
def sectionHom : M →+ pullback F M :=
  AddMonoidHom.mk' (pullbackSection F M) (pullbackTmul_add F M 1)

/-- The inverse image of a function times a section. -/
theorem sectionHom_smul (q : MvPolynomial τ k) (m : M) :
    sectionHom F M (WeylAlgebra.ofPolynomial q • m) =
      WeylAlgebra.ofPolynomial (aeval F q) • sectionHom F M m :=
  (pullbackTmul_smul F M 1 q m).trans (ofPolynomial_smul_tmul F M _ 1 m).symm

/-- The pullback along a composite is the composite of the pullbacks, by the isomorphism that
matches the inverse images of sections. -/
theorem exists_pullback_comp_iso {υ : Type} [Fintype υ] (G : υ → MvPolynomial τ k)
    (M : ModuleCat.{u} (WeylAlgebra k υ)) :
    ∃ e : pullback (fun l => aeval F (G l)) M ≅ pullback F (pullback G M),
      ∀ m : M, e.hom.hom (pullbackSection _ M m) =
        pullbackSection F (pullback G M) (pullbackSection G M m) := by
  have hFG : ∀ q, aeval (fun l => aeval F (G l)) q = aeval F (aeval G q) := fun q => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hs : ∀ {N : ModuleCat.{u} (WeylAlgebra k σ)} (f : M → N) (i : σ) (m : M),
      ∑ l, WeylAlgebra.ofPolynomial (pderiv i (aeval F (G l))) •
          f ((WeylAlgebra.D l : WeylAlgebra k υ) • m) =
        ∑ j, WeylAlgebra.ofPolynomial (pderiv i (F j)) •
          ∑ l, WeylAlgebra.ofPolynomial (aeval F (pderiv j (G l))) •
            f ((WeylAlgebra.D l : WeylAlgebra k υ) • m) := fun f i m => by
    simp only [pderiv_aeval, map_sum, Finset.sum_smul, Finset.smul_sum, smul_smul, ← map_mul,
      mul_comm (aeval F _)]
    exact Finset.sum_comm
  obtain ⟨u, hu, -⟩ := existsUnique_pullback_hom (fun l => aeval F (G l))
    (N := pullback F (pullback G M)) ((sectionHom F (pullback G M)).comp (sectionHom G M))
    (fun q m => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, sectionHom_smul, sectionHom_smul, hFG])
    (fun i m => by
      rw [hs]
      refine (D_smul_pullbackSection F (pullback G M) i (sectionHom G M m)).trans
        (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
      refine (congrArg (sectionHom F (pullback G M)) (D_smul_pullbackSection G M j m)).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => sectionHom_smul F _ _ _)
  let N := pullback (fun l => aeval F (G l)) M
  let : Module (MvPolynomial τ k) N :=
    Module.compHom N ((WeylAlgebra.ofPolynomial (R := k) (σ := σ)).comp (aeval F)).toRingHom
  obtain ⟨h, h1, hp⟩ := exists_pullback_addHom G (N := N) (sectionHom _ M) fun q m => by
    rw [sectionHom_smul, hFG]
    rfl
  have hp' : ∀ q x, h (WeylAlgebra.ofPolynomial q • x) =
      (WeylAlgebra.ofPolynomial (aeval F q) : WeylAlgebra k σ) • h x := hp
  obtain ⟨v, hv, -⟩ := existsUnique_pullback_hom F (N := N) h hp' fun i x => by
    induction x using pullback_section_induction with
    | zero => simp only [smul_zero, map_zero, Finset.sum_const_zero]
    | smul q m =>
      have hl : ∀ j, h ((WeylAlgebra.D j : WeylAlgebra k τ) • pullbackSection G M m) =
          ∑ l, (WeylAlgebra.ofPolynomial (aeval F (pderiv j (G l))) : WeylAlgebra k σ) •
            sectionHom _ M ((WeylAlgebra.D l : WeylAlgebra k υ) • m) := fun j => by
        simp only [D_smul_pullbackSection, map_sum, hp', h1]
      have hm : (WeylAlgebra.D i : WeylAlgebra k σ) • sectionHom _ M m = _ :=
        (D_smul_pullbackSection (fun l => aeval F (G l)) M i m).trans (hs (sectionHom _ M) i m)
      rw [hp', h1, smul_smul, WeylAlgebra.D_mul_ofPolynomial, add_smul, mul_smul, hm]
      simp only [smul_smul, WeylAlgebra.D_mul_ofPolynomial, add_smul, map_add, hp', h1]
      rw [pderiv_aeval, map_sum, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul, hp', hl, smul_add, smul_smul, smul_smul, smul_smul, ← map_mul, ← map_mul,
        ← map_mul, mul_comm (aeval F q), mul_comm (aeval F (pderiv j q))]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy, Finset.sum_add_distrib]
  refine ⟨⟨u, v, ?_, ?_⟩, hu⟩
  · obtain ⟨w, -, hw⟩ := existsUnique_pullback_hom (fun l => aeval F (G l)) (N := N)
      (sectionHom _ M) (sectionHom_smul _ M) (D_smul_pullbackSection _ M)
    exact (hw (u ≫ v) fun m => (congrArg v.hom (hu m)).trans ((hv _).trans (h1 m))).trans
      (hw (𝟙 N) fun m => rfl).symm
  · obtain ⟨w, -, hw⟩ := existsUnique_pullback_hom F (N := pullback F (pullback G M))
      (sectionHom F (pullback G M)) (sectionHom_smul F _) (D_smul_pullbackSection F _)
    refine (hw (v ≫ u) fun x => ?_).trans (hw (𝟙 _) fun m => rfl).symm
    refine (congrArg u.hom (hv x)).trans ?_
    induction x using pullback_section_induction with
    | zero => rw [map_zero, map_zero, map_zero]
    | smul q m =>
      rw [hp', h1, map_smul, sectionHom_smul]
      exact congrArg _ (hu m)
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- The pullback to a point is the fibre there: every element is the inverse image of a section, and
the sections with inverse image zero are those that vanish at the point. -/
theorem pullbackSection_point [IsEmpty σ] (y : τ → k) :
    Function.Surjective (pullbackSection (fun j => (MvPolynomial.C (y j) : MvPolynomial σ k)) M) ∧
      ∀ m : M, pullbackSection (fun j => (MvPolynomial.C (y j) : MvPolynomial σ k)) M m = 0 ↔
        (show functions M from m) ∈ vanishingAt y M := by
  have hy : ∀ q, aeval (fun j => (MvPolynomial.C (y j) : MvPolynomial σ k)) q =
      MvPolynomial.C (MvPolynomial.eval y q) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.eval_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p j hp => rw [map_mul, hp, MvPolynomial.aeval_X, map_mul, MvPolynomial.eval_X, map_mul]
  refine ⟨fun x => ?_, fun m => ⟨fun h => ?_, fun h => ?_⟩⟩
  · induction x using pullback_section_induction with
    | zero => exact ⟨0, map_zero (sectionHom _ M)⟩
    | smul p m =>
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective σ p
      exact ⟨WeylAlgebra.ofPolynomial (MvPolynomial.C c) • m,
        (sectionHom_smul _ M _ m).trans (by rw [hy, MvPolynomial.eval_C]; rfl)⟩
    | add x x' hx hx' =>
      obtain ⟨m, rfl⟩ := hx
      obtain ⟨m', rfl⟩ := hx'
      exact ⟨m + m', map_add (sectionHom _ M) m m'⟩
  · let N := functions M ⧸ vanishingAt y M
    let : Module (MvPolynomial σ k) N :=
      Module.compHom N (aeval (R := k) (isEmptyElim : σ → MvPolynomial τ k)).toRingHom
    obtain ⟨g, hg, -⟩ := exists_pullback_addHom (fun j => (MvPolynomial.C (y j) : MvPolynomial σ k))
      (M := M) (N := N) (vanishingAt y M).mkQ.toAddMonoidHom fun q m => by
        rw [hy]
        let n : functions M := m
        have hn : (q - MvPolynomial.C (MvPolynomial.eval y q)) • n ∈ vanishingAt y M :=
          Submodule.smul_mem_smul (by simp [RingHom.mem_ker]) trivial
        rw [sub_smul] at hn
        refine ((Submodule.Quotient.eq _).2 hn).trans ?_
        show _ = aeval (R := k) (isEmptyElim : σ → MvPolynomial τ k)
          (MvPolynomial.C (MvPolynomial.eval y q)) • (vanishingAt y M).mkQ n
        rw [MvPolynomial.aeval_C]
        rfl
    have e := hg m
    rw [h, map_zero] at e
    exact (Submodule.Quotient.mk_eq_zero _).1 e.symm
  · refine Submodule.smul_induction_on (p := fun m : functions M => sectionHom _ M m = 0) h
      (fun q hq m _ => (sectionHom_smul _ M q m).trans ?_) fun m m' h h' =>
        (map_add (sectionHom _ M) m m').trans ((congrArg₂ _ h h').trans (add_zero 0))
    rw [hy, RingHom.mem_ker.1 hq, map_zero, map_zero, zero_smul]

end FurtherNotions.LanglandsTests
