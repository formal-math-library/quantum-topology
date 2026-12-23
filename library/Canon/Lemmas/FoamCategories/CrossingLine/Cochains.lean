/-
Cochains of a Koszul factorization with values in the module of another.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.HomogeneousPart

/-!
# Morphisms and cochains

A cochain of a Koszul factorization with values in a module is a map over the ring of scalars that
vanishes on the image of the differential.  A morphism into a factorization whose rows are exact
gives one with values in the module of that factorization, its value at the empty set, and is
null-homotopic when this vanishes, whether it keeps sizes or not.  So a morphism is homotopic to
one that does not lower sizes when every cochain differs by one of the form `ψ d` from one that
sees only the empty set, and this property of the source depends only on its module.

* `FoamCat.Koszul.HasConcentratedCochains`: that property.
* `FoamCat.Koszul.HasConcentratedCochains.of_quotientEquiv`: **it depends only on the module.**
* `FoamCat.MarkedWeb.exists_isMorphism_atLeast`: **the morphism that keeps sizes.**
-/

noncomputable section

namespace FoamCat

open MvPolynomial

namespace Koszul

variable {R P P' Q : Type*} [CommRing R] [CommRing P] [CommRing P'] [CommRing Q] [Algebra R P]
  [Algebra R P'] [Algebra R Q] {m m' l : ℕ}

variable (R) in
/-- Every cochain of the factorization with values in `M` differs by some `ψ d` from one that sees
only the empty set. -/
def HasConcentratedCochains (a b : Fin m → P) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∀ φ : (Finset (Fin m) →₀ P) →ₗ[R] M, (∀ x, φ (differential a b x) = 0) →
    ∃ (φ₀ : P →ₗ[R] M) (ψ : (Finset (Fin m) →₀ P) →ₗ[R] M),
      ∀ x, φ x = φ₀ (x ∅) + ψ (differential a b x)

/-- The property is one of the module up to isomorphism. -/
theorem HasConcentratedCochains.congr {a b : Fin m → P} {M M' : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (h : HasConcentratedCochains R a b M)
    (e : M ≃ₗ[R] M') : HasConcentratedCochains R a b M' := fun φ hφ => by
  obtain ⟨φ₀, ψ, hψ⟩ := h (e.symm.toLinearMap ∘ₗ φ) fun x => by simp [hφ]
  exact ⟨e.toLinearMap ∘ₗ φ₀, e.toLinearMap ∘ₗ ψ, fun x => by
    simpa [map_add] using congrArg e (hψ x)⟩

/-- It is enough that every cochain is some `ψ d` on the elements without value at the empty
set. -/
theorem HasConcentratedCochains.of_apply_empty_eq_zero {a b : Fin m → P} {M : Type*}
    [AddCommGroup M] [Module R M]
    (h : ∀ φ : (Finset (Fin m) →₀ P) →ₗ[R] M, (∀ x, φ (differential a b x) = 0) →
      ∃ ψ : (Finset (Fin m) →₀ P) →ₗ[R] M, ∀ x, x ∅ = 0 → φ x = ψ (differential a b x)) :
    HasConcentratedCochains R a b M := fun φ hφ => by
  obtain ⟨ψ, hψ⟩ := h φ hφ
  refine ⟨(φ - ψ ∘ₗ (differential a b).restrictScalars R) ∘ₗ Finsupp.lsingle ∅, ψ, fun x => ?_⟩
  have e := hψ (x - Finsupp.single ∅ (x ∅)) (by simp)
  simp only [map_sub] at e
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
    LinearMap.restrictScalars_apply]
  linear_combination (norm := abel) e

/-- The differential takes everything into the ideal of the lowering entries at the empty set. -/
theorem differential_apply_empty_mem (a b : Fin m → P) (x : Finset (Fin m) →₀ P) :
    differential a b x ∅ ∈ Ideal.span (Set.range b) := by
  rw [differential_eq, LinearMap.add_apply, Finsupp.add_apply,
    (show AtLeast 0 x from fun S hS => absurd hS (Nat.not_lt_zero _)).raising a ∅ (by simp),
    zero_add]
  exact lowering_apply_empty_mem b x

variable [Module.Free R P] {a b : Fin m → P} {a' b' : Fin m' → P'} {w : R}

/-- **Null-homotopy.** A morphism of factorizations whose values at the empty set lie in the ideal
of the lowering entries is null-homotopic. -/
theorem exists_nullHomotopy_of_empty (hb' : IsExact b')
    (hw : ∑ r, a r * b r = algebraMap R P w) (hw' : ∑ r, a' r * b' r = algebraMap R P' w)
    (f : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'))
    (hf : ∀ x, f x ∅ ∈ Ideal.span (Set.range b'))
    (hcomm : ∀ x, f (differential a b x) = differential a' b' (f x)) :
    ∃ h : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'),
      ∀ x, f x = h (differential a b x) + differential a' b' (h x) := by
  have key : ∀ i, ∃ h : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'),
      (i = 0 → h = 0) ∧
        ∀ x, AtLeast i (f x - (h (differential a b x) + differential a' b' (h x))) := by
    intro i
    induction i with
    | zero => exact ⟨0, fun _ => rfl, fun x S hS => absurd hS (Nat.not_lt_zero _)⟩
    | succ i ih =>
      obtain ⟨h, hi, hE⟩ := ih
      let E : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P') :=
        f - (h ∘ₗ (differential a b).restrictScalars R +
          (differential a' b').restrictScalars R ∘ₗ h)
      have hEx : ∀ x, E x = f x - (h (differential a b x) + differential a' b' (h x)) :=
        fun x => rfl
      have hEcomm : ∀ x, differential a' b' (E x) = E (differential a b x) := fun x => by
        simp [hEx, hcomm, differential_differential_eq_smul hw,
          differential_differential_eq_smul hw']
        abel
      have hmem : ∀ x, ∃ y, lowering b' y = cardPart i (E x) := fun x => by
        rcases i with _ | i
        · obtain ⟨z, -, hz⟩ := exists_lowering_eq_single (T := Finset.univ) b' (p := E x ∅) (by
            rw [Finset.coe_univ, Set.image_univ, hEx, hi rfl]
            simpa using hf x)
          exact ⟨z, hz.trans (by
            rw [InCard.eq_single (inCard_cardPart 0 (E x)), cardPart_apply,
              if_pos Finset.card_empty])⟩
        · refine hb' _ (by rw [cardPart_apply, if_neg]; simp) ?_
          have hr : cardPart i (raising a' (E x)) = 0 :=
            (show AtLeast (i + 1 + 1) _ from
              (show AtLeast (i + 1) (E x) from hE x).raising a').cardPart_eq_zero (by omega)
          have e := congrArg (cardPart i) (hEcomm x)
          rw [show cardPart i (E (differential a b x)) = 0 from
            (show AtLeast (i + 1) _ from hE (differential a b x)).cardPart_eq_zero (by omega),
            differential_eq, LinearMap.add_apply, map_add, hr, zero_add, cardPart_lowering] at e
          exact e
      obtain ⟨L, hL⟩ := exists_comp_lowering (b' := b')
        (L := (cardPart i).restrictScalars R ∘ₗ E) hmem
      refine ⟨h + (cardPart (i + 1)).restrictScalars R ∘ₗ L, fun hc => absurd hc (by omega),
        fun x S hS => ?_⟩
      have hc : ∀ y, InCard (i + 1) (cardPart (i + 1) (L y)) := fun y => inCard_cardPart _ _
      have hlow : lowering b' (cardPart (i + 1) (L x)) = cardPart i (E x) := by
        rw [← cardPart_lowering, hL]
        exact (inCard_cardPart i _).cardPart_eq
      have hsplit : f x - ((h + (cardPart (i + 1)).restrictScalars R ∘ₗ L) (differential a b x) +
          differential a' b' ((h + (cardPart (i + 1)).restrictScalars R ∘ₗ L) x)) =
            E x - cardPart i (E x) - (cardPart (i + 1) (L (differential a b x)) +
              raising a' (cardPart (i + 1) (L x))) := by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          map_add, hEx, differential_eq, hlow]
        abel
      rw [hsplit, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.add_apply,
        hc _ S (by omega), (hc x).raising a' S (by omega), add_zero, sub_zero, cardPart_apply]
      split_ifs with he
      · exact sub_self _
      · rw [sub_zero, hEx]
        exact hE x S (by omega)
  obtain ⟨h, -, hh⟩ := key (m' + 1)
  exact ⟨h, fun x => sub_eq_zero.1 ((hh x).eq_zero (by omega))⟩

/-- A morphism whose value at the empty set is, modulo the rows, one that sees only the empty set
plus some `ψ d` is homotopic to a morphism that does not lower sizes. -/
theorem exists_homotopic_atLeast (hb' : IsExact b')
    (hw : ∑ r, a r * b r = algebraMap R P w) (hw' : ∑ r, a' r * b' r = algebraMap R P' w)
    (f : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'))
    (hcomm : ∀ x, f (differential a b x) = differential a' b' (f x))
    (φ₀ : P →ₗ[R] P') (ψ : (Finset (Fin m) →₀ P) →ₗ[R] P')
    (hφ : ∀ x, f x ∅ - (φ₀ (x ∅) + ψ (differential a b x)) ∈ Ideal.span (Set.range b')) :
    ∃ g h : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'),
      (∀ i x, InCard i x → AtLeast i (g x)) ∧
        (∀ x, g (differential a b x) = differential a' b' (g x)) ∧
        ∀ x, f x = g x + (h (differential a b x) + differential a' b' (h x)) := by
  -- the value at the empty set respects the rows
  have hI : ∀ p ∈ Ideal.span (Set.range b), φ₀ p ∈ Ideal.span (Set.range b') := fun p hp => by
    obtain ⟨z, hz, hz'⟩ := exists_lowering_eq_single (T := Finset.univ) b (p := p) (by
      rwa [Finset.coe_univ, Set.image_univ])
    have hd : differential a b (cardPart 1 z) ∅ = p := by
      have e := congrArg (cardPart 0) hz'
      rw [cardPart_lowering] at e
      rw [differential_eq, LinearMap.add_apply, Finsupp.add_apply,
        (inCard_cardPart 1 z).raising a ∅ (by simp), zero_add, e, cardPart_apply,
        if_pos Finset.card_empty, Finsupp.single_eq_same]
    have h₁ := hφ (differential a b (cardPart 1 z))
    rw [hd, differential_differential_eq_smul hw, map_smul] at h₁
    have h₂ : f (differential a b (cardPart 1 z)) ∅ ∈ Ideal.span (Set.range b') := by
      rw [hcomm]
      exact differential_apply_empty_mem a' b' _
    have h₃ : w • ψ (cardPart 1 z) ∈ Ideal.span (Set.range b') := by
      rw [Algebra.smul_def, ← hw']
      exact Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun r _ =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, rfl⟩))
    have e := sub_mem (sub_mem h₂ h₁) h₃
    rwa [sub_sub_cancel, add_sub_cancel_right] at e
  obtain ⟨g, hg, hg0, hgcomm⟩ := exists_morphism (a := a) hb' hw hw' φ₀ hI
  let h₁ : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P') := Finsupp.lsingle ∅ ∘ₗ ψ
  let F : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P') :=
    f - g - (h₁ ∘ₗ (differential a b).restrictScalars R +
      (differential a' b').restrictScalars R ∘ₗ h₁)
  have hFx : ∀ x, F x = f x - g x - (h₁ (differential a b x) + differential a' b' (h₁ x)) :=
    fun x => rfl
  obtain ⟨h₂, hh₂⟩ := exists_nullHomotopy_of_empty (a := a) hb' hw hw' F (fun x => by
    have hz : InCard 0 (h₁ x) := fun S hS => by
      rw [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.single_eq_of_ne]
      exact fun e => hS (e ▸ Finset.card_empty)
    have e : F x ∅ = f x ∅ - (φ₀ (x ∅) + ψ (differential a b x)) := by
      rw [hFx, differential_eq a' b', LinearMap.add_apply, hz.lowering_eq_zero, add_zero,
        Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.add_apply, (hz.raising a') ∅ (by simp),
        add_zero, hg0]
      simp [h₁, sub_sub]
    rw [e]
    exact hφ x) (fun x => by
    simp [hFx, hcomm, hgcomm, differential_differential_eq_smul hw,
      differential_differential_eq_smul hw']
    abel)
  refine ⟨g, h₁ + h₂, hg, hgcomm, fun x => ?_⟩
  have e := hh₂ x
  rw [hFx] at e
  simp only [LinearMap.add_apply, map_add]
  linear_combination (norm := abel) e

/-- **A morphism into a factorization with concentrated cochains is homotopic to one that does
not lower sizes.** -/
theorem exists_homotopic_atLeast_of_concentrated (hb' : IsExact b')
    (hw : ∑ r, a r * b r = algebraMap R P w) (hw' : ∑ r, a' r * b' r = algebraMap R P' w)
    (hC : HasConcentratedCochains R a b (P' ⧸ Ideal.span (Set.range b')))
    (f : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'))
    (hcomm : ∀ x, f (differential a b x) = differential a' b' (f x)) :
    ∃ g h : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'),
      (∀ i x, InCard i x → AtLeast i (g x)) ∧
        (∀ x, g (differential a b x) = differential a' b' (g x)) ∧
        ∀ x, f x = g x + (h (differential a b x) + differential a' b' (h x)) := by
  let π := (Ideal.Quotient.mkₐ R (Ideal.span (Set.range b'))).toLinearMap
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  obtain ⟨φ₀, ψ, hψ⟩ := hC (π ∘ₗ Finsupp.lapply ∅ ∘ₗ f) fun x => by
    simp only [LinearMap.comp_apply, Finsupp.lapply_apply, hcomm]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (differential_apply_empty_mem a' b' _)
  obtain ⟨φ₀', hφ₀⟩ := Module.projective_lifting_property π φ₀ hπ
  obtain ⟨ψ', hψ'⟩ := Module.projective_lifting_property π ψ hπ
  refine exists_homotopic_atLeast hb' hw hw' f hcomm φ₀' ψ' fun x => ?_
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  have e := hψ x
  rw [← hφ₀, ← hψ'] at e
  exact (map_sub π _ _).trans (sub_eq_zero.2 (by simpa [map_add] using e))

variable [Module.Free R Q] {c d : Fin l → Q}

/-- **The cochains depend only on the module of the factorization.** -/
theorem HasConcentratedCochains.of_quotientEquiv {M : Type*} [AddCommGroup M] [Module R M]
    (h : HasConcentratedCochains R c d M) (hb : IsExact b) (hd : IsExact d)
    (hw : ∑ r, a r * b r = algebraMap R P w) (hw' : ∑ r, c r * d r = algebraMap R Q w)
    (e : (P ⧸ Ideal.span (Set.range b)) ≃ₗ[R] (Q ⧸ Ideal.span (Set.range d))) :
    HasConcentratedCochains R a b M := fun φ hφ => by
  let πP := (Ideal.Quotient.mkₐ R (Ideal.span (Set.range b))).toLinearMap
  let πQ := (Ideal.Quotient.mkₐ R (Ideal.span (Set.range d))).toLinearMap
  have hP : ∀ p, πP p = 0 ↔ p ∈ Ideal.span (Set.range b) := fun p =>
    Ideal.Quotient.eq_zero_iff_mem
  have hQ : ∀ q, πQ q = 0 ↔ q ∈ Ideal.span (Set.range d) := fun q =>
    Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨f₀, hf₀⟩ := Module.projective_lifting_property πQ (e.toLinearMap ∘ₗ πP)
    Ideal.Quotient.mk_surjective
  obtain ⟨g₀, hg₀⟩ := Module.projective_lifting_property πP (e.symm.toLinearMap ∘ₗ πQ)
    Ideal.Quotient.mk_surjective
  have hf₀' : ∀ p, πQ (f₀ p) = e (πP p) := LinearMap.congr_fun hf₀
  have hg₀' : ∀ q, πP (g₀ q) = e.symm (πQ q) := LinearMap.congr_fun hg₀
  obtain ⟨F, hF, hF0, hFd⟩ := exists_morphism (a := a) hd hw hw' f₀ fun p hp =>
    (hQ _).1 (by rw [hf₀', (hP p).2 hp, map_zero])
  obtain ⟨G, hG, hG0, hGd⟩ := exists_morphism (a := c) hb hw' hw g₀ fun q hq =>
    (hP _).1 (by rw [hg₀', (hQ q).2 hq, map_zero])
  obtain ⟨H, hH⟩ := exists_nullHomotopy_of_empty (a := a) hb hw hw (LinearMap.id - G ∘ₗ F)
    (fun x => (hP _).1 (by simp [hG0, hF0, hg₀', hf₀'])) fun x => by simp [hFd, hGd]
  obtain ⟨φ₀, ψ, hψ⟩ := h (φ ∘ₗ G) fun y => by simp [hGd, hφ]
  refine ⟨φ₀ ∘ₗ f₀, ψ ∘ₗ F + φ ∘ₗ H, fun x => ?_⟩
  have e₁ := congrArg φ (hH x)
  rw [map_add, hφ, add_zero, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
    LinearMap.comp_apply, sub_eq_iff_eq_add] at e₁
  have e₂ := hψ (F x)
  rw [LinearMap.comp_apply, ← hFd, hF0] at e₂
  rw [e₁, e₂]
  simp only [LinearMap.comp_apply, LinearMap.add_apply]
  abel

end Koszul

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} {W W' : MarkedWeb B col} {k : Type} [CommRing k] {N : ℕ}

/-- The part of a parity and degree of a map that does not lower sizes does not lower them. -/
theorem atLeast_component {f : W.Space k →ₗ[k] W'.Space k}
    (hf : ∀ i x, Koszul.InCard i x → Koszul.AtLeast i (f x)) (ε : ZMod 2) (δ : ℤ) (i : ℕ)
    (x : W.Space k) (hx : Koszul.InCard i x) :
    Koszul.AtLeast i (component N ε δ f x) := by
  classical
  intro S hS
  rw [← x.sum_single, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hTi : T.card = i := by
    by_contra h
    exact Finsupp.mem_support_iff.1 hT (hx T h)
  induction x T using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [component_of_mem ε δ f (single_mem_piece (j := W.genDegree N T + _) rfl
      (isWeightedHomogeneous_monomial _ μ c (add_sub_cancel_left _ _).symm)),
      pieceProjection_apply, show f (Finsupp.single T (monomial μ c)) S = 0 from hf i _
        (fun U hU => Finsupp.single_eq_of_ne fun e => hU (e ▸ hTi)) S hS, map_zero, ite_self]
  | add p q hp hq => rw [Finsupp.single_add, map_add, Finsupp.add_apply, hp, hq, add_zero]

/-- **A morphism is homotopic to one of its degree that does not lower sizes**, if the cochains of
the source with values in the module of the target are concentrated. -/
theorem exists_isMorphism_atLeast {w : MvPolynomial W.BoundaryVar k}
    (hexact : Koszul.IsExact (W'.rowRight k))
    (hW : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k w)
    (hW' : ∑ r, W'.rowLeft k N r * W'.rowRight k r = W'.boundaryInclusion k w)
    (hC : letI := (W.boundaryInclusion k).toRingHom.toAlgebra
      letI := (W'.boundaryInclusion k).toRingHom.toAlgebra
      Koszul.HasConcentratedCochains (MvPolynomial W.BoundaryVar k) (W.rowLeft k N)
        (W.rowRight k) (MvPolynomial W'.Var k ⧸ Ideal.span (Set.range (W'.rowRight k))))
    {j : ℤ} {f : W.Space k →ₗ[k] W'.Space k} (hf : IsMorphism N f j) :
    ∃ g : W.Space k →ₗ[k] W'.Space k, IsMorphism N g j ∧
      (∀ i x, Koszul.InCard i x → Koszul.AtLeast i (g x)) ∧ IsNullHomotopic N (f - g) j := by
  let _ := (W.boundaryInclusion k).toRingHom.toAlgebra
  let _ := (W'.boundaryInclusion k).toRingHom.toAlgebra
  have := W.free_boundary k
  have : IsScalarTower k (MvPolynomial W.BoundaryVar k) (MvPolynomial W.Var k) :=
    IsScalarTower.of_algebraMap_eq fun c => ((W.boundaryInclusion k).commutes c).symm
  have : IsScalarTower k (MvPolynomial W.BoundaryVar k) (MvPolynomial W'.Var k) :=
    IsScalarTower.of_algebraMap_eq fun c => ((W'.boundaryInclusion k).commutes c).symm
  let fR : W.Space k →ₗ[MvPolynomial W.BoundaryVar k] W'.Space k :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun q x => by
        rw [show q • x = W.boundaryInclusion k q • x from
            Finsupp.ext fun S => by simp [Algebra.smul_def]; rfl, hf.1]
        exact Finsupp.ext fun S => by simp [Algebra.smul_def]; rfl }
  obtain ⟨g, h, hg, hgd, hfg⟩ := Koszul.exists_homotopic_atLeast_of_concentrated
    (R := MvPolynomial W.BoundaryVar k) (a := W.rowLeft k N) (b := W.rowRight k)
    (a' := W'.rowLeft k N) hexact hW hW' hC fR (LinearMap.congr_fun hf.2.2)
  have hlin : ∀ F : W.Space k →ₗ[MvPolynomial W.BoundaryVar k] W'.Space k,
      IsBoundaryLinear (F.restrictScalars k) := fun F q x => by
    have h := F.map_smul q x
    convert h using 1
    · exact congrArg F (Finsupp.ext fun S => by simp [Algebra.smul_def]; rfl)
    · exact Finsupp.ext fun S => by simp [Algebra.smul_def]; rfl
  have hD := W.isHomogeneous_differential k N
  have hD' := W'.isHomogeneous_differential k N
  let g' := component N 0 j (g.restrictScalars k)
  refine ⟨g', ⟨(hlin g).component 0 j, isHomogeneous_component 0 j _, ?_⟩,
    fun i x hx => atLeast_component hg 0 j i x hx,
    component N 1 (j - (N + 1)) (h.restrictScalars k), (hlin h).component _ _,
    isHomogeneous_component _ _ _, ?_⟩
  · rw [← component_comp_right hD, ← component_comp_left hD', add_comm (1 : ZMod 2) 0,
      add_comm ((N : ℤ) + 1) j]
    exact congrArg _ (LinearMap.ext hgd)
  · have e : f = g.restrictScalars k + (h.restrictScalars k ∘ₗ
        (W.differential k N).restrictScalars k +
          (W'.differential k N).restrictScalars k ∘ₗ h.restrictScalars k) := LinearMap.ext hfg
    rw [← component_comp_right hD, ← component_comp_left hD', show (1 : ZMod 2) + 1 = 0 from rfl,
      show (N : ℤ) + 1 + (j - (N + 1)) = j by ring, show j - (N + 1) + ((N : ℤ) + 1) = j by ring,
      ← component_add]
    conv_lhs => rw [← component_eq_self hf.2.1, e, component_add]
    exact LinearMap.ext fun x => by simp [g']

end MarkedWeb

end FoamCat

end
