import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.HomologyColimit
import Canon.Lemmas.InfinityCat.RightComplete.AdjacentChains
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Telescopes of sequences of complexes indexed by the integers

The telescope of a sequence `X k ⟶ X (k + 1)` of cochain complexes is the cone of `1` minus the
shift on the sum of the terms.  Cochains out of it are families of cochains on the terms in two
adjacent degrees.  If in degree `p` the cohomology of `X k` vanishes for `k < p` and the
transition maps are isomorphisms from `p` on, and the same holds in degree `p + 1` with `p + 1`,
then the leg of every `k ≥ p` is an isomorphism in degree `p`: one minus the shift has a left
inverse on the sums of cohomology, and its cokernel is the stable value.

## Main definitions and results

* `InfinityCat.RightCompleteness.telescope`, `InfinityCat.RightCompleteness.toTelescope`,
  `InfinityCat.RightCompleteness.betweenLeg`.
* `InfinityCat.RightCompleteness.telescope_ext`,
  `InfinityCat.RightCompleteness.exists_telescope_desc`: cochains out of it.
* `InfinityCat.RightCompleteness.isIso_homologyMap_toTelescope`: its cohomology.
-/

universe w v u

open CategoryTheory Limits CochainComplex.HomComplex

noncomputable section

namespace InfinityCat.RightCompleteness

variable {A : Type u} [Category.{v} A] [Abelian A]

/-! ### One minus the shift on a sum -/

section Shift

variable {H : ℤ → A} (g : ∀ k, H k ⟶ H (k + 1)) {S : A} {e : ∀ k, H k ⟶ S}
  (hS : IsColimit (Cofan.mk S fun j : Level.{w} ↦ e j.down)) {D : S ⟶ S}
  (hD : ∀ k, e k ≫ D = e k - g k ≫ e (k + 1)) {c : ℤ}
  (hzero : ∀ k, k < c → IsZero (H k)) (hiso : ∀ k, c ≤ k → IsIso (g k))

/-- A family out of the terms from `c` on, given at `c` and by its steps. -/
theorem exists_family {Q : A} (base : H c ⟶ Q)
    (step : ∀ k, c ≤ k → (H k ⟶ Q) → (H (k + 1) ⟶ Q)) :
    ∃ φ : ∀ k, H k ⟶ Q, φ c = base ∧ ∀ k (h : c ≤ k), φ (k + 1) = step k h (φ k) := by
  classical
  refine ⟨fun k ↦ if h : c ≤ k then Int.leInduction (motive := fun n _ ↦ H n ⟶ Q) base step k h
    else 0, ?_, fun k h ↦ ?_⟩
  · exact (dif_pos le_rfl).trans (Int.leInduction_base (motive := fun n _ ↦ H n ⟶ Q) base step)
  · exact (dif_pos (show c ≤ k + 1 by omega)).trans
      ((Int.leInduction_add_one (motive := fun n _ ↦ H n ⟶ Q) base step k h).trans
        (congrArg (step k h) (dif_pos h).symm))

include hS hD hzero hiso

/-- One minus the shift has a left inverse, and the sum retracts onto the stable term with
kernel its image. -/
theorem exists_splitting : ∃ (s : S ⟶ S) (π : S ⟶ H c),
    D ≫ s = 𝟙 S ∧ D ≫ π = 0 ∧ e c ≫ π = 𝟙 (H c) ∧ π ≫ e c + s ≫ D = 𝟙 S := by
  obtain ⟨t, ht₀, ht⟩ := exists_family (H := H) (c := c) (0 : H c ⟶ S)
    fun k h x ↦ (have := hiso k h; inv (g k) ≫ (x - e k))
  obtain ⟨π, hπ₀, hπ⟩ := exists_family (H := H) (c := c) (𝟙 (H c))
    fun k h x ↦ (have := hiso k h; inv (g k) ≫ x)
  let s : S ⟶ S := Cofan.IsColimit.desc hS fun j ↦ t j.down
  let p : S ⟶ H c := Cofan.IsColimit.desc hS fun j ↦ π j.down
  have hes : ∀ k, e k ≫ s = t k := fun k ↦ Cofan.IsColimit.fac hS _ ⟨k⟩
  have hep : ∀ k, e k ≫ p = π k := fun k ↦ Cofan.IsColimit.fac hS _ ⟨k⟩
  refine ⟨s, p, Cofan.IsColimit.hom_ext hS _ _ fun ⟨k⟩ ↦ ?_,
    Cofan.IsColimit.hom_ext hS _ _ fun ⟨k⟩ ↦ ?_, (hep c).trans hπ₀,
    Cofan.IsColimit.hom_ext hS _ _ fun ⟨k⟩ ↦ ?_⟩
  · change e k ≫ D ≫ s = e k ≫ 𝟙 S
    rw [Category.comp_id, ← Category.assoc, hD, Preadditive.sub_comp, Category.assoc, hes, hes]
    rcases lt_or_ge k c with h | h
    · exact (hzero k h).eq_of_src _ _
    · have := hiso k h
      rw [ht k h, IsIso.hom_inv_id_assoc, sub_sub_cancel]
  · change e k ≫ D ≫ p = e k ≫ 0
    rw [comp_zero, ← Category.assoc, hD, Preadditive.sub_comp, Category.assoc, hep, hep]
    rcases lt_or_ge k c with h | h
    · exact (hzero k h).eq_of_src _ _
    · have := hiso k h
      rw [hπ k h, IsIso.hom_inv_id_assoc, sub_self]
  · change e k ≫ (p ≫ e c + s ≫ D) = e k ≫ 𝟙 S
    rw [Category.comp_id, Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hep, hes]
    rcases lt_or_ge k c with h | h
    · exact (hzero k h).eq_of_src _ _
    induction k, h using Int.leInduction with
    | base => rw [hπ₀, ht₀, Category.id_comp, zero_comp, add_zero]
    | succ k h ih =>
      have := hiso k h
      rw [hπ k h, ht k h, Category.assoc, Category.assoc, ← Preadditive.comp_add,
        IsIso.inv_comp_eq, Preadditive.sub_comp, hD, ← add_sub_assoc, ih, sub_sub_cancel]

/-- One minus the shift is a monomorphism. -/
theorem mono_shift : Mono D := by
  obtain ⟨s, π, hs, -⟩ := exists_splitting g hS hD hzero hiso
  exact mono_of_mono_fac hs

/-- The legs from `c` on are isomorphisms onto a cokernel of one minus the shift. -/
theorem isIso_leg_comp {Q : A} (q : S ⟶ Q) [Epi q] (hq : D ≫ q = 0)
    (hex : (ShortComplex.mk D q hq).Exact) {k : ℤ} (hk : c ≤ k) : IsIso (e k ≫ q) := by
  obtain ⟨s, π, -, hπ, hec, hsum⟩ := exists_splitting g hS hD hzero hiso
  induction k, hk using Int.leInduction with
  | base =>
    refine ⟨hex.desc π hπ, ?_, ?_⟩
    · rw [Category.assoc, ShortComplex.Exact.g_desc hex π hπ, hec]
    · rw [← cancel_epi q, reassoc_of% (ShortComplex.Exact.g_desc hex π hπ), Category.comp_id]
      conv_rhs => rw [← Category.id_comp q, ← hsum, Preadditive.add_comp, Category.assoc,
        Category.assoc, hq, comp_zero, add_zero]
  | succ k h ih =>
    have := hiso k h
    have he : g k ≫ e (k + 1) ≫ q = e k ≫ q := by
      have h := congrArg (· ≫ q) (hD k)
      simp only [Category.assoc, hq, comp_zero, Preadditive.sub_comp] at h
      exact (sub_eq_zero.1 h.symm).symm
    have : IsIso (g k ≫ e (k + 1) ≫ q) := by rw [he]; exact ih
    exact IsIso.of_isIso_comp_left (g k) _

end Shift

/-! ### The telescope -/

variable [HasColimitsOfShape (Discrete Level.{w}) A] {X : ℤ → CochainComplex A ℤ}
  (f : ∀ k, X k ⟶ X (k + 1))

/-- The sum of the terms of a sequence. -/
abbrev levelSum (X : ℤ → CochainComplex A ℤ) : CochainComplex A ℤ :=
  ∐ fun j : Level.{w} ↦ X j.down

/-- The inclusion of a term in the sum. -/
abbrev toLevelSum (X : ℤ → CochainComplex A ℤ) (k : ℤ) : X k ⟶ levelSum.{w} X :=
  Sigma.ι (fun j : Level.{w} ↦ X j.down) ⟨k⟩

/-- One minus the shift on the sum of the terms. -/
def shiftDifference : levelSum.{w} X ⟶ levelSum.{w} X :=
  Sigma.desc fun j : Level.{w} ↦
    toLevelSum X j.down - f j.down ≫ toLevelSum X (j.down + 1)

theorem toLevelSum_shiftDifference (k : ℤ) :
    toLevelSum.{w} X k ≫ shiftDifference f = toLevelSum X k - f k ≫ toLevelSum X (k + 1) :=
  Sigma.ι_desc (fun j : Level.{w} ↦ toLevelSum X j.down - f j.down ≫ toLevelSum X (j.down + 1))
    ⟨k⟩

/-- The telescope of a sequence: the cone of one minus the shift. -/
abbrev telescope : CochainComplex A ℤ := CochainComplex.mappingCone (shiftDifference.{w} f)

/-- The leg of a term into the telescope. -/
def toTelescope (k : ℤ) : X k ⟶ telescope.{w} f :=
  toLevelSum X k ≫ CochainComplex.mappingCone.inr (shiftDifference f)

/-- The homotopy between the legs of two adjacent terms. -/
def betweenLeg (k : ℤ) : Cochain (X k) (telescope.{w} f) (-1) :=
  (Cochain.ofHom (toLevelSum X k)).comp (CochainComplex.mappingCone.inl (shiftDifference f))
    (zero_add (-1))

/-- The homotopy joins the leg to the one of the next term. -/
theorem δ_betweenLeg (k : ℤ) : δ (-1) 0 (betweenLeg.{w} f k) =
    Cochain.ofHom (toTelescope f k) - Cochain.ofHom (f k ≫ toTelescope f (k + 1)) := by
  rw [betweenLeg, δ_ofHom_comp, CochainComplex.mappingCone.δ_inl, ← Cochain.ofHom_comp,
    ← Category.assoc, toLevelSum_shiftDifference, Preadditive.sub_comp, Category.assoc,
    Cochain.ofHom_sub]
  rfl

/-- The terms of the sum in one degree form a sum. -/
def isColimitLevelSumX (X : ℤ → CochainComplex A ℤ) (p : ℤ) :
    IsColimit (Cofan.mk ((levelSum.{w} X).X p) fun j : Level.{w} ↦ (toLevelSum X j.down).f p) :=
  isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval A (ComplexShape.up ℤ) p) _ _
    (coproductIsCoproduct fun j : Level.{w} ↦ X j.down)

/-- Cochains out of the sum are determined on the terms. -/
theorem levelSum_ext {V : CochainComplex A ℤ} {n : ℤ} {ψ ψ' : Cochain (levelSum.{w} X) V n}
    (h : ∀ k, (Cochain.ofHom (toLevelSum X k)).comp ψ (zero_add n) =
      (Cochain.ofHom (toLevelSum X k)).comp ψ' (zero_add n)) : ψ = ψ' := by
  ext p q hpq
  refine Cofan.IsColimit.hom_ext (isColimitLevelSumX X p) _ _ fun j ↦ ?_
  simpa using Cochain.congr_v (h j.down) p q hpq

/-- A family of cochains on the terms gives one on the sum. -/
theorem exists_levelSum_desc {V : CochainComplex A ℤ} {n : ℤ}
    (φ : ∀ k, Cochain (X k) V n) : ∃ ψ : Cochain (levelSum.{w} X) V n,
      ∀ k, (Cochain.ofHom (toLevelSum X k)).comp ψ (zero_add n) = φ k := by
  refine ⟨Cochain.mk fun p q hpq ↦ Cofan.IsColimit.desc (isColimitLevelSumX X p)
    fun j ↦ (φ j.down).v p q hpq, fun k ↦ ?_⟩
  ext p q hpq
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
  exact Cofan.IsColimit.fac (isColimitLevelSumX X p) _ ⟨k⟩

/-- Cochains out of the telescope are determined on the legs and homotopies. -/
theorem telescope_ext {V : CochainComplex A ℤ} {n n' : ℤ} (hn : -1 + n = n')
    {ψ : Cochain (telescope.{w} f) V n}
    (h₀ : ∀ k, (Cochain.ofHom (toTelescope f k)).comp ψ (zero_add n) = 0)
    (h₁ : ∀ k, (betweenLeg f k).comp ψ hn = 0) : ψ = 0 := by
  refine (CochainComplex.mappingCone.ext_cochain_from_iff (shiftDifference f) n' n
    (by omega)).2 ⟨levelSum_ext fun k ↦ ?_, levelSum_ext fun k ↦ ?_⟩
  · rw [← Cochain.comp_assoc_of_first_is_zero_cochain, Cochain.comp_zero, Cochain.comp_zero]
    exact h₁ k
  · rw [← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp, Cochain.comp_zero,
      Cochain.comp_zero]
    exact h₀ k

/-- Families of cochains on the terms in two adjacent degrees come from the telescope. -/
theorem exists_telescope_desc {V : CochainComplex A ℤ} {n n' : ℤ} (hn : -1 + n = n')
    (φ₀ : ∀ k, Cochain (X k) V n) (φ₁ : ∀ k, Cochain (X k) V n') :
    ∃ ψ : Cochain (telescope.{w} f) V n,
      (∀ k, (Cochain.ofHom (toTelescope f k)).comp ψ (zero_add n) = φ₀ k) ∧
        ∀ k, (betweenLeg f k).comp ψ hn = φ₁ k := by
  obtain ⟨b, hb⟩ := exists_levelSum_desc.{w} φ₀
  obtain ⟨a, ha⟩ := exists_levelSum_desc.{w} φ₁
  refine ⟨CochainComplex.mappingCone.descCochain (shiftDifference f) a b (by omega),
    fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [toTelescope, Cochain.ofHom_comp, Cochain.comp_assoc_of_first_is_zero_cochain,
      CochainComplex.mappingCone.inr_descCochain, hb]
  · rw [betweenLeg, Cochain.comp_assoc_of_first_is_zero_cochain,
      CochainComplex.mappingCone.inl_descCochain, ha]

/-! ### The cohomology of the telescope -/

variable [HasExactColimitsOfShape (Discrete Level.{w}) A]

/-- The cohomology of the sum is the sum of the cohomologies. -/
def isColimitHomologyLevelSum (X : ℤ → CochainComplex A ℤ) (p : ℤ) :
    IsColimit (Cofan.mk ((levelSum.{w} X).homology p) fun j : Level.{w} ↦
      HomologicalComplex.homologyMap (toLevelSum X j.down) p) :=
  isColimitCofanMkObjOfIsColimit (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) p) _ _
    (coproductIsCoproduct fun j : Level.{w} ↦ X j.down)

omit [HasExactColimitsOfShape (Discrete Level.{w}) A] in
/-- One minus the shift on the sum of the cohomologies. -/
theorem homologyMap_toLevelSum_shiftDifference (p k : ℤ) :
    HomologicalComplex.homologyMap (toLevelSum.{w} X k) p ≫
        HomologicalComplex.homologyMap (shiftDifference f) p =
      HomologicalComplex.homologyMap (toLevelSum X k) p -
        HomologicalComplex.homologyMap (f k) p ≫
          HomologicalComplex.homologyMap (toLevelSum X (k + 1)) p := by
  rw [← HomologicalComplex.homologyMap_comp, toLevelSum_shiftDifference,
    HomologicalComplex.homologyMap_sub, HomologicalComplex.homologyMap_comp]

attribute [local instance] HasDerivedCategory.standard

/-- **The cohomology of the telescope.**  If the cohomology of the terms in the degrees `p` and
`p + 1` is stationary from the term of that index on and zero before it, the legs from `p` on are
isomorphisms in degree `p`. -/
theorem isIso_homologyMap_toTelescope {p : ℤ}
    (hzero : ∀ q, p ≤ q → ∀ j < q, IsZero ((X j).homology q))
    (hiso : ∀ q, p ≤ q → ∀ j, q ≤ j → IsIso (HomologicalComplex.homologyMap (f j) q))
    {k : ℤ} (hk : p ≤ k) :
    IsIso (HomologicalComplex.homologyMap (toTelescope.{w} f k) p) := by
  let Φ := shiftDifference.{w} f
  have hT := DerivedCategory.mappingCone_triangle_distinguished Φ
  have hmono : ∀ q, p ≤ q → Mono (HomologicalComplex.homologyMap Φ q) := fun q hq ↦
    mono_shift.{w} _ (isColimitHomologyLevelSum X q) (homologyMap_toLevelSum_shiftDifference f q)
      (hzero q hq) (hiso q hq)
  have hepi : Epi (HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr Φ) p) := by
    have := hmono (p + 1) (by omega)
    refine (CochainComplex.homologyMap_exact₃_of_distTriang _ hT p (p + 1)).epi_f ?_
    exact (cancel_mono (HomologicalComplex.homologyMap Φ (p + 1))).1
      ((CochainComplex.homologyδOfTriangle_homologyMap _ hT p (p + 1)).trans zero_comp.symm)
  rw [toTelescope, HomologicalComplex.homologyMap_comp]
  exact isIso_leg_comp.{w} _ (isColimitHomologyLevelSum X p)
    (homologyMap_toLevelSum_shiftDifference f p) (hzero p le_rfl) (hiso p le_rfl)
    (HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr Φ) p) _
    (CochainComplex.homologyMap_exact₂_of_distTriang _ hT p) hk

end InfinityCat.RightCompleteness
