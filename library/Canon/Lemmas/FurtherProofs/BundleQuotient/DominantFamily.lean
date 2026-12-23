/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.FurtherProofs.BundleQuotient.DenseSemistable
import Canon.Lemmas.FurtherProofs.BundleQuotient.Points
import Canon.Lemmas.SatakeCategory.SmoothDifferentiallySimple
import Canon.Lemmas.Unicity.Density
import Mathlib.RingTheory.DualNumber

/-!
# Families that dominate the quotient of a stack

Let smooth connected charts modulo a connected group cover a stack. A family over an integral scheme
whose members have no first-order deformations outside the family dominates the quotient.

## Main results

* `AlgebraicGeometry.QuotientCharts.Quotient.exists_hom_affine`: maps from a family to a chart, near a
  point that goes to the quotient of the chart.
* `AlgebraicGeometry.QuotientCharts.Quotient.isDominant_q_app`: families with all deformations of
  their members dominate the quotient.
* `AlgebraicGeometry.QuotientCharts.Quotient.isProper_of_isDominant`: a quotient dominated by a proper
  family is proper.
-/

noncomputable section

universe u v w

open CategoryTheory Limits RightComodule TensorProduct
open CategoryTheory.Functor.IsFiberedInGroupoids
open ClassicalLanglands.BunG (pointAlgHom pointAlgHom_apply)

namespace AlgebraicGeometry.QuotientCharts.Quotient

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (CommRingCat.of k))} [π.IsFiberedInGroupoids] {ι : Type u}
  {A : QuotientCharts H π ι} (Q : A.Quotient)

omit Q in
/-- A map from a family over a point to a family `y` goes through every family that is `y` near its
image. -/
theorem exists_comp_eq_of_subsingleton {w y z : Y} [Subsingleton (π.obj z).left] (m : z ⟶ y)
    (p : w ⟶ y) [IsOpenImmersion (π.map p).left] {s : (π.obj z).left}
    (hs : (π.map m).left s ∈ Set.range (π.map p).left) : ∃ n : z ⟶ w, n ≫ p = m := by
  have h : Set.range (π.map m).left ⊆ Set.range (π.map p).left := by
    rintro _ ⟨t, rfl⟩
    exact Subsingleton.elim s t ▸ hs
  let c : π.obj z ⟶ π.obj w := Over.homMk (IsOpenImmersion.lift (π.map p).left (π.map m).left h) (by
    rw [← Over.w (π.map p), IsOpenImmersion.lift_fac_assoc, Over.w])
  obtain ⟨n, ⟨-, hn⟩, -⟩ := existsUnique_lift p m c
    (Over.OverMorphism.ext (IsOpenImmersion.lift_fac (π.map p).left (π.map m).left h))
  exact ⟨n, hn⟩

/-- A family maps to a chart, over an affine scheme, near each point that goes to the quotient of the
chart. -/
theorem exists_hom_affine (hA : A.IsAtlas) {y : Y} {i : ι} {s : (π.obj y).left}
    (h : (Q.q.app y).left s ∈ Set.range (Q.chartMap i)) :
    ∃ (z : Y) (g : z ⟶ y) (_ : z ⟶ A.obj i) (R : Type u) (_ : CommRing R) (_ : Algebra k R)
      (_ : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))),
      IsOpenImmersion (π.map g).left ∧ s ∈ Set.range (π.map g).left := by
  obtain ⟨j, w, g, f, hg, t, rfl⟩ := hA.exists_hom y s
  have h₁ : (π.map f ≫ (A.base j).hom) ≫ algHomEquivSpec (A.invariants j).val ≫ Q.chart j =
      π.map g ≫ Q.q.app y := by
    rw [Category.assoc, ← Q.q_obj]
    exact (Q.q.naturality f).trans (Q.q.naturality g).symm
  obtain ⟨w', g', f', hg', t', rfl⟩ := hA.exists_hom_chart f t ((Q.mem_range_iff j i _).mp (by
    have h₂ := congrArg (fun a : π.obj w ⟶ Q.pt ↦ a.left t) h₁
    exact h₂ ▸ h))
  obtain ⟨z, l, R, _, _, e, hl, t'', rfl⟩ := exists_affineRestriction w' t'
  refine ⟨z, l ≫ g' ≫ g, l ≫ f', R, _, _, e, ?_, t'', ?_⟩
  · rw [π.map_comp, π.map_comp, Over.comp_left, Over.comp_left]
    infer_instance
  · simp

/-- **A quotient dominated by a proper family is proper.** -/
theorem isProper_of_isDominant [Algebra.FiniteType k H] [∀ i, Algebra.FiniteType k (A.B i)]
    {μ : H →ₗ[k] k} (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ) {y : Y}
    [UniversallyClosed (π.obj y).hom] [IsDominant (Q.q.app y).left] : IsProper Q.pt.hom := by
  have := Q.isSeparated hA hμ
  have := Q.locallyOfFiniteType hμ
  have h₁ : UniversallyClosed ((Q.q.app y).left ≫ Q.pt.hom) := by
    rw [show (Q.q.app y).left ≫ Q.pt.hom = (π.obj y).hom from Over.w (Q.q.app y)]
    infer_instance
  have := UniversallyClosed.of_comp_of_isSeparated (Q.q.app y).left Q.pt.hom
  have := UniversallyClosed.of_comp_surjective (Q.q.app y).left Q.pt.hom
  exact {}

variable [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H]

/-- A function on a chart that vanishes at the members of a family over an open part of its base, and
at their translates, vanishes on all translates of the family. -/
theorem map_coact_eq_zero (hA : A.IsAtlas) {y z : Y} [IsIntegral (π.obj y).left]
    [LocallyOfFiniteType (π.obj y).hom] {W : (π.obj y).left.Opens}
    (hW : (W : Set (π.obj y).left).Nonempty) {i : ι} {a : A.B i}
    (ha : ∀ {w : Y} (e : π.obj w ≅ (Spec (.of k)).asOver (Spec (.of k))) (f : w ⟶ A.obj i)
      (v : w ⟶ y) (x : A.B i →ₐ[k] k), A.LiesOver e f x → Set.range (π.map v).left ⊆ W → x a = 0)
    (g : z ⟶ y) [IsOpenImmersion (π.map g).left] {f : z ⟶ A.obj i} {R : Type u} [CommRing R]
    [Algebra k R] [Nontrivial R] {e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))}
    {b : A.B i →ₐ[k] R} (hb : A.LiesOver e f b) :
    Algebra.TensorProduct.map b (AlgHom.id k H) ((A.isAlgebraCoaction i).algHom a) = 0 := by
  let j : Spec (.of R) ⟶ (π.obj y).left := (e.inv ≫ π.map g).left
  have hj : IsOpenImmersion j := by
    have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
    exact IsOpenImmersion.comp e.inv.left (π.map g).left
  have : Nonempty (Spec (.of R)) := inferInstanceAs (Nonempty (PrimeSpectrum R))
  have : IsIntegral (Spec (.of R)) := isIntegral_of_isOpenImmersion j
  have : IsDomain R := (affine_isIntegral_iff (.of R)).1 this
  have : Algebra.FiniteType k R := by
    have h₁ : j ≫ (π.obj y).hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) :=
      Over.w (e.inv ≫ π.map g)
    have h₂ : LocallyOfFiniteType (j ≫ (π.obj y).hom) := inferInstance
    rw [h₁, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h₂
    exact RingHom.finiteType_algebraMap.1 h₂
  have := LanglandsSatake.isDomain_tensorProduct (k := k) R H
  obtain ⟨_, hp, p, rfl⟩ := nonempty_preirreducible_inter W.isOpen j.isOpenEmbedding.isOpen_range hW
    (Set.range_nonempty _)
  obtain ⟨_, ⟨r, rfl⟩, hpr, hr⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show p ∈ (j ⁻¹ᵁ W : Set (Spec (.of R))) from hp) (j ⁻¹ᵁ W).isOpen
  have : Algebra.FiniteType k (R ⊗[k] H) :=
    .trans (inferInstance : Algebra.FiniteType k R) inferInstance
  have hr₀ : (r ⊗ₜ 1 : R ⊗[k] H) ≠ 0 := fun h₀ ↦ hpr <| by
    have h₁ : r = 0 := Algebra.TensorProduct.includeLeft_injective (S := k)
      (algebraMap k H).injective (h₀.trans (map_zero _).symm)
    exact h₁ ▸ zero_mem _
  refine (mul_eq_zero.1 ?_).resolve_left hr₀
  by_contra hne
  obtain ⟨φ, hφ⟩ := Unicity.exists_algHom_apply_ne_zero (k := k) hne
  rw [map_mul, mul_ne_zero_iff] at hφ
  obtain ⟨w, e', f₁, f₂, h₁, h₂⟩ := hA.exists_hom_translate
    ((φ.comp Algebra.TensorProduct.includeLeft).comp b) (φ.comp Algebra.TensorProduct.includeRight)
  obtain ⟨l, hl⟩ := exists_hom_of_comp_eq hb h₁ (φ.comp Algebra.TensorProduct.includeLeft) rfl
  refine hφ.2 (Eq.trans ?_ (ha e' f₂ (l ≫ g) _ h₂ ?_))
  · have h₃ : φ.comp (Algebra.TensorProduct.map b (AlgHom.id k H)) = Algebra.TensorProduct.lift
        ((φ.comp Algebra.TensorProduct.includeLeft).comp b)
        (φ.comp Algebra.TensorProduct.includeRight) fun _ _ ↦ Commute.all _ _ := by
      ext <;> simp
    exact DFunLike.congr_fun h₃ _
  · rintro _ ⟨t, rfl⟩
    have h₃ : π.map (l ≫ g) = e'.hom ≫ algHomEquivSpec (φ.comp Algebra.TensorProduct.includeLeft) ≫
        e.inv ≫ π.map g := by
      rw [← reassoc_of% hl, e.hom_inv_id_assoc, π.map_comp]
    rw [h₃]
    refine hr (a := algHomEquivSpec (φ.comp Algebra.TensorProduct.includeLeft) |>.left
      (e'.hom.left t)) fun h₄ ↦ ?_
    exact (PrimeSpectrum.isPrime (e'.hom.left t : PrimeSpectrum k)).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h₄ (hφ.1.isUnit))

/-- **Families with all deformations dominate the quotient.** Let every object over the dual numbers
whose closed fibre is a member of a family over an open part `W` of its base map to the family. Then
the base dominates the quotient. -/
theorem isDominant_q_app [CharZero k] [∀ i, IsDomain (A.B i)] [∀ i, Algebra.Smooth k (A.B i)]
    [IrreducibleSpace Q.pt.left] (hA : A.IsAtlas) {y : Y} [IsIntegral (π.obj y).left]
    [LocallyOfFiniteType (π.obj y).hom] {W : (π.obj y).left.Opens}
    (hW : (W : Set (π.obj y).left).Nonempty)
    (h : ∀ {w z : Y} (_ : π.obj w ≅ (Spec (.of k)).asOver (Spec (.of k)))
      (_ : π.obj z ≅ (Spec (.of (TrivSqZeroExt k k))).asOver (Spec (.of k))) (v : w ⟶ y),
      Set.range (π.map v).left ⊆ W → (w ⟶ z) → Nonempty (z ⟶ y)) :
    IsDominant (Q.q.app y).left := by
  have hq {a b : Y} (l : a ⟶ b) : π.map l ≫ Q.q.app b = Q.q.app a :=
    (Q.q.naturality l).trans (Category.comp_id _)
  obtain ⟨j, hj⟩ := exists_specOver_mem (π.obj y) hW
  obtain ⟨i, hi⟩ := Q.exists_mem_range ((Q.q.app y).left (j.left (IsLocalRing.closedPoint k)))
  -- The functions on the chart that vanish at the members over `W`.
  let S : Set (A.B i →ₐ[k] k) := {x | ∃ (w : Y)
    (e : π.obj w ≅ (Spec (.of k)).asOver (Spec (.of k))) (f : w ⟶ A.obj i) (v : w ⟶ y),
      A.LiesOver e f x ∧ Set.range (π.map v).left ⊆ W}
  let I : Ideal (A.B i) := ⨅ x ∈ S, RingHom.ker x
  have hI {a : A.B i} : a ∈ I ↔ ∀ x ∈ S, x a = 0 := by simp [I]
  have hsub {R : Type u} [CommRing R] [Algebra k R] [Subsingleton (PrimeSpectrum R)] {z : Y}
      (e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))) : Subsingleton (π.obj z).left :=
    ((Over.forget _).mapIso e).hom.homeomorph.injective.subsingleton (β := PrimeSpectrum R)
  have hS : S.Nonempty := by
    obtain ⟨w, e, v, hv⟩ := exists_hom_of_spec j
    have := hsub e
    have hw (t : (π.obj w).left) :
        (π.map v).left t = j.left (IsLocalRing.closedPoint k) := by
      rw [hv]
      exact congrArg j.left (Subsingleton.elim (α := PrimeSpectrum k) (e.hom.left t) _)
    obtain ⟨f⟩ := Q.nonempty_hom_chart hA (z := w) (i := i)
      (s := e.inv.left (IsLocalRing.closedPoint k)) (by
        rw [← hq v]
        change (Q.q.app y).left ((π.map v).left _) ∈ _
        rwa [hw])
    obtain ⟨x, hx⟩ := exists_liesOver e f
    exact ⟨x, w, e, f, v, hx, by rintro _ ⟨t, rfl⟩; exact hw t ▸ hj⟩
  have hder (D : Derivation k (A.B i) (A.B i)) (a : A.B i) (ha : a ∈ I) : D a ∈ I := by
    refine hI.2 fun x ⟨w, e, f, v, hf, hv⟩ ↦ ?_
    have hδ (a b) : (x.toLinearMap ∘ₗ D.toLinearMap) (a * b) =
        x a • (x.toLinearMap ∘ₗ D.toLinearMap) b + x b • (x.toLinearMap ∘ₗ D.toLinearMap) a := by
      simp
    obtain ⟨z, e', f', hf'⟩ := exists_hom_liesOver (pointAlgHom x _ hδ)
    obtain ⟨l, -⟩ := exists_hom_of_comp_eq hf' hf (TrivSqZeroExt.fstHom k k k)
      (AlgHom.ext fun a ↦ (pointAlgHom_apply x _ hδ a).1)
    obtain ⟨m⟩ := h e e' v hv l
    have : Module.Finite k (TrivSqZeroExt k k) := inferInstanceAs (Module.Finite k (k × k))
    have : IsArtinianRing (TrivSqZeroExt k k) := .of_finite k _
    have := hsub e'
    let s : (π.obj z).left := e'.inv.left (IsLocalRing.closedPoint (TrivSqZeroExt k k))
    have hs : (Q.q.app y).left ((π.map m).left s) ∈ Set.range (Q.chartMap i) := by
      have h₁ := congrArg (fun a : π.obj z ⟶ Q.pt ↦ a.left s) ((hq m).trans (Q.q_app hf'))
      exact h₁ ▸ ⟨_, rfl⟩
    obtain ⟨q, p, f₀, R, _, _, e₀, hp, hsp⟩ := Q.exists_hom_affine hA hs
    obtain ⟨n, hn⟩ := exists_comp_eq_of_subsingleton m p hsp
    obtain ⟨b, hb⟩ := exists_liesOver e₀ f₀
    obtain ⟨c, hc⟩ : ∃ c : R →ₐ[k] TrivSqZeroExt k k, algHomEquivSpec c = e'.inv ≫ π.map n ≫ e₀.hom :=
      ⟨_, algHomEquivSpec.apply_symm_apply _⟩
    have h₁ : A.LiesOver e' (n ≫ f₀) (c.comp b) := by
      rw [LiesOver, algHomEquivSpec_comp, hc, π.map_comp, Category.assoc, hb]
      simp
    obtain ⟨γ, hγ⟩ := hA.exists_eq_translate e' h₁ hf'
    have : Nontrivial R := c.toRingHom.domain_nontrivial
    have h₂ := map_coact_eq_zero hA hW (fun e f v x hx hv ↦ hI.1 ha x ⟨_, e, f, v, hx, hv⟩) p hb
    have h₃ : Algebra.TensorProduct.lift (c.comp b) γ (fun _ _ ↦ Commute.all _ _) =
        (Algebra.TensorProduct.lift c γ fun _ _ ↦ Commute.all _ _).comp
          (Algebra.TensorProduct.map b (AlgHom.id k H)) := by
      ext <;> simp
    have h₄ := (DFunLike.congr_fun hγ a).trans ((DFunLike.congr_fun h₃ _).trans
      ((congrArg _ h₂).trans (map_zero _)))
    exact (pointAlgHom_apply x _ hδ a).2.symm.trans (congrArg TrivSqZeroExt.snd h₄)
  have hI₀ : I = ⊥ := by
    by_contra hne
    obtain ⟨x, hx⟩ := hS
    have h₁ := SatakeCategory.eq_top_of_derivation_mem (k := k) I hne hder
    exact one_ne_zero ((map_one x).symm.trans (hI.1 (h₁ ▸ Submodule.mem_top : (1 : A.B i) ∈ I) x hx))
  refine ⟨dense_iff_inter_open.2 fun U hU hU' ↦ ?_⟩
  obtain ⟨_, hp, p, rfl⟩ := nonempty_preirreducible_inter (X := Q.pt.left) hU
    (Q.chartMap i).isOpenEmbedding.isOpen_range hU' ⟨_, hi⟩
  obtain ⟨_, ⟨a, rfl⟩, hpa, ha⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show p ∈ Q.chartMap i ⁻¹' U from hp) (hU.preimage (Q.chartMap i).continuous)
  have ha₀ : (a : A.B i) ∉ I := fun h₀ ↦ hpa <| by
    have h₁ : a = 0 := Subtype.ext ((Submodule.mem_bot _).1 (hI₀ ▸ h₀))
    exact h₁ ▸ zero_mem _
  obtain ⟨x, ⟨w, e, f, v, hf, hv⟩, hx⟩ : ∃ x ∈ S, x a ≠ 0 := by simpa [hI] using ha₀
  let t : (π.obj w).left := e.inv.left (IsLocalRing.closedPoint k)
  have h₁ := congrArg (fun a : π.obj w ⟶ Q.pt ↦ a.left t) ((hq v).trans (Q.q_app hf))
  refine ⟨_, h₁ ▸ ha (a := (algHomEquivSpec (x.comp (A.invariants i).val)).left (e.hom.left t))
    fun h₂ ↦ ?_, (π.map v).left t, rfl⟩
  exact (PrimeSpectrum.isPrime (e.hom.left t : PrimeSpectrum k)).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h₂ hx.isUnit)

end AlgebraicGeometry.QuotientCharts.Quotient
