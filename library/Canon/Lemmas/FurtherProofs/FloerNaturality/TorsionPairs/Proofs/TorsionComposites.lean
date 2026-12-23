/-
Composites of triangle maps between torsion pairs of an admissible multi-diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.LabelSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.PointLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.RationalWindings
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionExchanges

/-!
# Composites of triangle maps between torsion pairs

Let a lower family of circles of an admissible multi-diagram be given with three upper ones, such
that the rational windings along the second upper family come from the first and from the third one.
When the product of the two top generators is a top generator, the triangle map from the first to
the third upper family is homotopic to the composite of those from the first to the second one and
from there to the third one.

## Main results

* `FurtherProofs.FloerNaturality.mem_torsionGenerators_between`: generators between torsion
  corners.
* `FurtherProofs.FloerNaturality.comp_upper_of_torsion`: the composites.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FloerTheory.AbsoluteGrading FurtherProofs.InvolutiveCobordism
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l o : Fin N} (hk : D.k = 1)

section Labels

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {κ κ' : H1 D.Surface} {x : D.Generator i j}
  {y : D.Generator j l} {v : D.Generator i l}
include hij hjl hil

/-- Labels of two corners of a triangle agree on the rational windings that all three families have
in common. -/
theorem apply_evalClass_eq (hy : y ∈ torsionGenerators D m j l) (ψ : D.TriClass x y v)
    (hx : x ∈ labelGenerators D m κ i j) (hv : v ∈ labelGenerators D m κ' i l)
    {A : H1 D.Surface →ₗ[ℤ] ℚ} (hi : A ∈ InvolutiveCobordism.familySpan hk m i)
    (hj : A ∈ InvolutiveCobordism.familySpan hk m j)
    (hl : A ∈ InvolutiveCobordism.familySpan hk m l) : A κ = A κ' := by
  have := D.isOfType.compactSpace
  have := D.d_add_one
  have hS : _root_.Surface.IsOfType D.Surface D.d 0 0 := (by omega : D.genus = D.d) ▸ D.isOfType
  obtain ⟨k, hk0, L, hL, e⟩ := exists_rationalClass_eq_smul _ hi
  have key : ∀ {a}, A ∈ InvolutiveCobordism.familySpan hk m a → L ∈ familySpan D a := fun h =>
    (rationalClass_mem_systemSpan_iff (isAttachingFamily_curve hk m _) hS).1
      (e ▸ zsmul_mem h k)
  have h := HasLabel.apply_eq hS (by have := D.d_pos; omega)
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
    (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
    (fun k => (D.curve_isSmoothEmbedding i k).isEmbedding)
    (fun k => (D.curve_isSmoothEmbedding j k).isEmbedding)
    (fun k => (D.curve_isSmoothEmbedding l k).isEmbedding)
    (D.w_notMem_circle' m i) (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) hy ψ hx hv hL
    (key hj) (key hl)
  refine smul_right_injective ℚ hk0 ?_
  exact (LinearMap.congr_fun e κ).symm.trans ((congrArg (Int.cast (R := ℚ)) h).trans
    (LinearMap.congr_fun e κ'))

end Labels

/-- **The product of torsion generators** consists of such when the rational windings that the outer
families have in common are among those of the middle one. -/
theorem mem_torsionGenerators_last (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} (hx : x ∈ torsionGenerators D m i j)
    (hy : y ∈ torsionGenerators D m j l) (ψ : D.TriClass x y v)
    (h : InvolutiveCobordism.familySpan hk m i ⊓ InvolutiveCobordism.familySpan hk m l ≤
      InvolutiveCobordism.familySpan hk m j) : v ∈ torsionGenerators D m i l := by
  have := D.isOfType.compactSpace
  have := D.d_add_one
  have hS : _root_.Surface.IsOfType D.Surface D.d 0 0 := (by omega : D.genus = D.d) ▸ D.isOfType
  exact labelGenerators_zero.subset (mem_labelGenerators_output hij hjl hil hy ψ (fun L hL =>
    (rationalClass_mem_systemSpan_iff (isAttachingFamily_curve hk m j) hS).1
      (h ⟨rationalClass_mem_systemSpan _ hL.1, rationalClass_mem_systemSpan _ hL.2⟩))
    (labelGenerators_zero.superset hx))

include hk in
/-- **Generators between torsion corners** are torsion generators when the windings that their
families have in common come from the two other families. -/
theorem mem_torsionGenerators_of_le (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) {x : D.Generator i j} {y : D.Generator j l} {p : D.Generator i l}
    {z : D.Generator l o} {v : D.Generator i o}
    (hx : x ∈ torsionGenerators D m i j) (hy : y ∈ torsionGenerators D m j l)
    (hz : z ∈ torsionGenerators D m l o) (hv : v ∈ torsionGenerators D m i o)
    (ψ : D.TriClass x y p) (ψ' : D.TriClass p z v)
    (h : familySpan D i ⊓ familySpan D l ≤ familySpan D i ⊓ familySpan D l ⊓ familySpan D j ⊔
      familySpan D i ⊓ familySpan D l ⊓ familySpan D o) : p ∈ torsionGenerators D m i l := by
  have := D.isOfType.compactSpace
  have := D.d_add_one
  have hS : _root_.Surface.IsOfType D.Surface D.d 0 0 := (by omega : D.genus = D.d) ▸ D.isOfType
  have hA := fun a => isAttachingFamily_curve hk m a
  have mem := fun a {L} (hL : L ∈ familySpan D a) => rationalClass_mem_systemSpan (hA a) hL
  obtain ⟨κ, hκ⟩ := exists_hasLabel hS (hA i) (hA l) (D.transverse i l hil) p.2
  refine labelGenerators_zero.subset ((labelGenerators_congr hil fun L hL => ?_).subset hκ)
  obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.1 (h hL)
  have h₁ : A 0 = A κ := Int.cast_injective (α := ℚ) (apply_evalClass_eq hk hij hjl hil hy ψ
    (labelGenerators_zero.superset hx) hκ (mem i hA.1.1) (mem j hA.2) (mem l hA.1.2))
  have h₂ : B κ = B 0 := Int.cast_injective (α := ℚ) (apply_evalClass_eq hk hil hlo hio hz ψ' hκ
    (labelGenerators_zero.superset hv) (mem i hB.1.1) (mem l hB.1.2) (mem o hB.2))
  rw [LinearMap.add_apply, LinearMap.add_apply, h₁, h₂]

section Composites

variable (r : HaveFamilyRelations hk m i j o)
  (middle : InvolutiveCobordism.familySpan hk m l ≤
    InvolutiveCobordism.familySpan hk m j ⊓ InvolutiveCobordism.familySpan hk m l ⊔
      InvolutiveCobordism.familySpan hk m l ⊓ InvolutiveCobordism.familySpan hk m o)
  (ends : InvolutiveCobordism.familySpan hk m j ⊓ InvolutiveCobordism.familySpan hk m o ≤
    InvolutiveCobordism.familySpan hk m l)
include r middle ends

/-- **Generators between torsion corners** are torsion generators when the rational windings along
the middle upper family come from the two others. -/
theorem mem_torsionGenerators_between (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hil : i ≠ l)
    (hio : i ≠ o) {x : D.Generator i j} {y : D.Generator j l} {p : D.Generator i l}
    {z : D.Generator l o} {v : D.Generator i o}
    (hx : x ∈ torsionGenerators D m i j) (hy : y ∈ torsionGenerators D m j l)
    (hz : z ∈ torsionGenerators D m l o) (hv : v ∈ torsionGenerators D m i o)
    (ψ : D.TriClass x y p) (ψ' : D.TriClass p z v) : p ∈ torsionGenerators D m i l := by
  have := D.isOfType.compactSpace
  have := D.d_add_one
  have hS : _root_.Surface.IsOfType D.Surface D.d 0 0 := (by omega : D.genus = D.d) ▸ D.isOfType
  have hi := isAttachingFamily_curve hk m i
  have hl := isAttachingFamily_curve hk m l
  obtain ⟨κ, hκ⟩ := exists_hasLabel hS hi hl (D.transverse i l hil) p.2
  have h₁ := fun {A} => apply_evalClass_eq hk (A := A) hij hjl hil hy ψ
    (labelGenerators_zero.superset hx) hκ
  have h₂ := fun {A} => apply_evalClass_eq hk (A := A) hil hlo hio hz ψ' hκ
    (labelGenerators_zero.superset hv)
  refine labelGenerators_zero.subset ((labelGenerators_congr hil fun L hL => ?_).subset hκ)
  have hLi := rationalClass_mem_systemSpan hi hL.1
  have hLl := rationalClass_mem_systemSpan hl hL.2
  -- the winding is a sum of one common to the first three families and one common to the others
  obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.1 (middle hLl)
  obtain ⟨e, he, he'⟩ := r _ (neg_mem hLi) A hA.1 (by
    rw [← hAB, neg_add_rev, neg_add_cancel_right]
    exact neg_mem hB.2)
  have hel : e ∈ InvolutiveCobordism.familySpan hk m l := by
    have h₃ := ends ⟨sub_mem hA.1 he.2, (by
      have e₁ : A - e = -(B + (-rationalClass L + e)) := by rw [← hAB]; abel
      exact e₁ ▸ neg_mem (add_mem hB.2 he'))⟩
    rw [← sub_sub_self A e]
    exact sub_mem hA.2 h₃
  have e₁ := h₁ he.1 he.2 hel
  have e₂ := h₂ (add_mem (neg_mem hLi) he.1) (add_mem (neg_mem hLl) hel) he'
  rw [LinearMap.add_apply, LinearMap.add_apply, e₁, add_left_inj] at e₂
  exact Int.cast_injective (α := ℚ) (neg_injective e₂)

/-- **Composites of two changes of the upper circles** between torsion pairs, when the product of
the two top generators is a top generator. -/
theorem comp_upper_of_torsion {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}
    {hij : i ≠ j} {hjl : j ≠ l} {hlo : l ≠ o} {hil : i ≠ l} {hjo : j ≠ o} {hio : i ≠ o}
    (hD : D.IsAdmissible) (r₁ : HaveFamilyRelations hk m i j l)
    (r₂ : HaveFamilyRelations hk m i l o) (hunit : HasTopImage Δ m hjl hlo hjo) {P R V : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (torsionGenerators D m i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l × f.levels →₀ ZMod 2)}
    {φ' : (torsionGenerators D m i l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i o × f.levels →₀ ZMod 2)}
    {φ'' : (torsionGenerators D m i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i o × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hφ' : IsUpperMap Δ m f hlo R V φ')
    (hφ'' : IsUpperMap Δ m f hjo P V φ'') : AreHomotopicAt m P V (φ' ∘ₗ φ) φ'' := by
  have hC := fun {a b : Fin N} (hab : a ≠ b) => isClassClosed_torsionGenerators m hab
  have r₃ : HaveFamilyRelations hk m j l o := .of_middle middle
  have H := fun {a b c : Fin N} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (r : HaveFamilyRelations hk m a b c) f₁ f₂ f => isProductSetting_of_pairRelations hk m hab hbc
    hac r hD (hC hab) (hC hbc) (hC hac) subset_rfl subset_rfl subset_rfl f₁ f₂ f
  have htors : ∀ y ∈ torsionGenerators D m j l, ∀ z ∈ torsionGenerators D m l o, ∀ q,
      Nonempty (D.TriClass y z q) → q ∈ torsionGenerators D m j o := fun y hy z hz q ⟨ψ⟩ =>
    mem_torsionGenerators_last hk hjl hlo hjo hy hz ψ ends
  have hmem : ∀ x ∈ torsionGenerators D m i j, ∀ p, ∀ v ∈ torsionGenerators D m i o,
      ∀ y ∈ torsionGenerators D m j l, ∀ z ∈ torsionGenerators D m l o,
        Nonempty (D.TriClass x y p) → Nonempty (D.TriClass p z v) → p ∈ torsionGenerators D m i l :=
    fun x hx p v hv y hy z hz ⟨ψ⟩ ⟨ψ'⟩ => mem_torsionGenerators_between hk r middle ends hij
      hjl hlo hil hio hx hy hz hv ψ ψ'
  exact comp_upper_of_homotopic (H hij hjl hil r₁ f .minus f) (H hil hlo hio r₂ f .minus f)
    (H hjl hlo hjo r₃ .minus .minus .minus) (H hij hjo hio r f .minus f) htors hmem
    (fun hJ ht hu => areHomotopicCoefficients_right_of_torsion hJ hk hD r₁ r₂ r₃ r htors hmem ht hu)
    hunit hP hR hV hφ hφ' hφ''

end Composites

/-- **Changes of the lower and of the upper circles** between torsion pairs commute when the
windings of each middle pair come from the pairs before and after it. -/
theorem comp_comm_of_torsion {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}
    {hij : i ≠ j} {hjl : j ≠ l} {hlo : l ≠ o} {hil : i ≠ l} {hjo : j ≠ o} {hio : i ≠ o}
    (hD : D.IsAdmissible) (r₁ : HaveFamilyRelations hk m i j l)
    (r₂ : HaveFamilyRelations hk m i l o) (r₃ : HaveFamilyRelations hk m j l o)
    (r₄ : HaveFamilyRelations hk m i j o)
    (hA : familySpan D i ⊓ familySpan D l ≤
      familySpan D i ⊓ familySpan D l ⊓ familySpan D j ⊔
        familySpan D i ⊓ familySpan D l ⊓ familySpan D o)
    (hB : familySpan D j ⊓ familySpan D o ≤ familySpan D i)
    (ht : ∀ {Q}, Δ.IsRegularPath 3 i j hij Q → ∃ θ,
      IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) Q θ)
    (hu : ∀ {Q}, Δ.IsRegularPath 3 l o hlo Q → ∃ θ,
      IsTopGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m) Q θ) {R P' P V : D.PathOn}
    (hR : Δ.IsRegularPath 3 j l hjl R) (hP' : Δ.IsRegularPath 3 i l hil P')
    (hP : Δ.IsRegularPath 3 j o hjo P) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (torsionGenerators D m j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l × f.levels →₀ ZMod 2)}
    {φ' : (torsionGenerators D m j o × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i o × f.levels →₀ ZMod 2)}
    {ψ : (torsionGenerators D m j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m j o × f.levels →₀ ZMod 2)}
    {ψ' : (torsionGenerators D m i l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i o × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hij R P' φ) (hφ' : IsLowerMap Δ m f hij P V φ')
    (hψ : IsUpperMap Δ m f hlo R P ψ) (hψ' : IsUpperMap Δ m f hlo P' V ψ') :
    AreHomotopicAt m R V (ψ' ∘ₗ φ) (φ' ∘ₗ ψ) := by
  have hC := fun {a b : Fin N} (hab : a ≠ b) => isClassClosed_torsionGenerators m hab
  have H := fun {a b c : Fin N} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (r : HaveFamilyRelations hk m a b c) f₁ f₂ f => isProductSetting_of_pairRelations hk m hab hbc
    hac r hD (hC hab) (hC hbc) (hC hac) subset_rfl subset_rfl subset_rfl f₁ f₂ f
  have hmem : ∀ y ∈ torsionGenerators D m j l, ∀ p, ∀ v ∈ torsionGenerators D m i o,
      ∀ x ∈ torsionGenerators D m i j, ∀ z ∈ torsionGenerators D m l o,
        Nonempty (D.TriClass x y p) → Nonempty (D.TriClass p z v) → p ∈ torsionGenerators D m i l :=
    fun y hy p v hv x hx z hz ⟨ψ⟩ ⟨ψ'⟩ =>
      mem_torsionGenerators_of_le hk hij hjl hil hlo hio hx hy hz hv ψ ψ' hA
  have hmem' : ∀ y ∈ torsionGenerators D m j l, ∀ p, ∀ v ∈ torsionGenerators D m i o,
      ∀ x ∈ torsionGenerators D m i j, ∀ z ∈ torsionGenerators D m l o,
        Nonempty (D.TriClass y z p) → Nonempty (D.TriClass x p v) → p ∈ torsionGenerators D m j o :=
    fun y _ p v hv x hx z _ _ ⟨ψ⟩ => labelGenerators_zero.subset
      (mem_labelGenerators_second hij hjo hio hx ψ hB (labelGenerators_zero.superset hv))
  exact comp_comm_of_homotopic (H hij hjl hil r₁ .minus f f) (H hil hlo hio r₂ f .minus f)
    (H hjl hlo hjo r₃ f .minus f) (H hij hjo hio r₄ .minus f f)
    (fun hJ ht hu => areHomotopicCoefficients_outer_of_torsion hJ hk hD r₁ r₂ r₃ r₄ hmem hmem' ht
      hu) hmem hmem' ht hu hR hP' hP hV hφ hφ' hψ hψ'

end FurtherProofs.FloerNaturality
