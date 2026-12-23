/-
The scheme glued from the quotients of charts modulo a group.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.OpenGluing
import Canon.Lemmas.FurtherProofs.BundleQuotient.Transition

/-!
# The quotient of a stack with charts modulo a group

Let charts modulo a group with a normalised integral cover a stack.  The quotients of the charts are
glued along the transition maps to a scheme with a map from the stack.

## Main definitions and results

* `AlgebraicGeometry.QuotientCharts.toInvariants`: the map from the base of a family over a chart to
  the quotient of the chart.
* `AlgebraicGeometry.QuotientCharts.quotient_hom_ext`: maps from schemes over the quotient of a
  chart are determined by their values on families.
* `AlgebraicGeometry.QuotientCharts.IsAtlas.nonempty_quotient`: the quotient exists.
-/

noncomputable section

universe u v w

open TensorProduct CategoryTheory Limits RightComodule RightComodule.IsAlgebraCoaction
open CategoryTheory.Functor.IsFiberedInGroupoids

namespace AlgebraicGeometry.QuotientCharts

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (CommRingCat.of k))} {ι : Type u}
  (A : QuotientCharts H π ι) {μ : H →ₗ[k] k}

/-- The map from the base of a family over a chart to the quotient of the chart. -/
def toInvariants {i : ι} {z : Y} (f : z ⟶ A.obj i) : (π.obj z).left ⟶ Spec (.of (A.invariants i)) :=
  (π.map f ≫ (A.base i).hom ≫ algHomEquivSpec (A.invariants i).val).left

variable {A}

theorem toInvariants_eq {i : ι} {z : Y} (f : z ⟶ A.obj i) : A.toInvariants f =
    (π.map f ≫ (A.base i).hom).left ≫ (A.isAlgebraCoaction i).toQuotient :=
  congrArg Over.Hom.left (Category.assoc (π.map f) (A.base i).hom _).symm

@[reassoc]
theorem map_toInvariants {i : ι} {z w : Y} (l : w ⟶ z) (f : z ⟶ A.obj i) :
    (π.map l).left ≫ A.toInvariants f = A.toInvariants (l ≫ f) :=
  congrArg Over.Hom.left (by simp :
    π.map l ≫ π.map f ≫ (A.base i).hom ≫ algHomEquivSpec (A.invariants i).val = π.map (l ≫ f) ≫ _)

theorem toInvariants_id {i : ι} : A.toInvariants (𝟙 (A.obj i)) =
    ((A.base i).hom ≫ algHomEquivSpec (A.invariants i).val).left :=
  congrArg Over.Hom.left (by simp :
    π.map (𝟙 _) ≫ (A.base i).hom ≫ algHomEquivSpec (A.invariants i).val = _)

/-- Every point of the quotient of a chart is the image of one of the chart. -/
theorem exists_toInvariants_eq (hμ : IsNormalizedIntegral μ) {i : ι}
    (x : Spec (.of (A.invariants i))) :
    ∃ s : (π.obj (A.obj i)).left, A.toInvariants (𝟙 (A.obj i)) s = x := by
  obtain ⟨s, rfl⟩ := (A.isAlgebraCoaction i).surjective_comap_invariants hμ x
  refine ⟨(A.base i).inv.left s, ?_⟩
  have h : (A.base i).inv ≫ π.map (𝟙 _) ≫ (A.base i).hom = 𝟙 _ := by simp
  rw [toInvariants_eq]
  exact congrArg (fun f : (Spec (.of (A.B i))).asOver (Spec (.of k)) ⟶ _ =>
    (A.isAlgebraCoaction i).toQuotient (f.left s)) h

variable [π.IsFiberedInGroupoids]

/-- Maps from a scheme over the quotient of a chart are determined by their values on families. -/
theorem quotient_hom_ext (hμ : IsNormalizedIntegral μ) {i : ι} {P Z : Scheme.{u}}
    (p : P ⟶ Spec (.of (A.invariants i))) {h h' : P ⟶ Z}
    (H : ∀ ⦃z : Y⦄ (f : z ⟶ A.obj i) (v : (π.obj z).left ⟶ P),
      v ≫ p = A.toInvariants f → v ≫ h = v ≫ h') : h = h' := by
  let t := (A.isAlgebraCoaction i).toQuotient
  obtain ⟨y, f, e, hf, -⟩ := exists_inverseImage (A.base i) (pullback.snd p t)
  have := ((A.isAlgebraCoaction i).isAveraging hμ).epi_of_isPullback (IsPullback.of_hasPullback p t)
  rw [← cancel_epi (pullback.fst p t), ← cancel_epi e.hom, ← Category.assoc, ← Category.assoc]
  refine H f _ ?_
  rw [Category.assoc, pullback.condition, ← Category.assoc, toInvariants_eq, hf]
  rfl

namespace IsAtlas

variable (hA : A.IsAtlas)
include hA

omit [π.IsFiberedInGroupoids] in
/-- A family over a chart goes to the part of the quotient in another one where their ratio is not
zero. -/
theorem toInvariants_mem_meet {i j : ι} {z : Y} (f : z ⟶ A.obj i) (s : (π.obj z).left) :
    A.toInvariants f s ∈ hA.meet i j ↔
      A.ratio i j ∉ PrimeSpectrum.asIdeal ((π.map f ≫ (A.base i).hom).left s) := by
  rw [toInvariants_eq]
  rfl

/-- Where two ratios are not zero a family over one chart has local maps to the two others. -/
theorem exists_hom_charts {i j l : ι} {z : Y} (f : z ⟶ A.obj i) (s : (π.obj z).left)
    (hj : A.toInvariants f s ∈ hA.meet i j) (hl : A.toInvariants f s ∈ hA.meet i l) :
    ∃ (w : Y) (g : w ⟶ z) (_ : w ⟶ A.obj j) (_ : w ⟶ A.obj l),
      IsOpenImmersion (π.map g).left ∧ s ∈ Set.range (π.map g).left := by
  obtain ⟨w, g, f', hg, t, rfl⟩ := hA.exists_hom_chart f s ((hA.toInvariants_mem_meet f s).1 hj)
  obtain ⟨w', g', f'', hg', t', rfl⟩ := hA.exists_hom_chart (j := l) (g ≫ f) t
    ((hA.toInvariants_mem_meet _ _).1 (by rwa [← map_toInvariants]))
  exact ⟨w', g' ≫ g, g' ≫ f', f'', by rw [π.map_comp, Over.comp_left]; infer_instance,
    t', by rw [π.map_comp]; rfl⟩

/-- **The quotient exists.** -/
theorem nonempty_quotient (hμ : IsNormalizedIntegral μ) : Nonempty A.Quotient := by
  choose m hm using hA.exists_transition hμ
  have hm' {i j : ι} {z : Y} (f : z ⟶ A.obj i) (f' : z ⟶ A.obj j)
      {v : (π.obj z).left ⟶ (hA.meet i j).toScheme}
      (hv : v ≫ (hA.meet i j).ι = A.toInvariants f) : v ≫ m i j = A.toInvariants f' := by
    obtain ⟨v', h₁, h₂⟩ := hm i j z f f'
    obtain rfl : v = v' := by rw [← cancel_mono (hA.meet i j).ι, hv]; exact h₁.symm
    exact h₂
  obtain ⟨G, c, hc, hG, hcm, hmem, hdesc⟩ := Scheme.exists_glued
    (X := fun i => Spec (.of (A.invariants i))) (U := hA.meet) (m := m)
    (fun i => by
      have : (⟨A.ratio i i, hA.ratio_mem_invariants i i⟩ : A.invariants i) = 1 :=
        Subtype.ext (hA.ratio_self i)
      rw [meet, this]
      exact PrimeSpectrum.basicOpen_one)
    (fun i => quotient_hom_ext hμ (hA.meet i i).ι fun z f v hv => (hm' f f hv).trans hv.symm)
    (fun i j l x hx => by
      obtain ⟨s, hs⟩ := exists_toInvariants_eq hμ x.1
      obtain ⟨w, g, f, f', hg, t, rfl⟩ := hA.exists_hom_charts (𝟙 (A.obj i)) s (hs ▸ x.2) (hs ▸ hx)
      obtain ⟨v, h₁, h₂⟩ := hm i j w (g ≫ 𝟙 _) f
      have hx' : v t = x := Subtype.ext (by
        rw [← hs, ← Scheme.Hom.comp_apply, map_toInvariants]
        exact congrArg (fun q : _ ⟶ Spec (.of (A.invariants i)) => q t) h₁)
      rw [← hx', ← Scheme.Hom.comp_apply, show v ≫ m i j = A.toInvariants f from h₂,
        hA.toInvariants_mem_meet]
      exact hA.ratio_notMem f f' t)
    (fun i j l P a b c h₁ h₂ => quotient_hom_ext hμ (a ≫ (hA.meet i j).ι) fun z f v hv =>
      left_hom_ext (π := π) fun s => by
        obtain ⟨w, g, f', f'', hg, hs⟩ := hA.exists_hom_charts (j := j) (l := l) f s
          (by rw [← hv]; exact (a (v s)).2) (by rw [← hv, h₁]; exact (b (v s)).2)
        refine ⟨w, g, hg, hs, ?_⟩
        have h₃ := hm' (g ≫ f) f' (v := (π.map g).left ≫ v ≫ a) (by
          rw [← map_toInvariants, ← hv]; simp)
        have h₄ := hm' (g ≫ f) f'' (v := (π.map g).left ≫ v ≫ b) (by
          rw [← map_toInvariants, ← hv, h₁]; simp)
        have h₅ := hm' f' f'' (v := (π.map g).left ≫ v ≫ c) (by
          rw [← h₃]; simp [h₂])
        simpa using h₅.trans h₄.symm)
  have hc' {i j : ι} {z : Y} (f : z ⟶ A.obj i) (f' : z ⟶ A.obj j) :
      A.toInvariants f ≫ c i = A.toInvariants f' ≫ c j := by
    obtain ⟨v, h₁, h₂⟩ := hm i j z f f'
    exact (congrArg (· ≫ c i) h₁).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (v ≫ ·) (hcm i j)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ c j) h₂))))
  let b (i : ι) : Spec (.of (A.invariants i)) ⟶ Spec (.of k) :=
    ((Spec (.of (A.invariants i))).asOver (Spec (.of k))).hom
  have hb {i : ι} {z : Y} (f : z ⟶ A.obj i) : A.toInvariants f ≫ b i = (π.obj z).hom :=
    Over.w (π.map f ≫ (A.base i).hom ≫ algHomEquivSpec (A.invariants i).val)
  obtain ⟨g, hg⟩ := hdesc b fun i j => quotient_hom_ext hμ (hA.meet i j).ι fun z f v hv =>
    left_hom_ext (π := π) fun s => by
      obtain ⟨w, l, f', hl, hs⟩ := hA.exists_hom_chart (j := j) f s
        ((hA.toInvariants_mem_meet f s).1 (by rw [← hv]; exact (v s).2))
      refine ⟨w, l, hl, hs, ?_⟩
      have h₁ := hm' (l ≫ f) f' (v := (π.map l).left ≫ v) (by
        rw [← map_toInvariants, ← hv, Category.assoc])
      rw [← Category.assoc v, hv, ← Category.assoc v, ← Category.assoc, map_toInvariants, hb,
        ← Category.assoc, ← Category.assoc, h₁, hb]
  choose φ hφ using fun y => exists_left_hom (π := π) (y := y) (Z := G)
    (fun z _ a => ∃ (i : ι) (f : z ⟶ A.obj i), a = A.toInvariants f ≫ c i)
    (fun s => by
      obtain ⟨i, z, g, f, hg, hs⟩ := hA.exists_hom y s
      exact ⟨z, g, _, ⟨i, f, rfl⟩, hg, hs⟩)
    (by
      rintro w z z' g g' _ _ l l' ⟨i, f, rfl⟩ ⟨j, f', rfl⟩ -
      rw [map_toInvariants_assoc, map_toInvariants_assoc, hc'])
  refine ⟨{
    pt := Over.mk g
    q :=
      { app := fun y => Over.homMk (φ y) (left_hom_ext (π := π) fun s => ?_)
        naturality := fun y y' h => Over.OverMorphism.ext (left_hom_ext (π := π) fun s => ?_) }
    chart := fun i => Over.homMk (c i) (hg i)
    isOpenImmersion := hc
    q_obj := fun i => Over.OverMorphism.ext ?_
    exists_mem_range := hG
    mem_range_iff := fun i j s => hmem i j _ }⟩
  · obtain ⟨i, z, g', f, hl, hs⟩ := hA.exists_hom y s
    refine ⟨z, g', hl, hs, ?_⟩
    rw [← Category.assoc, hφ y g' _ ⟨i, f, rfl⟩, Over.w (π.map g'), ← hb f, ← hg, Category.assoc]
    rfl
  · obtain ⟨i, z, g', f, hl, hs⟩ := hA.exists_hom y s
    refine ⟨z, g', hl, hs, ?_⟩
    have h₁ := hφ y g' _ ⟨i, f, rfl⟩
    have h₂ := hφ y' (g' ≫ h) _ ⟨i, f, rfl⟩
    rw [π.map_comp, Over.comp_left, Category.assoc, ← h₁] at h₂
    exact h₂.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  · have h₁ := hφ (A.obj i) (𝟙 _) _ ⟨i, 𝟙 _, rfl⟩
    rw [π.map_id, Over.id_left, Category.id_comp] at h₁
    exact (h₁.trans (congrArg (· ≫ c i) toInvariants_id)).trans (Category.assoc _ _ _)

end IsAtlas

end AlgebraicGeometry.QuotientCharts

end
