/-
Maps of stacks of bundles that keep semistable bundles.
-/
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.UniqueExtension
import Canon.Lemmas.FurtherProofs.BundleQuotient.Degeneration
import Canon.Lemmas.FurtherProofs.BundleQuotient.SemistableFamilies
import Canon.Lemmas.FurtherProofs.BundleQuotient.StackFrames
import Canon.Lemmas.FurtherProofs.TwistedModuli.FixedFactor

/-!
# Maps of stacks that keep semistable bundles

Let a map from one stack of bundles to another be given on families.  Suppose that every semistable
bundle degenerates to one with a semistable image.  As semistability is open, the images of all
semistable bundles are semistable.

## Main results

* `BundleQuotient.hasSemistableAdjoint_of_isOrbitLimit`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open RightComodule
open scoped TensorProduct
open ClassicalLanglands.Picard (TwoChartCover exists_algHom_ne_zero)

namespace BundleQuotient

variable {k H H' L J : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FinitePresentation k H']
  [CommRing L] [HopfAlgebra k L] [IsDomain L] [Algebra.FiniteType k L]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {D : Setting C.toTwoChartCurve H'}
  {P : ObjectProperty (Bun X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
  {𝒜 : QuotientCharts L (P.ι ⋙ Bun.toBase) J} [∀ i, Algebra.FiniteType k (𝒜.B i)]
  {E : ∀ a : Bun X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))),
    SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) (X ⊗ a.base)}

/-- **Images of semistable bundles are semistable** if every bundle of a chart degenerates, under
the group of the atlas, to one with a semistable image. -/
theorem hasSemistableAdjoint_of_isOrbitLimit (hD : D.DetectsSemistable) (hA : 𝒜.IsAtlas)
    (hE : ∀ {a b : Bun X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (f : a ⟶ b),
      ∃ f' : Bun.image E a ⟶ Bun.image E b, f'.base = f.base)
    (h : ∀ (i : J) (x : 𝒜.B i →ₐ[k] k), ∃ z, (𝒜.isAlgebraCoaction i).IsOrbitLimit x z ∧
      ∃ (w : P.FullSubcategory)
        (e : (P.ι ⋙ Bun.toBase).obj w ≅ (Spec (.of k)).asOver (Spec (.of k)))
        (f : w ⟶ 𝒜.obj i), 𝒜.LiesOver e f z ∧ (Bun.image E w.obj).HasSemistableAdjoint)
    {a : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} (ha : P a) :
    (Bun.image E a).HasSemistableAdjoint := by
  have key (i : J) : (Bun.image E (𝒜.obj i).obj).HasSemistableAdjoint := by
    obtain ⟨W, hW⟩ := Setting.exists_opens hD (Bun.image E (𝒜.obj i).obj)
    obtain ⟨s, hs⟩ : ∃ s : Set (𝒜.B i), ∀ r : PrimeSpectrum (𝒜.B i),
        (𝒜.base i).inv.left r ∈ W ↔ ∃ c ∈ s, c ∉ r.asIdeal := by
      let V : Set (PrimeSpectrum (𝒜.B i)) := {r | (𝒜.base i).inv.left r ∈ W}
      have hV : IsOpen V := ((𝒜.base i).inv.left ⁻¹ᵁ W).isOpen
      obtain ⟨s, hs⟩ := (PrimeSpectrum.isOpen_iff V).1 hV
      refine ⟨s, fun r => ?_⟩
      have h1 : r ∉ V ↔ s ⊆ r.asIdeal := by
        rw [← PrimeSpectrum.mem_zeroLocus, ← hs, Set.mem_compl_iff]
      exact not_not.symm.trans ((not_congr h1).trans Set.not_subset)
    have hb {w : P.FullSubcategory}
        {e : (P.ι ⋙ Bun.toBase).obj w ≅ (Spec (.of k)).asOver (Spec (.of k))}
        {f : w ⟶ 𝒜.obj i} {b : 𝒜.B i →ₐ[k] k} (hf : 𝒜.LiesOver e f b) :
        (Bun.image E w.obj).HasSemistableAdjoint ↔ ∃ c ∈ s, b c ≠ 0 := by
      obtain ⟨f', hf'⟩ := hE f.hom
      have h1 : f.hom.base = (e.hom ≫ algHomEquivSpec b) ≫ (𝒜.base i).inv :=
        (Iso.eq_comp_inv _).2 hf
      rw [hW f', hf', h1]
      constructor
      · intro h2
        obtain ⟨c, hc, h3⟩ := (hs _).1 (h2.ge (Set.mem_univ (e.inv.left (⊥ : PrimeSpectrum k))))
        exact ⟨c, hc, fun h4 => h3 (show b c ∈ (e.hom.left (e.inv.left
          (⊥ : PrimeSpectrum k))).asIdeal from h4 ▸ zero_mem _)⟩
      · rintro ⟨c, hc, h2⟩
        exact top_unique fun q _ => (hs _).2 ⟨c, hc, fun h3 => (e.hom.left q).isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem _ (h3 : b c ∈ _) (isUnit_iff_ne_zero.2 h2))⟩
    refine (hW (𝟙 _)).2 (top_unique fun t _ => by_contra fun ht => ?_)
    let r : PrimeSpectrum (𝒜.B i) := (𝒜.base i).hom.left t
    have ht' : (𝒜.base i).inv.left r = t :=
      congr($(congrArg Over.Hom.left (𝒜.base i).hom_inv_id) t)
    have hr : ¬ ∃ c ∈ s, c ∉ r.asIdeal := fun h1 =>
      ht ((congrArg (· ∈ W) ht').mp ((hs r).2 h1))
    obtain ⟨p⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := k) (B := 𝒜.B i ⧸ r.asIdeal)
    let x : 𝒜.B i →ₐ[k] k := p.comp (Ideal.Quotient.mkₐ k r.asIdeal)
    have hx : ¬ ∃ c ∈ s, x c ≠ 0 := fun ⟨c, hc, h1⟩ => hr ⟨c, hc, fun h2 => h1
      ((congrArg p (Ideal.Quotient.eq_zero_iff_mem.2 h2)).trans (map_zero p))⟩
    obtain ⟨z, hz, w, e, f, hf, hw⟩ := h i x
    obtain ⟨c, hc, hzc⟩ := (hb hf).1 hw
    obtain ⟨γ, hγ⟩ : ∃ γ : L →ₐ[k] k, (𝒜.isAlgebraCoaction i).translate x γ c ≠ 0 := by
      let m := Algebra.TensorProduct.map x (AlgHom.id k L)
      have h1 : Algebra.TensorProduct.lid k L (m ((𝒜.coaction i).coact c)) ≠ 0 := fun h1 => by
        have h2 := hz (1 ⊗ₜ c) (by
          rw [IsAlgebraCoaction.orbitMap_tmul, (EmbeddingLike.map_eq_zero_iff).1 h1, mul_zero])
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at h2
        exact hzc h2
      obtain ⟨γ, hγ⟩ := exists_algHom_ne_zero (k := k) h1
      refine ⟨γ, fun h2 => hγ (Eq.trans ?_ h2)⟩
      exact DFunLike.congr_fun (f := (γ.comp (Algebra.TensorProduct.lid k L).toAlgHom).comp m)
        (g := Algebra.TensorProduct.lift x γ fun _ _ => .all _ _)
        (Algebra.TensorProduct.ext (AlgHom.ext fun b => by simp [m])
          (AlgHom.ext fun l => by simp [m]))
        ((𝒜.coaction i).coact c)
    obtain ⟨w', e', f₁, f₂, h₁, h₂⟩ := hA.exists_hom_translate x γ
    exact hx ((hb h₁).1 ((hb h₂).2 ⟨c, hc, hγ⟩))
  obtain ⟨W, hW⟩ := Setting.exists_opens hD (Bun.image E a)
  refine (hW (𝟙 _)).2 (top_unique fun t _ => ?_)
  obtain ⟨i, z, u, f, -, q, rfl⟩ := hA.exists_hom ⟨a, ha⟩ t
  obtain ⟨u', hu'⟩ := hE u.hom
  obtain ⟨f', -⟩ := hE f.hom
  have h1 := ((hW u').1 (.of_hom f' (key i))).ge (Set.mem_univ q)
  rw [hu'] at h1
  exact h1

end BundleQuotient
