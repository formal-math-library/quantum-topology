/-
Families of a stack with maps to charts modulo a group.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Charts
import Canon.Lemmas.FurtherProofs.BundleQuotient.LocalFamilies
import Canon.Lemmas.FurtherProofs.BundleQuotient.Universal

/-!
# Transition maps between the quotients of charts

Let charts modulo a group cover a stack.  Two maps from one family to a chart agree on the quotient
of the chart, and a map from a chart that has one value on each family is invariant.  So the
families with maps to two charts give a map from an open part of the quotient of one of them to that
of the other.

## Main results

* `AlgebraicGeometry.QuotientCharts.IsAtlas.ratio_mem_invariants`: the ratios are invariant.
* `AlgebraicGeometry.QuotientCharts.IsAtlas.map_comp_eq`: maps from one family to a chart.
* `AlgebraicGeometry.QuotientCharts.IsAtlas.isInvariantMap`: invariant maps from a chart.
* `AlgebraicGeometry.QuotientCharts.IsAtlas.exists_transition`: the transition maps.
-/

noncomputable section

universe u v w

open TensorProduct CategoryTheory Limits RightComodule RightComodule.IsAlgebraCoaction
open CategoryTheory.Functor.IsFiberedInGroupoids

namespace RightComodule.IsAlgebraCoaction

variable {k H B R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] {P : RightComodule k H B} (hP : P.IsAlgebraCoaction)

/-- Translates have the same values on invariants. -/
theorem translate_comp_val (b : B →ₐ[k] R) (g : H →ₐ[k] R) :
    (hP.translate b g).comp hP.invariantSubalgebra.val = b.comp hP.invariantSubalgebra.val := by
  ext r
  have h : hP.algHom r = (r : B) ⊗ₜ 1 := r.2
  simp [translate, h]

/-- The translate of the first part of an algebra map from the tensor product by the second. -/
theorem translate_includeLeft (φ : B ⊗[k] H →ₐ[k] R) :
    hP.translate (φ.comp (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] H))
      (φ.comp (Algebra.TensorProduct.includeRight : H →ₐ[k] B ⊗[k] H)) = φ.comp hP.algHom := by
  refine congrArg (AlgHom.comp · hP.algHom) ?_
  ext <;> simp

end RightComodule.IsAlgebraCoaction

namespace AlgebraicGeometry.QuotientCharts

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (CommRingCat.of k))} {ι : Type u}
  {A : QuotientCharts H π ι} {μ : H →ₗ[k] k}

/-- Maps to a chart from a family over an affine scheme lie over algebra maps. -/
theorem exists_liesOver {R : Type u} [CommRing R] [Algebra k R] {z : Y}
    (e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))) {i : ι} (f : z ⟶ A.obj i) :
    ∃ b, A.LiesOver e f b :=
  ⟨algHomEquivSpec.symm (e.inv ≫ π.map f ≫ (A.base i).hom), by simp [LiesOver]⟩

namespace IsAtlas

variable (hA : A.IsAtlas)
include hA

/-- The ratios are invariant. -/
theorem ratio_mem_invariants (i j : ι) : A.ratio i j ∈ A.invariants i := by
  obtain ⟨z, e, f, f', hf, hf'⟩ := hA.exists_hom_translate (i := i)
    (Algebra.TensorProduct.includeLeft : A.B i →ₐ[k] A.B i ⊗[k] H)
    Algebra.TensorProduct.includeRight
  have h := hA.ratio_mul e hf hf' j
  rw [hA.ratio_self, map_one, one_mul] at h
  exact (h.trans (DFunLike.congr_fun
    ((A.isAlgebraCoaction i).translate_includeLeft (AlgHom.id k _)) _)).symm

/-- Maps from one family to that of a chart agree on the quotient. -/
theorem map_comp_eq [π.IsFiberedInGroupoids] {i : ι} {z : Y} (f f' : z ⟶ A.obj i) :
    π.map f ≫ (A.base i).hom ≫ algHomEquivSpec (A.invariants i).val =
      π.map f' ≫ (A.base i).hom ≫ algHomEquivSpec (A.invariants i).val := by
  refine Over.OverMorphism.ext (left_hom_ext (π := π) fun s => ?_)
  obtain ⟨w, l, R, _, _, e, hl, hs⟩ := exists_affineRestriction z s
  refine ⟨w, l, hl, hs, ?_⟩
  rw [← Over.comp_left, ← Over.comp_left]
  refine congrArg Over.Hom.left ?_
  obtain ⟨b, hb⟩ := exists_liesOver e (l ≫ f)
  obtain ⟨b', hb'⟩ := exists_liesOver e (l ≫ f')
  obtain ⟨g, rfl⟩ := hA.exists_eq_translate e hb hb'
  rw [← π.map_comp_assoc, ← π.map_comp_assoc, reassoc_of% hb, reassoc_of% hb',
    ← algHomEquivSpec_comp, ← algHomEquivSpec_comp, translate_comp_val]

/-- A map on an open part of a chart that has one value on each family is invariant. -/
theorem isInvariantMap (i : ι) (U : (Spec (.of (A.B i))).Opens)
    {Z : Scheme.{u}} (t : U.toScheme ⟶ Z)
    (ht : ∀ (z : Y) (f f' : z ⟶ A.obj i) (v v' : (π.obj z).left ⟶ U.toScheme),
      v ≫ U.ι = (π.map f ≫ (A.base i).hom).left → v' ≫ U.ι = (π.map f' ≫ (A.base i).hom).left →
        v ≫ t = v' ≫ t) : (A.isAlgebraCoaction i).IsInvariantMap U t := by
  intro W v v' w hv hv'
  refine W.affineOpenCover.openCover.hom_ext _ _ fun s => ?_
  let R := W.affineOpenCover.X s
  let m : Spec R ⟶ W := W.affineOpenCover.f s
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (m ≫ w)
  let _ : Algebra k R := (φ.hom.comp (algebraMap k _)).toAlgebra
  let φ' : A.B i ⊗[k] H →ₐ[k] R := { φ.hom with commutes' := fun _ => rfl }
  obtain ⟨z, e, f, f', hf, hf'⟩ := hA.exists_hom_translate (i := i)
    (φ'.comp Algebra.TensorProduct.includeLeft) (φ'.comp Algebra.TensorProduct.includeRight)
  rw [translate_includeLeft] at hf'
  let e' : (π.obj z).left ≅ Spec R := (Over.forget _).mapIso e
  have h₁ : (π.map f ≫ (A.base i).hom).left = e'.hom ≫ Spec.map φ ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : A.B i →ₐ[k] A.B i ⊗[k] H).toRingHom) :=
    (congrArg Over.Hom.left hf).trans (congrArg (e'.hom ≫ ·) (Spec.map_comp _ φ))
  have h₂ : (π.map f' ≫ (A.base i).hom).left = e'.hom ≫ Spec.map φ ≫ Spec.map (CommRingCat.ofHom
      (A.isAlgebraCoaction i).algHom.toRingHom) :=
    (congrArg Over.Hom.left hf').trans (congrArg (e'.hom ≫ ·) (Spec.map_comp _ φ))
  have h := ht z f f' (e'.hom ≫ m ≫ v) (e'.hom ≫ m ≫ v')
    (by rw [h₁, hφ]; simp only [Category.assoc, hv])
    (by rw [h₂, hφ]; simp only [Category.assoc, hv'])
  simp only [Category.assoc] at h
  exact (cancel_epi e'.hom).1 h

/-- The part of the quotient of the chart `i` that lies in the chart `j`. -/
def meet (i j : ι) : (Spec (.of (A.invariants i))).Opens :=
  PrimeSpectrum.basicOpen ⟨A.ratio i j, hA.ratio_mem_invariants i j⟩

variable [π.IsFiberedInGroupoids]

/-- A family with maps to two charts lies where their ratio is not zero. -/
theorem ratio_notMem {i j : ι} {z : Y} (f : z ⟶ A.obj i) (f' : z ⟶ A.obj j)
    (s : (π.obj z).left) :
    A.ratio i j ∉ PrimeSpectrum.asIdeal ((π.map f ≫ (A.base i).hom).left s) := by
  obtain ⟨w, l, R, _, _, e, hl, t, rfl⟩ := exists_affineRestriction z s
  obtain ⟨b, hb⟩ := exists_liesOver e (l ≫ f)
  obtain ⟨b', hb'⟩ := exists_liesOver e (l ≫ f')
  have h := hA.ratio_mul e hb hb' i
  rw [hA.ratio_self, map_one] at h
  let q : PrimeSpectrum R := e.hom.left t
  have ht : (π.map f ≫ (A.base i).hom).left ((π.map l).left t) =
      PrimeSpectrum.comap b.toRingHom q := by
    have := congrArg (fun a : π.obj w ⟶ (Spec (.of (A.B i))).asOver (Spec (.of k)) => a.left t) hb
    rw [π.map_comp, Category.assoc] at this
    exact this
  rw [ht]
  exact fun hm => q.2.ne_top (q.asIdeal.eq_top_of_isUnit_mem hm
    (IsUnit.of_mul_eq_one _ h.symm))

/-- Where the ratio is not zero a family over one chart has local maps to the other. -/
theorem exists_hom_chart {i j : ι} {z : Y} (f : z ⟶ A.obj i) (s : (π.obj z).left)
    (hs : A.ratio i j ∉ PrimeSpectrum.asIdeal ((π.map f ≫ (A.base i).hom).left s)) :
    ∃ (w : Y) (l : w ⟶ z) (_ : w ⟶ A.obj j),
      IsOpenImmersion (π.map l).left ∧ s ∈ Set.range (π.map l).left := by
  obtain ⟨z', g, f', hg, t, ht⟩ := hA.exists_hom_of_ratio _ hs
  obtain ⟨w, l, l', e, -, h₁, -⟩ := exists_fibreProduct (π := π) f g
  refine ⟨w, l, l' ≫ f', h₁ ▸ inferInstance, ?_⟩
  obtain ⟨s', rfl⟩ : s ∈ Set.range (pullback.fst (π.map f).left (π.map g).left) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨t, ((Over.forget _).mapIso (A.base i)).hom.homeomorph.injective ht⟩
  exact ⟨e.inv s', by rw [← h₁, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]⟩

/-- **The transition** from the chart `i` to the chart `j`: a map on the part of the quotient where
the ratio is not zero, over which lie all pairs of maps from one family to the two charts. -/
theorem exists_transition (hμ : IsNormalizedIntegral μ) (i j : ι) :
    ∃ m : (hA.meet i j).toScheme ⟶ Spec (.of (A.invariants j)),
      ∀ (z : Y) (f : z ⟶ A.obj i) (f' : z ⟶ A.obj j), ∃ v : (π.obj z).left ⟶ (hA.meet i j).toScheme,
        v ≫ (hA.meet i j).ι =
            (π.map f ≫ (A.base i).hom ≫ algHomEquivSpec (A.invariants i).val).left ∧
          v ≫ m = (π.map f' ≫ (A.base j).hom ≫ algHomEquivSpec (A.invariants j).val).left := by
  let D : (Spec (.of (A.B i))).Opens := (A.isAlgebraCoaction i).toQuotient ⁻¹ᵁ hA.meet i j
  obtain ⟨y, h, e, hh, hy⟩ := exists_inverseImage (A.base i) D.ι
  obtain ⟨φ, hφ⟩ := exists_left_hom (π := π) (y := y) (Z := Spec (.of (A.invariants j)))
    (fun z _ a => ∃ f' : z ⟶ A.obj j,
      a = (π.map f' ≫ (A.base j).hom ≫ algHomEquivSpec (A.invariants j).val).left)
    (fun s => by
      obtain ⟨w, l, f', hl, hs⟩ := hA.exists_hom_chart (j := j) h s (by
        rw [hh]
        exact (e.hom s).2)
      exact ⟨w, l, _, ⟨f', rfl⟩, hl, hs⟩)
    (by
      rintro w z z' g g' _ _ l l' ⟨f, rfl⟩ ⟨f', rfl⟩ -
      exact congrArg Over.Hom.left (by
        rw [← π.map_comp_assoc, ← π.map_comp_assoc, hA.map_comp_eq] :
          π.map l ≫ π.map f ≫ _ = π.map l' ≫ π.map f' ≫ _))
  have key {z : Y} {f : z ⟶ A.obj i} {v : (π.obj z).left ⟶ D.toScheme}
      (hv : v ≫ D.ι = (π.map f ≫ (A.base i).hom).left) :
      ∃ g : z ⟶ y, v ≫ e.inv = (π.map g).left := by
    obtain ⟨g, rfl⟩ := hy f v hv
    exact ⟨g, by simp⟩
  obtain ⟨m, hm, -⟩ := (A.isAlgebraCoaction i).existsUnique_factor hμ (hA.meet i j) (e.inv ≫ φ)
    (hA.isInvariantMap i _ _ fun z f f' v v' hv hv' => by
      obtain ⟨g, hg⟩ := key hv
      obtain ⟨g', hg'⟩ := key hv'
      rw [← Category.assoc, ← Category.assoc, hg, hg']
      refine left_hom_ext (π := π) fun s => ?_
      obtain ⟨w, l, f'', hl, hs⟩ := hA.exists_hom_chart (j := j) f s (by
        rw [← hv]
        exact (v s).2)
      refine ⟨w, l, hl, hs, ?_⟩
      rw [← Category.assoc, ← Category.assoc, ← Over.comp_left, ← Over.comp_left, ← π.map_comp,
        ← π.map_comp, hφ _ _ ⟨f'', rfl⟩, hφ _ _ ⟨f'', rfl⟩])
  refine ⟨m, fun z f f' => ?_⟩
  let v : (π.obj z).left ⟶ D.toScheme :=
    IsOpenImmersion.lift D.ι (π.map f ≫ (A.base i).hom).left (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨s, rfl⟩
      exact hA.ratio_notMem f f' s)
  have hv : v ≫ D.ι = (π.map f ≫ (A.base i).hom).left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨g, hg⟩ := key hv
  refine ⟨v ≫ (A.isAlgebraCoaction i).toQuotient ∣_ hA.meet i j, ?_, ?_⟩
  · rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hv, ← Category.assoc (π.map f)]
    rfl
  · rw [Category.assoc, hm, ← Category.assoc, hg, hφ _ _ ⟨f', rfl⟩]

end IsAtlas

end AlgebraicGeometry.QuotientCharts

end
