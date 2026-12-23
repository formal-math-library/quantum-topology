/-
Intersections of charts of a quotient.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Geometry
import Canon.Lemmas.FurtherProofs.BundleQuotient.Transition
import Canon.Lemmas.FurtherProofs.BundleQuotient.Universal

/-!
# Intersections of charts

Let charts modulo a linearly reductive group cover a stack, and let a scheme be glued from their
quotients.  Maps from the intersection of two of the quotients are equal when they agree on the
families that have maps to both charts.

## Main results

* `AlgebraicGeometry.QuotientCharts.Quotient.overlap_hom_ext`: maps from the intersection.
* `AlgebraicGeometry.QuotientCharts.Quotient.nonempty_isColimit`: the glued scheme corepresents the
  stack.
-/

noncomputable section

universe u v w

open CategoryTheory Limits RightComodule TensorProduct
open CategoryTheory.Functor.IsFiberedInGroupoids

namespace AlgebraicGeometry.QuotientCharts.Quotient

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (CommRingCat.of k))} {ι : Type u}
  {A : QuotientCharts H π ι} {μ : H →ₗ[k] k} (Q : A.Quotient)

/-- The point of the quotient of a chart that a family gives. -/
abbrev invariantPoint {i : ι} {R : Type u} [CommRing R] [Algebra k R] (b : A.B i →ₐ[k] R) :
    Spec (.of R) ⟶ Spec (.of (A.invariants i)) :=
  Spec.map (CommRingCat.ofHom (b.comp (A.invariants i).val).toRingHom)

/-- The points of the quotients of two charts that one family gives have the same image. -/
theorem invariantPoint_comp_eq {i j : ι} {R : Type u} [CommRing R] [Algebra k R] {z : Y}
    {e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))} {f : z ⟶ A.obj i} {f' : z ⟶ A.obj j}
    {b : A.B i →ₐ[k] R} {b' : A.B j →ₐ[k] R} (hf : A.LiesOver e f b) (hf' : A.LiesOver e f' b') :
    invariantPoint b ≫ Q.chartMap i = invariantPoint b' ≫ Q.chartMap j := by
  have h₁ := (Q.q_app hf).symm.trans (Q.q_app hf')
  exact congrArg Over.Hom.left ((cancel_epi e.hom).mp h₁)

/-- Maps from the intersection of the quotients of two charts agree if they do on the families with
maps to both charts. -/
theorem overlap_hom_ext [π.IsFiberedInGroupoids] (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ)
    {i j : ι} {Z : Scheme.{u}} {u v : pullback (Q.chartMap i) (Q.chartMap j) ⟶ Z}
    (h : ∀ ⦃R : Type u⦄ [CommRing R] [Algebra k R] ⦃z : Y⦄
      (e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))) ⦃f : z ⟶ A.obj i⦄ ⦃f' : z ⟶ A.obj j⦄
      ⦃b : A.B i →ₐ[k] R⦄ ⦃b' : A.B j →ₐ[k] R⦄ (_ : A.LiesOver e f b) (_ : A.LiesOver e f' b')
      (c : Spec (.of R) ⟶ pullback (Q.chartMap i) (Q.chartMap j)),
      c ≫ pullback.fst _ _ = invariantPoint b → c ≫ pullback.snd _ _ = invariantPoint b' →
        c ≫ u = c ≫ v) : u = v := by
  let w := pullback.fst (Q.chartMap i) (Q.chartMap j)
  let p := Spec.map (CommRingCat.ofHom (algebraMap (A.invariants i) (A.B i)))
  have := ((A.isAlgebraCoaction i).isAveraging hμ).epi_of_isPullback (IsPullback.of_hasPullback w p)
  rw [← cancel_epi (pullback.fst w p)]
  have key : ∀ s : (pullback w p : Scheme.{u}), ∃ (R : CommRingCat.{u}) (m : Spec R ⟶ pullback w p),
      IsOpenImmersion m ∧ s ∈ Set.range m ∧
        m ≫ pullback.fst w p ≫ u = m ≫ pullback.fst w p ≫ v := by
    intro s
    let s₀ : PrimeSpectrum (A.B i) := pullback.snd w p s
    have hs₀ : A.ratio i j ∉ s₀.asIdeal := by
      refine (Q.mem_range_iff i j s₀).mp ⟨pullback.snd (Q.chartMap i) (Q.chartMap j)
        (pullback.fst w p s), ?_⟩
      have h₁ := congr($(pullback.condition (f := w) (g := p)) ≫ Q.chartMap i)
      rw [Category.assoc, Category.assoc, pullback.condition] at h₁
      exact congr($h₁ s)
    obtain ⟨z, g, f', hg, t, ht⟩ := hA.exists_hom_of_ratio s₀ hs₀
    obtain ⟨z', l, R, _, _, e, hl, t', rfl⟩ := exists_affineRestriction z t
    obtain ⟨b, hb⟩ := exists_liesOver e (l ≫ g)
    obtain ⟨b', hb'⟩ := exists_liesOver e (l ≫ f')
    let c : Spec (.of R) ⟶ pullback (Q.chartMap i) (Q.chartMap j) :=
      pullback.lift _ _ (Q.invariantPoint_comp_eq hb hb')
    let m : Spec (.of R) ⟶ pullback w p :=
      pullback.lift c (Spec.map (CommRingCat.ofHom b.toRingHom)) (by
        rw [pullback.lift_fst]
        exact Spec.map_comp (CommRingCat.ofHom (algebraMap (A.invariants i) (A.B i)))
          (CommRingCat.ofHom b.toRingHom))
    have hm : m ≫ pullback.snd w p = Spec.map (CommRingCat.ofHom b.toRingHom) :=
      pullback.lift_snd _ _ _
    let e' : (π.obj z').left ≅ Spec (.of R) := (Over.forget _).mapIso e
    let i' : (π.obj (A.obj i)).left ≅ Spec (.of (A.B i)) := (Over.forget _).mapIso (A.base i)
    have hb₁ : (π.map l).left ≫ (π.map g).left ≫ i'.hom =
        e'.hom ≫ Spec.map (CommRingCat.ofHom b.toRingHom) := by
      rw [← Category.assoc, ← Over.comp_left, ← π.map_comp]
      exact congrArg Over.Hom.left hb
    refine ⟨.of R, m, ?_, ?_, ?_⟩
    · have h₁ : IsOpenImmersion (m ≫ pullback.snd w p) := by
        rw [hm, ← (Iso.inv_comp_eq e').mpr hb₁]
        infer_instance
      exact .of_comp m (pullback.snd w p)
    · refine ⟨e'.hom t', (pullback.snd w p).isOpenEmbedding.injective ?_⟩
      exact congr($hm (e'.hom t')).trans (congr($hb₁ t').symm.trans ht)
    · rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc]
      exact h e hb hb' c (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  choose R m hm hs hmuv using key
  exact (Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) _ _ m (fun s ↦ ⟨s, hs s⟩) hm).hom_ext _ _
    hmuv

/-- The map that a cocone gives on a chart. -/
def coconeMap (s : Cocone π) (i : ι) : Spec (.of (A.B i)) ⟶ s.pt.left :=
  ((A.base i).inv ≫ s.ι.app (A.obj i)).left

/-- The map that a cocone gives on a chart, at a family. -/
theorem specMap_coconeMap (s : Cocone π) {i : ι} {R : Type u} [CommRing R] [Algebra k R] {z : Y}
    {e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))} {f : z ⟶ A.obj i} {b : A.B i →ₐ[k] R}
    (hf : A.LiesOver e f b) :
    Spec.map (CommRingCat.ofHom b.toRingHom) ≫ coconeMap s i = (e.inv ≫ s.ι.app z).left := by
  have h₁ : algHomEquivSpec b ≫ (A.base i).inv ≫ s.ι.app (A.obj i) = e.inv ≫ s.ι.app z := by
    rw [← s.w f, ← (Iso.inv_comp_eq e).mpr hf]
    simp
  exact congrArg Over.Hom.left h₁

/-- The map that a cocone gives on a chart factors through the quotient. -/
theorem exists_coconeMap (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ) (s : Cocone π) (i : ι) :
    ∃ g : Spec (.of (A.invariants i)) ⟶ s.pt.left,
      Spec.map (CommRingCat.ofHom (algebraMap (A.invariants i) (A.B i))) ≫ g = coconeMap s i := by
  refine ((A.isAlgebraCoaction i).isAveraging hμ).exists_desc _ ?_
  obtain ⟨z, e, f, f', hf, hf'⟩ := hA.exists_hom_translate (i := i)
    (Algebra.TensorProduct.includeLeft : A.B i →ₐ[k] A.B i ⊗[k] H)
    Algebra.TensorProduct.includeRight
  rw [← AlgHom.id_comp Algebra.TensorProduct.includeLeft,
    ← AlgHom.id_comp Algebra.TensorProduct.includeRight,
    IsAlgebraCoaction.translate_includeLeft, AlgHom.id_comp] at hf'
  exact (specMap_coconeMap s hf).trans (specMap_coconeMap s hf').symm

/-- A map from the quotient of a chart that comes from a cocone, at a family. -/
theorem invariantPoint_comp {s : Cocone π} {i : ι} {g : Spec (.of (A.invariants i)) ⟶ s.pt.left}
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A.invariants i) (A.B i))) ≫ g = coconeMap s i)
    {R : Type u} [CommRing R] [Algebra k R] {z : Y}
    {e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))} {f : z ⟶ A.obj i} {b : A.B i →ₐ[k] R}
    (hf : A.LiesOver e f b) : invariantPoint b ≫ g = (e.inv ≫ s.ι.app z).left := by
  rw [← specMap_coconeMap s hf, ← hg, ← Category.assoc]
  exact congrArg (· ≫ g) (Spec.map_comp (CommRingCat.ofHom (algebraMap (A.invariants i) (A.B i)))
    (CommRingCat.ofHom b.toRingHom))

/-- **The quotient corepresents the stack.** -/
theorem nonempty_isColimit [π.IsFiberedInGroupoids] (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ) :
    Nonempty (IsColimit (⟨Q.pt, Q.q⟩ : Cocone π)) := by
  have hepi i := ((A.isAlgebraCoaction i).isAveraging hμ).epi
  choose g hg using exists_coconeMap (A := A) hA hμ
  have hglue (s : Cocone π) (i j : ι) : pullback.fst (Q.chartMap i) (Q.chartMap j) ≫ g s i =
      pullback.snd (Q.chartMap i) (Q.chartMap j) ≫ g s j := by
    refine Q.overlap_hom_ext hA hμ fun R _ _ z e f f' b b' hf hf' c hc hc' ↦ ?_
    rw [reassoc_of% hc, reassoc_of% hc', invariantPoint_comp (hg s i) hf,
      invariantPoint_comp (hg s j) hf']
  let d (s : Cocone π) : Q.pt.left ⟶ s.pt.left := Q.cover.glueMorphisms (g s) (hglue s)
  have hd (s : Cocone π) (i : ι) : Q.chartMap i ≫ d s = g s i :=
    Scheme.Cover.ι_glueMorphisms Q.cover (g s) (hglue s) i
  have hover (s : Cocone π) : d s ≫ s.pt.hom = Q.pt.hom := by
    refine Q.chart_hom_ext fun i ↦ ?_
    rw [reassoc_of% hd,
      ← cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap (A.invariants i) (A.B i)))),
      reassoc_of% hg, chartMap_hom, ← Spec.map_comp]
    exact Over.w ((A.base i).inv ≫ s.ι.app (A.obj i))
  have hchart (s : Cocone π) (m : Q.pt ⟶ s.pt) (i : ι) :
      Spec.map (CommRingCat.ofHom (algebraMap (A.invariants i) (A.B i))) ≫ Q.chartMap i ≫ m.left =
        ((A.base i).inv ≫ Q.q.app (A.obj i) ≫ m).left := by
    rw [Q.q_obj]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  let D (s : Cocone π) : Q.pt ⟶ s.pt := Over.homMk (d s) (hover s)
  have hD (s : Cocone π) (i : ι) :
      Spec.map (CommRingCat.ofHom (algebraMap (A.invariants i) (A.B i))) ≫
        Q.chartMap i ≫ (D s).left = coconeMap s i :=
    (congrArg (_ ≫ ·) (hd s i)).trans (hg s i)
  refine ⟨{ desc := D, fac s y := ?_, uniq s m hm := ?_ }⟩
  · have hobj i : Q.q.app (A.obj i) ≫ D s = s.ι.app (A.obj i) := by
      rw [← cancel_epi (A.base i).inv]
      exact Over.OverMorphism.ext ((hchart s _ i).symm.trans (hD s i))
    refine Over.OverMorphism.ext (left_hom_ext fun x ↦ ?_)
    obtain ⟨i, z, l, f, hl, hx⟩ := hA.exists_hom y x
    refine ⟨z, l, hl, hx, ?_⟩
    have h₁ : π.map l ≫ Q.q.app y = π.map f ≫ Q.q.app (A.obj i) :=
      (Q.q.naturality l).trans (Q.q.naturality f).symm
    have h₂ : π.map l ≫ Q.q.app y ≫ D s = π.map l ≫ s.ι.app y := by
      rw [reassoc_of% h₁, hobj, s.w, s.w]
    exact congrArg Over.Hom.left h₂
  · refine Over.OverMorphism.ext (Q.chart_hom_ext fun i ↦ ?_)
    rw [← cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap (A.invariants i) (A.B i)))), hD]
    exact (hchart s m i).trans (congrArg (fun a ↦ ((A.base i).inv ≫ a).left) (hm (A.obj i)))

end AlgebraicGeometry.QuotientCharts.Quotient
