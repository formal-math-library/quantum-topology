import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.SemilinearMap
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.CoverDiagram
import Canon.MainEquivalence.LinePrestack

/-!
# The sections of a line bundle over two charts

A line bundle on a curve with two charts has sections over the charts and over their overlap.  They
are lines over the algebras of functions there, with the restrictions as maps.  Lines on the charts
that agree on the overlap are the sections of a line bundle, and maps of the sections over a map of
algebras are those of a map of line bundles.

## Main definitions

* `LanglandsStatement.bundleLines L`: the sections of a line bundle, as a diagram of lines.
* `LanglandsStatement.bundleLinesMap G`: the map of sections of a map of line bundles.

## Main results

* `LanglandsStatement.exists_bundleLines_iso`
* `LanglandsStatement.exists_bundleLinesMap_eq`
-/

universe u

/-- Multiples of an element by powers of the coordinate come from the chart when the image of the
chart spans. -/
theorem Submodule.exists_pow_smul_mem_range {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] {σ : A →+* B} (f : M →ₛₗ[σ] N)
    (hf : Submodule.span B (Set.range f) = ⊤) (t : A)
    (ht : ∀ b : B, ∃ n : ℕ, σ t ^ n * b ∈ Set.range σ) (y : N) :
    ∃ n : ℕ, σ t ^ n • y ∈ Set.range f := by
  have hy : y ∈ Submodule.span B (Set.range f) := hf ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy => exact ⟨0, by simpa using hy⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨n, y', hy⟩ := hy
    obtain ⟨m, z', hz⟩ := hz
    refine ⟨n + m, t ^ m • y' + t ^ n • z', ?_⟩
    rw [map_add, map_smulₛₗ, map_smulₛₗ, hy, hz, map_pow, map_pow, smul_add, smul_smul, smul_smul,
      ← pow_add, ← pow_add, add_comm m n]
  | smul b y _ hy =>
    obtain ⟨n, y', hy⟩ := hy
    obtain ⟨m, a, ha⟩ := ht b
    exact ⟨m + n, a • y', by rw [map_smulₛₗ, hy, ha, smul_smul, smul_smul, pow_add]; ring_nf⟩

open CategoryTheory DerivedGeometry ClassicalLanglands.Picard
open scoped TensorProduct

noncomputable section

namespace LanglandsStatement

/-- Functors on two charts and their overlap are isomorphic when their values are, compatibly with
restriction. -/
def CoverVertex.isoOfSquares {D : Type*} [Category* D] {F G : CoverVertex.{u} ⥤ D}
    (a : F.obj .first ≅ G.obj .first) (b : F.obj .second ≅ G.obj .second)
    (m : F.obj .overlap ≅ G.obj .overlap)
    (wa : F.map CoverVertex.fromFirst ≫ m.hom = a.hom ≫ G.map CoverVertex.fromFirst)
    (wb : F.map CoverVertex.fromSecond ≫ m.hom = b.hom ≫ G.map CoverVertex.fromSecond) : F ≅ G :=
  NatIso.ofComponents
    (fun
      | .first => a
      | .second => b
      | .overlap => m)
    fun {v w} f => by
      change CoverArrow v w at f
      cases f
      · exact (congrArg (· ≫ a.hom) (F.map_id _)).trans ((Category.id_comp _).trans
          ((Category.comp_id _).symm.trans (congrArg (a.hom ≫ ·) (G.map_id _).symm)))
      · exact (congrArg (· ≫ b.hom) (F.map_id _)).trans ((Category.id_comp _).trans
          ((Category.comp_id _).symm.trans (congrArg (b.hom ≫ ·) (G.map_id _).symm)))
      · exact (congrArg (· ≫ m.hom) (F.map_id _)).trans ((Category.id_comp _).trans
          ((Category.comp_id _).symm.trans (congrArg (m.hom ≫ ·) (G.map_id _).symm)))
      · exact wa
      · exact wb

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R R' : CommAlgCat.{u} k}

namespace TwoChartLines

/-- The sections over the first chart, as a line. -/
def first (L : C.Bundle R) : LinePoint k :=
  ⟨CommAlgCat.of k (R ⊗[k] C.A₀), ModuleCat.of (R ⊗[k] C.A₀) L.M₀, L.invertible₀⟩

/-- The sections over the second chart, as a line. -/
def second (L : C.Bundle R) : LinePoint k :=
  ⟨CommAlgCat.of k (R ⊗[k] C.A₁), ModuleCat.of (R ⊗[k] C.A₁) L.M₁, L.invertible₁⟩

/-- The sections over the overlap, as a line. -/
def overlap (L : C.Bundle R) : LinePoint k :=
  ⟨CommAlgCat.of k (R ⊗[k] C.A), ModuleCat.of (R ⊗[k] C.A) L.M, L.invertible⟩

/-- Restriction from the first chart. -/
def fromFirst (L : C.Bundle R) : first L ⟶ overlap L :=
  show LinePoint.Hom _ _ from
  { base := CommAlgCat.ofHom ((C.res₀ R).restrictScalars k)
    map := { toFun := L.ι₀, map_add' := map_add L.ι₀, map_smul' := L.map_smul₀ }
    span_range := (congrArg (Submodule.span _) Set.image_univ).symm.trans
      (L.span_image_ι₀ Submodule.span_univ) }

/-- Restriction from the second chart. -/
def fromSecond (L : C.Bundle R) : second L ⟶ overlap L :=
  show LinePoint.Hom _ _ from
  { base := CommAlgCat.ofHom ((C.res₁ R).restrictScalars k)
    map := { toFun := L.ι₁, map_add' := map_add L.ι₁, map_smul' := L.map_smul₁ }
    span_range := (congrArg (Submodule.span _) Set.image_univ).symm.trans
      (L.span_image_ι₁ Submodule.span_univ) }

variable {σ : R ⟶ R'} {L : C.Bundle R} {L' : C.Bundle R'}
  (G : TwoChartCurve.Bundle.SemilinearMap σ.hom L L')

/-- The map of sections over the first chart. -/
def firstMap : first L ⟶ first L' :=
  show LinePoint.Hom _ _ from
  { base := CommAlgCat.ofHom (TwoChartCurve.paramMap σ.hom C.A₀)
    map := { toFun := G.map₀, map_add' := map_add G.map₀, map_smul' := G.map_smul₀ }
    span_range := G.span₀ }

/-- The map of sections over the second chart. -/
def secondMap : second L ⟶ second L' :=
  show LinePoint.Hom _ _ from
  { base := CommAlgCat.ofHom (TwoChartCurve.paramMap σ.hom C.A₁)
    map := { toFun := G.map₁, map_add' := map_add G.map₁, map_smul' := G.map_smul₁ }
    span_range := G.span₁ }

/-- The map of sections over the overlap. -/
def overlapMap : overlap L ⟶ overlap L' :=
  show LinePoint.Hom _ _ from
  { base := CommAlgCat.ofHom (TwoChartCurve.paramMap σ.hom C.A)
    map := { toFun := G.map, map_add' := map_add G.map, map_smul' := G.map_smul }
    span_range := G.span_range }

end TwoChartLines

open TwoChartLines

/-- **The sections of a line bundle over two charts and their overlap**, as lines. -/
def bundleLines (L : C.Bundle R) : CoverVertex.{u} ⥤ LinePoint k :=
  CoverVertex.diagram (fromFirst L) (fromSecond L)

variable (C R) in
/-- The functions on two charts and their overlap over an algebra. -/
def chartAlgebras : CoverVertex.{u} ⥤ CommAlgCat.{u} k :=
  CoverVertex.diagram (CommAlgCat.ofHom ((C.res₀ R).restrictScalars k))
    (CommAlgCat.ofHom ((C.res₁ R).restrictScalars k))

/-- The sections over a chart are a line over its functions. -/
theorem base_bundleLines (L : C.Bundle R) (v : CoverVertex.{u}) :
    (LinePoint.forget k).obj ((bundleLines L).obj v) = (chartAlgebras C R).obj v := by
  cases v <;> rfl

section Maps

variable {σ : R ⟶ R'} {L : C.Bundle R} {L' : C.Bundle R'}

/-- **The map of sections** of a map of bundles. -/
def bundleLinesMap (G : TwoChartCurve.Bundle.SemilinearMap σ.hom L L') :
    bundleLines L ⟶ bundleLines L' where
  app
    | .first => firstMap G
    | .second => secondMap G
    | .overlap => overlapMap G
  naturality {v w} f := by
    change CoverArrow v w at f
    cases f
    · exact LinePoint.Hom.ext_apply rfl fun _ => rfl
    · exact LinePoint.Hom.ext_apply rfl fun _ => rfl
    · exact LinePoint.Hom.ext_apply rfl fun _ => rfl
    · exact LinePoint.Hom.ext_apply (CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ => rfl))
        G.map_ι₀
    · exact LinePoint.Hom.ext_apply (CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ => rfl))
        G.map_ι₁

/-- Maps of bundles with one map on the overlap are equal on all sections. -/
theorem bundleLinesMap_eq {G G' : TwoChartCurve.Bundle.SemilinearMap σ.hom L L'}
    (h : ∀ x, G.map x = G'.map x) : bundleLinesMap G = bundleLinesMap G' := by
  ext v
  cases v
  · exact LinePoint.Hom.ext_apply rfl fun x => L'.injective₀
      ((G.map_ι₀ x).symm.trans ((h _).trans (G'.map_ι₀ x)))
  · exact LinePoint.Hom.ext_apply rfl fun x => L'.injective₁
      ((G.map_ι₁ x).symm.trans ((h _).trans (G'.map_ι₁ x)))
  · exact LinePoint.Hom.ext_apply rfl h

/-- **Maps of sections over a map of algebras come from maps of bundles.** -/
theorem exists_bundleLinesMap_eq (τ : bundleLines L ⟶ bundleLines L')
    (h₀ : (LinePoint.forget k).map (τ.app .first) =
      CommAlgCat.ofHom (TwoChartCurve.paramMap σ.hom C.A₀))
    (h₁ : (LinePoint.forget k).map (τ.app .second) =
      CommAlgCat.ofHom (TwoChartCurve.paramMap σ.hom C.A₁))
    (h : (LinePoint.forget k).map (τ.app .overlap) =
      CommAlgCat.ofHom (TwoChartCurve.paramMap σ.hom C.A)) :
    ∃ G : TwoChartCurve.Bundle.SemilinearMap σ.hom L L', bundleLinesMap G = τ := by
  let G : TwoChartCurve.Bundle.SemilinearMap σ.hom L L' :=
    { map₀ := (LinePoint.Hom.map (τ.app .first)).toAddMonoidHom
      map₁ := (LinePoint.Hom.map (τ.app .second)).toAddMonoidHom
      map := (LinePoint.Hom.map (τ.app .overlap)).toAddMonoidHom
      map_smul₀ := fun a p => ((LinePoint.Hom.map (τ.app .first)).map_smulₛₗ a p).trans
        (congrArg (fun f : R ⊗[k] C.A₀ →ₐ[k] R' ⊗[k] C.A₀ => f a • (show L'.M₀ from
          LinePoint.Hom.map (τ.app .first) p)) (congrArg CommAlgCat.Hom.hom h₀))
      map_smul₁ := fun a p => ((LinePoint.Hom.map (τ.app .second)).map_smulₛₗ a p).trans
        (congrArg (fun f : R ⊗[k] C.A₁ →ₐ[k] R' ⊗[k] C.A₁ => f a • (show L'.M₁ from
          LinePoint.Hom.map (τ.app .second) p)) (congrArg CommAlgCat.Hom.hom h₁))
      map_smul := fun a p => ((LinePoint.Hom.map (τ.app .overlap)).map_smulₛₗ a p).trans
        (congrArg (fun f : R ⊗[k] C.A →ₐ[k] R' ⊗[k] C.A => f a • (show L'.M from
          LinePoint.Hom.map (τ.app .overlap) p)) (congrArg CommAlgCat.Hom.hom h))
      map_ι₀ := fun p => congr(LinePoint.Hom.map $(τ.naturality CoverVertex.fromFirst) p)
      map_ι₁ := fun p => congr(LinePoint.Hom.map $(τ.naturality CoverVertex.fromSecond) p)
      span₀ := LinePoint.Hom.span_range (τ.app .first)
      span₁ := LinePoint.Hom.span_range (τ.app .second) }
  refine ⟨G, NatTrans.ext (funext fun v => ?_)⟩
  cases v
  · exact LinePoint.Hom.ext_apply h₀.symm fun _ => rfl
  · exact LinePoint.Hom.ext_apply h₁.symm fun _ => rfl
  · exact LinePoint.Hom.ext_apply h.symm fun _ => rfl

end Maps

/-- A linear bijection of lines over one algebra is an isomorphism of lines. -/
def LinePoint.isoOfEquiv {k : Type u} [CommRing k] {B : CommAlgCat.{u} k} {M N : ModuleCat.{u} B}
    {hM : Module.Invertible B M} {hN : Module.Invertible B N} (e : M ≃+ N)
    (he : ∀ (r : B) x, e (r • x) = r • e x) : (⟨B, M, hM⟩ : LinePoint k) ≅ ⟨B, N, hN⟩ where
  hom := show LinePoint.Hom _ _ from
    { base := 𝟙 B
      map := { toFun := e, map_add' := map_add e, map_smul' := he }
      span_range := top_unique fun y _ => Submodule.subset_span ⟨e.symm y, e.apply_symm_apply y⟩ }
  inv := show LinePoint.Hom _ _ from
    { base := 𝟙 B
      map :=
        { toFun := e.symm
          map_add' := map_add e.symm
          map_smul' := fun r y => e.injective ((e.apply_symm_apply (r • y)).trans
            ((congrArg (r • ·) (e.apply_symm_apply y).symm).trans (he r _).symm)) }
      span_range := top_unique fun x _ => Submodule.subset_span ⟨e x, e.symm_apply_apply x⟩ }
  hom_inv_id := LinePoint.Hom.ext_apply (Category.comp_id _) e.symm_apply_apply
  inv_hom_id := LinePoint.Hom.ext_apply (Category.comp_id _) e.apply_symm_apply

/-- Isomorphic bundles have isomorphic sections. -/
def bundleLinesIso {L L' : C.Bundle R} (e : TwoChartCurve.Bundle.Iso L L') :
    bundleLines L ≅ bundleLines L' :=
  CoverVertex.isoOfSquares (LinePoint.isoOfEquiv e.equiv₀.toAddEquiv e.equiv₀.map_smul)
    (LinePoint.isoOfEquiv e.equiv₁.toAddEquiv e.equiv₁.map_smul)
    (LinePoint.isoOfEquiv e.equiv.toAddEquiv e.equiv.map_smul)
    (LinePoint.Hom.ext_apply ((Category.comp_id _).trans (Category.id_comp _).symm) e.equiv_ι₀)
    (LinePoint.Hom.ext_apply ((Category.comp_id _).trans (Category.id_comp _).symm) e.equiv_ι₁)

/-- The isomorphism of sections lies over the identities. -/
theorem forget_bundleLinesIso {L L' : C.Bundle R} (e : TwoChartCurve.Bundle.Iso L L')
    (v : CoverVertex.{u}) : (LinePoint.forget k).map ((bundleLinesIso e).hom.app v) =
      eqToHom ((base_bundleLines L v).trans (base_bundleLines L' v).symm) := by
  cases v <;> rfl

/-- A line is isomorphic to one over any algebra equal to its own. -/
theorem LinePoint.exists_iso_of_base_eq (M : LinePoint k) {B : CommAlgCat.{u} k}
    (h : (LinePoint.forget k).obj M = B) :
    ∃ (N : ModuleCat.{u} B) (hN : Module.Invertible B N) (n : (⟨B, N, hN⟩ : LinePoint k) ≅ M),
      (LinePoint.forget k).map n.hom = eqToHom h.symm ∧
        (LinePoint.forget k).map n.inv = eqToHom h := by
  subst h
  exact ⟨M.module, M.invertible, Iso.refl M, rfl, rfl⟩

/-- **Lines on two charts that agree on the overlap** are the sections of a line bundle. -/
theorem exists_bundle_of_lines {N₀ : ModuleCat.{u} (CommAlgCat.of k (R ⊗[k] C.A₀))}
    {N₁ : ModuleCat.{u} (CommAlgCat.of k (R ⊗[k] C.A₁))}
    {N : ModuleCat.{u} (CommAlgCat.of k (R ⊗[k] C.A))} {h₀ : Module.Invertible _ N₀}
    {h₁ : Module.Invertible _ N₁} {h : Module.Invertible _ N}
    (r₀ : (⟨_, N₀, h₀⟩ : LinePoint k) ⟶ ⟨_, N, h⟩) (r₁ : (⟨_, N₁, h₁⟩ : LinePoint k) ⟶ ⟨_, N, h⟩)
    (w₀ : (LinePoint.forget k).map r₀ = CommAlgCat.ofHom ((C.res₀ R).restrictScalars k))
    (w₁ : (LinePoint.forget k).map r₁ = CommAlgCat.ofHom ((C.res₁ R).restrictScalars k)) :
    ∃ (L : C.Bundle R) (e₀ : first L ≅ ⟨_, N₀, h₀⟩) (e₁ : second L ≅ ⟨_, N₁, h₁⟩)
      (e : overlap L ≅ ⟨_, N, h⟩), (LinePoint.forget k).map e₀.hom = 𝟙 _ ∧
        (LinePoint.forget k).map e₁.hom = 𝟙 _ ∧ (LinePoint.forget k).map e.hom = 𝟙 _ ∧
        fromFirst L ≫ e.hom = e₀.hom ≫ r₀ ∧ fromSecond L ≫ e.hom = e₁.hom ≫ r₁ := by
  have s₀ (a : R ⊗[k] C.A₀) (x : N₀) :
      (LinePoint.Hom.map r₀ (a • x) : N) = C.res₀ R a • LinePoint.Hom.map r₀ x :=
    ((LinePoint.Hom.map r₀).map_smulₛₗ a x).trans
      (congrArg (fun f : R ⊗[k] C.A₀ →ₐ[k] R ⊗[k] C.A => f a • (show N from LinePoint.Hom.map r₀ x))
        (congrArg CommAlgCat.Hom.hom w₀))
  have s₁ (a : R ⊗[k] C.A₁) (x : N₁) :
      (LinePoint.Hom.map r₁ (a • x) : N) = C.res₁ R a • LinePoint.Hom.map r₁ x :=
    ((LinePoint.Hom.map r₁).map_smulₛₗ a x).trans
      (congrArg (fun f : R ⊗[k] C.A₁ →ₐ[k] R ⊗[k] C.A => f a • (show N from LinePoint.Hom.map r₁ x))
        (congrArg CommAlgCat.Hom.hom w₁))
  let : Module R N₀ := Module.compHom N₀ (algebraMap R (R ⊗[k] C.A₀))
  let : Module R N₁ := Module.compHom N₁ (algebraMap R (R ⊗[k] C.A₁))
  let : Module R N := Module.compHom N (algebraMap R (R ⊗[k] C.A))
  let f₀ : N₀ →ₛₗ[(C.res₀ R).toRingHom] N :=
    { toFun := LinePoint.Hom.map r₀, map_add' := map_add (LinePoint.Hom.map r₀), map_smul' := s₀ }
  let f₁ : N₁ →ₛₗ[(C.res₁ R).toRingHom] N :=
    { toFun := LinePoint.Hom.map r₁, map_add' := map_add (LinePoint.Hom.map r₁), map_smul' := s₁ }
  have hp₀ := Submodule.exists_pow_smul_mem_range f₀ (LinePoint.Hom.span_range r₀) (1 ⊗ₜ C.t)
    fun b => (congrArg (fun t => ∃ n : ℕ, t ^ n * b ∈ (C.res₀ R).range) (C.res₀_tmul_t R)).mpr
      (C.exists_pow_res₀ R b)
  have hp₁ := Submodule.exists_pow_smul_mem_range f₁ (LinePoint.Hom.span_range r₁) (1 ⊗ₜ C.s)
    fun b => (congrArg (fun t => ∃ n : ℕ, t ^ n * b ∈ (C.res₁ R).range) (C.res₁_tmul_s R)).mpr
      (C.exists_pow_res₁ R b)
  let L : C.Bundle R :=
    { M₀ := N₀
      M₁ := N₁
      M := N
      moduleChart₀ := N₀.isModule
      moduleChart₁ := N₁.isModule
      moduleChart := N.isModule
      tower₀ := ⟨fun a b x => (congrArg (· • x) (Algebra.smul_def a b)).trans (mul_smul _ _ _)⟩
      tower₁ := ⟨fun a b x => (congrArg (· • x) (Algebra.smul_def a b)).trans (mul_smul _ _ _)⟩
      tower := ⟨fun a b x => (congrArg (· • x) (Algebra.smul_def a b)).trans (mul_smul _ _ _)⟩
      invertible₀ := h₀
      invertible₁ := h₁
      invertible := h
      ι₀ :=
        { toFun := f₀
          map_add' := map_add f₀
          map_smul' := fun a x => (s₀ (algebraMap R _ a) x).trans
            (congrArg (· • f₀ x) ((C.res₀ R).commutes a)) }
      ι₁ :=
        { toFun := f₁
          map_add' := map_add f₁
          map_smul' := fun a x => (s₁ (algebraMap R _ a) x).trans
            (congrArg (· • f₁ x) ((C.res₁ R).commutes a)) }
      map_smul₀ := s₀
      map_smul₁ := s₁
      injective₀ := Module.Invertible.injective_of_semilinear (σ := (C.res₀ R).toRingHom)
        (C.res₀_injective R) f₀.toAddMonoidHom s₀ (LinePoint.Hom.span_range r₀)
      injective₁ := Module.Invertible.injective_of_semilinear (σ := (C.res₁ R).toRingHom)
        (C.res₁_injective R) f₁.toAddMonoidHom s₁ (LinePoint.Hom.span_range r₁)
      exists_pow₀ := fun m => (congrArg (fun t => ∃ n : ℕ, t ^ n • m ∈ Set.range f₀)
        (C.res₀_tmul_t R)).mp (hp₀ m)
      exists_pow₁ := fun m => (congrArg (fun t => ∃ n : ℕ, t ^ n • m ∈ Set.range f₁)
        (C.res₁_tmul_s R)).mp (hp₁ m) }
  exact ⟨L, Iso.refl _, Iso.refl _, Iso.refl _, rfl, rfl, rfl,
    LinePoint.Hom.ext_apply w₀.symm fun _ => rfl, LinePoint.Hom.ext_apply w₁.symm fun _ => rfl⟩

/-- **Lines on two charts and their overlap, with the restrictions, are the sections of a line
bundle.** -/
theorem exists_bundleLines_iso (S : CoverVertex.{u} ⥤ LinePoint k)
    (hS : S ⋙ LinePoint.forget k = chartAlgebras C R) :
    ∃ (L : C.Bundle R) (η : bundleLines L ≅ S), ∀ v, (LinePoint.forget k).map (η.hom.app v) =
      eqToHom ((base_bundleLines L v).trans (Functor.congr_obj hS v).symm) := by
  obtain ⟨N₀, h₀, n₀, e₀, -⟩ := (S.obj .first).exists_iso_of_base_eq (Functor.congr_obj hS .first)
  obtain ⟨N₁, h₁, n₁, e₁, -⟩ := (S.obj .second).exists_iso_of_base_eq (Functor.congr_obj hS .second)
  obtain ⟨N, h, n, e, e'⟩ := (S.obj .overlap).exists_iso_of_base_eq (Functor.congr_obj hS .overlap)
  have key {a b c d e : LinePoint k} (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d) (n : e ≅ d) :
      (x ≫ y ≫ z ≫ n.inv) ≫ n.hom = (x ≫ y) ≫ z := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hr {v : CoverVertex.{u}} (f : v ⟶ .overlap) : eqToHom (Functor.congr_obj hS v).symm ≫
      (LinePoint.forget k).map (S.map f) ≫ eqToHom (Functor.congr_obj hS .overlap) =
        (chartAlgebras C R).map f := by
    rw [show (LinePoint.forget k).map (S.map f) = _ from Functor.congr_hom hS f]
    simp
  obtain ⟨L, d₀, d₁, d, b₀, b₁, b, w₀, w₁⟩ := exists_bundle_of_lines (C := C) (R := R)
    (n₀.hom ≫ S.map CoverVertex.fromFirst ≫ n.inv) (n₁.hom ≫ S.map CoverVertex.fromSecond ≫ n.inv)
    (((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) e₀ ((Functor.map_comp _ _ _).trans
      (congrArg (_ ≫ ·) e')))).trans (hr CoverVertex.fromFirst))
    (((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) e₁ ((Functor.map_comp _ _ _).trans
      (congrArg (_ ≫ ·) e')))).trans (hr CoverVertex.fromSecond))
  refine ⟨L, CoverVertex.isoOfSquares (d₀ ≪≫ n₀) (d₁ ≪≫ n₁) (d ≪≫ n) ?_ ?_, fun v => ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ n.hom) w₀).trans (key _ _ _ n))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ n.hom) w₁).trans (key _ _ _ n))
  · cases v
    · exact (Functor.map_comp _ _ _).trans ((congrArg₂ (· ≫ ·) b₀ e₀).trans (Category.id_comp _))
    · exact (Functor.map_comp _ _ _).trans ((congrArg₂ (· ≫ ·) b₁ e₁).trans (Category.id_comp _))
    · exact (Functor.map_comp _ _ _).trans ((congrArg₂ (· ≫ ·) b e).trans (Category.id_comp _))

end LanglandsStatement

end
