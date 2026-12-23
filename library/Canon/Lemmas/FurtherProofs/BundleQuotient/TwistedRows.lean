/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.AssociatedBundle
import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTwistMap
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.SectionRowsMaps

/-!
# Sections of a twisted bundle over a chart as rows

Let `V_P ⊗ N` be the bundle of a representation on a family of torsors on a curve, twisted by a
module `N` on the curve. Over a chart with a generator of `N` its sections are the rows of the
algebra of the torsor.

## Main definitions

* `ClassicalLanglands.Bun.rowsEquiv`: the sections over a chart.

## Main results

* `ClassicalLanglands.Bun.rowsEquiv_smul`, `ClassicalLanglands.Bun.res_rowsEquiv`
* `ClassicalLanglands.Bun.twistedBundleComparison_rowsEquiv`: inverse images.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open BeilinsonDrinfeldGrassmannian LanglandsSpectral
open ClassicalLanglands.BunG.Chart
open HopfAlgebra (AffineTorsor)
open AlgebraicGeometry.DetCohomology (box box_mono Total)

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules} {U : X.Opens}

/-- Products with a generator are bijective over affine opens. -/
theorem IsGenerator.bijective_tmul [M.IsQuasicoherent] [N.IsQuasicoherent] (hU : IsAffineOpen U)
    {l : Γ(N, U)} (hl : IsGenerator N l) :
    Function.Bijective fun m : Γ(M, U) => Scheme.Modules.tmul m l := by
  let e : Γ(X, U) ≃ₗ[Γ(X, U)] Γ(N, U) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ l) (by
      have h := hl U le_rfl
      simp only [res_self] at h
      exact h)
  have h := (bijective_tmulLinear (M := M) (N := N) hU).comp
    ((TensorProduct.rid Γ(X, U) Γ(M, U)).symm ≪≫ₗ e.lTensor Γ(M, U)).bijective
  convert h using 1
  funext m
  show _ = tmulLinear M N U (m ⊗ₜ[Γ(X, U)] ((1 : Γ(X, U)) • l))
  rw [one_smul]
  rfl

/-- A comparison of products on products of inverse images of sections. The modules, the comparison
and the products are given up to equality. -/
theorem app_pullbackSection_tmul {Y : Scheme.{u}} {g : Y ⟶ X} {M' N' : Y.Modules}
    {c₁ : (pullback g).obj M ⟶ M'} {c₂ : (pullback g).obj N ⟶ N'} {T : X.Modules} {T' : Y.Modules}
    (hT : T = tensorObj M N) (hT' : T' = tensorObj M' N') {c : (pullback g).obj T ⟶ T'}
    (hc : c ≍ tensorPullback g M N ≫ tensorMap c₁ c₂) {V : Y.Opens} (h : V ≤ g ⁻¹ᵁ U) {m : Γ(M, U)}
    {n : Γ(N, U)} {t : Γ(T, U)} (ht : t ≍ tmul m n) {m' : Γ(M', V)} {n' : Γ(N', V)}
    {t' : Γ(T', V)} (ht' : t' ≍ tmul m' n') (hm : c₁.app V (pullbackSectionHom g M h m) = m')
    (hn : c₂.app V (pullbackSectionHom g N h n) = n') :
    c.app V (pullbackSectionHom g T h t) = t' := by
  subst hT hT' hm hn
  cases hc
  cases ht
  cases ht'
  exact (congrArg ((tensorMap c₁ c₂).app V) (tensorPullback_app_pullbackSection h m n)).trans
    (ClassicalLanglands.CurveBridge.tensorMap_app_tmul _ _ _ _)

/-- A map given by its adjoint along an equal map, on inverse images of sections. -/
theorem app_pullbackSection_of_eq {Y : Scheme.{u}} {f g : Y ⟶ X} (e : f = g) {M' : Y.Modules}
    (c : M ⟶ (pushforward f).obj M') {V : Y.Opens} (h : V ≤ g ⁻¹ᵁ U) (h' : V ≤ f ⁻¹ᵁ U)
    (m : Γ(M, U)) :
    ((pullbackCongr e).inv.app M ≫ ((pullbackPushforwardAdjunction f).homEquiv M M').symm c).app V
      (pullbackSectionHom g M h m) = M'.res h' (c.app U m) := by
  subst e
  rw [app_pullbackSection]
  exact congrArg (M'.res h) (homEquiv_symm_app_pullbackSec f c U m)

end AlgebraicGeometry.Scheme.Modules

/-- The inverse of the matrix of a representation in a basis, with the entries of which the sections
of its bundle are rows. -/
abbrev FDComod.inverseCoeff {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {V : FDComod.{u, u} k H} {n : ℕ} (b : Module.Basis (Fin n) k V) (i l : Fin n) : H :=
  HopfAlgebra.antipode k (FDComod.coeff V b l i)

namespace ClassicalLanglands.Bun

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [CommRing B] [Algebra k B] {X : Over (Spec (CommRingCat.of k))}
  {P : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} {T : AffineTorsor k H B}
  {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ X ⊗ P.base}
  {q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.torsor.tot} {U : X.left.Opens}
  {V : FDComod.{u, u} k H} {n : ℕ} {N : X.left.Modules}

/-- A section of a module on the curve as a section of its inverse image. -/
abbrev boxSection (S : Over (Spec (CommRingCat.of k))) (l : Γ(N, U)) :
    Γ((Scheme.Modules.pullback (X := Total X.hom S) (Limits.pullback.fst X.hom S.hom)).obj N,
      box X.hom S U ⊤) :=
  Scheme.Modules.pullbackSectionHom (X := Total X.hom S) (Limits.pullback.fst X.hom S.hom) N
    inf_le_left l

/-- A section from the curve as a value of the inverse image of sections. -/
theorem boxSection_eq (S : Over (Spec (CommRingCat.of k))) (l : Γ(N, U)) :
    boxSection S l = Scheme.Modules.pullbackSectionHom (X := Total X.hom S)
      (Limits.pullback.fst X.hom S.hom) N (V := box X.hom S U ⊤) inf_le_left l :=
  rfl

/-- Restriction of inverse images of sections from the curve. -/
theorem res_boxSection (S : Over (Spec (CommRingCat.of k))) {U' : X.left.Opens} (h : U' ≤ U)
    (l : Γ(N, U)) : Scheme.Modules.res _ (box_mono h le_rfl) (boxSection S l) =
      boxSection S (N.res h l) :=
  (Scheme.Modules.res_pullbackSection N _ _ l).trans
    (Scheme.Modules.pullbackSection_res N inf_le_left h l).symm

/-- Inverse images of sections from the curve along a map of bases. -/
theorem pullbackCompCongr_boxSection {S S' : Over (Spec (CommRingCat.of k))} (φ : S' ⟶ S)
    (h : box X.hom S' U ⊤ ≤ totalMap X.hom φ ⁻¹ᵁ box X.hom S U ⊤) (l : Γ(N, U)) :
    (Scheme.Modules.pullbackCompCongrIso (Y := Total X.hom S) (W := Total X.hom S')
      (totalMap_fst φ) N).hom.app _ (Scheme.Modules.pullbackSectionHom (totalMap X.hom φ)
        ((Scheme.Modules.pullback (X := Total X.hom S) (Limits.pullback.fst X.hom S.hom)).obj N) h
          (boxSection S l)) = boxSection S' l := by
  rw [boxSection_eq, boxSection_eq]
  exact Scheme.Modules.pullbackCompCongr_app_pullbackSection (Y := Total X.hom S)
    (W := Total X.hom S') (V := box X.hom S U ⊤) (totalMap_fst φ) N inf_le_left h inf_le_left l

omit [Algebra.FinitePresentation k H] in
/-- The comparison of associated bundles on inverse images of sections. -/
theorem associatedBundleMap_app {P' : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} (φ : P' ⟶ P)
    {U : (X ⊗ P.base).left.Opens} {U' : (X ⊗ P'.base).left.Opens}
    (h : U' ≤ totalMap X.hom φ.base ⁻¹ᵁ U) (h' : U' ≤ (X ◁ φ.base).left ⁻¹ᵁ U)
    (m : Γ(P.torsor.associatedBundle V, U)) :
    (associatedBundleMap V φ).app U' (Scheme.Modules.pullbackSectionHom (totalMap X.hom φ.base)
      (P.torsor.associatedBundle V) h m) =
        (P'.torsor.associatedBundle V).res h' (SchemeTorsor.pullSection φ.map V m) :=
  Scheme.Modules.app_pullbackSection_of_eq (whiskerLeft_left_eq_totalMap φ.base) _ h h' m

omit [Algebra.FinitePresentation k H] in
/-- The comparison of twisted bundles through those of the factors. -/
theorem twistedBundleComparison_heq {P' : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
    (φ : P' ⟶ P) :
    twistedBundleComparison V N φ ≍
      Scheme.Modules.tensorPullback (totalMap X.hom φ.base) (P.torsor.associatedBundle V)
          ((Scheme.Modules.pullback (X := Total X.hom P.base)
            (Limits.pullback.fst X.hom P.base.hom)).obj N) ≫
        Scheme.Modules.tensorMap (X := Total X.hom P'.base) (M' := P'.torsor.associatedBundle V)
          (N' := (Scheme.Modules.pullback (X := Total X.hom P'.base)
            (Limits.pullback.fst X.hom P'.base.hom)).obj N) (associatedBundleMap V φ)
          (Scheme.Modules.pullbackCompCongrIso (Y := Total X.hom P.base) (W := Total X.hom P'.base)
            (totalMap_fst φ.base) N).hom :=
  (heq_of_eq (twistedBundleComparison_eq V N φ)).trans (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)

omit [Algebra.FinitePresentation k H] in
variable (V) in
/-- Over a chart the sections of a twisted bundle are the products with a generator. -/
theorem bijective_tmul_boxSection (hj : IsOpenImmersion j.left)
    (hU : (box X.hom P.base U ⊤ : Set (Total X.hom P.base)) = Set.range j.left)
    {l : Γ(N, U)} (hl : Scheme.Modules.IsGenerator N l) [N.IsQuasicoherent] :
    Function.Bijective fun m : Γ(P.torsor.associatedBundle V, box X.hom P.base U ⊤) =>
      (show Γ(twistedBundle V N P, box X.hom P.base U ⊤) from
        Scheme.Modules.tmul (M := P.torsor.associatedBundle V) m (boxSection P.base l)) := by
  have := P.torsor.isQuasicoherent_associatedBundle V
  have := Scheme.Modules.isQuasicoherent_pullback_obj
    (X := Total X.hom P.base) (Limits.pullback.fst X.hom P.base.hom) N
  let g : Spec (.of B) ⟶ (X ⊗ P.base).left := j.left
  have : IsOpenImmersion g := hj
  have h : box X.hom P.base U ⊤ = g.opensRange := TopologicalSpace.Opens.ext hU
  exact Scheme.Modules.IsGenerator.bijective_tmul (h ▸ isAffineOpen_opensRange g)
    (hl.pullbackSection_of_le _ inferInstance inf_le_left)

variable (hq : IsBaseChange T.torsor P.torsor j q) (hj : IsOpenImmersion j.left)
  (hU : (box X.hom P.base U ⊤ : Set (Total X.hom P.base)) = Set.range j.left)
  (b : Module.Basis (Fin n) k V) {l : Γ(N, U)} (hl : Scheme.Modules.IsGenerator N l)
  [N.IsQuasicoherent]

/-- The sections of the twisted bundle over a chart are the rows of the torsor. -/
def rowsEquiv : T.rows (FDComod.inverseCoeff b) ≃+
    Γ(twistedBundle V N P, box X.hom P.base U ⊤) :=
  (AddEquiv.ofBijective (bundleRows (U := box X.hom P.base U ⊤) hq (fun _ => hU.ge ⟨_, rfl⟩) b)
    (bijective_bundleRows hq (fun x => hU.ge ⟨x, rfl⟩) b hj fun _ hx => hU.le hx)).symm.trans
  (AddEquiv.ofBijective (AddMonoidHom.mk' (fun m => Scheme.Modules.tmul
    (M := P.torsor.associatedBundle V) m (boxSection P.base l)) fun m m' =>
      Scheme.Modules.add_tmul_left m m' _) (bijective_tmul_boxSection V hj hU hl))

/-- The section with the rows of a section of the bundle. -/
theorem rowsEquiv_bundleRows (m : Γ(P.torsor.associatedBundle V, box X.hom P.base U ⊤)) :
    rowsEquiv hq hj hU b hl (bundleRows hq (fun x => hU.ge ⟨x, rfl⟩) b m) =
      Scheme.Modules.tmul (M := P.torsor.associatedBundle V) m (boxSection P.base l) :=
  congrArg (fun m => Scheme.Modules.tmul (M := P.torsor.associatedBundle V) m _)
    ((AddEquiv.ofBijective _ _).symm_apply_apply m)

/-- Multiples of rows. -/
theorem rowsEquiv_smul (a : Γ((X ⊗ P.base).left, box X.hom P.base U ⊤))
    (p : T.rows (FDComod.inverseCoeff b)) :
    rowsEquiv hq hj hU b hl (chartFunction j (fun _ => hU.ge ⟨_, rfl⟩) a • p) =
      (show Γ(Total X.hom P.base, box X.hom P.base U ⊤) from a) • rowsEquiv hq hj hU b hl p := by
  obtain ⟨m, rfl⟩ := (bijective_bundleRows hq (fun _ => hU.ge ⟨_, rfl⟩) b hj
    fun _ hx => hU.le hx).2 p
  rw [← bundleRows_smul, rowsEquiv_bundleRows, rowsEquiv_bundleRows]
  exact Scheme.Modules.smul_tmul_left (M := P.torsor.associatedBundle V) a m _

/-- The rows of a section with respect to a multiple of the generator. -/
theorem rowsEquiv_of_eq_smul {l' : Γ(N, U)} (hl' : Scheme.Modules.IsGenerator N l')
    {τ : Γ(X.left, U)} (h : l' = τ • l)
    (p : T.rows (FDComod.inverseCoeff b)) :
    rowsEquiv hq hj hU b hl' p = rowsEquiv hq hj hU b hl
      (chartFunction j (fun _ => hU.ge ⟨_, rfl⟩) ((fst X P.base).left.appLE U
        (box X.hom P.base U ⊤) inf_le_left τ) • p) := by
  subst h
  rw [rowsEquiv_smul]
  obtain ⟨m, rfl⟩ := (bijective_bundleRows hq (fun _ => hU.ge ⟨_, rfl⟩) b hj
    fun _ hx => hU.le hx).2 p
  rw [rowsEquiv_bundleRows, rowsEquiv_bundleRows, boxSection, Scheme.Modules.pullbackSection_smul]
  exact Scheme.Modules.tmul_smul_right (M := P.torsor.associatedBundle V) _ m _

variable {B' : Type u} [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'} {T' : AffineTorsor k H B'}
  (f : AffineTorsor.Hom ψ T T')

/-- Restriction to a smaller chart. -/
theorem res_rowsEquiv {j' : (Spec (.of B')).asOver (Spec (.of k)) ⟶ X ⊗ P.base}
    {q' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ P.torsor.tot}
    (hq' : IsBaseChange T'.torsor P.torsor j' q') (hj' : IsOpenImmersion j'.left)
    {U' : X.left.Opens}
    (hU' : (box X.hom P.base U' ⊤ : Set (Total X.hom P.base)) = Set.range j'.left)
    (hf : f.specMap ≫ q = q') (h : U' ≤ U)
    (p : T.rows (FDComod.inverseCoeff b)) :
    Scheme.Modules.res _ (box_mono h le_rfl) (rowsEquiv hq hj hU b hl p) =
      rowsEquiv hq' hj' hU' b (hl.res h) (f.mapRows p) := by
  obtain ⟨m, rfl⟩ := (bijective_bundleRows hq (fun _ => hU.ge ⟨_, rfl⟩) b hj
    fun _ hx => hU.le hx).2 p
  rw [← bundleRows_map hq (fun _ => hU.ge ⟨_, rfl⟩) b hq' (fun _ => hU'.ge ⟨_, rfl⟩) f hf
    (box_mono h le_rfl), rowsEquiv_bundleRows, rowsEquiv_bundleRows, ← res_boxSection]
  exact Scheme.Modules.res_tmul (M := P.torsor.associatedBundle V) (box_mono h le_rfl) m _

/-- **Inverse images along a map of families.** -/
theorem twistedBundleComparison_rowsEquiv {P' : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
    {j' : (Spec (.of B')).asOver (Spec (.of k)) ⟶ X ⊗ P'.base}
    {q' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ P'.torsor.tot}
    (hq' : IsBaseChange T'.torsor P'.torsor j' q') (hj' : IsOpenImmersion j'.left)
    (hU' : (box X.hom P'.base U ⊤ : Set (Total X.hom P'.base)) = Set.range j'.left)
    (φ : P' ⟶ P) (hf : f.specMap ≫ q = q' ≫ φ.map.hom)
    (p : T.rows (FDComod.inverseCoeff b)) :
    (twistedBundleComparison V N φ).app (box X.hom P'.base U ⊤)
        (DetCohomology.pullbackSection φ.base (V' := ⊤) le_top (rowsEquiv hq hj hU b hl p)) =
      rowsEquiv hq' hj' hU' b hl (f.mapRows p) := by
  obtain ⟨m, rfl⟩ := (bijective_bundleRows hq (fun _ => hU.ge ⟨_, rfl⟩) b hj
    fun _ hx => hU.le hx).2 p
  have hB : box X.hom P'.base U ⊤ ≤ totalMap X.hom φ.base ⁻¹ᵁ box X.hom P.base U ⊤ :=
    DetCohomology.box_le_preimage_totalMap φ.base U le_top
  have hB' : box X.hom P'.base U ⊤ ≤ (X ◁ φ.base).left ⁻¹ᵁ box X.hom P.base U ⊤ := by
    rwa [whiskerLeft_left_eq_totalMap]
  rw [rowsEquiv_bundleRows, ← bundleRows_pullSection hq (fun _ => hU.ge ⟨_, rfl⟩) b hq' φ.map f hf
    (fun _ => hU'.ge ⟨_, rfl⟩) hB' m, rowsEquiv_bundleRows]
  exact Scheme.Modules.app_pullbackSection_tmul (g := totalMap X.hom φ.base)
    (N := (Scheme.Modules.pullback (X := Total X.hom P.base)
      (Limits.pullback.fst X.hom P.base.hom)).obj N)
    (N' := (Scheme.Modules.pullback (X := Total X.hom P'.base)
      (Limits.pullback.fst X.hom P'.base.hom)).obj N) rfl rfl (twistedBundleComparison_heq φ) hB
    HEq.rfl HEq.rfl (associatedBundleMap_app φ hB hB' m) (pullbackCompCongr_boxSection φ.base hB l)

end ClassicalLanglands.Bun
