/-
Sections and maps of line bundles on the quotient of a stack by charts modulo a group.
-/
import Canon.ClassicalLanglands.StackLineBundle.Sections
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System
import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.ClassicalLanglands.Connection.PullbackTransport
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Generators
import Canon.Lemmas.FurtherProofs.BundleQuotient.ChartFunctions
import Canon.Lemmas.StatementNotions.AmpleGenerator.SchemeModule
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Line bundles on the quotient

Let a stack be covered by charts modulo an affine group with a normalised integral, and let `Q` be
the scheme glued from the quotients of the charts. A module on `Q` has an inverse image on the
stack. For a line bundle the sections over an open part of `Q` are the sections of its inverse
images on the families over this part that agree along the maps of families: near a point the line
bundle has a generator and the point lies in one chart, so this is the statement on functions there.

## Main definitions

* `AlgebraicGeometry.StackModule.restrictLE`: the restriction of sections along a map of families.
* `AlgebraicGeometry.QuotientCharts.Quotient.pullModule`: the inverse image of a module.
* `AlgebraicGeometry.QuotientCharts.Quotient.pull`: the inverse image of a section.

## Main results

* `AlgebraicGeometry.QuotientCharts.Quotient.existsUnique_pullbackSectionHom`: sections over an open
  part.
* `AlgebraicGeometry.QuotientCharts.Quotient.existsUnique_section`: global sections.
* `AlgebraicGeometry.QuotientCharts.Quotient.existsUnique_hom`: maps of line bundles.
-/

noncomputable section

universe u v w

open CategoryTheory Limits RightComodule TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

/-- Let sections of a module be determined by their inverse images under the maps `q i`. Maps of the
inverse images of another module to those of this one that take inverse images of sections to
inverse images of sections come from exactly one map. -/
theorem existsUnique_hom_of_forall {X : Scheme.{u}} {I : Type*} {T : I → Scheme.{u}}
    (q : ∀ i, T i ⟶ X) {N N' : X.Modules}
    (φ : ∀ i, (pullback (q i)).obj N ⟶ (pullback (q i)).obj N')
    (h : ∀ (V : X.Opens) (s : Γ(N, V)), ∃! t : Γ(N', V), ∀ i, pullbackSectionHom (q i) N' le_rfl t =
      (φ i).app (q i ⁻¹ᵁ V) (pullbackSectionHom (q i) N le_rfl s)) :
    ∃! f : N ⟶ N', ∀ i, (pullback (q i)).map f = φ i := by
  choose t ht ht' using h
  have hadd : ∀ V s s', t V (s + s') = t V s + t V s' := fun V s s' ↦
    (ht' V _ _ fun i ↦ by rw [map_add, ht, ht, map_add, map_add]).symm
  have hres : ∀ {W V : X.Opens} (h : V ≤ W) (s : Γ(N, W)), t V (N.res h s) = N'.res h (t W s) :=
    fun {W V} h s ↦ (ht' V _ _ fun i ↦ by
      have hV := (q i).preimage_mono h
      rw [pullbackSection_res, pullbackSection_res, ← res_pullbackSection N' le_rfl hV,
        ← res_pullbackSection N le_rfl hV, ht, res_app]).symm
  have hsmul : ∀ (V : X.Opens) (r : Γ(X, V)) (s : Γ(N, V)), t V (r • s) = r • t V s := fun V r s ↦
    (ht' V _ _ fun i ↦ by
      rw [pullbackSection_smul, pullbackSection_smul, ht, Hom.app_smul]).symm
  let f : N ⟶ N' := homOfSections (fun V ↦ AddMonoidHom.mk' (t V) (hadd V)) hres hsmul
  refine ⟨f, fun i ↦ pullback_hom_ext fun V s ↦ ?_, fun g hg ↦ ?_⟩
  · exact (pullbackSection_naturality f le_rfl s).trans (ht V s i)
  · refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
    ext s
    exact ht' V s _ fun i ↦ (pullbackSection_naturality g le_rfl s).symm.trans (by rw [hg i])

variable {X S Z : Scheme.{u}} (φ : X ⟶ S) {U : S.Opens} {W : X.Opens}

/-- The map of sections over open parts given by a map from an inverse image. -/
def pullApp {M : S.Modules} {N : X.Modules} (m : (pullback φ).obj M ⟶ N) (h : W ≤ φ ⁻¹ᵁ U)
    (x : Γ(M, U)) : Γ(N, W) :=
  m.app W (pullbackSectionHom φ M h x)

/-- The comparison of inverse images takes a section pulled back in two steps to the one pulled back
at once. -/
theorem pullApp_comp {q : S ⟶ Z} {q' : X ⟶ Z} (w : φ ≫ q = q') (M : Z.Modules) {V : Z.Opens}
    (h : U ≤ q ⁻¹ᵁ V) (h' : W ≤ φ ⁻¹ᵁ U) (h'' : W ≤ q' ⁻¹ᵁ V) (x : Γ(M, V)) :
    pullApp φ (pullbackCompCongrIso w M).hom h' (pullbackSectionHom q M h x) =
      pullbackSectionHom q' M h'' x := by
  subst w
  rw [pullbackCompCongrIso_rfl]
  exact pullbackComp_hom_pullbackSection φ q M h h' x

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.StackModule

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} (L : StackModule π)
  {a b : Y} (f : a ⟶ b) {U U' : (π.obj b).left.Opens} {W W' : (π.obj a).left.Opens}

/-- The restriction of sections over open parts along a map of families. -/
def restrictLE (h : W ≤ (π.map f).left ⁻¹ᵁ U) (x : Γ(L.obj b, U)) : Γ(L.obj a, W) :=
  pullApp (π.map f).left (L.map f) h x

variable {L f}

/-- The restriction in terms of another form of the comparison map. -/
theorem restrictLE_eq {m : (Scheme.Modules.pullback (π.map f).left).obj (L.obj b) ⟶ L.obj a}
    (h : W ≤ (π.map f).left ⁻¹ᵁ U) (hm : L.map f = m) (x : Γ(L.obj b, U)) :
    L.restrictLE f h x = pullApp (π.map f).left m h x :=
  congrArg (pullApp (π.map f).left · h x) hm

/-- The restrictions on inverse images of sections. -/
theorem restrictLE_ofQuasicoherent {X : Over B} {q : ∀ y, π.obj y ⟶ X}
    (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) (M : X.left.Modules) [M.IsQuasicoherent]
    {V : X.left.Opens} (h : U ≤ (q b).left ⁻¹ᵁ V) (h' : W ≤ (π.map f).left ⁻¹ᵁ U)
    (h'' : W ≤ (q a).left ⁻¹ᵁ V) (s : Γ(M, V)) :
    (ofQuasicoherent q @hq M).restrictLE f h' (pullbackSectionHom (q b).left M h s) =
      pullbackSectionHom (q a).left M h'' s :=
  (restrictLE_eq h' (StatementNotions.ofQuasicoherent_map @hq M f) _).trans
    (pullApp_comp _ _ M h h' h'' s)

/-- The restriction of a multiple. -/
theorem restrictLE_smul (h : W ≤ (π.map f).left ⁻¹ᵁ U) (r : Γ((π.obj b).left, U))
    (x : Γ(L.obj b, U)) :
    L.restrictLE f h (r • x) = (π.map f).left.appLE U W h r • L.restrictLE f h x :=
  (congrArg ((L.map f).app W) (pullbackSection_smul _ h r x)).trans (Hom.app_smul _ _ _)

/-- Restrictions over smaller parts. -/
theorem res_restrictLE (h : W ≤ (π.map f).left ⁻¹ᵁ U) (hW : W' ≤ W) (x : Γ(L.obj b, U)) :
    (L.obj a).res hW (L.restrictLE f h x) = L.restrictLE f (hW.trans h) x :=
  (res_app (L.map f) hW _).trans (congrArg ((L.map f).app W') (res_pullbackSection _ h hW x))

/-- Restrictions of sections over larger parts. -/
theorem restrictLE_res (h : W ≤ (π.map f).left ⁻¹ᵁ U') (hU : U' ≤ U) (x : Γ(L.obj b, U)) :
    L.restrictLE f h ((L.obj b).res hU x) =
      L.restrictLE f (h.trans ((π.map f).left.preimage_mono hU)) x :=
  congrArg ((L.map f).app W) (pullbackSection_res _ h hU x)

/-- Global sections are families of sections that are compatible with restrictions. -/
theorem mem_sections_iff_restrictLE {σ : ∀ y, Γ(L.obj y, ⊤)} : σ ∈ L.sections ↔
    ∀ {a b : Y} (f : a ⟶ b), L.restrictLE f (U := ⊤) (W := ⊤) le_rfl (σ b) = σ a :=
  ⟨fun h a b f ↦ (congrArg ((L.map f).app ⊤) (res_self _)).trans (h a b f),
    fun h _ _ f ↦ (congrArg ((L.map f).app ⊤) (res_self _)).symm.trans (h f)⟩

/-- Maps of modules commute with restrictions. -/
theorem restrictLE_app {L' : StackModule π} (φ : L ⟶ L') (h : W ≤ (π.map f).left ⁻¹ᵁ U)
    (x : Γ(L.obj b, U)) :
    L'.restrictLE f h ((φ.app b).app U x) = (φ.app a).app W (L.restrictLE f h x) :=
  (congrArg ((L'.map f).app W) (pullbackSection_naturality (φ.app b) h x).symm).trans
    congr(($(φ.naturality f)).app W (pullbackSectionHom (π.map f).left _ h x))

/-- Sections over the image of an open immersion are determined by their restrictions. -/
theorem restrictLE_injective [IsOpenImmersion (π.map f).left] [IsIso (L.map f)] :
    Function.Injective
      (L.restrictLE f (U := (π.map f).left ''ᵁ W) ((π.map f).left.preimage_image_eq W).ge) :=
  (ConcreteCategory.bijective_of_isIso ((L.map f).app W)).1.comp
    (bijective_pullbackSection_of_isOpenImmersion (π.map f).left _ _ rfl).1

end AlgebraicGeometry.StackModule

namespace AlgebraicGeometry.QuotientCharts.Quotient

open Scheme.Modules hiding pullback

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (CommRingCat.of k))} {ι : Type u}
  {A : QuotientCharts H π ι} {μ : H →ₗ[k] k} (Q : A.Quotient)

/-- The inverse image on the stack of a module on the quotient. -/
abbrev pullModule (N : Q.pt.left.Modules) [N.IsQuasicoherent] : StackModule π :=
  StackModule.ofQuasicoherent Q.q.app (Cocone.w ⟨Q.pt, Q.q⟩) N

/-- The inverse image of a section. -/
def pull (N : Q.pt.left.Modules) [N.IsQuasicoherent] (s : Γ(N, ⊤)) (y : Y) :
    Γ((Q.pullModule N).obj y, ⊤) :=
  pullbackSec (Q.q.app y).left N ⊤ s

/-- The map from the base of a family to the quotient. -/
abbrev toPt (y : Y) : (π.obj y).left ⟶ Q.pt.left :=
  (Q.q.app y).left

/-- The maps to the quotient are compatible with maps of families. -/
theorem map_comp_toPt {a b : Y} (f : a ⟶ b) : (π.map f).left ≫ Q.toPt b = Q.toPt a :=
  congrArg (·.left) (Cocone.w ⟨Q.pt, Q.q⟩ f)

/-- The part of a family over an open part of the quotient. -/
theorem preimage_toPt_le (V : Q.pt.left.Opens) {a b : Y} (f : a ⟶ b) :
    Q.toPt a ⁻¹ᵁ V ≤ (π.map f).left ⁻¹ᵁ Q.toPt b ⁻¹ᵁ V := by
  rw [← Q.map_comp_toPt f]
  rfl

section Compatible

variable {V : Q.pt.left.Opens} {L : StackModule π}

/-- Sections of a module on the stack over an open part of the quotient, one for each family, that
agree along the maps of families. -/
def IsCompatible (σ : ∀ y, Γ(L.obj y, Q.toPt y ⁻¹ᵁ V)) : Prop :=
  ∀ ⦃a b : Y⦄ (f : a ⟶ b), L.restrictLE f (Q.preimage_toPt_le V f) (σ b) = σ a

variable {Q} {σ τ : ∀ y, Γ(L.obj y, Q.toPt y ⁻¹ᵁ V)}

/-- Compatible sections restricted to a smaller part. -/
theorem IsCompatible.res (hσ : Q.IsCompatible σ) {U : Q.pt.left.Opens} (h : U ≤ V) :
    Q.IsCompatible fun y ↦ (L.obj y).res ((Q.toPt y).preimage_mono h) (σ y) := fun a _ f ↦ by
  dsimp only
  rw [StackModule.restrictLE_res, ← hσ f, StackModule.res_restrictLE]

/-- A map of modules takes compatible sections to compatible sections. -/
theorem IsCompatible.map {L' : StackModule π} (φ : L ⟶ L') (hσ : Q.IsCompatible σ) :
    Q.IsCompatible fun y ↦ (φ.app y).app (Q.toPt y ⁻¹ᵁ V) (σ y) := fun a _ f ↦
  (StackModule.restrictLE_app φ _ _).trans (congrArg ((φ.app a).app _) (hσ f))

/-- Compatible sections that agree on a family agree where other families have open maps from
families that map to it. -/
theorem IsCompatible.exists_res_eq (hσ : Q.IsCompatible σ) (hτ : Q.IsCompatible τ) {y y' z : Y}
    (g : z ⟶ y) (f : z ⟶ y') [IsOpenImmersion (π.map g).left] (h : σ y' = τ y') {t : (π.obj y).left}
    (ht : t ∈ Set.range (π.map g).left) (htV : t ∈ Q.toPt y ⁻¹ᵁ V) :
    ∃ (W : (π.obj y).left.Opens) (hW : W ≤ Q.toPt y ⁻¹ᵁ V), t ∈ W ∧
      (L.obj y).res hW (σ y) = (L.obj y).res hW (τ y) := by
  have hW : (π.map g).left ''ᵁ (Q.toPt z ⁻¹ᵁ V) ≤ Q.toPt y ⁻¹ᵁ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact Q.preimage_toPt_le V g hx
  refine ⟨_, hW, ?_, StackModule.restrictLE_injective (f := g) ?_⟩
  · obtain ⟨x, rfl⟩ := ht
    refine ⟨x, ?_, rfl⟩
    change Q.toPt z x ∈ V
    rw [← Q.map_comp_toPt g]
    exact htV
  · rw [StackModule.restrictLE_res, StackModule.restrictLE_res]
    exact (hσ g).trans (((hσ f).symm.trans ((congrArg _ h).trans (hτ f))).trans (hτ g).symm)

/-- Compatible sections that agree on the charts are equal. -/
theorem IsCompatible.ext (hσ : Q.IsCompatible σ) (hτ : Q.IsCompatible τ) (hA : A.IsAtlas)
    (h : ∀ i, σ (A.obj i) = τ (A.obj i)) : σ = τ :=
  funext fun y ↦ eq_of_nhds_res_eq fun t ht ↦ by
    obtain ⟨i, z, g, f, hg, htg⟩ := hA.exists_hom y t
    obtain ⟨W, hW, htW, h1⟩ := hσ.exists_res_eq hτ g f (h i) htg ht
    exact ⟨W, hW, htW, h1⟩

/-- Over a part of one chart compatible sections that agree on this chart are equal. -/
theorem IsCompatible.ext_of_subset (hσ : Q.IsCompatible σ) (hτ : Q.IsCompatible τ) (hA : A.IsAtlas)
    {i : ι} (hV : (V : Set Q.pt.left) ⊆ Set.range (Q.chart i).left)
    (h : σ (A.obj i) = τ (A.obj i)) : σ = τ :=
  hσ.ext hτ hA fun j ↦ eq_of_nhds_res_eq fun t ht ↦ by
    have h1 : Q.toPt (A.obj j) t ∈ Set.range (Q.chart i).left := hV ht
    rw [toPt, Q.q_obj j] at h1
    obtain ⟨z, g, f, hg, x, hx⟩ :=
      hA.exists_hom_of_ratio _ ((Q.mem_range_iff j i (A.toBase j t)).1 h1)
    have h2 : (π.map g).left x = t := (A.toBase j).isOpenEmbedding.injective hx
    obtain ⟨W, hW, htW, h3⟩ := hσ.exists_res_eq hτ g f h ⟨x, h2⟩ ht
    exact ⟨W, hW, htW, h3⟩

end Compatible

variable {N : Q.pt.left.Modules} [N.IsQuasicoherent] {V : Q.pt.left.Opens}

/-- The restrictions along maps of families take inverse images of sections to inverse images. -/
theorem restrictLE_pullbackSectionHom {a b : Y} (f : a ⟶ b) {U : (π.obj b).left.Opens}
    {W : (π.obj a).left.Opens} (h : U ≤ Q.toPt b ⁻¹ᵁ V) (h' : W ≤ (π.map f).left ⁻¹ᵁ U)
    (h'' : W ≤ Q.toPt a ⁻¹ᵁ V) (s : Γ(N, V)) :
    (Q.pullModule N).restrictLE f h' (pullbackSectionHom (Q.toPt b) N h s) =
      pullbackSectionHom (Q.toPt a) N h'' s :=
  StackModule.restrictLE_ofQuasicoherent (q := Q.q.app) (Cocone.w ⟨Q.pt, Q.q⟩) N h h' h'' s

/-- The restrictions of multiples of inverse images. -/
theorem restrictLE_smul_pullbackSectionHom {a b : Y} (f : a ⟶ b) {U : (π.obj b).left.Opens}
    {W : (π.obj a).left.Opens} (h : U ≤ Q.toPt b ⁻¹ᵁ V) (h' : W ≤ (π.map f).left ⁻¹ᵁ U)
    (h'' : W ≤ Q.toPt a ⁻¹ᵁ V) (r : Γ((π.obj b).left, U)) (s : Γ(N, V)) :
    (Q.pullModule N).restrictLE f h' (r • pullbackSectionHom (Q.toPt b) N h s) =
      (π.map f).left.appLE U W h' r • pullbackSectionHom (Q.toPt a) N h'' s :=
  (StackModule.restrictLE_smul h' r _).trans
    (congrArg (_ • ·) (Q.restrictLE_pullbackSectionHom f h h' h'' s))

/-- Inverse images of sections commute with restriction. -/
theorem pullbackSectionHom_res {W : Q.pt.left.Opens} (h : W ≤ V) (s : Γ(N, V)) (y : Y) :
    pullbackSectionHom (Q.toPt y) N le_rfl (N.res h s) = ((Q.pullModule N).obj y).res
      ((Q.toPt y).preimage_mono h) (pullbackSectionHom (Q.toPt y) N le_rfl s) :=
  (pullbackSection_res N _ h s).trans (res_pullbackSection N _ _ s).symm

/-- The inverse image of a line bundle is a line bundle. -/
theorem isLineBundle_pullModule (hN : N.IsInvertible) : (Q.pullModule N).IsLineBundle :=
  ⟨fun _ ↦ isLocallyFreeOfRank_one_pullback _ (StatementNotions.isLocallyFreeOfRank_one hN)⟩

/-- The inverse image of a section over the quotient. -/
theorem pull_eq (s : Γ(N, ⊤)) (y : Y) :
    Q.pull N s y = pullbackSectionHom (Q.toPt y) N (V := ⊤) le_rfl s :=
  (res_self _).symm

/-- The inverse image of a section is a global section. -/
theorem pull_mem_sections (s : Γ(N, ⊤)) : Q.pull N s ∈ (Q.pullModule N).sections :=
  StackModule.mem_sections_iff_restrictLE.2 fun f ↦ by
    rw [pull_eq, pull_eq]
    exact Q.restrictLE_pullbackSectionHom f le_rfl le_rfl le_rfl s

/-- The inverse images of a section agree along the maps of families. -/
theorem isCompatible_pullbackSectionHom (s : Γ(N, V)) :
    Q.IsCompatible (L := Q.pullModule N) fun y ↦ pullbackSectionHom (Q.toPt y) N le_rfl s :=
  fun _ _ f ↦ Q.restrictLE_pullbackSectionHom f le_rfl _ le_rfl s

variable {Q}

/-- The multiples of a generator over a part of one chart. -/
theorem IsCompatible.existsUnique_of_isGenerator
    {σ : ∀ y, Γ((Q.pullModule N).obj y, Q.toPt y ⁻¹ᵁ V)} (hσ : Q.IsCompatible σ) (hA : A.IsAtlas)
    (hμ : IsNormalizedIntegral μ) {i : ι}
    (hV : (V : Set Q.pt.left) ⊆ Set.range (Q.chart i).left) {e : Γ(N, V)} (he : IsGenerator N e) :
    ∃! s : Γ(N, V), pullbackSectionHom (Q.toPt (A.obj i)) N le_rfl s = σ (A.obj i) := by
  let p := Q.toPt (A.obj i)
  have hp : ∀ g : Γ(Q.pt.left, V), pullbackSectionHom p N le_rfl (g • e) =
      p.app V g • pullbackSectionHom p N le_rfl e := fun g ↦ by
    rw [pullbackSection_smul, Scheme.Hom.appLE_eq_app]
  have he' := he.pullbackSection p ‹_›
  have hinj : ∀ {r r' : Γ((π.obj (A.obj i)).left, p ⁻¹ᵁ V)},
      r • pullbackSectionHom p N le_rfl e = r' • pullbackSectionHom p N le_rfl e → r = r' :=
    fun h ↦ (he' _ le_rfl).1 (by simpa using h)
  obtain ⟨φ, hφ⟩ := (he' _ le_rfl).2 (σ (A.obj i))
  replace hφ : φ • pullbackSectionHom p N le_rfl e = σ (A.obj i) := by rwa [res_self] at hφ
  obtain ⟨g, hg, hg'⟩ := Q.existsUnique_app hA hμ hV φ fun z f f' h h' ↦ by
    have h0 : ⊤ ≤ Q.toPt z ⁻¹ᵁ V := by rwa [← Q.map_comp_toPt f]
    have key : ∀ (f : z ⟶ A.obj i) (h : ⊤ ≤ (π.map f).left ⁻¹ᵁ p ⁻¹ᵁ V),
        (π.map f).left.appLE _ ⊤ h φ • pullbackSectionHom (Q.toPt z) N h0 e =
          ((Q.pullModule N).obj z).res h0 (σ z) := fun f h ↦ by
      rw [← hσ f, StackModule.res_restrictLE, ← hφ]
      exact (Q.restrictLE_smul_pullbackSectionHom f le_rfl h h0 φ e).symm
    exact (he.pullbackSection_of_le (Q.toPt z) ‹_› h0 _ le_rfl).1
      (by simpa using (key f h).trans (key f' h').symm)
  refine ⟨g • e, (hp g).trans ((congrArg (· • _) hg).trans hφ), fun s hs ↦ ?_⟩
  obtain ⟨g', rfl⟩ := (he _ le_rfl).2 s
  simp only [res_self] at hs ⊢
  rw [hg' g' (hinj ((hp g').symm.trans (hs.trans hφ.symm)))]

/-- Compatible sections come from exactly one section near every point. -/
theorem IsCompatible.exists_existsUnique
    {σ : ∀ y, Γ((Q.pullModule N).obj y, Q.toPt y ⁻¹ᵁ V)} (hσ : Q.IsCompatible σ) (hA : A.IsAtlas)
    (hμ : IsNormalizedIntegral μ) (hN : N.IsInvertible) {x : Q.pt.left} (hx : x ∈ V) :
    ∃ (W : Q.pt.left.Opens) (hW : W ≤ V), x ∈ W ∧
      ∃! s : Γ(N, W), ∀ y, pullbackSectionHom (Q.toPt y) N le_rfl s =
        ((Q.pullModule N).obj y).res ((Q.toPt y).preimage_mono hW) (σ y) := by
  obtain ⟨U, hxU, e, he⟩ := hN.exists_isGenerator x
  obtain ⟨i, hi⟩ := Q.exists_mem_range x
  have := Q.isOpenImmersion i
  have hW : U ⊓ (V ⊓ (Q.chart i).left.opensRange) ≤ V := inf_le_right.trans inf_le_left
  obtain ⟨s, hs, hs'⟩ := (hσ.res hW).existsUnique_of_isGenerator hA hμ
    (fun y hy ↦ hy.2.2) (he.res inf_le_left)
  refine ⟨_, hW, ⟨hxU, hx, hi⟩, s, fun y ↦ ?_, fun s' h' ↦ hs' s' (h' _)⟩
  exact congrFun ((Q.isCompatible_pullbackSectionHom s).ext_of_subset (hσ.res hW) hA
    (fun y hy ↦ hy.2.2) hs) y

variable (Q)

/-- Sections of a line bundle with the same inverse images are equal. -/
theorem eq_of_forall_pullbackSectionHom_eq (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ)
    (hN : N.IsInvertible) {s s' : Γ(N, V)} (h : ∀ y, pullbackSectionHom (Q.toPt y) N le_rfl s =
      pullbackSectionHom (Q.toPt y) N le_rfl s') : s = s' :=
  eq_of_nhds_res_eq fun x hx ↦ by
    obtain ⟨W, hW, hxW, h1⟩ :=
      (Q.isCompatible_pullbackSectionHom s).exists_existsUnique hA hμ hN hx
    refine ⟨W, hW, hxW, h1.unique (fun y ↦ Q.pullbackSectionHom_res hW s y) fun y ↦ ?_⟩
    exact (Q.pullbackSectionHom_res hW s' y).trans (congrArg _ (h y).symm)

/-- **Sections over an open part of the quotient** of a line bundle are the compatible sections of
its inverse images. -/
theorem existsUnique_pullbackSectionHom (hA : A.IsAtlas)
    (hμ : IsNormalizedIntegral μ) (hN : N.IsInvertible)
    {σ : ∀ y, Γ((Q.pullModule N).obj y, Q.toPt y ⁻¹ᵁ V)} (hσ : Q.IsCompatible σ) :
    ∃! s : Γ(N, V), ∀ y, pullbackSectionHom (Q.toPt y) N le_rfl s = σ y := by
  choose W hW hxW s hs hs' using fun x : V ↦ hσ.exists_existsUnique hA hμ hN x.2
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨N.presheaf, N.isSheaf⟩ W V
    (fun x ↦ homOfLE (hW x)) (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) s fun x x' ↦
      Q.eq_of_forall_pullbackSectionHom_eq hA hμ hN fun y ↦ by
        refine (Q.pullbackSectionHom_res inf_le_left (s x) y).trans (Eq.trans ?_
          (Q.pullbackSectionHom_res inf_le_right (s x') y).symm)
        rw [hs x y, hs x' y, res_res, res_res]
  have h1 : ∀ y, pullbackSectionHom (Q.toPt y) N le_rfl g = σ y := fun y ↦
    eq_of_nhds_res_eq fun t ht ↦ by
      let x : V := ⟨Q.toPt y t, ht⟩
      refine ⟨Q.toPt y ⁻¹ᵁ W x, (Q.toPt y).preimage_mono (hW x), hxW x, ?_⟩
      exact (Q.pullbackSectionHom_res (hW x) g y).symm.trans ((congrArg _ (hg x)).trans (hs x y))
  exact ⟨g, h1, fun s' h' ↦
    Q.eq_of_forall_pullbackSectionHom_eq hA hμ hN fun y ↦ (h' y).trans (h1 y).symm⟩

/-- A global section of the inverse image on the stack of a line bundle on the quotient comes from
exactly one section. -/
theorem existsUnique_section (hA : A.IsAtlas)
    (hμ : IsNormalizedIntegral μ) (hN : N.IsInvertible)
    {σ : ∀ y, Γ((Q.pullModule N).obj y, ⊤)} (hσ : σ ∈ (Q.pullModule N).sections) :
    ∃! s : Γ(N, ⊤), Q.pull N s = σ := by
  have h : ∀ s, Q.pull N s = σ ↔ ∀ y, pullbackSectionHom (Q.toPt y) N le_rfl s = σ y := fun s ↦
    funext_iff.trans (forall_congr' fun y ↦ (res_self _).symm.congr_left)
  simp only [h]
  exact Q.existsUnique_pullbackSectionHom (V := ⊤) hA hμ hN fun a b f ↦
    StackModule.mem_sections_iff_restrictLE.1 hσ f

/-- A map between the inverse images on the stack of line bundles on the quotient comes from exactly
one map. -/
theorem existsUnique_hom (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ)
    {N' : Q.pt.left.Modules} [N'.IsQuasicoherent] (hN' : N'.IsInvertible)
    (φ : Q.pullModule N ⟶ Q.pullModule N') :
    ∃! f : N ⟶ N', ∀ y, (Scheme.Modules.pullback (Q.q.app y).left).map f = φ.app y :=
  existsUnique_hom_of_forall Q.toPt φ.app fun _ s ↦
    Q.existsUnique_pullbackSectionHom hA hμ hN' ((Q.isCompatible_pullbackSectionHom s).map φ)

end AlgebraicGeometry.QuotientCharts.Quotient
