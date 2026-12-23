import Canon.ClassicalLanglands.StackLineBundle.Sections
import Canon.Lemmas.FurtherProofs.BundleQuotient.AffineFamilies
import Canon.Lemmas.FurtherProofs.BundleQuotient.ChartFunctions
import Canon.Lemmas.StatementNotions.AmpleGenerator.Restriction
import Canon.Lemmas.StatementNotions.RankOne
import Canon.Lemmas.Unicity.Density

/-!
# Line bundles with sections of given ratios

Two modules with sections that generate them on the same open sets and have the same ratios are
isomorphic. So a line bundle on a stack with an atlas modulo a group is determined by the ratios
of global sections that generate it on the charts, and these are seen at the rational points.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_iso_of_ratio`: modules on a scheme.
* `AlgebraicGeometry.StackModule.nonempty_iso_of_ratio`: modules on a stack.
* `AlgebraicGeometry.QuotientCharts.IsAtlas.nonempty_iso_of_charts`: line bundles on a stack with
  an atlas.
* `AlgebraicGeometry.QuotientCharts.isGenerator_and_eq_of_points`: generators and their ratios are
  seen at the rational points.
-/

noncomputable section

universe u v w

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

open Scheme.Modules

section Modules

variable {X : Scheme.{u}} {L M : X.Modules} {ι : Type*} {s : ι → Γ(L, ⊤)} {t : ι → Γ(M, ⊤)}

/-- Maps of modules that agree on sections that generate near every point are equal. -/
theorem Scheme.Modules.hom_ext_of_generates
    (hs : ∀ x : X, ∃ (U : X.Opens) (i : ι), x ∈ U ∧ IsGenerator L (L.res (le_top : U ≤ ⊤) (s i)))
    {f g : L ⟶ M} (h : ∀ i, f.app ⊤ (s i) = g.app ⊤ (s i)) : f = g := by
  choose U i hx hi using hs
  refine hom_ext_of_generators (top_unique fun x _ ↦ Opens.mem_iSup.2 ⟨x, hx x⟩) hi fun x ↦ ?_
  rw [← res_app, ← res_app, h]

/-- **Two modules with sections that generate on the same open sets** and have the same ratios are
isomorphic. -/
theorem Scheme.Modules.exists_iso_of_ratio
    (hs : ∀ x : X, ∃ (U : X.Opens) (i : ι), x ∈ U ∧ IsGenerator L (L.res (le_top : U ≤ ⊤) (s i)) ∧
      IsGenerator M (M.res (le_top : U ≤ ⊤) (t i)))
    (h : ∀ (U : X.Opens) (i j : ι) (a : Γ(X, U)), IsGenerator L (L.res (le_top : U ≤ ⊤) (s i)) →
      L.res (le_top : U ≤ ⊤) (s j) = a • L.res (le_top : U ≤ ⊤) (s i) →
        M.res (le_top : U ≤ ⊤) (t j) = a • M.res (le_top : U ≤ ⊤) (t i)) :
    ∃ e : L ≅ M, ∀ i, e.hom.app ⊤ (s i) = t i := by
  choose U i hx hi hi' using hs
  have hr (x : X) (W : X.Opens) (hW : W ≤ U x) (j : ι) : ∃ a : Γ(X, W),
      L.res (le_top : W ≤ ⊤) (s j) = a • L.res (le_top : W ≤ ⊤) (s (i x)) ∧
        M.res (le_top : W ≤ ⊤) (t j) = a • M.res (le_top : W ≤ ⊤) (t (i x)) := by
    obtain ⟨a, ha⟩ := (hi x W hW).2 (L.res le_top (s j))
    simp only [res_res] at ha
    exact ⟨a, ha.symm, h W _ j a (by simpa only [res_res] using (hi x).res hW) ha.symm⟩
  obtain ⟨e, he, -⟩ := existsUnique_iso_of_generators
    (top_unique fun x _ ↦ Opens.mem_iSup.2 ⟨x, hx x⟩) hi hi' fun x y p hp ↦ by
      obtain ⟨a, ha⟩ := hr y (U x ⊓ U y) inf_le_right (i x)
      exact ⟨_, le_rfl, a, hp, by simpa only [res_res] using ha⟩
  refine ⟨e, fun j ↦ eq_of_nhds_res_eq fun x _ ↦ ⟨U x, le_top, hx x, ?_⟩⟩
  obtain ⟨a, ha, ha'⟩ := hr x (U x) le_rfl j
  rw [res_app, ha, Hom.app_smul, he, ha']

/-- Over the spectrum of a field a section of a line bundle that is not zero generates. -/
theorem Scheme.Modules.isGenerator_of_ne_zero {K : Type u} [Field K] (e : X ≅ Spec (.of K))
    (hL : L.IsInvertible) {z : Γ(L, ⊤)} (hz : z ≠ 0) : IsGenerator L z := by
  have : Subsingleton X := e.hom.homeomorph.injective.subsingleton
  let x : X := e.inv (default : PrimeSpectrum K)
  obtain ⟨U, hx, b, hb⟩ := hL.exists_isGenerator x
  obtain rfl : U = ⊤ := top_unique fun y _ ↦ Subsingleton.elim x y ▸ hx
  obtain ⟨c, rfl⟩ := (hb ⊤ le_rfl).2 z
  simp only [res_self] at hz ⊢
  let φ : Γ(X, ⊤) ≃+* K :=
    ((Scheme.Γ.mapIso e.op).symm ≪≫ Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  exact hb.smul ((MulEquiv.isUnit_map φ).1 (isUnit_iff_ne_zero.2
    ((map_ne_zero_iff φ φ.injective).2 fun h ↦ hz (by rw [h, zero_smul]))))

/-- A section over an open set in the image of an open immersion generates when its inverse image
generates. -/
theorem Scheme.Modules.isGenerator_of_pullbackSection_openImmersion {Z : Scheme.{u}} {j : Z ⟶ X}
    [IsOpenImmersion j] {V : X.Opens} (hV : V ≤ j.opensRange) {m : Γ(L, V)}
    (h : IsGenerator ((Scheme.Modules.pullback j).obj L)
      (pullbackSectionHom j L (le_refl (j ⁻¹ᵁ V)) m)) : IsGenerator L m := fun W hW ↦ by
  have := j.isIso_app W (hW.trans hV)
  have e := (j.image_preimage_eq_opensRange_inf W).trans (inf_eq_right.2 (hW.trans hV))
  refine ((bijective_pullbackSection_of_isOpenImmersion j L le_rfl e).of_comp_iff' _).1 ?_
  convert (h (j ⁻¹ᵁ W) (j.preimage_mono hW)).comp (ConcreteCategory.bijective_of_isIso (j.app W))
    using 1
  funext r
  rw [Function.comp_apply, Function.comp_apply, pullbackSection_smul, pullbackSection_res,
    res_pullbackSection, Scheme.Hom.app_eq_appLE]

end Modules

/-- Functions on spectra under maps that fit together. -/
theorem Scheme.appTop_ΓSpecIso_inv_of_comp_eq {X Z : Scheme.{u}} {R S : CommRingCat.{u}}
    {f : Z ⟶ X} {a : X ⟶ Spec S} {e : Z ⟶ Spec R} {φ : S ⟶ R} (h : f ≫ a = e ≫ Spec.map φ) (r : S) :
    f.appTop (a.appTop ((ΓSpecIso S).inv r)) = e.appTop ((ΓSpecIso R).inv (φ r)) := by
  rw [← CommRingCat.comp_apply, ← Hom.comp_appTop, h, Hom.comp_appTop]
  exact congrArg e.appTop congr($(ΓSpecIso_inv_naturality φ) r).symm

namespace StackModule

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

/-- Global sections are compatible with the comparison maps. -/
theorem map_pullbackSectionHom {N : StackModule π} {n : ∀ y, Γ(N.obj y, ⊤)} (hn : n ∈ N.sections)
    {y z : Y} (g : z ⟶ y) :
    (N.map g).app ⊤ (pullbackSectionHom (π.map g).left (N.obj y) (V := ⊤) le_rfl (n y)) = n z :=
  (congrArg ((N.map g).app ⊤) (res_self _)).trans (hn z y g)

/-- The same for modules on a stack. -/
theorem nonempty_iso_of_ratio {L M : StackModule π} {ι : Type*} {s : ι → ∀ y, Γ(L.obj y, ⊤)}
    {t : ι → ∀ y, Γ(M.obj y, ⊤)} (hs : ∀ i, s i ∈ L.sections) (ht : ∀ i, t i ∈ M.sections)
    (hg : ∀ (y : Y) (x : (π.obj y).left), ∃ (U : (π.obj y).left.Opens) (i : ι), x ∈ U ∧
      IsGenerator (L.obj y) ((L.obj y).res (le_top : U ≤ ⊤) (s i y)) ∧
      IsGenerator (M.obj y) ((M.obj y).res (le_top : U ≤ ⊤) (t i y)))
    (h : ∀ (y : Y) (U : (π.obj y).left.Opens) (i j : ι) (a : Γ((π.obj y).left, U)),
      IsGenerator (L.obj y) ((L.obj y).res (le_top : U ≤ ⊤) (s i y)) →
      (L.obj y).res (le_top : U ≤ ⊤) (s j y) = a • (L.obj y).res (le_top : U ≤ ⊤) (s i y) →
        (M.obj y).res (le_top : U ≤ ⊤) (t j y) = a • (M.obj y).res (le_top : U ≤ ⊤) (t i y)) :
    Nonempty (L ≅ M) := by
  choose e he using fun y ↦ exists_iso_of_ratio (hg y) (h y)
  refine ⟨isoMk e fun {a b} f ↦ ?_⟩
  have hq : (L.obj b).IsQuasicoherent := (isInvertible_of_isGenerator fun x ↦
    let ⟨U, i, hx, hi, _⟩ := hg b x; ⟨U, hx, _, hi⟩).isQuasicoherent
  refine hom_ext_of_generates (s := fun i ↦ pullbackSectionHom (π.map f).left (L.obj b) (V := ⊤)
    le_rfl (s i b)) (fun x ↦ ?_) fun i ↦ ?_
  · obtain ⟨U, i, hx, hi, -⟩ := hg b ((π.map f).left x)
    refine ⟨(π.map f).left ⁻¹ᵁ U, i, hx, ?_⟩
    have := hi.pullbackSection (π.map f).left hq
    rw [pullbackSection_res] at this
    exact (congrArg (IsGenerator _) (res_pullbackSection (L.obj b) (V := ⊤) le_rfl le_top _)).mpr
      this
  · refine (congrArg ((M.map f).app ⊤) (pullbackSection_naturality _ _ _)).trans ?_
    rw [he, map_pullbackSectionHom (ht i)]
    exact ((congrArg ((e a).hom.app ⊤) (map_pullbackSectionHom (hs i) f)).trans (he a i)).symm

section Transport

variable {y z : Y} (g : z ⟶ y) {N : StackModule π}

include g in
/-- Multiples of global sections at `y` are multiples at the source of each map to `y`. -/
theorem eq_smul_of_hom {n n' : ∀ y, Γ(N.obj y, ⊤)} (hn : n ∈ N.sections) (hn' : n' ∈ N.sections)
    {r : Γ((π.obj y).left, ⊤)} (h : n' y = r • n y) :
    n' z = (π.map g).left.appTop r • n z := by
  rw [← map_pullbackSectionHom hn g, ← map_pullbackSectionHom hn' g, h, Scheme.Hom.appTop,
    Scheme.Hom.app_eq_appLE]
  exact (congrArg ((N.map g).app ⊤) (pullbackSection_smul _ _ _ _)).trans (Hom.app_smul _ _ _)

include g in
/-- A section that generates at `y` generates at the source of each map to `y`. -/
theorem isGenerator_of_hom {n : ∀ y, Γ(N.obj y, ⊤)} (hn : n ∈ N.sections)
    (h : IsGenerator (N.obj y) (n y)) : IsGenerator (N.obj z) (n z) := by
  have h' := StatementNotions.isGenerator_app (N.map g) (h.pullback_top (π.map g).left)
  exact (congrArg (IsGenerator _) (map_pullbackSectionHom hn g)).mp h'

/-- A section that generates at the source of a map to `y` generates at `y` near the image. -/
theorem exists_isGenerator_of_hom (hN : N.IsLineBundle) {n : ∀ y, Γ(N.obj y, ⊤)}
    (hn : n ∈ N.sections) (h : IsGenerator (N.obj z) (n z)) (p : (π.obj z).left) :
    ∃ W : (π.obj y).left.Opens, (π.map g).left p ∈ W ∧
      IsGenerator (N.obj y) ((N.obj y).res (le_top : W ≤ ⊤) (n y)) := by
  refine exists_isGenerator_res_of_pullback
    (StatementNotions.isInvertible_of_rank_one (hN.isLocallyFree y)) (π.map g).left ?_ p
  rw [← map_pullbackSectionHom hn g] at h
  have h := StatementNotions.isGenerator_app (asIso (N.map g)).inv h
  exact (congrArg (IsGenerator _) congr(($((asIso (N.map g)).hom_inv_id)).app ⊤ _)).mp h

variable [IsOpenImmersion (π.map g).left]

variable (N) in
/-- The sections on the base of `y` over the image of that of `z`, as sections on that of `z`. -/
def transport (x : Γ(N.obj y, (π.map g).left.opensRange)) : Γ(N.obj z, ⊤) :=
  (N.map g).app ⊤ (pullbackSectionHom (π.map g).left _ (V := ⊤)
    (π.map g).left.preimage_opensRange.ge x)

theorem transport_res {n : ∀ y, Γ(N.obj y, ⊤)} (hn : n ∈ N.sections) :
    transport g N ((N.obj y).res le_top (n y)) = n z :=
  (congrArg ((N.map g).app ⊤) (pullbackSection_res _ _ _ _)).trans (map_pullbackSectionHom hn g)

theorem transport_smul (r : Γ((π.obj y).left, (π.map g).left.opensRange))
    (x : Γ(N.obj y, (π.map g).left.opensRange)) : transport g N (r • x) =
      (π.map g).left.appLE _ ⊤ (π.map g).left.preimage_opensRange.ge r • transport g N x :=
  (congrArg ((N.map g).app ⊤) (pullbackSection_smul _ _ _ _)).trans (Hom.app_smul _ _ _)

theorem injective_transport : Function.Injective (transport g N) := by
  have : IsIso ((N.map g).app ⊤) := Hom.isIso_iff_isIso_app.1 inferInstance ⊤
  exact (ConcreteCategory.bijective_of_isIso ((N.map g).app ⊤)).1.comp
    (bijective_pullbackSection_of_isOpenImmersion _ _ _ (by simp)).1

theorem isGenerator_of_transport {x : Γ(N.obj y, (π.map g).left.opensRange)}
    (hx : IsGenerator (N.obj z) (transport g N x)) :
    IsGenerator (N.obj y) x := by
  refine isGenerator_of_pullbackSection_openImmersion le_rfl ?_
  have h := StatementNotions.isGenerator_app (asIso (N.map g)).inv hx
  have e : (asIso (N.map g)).inv.app ⊤ (transport g N x) = pullbackSectionHom (π.map g).left _
      (V := ⊤) (π.map g).left.preimage_opensRange.ge x :=
    congr(($((asIso (N.map g)).hom_inv_id)).app ⊤ _)
  rw [e] at h
  exact (congrArg (IsGenerator _) (res_pullbackSection _ _ le_top x)).mp (h.res le_top)

end Transport

end StackModule

namespace QuotientCharts

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (CommRingCat.of k))} {ι : Type u}
  {A : QuotientCharts H π ι}

/-- Two line bundles on a stack with global sections that generate on the charts and have the
ratios of the atlas there are isomorphic. -/
theorem IsAtlas.nonempty_iso_of_charts (hA : A.IsAtlas)
    {L M : StackModule π} {s : ι → ∀ y, Γ(L.obj y, ⊤)} {t : ι → ∀ y, Γ(M.obj y, ⊤)}
    (hs : ∀ i, s i ∈ L.sections) (ht : ∀ i, t i ∈ M.sections)
    (hsi : ∀ i, IsGenerator (L.obj (A.obj i)) (s i (A.obj i)))
    (hti : ∀ i, IsGenerator (M.obj (A.obj i)) (t i (A.obj i)))
    (hsj : ∀ i j, s j (A.obj i) = A.ratioFunction i j • s i (A.obj i))
    (htj : ∀ i j, t j (A.obj i) = A.ratioFunction i j • t i (A.obj i)) : Nonempty (L ≅ M) := by
  have key (y : Y) (p : (π.obj y).left) : ∃ (U : (π.obj y).left.Opens) (l : ι), p ∈ U ∧
      IsGenerator (L.obj y) ((L.obj y).res (le_top : U ≤ ⊤) (s l y)) ∧
      IsGenerator (M.obj y) ((M.obj y).res (le_top : U ≤ ⊤) (t l y)) ∧
      ∀ j, ∃ c : Γ((π.obj y).left, U),
        (L.obj y).res (le_top : U ≤ ⊤) (s j y) = c • (L.obj y).res (le_top : U ≤ ⊤) (s l y) ∧
        (M.obj y).res (le_top : U ≤ ⊤) (t j y) = c • (M.obj y).res (le_top : U ≤ ⊤) (t l y) := by
    obtain ⟨l, z, g, f, _, hp⟩ := hA.exists_hom y p
    have hz := StackModule.isGenerator_of_hom f (hs l) (hsi l)
    have hz' := StackModule.isGenerator_of_hom f (ht l) (hti l)
    have hy := StackModule.isGenerator_of_transport g
      ((StackModule.transport_res g (hs l)).symm ▸ hz)
    have hy' := StackModule.isGenerator_of_transport g
      ((StackModule.transport_res g (ht l)).symm ▸ hz')
    refine ⟨(π.map g).left.opensRange, l, hp, hy, hy', fun j ↦ ?_⟩
    obtain ⟨c, hc⟩ := (hy _ le_rfl).2 ((L.obj y).res le_top (s j y))
    simp only [res_self] at hc
    refine ⟨c, hc.symm, StackModule.injective_transport g ?_⟩
    have hcz := congrArg (StackModule.transport g L) hc
    rw [StackModule.transport_smul, StackModule.transport_res g (hs j), StackModule.transport_res g
      (hs l), StackModule.eq_smul_of_hom f (hs l) (hs j) (hsj l j)] at hcz
    rw [StackModule.transport_smul, StackModule.transport_res g (ht j),
      StackModule.transport_res g (ht l), StackModule.eq_smul_of_hom f (ht l) (ht j) (htj l j)]
    have hinj := (hz ⊤ le_rfl).1
    simp only [res_self] at hinj
    exact congrArg (· • t l z) (hinj hcz).symm
  refine StackModule.nonempty_iso_of_ratio hs ht (fun y p ↦ ?_) fun y U i j a hi ha ↦ ?_
  · obtain ⟨U, l, hp, h, h', -⟩ := key y p
    exact ⟨U, l, hp, h, h'⟩
  · refine eq_of_nhds_res_eq fun p hp ↦ ?_
    obtain ⟨V, l, hpV, h, h', hr⟩ := key y p
    refine ⟨U ⊓ V, inf_le_left, ⟨hp, hpV⟩, ?_⟩
    obtain ⟨ci, hi, hi'⟩ := hr i
    obtain ⟨cj, hj, hj'⟩ := hr j
    replace ha := congrArg ((L.obj y).res (inf_le_left : U ⊓ V ≤ U)) ha
    replace hi := congrArg ((L.obj y).res (inf_le_right : U ⊓ V ≤ V)) hi
    replace hj := congrArg ((L.obj y).res (inf_le_right : U ⊓ V ≤ V)) hj
    replace hi' := congrArg ((M.obj y).res (inf_le_right : U ⊓ V ≤ V)) hi'
    replace hj' := congrArg ((M.obj y).res (inf_le_right : U ⊓ V ≤ V)) hj'
    have hinj := (h _ (inf_le_right : U ⊓ V ≤ V)).1
    simp only [res_smul, res_res] at ha hi hj hi' hj' hinj ⊢
    rw [hi, hj, smul_smul] at ha
    rw [hi', hj', smul_smul, hinj ha]

/-- The map of bases of a map that lies over a point of a chart. -/
theorem LiesOver.left {R : Type u} [CommRing R] [Algebra k R] {z : Y} {i : ι}
    {e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))} {f : z ⟶ A.obj i} {b : A.B i →ₐ[k] R}
    (h : A.LiesOver e f b) : (π.map f).left ≫ (A.base i).hom.left =
      e.hom.left ≫ Spec.map (CommRingCat.ofHom b.toRingHom) :=
  congrArg Over.Hom.left h

section Points

variable [π.IsFiberedInGroupoids] [IsAlgClosed k] {i : ι} [Algebra.FiniteType k (A.B i)]
  {M : StackModule π} (hM : M.IsLineBundle)

include hM

/-- A global section without zeros at the rational points of a chart generates there. -/
theorem isGenerator_of_points {t : ∀ y, Γ(M.obj y, ⊤)} (ht : t ∈ M.sections)
    (h : ∀ (z : Y) (e : π.obj z ≅ (Spec (.of k)).asOver (Spec (.of k))) (f : z ⟶ A.obj i)
      (b : A.B i →ₐ[k] k), A.LiesOver e f b → IsGenerator (M.obj z) (t z)) :
    IsGenerator (M.obj (A.obj i)) (t (A.obj i)) := by
  refine isGenerator_of_locally fun x ↦ ?_
  obtain ⟨m, hm, hx⟩ := Ideal.exists_le_maximal
    ((A.base i).hom.left x : PrimeSpectrum (A.B i)).asIdeal (PrimeSpectrum.isPrime _).ne_top
  obtain ⟨b, rfl⟩ := Unicity.exists_algHom_ker_eq (k := k) m
  obtain ⟨z, e, f, hf⟩ := exists_hom_liesOver b
  let p : (π.obj z).left := e.inv.left (⊥ : PrimeSpectrum k)
  obtain ⟨W, hW, hW'⟩ := StackModule.exists_isGenerator_of_hom f hM ht (h z e f b hf) p
  refine ⟨W, Specializes.mem_open ?_ W.isOpen hW, hW'⟩
  have : IsIso (A.base i).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (A.base i).hom))
  refine (A.base i).hom.left.homeomorph.isInducing.specializes_iff.1 ?_
  refine (PrimeSpectrum.le_iff_specializes _ _).1 (hx.trans fun r hr ↦ ?_)
  exact congr(r ∈ PrimeSpectrum.asIdeal $(congr($(hf.left) p))).mpr
    (show b r ∈ (e.hom.left p : PrimeSpectrum k).asIdeal from
      (RingHom.mem_ker.1 hr).symm ▸ zero_mem _)

/-- If a chart is reduced and of finite type, then it is enough to know the ratios of global
sections at the rational points. -/
theorem isGenerator_and_eq_of_points [_root_.IsReduced (A.B i)] {t : ι → ∀ y, Γ(M.obj y, ⊤)}
    (ht : ∀ i, t i ∈ M.sections)
    (h : ∀ (z : Y) (e : π.obj z ≅ (Spec (.of k)).asOver (Spec (.of k)))
      (f : z ⟶ A.obj i) (b : A.B i →ₐ[k] k), A.LiesOver e f b → t i z ≠ 0 ∧
        ∀ j, t j z = (Scheme.ΓSpecIso (.of k)).inv (b (A.ratio i j)) • t i z) :
    IsGenerator (M.obj (A.obj i)) (t i (A.obj i)) ∧
      ∀ j, t j (A.obj i) = A.ratioFunction i j • t i (A.obj i) := by
  have hgen {z : Y} (e : π.obj z ≅ (Spec (.of k)).asOver (Spec (.of k))) (hz : t i z ≠ 0) :
      IsGenerator (M.obj z) (t i z) :=
    isGenerator_of_ne_zero ((Over.forget _).mapIso e)
      (StatementNotions.isInvertible_of_rank_one (hM.isLocallyFree z)) hz
  have hti := isGenerator_of_points hM (ht i) fun z e f b hf ↦ hgen e (h z e f b hf).1
  refine ⟨hti, fun j ↦ ?_⟩
  obtain ⟨c, hc⟩ := (hti ⊤ le_rfl).2 (t j (A.obj i))
  simp only [res_self] at hc
  rw [← hc]
  congr 1
  let ρ : A.B i ≃+* Γ((π.obj (A.obj i)).left, ⊤) := ((Scheme.ΓSpecIso (.of (A.B i))).symm ≪≫
    Scheme.Γ.mapIso ((Over.forget _).mapIso (A.base i)).op).commRingCatIsoToRingEquiv
  obtain ⟨r, rfl⟩ := ρ.surjective c
  refine congrArg ρ (sub_eq_zero.1 (by_contra fun hr ↦ ?_))
  obtain ⟨b, hb⟩ := Unicity.exists_algHom_apply_ne_zero (k := k) hr
  obtain ⟨z, e, f, hf⟩ := exists_hom_liesOver b
  refine hb ((map_sub _ _ _).trans (sub_eq_zero.2 ?_))
  have h₁ := StackModule.eq_smul_of_hom f (ht i) (ht j) hc.symm
  rw [(h z e f b hf).2 j, StackModule.smul_def] at h₁
  have h₂ := (hgen e (h z e f b hf).1 ⊤ le_rfl).1
  simp only [res_self] at h₂
  have hz : (π.obj z).hom = e.hom.left := (Over.w e.hom).symm.trans
    ((congrArg (e.hom.left ≫ ·) (Spec.map_id _)).trans (Category.comp_id _))
  exact ((Scheme.ΓSpecIso (.of k)).symm ≪≫ Scheme.Γ.mapIso
    ((Over.forget _).mapIso e).op).commRingCatIsoToRingEquiv.injective
      ((Scheme.appTop_ΓSpecIso_inv_of_comp_eq hf.left r).symm.trans ((h₂ h₁).symm.trans
        congr(($hz).appTop ((Scheme.ΓSpecIso (.of k)).inv (b (A.ratio i j))))))

end Points

end QuotientCharts

end AlgebraicGeometry
