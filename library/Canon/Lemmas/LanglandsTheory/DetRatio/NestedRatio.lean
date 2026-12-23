import Canon.Lemmas.LanglandsTheory.DetRatio.GoodOpens
import Canon.Lemmas.LanglandsTheory.DetRatio.KerBaseChange
import Canon.Lemmas.LanglandsTheory.DetRatio.NestedClasses
import Canon.Lemmas.LanglandsTheory.DetRatio.RatioCarries
import Canon.Lemmas.LanglandsTheory.DetRatio.SquareRatioBaseChange

/-!
# Ratios of a line at nested lattices

For a map of disc squares over one base with maps of two sides, and modules read in the classes of
nested lattices with surjections following the sections, maps of exterior powers that are ratios of
corresponding maps of values correspond by wedging with partners in the kernels.

## Main results

* `LanglandsTheory.IsSquareRatio.wedgeRight_eq`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open Module DetCohomology.Inclusion exteriorPower

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}

variable {c c' : DiscSquare H (X ⊗ testScheme R)} {h : DiscSquare.Hom (testHom (𝟙 R)) c c'}
  {E F G : c.Side} {E' F' G' : c'.Side} {M M₁ M₂ M' M₁' M₂' : ℕ}
  {T T₁ T' T₁' : Type u} [AddCommGroup T] [Module R T] [AddCommGroup T₁] [Module R T₁]
  [AddCommGroup T'] [Module R T'] [AddCommGroup T₁'] [Module R T₁']
  {q : ∀ W : (testScheme R).left.affineOpens,
    T →ₛₗ[openParam R W] ClassModule c E F (adjointComodule k H) M W}
  {q' : ∀ W : (testScheme R).left.affineOpens,
    T' →ₛₗ[openParam R W] ClassModule c' E' F' (adjointComodule k H) M' W}
  {π : T →ₗ[R] T'} {gF : DiscSquare.Side.Hom h F F'} {gG : DiscSquare.Side.Hom h G G'}

/-- A map of readings takes the lattice into the lattice. -/
theorem IsReadingMap.mapsLattice (hπ : IsReadingMap gF q q' π) :
    MapsLattice E E' gF (adjointComodule k H) M M' := fun x hx => by
  refine classMk_eq_zero.1 ((hπ 0 x ((map_zero _).trans (classMk_eq_zero.2 hx).symm)).symm.trans ?_)
  rw [map_zero, map_zero]

variable (W : (testScheme R).left.affineOpens)

/-- A map of readings is the map of classes on every open. -/
theorem IsReadingMap.apply_nest (hπ : IsReadingMap gF q q' π) (hq : IsClassReading q)
    (hq' : IsClassReading q') (hF : E.IsLattice F (adjointComodule k H) M M₁) (t : T) :
    q' W (π t) = nestClassMap W hπ.mapsLattice hF (q W t) := by
  obtain ⟨x, hx⟩ := classMk_surjective (q ⟨⊤, isAffineOpen_top _⟩ t)
  rw [← hq'.classRes_apply (W := ⟨⊤, isAffineOpen_top _⟩) le_top (π t), hπ t x hx.symm,
    ← hq.classRes_apply (W := ⟨⊤, isAffineOpen_top _⟩) le_top t, ← hx, classRes_classMk,
    classRes_classMk, nestClassMap_classMk]
  refine congrArg _ ?_
  rw [comparisonHom_res]
  exact res_comparisonHom_le gF.q _ _ _ x

/-- A surjection of readings gives a surjection of classes on every open. -/
theorem IsReadingMap.surjective_nestClassMap (hπ : IsReadingMap gF q q' π) (hq : IsClassReading q)
    (hq' : IsClassReading q') (hs : Function.Surjective π)
    (hF : E.IsLattice F (adjointComodule k H) M M₁)
    (hF' : E'.IsLattice F' (adjointComodule k H) M' M₁') :
    Function.Surjective (nestClassMap W hπ.mapsLattice hF) := by
  refine LinearMap.range_eq_top.1 (top_le_iff.1 ((hq'.isBaseChangeMap hF' W).span_range.ge.trans
    (Submodule.span_le.2 ?_)))
  rintro _ ⟨t', rfl⟩
  obtain ⟨t, rfl⟩ := hs t'
  exact ⟨q W t, (hπ.apply_nest W hq hq' hF t).symm⟩

variable [Module.Finite R T] [Module.Projective R T] [Module.Finite R T'] [Module.Projective R T']
  {n m : ℕ}

/-- Near every point the kernel of the map of classes is free. -/
theorem IsReadingMap.exists_open_kerBasis (hπ : IsReadingMap gF q q' π) (hq : IsClassReading q)
    (hq' : IsClassReading q') (hs : Function.Surjective π)
    (hF : E.IsLattice F (adjointComodule k H) M M₁)
    (hF' : E'.IsLattice F' (adjointComodule k H) M' M₁')
    (hT : ∀ p, rankAtStalk (R := R) T p = n + m) (hT' : ∀ p, rankAtStalk (R := R) T' p = n)
    (x : (testScheme R).left) :
    ∃ V : (testScheme R).left.Opens, x ∈ V ∧ ∀ W : (testScheme R).left.affineOpens, W.1 ≤ V →
      Nonempty (Basis (Fin m) Γ((testScheme R).left, W.1)
        (LinearMap.ker (nestClassMap W hπ.mapsLattice hF))) := by
  obtain ⟨⟨_, _⟩, hK⟩ := kerRank hs hT hT'
  let p : PrimeSpectrum R := x
  obtain ⟨g, hg, hb⟩ := exists_basis_of_isBaseChangeMap (n := m) p (hK p)
  refine ⟨PrimeSpectrum.basicOpen g, hg, fun W hW => ?_⟩
  let v : LinearMap.ker π →ₛₗ[openParam R W] LinearMap.ker (nestClassMap W hπ.mapsLattice hF) :=
    { toFun := fun t => ⟨q W t, by
        rw [LinearMap.mem_ker, ← hπ.apply_nest W hq hq' hF, LinearMap.mem_ker.1 t.2, map_zero]⟩
      map_add' := fun a b => Subtype.ext (map_add (q W) a.1 b.1)
      map_smul' := fun r a => Subtype.ext ((q W).map_smulₛₗ r a.1) }
  exact hb _ v.toAddMonoidHom (isUnit_openParam g hW)
    (isBaseChangeMap_ker hs (hπ.apply_nest W hq hq' hF) (hq.isBaseChangeMap hF W)
      (hq'.isBaseChangeMap hF' W) (v := v) fun _ => rfl)

variable {L : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.affineOpens}

/-- Near every point classes, kernels and bundles have bases and resolutions. -/
theorem exists_open_nestData [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    (hcov : U₀.1 ⊔ U₁.1 = ⊤)
    {hF : E.IsLattice F (adjointComodule k H) M M₁}
    {hG : E.IsLattice G (adjointComodule k H) M M₂}
    {hF' : E'.IsLattice F' (adjointComodule k H) M' M₁'}
    {hG' : E'.IsLattice G' (adjointComodule k H) M' M₂'}
    {q₁ : ∀ W : (testScheme R).left.affineOpens,
      T₁ →ₛₗ[openParam R W] ClassModule c E G (adjointComodule k H) M W}
    {q₁' : ∀ W : (testScheme R).left.affineOpens,
      T₁' →ₛₗ[openParam R W] ClassModule c' E' G' (adjointComodule k H) M' W}
    [Module.Finite R T₁] [Module.Projective R T₁] [Module.Finite R T₁'] [Module.Projective R T₁']
    (hπ : IsReadingMap gF q q' π) (hs : Function.Surjective π)
    (hq : IsClassReading q) (hq₁ : IsClassReading q₁) (hq' : IsClassReading q')
    (hq₁' : IsClassReading q₁')
    (hT : ∀ p, rankAtStalk (R := R) T p = n + m) (hT₁ : ∀ p, rankAtStalk (R := R) T₁ p = n + m)
    (hT' : ∀ p, rankAtStalk (R := R) T' p = n) (hT₁' : ∀ p, rankAtStalk (R := R) T₁' p = n)
    (x : (testScheme R).left) :
    ∃ W : (testScheme R).left.affineOpens, x ∈ W.1 ∧ Nonempty (
      Basis (Fin m) Γ((testScheme R).left, W.1)
          (LinearMap.ker (nestClassMap W hπ.mapsLattice hF)) ×
        Basis (Fin n) Γ((testScheme R).left, W.1)
          (ClassModule c' E' F' (adjointComodule k H) M' W) ×
        Basis (Fin n) Γ((testScheme R).left, W.1)
          (ClassModule c' E' G' (adjointComodule k H) M' W) ×
        Basis (Fin (n + m)) Γ((testScheme R).left, W.1)
          (ClassModule c E F (adjointComodule k H) M W) ×
        Basis (Fin (n + m)) Γ((testScheme R).left, W.1)
          (ClassModule c E G (adjointComodule k H) M W) ×
        _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1) ×
        _root_.DetCohomology.Res (pairDiff (bundle G (adjointComodule k H)) W.1 U₀.1 U₁.1) ×
        _root_.DetCohomology.Res (pairDiff (bundle F' (adjointComodule k H)) W.1 U₀.1 U₁.1)) := by
  obtain ⟨V₀, h₀, b₀⟩ := hπ.exists_open_kerBasis hq hq' hs hF hF' hT hT' x
  obtain ⟨V₁, h₁, b₁⟩ := exists_open_classBasis hF' hq' hT' x
  obtain ⟨V₂, h₂, b₂⟩ := exists_open_classBasis hG' hq₁' hT₁' x
  obtain ⟨V₃, h₃, b₃⟩ := exists_open_classBasis hF hq hT x
  obtain ⟨V₄, h₄, b₄⟩ := exists_open_classBasis hG hq₁ hT₁ x
  obtain ⟨V₅, h₅, b₅⟩ := exists_open_pairRes hcov F x
  obtain ⟨V₆, h₆, b₆⟩ := exists_open_pairRes hcov G x
  obtain ⟨V₇, h₇, b₇⟩ := exists_open_pairRes hcov F' x
  obtain ⟨W, hxW, hW⟩ := exists_affine_le
    (W := V₀ ⊓ V₁ ⊓ V₂ ⊓ V₃ ⊓ V₄ ⊓ V₅ ⊓ V₆ ⊓ V₇) (x := x)
    ⟨⟨⟨⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩
  simp only [le_inf_iff] at hW
  obtain ⟨⟨⟨⟨⟨⟨⟨w₀, w₁⟩, w₂⟩, w₃⟩, w₄⟩, w₅⟩, w₆⟩, w₇⟩ := hW
  obtain ⟨ξ⟩ := b₀ W w₀
  obtain ⟨β⟩ := b₁ W w₁
  obtain ⟨β'⟩ := b₂ W w₂
  obtain ⟨γ⟩ := b₃ W w₃
  obtain ⟨γ'⟩ := b₄ W w₄
  obtain ⟨b⟩ := b₅ W w₅
  obtain ⟨b'⟩ := b₆ W w₆
  obtain ⟨b''⟩ := b₇ W w₇
  exact ⟨W, hxW, ⟨(ξ, β, β', γ, γ', b, b', b'')⟩⟩

variable (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval L U₀ U₁)
  {hF : E.IsLattice F (adjointComodule k H) M M₁} {hG : E.IsLattice G (adjointComodule k H) M M₂}
  {hF' : E'.IsLattice F' (adjointComodule k H) M' M₁'}
  {hG' : E'.IsLattice G' (adjointComodule k H) M' M₂'}
  {q₁ : ∀ W : (testScheme R).left.affineOpens,
    T₁ →ₛₗ[openParam R W] ClassModule c E G (adjointComodule k H) M W}
  {q₁' : ∀ W : (testScheme R).left.affineOpens,
    T₁' →ₛₗ[openParam R W] ClassModule c' E' G' (adjointComodule k H) M' W}
  {π₁ : T₁ →ₗ[R] T₁'} {a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)}
  {a' : L.module (sideObj F') →ₗ[R] L.module (sideObj G')}

section Pointwise

variable [IsSeparated X.hom]

/-- The bundle resolved on two charts at the image of a resolution. -/
abbrev sideRes (g : DiscSquare.Side.Hom h F F')
    [Module.Projective Γ((testScheme R).left, W.1)
      Γ(bundle F (adjointComodule k H), box X.hom (testScheme R) (U₀.1 ⊓ U₁.1) W.1)]
    (b : _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1)) :
    _root_.DetCohomology.Res (pairDiff (bundle F' (adjointComodule k H)) W.1 U₀.1 U₁.1) :=
  ⟨_, _root_.DetCohomology.Approx.isQuis_mapAlong
    ((isBaseChangeMap_boxHom g (adjointComodule k H) (le_preimage_testHom_id W.1) U₀).prodMap
      (isBaseChangeMap_boxHom g (adjointComodule k H) (le_preimage_testHom_id W.1) U₁))
    (isBaseChangeMap_boxHom g (adjointComodule k H) (le_preimage_testHom_id W.1) (infOpen U₀ U₁))
    (pairDiff_boxHom g (adjointComodule k H) (le_preimage_testHom_id W.1) U₀ U₁) b.2⟩

/-- The values at images of resolutions along a map of sides over one base are the values. -/
theorem DetEval.eval_sideMap (ev : DetEval L U₀ U₁) (g : DiscSquare.Side.Hom h F F')
    (b : _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1))
    [Module.Projective Γ((testScheme R).left, W.1)
      Γ(bundle F (adjointComodule k H), box X.hom (testScheme R) (U₀.1 ⊓ U₁.1) W.1)]
    (x : L.module (sideObj F)) :
    (ev.eval (sidePoint F') W (L.map (sideMap g) x)).1 (sideRes W g b) =
      (ev.eval (sidePoint F) W x).1 b := by
  exact (ev.eval_map (sideMap g) W W (le_preimage_testHom_id W.1) _ _ _ b x).trans
    (appLE_testHom_id_apply W _)

/-- The ratios at the images of resolutions are carried into those at the resolutions. -/
theorem exists_kerEquiv_ratioMap (hback : ReflectsPartners gF gG)
    (hmF : MapsLattice E E' gF (adjointComodule k H) M M')
    (hmG : MapsLattice E E' gG (adjointComodule k H) M M')
    (hF : E.IsLattice F (adjointComodule k H) M M₁) (hG : E.IsLattice G (adjointComodule k H) M M₂)
    (hF' : E'.IsLattice F' (adjointComodule k H) M' M₁')
    (hG' : E'.IsLattice G' (adjointComodule k H) M' M₂')
    (hsF : Function.Surjective (nestClassMap W hmF hF))
    (hsG : Function.Surjective (nestClassMap W hmG hG))
    [Module.Projective Γ((testScheme R).left, W.1)
      Γ(bundle F (adjointComodule k H), box X.hom (testScheme R) (U₀.1 ⊓ U₁.1) W.1)]
    [Module.Projective Γ((testScheme R).left, W.1)
      Γ(bundle G (adjointComodule k H), box X.hom (testScheme R) (U₀.1 ⊓ U₁.1) W.1)]
    (ξ : Basis (Fin m) Γ((testScheme R).left, W.1) (LinearMap.ker (nestClassMap W hmF hF)))
    (r : _root_.DetCohomology.Res (latticeDiff c E (adjointComodule k H) M W U₀ U₁))
    (r' : _root_.DetCohomology.Res (latticeDiff c' E' (adjointComodule k H) M' W U₀ U₁))
    (β : Basis (Fin n) Γ((testScheme R).left, W.1)
      (ClassModule c' E' F' (adjointComodule k H) M' W))
    (β' : Basis (Fin n) Γ((testScheme R).left, W.1)
      (ClassModule c' E' G' (adjointComodule k H) M' W))
    (γ : Basis (Fin (n + m)) Γ((testScheme R).left, W.1)
      (ClassModule c E F (adjointComodule k H) M W))
    (γ' : Basis (Fin (n + m)) Γ((testScheme R).left, W.1)
      (ClassModule c E G (adjointComodule k H) M W))
    (b : _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1))
    (b' : _root_.DetCohomology.Res (pairDiff (bundle G (adjointComodule k H)) W.1 U₀.1 U₁.1)) :
    ∃ ε : LinearMap.ker (nestClassMap W hmF hF) ≃ₗ[Γ((testScheme R).left, W.1)]
        LinearMap.ker (nestClassMap W hmG hG),
      (∀ (s : Γ(F.Q.associatedBundle (adjointComodule k H), (discBase c W).1))
        (t : Γ(G.Q.associatedBundle (adjointComodule k H), (discBase c W).1))
        (z : LinearMap.ker (nestClassMap W hmF hF)),
        (s, t) ∈ partners F.d G.d (adjointComodule k H) (discBase c W).1 →
          (z : ClassModule c E F (adjointComodule k H) M W) =
            classMk c E F (adjointComodule k H) M W s →
          (ε z : ClassModule c E G (adjointComodule k H) M W) =
            classMk c E G (adjointComodule k H) M W t) ∧
      CarriesWedge (nestClassMap W hmF hF) (nestClassMap W hmG hG) ε
        (ratioMap (latticeClasses hcov hF') (latticeClasses hcov hG') r' (sideRes W gF b)
          (sideRes W gG b') β β')
        (ratioMap (latticeClasses hcov hF) (latticeClasses hcov hG) r b b' γ γ') := by
  obtain ⟨ε, hε, hr⟩ := exists_kerEquiv_nested (W := W) hcov hmF hmG
    (fun U s t => hback W W (le_preimage_testHom_id W.1)
      (by rw [PuncturedDiscData.testHom_id]; exact le_rfl) U s t) hF hG hF' hG' hsF hsG
  refine ⟨ε, hε, ?_⟩
  rw [← ratioMap_transportClasses (pairDiff_chartEquiv gF (adjointComodule k H) W)
    (pairDiff_chartEquiv gG (adjointComodule k H) W) (appLE_testHom_id_apply W)
    (latticeClasses hcov hF) (latticeClasses hcov hG) r b b' γ γ'
    ((isBaseChangeMap_boxHom gF (adjointComodule k H) (le_preimage_testHom_id W.1) U₀).prodMap
      (isBaseChangeMap_boxHom gF (adjointComodule k H) (le_preimage_testHom_id W.1) U₁))
    (isBaseChangeMap_boxHom gF (adjointComodule k H) (le_preimage_testHom_id W.1) (infOpen U₀ U₁))
    (pairDiff_boxHom gF (adjointComodule k H) (le_preimage_testHom_id W.1) U₀ U₁)
    ((isBaseChangeMap_boxHom gG (adjointComodule k H) (le_preimage_testHom_id W.1) U₀).prodMap
      (isBaseChangeMap_boxHom gG (adjointComodule k H) (le_preimage_testHom_id W.1) U₁))
    (isBaseChangeMap_boxHom gG (adjointComodule k H) (le_preimage_testHom_id W.1) (infOpen U₀ U₁))
    (pairDiff_boxHom gG (adjointComodule k H) (le_preimage_testHom_id W.1) U₀ U₁)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
  exact hr ξ r' r _ _ β β' γ γ'

omit [Module.Finite R T] [Module.Projective R T] [Module.Finite R T'] [Module.Projective R T'] in
/-- The ratio in the second square, read at the values in the first. -/
theorem IsSquareRatio.smul_sideRes (ha : L.Carries (sideMap gF) (sideMap gG) a a')
    {φ' : ⋀[R]^n T' →ₗ[R] ⋀[R]^n T₁'}
    (hφ' : IsSquareRatio hcov ev hF' hG' q' q₁' n a' φ')
    [Module.Projective Γ((testScheme R).left, W.1)
      Γ(bundle F (adjointComodule k H), box X.hom (testScheme R) (U₀.1 ⊓ U₁.1) W.1)]
    [Module.Projective Γ((testScheme R).left, W.1)
      Γ(bundle G (adjointComodule k H), box X.hom (testScheme R) (U₀.1 ⊓ U₁.1) W.1)]
    (β : Basis (Fin n) Γ((testScheme R).left, W.1)
      (ClassModule c' E' F' (adjointComodule k H) M' W))
    (β' : Basis (Fin n) Γ((testScheme R).left, W.1)
      (ClassModule c' E' G' (adjointComodule k H) M' W))
    (r' : _root_.DetCohomology.Res (latticeDiff c' E' (adjointComodule k H) M' W U₀ U₁))
    (b : _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1))
    (b' : _root_.DetCohomology.Res (pairDiff (bundle G (adjointComodule k H)) W.1 U₀.1 U₁.1))
    (z : L.module (sideObj F)) (v : ⋀[R]^n T') :
    (ev.eval (sidePoint F) W z).1 b • semilinearMap (openParam R W) n (q₁' W) (φ' v) =
      (ev.eval (sidePoint G) W (a z)).1 b' •
        ratioMap (latticeClasses hcov hF') (latticeClasses hcov hG') r' (sideRes W gF b)
          (sideRes W gG b') β β' (semilinearMap (openParam R W) n (q' W) v) := by
  have e := hφ' W β β' r' (sideRes W gF b) (sideRes W gG b') (L.map (sideMap gF) z) v
  exact (congrArg (· • _) (ev.eval_sideMap W gF b z).symm).trans (e.trans (congrArg (· • _)
    ((congrArg (fun v => (ev.eval (sidePoint G') W v).1 (sideRes W gG b')) (ha z)).trans
      (ev.eval_sideMap W gG b' (a z)))))

omit [Module.Finite R T] [Module.Projective R T] [Module.Finite R T'] [Module.Projective R T'] in
/-- On an open with bases and resolutions the images of the two products agree. -/
theorem IsSquareRatio.semilinearMap_wedgeRight_eq (hback : ReflectsPartners gF gG)
    (hq : IsClassReading q) (hq₁ : IsClassReading q₁) (hq' : IsClassReading q')
    (hq₁' : IsClassReading q₁') (hs : Function.Surjective π) (hs₁ : Function.Surjective π₁)
    (hπ : IsReadingMap gF q q' π) (hπ₁ : IsReadingMap gG q₁ q₁' π₁)
    (ha : L.Carries (sideMap gF) (sideMap gG) a a')
    {φ : ⋀[R]^(n + m) T →ₗ[R] ⋀[R]^(n + m) T₁} {φ' : ⋀[R]^n T' →ₗ[R] ⋀[R]^n T₁'}
    (hφ : IsSquareRatio hcov ev hF hG q q₁ (n + m) a φ)
    (hφ' : IsSquareRatio hcov ev hF' hG' q' q₁' n a' φ')
    (ξ : Basis (Fin m) Γ((testScheme R).left, W.1)
      (LinearMap.ker (nestClassMap W hπ.mapsLattice hF)))
    (β : Basis (Fin n) Γ((testScheme R).left, W.1)
      (ClassModule c' E' F' (adjointComodule k H) M' W))
    (β' : Basis (Fin n) Γ((testScheme R).left, W.1)
      (ClassModule c' E' G' (adjointComodule k H) M' W))
    (γ : Basis (Fin (n + m)) Γ((testScheme R).left, W.1)
      (ClassModule c E F (adjointComodule k H) M W))
    (γ' : Basis (Fin (n + m)) Γ((testScheme R).left, W.1)
      (ClassModule c E G (adjointComodule k H) M W))
    (b : _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1))
    (b' : _root_.DetCohomology.Res (pairDiff (bundle G (adjointComodule k H)) W.1 U₀.1 U₁.1))
    (b'' : _root_.DetCohomology.Res (pairDiff (bundle F' (adjointComodule k H)) W.1 U₀.1 U₁.1))
    (w : Fin m → T × T₁) (hw₀ : ∀ i, π (w i).1 = 0)
    (hw : ∀ i, ∃ u v, (u, v) ∈ partners F.d G.d (adjointComodule k H) (discBase c W).1 ∧
      q W (w i).1 = classMk c E F (adjointComodule k H) M W u ∧
      q₁ W (w i).2 = classMk c E G (adjointComodule k H) M W v)
    (x : ⋀[R]^n T) (y : ⋀[R]^n T₁)
    (hxy : φ' (exteriorPower.map n π x) = exteriorPower.map n π₁ y) :
    semilinearMap (openParam R W) (n + m) (q₁ W) (φ (wedgeRight n (fun i => (w i).1) x)) =
      semilinearMap (openParam R W) (n + m) (q₁ W) (wedgeRight n (fun i => (w i).2) y) := by
  obtain ⟨r⟩ := exists_res_of_classes (latticeClasses hcov hF) b γ
  obtain ⟨r'⟩ := exists_res_of_classes (latticeClasses hcov hF') b'' β
  have : Module.Projective Γ((testScheme R).left, W.1)
      Γ(bundle F (adjointComodule k H), box X.hom (testScheme R) (U₀.1 ⊓ U₁.1) W.1) :=
    projective_pointBundle_box (sidePoint F) (infOpen U₀ U₁) W
  have : Module.Projective Γ((testScheme R).left, W.1)
      Γ(bundle G (adjointComodule k H), box X.hom (testScheme R) (U₀.1 ⊓ U₁.1) W.1) :=
    projective_pointBundle_box (sidePoint G) (infOpen U₀ U₁) W
  refine (exists_kerEquiv_ratioMap W hcov hback hπ.mapsLattice hπ₁.mapsLattice hF hG hF' hG'
    (hπ.surjective_nestClassMap W hq hq' hs hF hF')
    (hπ₁.surjective_nestClassMap W hq₁ hq₁' hs₁ hG hG') ξ r r' β β' γ γ' b b').elim
    fun ε hεc => ?_
  let u : Fin m → LinearMap.ker (nestClassMap W hπ.mapsLattice hF) := fun j =>
    ⟨q W (w j).1, by
      rw [LinearMap.mem_ker, ← hπ.apply_nest W hq hq' hF, hw₀ j, map_zero]⟩
  have hεu : ∀ j, q₁ W (w j).2 = (ε (u j)).1 := fun j => by
    obtain ⟨s, t, hp, hs, ht⟩ := hw j
    exact ht.trans (hεc.1 s t (u j) hp hs).symm
  refine sub_eq_zero.1 (eq_zero_of_forall_eval_smul ev b fun z => ?_)
  exact smul_semilinearMap_eq_of_carriesWedge (hπ.apply_nest W hq hq' hF)
    (hπ₁.apply_nest W hq₁ hq₁' hG) (hπ₁.surjective_nestClassMap W hq₁ hq₁' hs₁ hG hG') γ' β'
    hεc.2 (hφ'.smul_sideRes W hcov ev ha β β' r' b b' z) (hφ W γ γ' r b b' z) hxy (u := u)
    (fun _ => rfl) hεu

end Pointwise

variable [Module.Finite R T₁] [Module.Projective R T₁] [Module.Finite R T₁']
  [Module.Projective R T₁']

/-- **Ratios at nested lattices correspond by wedging with partners in the kernels.** -/
theorem IsSquareRatio.wedgeRight_eq [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    (hback : ReflectsPartners gF gG)
    (hq : IsClassReading q) (hq₁ : IsClassReading q₁) (hq' : IsClassReading q')
    (hq₁' : IsClassReading q₁')
    (hT : ∀ p, rankAtStalk (R := R) T p = n + m) (hT₁ : ∀ p, rankAtStalk (R := R) T₁ p = n + m)
    (hT' : ∀ p, rankAtStalk (R := R) T' p = n) (hT₁' : ∀ p, rankAtStalk (R := R) T₁' p = n)
    (hs : Function.Surjective π) (hs₁ : Function.Surjective π₁)
    (hπ : IsReadingMap gF q q' π) (hπ₁ : IsReadingMap gG q₁ q₁' π₁)
    (ha : L.Carries (sideMap gF) (sideMap gG) a a')
    {φ : ⋀[R]^(n + m) T →ₗ[R] ⋀[R]^(n + m) T₁} {φ' : ⋀[R]^n T' →ₗ[R] ⋀[R]^n T₁'}
    (hφ : IsSquareRatio hcov ev hF hG q q₁ (n + m) a φ)
    (hφ' : IsSquareRatio hcov ev hF' hG' q' q₁' n a' φ')
    (w : Fin m → T × T₁) (hw₀ : ∀ i, π (w i).1 = 0)
    (hw : ∀ i, ∃ u v, (u, v) ∈ partners F.d G.d (adjointComodule k H)
        (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩).1 ∧
      q ⟨⊤, isAffineOpen_top _⟩ (w i).1 = classMk c E F (adjointComodule k H) M _ u ∧
      q₁ ⟨⊤, isAffineOpen_top _⟩ (w i).2 = classMk c E G (adjointComodule k H) M _ v)
    (x : ⋀[R]^n T) (y : ⋀[R]^n T₁)
    (hxy : φ' (exteriorPower.map n π x) = exteriorPower.map n π₁ y) :
    φ (wedgeRight n (fun i => (w i).1) x) = wedgeRight n (fun i => (w i).2) y := by
  choose Wi hxW hdata using exists_open_nestData (hF := hF) (hG := hG) (hF' := hF') (hG' := hG')
    hcov hπ hs hq hq₁ hq' hq₁' hT hT₁ hT' hT₁'
  refine eq_of_forall_semilinearMap_eq hT₁ (fun p => q₁ (Wi p))
    (fun p => hq₁.isBaseChangeMap hG (Wi p))
    (fun _ hr => eq_zero_of_openParam_eq_zero Wi (fun p => ⟨p, hxW p⟩) hr) fun p => ?_
  obtain ⟨ξ, β, β', γ, γ', b, b', b''⟩ := hdata p
  refine IsSquareRatio.semilinearMap_wedgeRight_eq (Wi p) hcov ev hback hq hq₁ hq' hq₁' hs hs₁ hπ
    hπ₁ ha hφ hφ' ξ β β' γ γ' b b' b'' w hw₀ (fun i => ?_) x y hxy
  obtain ⟨s, t, hp, hu, hv⟩ := hw i
  refine ⟨_, _, partners_res (adjointComodule k H)
    (discBase_mono (c := c) (W := ⟨⊤, isAffineOpen_top _⟩) (W' := Wi p) le_top) hp, ?_, ?_⟩
  · rw [← hq.classRes_apply (W := ⟨⊤, isAffineOpen_top _⟩) le_top, hu, classRes_classMk]
  · rw [← hq₁.classRes_apply (W := ⟨⊤, isAffineOpen_top _⟩) le_top, hv, classRes_classMk]

end LanglandsTheory

end
