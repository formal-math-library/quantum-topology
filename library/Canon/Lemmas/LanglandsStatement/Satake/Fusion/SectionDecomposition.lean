import Canon.Lemmas.ClassicalLanglands.IndScheme.ClosedEquality
import Canon.Lemmas.ClassicalLanglands.IndScheme.FiniteTypePoints
import Canon.Lemmas.LanglandsSatake.Torus.StrataApart
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.SectionThrough
import Canon.Lemmas.RingTheory.CoprimeIdempotents

/-!
# Points of the Grassmannian of a torus over different points lie on sections

Over a reduced algebra, a point of the Beilinson–Drinfeld Grassmannian of a torus over `X^J` with
everywhere different coordinates has values on the sections through points of the affine
Grassmannian, on the parts of a finite decomposition of the spectrum.  Different sections have no
common value there.

## Main results

* `LanglandsSatake.exists_idempotents_sectionPoint_eq`
* `LanglandsSatake.eq_of_sectionPoint_eq`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement LanglandsSatake.Torus

namespace LanglandsSatake

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

/-- The values of a section are compatible with maps of algebras. -/
theorem map_sectionPoint {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {J : Type u} [Finite J]
    (s : TrivialisedTorsor.Class G (openInclusion (offGraphs (𝟙 (power X J)))))
    {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (z : algSpecObj R ⟶ power X J) :
    (grassmannian X G J).map φ (sectionPoint s z) =
      sectionPoint s ((algSpec (CommRingCat.of k)).map φ.op ≫ z) :=
  Point.map_map _ _ _

variable [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left]
  {J : Type u} [Finite J]

/-- The value at a map of algebras of a point is on a section through given points if an ideal maps
to zero. -/
theorem exists_ideal_sectionPoint_eq_iff {R : CommAlgCat.{u} k}
    (y : (grassmannian X (torusScheme k M) J).obj R) (a : J → TorusGrassmannianPoints k M) :
    ∃ I : Ideal R, ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S),
      sectionPoint (sectionThrough a) (Point.x ((grassmannian X (torusScheme k M) J).map φ y)) =
        (grassmannian X (torusScheme k M) J).map φ y ↔ ∀ r ∈ I, φ r = 0 := by
  have := ClassicalLanglands.CurveBridge.quasiCompact_of_isSeparated X.hom
  have : IsSeparated (power X J).hom := property_power_hom @IsSeparated ‹_› _
  obtain ⟨I, hI⟩ := (isIndProjectiveOnAlgebras_torus (M := M) (X := X) J).exists_ideal_map_eq_iff
    (sectionPoint (sectionThrough a) (Point.x y)) y
  refine ⟨I, fun S φ => Iff.trans ?_ (hI S φ)⟩
  rw [map_sectionPoint]
  rfl

/-- **Over a reduced algebra of finite type** a point of the Grassmannian with everywhere different
coordinates lies on these sections, on the parts of a finite decomposition of the spectrum. -/
theorem exists_idempotents_of_finiteType {R : CommAlgCat.{u} k} [IsReduced R]
    [Algebra.FiniteType k R] {y : (grassmannian X (torusScheme k M) J).obj R}
    (hy : IsBlockSeparated id (Point.x y)) :
    ∃ (n : ℕ) (e : Fin n → R) (a : Fin n → J → TorusGrassmannianPoints k M),
      CompleteOrthogonalIdempotents e ∧ ∀ l (S : CommAlgCat.{u} k) (φ : R ⟶ S), φ (e l) = 1 →
        sectionPoint (sectionThrough (a l))
          (Point.x ((grassmannian X (torusScheme k M) J).map φ y)) =
            (grassmannian X (torusScheme k M) J).map φ y := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  have hq (q : minimalPrimes R) : ∃ a : J → TorusGrassmannianPoints k M,
      sectionPoint (sectionThrough a) (Point.x ((grassmannian X (torusScheme k M) J).map
        (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k q.1)) y)) =
          (grassmannian X (torusScheme k M) J).map
            (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k q.1)) y := by
    have := q.2.1.1
    have : IsDomain (CommAlgCat.of k (R ⧸ q.1)) := inferInstanceAs (IsDomain (R ⧸ q.1))
    have : Algebra.FiniteType k (CommAlgCat.of k (R ⧸ q.1)) :=
      inferInstanceAs (Algebra.FiniteType k (R ⧸ q.1))
    exact exists_sectionPoint_eq_of_isDomain (hy.comp _)
  choose a ha using hq
  choose I hI using exists_ideal_sectionPoint_eq_iff y
  have := Fintype.ofFinite (Set.range a)
  have hcop : Pairwise (Function.onFun IsCoprime fun c : Set.range a => I c.1) := by
    intro c d hcd
    refine Ideal.isCoprime_iff_sup_eq.2 (by_contra fun h => hcd (Subtype.ext ?_))
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨f, hf⟩ := Unicity.exists_algHom_ker_eq (k := k) m
    have hz {b : J → TorusGrassmannianPoints k M} (hb : I b ≤ m) :=
      (hI b (CommAlgCat.of k k) (CommAlgCat.ofHom f)).2 fun r hr =>
        RingHom.mem_ker.1 (hf.ge (hb hr))
    exact eq_of_sectionPoint_sectionThrough_eq (hy.comp _)
      ((hz (le_sup_left.trans hle)).trans (hz (le_sup_right.trans hle)).symm)
  have hinf : ⨅ c : Set.range a, I c.1 = ⊥ := by
    refine eq_bot_iff.2 fun r hr => ?_
    have : sInf (minimalPrimes R) = (⊥ : Ideal R) := by
      rw [minimalPrimes, Ideal.sInf_minimalPrimes]
      exact nilradical_eq_zero R
    rw [← this]
    refine Ideal.mem_sInf.2 fun {q} hq => Ideal.Quotient.eq_zero_iff_mem.1 ?_
    exact (hI _ _ (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k q))).1 (ha ⟨q, hq⟩) r
      (Ideal.mem_iInf.1 hr ⟨_, ⟨q, hq⟩, rfl⟩)
  obtain ⟨e, he, he'⟩ := CompleteOrthogonalIdempotents.exists_of_isCoprime hcop hinf
  let i := (Fintype.equivFin (Set.range a)).symm
  refine ⟨_, e ∘ i, fun l => (i l).1, (CompleteOrthogonalIdempotents.equiv i).2 he,
    fun l S φ h => (hI _ S φ).2 fun r hr => ?_⟩
  rw [← mul_one (φ r), ← h, ← map_mul]
  exact (congrArg φ (he' (i l) r hr)).trans (map_zero φ.hom)

/-- A point over a reduced algebra with everywhere different coordinates comes from a subalgebra of
finite type. -/
theorem exists_subalgebra_map_eq_of_isBlockSeparated {R : CommAlgCat.{u} k}
    {y : (grassmannian X (torusScheme k M) J).obj R} (hy : IsBlockSeparated id (Point.x y)) :
    ∃ (S : Subalgebra k R) (_ : Algebra.FiniteType k S)
      (y' : (grassmannian X (torusScheme k M) J).obj (CommAlgCat.of k S)),
        (grassmannian X (torusScheme k M) J).map (CommAlgCat.ofHom S.val) y' = y ∧
          IsBlockSeparated id (Point.x y') := by
  have := ClassicalLanglands.CurveBridge.quasiCompact_of_isSeparated X.hom
  have := (smooth_and_connectedSpace_power (X := X) (I := J)).1
  obtain ⟨U, hU⟩ := exists_opens_isBlockSeparated_iff X J
  obtain ⟨S, y', hy', h⟩ := (isIndProjectiveOnAlgebras_torus (M := M) (X := X)
    J).exists_subalgebra_map_eq y ((hU _).1 hy)
  exact ⟨S.1, S.1.fg_iff_finiteType.1 S.2, y', hy', (hU _).2 h⟩

/-- **Over a reduced algebra** a point of the Grassmannian with everywhere different coordinates
lies on the sections through points of the affine Grassmannian, on the parts of a finite
decomposition of the spectrum. -/
theorem exists_idempotents_sectionPoint_eq {R : CommAlgCat.{u} k} [IsReduced R]
    {y : (grassmannian X (torusScheme k M) J).obj R} (hy : IsBlockSeparated id (Point.x y)) :
    ∃ (n : ℕ) (e : Fin n → R) (a : Fin n → J → TorusGrassmannianPoints k M),
      CompleteOrthogonalIdempotents e ∧ ∀ l (S : CommAlgCat.{u} k) (φ : R ⟶ S), φ (e l) = 1 →
        sectionPoint (sectionThrough (a l))
          (Point.x ((grassmannian X (torusScheme k M) J).map φ y)) =
            (grassmannian X (torusScheme k M) J).map φ y := by
  obtain ⟨S, _, y', hy', hx⟩ := exists_subalgebra_map_eq_of_isBlockSeparated hy
  have : IsReduced (CommAlgCat.of k S) := isReduced_of_injective S.val Subtype.val_injective
  have : Algebra.FiniteType k (CommAlgCat.of k S) := ‹_›
  obtain ⟨n, e, a, he, h⟩ := exists_idempotents_of_finiteType (R := CommAlgCat.of k S) hx
  refine ⟨n, S.val ∘ e, a, he.map S.val.toRingHom, fun l T φ hφ => ?_⟩
  have hmap : (grassmannian X (torusScheme k M) J).map (CommAlgCat.ofHom S.val ≫ φ) y' =
      (grassmannian X (torusScheme k M) J).map φ y :=
    (Functor.map_comp_apply _ _ _ _).trans (congrArg _ hy')
  have h' := h l T (CommAlgCat.ofHom S.val ≫ φ) hφ
  rw [hmap] at h'
  exact h'

/-- **Different sections have no common value** at a tuple of different points over a non-zero
algebra. -/
theorem eq_of_sectionPoint_eq {R : CommAlgCat.{u} k} [Nontrivial R]
    {z : algSpecObj R ⟶ power X J} (hz : IsBlockSeparated id z)
    {a b : J → TorusGrassmannianPoints k M}
    (h : sectionPoint (X := X) (sectionThrough a) z = sectionPoint (sectionThrough b) z) :
    a = b := by
  have := ClassicalLanglands.CurveBridge.quasiCompact_of_isSeparated X.hom
  obtain ⟨U, hU⟩ := exists_opens_isBlockSeparated_iff X J
  obtain ⟨y, hy, h⟩ := exists_sectionPoint_eq (fun t => (hU z).1 hz ⟨t, rfl⟩) h
  refine eq_of_sectionPoint_sectionThrough_eq ((hU y).2 ?_) h
  rintro _ ⟨t, rfl⟩
  exact Set.mem_of_eq_of_mem (congrArg y.left (Subsingleton.elim (α := PrimeSpectrum k) t
    (IsLocalRing.closedPoint k))) hy

/-- Over different points a value of a section goes to values of the same section only. -/
theorem eq_of_map_sectionPoint_eq {R S : CommAlgCat.{u} k} [Nontrivial S] (φ : R ⟶ S)
    {z : algSpecObj R ⟶ power X J} {z' : algSpecObj S ⟶ power X J} (hz' : IsBlockSeparated id z')
    {a b : J → TorusGrassmannianPoints k M}
    (h : (grassmannian X (torusScheme k M) J).map φ (sectionPoint (sectionThrough a) z) =
      sectionPoint (sectionThrough b) z') : a = b := by
  rw [map_sectionPoint] at h
  have hz := congrArg Point.x h
  rw [x_sectionPoint, x_sectionPoint] at hz
  exact eq_of_sectionPoint_eq hz' (hz ▸ h)

end LanglandsSatake

end
