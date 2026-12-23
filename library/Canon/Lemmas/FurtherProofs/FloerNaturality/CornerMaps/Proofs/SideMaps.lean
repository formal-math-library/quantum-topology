/-
The classes of the maps of changes of the lower and upper circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.CornerRules
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.MarkedSides
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.NearbyTriangleMaps

/-!
# Changes of circles over all marked surfaces

The triangle maps of a change of the upper or of the lower circles of a multi-diagram, with a top
generator in their corner, are a rule for maps between the complexes of all paths over all marked
surfaces.  So their classes form coherent maps.

## Main definitions

* `FurtherProofs.FloerNaturality.IsReadOn`: maps of chains of generators and of their images on a
  marked surface.
* `FurtherProofs.FloerNaturality.IsUpperRule`, `FurtherProofs.FloerNaturality.IsLowerRule`: the
  triangle maps on the marked surfaces.
* `FurtherProofs.FloerNaturality.IsTopCorner`: what the maps with a top generator at the second
  vertex need.

## Main results

* `FurtherProofs.FloerNaturality.IsTopCorner.isCornerRule`: they are a rule.
* `FurtherProofs.FloerNaturality.IsSideSetting.isCornerRule_upper`,
  `FurtherProofs.FloerNaturality.IsSideSetting.isCornerRule_lower`: the rules.
-/

open CategoryTheory Set Function Filter Topology HeegaardFloer FloerAnalysis
  FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles)
open FloerTheory.TriangleEdges (cornerSum)
open FloerAnalysis.FlavourLevels (IsClassClosed restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Marked

variable {N : ℕ} {M : MultiDiagram N} [Fact (1 ≤ (3 : ℝ≥0∞))] {a b a' b' : Fin N} {hab : a ≠ b}
  {hab' : a' ≠ b'} {m : Fin M.k} {f : Flavour} {S : Set (M.Generator a b)}
  {S' : Set (M.Generator a' b')} {Z : MarkedSurface M.Surface}

/-- The joinings of a pair of families on a marked surface, for the data of the multi-diagram. -/
theorem isLowRegularJoining_marked {Δ : MultiAnalyticData M} {K : ℝ → MarkedPath Z}
    {P P' : MarkedPath Z} {T : ℝ}
    (h : IsLowRegularJoining (markedData (D := M.pair a b hab) Z (Δ.pairData a b hab)) 3
      (markedGenerator (M.pair a b hab) Z '' S) K P P' T) :
    IsLowRegularJoining ((markedMultiData Z Δ).pairData a b hab) 3 (markedPoint M Z a b '' S) K P P'
      T :=
  ⟨h.joins, fun t => (isNearlySymmetricPathFor_markedMultiData Z Δ hab).2 (h.isPath t),
    h.bot, h.top, h.members⟩

/-- The map `φ` between chains of generators is the map `ψ` between chains of their images on the
marked surface `Z`. -/
def IsReadOn (Z : MarkedSurface M.Surface)
    (φ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2))
    (ψ : (markedPoint M Z a b '' S × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint M Z a' b' '' S' × f.levels →₀ ZMod 2)) : Prop :=
  ψ ∘ₗ relabel (ZMod 2) f.levels ((markedPoint M Z a b).image S) =
    relabel (ZMod 2) f.levels ((markedPoint M Z a' b').image S') ∘ₗ φ

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Maps with the same coefficients correspond to each other. -/
theorem isReadOn_levelMap {c : S → S' → ℤ → ZMod 2}
    {c' : markedPoint M Z a b '' S → markedPoint M Z a' b' '' S' → ℤ → ZMod 2}
    (h : ∀ x v n, c' ((markedPoint M Z a b).image S x) ((markedPoint M Z a' b').image S' v) n =
      c x v n) : IsReadOn Z (levelMap c f.levels) (levelMap c' f.levels) :=
  levelMap_comp_lmapDomain _ _ h _

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- With continuation maps before and after, corresponding maps correspond to each other. -/
theorem IsReadOn.comp_comp {φ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)}
    {ψ : (markedPoint M Z a b '' S × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint M Z a' b' '' S' × f.levels →₀ ZMod 2)} (h : IsReadOn Z φ ψ)
    (A C : ℝ → MarkedPath Z) :
    IsReadOn Z (levelMap (markedStrips (D := M.pair a' b' hab') m S' Z C) f.levels ∘ₗ φ ∘ₗ
        levelMap (markedStrips (D := M.pair a b hab) m S Z A) f.levels)
      (joiningMap (D := markedMulti M Z) m f (markedPoint M Z a' b' '' S') C ∘ₗ ψ ∘ₗ
        joiningMap (D := markedMulti M Z) m f (markedPoint M Z a b '' S) A) :=
  comp_comp_eq (comp_comp_eq (isReadOn_levelMap fun _ _ _ => rfl) h)
    (isReadOn_levelMap fun _ _ _ => rfl)

/-- Maps that correspond to homotopic ones are homotopic. -/
theorem IsReadOn.areEquivariantlyHomotopic (hab : a ≠ b) (hab' : a' ≠ b') {P R : MarkedPath Z}
    {φ φ' : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)}
    {ψ ψ' : (markedPoint M Z a b '' S × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint M Z a' b' '' S' × f.levels →₀ ZMod 2)} (h : IsReadOn Z φ ψ)
    (h' : IsReadOn Z φ' ψ') (H : AreHomotopicAt (D := markedMulti M Z) m P R ψ ψ') :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount (D := M.pair a b hab) m S Z P) f.levels)
      (lowerLevel (ZMod 2) S' f.levels)
      (levelDifferential (markedCount (D := M.pair a' b' hab') m S' Z R) f.levels) φ φ' :=
  areEquivariantlyHomotopic_relabel (L := f.levels) ((markedPoint M Z a b).image S)
    ((markedPoint M Z a' b').image S') (a := markedCount (D := M.pair a b hab) m S Z P)
    (b := restrictCoeff (discs (D := markedMulti M Z) m P) (markedPoint M Z a b '' S)
      (markedPoint M Z a b '' S)) (a' := markedCount (D := M.pair a' b' hab') m S' Z R)
    (b' := restrictCoeff (discs (D := markedMulti M Z) m R) (markedPoint M Z a' b' '' S')
      (markedPoint M Z a' b' '' S')) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h h' H

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A top generator is made of torsion generators. -/
theorem mem_torsionGenerators_of_isMarkedTop (hab : a ≠ b) {P : MarkedPath Z}
    {θ : M.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2} (hθ : IsMarkedTop m a b P θ) {y}
    (hy : y ∈ θ.support) : y.1 ∈ torsionGenerators M m a b := by
  obtain ⟨-, N', e, -, h, -⟩ := hθ
  have hy' : (markedPoint M Z a b y.1, y.2) ∈
      (relabel (ZMod 2) (Iic 0) (markedPoint M Z a b) θ).support := by
    rw [Finsupp.mem_support_iff] at hy ⊢
    refine ne_of_eq_of_ne ?_ hy
    exact Finsupp.mapDomain_apply ((markedPoint M Z a b).injective.prodMap injective_id) θ y
  have h' : markedPoint M Z a b y.1 ∈ torsionGenerators (markedMulti M Z) m a b := (h _ hy').1
  rw [← image_markedPoint_torsionGenerators m hab Z] at h'
  exact (markedPoint M Z a b).injective.mem_set_image.1 h'

end Marked

section Families

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {i j l : Fin N}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Three paths as the paths of a triangle. -/
theorem exists_trianglePaths_eq (hij : i ≠ j) (hjl : j ≠ l) (P Q R : D.PathOn) :
    ∃ L : Fin N → Fin N → D.PathOn, L i j = P ∧ L j l = Q ∧ L i l = R :=
  ⟨trianglePaths i l P Q R, trianglePaths_fst _ _ _ hjl, trianglePaths_snd _ _ _ hij,
    trianglePaths_top _ _ _⟩

/-- Any three paths have a regular family over the triangle. -/
theorem exists_isRegularFamily_of_isPath (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {P Q R : D.PathOn}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (hQ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Q)
    (hR : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric R) :
    ∃ L K, L i j = P ∧ L j l = Q ∧ L i l = R ∧ Δ.IsRegularFamily 3 L i j l K := by
  obtain ⟨L, rfl, rfl, rfl⟩ := exists_trianglePaths_eq hij hjl P Q R
  obtain ⟨⟨K₀, hK₀⟩, G, -, hd, hG⟩ := holdsForGenericTriangleFamily_isRegularFamily (p := 3)
    (J := L) hij hjl hil (by norm_num) ENNReal.ofNat_ne_top hP hQ hR 1 le_rfl
  obtain ⟨K, hK, -⟩ := hd.exists_mem_open isOpen_univ ⟨⟨K₀, hK₀⟩, mem_univ _⟩
  exact ⟨L, K.1, rfl, rfl, rfl, hG K hK⟩

/-- Equal paths have the same maps. -/
theorem IsUpperMap.congr {m : Fin D.k} {f : Flavour} {hjl : j ≠ l} {S₁ : Set (D.Generator i j)}
    {S₃ : Set (D.Generator i l)} {P P' R R' : D.PathOn}
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (h : IsUpperMap Δ m f hjl P R φ) (hP : P = P') (hR : R = R') :
    IsUpperMap Δ m f hjl P' R' φ := by
  subst hP hR
  exact h

/-- Equal paths have the same maps. -/
theorem IsLowerMap.congr {m : Fin D.k} {f : Flavour} {hij : i ≠ j} {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator i l)} {Q Q' R R' : D.PathOn}
    {φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (h : IsLowerMap Δ m f hij Q R φ) (hQ : Q = Q') (hR : R = R') :
    IsLowerMap Δ m f hij Q' R' φ := by
  subst hQ hR
  exact h

end Families

variable {N : ℕ} {M : MultiDiagram N} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin M.k} {f : Flavour}
  {T T' : Set (Fin N)} {S : ∀ a b : Fin N, Set (M.Generator a b)} {i j l : Fin N} (hl : l ∈ T')
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

/-- The upper triangle maps on the marked surface `Z` of two families of upper circles. -/
def IsUpperRule (hjl : j ≠ l) (m : Fin M.k) (f : Flavour) (S : ∀ a b : Fin N, Set (M.Generator a b))
    (Z : MarkedSurface M.Surface) (Δ : MultiAnalyticData M) (P R : MarkedPath Z)
    (φ : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)) : Prop :=
  ∃ ψ, IsUpperMap (markedMultiData Z Δ) m f hjl P R ψ ∧ IsReadOn Z φ ψ

/-- The lower triangle maps on the marked surface `Z` of two families of lower circles. -/
def IsLowerRule (hij : i ≠ j) (m : Fin M.k) (f : Flavour) (S : ∀ a b : Fin N, Set (M.Generator a b))
    (Z : MarkedSurface M.Surface) (Δ : MultiAnalyticData M) (Q R : MarkedPath Z)
    (φ : (S j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)) : Prop :=
  ∃ ψ, IsLowerMap (markedMultiData Z Δ) m f hij Q R ψ ∧ IsReadOn Z φ ψ

/-- On all marked surfaces the triangles with a torsion corner of the families `j` and `l`, between
the generators in `S`, have antichains of domains, and this pair has top generators. -/
structure IsTopCorner (M : MultiDiagram N) (m : Fin M.k) (f : Flavour)
    (S : ∀ a b : Fin N, Set (M.Generator a b)) (i : Fin N) {j l : Fin N} (hjl : j ≠ l) : Prop where
  /-- The antichains of domains. -/
  product : ∀ Z, IsProductSetting (markedMulti M Z) m f .minus f (markedPoint M Z i j '' S i j)
    (torsionGenerators (markedMulti M Z) m j l) (markedPoint M Z i l '' S i l)
  /-- The order of domains of the torsion generators. -/
  order : HasDomainOrder (M.pair j l hjl) (torsionGenerators M m j l)
  /-- The top generators. -/
  top : ∀ Z (Δ : MultiAnalyticData M) Q, (markedMultiData Z Δ).IsRegularPath 3 j l hjl Q → ∃ θ,
    IsTopGenerator (range ∘ (markedMulti M Z).curve j) (range ∘ (markedMulti M Z).curve l)
      ((markedMulti M Z).w m) Q θ

section Corner

variable {hjl}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The flavour with negative levels asks most. -/
theorem IsProductSetting.of_minus {S₁ : Set (M.Generator i j)} {S₂ : Set (M.Generator j l)}
    {S₃ : Set (M.Generator i l)} (H : IsProductSetting M m .minus .minus .minus S₁ S₂ S₃)
    (f : Flavour) : IsProductSetting M m f .minus f S₁ S₂ S₃ where
  ne := H.ne
  one := H.one
  fst := ⟨H.fst.closed, H.fst.antichain, fun _ => H.fst.strong (mem_Iio.2 neg_one_lt_zero)⟩
  snd := H.snd
  top := ⟨H.top.closed, H.top.antichain, fun _ => H.top.strong (mem_Iio.2 neg_one_lt_zero)⟩
  triangles := H.triangles
  finite _ := H.finite (mem_Iio.2 neg_one_lt_zero)

/-- The flavour with negative levels asks most. -/
theorem IsTopCorner.of_minus (H : IsTopCorner M m .minus S i hjl) (f : Flavour) :
    IsTopCorner M m f S i hjl :=
  ⟨fun Z => (H.product Z).of_minus f, H.order, H.top⟩

/-- **The triangle maps with a top generator** at the second vertex over one marked surface. -/
theorem IsTopCorner.isLocalRule (H : IsTopCorner M m f S i hjl) :
    IsLocalRule (M := M) hij hil m (IsUpperRule hjl m f S) where
  comp := by
    rintro Z Δ P P' R R' A C U U' φ hA hC ⟨ψ, hψ, e⟩
    exact ⟨_, hψ.comp_comp_joining (H.product Z) (isLowRegularJoining_marked hA)
      (isLowRegularJoining_marked hC), e.comp_comp A C⟩
  homotopic := by
    rintro Z Δ Δ' P R φ φ' hP hR hP' hR' ⟨ψ, hψ, e⟩ ⟨ψ', hψ', e'⟩
    exact e.areEquivariantlyHomotopic hij hil e'
      (hψ.areHomotopicAt_common (H.product Z) (H.top Z Δ) hP hR hP' hR' hψ')

variable (f) in
/-- **The triangle maps with a top generator** at the second vertex are a rule. -/
theorem IsTopCorner.isCornerRule (H : IsTopCorner M m .minus S i hjl) :
    IsCornerRule (M := M) hij hil m (IsUpperRule hjl m f S) where
  toIsLocalRule := (H.of_minus f).isLocalRule hij hil
  persists := by
    rintro Δ c r q hr hq
    have hr' := fun t => (isNearlySymmetricPathFor_markedMultiData (c t) Δ hij).2 (r t).2.1
    have hq' := fun t => (isNearlySymmetricPathFor_markedMultiData (c t) Δ hil).2 (q t).2.1
    obtain ⟨Q, hQ⟩ := exists_regularPath (markedMultiData (c 0) Δ) hjl
    obtain ⟨θ₀, hθ₀⟩ := H.top (c 0) Δ Q hQ
    obtain ⟨θ, rfl⟩ := (bijective_relabel (markedPoint M (c 0) j l)).2 θ₀
    obtain ⟨L, K₀, e₀, rfl, e₂, hK₀⟩ :=
      exists_isRegularFamily_of_isPath hij hjl hil (hr' 0) hQ.path (hq' 0)
    have key := eventually_exists_triangles (p := 3) (by norm_num) ENNReal.ofNat_ne_top hr hq hr'
      hq' hK₀ (H.product (c 0)) H.order (hij := hij) (hil := hil) (e₀ ▸ ⟨hr' 0, (r 0).2.2⟩)
      (isLowPath_of_isRegularPath hQ _) (e₂ ▸ ⟨hq' 0, (q 0).2.2⟩) e₀ e₂
    refine ⟨levelMap (fun (x : S i j) (v : S i l) => cornerSum (fun x y v =>
      triangles (D := markedMulti M (c 0)) m K₀ (markedPoint M (c 0) i j x)
        (markedPoint M (c 0) j l y) (markedPoint M (c 0) i l v)) θ x.1 v.1) f.levels, ?_⟩
    filter_upwards [key] with t ⟨P, hP, htop, hK⟩
    obtain ⟨L', g₀, rfl, g₂⟩ :=
      exists_trianglePaths_eq (D := markedMulti M (c t)) hij hjl (r t).1 P (q t).1
    obtain ⟨K, hK, heq⟩ := hK L' g₀ rfl g₂
    have h := isUpperMap_rightProduct (D := markedMulti M (c t)) (m := m) (f := f) hij hjl hK
      (S₁ := markedPoint M (c t) i j '' S i j) (S₃ := markedPoint M (c t) i l '' S i l)
      (θ := relabel (ZMod 2) _ (markedPoint M (c t) j l) θ) (htop θ hθ₀) hP
    refine ⟨_, h.congr g₀ g₂, isReadOn_levelMap fun x v n => ?_⟩
    refine (Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).trans
      (Finsupp.sum_congr fun y hy => congrArg (_ * ·) ?_)
    exact heq x.1 x.2 y.1 (mem_torsionGenerators_of_isMarkedTop hjl hθ₀ hy) v.1 v.2 _

end Corner

section Local

variable (H : IsSideSetting M m f T T' S)
include H hl

/-- Changes of the upper circles have top generators and antichains. -/
theorem IsSideSetting.isTopCorner (hi : i ∈ T) (hj : j ∈ T') : IsTopCorner M m f S i hjl where
  product Z :=
    have ⟨Δ⟩ := nonempty_multiAnalyticData M
    (H.marked Z).product_upper (markedMultiData Z Δ) hi hj hl hjl
  order := hasDomainOrder_of_hasDomainGuard m hjl (H.upper.hasBlockGuard H.one hjl hj hl ∅)
  top Z _ _ hQ := (H.marked Z).upper.exists_isTopGenerator H.one hjl hj hl hQ

/-- The triangle maps of a change of the upper circles over one marked surface. -/
theorem IsSideSetting.isLocalRule_upper (hi : i ∈ T) (hj : j ∈ T') :
    IsLocalRule (M := M) hij hil m (IsUpperRule hjl m f S) :=
  (H.isTopCorner hl hjl hi hj).isLocalRule hij hil

/-- The triangle maps of a change of the lower circles over one marked surface. -/
theorem IsSideSetting.isLocalRule_lower (hi : i ∈ T) (hj : j ∈ T) :
    IsLocalRule (M := M) hjl hil m (IsLowerRule hij m f S) where
  comp := by
    rintro Z Δ P P' R R' A C U U' φ hA hC ⟨ψ, hψ, e⟩
    exact ⟨_, hψ.comp_comp_joining ((H.marked Z).product_lower (markedMultiData Z Δ) hi hj hl hij)
      (isLowRegularJoining_marked hA) (isLowRegularJoining_marked hC), e.comp_comp A C⟩
  homotopic := by
    rintro Z Δ Δ' P R φ φ' hP hR hP' hR' ⟨ψ, hψ, e⟩ ⟨ψ', hψ', e'⟩
    exact e.areEquivariantlyHomotopic hjl hil e'
      ((H.marked Z).lower_homotopic hi hj hl hP hR hP' hR' hψ hψ')

end Local

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The flavour with negative levels asks most. -/
theorem IsSideSetting.of_minus (H : IsSideSetting M m .minus T T' S) (f : Flavour) :
    IsSideSetting M m f T T' S where
  one := H.one
  ne := H.ne
  lower := H.lower
  upper := H.upper
  closed := H.closed
  guard := H.guard
  strong _ := H.strong (show (-1 : ℤ) < 0 by norm_num)
  mem_lower := H.mem_lower
  mem_upper := H.mem_upper

variable (f) (H : IsSideSetting M m .minus T T' S)
include H hl

/-- **The triangle maps of a change of the upper circles** are a rule. -/
theorem IsSideSetting.isCornerRule_upper (hi : i ∈ T) (hj : j ∈ T') :
    IsCornerRule (M := M) hij hil m (IsUpperRule hjl m f S) :=
  (H.isTopCorner hl hjl hi hj).isCornerRule f hij hil

/-- **The triangle maps of a change of the lower circles** are a rule. -/
theorem IsSideSetting.isCornerRule_lower (hi : i ∈ T) (hj : j ∈ T) :
    IsCornerRule (M := M) hjl hil m (IsLowerRule hij m f S) where
  toIsLocalRule := (H.of_minus f).isLocalRule_lower hl hij hjl hil hi hj
  persists := by
    rintro Δ c r q hr hq
    have hr' := fun t => (isNearlySymmetricPathFor_markedMultiData (c t) Δ hjl).2 (r t).2.1
    have hq' := fun t => (isNearlySymmetricPathFor_markedMultiData (c t) Δ hil).2 (q t).2.1
    obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData (c 0) Δ) hij
    obtain ⟨θ₀, hθ₀⟩ := (H.marked (c 0)).lower.exists_isTopGenerator H.one hij hi hj hP
    obtain ⟨θ, rfl⟩ := (bijective_relabel (markedPoint M (c 0) i j)).2 θ₀
    obtain ⟨L, K₀, rfl, e₁, e₂, hK₀⟩ :=
      exists_isRegularFamily_of_isPath hij hjl hil hP.path (hr' 0) (hq' 0)
    have key := H.eventually_exists_triangles_lower (p := 3) (by norm_num) ENNReal.ofNat_ne_top hr
      hq hr' hq' hK₀ hi hj hl (hij := hij) (hjl := hjl) (hil := hil)
      (isLowPath_of_isRegularPath hP _) (e₁ ▸ ⟨hr' 0, (r 0).2.2⟩) (e₂ ▸ ⟨hq' 0, (q 0).2.2⟩) e₁ e₂
    refine ⟨levelMap (fun (x : S j l) (v : S i l) => cornerSum (fun x y v =>
      triangles (D := markedMulti M (c 0)) m K₀ (markedPoint M (c 0) i j y)
        (markedPoint M (c 0) j l x) (markedPoint M (c 0) i l v)) θ x.1 v.1) f.levels, ?_⟩
    filter_upwards [key] with t ⟨P, hP, htop, hK⟩
    obtain ⟨L', rfl, g₁, g₂⟩ :=
      exists_trianglePaths_eq (D := markedMulti M (c t)) hij hjl P (r t).1 (q t).1
    obtain ⟨K, hK, heq⟩ := hK L' rfl g₁ g₂
    have h := isLowerMap_leftProduct (D := markedMulti M (c t)) (m := m) (f := f) hij hjl hK
      (S₂ := markedPoint M (c t) j l '' S j l) (S₃ := markedPoint M (c t) i l '' S i l)
      (θ := relabel (ZMod 2) _ (markedPoint M (c t) i j) θ) (htop θ hθ₀) hP
    refine ⟨_, h.congr g₁ g₂, isReadOn_levelMap fun x v n => ?_⟩
    refine (Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).trans
      (Finsupp.sum_congr fun y hy => congrArg (_ * ·) ?_)
    exact heq y.1 (mem_torsionGenerators_of_isMarkedTop hij hθ₀ hy) x.1 x.2 v.1 v.2 _

end FurtherProofs.FloerNaturality
