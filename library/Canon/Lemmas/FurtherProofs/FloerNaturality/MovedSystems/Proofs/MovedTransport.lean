/-
The identifications of the complexes of all paths are natural for diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.CornerRules
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.MarkedThrough

/-!
# Transport and diffeomorphisms

A diffeomorphism `X` of the surface carries the diagram, its generators, and the complexes of all
paths over all marked surfaces.  It carries the identifications of these complexes as well: a
symmetric and transitive relation holds for any two paths once it holds for two paths over one
marked surface and for the ends of a continuous curve of paths, and these two cases are read off
from the strips.

## Main results

* `FurtherProofs.FloerNaturality.pathDatum_induction`: the reduction to the two cases.
* `FurtherProofs.FloerNaturality.transport_through`: the identifications are natural.
-/

open CategoryTheory Set Function Filter Topology HeegaardFloer FloerAnalysis
  FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Any two paths are joined** by paths over one marked surface and by continuous paths over
curves of marked surfaces. -/
theorem pathDatum_induction {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {S : Set D.Generator}
    (hk : D.k = 1) (hS : IsClassClosed D S) (hord : HasDomainOrder D S)
    {R : ∀ {X Y : MarkedSurface D.Surface}, PathDatum S X → PathDatum S Y → Prop}
    (hs : ∀ {X Y} {r : PathDatum S X} {q : PathDatum S Y}, R r q → R q r)
    (ht : ∀ {X Y Z} {r : PathDatum S X} {q : PathDatum S Y} {p : PathDatum S Z},
      R r q → R q p → R r p)
    (fibre : ∀ {X} (r q : PathDatum S X), R r q)
    (curve : ∀ {c : ℝ → MarkedSurface D.Surface} {r : ∀ t, PathDatum S (c t)},
      (∀ t₀, IsContinuousDatum (fun t => c (t₀ + t)) fun t => r (t₀ + t)) → R (r 0) (r 1))
    {X Y : MarkedSurface D.Surface} (r : PathDatum S X) (q : PathDatum S Y) : R r q := by
  have m : Fin D.k := ⟨0, by rw [hk]; exact one_pos⟩
  have hcone := isCone_pathFamily m Flavour.minus hk hS hord
  have key : ∀ (Z : MarkedSurface D.Surface) (b b' : ℝ) (r : PathDatum S (Z.cone b))
      (r' : PathDatum S (Z.cone b')), R r r' := fun Z => by
    have hplot : ∀ b₀ : ℝ, ∃ ρ : ∀ b, PathDatum S (Z.cone b), ∀ᶠ b in 𝓝 b₀, ∀ c : ℝ → ℝ,
        ContDiff ℝ ∞ c → c 0 = b → IsContinuousDatum (fun t => Z.cone (c t)) fun t => ρ (c t) :=
      hcone.isPlot Z
    choose ρ hρ using hplot
    let P : ℝ → ℝ → Prop := fun b b' =>
      ∀ (r : PathDatum S (Z.cone b)) (r' : PathDatum S (Z.cone b')), R r r'
    have : Std.Symm P := ⟨fun b b' h r r' => hs (h r' r)⟩
    refine PreconnectedSpace.induction₂ P (fun b₀ => ?_)
      ⟨fun b b' b'' h h' r r'' => ht (h r (ρ b' b')) (h' _ r'')⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hρ b₀)
    filter_upwards [Metric.ball_mem_nhds b₀ hε] with b hb r r'
    have hγ : ∀ t, dist (b₀ + Real.smoothTransition t * (b - b₀)) b₀ < ε := fun t => by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Real.norm_of_nonneg
        (Real.smoothTransition.nonneg t)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans_lt
        (by rwa [← dist_eq_norm])
    have h := curve (c := fun t => Z.cone (b₀ + Real.smoothTransition t * (b - b₀)))
      (r := fun t => ρ b₀ (b₀ + Real.smoothTransition t * (b - b₀))) fun t₀ =>
        hball (hγ t₀) (fun t => b₀ + Real.smoothTransition (t₀ + t) * (b - b₀))
          (contDiff_const.add (((Real.smoothTransition.contDiff (n := ⊤)).comp
            (contDiff_const.add contDiff_id)).mul contDiff_const)) (by simp)
    have h' : ∀ u v, u = b₀ → v = b → R (ρ b₀ u) (ρ b₀ v) → R (ρ b₀ b₀) (ρ b₀ b) := by
      rintro _ _ rfl rfl h
      exact h
    exact ht (fibre r _) (ht (h' _ _ (by simp) (by simp) h) (fibre _ r'))
  have h₀ : ∀ (Z : MarkedSurface D.Surface) (r₀ : PathDatum S (MarkedSurface.refl D.Surface))
      (r : PathDatum S Z), R r₀ r := fun Z => by
    have h := key Z 0 1
    rwa [Z.cone_zero, Z.cone_one] at h
  exact ht (hs (h₀ _ (basePath hk hS hord) r)) (h₀ _ _ q)

variable {D : PointedDiagram} {X : MarkedSurface D.Surface} {S : Set D.Generator}

/-- The generators are carried one after the other. -/
theorem markedGenerator_through (Y : MarkedSurface X.Carrier) (x : D.Generator) :
    markedGenerator (markedDiagram D X) Y (markedGenerator D X x) =
      markedGenerator D (markedThrough X Y) x :=
  Subtype.ext (map_through X Y x.1).symm

variable (S) in
/-- The set of generators is carried to the same set. -/
theorem image_markedGenerator_through (Y : MarkedSurface X.Carrier) :
    markedGenerator (markedDiagram D X) Y '' (markedGenerator D X '' S) =
      markedGenerator D (markedThrough X Y) '' S := by
  rw [image_image]
  exact image_congr fun x _ => markedGenerator_through Y x

variable {Y Y' : MarkedSurface X.Carrier} (m : Fin D.k) (f : Flavour)

/-- The counts are the same. -/
theorem markedCount_through (P : (markedDiagram (markedDiagram D X) Y).target.Path D.d) (x y : S)
    (n : ℤ) : markedCount (D := markedDiagram D X) m (markedGenerator D X '' S) Y P
        ((markedGenerator D X).image S x) ((markedGenerator D X).image S y) n =
      markedCount m S (markedThrough X Y) P x y n := by
  have key : ∀ (Z : MarkedSurface D.Surface) (P : (markedDiagram D Z).target.Path D.d)
      {x x' y y' : (markedDiagram D Z).Generator}, x' = x → y' = y →
      DiscLevels.count (markedDiagram D Z).lower (markedDiagram D Z).upper ((markedDiagram D Z).w m)
          P x' y' n =
        DiscLevels.count (markedDiagram D Z).lower (markedDiagram D Z).upper
          ((markedDiagram D Z).w m) P x y n := by
    rintro Z P x _ y _ rfl rfl
    rfl
  exact key (markedThrough X Y) P (markedGenerator_through Y x.1) (markedGenerator_through Y y.1)

/-- The numbers of strips are the same. -/
theorem markedStrips_through (K : ℝ → (markedDiagram (markedDiagram D X) Y).target.Path D.d)
    (x y : S) (n : ℤ) : markedStrips (D := markedDiagram D X) m (markedGenerator D X '' S) Y K
        ((markedGenerator D X).image S x) ((markedGenerator D X).image S y) n =
      markedStrips m S (markedThrough X Y) K x y n := by
  have key : ∀ (Z : MarkedSurface D.Surface) (K : ℝ → (markedDiagram D Z).target.Path D.d)
      {x x' y y' : (markedDiagram D Z).Generator}, x' = x → y' = y →
      continuationCount (range ∘ (markedDiagram D Z).lower) (range ∘ (markedDiagram D Z).upper)
          ((markedDiagram D Z).w m) (fun s t => K t s) x'.1 y'.1 n =
        continuationCount (range ∘ (markedDiagram D Z).lower) (range ∘ (markedDiagram D Z).upper)
          ((markedDiagram D Z).w m) (fun s t => K t s) x.1 y.1 n := by
    rintro Z K x _ y _ rfl rfl
    rfl
  exact key (markedThrough X Y) K (markedGenerator_through Y x.1) (markedGenerator_through Y y.1)

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- A path over a surface that is marked by a marked surface, as a path of the diagram. -/
def throughDatum (r : PathDatum (D := markedDiagram D X) (markedGenerator D X '' S) Y) :
    PathDatum S (markedThrough X Y) :=
  ⟨pulledData X r.1, r.2.1, (isPath_pulledData_iff X r.1 Y).2 r.2.2.1,
    image_markedGenerator_through S Y ▸ r.2.2.2⟩

/-- The complexes are the same, with the generators carried along. -/
def throughMap (r : PathDatum (D := markedDiagram D X) (markedGenerator D X '' S) Y) :
    lowComplex m f S (markedThrough X Y) (throughDatum r).2.1 ⟶
      lowComplex (D := markedDiagram D X) m f (markedGenerator D X '' S) Y r.2.1 :=
  VariableComplex.homMk (relabel (ZMod 2) f.levels ((markedGenerator D X).image S))
    (isEquivariantChainMap_relabel _ (markedCount_through m r.2.1))

/-- Joinings of paths are the same. -/
theorem isLowRegularJoining_through {A : AnalyticData (markedDiagram D X)}
    {K : ℝ → (markedDiagram (markedDiagram D X) Y).target.Path D.d}
    {P P' : (markedDiagram (markedDiagram D X) Y).target.Path D.d} {T : ℝ}
    (h : IsLowRegularJoining (markedData (D := markedDiagram D X) Y A) 3
      (markedGenerator (markedDiagram D X) Y '' (markedGenerator D X '' S)) K P P' T) :
    IsLowRegularJoining (markedData (markedThrough X Y) (pulledData X A)) 3
      (markedGenerator D (markedThrough X Y) '' S) K P P' T := by
  have key : ∀ {U : Set (markedDiagram D (markedThrough X Y)).Generator},
      markedGenerator (markedDiagram D X) Y '' (markedGenerator D X '' S) = U →
      IsLowRegularJoining (markedData (markedThrough X Y) (pulledData X A)) 3 U K P P' T := by
    rintro _ rfl
    exact ⟨h.joins, fun t => (isPath_pulledData_iff X A Y).2 (h.isPath t), h.bot, h.top, h.members⟩
  exact key (image_markedGenerator_through S Y)

/-- Continuation maps are the same, with the generators carried along. -/
theorem pathIso_through (hk : D.k = 1) (hS : IsDiscSetting D f S)
    (r q : PathDatum (D := markedDiagram D X) (markedGenerator D X '' S) Y) :
    (pathIso m f hk hS (throughDatum r) (throughDatum q)).hom ≫ throughMap m f q =
      throughMap m f r ≫ (pathIso (D := markedDiagram D X) m f hk (isDiscSetting_marked X hS) r
        q).hom := by
  have key : ∀ {A : AnalyticData (markedDiagram D X)}
      {r q : PathDatum (D := markedDiagram D X) (markedGenerator D X '' S) Y},
      (markedData (D := markedDiagram D X) Y A).IsPath r.2.1 →
      (markedData (D := markedDiagram D X) Y A).IsPath q.2.1 →
      (pathIso m f hk hS (throughDatum r) (throughDatum q)).hom ≫ throughMap m f q =
        throughMap m f r ≫ (pathIso (D := markedDiagram D X) m f hk (isDiscSetting_marked X hS) r
          q).hom := by
    intro A r q hr hq
    obtain ⟨K, hK⟩ := LowPath.exists_joining (D := markedDiagram D X) (A := A) ⟨r.2.1, hr, r.2.2.2⟩
      ⟨q.2.1, hq, q.2.2.2⟩
    have e := levelMap_comp_lmapDomain ((markedGenerator D X).image S)
      ((markedGenerator D X).image S) (markedStrips_through m K) f.levels
    rw [pathIso_hom_eq (r := throughDatum r) (r' := throughDatum q)
      (isLowRegularJoining_through hK), pathIso_hom_eq (D := markedDiagram D X) hK]
    refine Eq.trans (VariableComplex.homMk_comp _ _) (Eq.trans ?_
      (VariableComplex.homMk_comp _ _).symm)
    congr 1
    exact e.symm
  obtain ⟨P, hP, h, h', -⟩ := exists_common (D := markedDiagram D X) (markedGenerator D X '' S) Y
    r.1 q.1 q.1
  let p : PathDatum (D := markedDiagram D X) (markedGenerator D X '' S) Y := ⟨r.1, P, h, hP⟩
  rw [← pathIso_trans m f hk hS (throughDatum r) (throughDatum p) (throughDatum q),
    ← pathIso_trans (D := markedDiagram D X) m f hk (isDiscSetting_marked X hS) r p q,
    Iso.trans_hom, Iso.trans_hom, Category.assoc, key (A := q.1) h' q.2.2.1, ← Category.assoc,
    key (A := r.1) r.2.2.1 h, Category.assoc]

/-- Paths that are continuous along a curve of surfaces marked by a marked surface are so as paths
of the diagram. -/
theorem IsContinuousDatum.through {c : ℝ → MarkedSurface X.Carrier}
    {r : ∀ t, PathDatum (D := markedDiagram D X) (markedGenerator D X '' S) (c t)}
    (h : IsContinuousDatum (D := markedDiagram D X) c r) :
    IsContinuousDatum (fun t => markedThrough X (c t)) fun t => throughDatum (r t) := by
  obtain ⟨A, q, rfl, hq⟩ := h
  exact ⟨pulledData X A, fun t => (throughDatum ⟨A, q t⟩).2, rfl, hq.through
    ((nearDiagonal_markedData _ _).symm.trans (nearDiagonal_pulledData X A))⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Morphisms that correspond to each other correspond for the inverse isomorphisms. -/
theorem inv_comp_eq_comp_inv {C : Type*} [Category C] {A B A' B' : C} {e : A ≅ B} {e' : A' ≅ B'}
    {φ : A ⟶ A'} {ψ : B ⟶ B'} (h : e.hom ≫ ψ = φ ≫ e'.hom) : e.inv ≫ φ = ψ ≫ e'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The identification the other way round. -/
theorem transport_symm (hk : D.k = 1) (hS : IsClassClosed D S) (hord : HasDomainOrder D S)
    {X Y : MarkedSurface D.Surface} (r : PathDatum S X) (q : PathDatum S Y) :
    (transport m f hk hS hord r q).symm = transport m f hk hS hord q r := by
  rw [transport, transport, Iso.trans_symm, Iso.symm_symm_eq]

/-- **The identifications of all paths are natural** for diffeomorphisms of the surface. -/
theorem transport_through (hk : D.k = 1) (hS : IsClassClosed D S) (hord : HasDomainOrder D S)
    (r : PathDatum (D := markedDiagram D X) (markedGenerator D X '' S) Y)
    (q : PathDatum (D := markedDiagram D X) (markedGenerator D X '' S) Y') :
    (transport m f hk hS hord (throughDatum r) (throughDatum q)).hom ≫ throughMap m f q =
      throughMap m f r ≫ (transport (D := markedDiagram D X) m f hk
        (isClassClosed_markedGenerator hS) (hasDomainOrder_marked X hord) r q).hom := by
  have hS' := isClassClosed_markedGenerator (X := X) hS
  have hord' := hasDomainOrder_marked X hord
  refine pathDatum_induction (D := markedDiagram D X) hk hS' hord'
    (R := fun r q => (transport m f hk hS hord (throughDatum r) (throughDatum q)).hom ≫
      throughMap m f q = throughMap m f r ≫
        (transport (D := markedDiagram D X) m f hk hS' hord' r q).hom) (fun {Y Y' r q} h => ?_)
    (fun {Y Y' Y'' r q p} h h' => ?_) (fun {Y} r q => ?_) (fun {c r} hr => ?_) r q
  · rw [← transport_symm m f hk hS hord, ← transport_symm (D := markedDiagram D X) m f hk hS' hord']
    exact inv_comp_eq_comp_inv h
  · rw [← transport_trans m f hk hS hord _ (throughDatum q),
      ← transport_trans (D := markedDiagram D X) m f hk hS' hord' _ q, Iso.trans_hom,
      Iso.trans_hom, Category.assoc, h', ← Category.assoc, h, Category.assoc]
  · rw [transport_eq_pathIso, transport_eq_pathIso (D := markedDiagram D X)]
    exact pathIso_through m f hk (hord.isDiscSetting hS) r q
  · obtain ⟨h, e⟩ := transport_eq_homMk_id m f hk hS hord (c := fun t => markedThrough X (c t))
      (r := fun t => throughDatum (r t)) (fun t₀ => (hr t₀).through) 0 1
    obtain ⟨h', e'⟩ := transport_eq_homMk_id (D := markedDiagram D X) m f hk hS' hord' hr 0 1
    exact (congrArg (· ≫ throughMap m f (r 1)) e).trans
      (congrArg (throughMap m f (r 0) ≫ ·) e').symm

end FurtherProofs.FloerNaturality
