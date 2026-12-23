/-
Bend morphisms of one pair of families over the paths of a curve.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendReferences

/-!
# Bend morphisms along curves

Two vertices with the same circles have complexes with the same chains.  When the identification is
the identity of the chains and all short necks over both paths are joined to one path, it carries
the bend morphism of the one vertex to that of the other.  This holds for the regular paths of a
continuous curve, and for one path with two data.

## Main results

* `FurtherProofs.FloerNaturality.vertexIso_comp_of_isBendNear`: bend morphisms near one path.
* `FurtherProofs.FloerNaturality.vertexIso_comp_of_isBendHom_curve`: the paths of a curve.
* `FurtherProofs.FloerNaturality.vertexIso_comp_of_isBendHom_data`: one path with two data.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Two morphisms that factor through one morphism. -/
private theorem comp_eq_of_comp_eq {C : Type*} [Category C] {A B D V : C} {i : A ⟶ B} {r : A ⟶ D}
    {r' : B ⟶ D} {j : D ⟶ V} {g : A ⟶ V} {g' : B ⟶ V} (h : i ≫ r' = r) (hg : g = r ≫ j)
    (hg' : g' = r' ≫ j) : i ≫ g' = g := by
  rw [hg, hg', ← h, Category.assoc]

variable {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour}
  {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hQ : IsSidedClass m S Q)
  (hR : HasReferences m Q a₀ b₀)
  {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'} {hQ' : IsSidedClass (E := N.model hc) m S' Q'}
  {hR' : HasReferences (E := N.model hc) m Q' a₀' b₀'} {u : CircleVertex m f S Q a₀ b₀}
  {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}

/-- **Bend morphisms near one path.**  The identification of two vertices with the same circles
carries the morphism of the one to that of the other when it is the identity of the chains. -/
theorem vertexIso_comp_of_isBendNear {Z : MarkedSurface E.Surface}
    {r : CirclePath S u.isLower u.isUpper u.crosses Z} {hu : u.IsGood N}
    {hw : CircleVertex.IsGood N { u with surface := Z, path := r }}
    {A : AnalyticData (hu.place.model hc)} {X : MarkedSurface (N.model hc).Surface}
    {R : EndomorphismPath 𝓘(ℝ, Fin (N.model hc).d → ℂ)
      (SymmetricProductSpace X.Carrier (N.model hc).d)}
    (hA : (markedData (D := hu.place.model hc) X A).IsPath R) {hk hS hord}
    (h : IsIdentityTransport (D := withCircles u.isLower u.isUpper u.crosses) m f hk hS hord u.path
      r) {g g'} (hg : IsBendNear hB hQ' hR' hu A R v g) (hg' : IsBendNear hB hQ' hR' hw A R v g') :
    (vertexIso hQ hR u { u with surface := Z, path := r }).hom ≫ g' = g := by
  obtain ⟨O, hO, hg⟩ := hg
  obtain ⟨O', hO', hg'⟩ := hg'
  obtain ⟨q, hq, hq'⟩ := exists_lowPath_mem (D := hu.place.model hc) (hu.gens S') hA
    (inter_mem hO hO')
  obtain ⟨h₁, e₁⟩ := hg q hq
  obtain ⟨h₂, e₂⟩ := hg' q hq'
  obtain ⟨h₀, e₀⟩ := h
  have e := ((isEdgeRelation_vertexIso hQ hR).transport u r (hk := hk) (hS := hS) (hord := hord)
    hu.strong).trans e₀
  exact comp_eq_of_comp_eq (C := VariableComplex.{0, 0} (ZMod 2))
    ((congrArg (CategoryStruct.comp · _) e).trans (VariableComplex.homMk_comp h₀ h₂)) e₁ e₂

/-- **The paths of a curve.**  The identifications carry the bend morphisms of the regular paths of
a continuous curve to each other. -/
theorem vertexIso_comp_of_isBendHom_curve
    {A : AnalyticData (withCircles u.isLower u.isUpper u.crosses)} {K : ℝ → MarkedSurface E.Surface}
    {q : ∀ t, LowPath A 3 u.gens (K t)}
    (hq : ∀ t₀, IsContinuousCurve A.nearDiagonal (fun t => K (t₀ + t)) fun t => (q (t₀ + t)).1)
    (hK : ∀ t, N.IsKeptBy (K t)) {s t : ℝ}
    {hu : CircleVertex.IsGood N { u with surface := K s, path := ⟨A, q s⟩ }}
    {hw : CircleVertex.IsGood N { u with surface := K t, path := ⟨A, q t⟩ }} {g g'}
    (hg : IsBendHom hB hQ' hR' hu v g) (hg' : IsBendHom hB hQ' hR' hw v g') :
    (vertexIso hQ hR { u with surface := K s, path := ⟨A, q s⟩ }
      { u with surface := K t, path := ⟨A, q t⟩ }).hom ≫ g' = g := by
  have hs := hQ.isSided hu.strong
  have hS := hs.isStrong (i := 0) (j := 1) (ha := u.isLower) (hb := u.isUpper) (hx := u.crosses)
    (by simp) (by simp)
  obtain ⟨p, hp⟩ := hu.exists_isNeckReference hQ (hc := hc) hq (fun t => (q t).2.1) hK
    fun t => LowPath.isPositivePath (D := withCircles u.isLower u.isUpper u.crosses) hS.1 (q t)
  have h₁ := ((hp s).isBendOver_iff (hK s) (q s).2.1).1 hg
  have h₂ := ((hp t).isBendOver_iff (hu := hw) (hK t) (q t).2.1).1 hg'
  have h₃ := transport_eq_homMk_id (D := withCircles u.isLower u.isUpper u.crosses) m f
      hs.choose_spec.one hS.1 hS.2 (r := fun t => ⟨A, q t⟩) (fun t₀ => ⟨A, _, rfl, hq t₀⟩) s t
  exact vertexIso_comp_of_isBendNear (u := { u with surface := K s, path := ⟨A, q s⟩ }) (Z := K t)
    (r := ⟨A, q t⟩) hQ hR p.isPath (hk := hs.choose_spec.one) (hS := hS.1) (hord := hS.2) h₃ h₁ h₂

/-- The identification of one path for two data is the identity of the chains. -/
theorem isIdentityTransport_of_eq {D : PointedDiagram} {S : Set D.Generator} {m : Fin D.k}
    {f : Flavour} {hk hS hord} {X : MarkedSurface D.Surface} {A A' : AnalyticData D}
    {r : LowPath A 3 S X} {r' : LowPath A' 3 S X} (h : r.1 = r'.1) :
    IsIdentityTransport m f hk hS hord (⟨A, r⟩ : PathDatum S X) ⟨A', r'⟩ := by
  revert h
  obtain ⟨J, hJ, hlow⟩ := r
  obtain ⟨_, hJ', -⟩ := r'
  rintro rfl
  refine ⟨.id, ?_⟩
  rw [transport_eq_pathIso, pathIso_eq m f hk (hord.isDiscSetting hS) _ _ hlow hJ hJ', lowIso_self,
    lowIso_self, Iso.refl_trans, Iso.refl_hom]
  rfl

/-- **One path with two data.** -/
theorem vertexIso_comp_of_isBendHom_data
    {r : CirclePath S u.isLower u.isUpper u.crosses u.surface} (hr : u.path.2.1 = r.2.1)
    {hu : u.IsGood N} {hw : CircleVertex.IsGood N { u with path := r }} {g g'}
    (hg : IsBendHom hB hQ' hR' hu v g) (hg' : IsBendHom hB hQ' hR' hw v g') :
    (vertexIso hQ hR u { u with path := r }).hom ≫ g' = g := by
  have hs := hQ.isSided hu.strong
  have hS := hs.isStrong (i := 0) (j := 1) (ha := u.isLower) (hb := u.isUpper) (hx := u.crosses)
    (by simp) (by simp)
  have hP₀ := isTorusStructure_pulledStructure (φ := .refl 𝓘(ℝ, ℂ) AngleTorus ∞) fun _ _ => rfl
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  obtain ⟨U, hU, C, hne⟩ := exists_isNeckOver (N := hu.place) (hc := hc) hu.isQuiet hw.isQuiet
    hu.isKeptBy u.path.2.2.1 (hr ▸ r.2.2.1) hP₀
  obtain ⟨δ, hδ, hg⟩ := hg U hU C 1 h1 _ hP₀
  obtain ⟨δ', hδ', hg'⟩ := hg' U hU C 1 h1 _ hP₀
  obtain ⟨b, hb, hbm⟩ := exists_between (lt_min (lt_min hδ hδ') (by norm_num : (0 : ℝ) < 1 / 64))
  obtain ⟨hbm, hb'⟩ := lt_min_iff.1 hbm
  obtain ⟨hbδ, hbδ'⟩ := lt_min_iff.1 hbm
  obtain ⟨X, R, hN, B, hB'⟩ := hne b ⟨hb, hb'.le⟩
  obtain ⟨hN, hN'⟩ := hN b ⟨le_rfl, hb'.le⟩
  exact vertexIso_comp_of_isBendNear hQ hR hB' (hk := hs.choose_spec.one) (hS := hS.1)
    (hord := hS.2) (isIdentityTransport_of_eq hr) (hg b ⟨hb, hbδ⟩ X R hN B hB')
      (hg' b ⟨hb, hbδ'⟩ X R (hr ▸ hN') B hB')

end FurtherProofs.FloerNaturality
