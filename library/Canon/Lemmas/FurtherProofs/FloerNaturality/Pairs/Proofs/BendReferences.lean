/-
Bend morphisms are read near one path, and do not change along curves.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.PositiveCurves.Proofs.JoinedTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckReferences
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.GuardedBounds

/-!
# Bend morphisms and references for short necks

All short necks over a path are joined to one path over the stabilised diagram.  The identifications
between joined paths are the identity of the chains, so a morphism is the bend morphism as soon as
it is the map `x ↦ x × {c}` near that one path.

## Main results

* `FurtherProofs.FloerNaturality.IsBendNear.of_isJoined`: joined paths.
* `FurtherProofs.FloerNaturality.IsNeckReference.isBendOver_iff`: bend morphisms, read near one
  path.
* `FurtherProofs.FloerNaturality.isBendOver_iff_of_curve`: the paths of a curve.
* `FurtherProofs.FloerNaturality.IsBendHom.eventually_translated`: translations of the disc.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Two composites of morphisms with one morphism between their middle objects. -/
theorem comp_eq_comp_of_comp_eq {C : Type*} [Category C] {A B B' D : C} {r : A ⟶ B} {r' : A ⟶ B'}
    {i : B ⟶ B'} {j : B ⟶ D} {j' : B' ⟶ D} (h : r ≫ i = r') (h' : i ≫ j' = j) :
    r ≫ j = r' ≫ j' := by
  rw [← h, ← h', Category.assoc]

variable {E : PointedDiagram}

/-- Strong settings of two families have bounds for the domains of low index. -/
theorem IsSided.exists_hasLowDomainBound {m : Fin E.k} {S : TupleSystem E} {a b : CircleFamily E}
    (h : IsSided m .minus S ![a, b] {0} {1}) {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
    {hx : CurveFamily.Crosses a b} :
    ∃ n, HasLowDomainBound (withCircles ha hb hx) {x | x.1 ∈ S a b} n := by
  obtain ⟨H, h⟩ := h
  exact NeckTriangles.exists_hasLowDomainBound (E := withCircles ha hb hx) h.one
    (NeckTriangles.hasShiftedDomainOrder (D := H.multi) (i := 0) (j := 1) h.one (by decide)
      (h.strong (show (-1 : ℤ) < 0 by norm_num) 0 (by simp) 1 (by simp)))

variable {M N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour}
  {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hQ : IsSidedClass m S Q)
  {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'} {hQ' : IsSidedClass (E := N.model hc) m S' Q'}
  {hR' : HasReferences (E := N.model hc) m Q' a₀' b₀'} {u : CircleVertex m f S Q a₀ b₀}
  {hu : u.IsGood N} {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
  {g g' : u.complex ⟶ v.complex}

/-- The generators of a vertex. -/
abbrev CircleVertex.gens (u : CircleVertex m f S Q a₀ b₀) :
    Set (withCircles u.isLower u.isUpper u.crosses).Generator := {x | x.1 ∈ S u.lower u.upper}

variable (hB hu) in
include hB in
/-- The generators over those of the vertex. -/
theorem CircleVertex.IsGood.generators_eq : hu.place.generators hc u.gens = hu.gens S' :=
  Subset.antisymm (image_subset_iff.2 fun x hx => (hu.equiv hB ⟨x, hx⟩).2) fun y hy =>
    ⟨_, ((hu.equiv hB).symm ⟨y, hy⟩).2,
      congrArg Subtype.val ((hu.equiv hB).apply_symm_apply ⟨y, hy⟩)⟩

section Near

variable {X Y : MarkedSurface (N.model hc).Surface}

/-- Two paths with the identity of the chains as identification have the same morphisms. -/
theorem IsIdentityTransport.exists_eq_comp_vertexIso
    {r : PathDatum (D := hu.place.model hc) (hu.gens S') X}
    {r' : PathDatum (D := hu.place.model hc) (hu.gens S') Y} {hk hS hord}
    (h : IsIdentityTransport (D := hu.place.model hc) m f hk hS hord r r')
    (hg : ∃ h, g = VariableComplex.homMk (C := u.complex) (C' := (hu.bend hB r).complex)
      (relabel (ZMod 2) f.levels (hu.equiv hB)) h ≫ (vertexIso hQ' hR' (hu.bend hB r) v).hom) :
    ∃ h, g = VariableComplex.homMk (C := u.complex) (C' := (hu.bend hB r').complex)
      (relabel (ZMod 2) f.levels (hu.equiv hB)) h ≫ (vertexIso hQ' hR' (hu.bend hB r') v).hom := by
  obtain ⟨h₁, e⟩ := hg
  obtain ⟨h₂, e'⟩ := h
  have e₁ := (isEdgeRelation_vertexIso hQ' hR').transport (hu.bend hB r) r' (hk := hk) (hS := hS)
    (hord := hord) (hB.pair hu.lower hu.upper hu.strong)
  have e₂ := (congrArg Iso.hom
    (vertexIso_trans hQ' hR' (hu.bend hB r) (hu.bend hB r') v)).symm
  refine ⟨h₂.comp h₁, e.trans ?_⟩
  exact comp_eq_comp_of_comp_eq (C := VariableComplex.{0, 0} (ZMod 2))
    ((congrArg _ (e₁.trans e')).trans (VariableComplex.homMk_comp h₁ h₂)) e₂.symm

variable {A A' : AnalyticData (hu.place.model hc)}
  {R : EndomorphismPath 𝓘(ℝ, Fin (N.model hc).d → ℂ)
    (SymmetricProductSpace X.Carrier (N.model hc).d)}
  {R' : EndomorphismPath 𝓘(ℝ, Fin (N.model hc).d → ℂ)
    (SymmetricProductSpace Y.Carrier (N.model hc).d)}
  (hA : (markedData (D := hu.place.model hc) X A).IsPath R)
include hA

/-- There is only one such morphism. -/
theorem IsBendNear.eq (h : IsBendNear hB hQ' hR' hu A R v g)
    (h' : IsBendNear hB hQ' hR' hu A R v g') : g = g' := by
  obtain ⟨O, hO, h⟩ := h
  obtain ⟨O', hO', h'⟩ := h'
  obtain ⟨q, hq, hq'⟩ := exists_lowPath_mem (D := hu.place.model hc) (hu.gens S') hA
    (inter_mem hO hO')
  obtain ⟨_, h⟩ := h q hq
  obtain ⟨_, h'⟩ := h' q hq'
  exact h.trans h'.symm

/-- Paths with the identity of the chains as identification of the regular paths near them. -/
theorem IsBendNear.of_isIdentityNear {hk hS hord}
    (h : IsIdentityNear (D := hu.place.model hc) (S := hu.gens S') m f hk hS hord A A' R R')
    (hg : IsBendNear hB hQ' hR' hu A R v g) : IsBendNear hB hQ' hR' hu A' R' v g := by
  obtain ⟨O, hO, O', hO', h⟩ := h
  obtain ⟨O₁, hO₁, hg⟩ := hg
  obtain ⟨q, hq, hq'⟩ := exists_lowPath_mem (D := hu.place.model hc) (hu.gens S') hA
    (inter_mem hO hO₁)
  exact ⟨O', hO', fun q' hq₁ =>
    IsIdentityTransport.exists_eq_comp_vertexIso (h q q' hq hq₁) (hg q hq')⟩

end Near

variable (hB hQ') in
include hB hQ' in
/-- The identifications of the regular paths near joined paths are the identity of the chains. -/
theorem CircleVertex.IsGood.exists_isIdentityNear
    {p q : PositiveDatum (hu.place.generators hc u.gens)} (h : p.IsJoined q) :
    ∃ hk hS hord, IsIdentityNear (D := hu.place.model hc) (S := hu.gens S') m f hk hS hord p.data
      q.data p.path q.path := by
  have hs := hQ'.isSided (hB.pair hu.lower hu.upper hu.strong)
  have hF := N.isDiagramFamily_addCircle hc u.isLower u.isUpper u.crosses hu.lower hu.upper
  have hS := hs.isStrong (i := 0) (j := 1) (by simp) (by simp) (ha := hF.1) (hb := hF.2.1)
    (hx := hF.2.2)
  have key : ∀ T, T = hu.gens S' → ∀ p q : PositiveDatum T, p.IsJoined q →
      IsIdentityNear (D := hu.place.model hc) (S := hu.gens S') m f hs.choose_spec.one hS.1 hS.2
        p.data q.data p.path q.path := by
    rintro _ rfl p q h
    exact PositiveDatum.IsJoined.isIdentityNear (D := hu.place.model hc) m f hs.choose_spec.one
      hS.1 hS.2 h
  exact ⟨_, _, _, key _ (hu.generators_eq hB) p q h⟩

/-- **Joined paths** have the same morphisms. -/
theorem IsBendNear.of_isJoined {p q : PositiveDatum (hu.place.generators hc u.gens)}
    (h : p.IsJoined q) (hp : IsBendNear hB hQ' hR' hu p.data p.path v g) :
    IsBendNear hB hQ' hR' hu q.data q.path v g :=
  let ⟨_, _, _, h⟩ := hu.exists_isIdentityNear hB hQ' h
  hp.of_isIdentityNear p.isPath h

/-- **Bend morphisms** are read near one path. -/
theorem IsNeckReference.isBendOver_iff {Z : MarkedSurface E.Surface}
    {J : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace Z.Carrier E.d)}
    {p : PositiveDatum (hu.place.generators hc u.gens)}
    (hp : IsNeckReference (N := hu.place) hc u.path.1 J p) (hZ : N.IsKeptBy Z)
    (hJ : (markedData (D := withCircles u.isLower u.isUpper u.crosses) Z u.path.1).IsPath J) :
    IsBendOver hB hQ' hR' hu Z J v g ↔ IsBendNear hB hQ' hR' hu p.data p.path v g := by
  refine ⟨fun h => ?_, fun h U hU K l hl P hP => ?_⟩
  · have hP₀ := isTorusStructure_pulledStructure (φ := .refl 𝓘(ℝ, ℂ) AngleTorus ∞) fun _ _ => rfl
    have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
    obtain ⟨U, hU, C, hne⟩ := exists_isNeckOver (N := hu.place) (hc := hc) hu.isQuiet hu.isQuiet hZ
      hJ hJ hP₀
    obtain ⟨δ, hδ, hp⟩ := hp U hU C 1 h1 _ hP₀
    obtain ⟨δ', hδ', h⟩ := h U hU C 1 h1 _ hP₀
    obtain ⟨b, hb, hbm⟩ := exists_between (lt_min (lt_min hδ hδ') (by norm_num : (0 : ℝ) < 1 / 64))
    obtain ⟨hbm, hb'⟩ := lt_min_iff.1 hbm
    obtain ⟨hbδ, hbδ'⟩ := lt_min_iff.1 hbm
    obtain ⟨X, R, hN, A, hA⟩ := hne b ⟨hb, hb'.le⟩
    have hN := (hN b ⟨le_rfl, hb'.le⟩).1
    obtain ⟨_, hj⟩ := hp b ⟨hb, hbδ⟩ X R hN A hA
    exact IsBendNear.of_isJoined hj.symm (h b ⟨hb, hbδ'⟩ X R hN A hA)
  · obtain ⟨δ, hδ, hp⟩ := hp U hU K l hl P hP
    refine ⟨δ, hδ, fun b hb X R hN A hA => ?_⟩
    obtain ⟨_, hj⟩ := hp b hb X R hN A hA
    exact IsBendNear.of_isJoined hj h

section Curve

variable {K : ℝ → MarkedSurface E.Surface}
  {J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace (K t).Carrier E.d)}
  (hJ : ∀ t₀, IsContinuousCurve u.path.1.nearDiagonal (fun t => K (t₀ + t)) fun t => J (t₀ + t))
  (hJA : ∀ t, (markedData (D := withCircles u.isLower u.isUpper u.crosses) (K t)
    u.path.1).IsPath (J t))
  (hK : ∀ t, N.IsKeptBy (K t))
  (hpos : ∀ t, IsPositivePath (D := markedDiagram (withCircles u.isLower u.isUpper u.crosses) (K t))
    (markedGenerator (withCircles u.isLower u.isUpper u.crosses) (K t) '' u.gens) (J t))
include hQ hJ hJA hK hpos

/-- One path is joined to all short necks over the paths of a curve. -/
theorem CircleVertex.IsGood.exists_isNeckReference :
    ∃ p : PositiveDatum (hu.place.generators hc u.gens), ∀ t,
      IsNeckReference (N := hu.place) hc u.path.1 (J t) p := by
  have hs := hQ.isSided hu.strong
  obtain ⟨n, hn⟩ := hs.exists_hasLowDomainBound (ha := u.isLower) (hb := u.isUpper)
    (hx := u.crosses)
  exact FloerNaturality.exists_isNeckReference (N := hu.place) hc hu.isQuiet hJ hJA hK hpos
    hs.choose_spec.one hn

/-- **Bend morphisms over the paths of a curve.** -/
theorem isBendOver_iff_of_curve (s t : ℝ) :
    IsBendOver hB hQ' hR' hu (K s) (J s) v g ↔ IsBendOver hB hQ' hR' hu (K t) (J t) v g := by
  obtain ⟨p, hp⟩ := hu.exists_isNeckReference hQ hJ hJA hK hpos (hc := hc)
  exact ((hp s).isBendOver_iff (hK s) (hJA s)).trans ((hp t).isBendOver_iff (hK t) (hJA t)).symm

end Curve

include hQ in
/-- **Translations of the disc** do not change the bend morphisms. -/
theorem IsBendHom.eventually_translated (hN : IsShrunkCoordinate N.coord M.coord (1 / 2))
    (hu' : u.IsGood M) (hg : IsBendHom hB hQ' hR' hu v g)
    {φ : ℂ → E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface}
    (hφ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℂ × E.Surface => φ p.1 p.2))
    (h0 : ∀ x, φ 0 x = x) (hor : ∀ p, IsOrientationPreservingOn (φ p) univ)
    (hid : ∀ p x, x ∉ (M.coord.coord 0).source ∨ 3 ≤ ‖M.coord.coord 0 x‖ → φ p x = x)
    (hev : ∀ᶠ p in 𝓝 (0 : ℂ), ∀ x ∈ (M.coord.coord 0).source, ‖M.coord.coord 0 x‖ < 2 →
      φ p x ∈ (M.coord.coord 0).source ∧ M.coord.coord 0 (φ p x) = M.coord.coord 0 x + p) :
    ∀ᶠ p in 𝓝 (0 : ℂ), IsBendOver hB hQ' hR' hu (markedThrough ⟨E.Surface, φ p, hor p⟩ u.surface)
      u.path.2.1 v g := by
  have hs := hQ.isSided hu.strong
  obtain ⟨n, hn⟩ := hs.exists_hasLowDomainBound (ha := u.isLower) (hb := u.isUpper)
    (hx := u.crosses)
  obtain ⟨O, hO, hAO, hl, hup, hOM⟩ := hu'.isQuiet.exists_rest
  filter_upwards [hev, eventually_exists_isNeckReference (M := hu'.place) (N := hu.place) hc hN
    hu'.isQuiet hu'.isKeptBy u.path.2 hs.choose_spec.one (hs.isStrong (i := 0) (j := 1)
      (ha := u.isLower) (hb := u.isUpper) (hx := u.crosses) (by simp) (by simp)).1 hn hφ h0 hor hid
      hev] with p hp ⟨P, hP, hP'⟩
  exact (hP'.isBendOver_iff (hu'.isKeptBy.translated hN ⟨hor p, hid p, hp⟩)
    (isPath_of_rest (D := withCircles u.isLower u.isUpper u.crosses) hO hAO (hor p)
      (fun x hx => hid p x (hOM x hx)) u.surface u.path.2.2.1)).2
        ((hP.isBendOver_iff hu.isKeptBy u.path.2.2.1).1 hg)

end FurtherProofs.FloerNaturality
