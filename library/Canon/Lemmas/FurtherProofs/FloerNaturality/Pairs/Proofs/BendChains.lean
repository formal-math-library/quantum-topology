/-
Over short necks one more crossing of the torus is a chain map.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ChainNear
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.FamilyPlaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.GoodTriples
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.LowCurves
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.UpperNecks

/-!
# Chain maps over short necks

A path over the stabilised diagram that is joined to all short necks over a regular path of a triple
is joined to one whose discs, between generators with the crossing of the torus, are those of the
regular path.  With a third family for the circles of a good vertex this shows that the map
`x ↦ x × {c}` is a chain map near all references for the short necks over the vertex.

## Main results

* `FurtherProofs.FloerNaturality.IsNeckReference.isJoined`: two references for one path.
* `FurtherProofs.FloerNaturality.IsNeckReference.exists_hasNeckCounts`: the discs.
* `FurtherProofs.FloerNaturality.CircleVertex.IsGood.exists_isChainNear`: the chain map.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FloerAnalysis.Isotopy (withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Two references for the short necks over one path are joined. -/
theorem IsNeckReference.isJoined {D : PointedDiagram} {N : NeckPlace D}
    {c : BoundaryCoordinates D.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
    {S : Set D.Generator} {A A' : AnalyticData D} {Z : MarkedSurface D.Surface}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d)}
    {p q : PositiveDatum (N.generators hc S)} (hp : IsNeckReference hc A J p)
    (hq : IsNeckReference hc A' J q) (hA : N.IsQuiet A) (hA' : N.IsQuiet A') (hZ : N.IsKeptBy Z)
    (hJ : (markedData Z A).IsPath J) (hJ' : (markedData Z A').IsPath J) : p.IsJoined q := by
  have hP₀ := isTorusStructure_pulledStructure (φ := .refl 𝓘(ℝ, ℂ) AngleTorus ∞) fun _ _ => rfl
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  obtain ⟨U, hU, C, hne⟩ := exists_isNeckOver (hc := hc) hA hA' hZ hJ hJ' hP₀
  obtain ⟨δ, hδ, hp⟩ := hp U hU C 1 h1 _ hP₀
  obtain ⟨δ', hδ', hq⟩ := hq U hU C 1 h1 _ hP₀
  obtain ⟨b, hb, hbm⟩ := exists_between (lt_min (lt_min hδ hδ') (by norm_num : (0 : ℝ) < 1 / 64))
  obtain ⟨hbm, hb'⟩ := lt_min_iff.1 hbm
  obtain ⟨hbδ, hbδ'⟩ := lt_min_iff.1 hbm
  obtain ⟨X, R, hN, B, hB⟩ := hne b ⟨hb, hb'.le⟩
  obtain ⟨hN, hN'⟩ := hN b ⟨le_rfl, hb'.le⟩
  obtain ⟨_, h⟩ := hp b ⟨hb, hbδ⟩ X R hN B hB
  obtain ⟨_, h'⟩ := hq b ⟨hb, hbδ'⟩ X R hN' B hB
  exact Relation.ReflTransGen.trans h h'.symm

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Counts

variable {D : MultiDiagram 3} {m : Fin D.k} {S : ∀ a b : Fin 3, Set (D.Generator a b)}
  (H : IsSideSetting D m .minus {0} {1, 2} S) {M N : MultiPlace D}
  {c : BoundaryCoordinates D.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  (hN : IsShrunkCoordinate N.coord M.coord (1 / 2)) {Δ : MultiAnalyticData D}
  {Z : MarkedSurface D.Surface}

include H hN in
/-- **Short necks with the discs of a regular path**: a reference for the short necks over the path
is joined to one that has these discs between the generators with the crossing of the torus. -/
theorem IsNeckReference.exists_hasNeckCounts
    (hΔ : (M.pair (show (0 : Fin 3) ≠ 1 by decide)).IsQuiet (Δ.pairData 0 1 (by decide)))
    (hZ : (M.pair (show (0 : Fin 3) ≠ 1 by decide)).IsKeptBy Z) {P : MarkedPath (M := D) Z}
    (hP : (markedMultiData Z Δ).IsRegularPath 3 0 1 (by decide) P)
    {p : PositiveDatum ((N.pair (show (0 : Fin 3) ≠ 1 by decide)).generators hc (S 0 1))}
    (hp : IsNeckReference (N := N.pair (show (0 : Fin 3) ≠ 1 by decide)) hc
      (Δ.pairData 0 1 (by decide)) P p) :
    ∃ (γ : Circle → AngleTorus) (hδ : IsTorusSystem ![torusLower, torusUpper, γ])
      (X : MarkedSurface (N.model hc hδ).Surface) (Δ' : MultiAnalyticData (N.model hc hδ))
      (P' : MarkedPath (M := N.model hc hδ) X)
      (h : (markedData (D := (N.pair (show (0 : Fin 3) ≠ 1 by decide)).model hc) X
        (Δ'.pairData 0 1 (by decide))).IsPath P') (hpos : _),
      p.IsJoined ⟨X, Δ'.pairData 0 1 (by decide), P', h, hpos⟩ ∧
        HasNeckCounts N hc hδ (show (0 : Fin 3) ≠ 1 by decide) m (S 0 1) P Δ' P' := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hneg : (-1 : ℤ) ∈ Flavour.minus.levels := show (-1 : ℤ) < 0 by norm_num
  have H' := H.halfUpper (i := 0) rfl
  let V : ∀ i j : Fin 3, Set (D.Generator i j) :=
    fun i j => if i = 0 then S i j else torsionGenerators D m i j
  obtain ⟨n, hn, hn'⟩ := exists_lowBounds (V := V) H.one m H.upper.isBlock subset_rfl
    fun i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
      exacts [H'.strong hneg 1 (by simp), H'.strong hneg 2 (by simp),
        H.upper.hasBlockGuard H.one (by decide) (by simp) (by simp) ∅]
  obtain ⟨φ, hφ, h0, hid, hev, hor⟩ := exists_discTranslation M.coord M.target
  have hlow := isLowRegular_of_isRegularPath hP (markedPoint D Z 0 1 '' S 0 1)
  have hpath := (isNearlySymmetricPathFor_markedMultiData Z Δ h01).1 hP.path
  have ev := eventually_exists_isNeckReference (M := M.pair h01) (N := N.pair h01) hc hN hΔ hZ
    (⟨P, hpath, hlow⟩ : LowPath (D := D.pair 0 1 h01) (Δ.pairData 0 1 h01) 3 (S 0 1) Z) H.one
    (H'.closed 1 (by simp) h01) (hn' 0 1 (by decide)) hφ h0 hor hid hev
  obtain ⟨Q, hQ⟩ := exists_regularPath (markedMultiData Z Δ) (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨z, ⟨σ, _, hδ, -, -, -, key⟩, ⟨r, hr, hr'⟩, hz⟩ :=
    ((frequently_exists_upperNecks N hc (f := .minus) H.one hn hn' rfl
      (fun Y => (H.marked Y).product_upper (markedMultiData Y Δ) rfl (by simp) (by simp)
        (by decide)) hN hΔ hZ
      (fun R hR => (H.marked Z).upper.exists_isTopGenerator H.one (by decide) (by simp) (by simp)
        hR) hP hQ).and_eventually (ev.and hev)).exists
  obtain ⟨S₁, S₀, hS₁, -, U, hU, K, l, hl, key⟩ := key (φ z) ⟨hor z, hid z, hz⟩
  obtain ⟨ε, hε, hr'⟩ := hr' U hU K l hl S₁ hS₁
  obtain ⟨b, ⟨X, Δ', P', Q', hneck, -, hP', -, ⟨hcount, -⟩, -⟩, hb⟩ :=
    (key.and (Ioo_mem_nhdsGT hε)).exists
  have hP' := (isNearlySymmetricPathFor_markedMultiData X Δ' h01).1 hP'
  obtain ⟨hpos, hj⟩ := hr' b hb X P' (hneck.of_eq (markedSurface_ext _ _ fun q =>
    congrArg X.map (extendTorusDiffeomorph_eq_self (σ := .refl _ _ _) (fun _ => rfl) hc.target q))
      HEq.rfl) (Δ'.pairData 0 1 h01) hP'
  have hΔ' : (N.pair h01).IsQuiet (Δ.pairData 0 1 h01) :=
    fun x ⟨a, ha, h⟩ => hΔ x ⟨a, ha, ((hN.mem_source a).1 h).1⟩
  exact ⟨_, hδ, X, Δ', P', hP', hpos, Relation.ReflTransGen.trans (hp.isJoined hr hΔ' hΔ'
    (fun x hx => hZ x ((hN.mem_source x).1 hx).1) hpath hpath) hj, hcount⟩

end Counts

section Vertex

variable {E : PointedDiagram} {L M N : NeckPlace E} {m : Fin E.k} {f : Flavour} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
  (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀)
  (hN : IsShrunkCoordinate N.coord M.coord (1 / 2)) {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀')
  (hQ' : IsSidedClass (E := N.model hc) m S' Q') {u : CircleVertex m f S Q a₀ b₀}

include hQ' in
/-- Near joined paths the map is a chain map. -/
theorem IsChainNear.of_isJoined {hu : u.IsGood N}
    {p q : PositiveDatum (hu.place.generators hc u.gens)} (h : p.IsJoined q)
    (hp : IsChainNear hB hu p.data p.path) : IsChainNear hB hu q.data q.path := by
  obtain ⟨_, _, _, O, hO, O', hO', h⟩ := hu.exists_isIdentityNear hB hQ' h
  obtain ⟨O₁, hO₁, hp⟩ := hp
  obtain ⟨r, hr, hr'⟩ := exists_lowPath_mem (D := hu.place.model hc) (hu.gens S') p.isPath
    (inter_mem hO hO₁)
  exact ⟨O', hO', fun r' hr₁ => (h r r' hr hr₁).choose.comp (hp r hr')⟩

include hQ hR H hN hQ' in
/-- **The map `x ↦ x × {c}` is a chain map** near a path that is joined to all short necks over a
good vertex. -/
theorem CircleVertex.IsGood.exists_isChainNear (hM : IsShrunkCoordinate M.coord L.coord (1 / 4))
    (hu' : u.IsGood L) (hu : u.IsGood N) :
    ∃ p : PositiveDatum (hu.place.generators hc u.gens),
      IsNeckReference (N := hu.place) hc u.path.1 u.path.2.1 p ∧
        IsChainNear hB hu p.data p.path := by
  obtain ⟨b, hb, -, hMb, h, Δ, hΔ, hpath⟩ := hu'.exists_thirdFamily hQ hR H hM
  have hpath := hpath _ _ u.path.2.2.1
  have hu₁ := hu'.shrunk hM
  obtain ⟨_, Hs⟩ := hQ.isSided hb
  have hm : ∀ i, M.Misses ((![u.lower, u.upper, b] : Fin 3 → CircleFamily E) i) := fun i => by
    fin_cases i
    exacts [hu₁.lower, hu₁.upper, hMb]
  let M' := M.ofFamilies h hm
  let N' := N.ofFamilies h fun i j t ht => hm i j t ((hN.mem_source _).1 ht).1
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  let D := withCircles u.isLower u.isUpper u.crosses
  let A : AnalyticData D := Δ.pairData 0 1 h01
  have hA : hu.place.IsQuiet A := fun x ⟨a, ha, ha'⟩ => hΔ x ⟨a, ha, ((hN.mem_source a).1 ha').1⟩
  -- a regular path near that of the vertex
  have hs := hQ.isSided hu.strong
  have hS := hs.isStrong (i := 0) (j := 1) (ha := u.isLower) (hb := u.isUpper) (hx := u.crosses)
    (by simp) (by simp)
  have hk := hs.choose_spec.one
  obtain ⟨O, hO, hcurve⟩ := eventually_exists_lowCurve (D := D) hk hS.1 hS.2
    (⟨u.path.2.1, hpath, u.path.2.2.2⟩ : LowPath A 3 u.gens u.surface)
  obtain ⟨P, hPO, -, hP⟩ := exists_mem_of_holdsForGenericPath
    ((markedMultiData u.surface Δ).pairData 0 1 h01).toNearlySymmetricData
    ((markedMultiData u.surface Δ).holdsForGenericPath_isRegularPath (p := 3) (by norm_num)
      ENNReal.ofNat_ne_top h01)
    ((isNearlySymmetricPathFor_markedMultiData u.surface Δ h01).2 hpath) hO
  obtain ⟨q, hq0, rfl, hq⟩ := hcurve P hPO
    ((isNearlySymmetricPathFor_markedMultiData u.surface Δ h01).1 hP.path)
  -- references
  obtain ⟨n, hn⟩ := hs.exists_hasLowDomainBound (ha := u.isLower) (hb := u.isUpper)
    (hx := u.crosses)
  obtain ⟨p', hp'⟩ := FloerNaturality.exists_isNeckReference (N := hu.place) hc hA hq
    (fun t => (q t).2.1) (fun _ => hu.isKeptBy)
    (fun t => LowPath.isPositivePath (D := D) hS.1 (q t)) hk hn
  obtain ⟨p, hp⟩ := hu.exists_isNeckReference hQ (hc := hc) (K := fun _ => u.surface)
    (fun _ => isContinuousCurve_const (D := D) u.path.2.2.1) (fun _ => u.path.2.2.1)
    (fun _ => hu.isKeptBy) fun _ => LowPath.isPositivePath (D := D) hS.1 u.path.2
  obtain ⟨γ, hδ, X, Δ', P', hP', hpos, hj, O', hO', hcount⟩ :=
    IsNeckReference.exists_hasNeckCounts (N := N') (M := M') Hs hN hΔ hu₁.isKeptBy hP (hp' 1)
  refine ⟨p, hp 0, IsChainNear.of_isJoined hB hQ' (Relation.ReflTransGen.trans hj.symm
    ((hp 0).isJoined (congrArg Subtype.val hq0 ▸ hp' 0) hu.isQuiet hA hu.isKeptBy u.path.2.2.1
      hpath).symm) ⟨O', hO', fun R hR => ?_⟩⟩
  -- the discs
  have hover : AreAbove (D := h.multi) (i := 0) (j := 1) hc.target
      (disjoint_source_of_shrunk hc N'.disjoint) hδ (h.gens S 0 1) (hu.gens S') := fun x y hy => by
    obtain rfl : y = AngleTorus.mk 1 1 := range_torusLower_inter_range_torusUpper.subset hy
    exact hB.mem_iff hu.lower hu.upper u.isLower u.isUpper u.crosses isTorusMotion_refl
      isTorusMotion_refl isTorusMotion_refl (image_id _) (image_id _) u.related_lower
      u.related_upper x.1 x.2 (AngleTorus.mk 1 1) ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩
  obtain ⟨h₁, -⟩ := transport_eq_homMk_id (D := D) m f hk hS.1 hS.2 (r := fun t => ⟨A, q t⟩)
    (fun t₀ => ⟨A, _, rfl, hq t₀⟩) 0 1
  have h₂ := (isEquivariantChainMap_relabel (L := f.levels) (hu.equiv hB)
    (a := markedCount (D := D) m u.gens u.surface (q 1).1)
    (b := markedCount (D := hu.place.model hc) m (hu.gens S') X R.1) fun x y n =>
      hcount R.1 hR ((isNearlySymmetricPathFor_markedMultiData X Δ' h01).2 R.2.1) (hu.gens S') hover
        ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩ x y n).comp h₁
  rwa [hq0] at h₂

end Vertex

end FurtherProofs.FloerNaturality
