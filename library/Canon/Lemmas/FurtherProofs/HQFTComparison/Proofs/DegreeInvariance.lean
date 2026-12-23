/-
Change invariant values on topological triangulations of a bordism with degrees.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.ClosedInvariance
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.BoundaryFaces
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.PLHomeomorphRel

/-!
# One value relative to the boundary, with degrees

A quantity of triangulations with signs and degrees in a group that is invariant under changes
takes the same value on a triangulation of class `C¹` of a bordism and on every triangulation, of
any class, with the same boundary, the same paths to the base point there and the fundamental
signs: the two are joined relative to the boundary, so their degrees differ by a gauge which is
trivial on the boundary.

## Main results

* `FieldTheoryResults.HQFTComparison.eq_of_endsVertex_degrees`: the equality.
-/

open Set Function Manifold AbstractSimplicialComplex TriangulationB DefectTQFT DefectTQFT.Away
open Canon.Stellar (baseFaces push)
open HQFT.StateSum (holonomy edgeDegree)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.HQFTComparison

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {Z : Type*} [TopologicalSpace Z] {z₀ : Z} {G : Type*} [Group G]
  (conc : FundamentalGroup.Concat Z z₀ ≃* G) {α : Sort*}
  {v : ∀ T : TriangulationB W.carrier, (T.Simplex 3 → ℤˣ) →
    (Fin T.numVertices → Fin T.numVertices → G) → α}

open Classical in
/-- Paths that agree over the boundary give the same degrees to the edges of the boundary. -/
theorem edgeDegree_eq_of_ends {M : Type} [TopologicalSpace M] {S T : TriangulationB M}
    (θ : Fin S.numVertices ↪ ℕ) (θ' : Fin T.numVertices ↪ ℕ) {P : Finset ℕ}
    (g : Canon.PLHomeomorph S.complex T.complex)
    (hagree : ∀ y ∈ Canon.geometricRealization S.complex,
      (Finset.univ.filter (y · ≠ 0)).image θ ⊆ P ∨
          (Finset.univ.filter (g.toFun y · ≠ 0)).image θ' ⊆ P →
        (Finset.univ.filter (y · ≠ 0)).image θ = (Finset.univ.filter (g.toFun y · ≠ 0)).image θ')
    {cc : C(S.complex.stdRealization, T.complex.stdRealization)}
    (hcc : ∀ y, (cc y : Fin T.numVertices → ℝ) = g.toFun y.1) {B : Set M}
    (hH : (S.toHomeomorph : C(S.complex.stdRealization, M)).HomotopicRel
      ((T.toHomeomorph : C(T.complex.stdRealization, M)).comp cc) (S.toHomeomorph ⁻¹' B))
    (h : C(M, Z)) (γ : ∀ a, Path (h (S.vertex a)) z₀) (γ' : ∀ a, Path (h (T.vertex a)) z₀)
    {a b : Fin S.numVertices} {a' b' : Fin T.numVertices} (ha' : θ' a' = θ a) (hb' : θ' b' = θ b)
    (haP : θ a ∈ P) (hbP : θ b ∈ P) (haB : S.vertex a ∈ B) (hbB : S.vertex b ∈ B)
    (hab : {a, b} ∈ S.faces) (hab' : {a', b'} ∈ T.faces)
    (hγa : ∃ e : S.vertex a = T.vertex a',
      holonomy conc h (γ a) (γ' a') ((Path.refl _).cast rfl e.symm) = 1)
    (hγb : ∃ e : S.vertex b = T.vertex b',
      holonomy conc h (γ b) (γ' b') ((Path.refl _).cast rfl e.symm) = 1) :
    edgeDegree conc T h γ' a' b' = edgeDegree conc S h γ a b := by
  obtain ⟨H⟩ := hH
  have hsub : ∀ {y : S.complex.stdRealization}, (y : Fin S.numVertices → ℝ) ∈ closedFace {a, b} →
      (cc y : Fin T.numVertices → ℝ) ∈ closedFace {a', b'} := fun {y} hy => by
    have hle : (Finset.univ.filter ((y : Fin S.numVertices → ℝ) · ≠ 0)).image θ ⊆ {θ a, θ b} := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
      have : i ∈ ({a, b} : Finset _) :=
        by_contra fun hn => (Finset.mem_filter.1 hi).2 (hy.2 i hn)
      rcases Finset.mem_insert.1 this with rfl | h'
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.1 h']
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have e := hagree _ y.2 (Or.inl (hle.trans
      (Finset.insert_subset haP (Finset.singleton_subset_iff.2 hbP))))
    refine ⟨realization_subset_stdSimplex _ (cc y).2, fun i hi => by_contra fun hn => ?_⟩
    rw [hcc] at hn
    have hm := hle (e.symm ▸ Finset.mem_image_of_mem θ'
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, hn⟩))
    rw [← ha', ← hb', Finset.mem_insert, Finset.mem_singleton, θ'.injective.eq_iff,
      θ'.injective.eq_iff] at hm
    exact hi (by simpa using hm)
  have hvert : ∀ {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {i : Fin n}
      {s : Finset (Fin n)}, i ∈ s → (K.vertex i : Fin n → ℝ) ∈ closedFace s :=
    fun {n K i s} hi => by
      rw [coe_vertex]
      exact ⟨⟨fun j => by by_cases hj : j = i <;> simp [hj], by simp⟩,
        fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hj hi) _⟩
  obtain ⟨l, hl, hone⟩ := HQFT.StateSum.exists_gauge_edgeDegree_of_homotopy conc H.toHomotopy h γ γ'
    (fun q : Bool => cond q a b) (fun q => cond q a' b')
    (fun q => S.complex.vertex (cond q a b)) fun q => by
      refine ⟨{a, b}, hab, {a', b'}, hab', ?_, ?_, hvert ?_, hsub (hvert ?_)⟩
      all_goals cases q <;> simp
  have hfixv : ∀ q : Bool, cc (S.complex.vertex (cond q a b)) = T.complex.vertex (cond q a' b') :=
    fun q => by
    refine T.toHomeomorph.injective ?_
    have hB : S.vertex (cond q a b) ∈ B := by cases q <;> assumption
    refine ((H.apply_one _).symm.trans (H.eq_fst 1 hB)).trans ?_
    cases q
    · exact hγb.1
    · exact hγa.1
  have hl1 : ∀ q, l q = 1 := fun q => by
    have hB : S.vertex (cond q a b) ∈ B := by cases q <;> assumption
    obtain ⟨e, he⟩ : ∃ e : S.vertex (cond q a b) = T.vertex (cond q a' b'),
        holonomy conc h (γ (cond q a b)) (γ' (cond q a' b')) ((Path.refl _).cast rfl e.symm) = 1 :=
      by cases q <;> assumption
    rw [hone q e rfl (hfixv q) fun t => H.eq_fst t hB]
    exact inv_eq_one.2 he
  have := hl true false ⟨{a, b}, hab, {a', b'}, hab', ⟨by simp, by simp⟩, ⟨by simp, by simp⟩,
    ⟨hvert (by simp), hvert (by simp)⟩, fun y hy => hsub <| by
      exact (convex_closedFace {a, b}).segment_subset (hvert (by simp)) (hvert (by simp)) hy⟩
  simpa [hl1] using this

open Classical in
/-- **One value relative to the boundary.** -/
theorem eq_of_endsVertex_degrees (hv : IsChangeInvariant (d := 2) W.orientation v)
    [Nonempty W.carrier] {Q : TriangulationB (X.carrier ⊕ Y.carrier)}
    (hQ : Q.IsOfClass (𝓡 2) 1) {S T : TriangulationB W.carrier}
    (hS : S.IsOfClass (𝓡∂ (2 + 1)) 1) {ι : Fin Q.numVertices → Fin S.numVertices}
    {κ : Fin Q.numVertices → Fin T.numVertices} (hι : Injective ι) (hκ : Injective κ)
    (hfull : ∀ s, s.image ι ∈ S.faces ↔ s ∈ Q.faces)
    (hfull' : ∀ s, s.image κ ∈ T.faces ↔ s ∈ Q.faces)
    (happly : ∀ (y : Q.complex.stdRealization) (z : S.complex.stdRealization),
      (∀ v, (z : Fin S.numVertices → ℝ) (ι v) = (y : Fin Q.numVertices → ℝ) v) →
        S.toHomeomorph z =
          Manifold.elimCollar W.inCollar W.outCollar (halfLineMk 0, Q.toHomeomorph y))
    (happly' : ∀ (y : Q.complex.stdRealization) (z : T.complex.stdRealization),
      (∀ v, (z : Fin T.numVertices → ℝ) (κ v) = (y : Fin Q.numVertices → ℝ) v) →
        T.toHomeomorph z =
          Manifold.elimCollar W.inCollar W.outCollar (halfLineMk 0, Q.toHomeomorph y))
    (hlt : ∀ u w, {u, w} ∈ Q.faces → ι u < ι w → κ u < κ w)
    {ε : S.Simplex 3 → ℤˣ} (hε : IsFundamentalCycle W.orientation (S.signedChain ε))
    {ε' : T.Simplex 3 → ℤˣ} (hε' : IsFundamentalCycle W.orientation (T.signedChain ε'))
    (h : C(W.carrier, Z)) (γ : ∀ a, Path (h (S.vertex a)) z₀)
    (γ' : ∀ a, Path (h (T.vertex a)) z₀)
    (hγ : ∀ u, ∃ e : S.vertex (ι u) = T.vertex (κ u),
      holonomy conc h (γ (ι u)) (γ' (κ u)) ((Path.refl _).cast rfl e.symm) = 1) :
    v T ε' (edgeDegree conc T h γ') = v S ε (edgeDegree conc S h γ) := by
  obtain ⟨M⟩ := FieldTheoryResults.Orbifold.exists_boundaryMatch hι hκ hfull hfull' happly happly'
  obtain ⟨g, cc, hcc, hfix, hH⟩ := exists_plHomeomorph_rel M
  obtain ⟨θ', hθ', hθ'lt⟩ := FieldTheoryResults.Orbifold.exists_names (N := S.numVertices) hι hκ
  let θ : Fin S.numVertices ↪ ℕ := Fin.valEmbedding
  set P : Finset ℕ := (Finset.univ.image ι).image θ with hPdef
  have hmemι : ∀ i, θ i ∈ P → ∃ u, ι u = i := fun i hi => by
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hi
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hj
    exact ⟨u, θ.injective e⟩
  have hmemκ : ∀ a, θ' a ∈ P → a ∈ range κ := fun a ha => hθ'lt a (by
    obtain ⟨j, -, e⟩ := Finset.mem_image.1 ha
    exact e ▸ j.isLt)
  have hPT : (Finset.univ.image κ).image θ' = P := by
    rw [hPdef, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun u _ => hθ' u
  have hagree := support_agree (θ := θ) hι hκ hfull hfull' happly happly' hθ' hmemκ g hcc hfix
  have hfin : ∀ {k : ℕ} (K : AbstractSimplicialComplex (Fin k)) (η : Fin k ↪ ℕ),
      Pachner.IsFiniteComplex (Pachner.rename η (baseFaces K)) := fun K η =>
    (isFiniteComplex_of_isComplex
      (PreAbstractSimplicialComplex.isComplex_baseFaces K)).rename η
  have hB := isBoundaryVertexSet_range (boundary_eq_endsCollar W) hι hfull happly
  have hB' := isBoundaryVertexSet_range (boundary_eq_endsCollar W) hκ hfull' happly'
  -- the links at the boundary
  have hlink := isConeable_link_of_fan (P := P) θ fun i hi => by
    obtain ⟨u, rfl⟩ := hmemι i hi
    have := hasBoundaryFan_range (boundary_eq_endsCollar W) hS hι hfull happly θ u
    rwa [← Finset.image_image] at this
  have hlink' : ∀ u ∈ P, {u} ∈ Pachner.rename θ' (baseFaces T.complex) →
      IsConeable P (Pachner.link (Pachner.rename θ' (baseFaces T.complex)) {u}) := by
    obtain ⟨A, car, car', π, π', p, hπ, hπ', hA, hA', hpos⟩ :=
      exists_positionedSubdivision (P := P) θ θ' g
    refine FieldTheoryResults.Orbifold.isConeable_link_of_haveCommonSubdivision
      ⟨A, car', car, π', π, hπ', hπ, hA', hA, fun x hx hor => ?_⟩ (hfin _ θ') (hfin _ θ)
      (boundaryPart_eq_of_plHomeomorph θ θ' g hagree).symm hlink
    rw [hpos.car_eq x hx, hpos.car'_eq x hx] at hor ⊢
    exact (hagree _ (hpos.mem_realization x hx) hor.symm).symm
  -- degrees on the names
  have hnames : ∀ {R : TriangulationB W.carrier} (η : Fin R.numVertices ↪ ℕ)
      (d : Fin R.numVertices → Fin R.numVertices → G),
      ∃ D : Option ℕ → Option ℕ → G, ∀ a b, D (some (η a)) (some (η b)) = d a b := fun {R} η d =>
    ⟨Function.extend (some ∘ η) (fun a => Function.extend (some ∘ η) (d a) 1) 1, fun a b => by
      have hη := (Option.some_injective ℕ).comp η.injective
      rw [show some (η a) = (some ∘ η) a from rfl, hη.extend_apply]
      exact hη.extend_apply _ _ b⟩
  obtain ⟨D, hD⟩ := hnames θ (edgeDegree conc S h γ)
  obtain ⟨D', hD'⟩ := hnames θ' (edgeDegree conc T h γ')
  have hflat := isFlatOff_of_eq_edgeDegree (P := P) conc θ γ fun a b _ => hD a b
  have hflat' := isFlatOff_of_eq_edgeDegree (P := P) conc θ' γ' fun a b _ => hD' a b
  have hgauge : GaugeAlong P θ θ' g D D' :=
    gaugeAlong_of_homotopicRel conc h θ θ' g hagree hcc hH (ρ := id) (r := ContinuousMap.id _)
      (fun s hs => ⟨by rwa [Finset.image_id], fun y hy => by rwa [Finset.image_id]⟩)
      (.refl _) (ρ' := id) (r' := ContinuousMap.id _)
      (fun s hs => ⟨by rwa [Finset.image_id], fun y hy => by rwa [Finset.image_id]⟩)
      (.refl _) γ γ'
      (fun a ha => by
        obtain ⟨u, rfl⟩ := hmemι a ha
        exact vertex_mem_boundary hB (Finset.mem_image_of_mem ι (Finset.mem_univ u)))
      (fun a b ha e => by
        obtain ⟨u, rfl⟩ := hmemι a ha
        obtain rfl : b = κ u := θ'.injective (e.trans (hθ' u).symm)
        exact hγ u)
      (fun a b _ => hD a b) fun a b _ => hD' a b
  -- the chain of changes
  let p : NamedTriangulation W.carrier ℕ := ⟨S, θ⟩
  let p' : NamedTriangulation W.carrier ℕ := ⟨T, θ'⟩
  have hlinks : SphereLinks none (2 + 1 + 1) (coned (P : Set ℕ) p.faces) :=
    sphereLinks_coned_rename hS hB θ
  obtain ⟨C, hC, hCb, -⟩ := exists_coneChain (hfin S.complex θ)
    (isRelativeCycle_push_signedTuples hB hε θ)
  have hne : ∀ R : TriangulationB W.carrier, Nonempty (Fin R.numVertices) := fun R => by
    by_contra hno
    rw [not_nonempty_iff] at hno
    simpa using (realization_subset_stdSimplex R.complex
      (R.toHomeomorph.symm (Classical.arbitrary W.carrier)).2).2
  have := hne S
  have := hne T
  have : IsManifold (𝓡 2) 1 (X.carrier ⊕ Y.carrier) := IsManifold.of_le (n := ∞) (by simp)
  have hQfaces : ∀ {r : Finset ℕ}, r ∈ boundaryPart P (Pachner.rename θ (baseFaces S.complex)) →
      ∃ s : Finset (Fin Q.numVertices), (s = ∅ ∨ s ∈ Q.faces) ∧ r = (s.image ι).image θ := by
    rintro _ ⟨⟨s, hs, rfl⟩, hsP⟩
    refine ⟨Finset.univ.filter fun u => ι u ∈ s, ?_, ?_⟩
    all_goals
      have e : (Finset.univ.filter fun u => ι u ∈ s).image ι = s := Finset.ext fun i => by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨u, hu, e⟩ => e ▸ hu, fun hi =>
          let ⟨u, e⟩ := hmemι i (hsP (Finset.mem_image_of_mem θ hi))
          ⟨u, e.symm ▸ hi, e⟩⟩
    · rcases hs with rfl | hs
      · exact Or.inl (Finset.image_eq_empty.1 e)
      · exact Or.inr ((hfull _).1 (e.symm ▸ hs))
    · rw [e]
  obtain ⟨z, χ, χ', q, C', hcar, hzC, hzC', hC', hch⟩ :=
    exists_labelledChain_transport (P := P) (n := 2 + 1) (by omega) θ θ' g hagree hlink hlink'
      (fun b hb => by
        obtain ⟨s, hs, rfl⟩ := hQfaces hb
        rw [Finset.card_image_of_injective _ θ.injective, Finset.card_image_of_injective _ hι]
        rcases hs with rfl | hs
        · simp
        · have h2 := hQ.card_le (fun _ => BoundarylessManifold.isInteriorPoint) hs
          rwa [finrank_euclideanSpace_fin] at h2)
      hlinks hflat hflat'
      (fun a b hab => by
        obtain ⟨s, hs, e⟩ := hQfaces hab
        have hmem : ∀ c ∈ ({a, b} : Finset ℕ), ∃ u ∈ s, θ (ι u) = c := fun c hc => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (e ▸ hc)
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi
          exact ⟨u, hu, rfl⟩
        obtain ⟨u, hu, rfl⟩ := hmem a (by simp)
        obtain ⟨w, hw, rfl⟩ := hmem b (by simp)
        have hQuw : ({u, w} : Finset _) ∈ Q.faces :=
          Q.down_closed _ (hs.resolve_left (Finset.ne_empty_of_mem hu)) _
            (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hw))
            (Finset.insert_nonempty _ _)
        rw [hD, show θ (ι u) = θ' (κ u) from (hθ' u).symm,
          show θ (ι w) = θ' (κ w) from (hθ' w).symm, hD']
        have hbdv : ∀ u, S.vertex (ι u) ∈ (𝓡∂ (2 + 1)).boundary W.carrier := fun u =>
          vertex_mem_boundary hB (Finset.mem_image_of_mem ι (Finset.mem_univ u))
        have hPu : ∀ u, θ (ι u) ∈ P := fun u =>
          Finset.mem_image_of_mem θ (Finset.mem_image_of_mem ι (Finset.mem_univ u))
        exact edgeDegree_eq_of_ends conc θ θ' g hagree hcc hH h γ γ' (hθ' u) (hθ' w) (hPu u)
          (hPu w) (hbdv u) (hbdv w) (by simpa using (hfull {u, w}).2 hQuw)
          (by simpa using (hfull' {u, w}).2 hQuw) (hγ u) (hγ w))
      hgauge hC
  have hinj : Injective (push θ : ((Fin (2 + 1 + 1) → Fin S.numVertices) →₀ ℤ) → _) :=
    Finsupp.mapDomain_injective θ.injective.comp_left
  have hχ : push χ z = signedTuples S ε := hinj (hzC.trans hCb)
  have hface : ∀ {R : TriangulationB W.carrier} {η : Fin R.numVertices ↪ ℕ}
      {j : Fin Q.numVertices → Fin R.numVertices},
      IsBoundaryVertexSet (m := 2) R (Finset.univ.image j) → (∀ a, η a ∈ P → a ∈ range j) →
      ∀ {b : Finset (Fin R.numVertices)}, b.image η ⊆ P → ∀ y : R.complex.stdRealization,
      (y : Fin R.numVertices → ℝ) ∈ closedFace b →
        R.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary W.carrier := fun {R η j} hR hη b hb y hy =>
    (hR y).2 fun a ha => by
      obtain ⟨u, rfl⟩ := hη a (hb (Finset.mem_image_of_mem η
        (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hy ha)))
      exact Finset.mem_image_of_mem j (Finset.mem_univ u)
  have hχ' : push χ' z = signedTuples T ε' :=
    push_eq_signedTuples_of_homotopicRel hε hε' hcar.mapDomain_swap (q := g.toFun ∘ q)
      hcar.placed hcar.placed'
      (fun r hr => (hcar.boundary r hr).imp fun b hb => ⟨hface hB hmemι hb.1, hb.2⟩)
      (fun r hr => (hcar.boundary' r hr).imp fun b hb => ⟨hface hB' hmemκ hb.1, hb.2⟩)
      cc (fun s hs x y hy => by rw [hcc, hy]; exact hcar.linear s hs x) hH hχ
  -- compare the ends
  have hbd := mem_boundary_iff_inFaces θ hB
  have hnone : {none} ∈ coned (P : Set ℕ) p.faces :=
    ⟨by simpa using p.isFiniteComplex_faces.empty_mem, fun _ => by simp⟩
  refine Eq.trans ?_ (Eq.trans (IsChangeInvariant.eq_of_labelledChain hv (p := p) (p' := p')
    hch (isFiniteComplex_coned p.isFiniteComplex_faces) hlinks hnone base_coned.symm
    base_coned.symm (isTopCycle_coe hC) hflat hbd ?_ ?_ hε ?_ hε' ?_) ?_)
  · exact congrArg (v T ε') (funext fun a => funext fun b => (hD' a b).symm)
  · -- the same points of the boundary
    intro y y' hy e
    obtain ⟨w, hw, hwy⟩ := exists_eq_extend (S := Q.complex) (U := S.complex) hι hfull y.2
      fun i hi => by
        obtain ⟨u, -, hu⟩ := Finset.mem_image.1 ((hB y).1 ((hbd y).2 hy) i hi)
        exact ⟨u, hu⟩
    refine (happly ⟨w, hw⟩ y fun u => hwy ▸ hι.extend_apply _ _ u).trans
      (happly' ⟨w, hw⟩ y' fun u => ?_).symm
    rw [← p'.coord_name y' (κ u), ← e]
    show p.coord y (θ' (κ u)) = w u
    rw [hθ' u]
    exact (p.coord_name y (ι u)).trans (hwy ▸ hι.extend_apply _ _ u)
  · -- the same order on the edges of the boundary
    intro i j i' j' hi hj hbe hij
    obtain ⟨hf, hsub⟩ := mem_apexFaces_coned_iff.1 hbe
    obtain ⟨u, rfl⟩ := hmemι i (hsub (Finset.mem_insert_self _ _))
    obtain ⟨w, rfl⟩ := hmemι j (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    obtain rfl : κ u = i' := θ'.injective ((hθ' u).trans hi)
    obtain rfl : κ w = j' := θ'.injective ((hθ' w).trans hj)
    refine hlt u w ((hfull _).1 ?_) hij
    obtain ⟨r, hr, he⟩ := hf
    have he' : r.image θ = ({ι u, ι w} : Finset _).image θ :=
      (show r.image θ = _ from he).trans (by rw [Finset.image_insert, Finset.image_singleton])
    obtain rfl := Finset.image_injective θ.injective he'
    rw [Finset.image_insert, Finset.image_singleton]
    exact hr.resolve_left (Finset.insert_nonempty _ _).ne_empty
  · funext f
    exact (baseChain_apply C f).symm.trans (DFunLike.congr_fun hCb f)
  · funext f
    exact (baseChain_apply C' f).symm.trans (DFunLike.congr_fun (hzC'.symm.trans
      (congrArg (push θ') hχ')) f)
  · exact congrArg (v S ε) (funext fun a => funext fun b => hD a b)

end FieldTheoryResults.HQFTComparison

end
