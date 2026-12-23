import Canon.Lemmas.SharedLemmasB.Proofs.TriangulationIsotopy
import Canon.Lemmas.Checks.FareySet.IsotopyClass
import Canon.Lemmas.FareySet.FlipCover
import Canon.Lemmas.FareySet.FlipUnique
import Canon.Lemmas.FareySet.Holonomy
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.AlikeChain
import Canon.Lemmas.Links.Proofs.Surface.PuncturedTriangulation
import Canon.Lemmas.Links.Surface.FareyLift
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip

/-!
# Flips of ideal triangulations, on the surface and in the universal cover

An ideal triangulation of a marked surface, `Canon.IdealTriangulation`, consists of arcs on the
surface. The ideal triangulations `FareySet.IdealTriangulation` are isotopy classes, recorded by
the pairs of cusps of the universal cover which the lifts of the edges join. Here the first are
compared with the second: every triangulation of the marked surface has exactly one lift, every
isotopy class is the lift of a triangulation, two triangulations have the same lift exactly when
they are isotopic, and one is a flip of the other exactly when this is so for the lifts.

## Main definitions and results

* `Published.Links.Triangulation.IsLift`: the lift of a triangulation of a marked surface.
* `Published.Links.Triangulation.existsUnique_isLift`: it exists and is unique.
* `Published.Links.Triangulation.isIsotopic_iff`: isotopic triangulations are those with one lift.
* `Published.Links.Triangulation.isFlip_iff`: the two notions of flip agree.
* `Published.Links.Triangulation.exists_isLift_of_nonempty`: every isotopy class in the universal
  cover is a lift.
-/

open Filter Topology Set FareySet FareySet.IdealTriangulation
open scoped unitInterval

namespace Published.Links.Triangulation

variable {M : Canon.MarkedSurface} {G C X ι : Type*} [Group G] [CircularOrder C] [MulAction G C]
  [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → {x : M.carrier // x ∉ (M.marked : Set M.carrier)}} {cusp : C → Filter X} {n : ℕ}

/-- The ideal triangulation `L` on the Farey set of a punctured surface is the *lift* of the
ideal triangulation `T` of the marked surface: both have `n` edges, and the pairs of cusps with the
index `i` are those which are joined by a lift of the edge `i` of `T` to the universal cover. -/
structure IsLift (L : FareySet.IdealTriangulation G p cusp (Fin n))
    (T : Canon.IdealTriangulation M) : Prop where
  /-- The number of edges. -/
  numEdges_eq : T.numEdges = n
  /-- The pairs of cusps under an edge. -/
  label_eq_some_iff : ∀ (i : Fin T.numEdges) (a b : C),
    L.label s(a, b) = some (Fin.cast numEdges_eq i) ↔ Joins p cusp (fun t : I => T.edge i t) a b

/-- An ideal arc as a path. -/
theorem continuous_arc (a : Canon.IdealArc M) : Continuous fun t : I => a t :=
  a.continuousOn.comp_continuous continuous_subtype_val fun t => t.2

/-- The inside of an ideal arc. -/
theorem range_arc (f : ℝ → M.carrier) :
    range ((fun t : I => f t) ∘ toUnitInterval) = f '' Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.2, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩

/-- The edges of a triangulation of the marked surface with renamed edges. -/
theorem image_edgeSet_relabel (T : Canon.IdealTriangulation M) (e : Fin T.numEdges ≃ ι)
    (i : Fin T.numEdges) :
    Subtype.val '' ((toPunctured T).relabel e).edgeSet (e i) = (T.edge i).inner := by
  rw [(toPunctured T).relabel_edgeSet, image_edgeSet_toPunctured]

/-- The labels of the lift of the triangulation of the punctured surface. -/
theorem label_eq_some_iff_of_isGeometricLift {T : Canon.IdealTriangulation M}
    {e : Fin T.numEdges ≃ ι} {L : FareySet.IdealTriangulation G p cusp ι}
    (h : L.IsGeometricLift ((toPunctured T).relabel e)) (i : Fin T.numEdges) {f : ℝ → M.carrier}
    (hf : Continuous fun t : I => f t) (h0 : f 0 ∈ M.marked) (h1 : f 1 ∈ M.marked)
    (hinj : InjOn f (Ioo 0 1)) (hr : f '' Ioo 0 1 = (T.edge i).inner) (a b : C) :
    L.label s(a, b) = some (e i) ↔ Joins p cusp (fun t : I => f t) a b :=
  label_eq_some_iff_joins M.marked.finite_toSet h hf h0 h1
    (fun s t hst => Subtype.ext (hinj s.2 t.2 hst))
    (by rw [range_arc, hr, image_edgeSet_relabel]) a b

/-- The arcs of an isotopy of ideal arcs join the same cusps. -/
theorem joins_iff_of_family (L : FareySet.IdealTriangulation G p cusp ι) {H : I × ℝ → M.carrier}
    (hH : ContinuousOn H (univ ×ˢ Icc 0 1))
    (h : ∀ t, H (t, 0) ∈ M.marked ∧ H (t, 1) ∈ M.marked ∧ InjOn (fun s => H (t, s)) (Ioo 0 1) ∧
      MapsTo (fun s => H (t, s)) (Ioo 0 1) (M.marked : Set M.carrier)ᶜ) (a b : C) :
    Joins p cusp (fun s : I => H (0, s)) a b ↔ Joins p cusp (fun s : I => H (1, s)) a b := by
  have hc : Continuous fun q : I × I => H (q.1, q.2) :=
    hH.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun q => ⟨mem_univ _, q.2.2⟩
  have hc' : Continuous fun q : I × I => H (σ q.1, q.2) :=
    hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
  have key : ∀ {c d : C} {u}, IsLiftedArc p cusp (fun s : I => H (0, s)) u c d →
      ∃ w, IsLiftedArc p cusp (fun s : I => H (1, s)) w c d := fun hu =>
    exists_isLiftedArc_of_family L hc (fun t => (h t).1) (fun t => (h t).2.1)
      (fun t s => (h t).2.2.2 s.2) hu
  have key' : ∀ {c d : C} {u}, IsLiftedArc p cusp (fun s : I => H (1, s)) u c d →
      ∃ w, IsLiftedArc p cusp (fun s : I => H (0, s)) w c d := fun {c d u} hu => by
    have h' := exists_isLiftedArc_of_family L hc' (fun t => (h (σ t)).1) (fun t => (h (σ t)).2.1)
      (fun t s => (h (σ t)).2.2.2 s.2) (u := u) (a := c) (b := d)
      (by simpa only [unitInterval.symm_zero] using hu)
    simpa only [unitInterval.symm_one] using h'
  constructor
  · rintro ⟨u, hu | hu⟩
    · exact (key hu).imp fun _ => .inl
    · exact (key hu).imp fun _ => .inr
  · rintro ⟨u, hu | hu⟩
    · exact (key' hu).imp fun _ => .inl
    · exact (key' hu).imp fun _ => .inr

/-- The lift is that of the triangulation of the punctured surface. -/
theorem isLift_iff {L : FareySet.IdealTriangulation G p cusp (Fin n)}
    {T : Canon.IdealTriangulation M} :
    IsLift L T ↔
      ∃ h : T.numEdges = n, L.IsGeometricLift ((toPunctured T).relabel (finCongr h)) := by
  have back : ∀ {L : FareySet.IdealTriangulation G p cusp (Fin n)} (h : T.numEdges = n),
      L.IsGeometricLift ((toPunctured T).relabel (finCongr h)) → IsLift L T := fun h hL =>
    ⟨h, fun i a b => label_eq_some_iff_of_isGeometricLift hL i (continuous_arc (T.edge i))
      (T.edge i).zero_mem (T.edge i).one_mem (T.edge i).injOn rfl a b⟩
  refine ⟨fun ⟨h, hL⟩ => ⟨h, ?_⟩, fun ⟨h, hL⟩ => back h hL⟩
  obtain ⟨L₁, hL₁⟩ := exists_isGeometricLift L ((toPunctured T).relabel (finCongr h))
  have e : L.label = L₁.label := by
    funext s
    induction s using Sym2.ind with
    | _ a b =>
      refine Option.ext fun i => ?_
      obtain ⟨j, rfl⟩ : ∃ j : Fin T.numEdges, Fin.cast h j = i := ⟨Fin.cast h.symm i, by simp⟩
      exact (hL j a b).trans ((back h hL₁).label_eq_some_iff j a b).symm
  rwa [ext_label e]

/-- **Every ideal triangulation of the marked surface has exactly one lift** to any Farey set of
the punctured surface. -/
theorem existsUnique_isLift (L₀ : FareySet.IdealTriangulation G p cusp ι)
    (T : Canon.IdealTriangulation M) :
    ∃! L : FareySet.IdealTriangulation G p cusp (Fin T.numEdges), IsLift L T := by
  obtain ⟨L, hL⟩ := exists_isGeometricLift L₀ ((toPunctured T).relabel (finCongr rfl))
  refine ⟨L, isLift_iff.2 ⟨rfl, hL⟩, fun L' hL' => ?_⟩
  obtain ⟨_, h⟩ := isLift_iff.1 hL'
  exact h.unique hL

/-- **The Farey set.** If the surface without its marked points is connected, then an ideal
triangulation of the marked surface gives its universal cover with the Farey set, and has a lift. -/
theorem exists_isLift [ConnectedSpace {x : M.carrier // x ∉ (M.marked : Set M.carrier)}]
    (T : Canon.IdealTriangulation M) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (X : Type)
      (_ : TopologicalSpace X) (_ : MulAction G X) (_ : SimplyConnectedSpace X)
      (p : X → {x : M.carrier // x ∉ (M.marked : Set M.carrier)}) (cusp : C → Filter X)
      (L : FareySet.IdealTriangulation G p cusp (Fin T.numEdges)), IsLift L T := by
  obtain ⟨G, C, _, _, _, X, _, _, _, p, cusp, L, π, hπ, hL⟩ :=
    exists_lift_of_surface ((toPunctured T).relabel (finCongr rfl))
  exact ⟨G, C, _, _, _, X, _, _, _, p, cusp, L, isLift_iff.2 ⟨rfl, _, _, π, hπ, hL, fun _ => rfl⟩⟩

/-- A homeomorphism isotopic to the identity carries an ideal arc to an isotopic one. -/
theorem isIsotopic_of_image {φ : M.carrier ≃ₜ M.carrier}
    (hφ : Canon.MarkedSurface.IsIsotopicToId φ) {a b : Canon.IdealArc M}
    (h : φ '' a.inner = b.inner) : a.IsIsotopic b := by
  obtain ⟨F, hF, h0, h1, hfix⟩ := hφ
  have hinj : ∀ t x y, (F (t, x)).2 = (F (t, y)).2 → x = y := fun t x y e =>
    congrArg Prod.snd (F.injective (a₁ := (t, x)) (a₂ := (t, y))
      (Prod.ext ((hF (t, x)).trans (hF (t, y)).symm) e))
  refine ⟨fun q => (F (q.1, a q.2)).2, ?_, fun t => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (continuous_snd.comp F.continuous).comp_continuousOn (continuousOn_fst.prodMk
      (a.continuousOn.comp continuousOn_snd fun q hq => hq.2))
  · show (F (t, a 0)).2 ∈ M.marked
    rw [hfix t _ a.zero_mem]
    exact a.zero_mem
  · show (F (t, a 1)).2 ∈ M.marked
    rw [hfix t _ a.one_mem]
    exact a.one_mem
  · exact fun s hs r hr e => a.injOn hs hr (hinj t _ _ e)
  · intro s hs hmem
    refine a.notMem_marked s hs ?_
    have := hinj t _ _ (show (F (t, a s)).2 = (F (t, (F (t, a s)).2)).2 by rw [hfix t _ hmem])
    exact this ▸ hmem
  · simp only [h0]
    rfl
  · simp only [h1]
    rw [← h, Canon.IdealArc.inner, image_image]

/-- **Isotopic triangulations are those with one lift.** -/
theorem isIsotopic_iff {L L' : FareySet.IdealTriangulation G p cusp (Fin n)}
    {T T' : Canon.IdealTriangulation M} (hL : IsLift L T) (hL' : IsLift L' T') :
    T.IsIsotopic T' ↔ L = L' := by
  obtain ⟨h, hL⟩ := isLift_iff.1 hL
  obtain ⟨h', hL'⟩ := isLift_iff.1 hL'
  have key := Checks.FareySet.isIsotopic_iff_eq_reindex hL' hL (Equiv.refl _)
  have hk : ∀ k : T'.numEdges = T.numEdges, (finCongr h').symm.trans ((finCongr k).trans
      (finCongr h)) = Equiv.refl _ := fun k => Equiv.ext fun i => by simp
  have hr : L.reindex (Equiv.refl _) = L := ext_label (funext fun s => Option.map_id' (x := _))
  rw [SharedLemmasB.TriangulationIsotopy.isIsotopic_iff (e := finCongr h') (e' := finCongr h)
    (fun i => (image_edgeSet_relabel T' _ i).symm) fun i => (image_edgeSet_relabel T _ i).symm]
  simp only [hk]
  rw [exists_prop_of_true (h'.trans h.symm)]
  exact key.trans ⟨fun e => (e.trans hr).symm, fun e => (hr.trans e).symm⟩

/-- Isotopic edges lie under the same pairs of cusps. -/
theorem label_iff_of_isIsotopic {L L' : FareySet.IdealTriangulation G p cusp (Fin n)}
    {T T' : Canon.IdealTriangulation M} (hL : IsLift L T) (hL' : IsLift L' T')
    {i : Fin T.numEdges} {i' : Fin T'.numEdges} (h : (T.edge i).IsIsotopic (T'.edge i'))
    (s : Sym2 C) : L.label s = some (Fin.cast hL.numEdges_eq i) ↔
      L'.label s = some (Fin.cast hL'.numEdges_eq i') := by
  obtain ⟨_, hg⟩ := isLift_iff.1 hL
  obtain ⟨_, hg'⟩ := isLift_iff.1 hL'
  obtain ⟨H, hH, hHt, h0, h1⟩ := h
  have hc : ∀ t, Continuous fun s : I => H (t, s) := fun t =>
    hH.comp_continuous (continuous_const.prodMk continuous_subtype_val) fun s => ⟨mem_univ _, s.2⟩
  induction s using Sym2.ind with
  | _ a b =>
    exact (label_eq_some_iff_of_isGeometricLift hg i (hc 0) (hHt 0).1 (hHt 0).2.1 (hHt 0).2.2.1
      h0 a b).trans ((joins_iff_of_family L hH hHt a b).trans
      (label_eq_some_iff_of_isGeometricLift hg' i' (hc 1) (hHt 1).1 (hHt 1).2.1 (hHt 1).2.2.1
        h1 a b).symm)

/-- **Flips on the surface and in the universal cover agree.** Let `L` and `L'` be the lifts of the
ideal triangulations `T` and `T'` of a marked surface. Then `T'` is the flip of `T` at its edge `i`
in the sense of `Canon.IdealTriangulation.IsFlip` exactly when `L'` is the flip of `L` at this edge
in the sense of `FareySet.IdealTriangulation.IsFlip`. The second notion is there whenever the
surface without its marked points is connected (`exists_isLift`). -/
theorem isFlip_iff {L L' : FareySet.IdealTriangulation G p cusp (Fin n)}
    {T T' : Canon.IdealTriangulation M} (hL : IsLift L T) (hL' : IsLift L' T')
    (i : Fin T.numEdges) : T.IsFlip T' i ↔ L.IsFlip L' (Fin.cast hL.numEdges_eq i) := by
  have hn : T.numEdges = T'.numEdges := hL.numEdges_eq.trans hL'.numEdges_eq.symm
  constructor
  · rintro ⟨_, hni, φ, hφ, hj⟩
    refine ⟨fun e => hni ?_, fun s j hji => ?_⟩
    · obtain ⟨h, ψ, hψ, hedge⟩ := (isIsotopic_iff hL' hL).2 e.symm
      exact isIsotopic_of_image hψ (hedge i)
    · obtain ⟨k, rfl⟩ : ∃ k : Fin T.numEdges, Fin.cast hL.numEdges_eq k = j :=
        ⟨Fin.cast hL.numEdges_eq.symm j, by simp⟩
      exact label_iff_of_isIsotopic hL hL' (i' := Fin.cast hn k)
        (isIsotopic_of_image hφ (hj k fun e => hji (congrArg _ e))) s
  · intro hF
    refine ⟨hn, fun hiso => hF.1 ?_, ?_⟩
    · refine ext_label (funext fun s => Option.ext fun j => ?_)
      by_cases hji : j = Fin.cast hL.numEdges_eq i
      · subst hji
        exact label_iff_of_isIsotopic hL hL' hiso s
      · exact hF.2 s j hji
    · -- the exchange on the surface, followed by an isotopy to the second triangulation
      obtain ⟨h, m, mu, π, hπ, hLf, he⟩ := isLift_iff.1 hL
      obtain ⟨h', hg'⟩ := isLift_iff.1 hL'
      obtain ⟨mu', π', f₁, f₂, k₁, k₂, -, hi, hex, c1, c2, c3, c4, c5⟩ :=
        hF.exists_corner_map_lift mu π hπ.label_eq hπ.rotate hπ.surj hπ.eq_iff hLf
      have hg : L'.IsGeometricLift mu' := ⟨m, mu', π', ⟨c1, c2, c3, c4⟩, c5, fun _ => rfl⟩
      have hr : L'.reindex (Equiv.refl _) = L' :=
        ext_label (funext fun s => Option.map_id' (x := _))
      obtain ⟨k, hk, hedge⟩ :=
        (Checks.FareySet.isIsotopic_iff_eq_reindex hg hg' (Equiv.refl _)).2 hr.symm
      obtain ⟨φ, hφ, hφk⟩ := SharedLemmasB.TriangulationIsotopy.isotopicB_refl_iff.1 hk
      refine ⟨φ, hφ, fun j hji => ?_⟩
      have h₁ := image_edgeSet_relabel T (finCongr h) j
      have h₂ := image_edgeSet_relabel T' (finCongr h') (Fin.cast hn j)
      rw [← he, ← hex.2.2.2.1 _ (by rw [hi]; exact fun e => hji (by simpa using e))] at h₁
      have e : finCongr h' (Fin.cast hn j) = finCongr h j := by simp
      rw [← h₁, ← h₂, e, ← Equiv.refl_apply (finCongr h j), ← hedge, image_image, image_image]
      exact image_congr fun x _ => hφk x

/-- An edge whose lifts can be exchanged lies between two different faces. -/
theorem isFlippable_of_isFlip {L L' : FareySet.IdealTriangulation G p cusp (Fin n)}
    {T : Canon.IdealTriangulation M} (hL : IsLift L T) {i : Fin T.numEdges}
    (h : L.IsFlip L' (Fin.cast hL.numEdges_eq i)) : T.gluing.IsFlippable i := by
  obtain ⟨hn, hg⟩ := isLift_iff.1 hL
  obtain ⟨L₁, mu, π, hmu, hπ, hLf⟩ :=
    exists_hasFaceLifts L ((toPunctured T).relabel (finCongr hn))
  obtain rfl : L₁ = L := by
    refine IsGeometricLift.unique ⟨_, mu, π, hπ, hLf, fun e => ?_⟩ hg
    rcases hmu with rfl | rfl
    exacts [rfl, Surface.IdealTriangulation.mirrored_edgeSet _ e]
  obtain ⟨_, _, f₁, f₂, k₁, k₂, hne, hi, hex, -⟩ :=
    h.exists_corner_map_lift mu π hπ.label_eq hπ.rotate hπ.surj hπ.eq_iff hLf
  have hi' := hex.2.1.symm.trans hi
  have key : ∀ f k, mu.side f k = Fin.cast hL.numEdges_eq i → ∃ k, T.gluing.side f k = i := by
    intro f k hk
    rcases hmu with rfl | rfl
    · exact ⟨k, (finCongr hn).injective hk⟩
    · exact ⟨-k, (finCongr hn).injective hk⟩
  exact ⟨f₁, f₂, hne, key _ _ hi, key _ _ hi'⟩

/-- The flips of the lift are lifts. -/
theorem exists_isLift_of_isFlip {L L' : FareySet.IdealTriangulation G p cusp (Fin n)}
    {T : Canon.IdealTriangulation M} (hL : IsLift L T) {j : Fin n} (h : L.IsFlip L' j) :
    ∃ T' : Canon.IdealTriangulation M, IsLift L' T' := by
  have := L.isFareyAction
  obtain ⟨i, rfl⟩ : ∃ i : Fin T.numEdges, Fin.cast hL.numEdges_eq i = j :=
    ⟨Fin.cast hL.numEdges_eq.symm j, by simp⟩
  obtain ⟨T', hT'⟩ := T.exists_isFlip i (isFlippable_of_isFlip hL h)
  have hn : T'.numEdges = n := hT'.1.symm.trans hL.numEdges_eq
  obtain ⟨L'', hL''⟩ := exists_isGeometricLift L ((toPunctured T').relabel (finCongr hn))
  have hL₂ : IsLift L'' T' := isLift_iff.2 ⟨hn, hL''⟩
  exact ⟨T', h.unique ((isFlip_iff hL hL₂ i).1 hT') ▸ hL₂⟩

/-- The triangulation with its edges in another order: the edge `i` is the edge `α i` of `T`. -/
def permute (T : Canon.IdealTriangulation M) (α : Equiv.Perm (Fin T.numEdges)) :
    Canon.IdealTriangulation M where
  __ := T
  edge i := T.edge (α i)
  side f k := α.symm (T.side f k)
  face_side f k := by
    rw [α.apply_symm_apply]
    exact T.face_side f k
  edge_disjoint i j h := T.edge_disjoint (α.injective.ne h)
  edge_face_disjoint i f := T.edge_face_disjoint (α i) f
  cover x := (T.cover x).imp_right (Or.imp_left fun ⟨i, hi⟩ =>
    ⟨α.symm i, by rwa [α.apply_symm_apply]⟩)
  ncard_boundary i h := by
    simp only [α.symm_apply_eq]
    exact T.ncard_boundary (α i) h
  ncard_interior i h := by
    simp only [α.symm_apply_eq]
    exact T.ncard_interior (α i) h

/-- **Every ideal triangulation of the universal cover is a lift**, if the marked surface has an
ideal triangulation at all. -/
theorem exists_isLift_of_nonempty (T₀ : Canon.IdealTriangulation M)
    (L : FareySet.IdealTriangulation G p cusp (Fin n)) :
    ∃ T : Canon.IdealTriangulation M, IsLift L T := by
  have := L.isFareyAction
  obtain ⟨L₀, hL₀, -⟩ := existsUnique_isLift L T₀
  obtain ⟨-, ν, -⟩ :=
    GarsideBaxter.DonaldsonThomas.exists_equiv_label_eq L₀ L.isLabelling L.exists_label_eq
  obtain rfl : T₀.numEdges = n := by simpa using Fintype.card_congr ν
  obtain ⟨α, hα⟩ := exists_reflTransGen_isFlip L₀ L
  have key : ∀ {L₁}, Relation.ReflTransGen (fun U U' => ∃ i, U.IsFlip U' i) L₀ L₁ →
      ∃ T : Canon.IdealTriangulation M, IsLift L₁ T := by
    intro L₁ h
    induction h with
    | refl => exact ⟨T₀, hL₀⟩
    | tail _ h ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨i, hi⟩ := h
      exact exists_isLift_of_isFlip hT hi
  obtain ⟨T, hn, hT⟩ := key hα
  refine ⟨permute T ((finCongr hn).trans (α.symm.trans (finCongr hn).symm)), hn, fun i a b => ?_⟩
  refine Iff.trans ?_ (hT (Fin.cast hn.symm (α.symm (Fin.cast hn i))) a b)
  exact (Option.map_injective α.symm.injective).eq_iff.symm

end Published.Links.Triangulation
