import Canon.Lemmas.Geometry.Hyperbolic.Graph.PathFamily

/-!
# A curve graph retracted from a graph of arcs is seventeen-centred

The passage from slim arc families to the curve graph: curves sit in the joint graph of arcs and
curves as `2`-quasigeodesics, and the retraction turns a centre within `9` into one within `17`.
-/

namespace SimpleGraph

variable {V W : Type*} {A : SimpleGraph V} {CG : SimpleGraph W} {M : V → W → Prop} {r : V → W}
  {P : V → V → Set V}

/-- A graph receiving a `2`-Lipschitz map from a connected graph, each of whose vertices is
equal or adjacent to the image of a vertex, is connected. -/
theorem connected_of_retraction (hA : A.Connected)
    (hlip : ∀ a b, A.Adj a b → CG.edist (r a) (r b) ≤ 2)
    (hmissed : ∀ c, ∃ a, M a c) (hret : ∀ a c, M a c → r a = c ∨ CG.Adj (r a) c) :
    CG.Connected := by
  have hr : ∀ a b, CG.Reachable (r a) (r b) := by
    intro a b
    obtain ⟨p⟩ := hA.preconnected a b
    induction p with
    | nil => exact Reachable.refl _
    | cons h _ ih =>
      refine (reachable_of_edist_ne_top fun htop => ?_).trans ih
      simpa [htop] using hlip _ _ h
  have hnear : ∀ c, ∃ a, CG.Reachable (r a) c := fun c => by
    obtain ⟨a, ha⟩ := hmissed c
    rcases hret a c ha with h | h
    · exact ⟨a, h ▸ Reachable.refl _⟩
    · exact ⟨a, h.reachable⟩
  have := hA.nonempty
  refine (connected_iff _).mpr ⟨fun c d => ?_, ‹Nonempty V›.map r⟩
  obtain ⟨a, ha⟩ := hnear c
  obtain ⟨b, hb⟩ := hnear d
  exact (ha.symm.trans (hr a b)).trans hb

/-- The graph criterion behind uniform hyperbolicity of curve graphs: given arcs, curves, the
relation of missing, a retraction and a slim, centred, subpath-stable family on arcs, every
geodesic triangle of the curve graph has a vertex within `17` of each side. -/
theorem exists_centre_le_seventeen (hA : A.Connected)
    (hlip : ∀ a b, A.Adj a b → CG.edist (r a) (r b) ≤ 2)
    (hret : ∀ a c, M a c → r a = c ∨ CG.Adj (r a) c)
    (hmissed : ∀ c, ∃ a, M a c) (hcommon : ∀ c d, CG.Adj c d → ∃ a, M a c ∧ M a d)
    (hfin : ∀ a b, (P a b).Finite)
    (hadj : ∀ a b, a = b ∨ A.Adj a b → P a b ⊆ {a, b})
    (hmiss : ∀ a b c, M a c → M b c → ∀ f ∈ P a b, M f c)
    (htri : ∀ a b d, ∀ f ∈ P a b, ∃ g ∈ P a d ∪ P d b, f = g ∨ A.Adj f g)
    (hcen : ∀ a b d, ∃ f ∈ P a b, ∃ g ∈ P a d, ∃ h ∈ P b d,
      (f = g ∨ A.Adj f g) ∧ (f = h ∨ A.Adj f h))
    (hsub : ∀ K, 4 ≤ K → ∀ a b, ∀ f ∈ P a b, ∀ D : V → V → ℕ, (∀ u, D u u = 0) →
      (∀ u v, D u v = D v u) → (∀ u v w, D u w ≤ D u v + D v w) →
      (∀ u v, A.Adj u v → D u v ≤ 1) → ∃ a' b', f ∈ P a' b' ∧
        ((a' = a ∧ D f a ≤ K) ∨ (a' ∈ P a b ∧ D f a' = K)) ∧
        ((b' = b ∧ D f b ≤ K) ∨ (b' ∈ P a b ∧ D f b' = K)))
    {x y z : W} (p : CG.Walk x y) (q : CG.Walk x z) (s : CG.Walk y z)
    (hp : p.length = CG.dist x y) (hq : q.length = CG.dist x z) (hs : s.length = CG.dist y z) :
    ∃ c, (∃ u ∈ p.support, CG.dist c u ≤ 17) ∧ (∃ v ∈ q.support, CG.dist c v ≤ 17) ∧
      ∃ w ∈ s.support, CG.dist c w ≤ 17 := by
  have hC := connected_of_retraction hA hlip hmissed hret
  -- The joint graph of arcs and curves.
  let J : SimpleGraph (V ⊕ W) :=
    { Adj := fun u v => match u, v with
        | .inl a, .inl b => A.Adj a b
        | .inr c, .inr d => CG.Adj c d
        | .inl a, .inr c => M a c
        | .inr c, .inl a => M a c
      symm := ⟨fun u v h => by
        rcases u with a | c <;> rcases v with b | d
        exacts [A.adj_symm h, h, h, CG.adj_symm h]⟩
      loopless := ⟨fun u h => by
        rcases u with a | c
        exacts [A.loopless.irrefl a h, CG.loopless.irrefl c h]⟩ }
  let fA : A →g J := ⟨Sum.inl, id⟩
  let fC : CG →g J := ⟨Sum.inr, id⟩
  have hJ : J.Connected := by
    have := hA.nonempty
    refine (connected_iff _).mpr ⟨?_, ⟨.inl (Classical.arbitrary V)⟩⟩
    have hreach : ∀ u, J.Reachable u (.inl (Classical.arbitrary V)) := by
      rintro (a | c)
      · exact (hA.preconnected a _).map fA
      · obtain ⟨a, ha⟩ := hmissed c
        exact (Adj.reachable (show J.Adj (.inr c) (.inl a) from ha)).trans
          ((hA.preconnected a _).map fA)
    exact fun u v => (hreach u).trans (hreach v).symm
  have hone : ∀ a b : V, (a = b ∨ A.Adj a b) → J.dist (.inl a) (.inl b) ≤ 1 := by
    rintro a b (rfl | h)
    · simp
    · exact (dist_eq_one_iff_adj.mpr (show J.Adj (.inl a) (.inl b) from h)).le
  have hone' : ∀ a b : V, J.dist (.inl a) (.inl b) ≤ 1 → a = b ∨ A.Adj a b := by
    intro a b h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
    · exact Or.inl (Sum.inl.inj (hJ.dist_eq_zero_iff.mp h))
    · exact Or.inr (show J.Adj (.inl a) (.inl b) from dist_eq_one_iff_adj.mp h)
  -- The retraction loses a factor two, one less when the walk ends on a curve.
  have hρ : ∀ {u v : V ⊕ W} (w : J.Walk u v),
      CG.dist (Sum.elim r id u) (Sum.elim r id v) ≤ 2 * w.length ∧
        ((∃ a, u = .inl a) → (∃ c, v = .inr c) →
          CG.dist (Sum.elim r id u) (Sum.elim r id v) + 1 ≤ 2 * w.length) := by
    intro u v w
    induction w with
    | nil => exact ⟨by simp, fun ⟨a, ha⟩ ⟨c, hc⟩ => by simp [ha] at hc⟩
    | @cons u v z h w ih =>
      have htr : CG.dist (Sum.elim r id u) (Sum.elim r id z) ≤ _ :=
        hC.dist_triangle (v := Sum.elim r id v)
      have hM : ∀ a c, M a c → CG.dist (r a) c ≤ 1 := fun a c hac => by
        rcases hret a c hac with h | h
        · simp [h]
        · exact (dist_eq_one_iff_adj.mpr h).le
      have hstep : CG.dist (Sum.elim r id u) (Sum.elim r id v) ≤ 2 ∧
          ((∃ c, v = .inr c) → CG.dist (Sum.elim r id u) (Sum.elim r id v) ≤ 1) := by
        rcases u with a | c <;> rcases v with b | d
        · refine ⟨?_, fun ⟨e, he⟩ => by simp at he⟩
          exact ENat.toNat_le_of_le_natCast (hlip a b h)
        · exact ⟨(hM a d h).trans (by norm_num), fun _ => hM a d h⟩
        · have : CG.dist c (r b) ≤ 1 := by rw [dist_comm]; exact hM b c h
          exact ⟨this.trans (by norm_num), fun _ => this⟩
        · have : CG.dist c d ≤ 1 := (dist_eq_one_iff_adj.mpr (show CG.Adj c d from h)).le
          exact ⟨this.trans (by norm_num), fun _ => this⟩
      simp only [Walk.length_cons]
      refine ⟨by omega, fun hu hz => ?_⟩
      rcases v with b | d
      · have := ih.2 ⟨b, rfl⟩ hz
        omega
      · have := hstep.2 ⟨d, rfl⟩
        omega
  -- Members of a family of arcs at the ends of a side are within `8` of that side.
  have hclose : ∀ {u v : W} (g : CG.Walk u v), g.length = CG.dist u v → ∀ {a b : V}, M a u → M b v →
      ∀ f ∈ P a b, ∃ e ∈ g.support, J.dist (.inl f) (.inr e) ≤ 8 := by
    intro u v g hg a b ha hb f hf
    obtain ⟨e, he, hfe⟩ := exists_dist_le_eight J hJ hfin (fun a b h => hadj a b (hone' a b h))
      hmiss (fun a b d f hf => by
        obtain ⟨g, hg, h⟩ := htri a b d f hf
        exact ⟨g, hg, hone f g h⟩)
      (fun K hK a b f hf => hsub K hK a b f hf (fun u v => J.dist (.inl u) (.inl v))
        (fun _ => dist_self) (fun _ _ => dist_comm) (fun _ _ _ => hJ.dist_triangle)
        fun u v h => hone u v (Or.inr h))
      hcommon (dist_eq_one_iff_adj.mpr (show J.Adj (.inl a) (.inr u) from ha)).le
      (dist_eq_one_iff_adj.mpr (show J.Adj (.inl b) (.inr v) from hb)).le (g.map fC)
      (fun i j hij hj => by
        rw [Walk.length_map] at hj
        obtain ⟨w, hw⟩ := hJ.exists_walk_length_eq_dist ((g.map fC).getVert i)
          ((g.map fC).getVert j)
        have := (hρ w).1
        rw [← hw, ← g.dist_getVert_getVert_of_length_eq_dist hg hC hij hj]
        simpa [fC] using this)
      hf
    rw [Walk.support_map, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact ⟨e', he', hfe⟩
  obtain ⟨a, ha⟩ := hmissed x
  obtain ⟨b, hb⟩ := hmissed y
  obtain ⟨d, hd⟩ := hmissed z
  obtain ⟨f, hf, g, hg, h, hh, hfg, hfh⟩ := hcen a b d
  have hfinal : ∀ {e : W}, J.dist (.inl f) (.inr e) ≤ 9 → CG.dist (r f) e ≤ 17 := by
    intro e he
    obtain ⟨w, hw⟩ := hJ.exists_walk_length_eq_dist (Sum.inl f) (Sum.inr e)
    have : CG.dist (r f) e + 1 ≤ 2 * w.length := (hρ w).2 ⟨f, rfl⟩ ⟨e, rfl⟩
    omega
  obtain ⟨u, hu, hfu⟩ := hclose p hp ha hb f hf
  obtain ⟨v, hv, hgv⟩ := hclose q hq ha hd g hg
  obtain ⟨w, hw, hhw⟩ := hclose s hs hb hd h hh
  refine ⟨r f, ⟨u, hu, hfinal (by omega)⟩, ⟨v, hv, hfinal ?_⟩, ⟨w, hw, hfinal ?_⟩⟩
  · linarith [hone f g hfg, hJ.dist_triangle (u := .inl f) (v := .inl g) (w := .inr v)]
  · linarith [hone f h hfh, hJ.dist_triangle (u := .inl f) (v := .inl h) (w := .inr w)]

end SimpleGraph
