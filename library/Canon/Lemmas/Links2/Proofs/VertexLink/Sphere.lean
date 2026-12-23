/-
The link of a vertex of a quasi-regular triangulation in the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.GluedTetrahedra.FacePairing
import Canon.Lemmas.Links3.Surface.FlagSurfacePart
import Canon.Lemmas.SpineCalculus.QuasiRegular.VertexSphere
import Canon.Published2.VertexLink

/-!
# Vertex links of quasi-regular triangulations

The proofs record the link of a vertex `p` of a quasi-regular triangulation by incidences: its
triangles are the tetrahedra at `p`, its edges the faces at `p` and its vertices the edges at `p`.
Officially the link is the surface whose flags are the flags of the triangulation at `p`.
Its cells are the tetrahedra, faces and edges at `p`, with the same incidences.

## Main results

* `Published2.Links.VertexLink.triangleEquiv`, `Published2.Links.VertexLink.edgeEquiv`,
  `Published2.Links.VertexLink.vertexEquiv`: the cells of the official link are those of the proofs.
* `Published2.Links.VertexLink.mem_sides_vertexSphere`,
  `Published2.Links.VertexLink.mem_ends_vertexSphere`: the incidences are the same.
* `Published2.Links.VertexLink.isConnected_link`, `Published2.Links.VertexLink.eulerChar_link`: the
  official link is a sphere.
-/

open TuraevViro SpineCalculus Equiv

noncomputable section

namespace Published2.Links.VertexLink

open Published2.FacePairing (facePairing)
open Published2.VertexLink (FlagAt link)
open GluingFlag (Flag adjacent)

section Cells

variable {τ : Type*} {g : TetrahedralGluing τ} {v : g.space}

/-- Two flags at a vertex lie in one cell of its link exactly when they are joined by the
involutions of the triangulation that keep the vertex and the simplex over this cell. -/
theorem cellOf_eq_iff {i : Fin 3} {F G : FlagAt g v} :
    (link g v).cellOf i F = (link g v).cellOf i G ↔
      GluingFlag.Cell.mk g {0, i.succ}ᶜ F.1 = GluingFlag.Cell.mk g {0, i.succ}ᶜ G.1 := by
  constructor
  · refine Published3.FlagSurface.eq_of_cellOf_eq (f := fun F : FlagAt g v =>
      GluingFlag.Cell.mk g {0, i.succ}ᶜ F.1) fun j hj F => GluingFlag.Cell.mk_adjacent ?_ F.1
    simpa [Fin.succ_ne_zero] using hj
  · intro h
    have := GluingFlag.eq_of_mk_eq (f := fun F' : Flag τ => ∀ hF' : g.vertex F'.1 (F'.2 0) = v,
      (link g v).cellOf i ⟨F', hF'⟩ = (link g v).cellOf i F) ?_ h
    · exact (this.mp (fun _ => rfl) G.2).symm
    · intro j hj F'
      obtain ⟨hj0, hji⟩ : j ≠ 0 ∧ j ≠ i.succ := by simpa [not_or] using hj
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj0
      have hv : g.vertex (adjacent g k.succ F').1 ((adjacent g k.succ F').2 0) =
          g.vertex F'.1 (F'.2 0) :=
        GluingFlag.vertex_eq_iff.2 (GluingFlag.Cell.mk_adjacent (Fin.succ_ne_zero k) F')
      have hk (h : g.vertex F'.1 (F'.2 0) = v) :
          (link g v).cellOf i ⟨adjacent g k.succ F', hv.trans h⟩ =
            (link g v).cellOf i ⟨F', h⟩ :=
        Published3.FlagSurface.cellOf_switch (S := link g v)
          (fun h => hji (congrArg Fin.succ h)) ⟨F', h⟩
      exact propext ⟨fun h hF => (hk hF).symm.trans (h (hv.trans hF)),
        fun h hF => (hk (hv.symm.trans hF)).trans (h (hv.symm.trans hF))⟩

/-- The bijection from the cells of a link to the values of a function on its flags, given that it
takes every value, and the same value on two flags exactly when they lie in one cell. -/
def cellEquiv {i : Fin 3} {α : Type*} (f : FlagAt g v → α) (hf : f.Surjective)
    (h : ∀ {F G}, f F = f G ↔ (link g v).cellOf i F = (link g v).cellOf i G) :
    (link g v).Cell i ≃ α :=
  Equiv.ofBijective (Quotient.lift f fun _ _ hF => h.2 (Quotient.sound hF))
    ⟨Quotient.ind₂ fun _ _ hF => h.1 hF, fun a => (hf a).imp' Quotient.mk'' fun _ hF => hF⟩

end Cells

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)

/-- Corners of tetrahedra are one vertex of the gluing exactly when they are one point. -/
theorem vertex_eq_iff {t u : T.Tet} {a b : Fin 4} :
    (facePairing T).vertex t a = (facePairing T).vertex u b ↔
      cornerPoint hT t a = cornerPoint hT u b := by
  rw [← FacePairing.pairedGluing_eq]
  exact (pairedMap_bijective hT.1).injective.eq_iff.symm

/-- The involutions that keep the vertex of a flag keep its point. -/
theorem cornerPoint_adjacent {j : Fin 4} (hj : j ≠ 0) (F : Flag T.Tet) :
    cornerPoint hT (adjacent (facePairing T) j F).1 ((adjacent (facePairing T) j F).2 0) =
      cornerPoint hT F.1 (F.2 0) :=
  (vertex_eq_iff hT).1 (GluingFlag.vertex_eq_iff.2 (GluingFlag.Cell.mk_adjacent hj F))

/-- The last involution leads from the side under a flag to the side glued to it. -/
theorem side_adjacent (F : Flag T.Tet) :
    ((adjacent (facePairing T) 3 F).1, (adjacent (facePairing T) 3 F).2 3) =
      otherSide T (F.1, F.2 3) :=
  Prod.ext rfl ((facePairing T).vertexMap_self (F.1, F.2 3))

/-- A flag is joined to the flag across the triangle opposite to any vertex that its edge does not
contain, by the involutions that keep its vertex and its edge. -/
theorem mk_cross_edge {g : TetrahedralGluing T.Tet} (F : Flag T.Tet) {a : Fin 4} (h0 : F.2 0 ≠ a)
    (h1 : F.2 1 ≠ a) : GluingFlag.Cell.mk g {0, 1}ᶜ
      ((g.partner (F.1, a)).1, g.vertexMap (F.1, a) * F.2) = GluingFlag.Cell.mk g {0, 1}ᶜ F := by
  obtain ⟨t, σ⟩ := F
  obtain ⟨i, rfl⟩ := σ.surjective a
  have hi : i = 2 ∨ i = 3 := by
    have : ∀ i : Fin 4, 0 ≠ i → 1 ≠ i → i = 2 ∨ i = 3 := by decide
    exact this i (fun h => h0 (congrArg σ h)) fun h => h1 (congrArg σ h)
  refine GluingFlag.Cell.mk_cross (by decide) (fun t σ => ?_) t σ
  obtain rfl | rfl := hi
  · exact GluingFlag.Cell.mk_swap (j := 2) (by decide) (by decide) t σ
  · rw [swap_self]
    rfl

/-- Flags at one point with the same edge are joined by the involutions that keep both. -/
theorem mk_eq_of_edge {F G : Flag T.Tet}
    (hp : cornerPoint hT F.1 (F.2 0) = cornerPoint hT G.1 (G.2 0))
    (he : edgeOf T F.1 (F.2 0) (F.2 1) = edgeOf T G.1 (G.2 0) (G.2 1)) :
    GluingFlag.Cell.mk (facePairing T) {0, 1}ᶜ F =
      GluingFlag.Cell.mk (facePairing T) {0, 1}ᶜ G := by
  let S : T.Tet × TetEdge → Prop := fun x => ∀ F' : Flag T.Tet, F'.1 = x.1 →
    x.2.1 = {F'.2 0, F'.2 1} → cornerPoint hT F'.1 (F'.2 0) = cornerPoint hT F.1 (F.2 0) →
      GluingFlag.Cell.mk (facePairing T) {0, 1}ᶜ F' = GluingFlag.Cell.mk (facePairing T) {0, 1}ᶜ F
  have key (z : T.Tet × Fin 4) (s s' : TetEdge) (hz : z.2 ∉ s.1)
      (hs : s'.1 = s.1.image (sideGluing T z)) (h : S ((otherSide T z).1, s')) : S (z.1, s) := by
    rintro ⟨t, σ⟩ rfl h₂ h₃
    dsimp only at h₂ h₃
    rw [h₂, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rw [← mk_cross_edge (z.1, σ) (Ne.symm hz.1) (Ne.symm hz.2), ← FacePairing.sideGluing_eq]
    refine h _ rfl ?_ ((cornerPoint_sideGluing hT z (Ne.symm hz.1)).trans h₃)
    simp [hs, h₂]
  have hS (x y) (h : T.EdgeStep x y) : S x ↔ S y := by
    obtain ⟨t, s⟩ := x
    obtain ⟨u, s'⟩ := y
    obtain ⟨f, rfl, hns, rfl, hs'⟩ := h
    dsimp only at hns hs'
    refine ⟨fun h => key (T.side (f, true)) s' s ?_ ?_ (by rwa [otherSide_second]),
      fun h => key (T.side (f, false)) s s' hns (by rw [hs', sideGluing_first])
        (by rwa [otherSide_first])⟩
    · simpa [hs', ← T.perm_apex f] using hns
    · simp [hs', Finset.image_image]
  rw [edgeOf_eq (F.2.injective.ne (by decide)), edgeOf_eq (G.2.injective.ne (by decide))] at he
  refine ((QuotInvariant.iff_of_mk_eq hS he).1 ?_ G rfl rfl hp.symm).symm
  rintro ⟨t, σ⟩ rfl h₂ h₃
  change ({F.2 0, F.2 1} : Finset (Fin 4)) = {σ 0, σ 1} at h₂
  have h0 : σ 0 = F.2 0 := cornerPoint_injective hT _ h₃
  have h1 : σ 1 = F.2 1 := by
    have h : σ 1 ∈ ({F.2 0, F.2 1} : Finset (Fin 4)) := by simp [h₂]
    simpa [← h0] using h
  obtain ⟨π, rfl⟩ : ∃ π, σ = F.2 * π := ⟨F.2⁻¹ * σ, by simp⟩
  refine GluingFlag.Cell.mk_mul F.1 F.2 π ?_
  have : ∀ π : Perm (Fin 4), π 0 = 0 → π 1 = 1 → ∀ i ∉ ({0, 1}ᶜ : Set (Fin 4)), ∀ k ≤ i,
      π k ≤ i := by
    simp
    decide
  exact this π (F.2.injective h0) (F.2.injective h1)

/-- Flags at one point with the same face are joined by the involutions that keep both. -/
theorem mk_eq_of_face {F G : Flag T.Tet}
    (hp : cornerPoint hT F.1 (F.2 0) = cornerPoint hT G.1 (G.2 0))
    (hf : (T.side.symm (F.1, F.2 3)).1 = (T.side.symm (G.1, G.2 3)).1) :
    GluingFlag.Cell.mk (facePairing T) {0, 2}ᶜ F =
      GluingFlag.Cell.mk (facePairing T) {0, 2}ᶜ G := by
  have key {F : Flag T.Tet} (hp : cornerPoint hT F.1 (F.2 0) = cornerPoint hT G.1 (G.2 0))
      (h : (F.1, F.2 3) = (G.1, G.2 3)) :
      GluingFlag.Cell.mk (facePairing T) {0, 2}ᶜ F =
        GluingFlag.Cell.mk (facePairing T) {0, 2}ᶜ G := by
    obtain ⟨t, σ⟩ := F
    obtain ⟨rfl, h3⟩ := Prod.mk.inj h
    obtain ⟨π, rfl⟩ : ∃ π, σ = G.2 * π := ⟨G.2⁻¹ * σ, by simp⟩
    refine GluingFlag.Cell.mk_mul G.1 G.2 π ?_
    have : ∀ π : Perm (Fin 4), π 0 = 0 → π 3 = 3 → ∀ i ∉ ({0, 2}ᶜ : Set (Fin 4)), ∀ k ≤ i,
        π k ≤ i := by
      simp
      decide
    exact this π (G.2.injective (cornerPoint_injective hT _ hp)) (G.2.injective h3)
  by_cases h : (F.1, F.2 3) = (G.1, G.2 3)
  · exact key hp h
  · rw [← GluingFlag.Cell.mk_adjacent (g := facePairing T) (j := 3) (by decide) F]
    refine key ((cornerPoint_adjacent hT (by decide) F).trans hp) ?_
    have h2 : (T.side.symm (G.1, G.2 3)).2 = !(T.side.symm (F.1, F.2 3)).2 :=
      Bool.eq_not.2 fun h2 => h (T.side.symm.injective (Prod.ext hf h2.symm))
    rw [side_adjacent, otherSide, hf, ← h2, Prod.mk.eta, apply_symm_apply]

variable (t₀ : T.Tet) (a₀ : Fin 4)

/-- The flags of the triangulation at a corner of a tetrahedron. -/
abbrev FlagAtCorner : Type _ := FlagAt (facePairing T) ((facePairing T).vertex t₀ a₀)

variable {t₀ a₀}

/-- The vertex of a flag at a corner is the point of this corner. -/
theorem cornerPoint_flag (F : FlagAtCorner t₀ a₀) :
    cornerPoint hT F.1.1 (F.1.2 0) = cornerPoint hT t₀ a₀ :=
  (vertex_eq_iff hT).1 F.2

/-- The tetrahedron of a flag at a corner, as a tetrahedron at its point. -/
def starTet (F : FlagAtCorner t₀ a₀) : StarTet hT (cornerPoint hT t₀ a₀) :=
  ⟨F.1.1, F.1.2 0, cornerPoint_flag hT F⟩

/-- The face of a flag at a corner, as a face at its point. -/
def starFace (F : FlagAtCorner t₀ a₀) : StarFace hT (cornerPoint hT t₀ a₀) :=
  coneFace (cornerPoint_flag hT F) (F.1.2.injective.ne (by decide : (0 : Fin 4) ≠ 3))

/-- The edge of a flag at a corner, as an edge at its point. -/
def starEdge (F : FlagAtCorner t₀ a₀) : StarEdge hT (cornerPoint hT t₀ a₀) :=
  coneEdge (cornerPoint_flag hT F) (F.1.2.injective.ne (by decide : (0 : Fin 4) ≠ 1))

/-- Flags at a corner lie in one triangle of the link exactly when they have one tetrahedron. -/
theorem starTet_eq_iff {F G : FlagAtCorner t₀ a₀} : starTet hT F = starTet hT G ↔
    (link (facePairing T) _).cellOf 2 F = (link (facePairing T) _).cellOf 2 G := by
  obtain ⟨⟨t, σ⟩, hF⟩ := F
  obtain ⟨⟨u, σ'⟩, hG⟩ := G
  rw [cellOf_eq_iff, Subtype.ext_iff]
  constructor
  · rintro rfl
    exact GluingFlag.Cell.mk_eq_of_vertex (by decide) (by decide) t
      (cornerPoint_injective hT t ((vertex_eq_iff hT).1 (hF.trans hG.symm)))
  · refine GluingFlag.eq_of_mk_eq (f := Prod.fst) fun j hj F => ?_
    rw [GluingFlag.adjacent_of_ne fun h => hj (.inr h)]

/-- Flags at a corner lie in one edge of the link exactly when they have one face. -/
theorem starFace_eq_iff {F G : FlagAtCorner t₀ a₀} : starFace hT F = starFace hT G ↔
    (link (facePairing T) _).cellOf 1 F = (link (facePairing T) _).cellOf 1 G := by
  rw [cellOf_eq_iff, Subtype.ext_iff]
  refine ⟨mk_eq_of_face hT ((cornerPoint_flag hT F).trans (cornerPoint_flag hT G).symm), ?_⟩
  refine GluingFlag.eq_of_mk_eq (f := fun F : Flag T.Tet => (T.side.symm (F.1, F.2 3)).1) ?_
  intro j hj F
  have key : ∀ j : Fin 4, ¬(j = 0 ∨ j = 2) → j = 1 ∨ j = 3 := by decide
  obtain rfl | rfl := key j hj
  · rfl
  · simp [side_adjacent, otherSide]

/-- Flags at a corner lie at one vertex of the link exactly when they have one edge. -/
theorem starEdge_eq_iff {F G : FlagAtCorner t₀ a₀} : starEdge hT F = starEdge hT G ↔
    (link (facePairing T) _).cellOf 0 F = (link (facePairing T) _).cellOf 0 G := by
  rw [cellOf_eq_iff, Subtype.ext_iff]
  refine ⟨mk_eq_of_edge hT ((cornerPoint_flag hT F).trans (cornerPoint_flag hT G).symm), ?_⟩
  refine GluingFlag.eq_of_mk_eq (f := fun F : Flag T.Tet => edgeOf T F.1 (F.2 0) (F.2 1)) ?_
  intro j hj F
  have key : ∀ j : Fin 4, ¬(j = 0 ∨ j = 1) → j = 2 ∨ j = 3 := by decide
  obtain rfl | rfl := key j hj
  · rfl
  · rw [← edgeOf_sideGluing (F.1, F.2 3) (F.2.injective.ne (by decide))
      (F.2.injective.ne (by decide)) (F.2.injective.ne (by decide)), FacePairing.sideGluing_eq]
    rfl

/-- Three different corners of a tetrahedron are the first, second and last of an ordering. -/
theorem exists_perm_eq : ∀ a b i : Fin 4, a ≠ b → a ≠ i → b ≠ i →
    ∃ σ : Perm (Fin 4), σ 0 = a ∧ σ 1 = b ∧ σ 3 = i := by
  decide

/-- A face is one of a tetrahedron, both at one point, exactly when they have a flag in common. -/
theorem mem_coneSides_iff_flag {t : StarTet hT (cornerPoint hT t₀ a₀)}
    {f : StarFace hT (cornerPoint hT t₀ a₀)} :
    f ∈ coneSides hT _ t ↔ ∃ F : FlagAtCorner t₀ a₀, starTet hT F = t ∧ starFace hT F = f := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_coneSides.1 h
    obtain ⟨t, a, ha⟩ := t
    have hai := ne_of_side_eq ha hi
    obtain ⟨b, hba, hbi⟩ : ∃ b : Fin 4, b ≠ a ∧ b ≠ i := by
      have : ∀ a i : Fin 4, ∃ b, b ≠ a ∧ b ≠ i := by decide
      exact this a i
    obtain ⟨σ, rfl, rfl, rfl⟩ := exists_perm_eq a b i hba.symm hai hbi
    exact ⟨⟨(t, σ), (vertex_eq_iff hT).2 ha⟩, rfl, Subtype.ext hi⟩
  · rintro ⟨F, rfl, rfl⟩
    exact mem_coneSides.2 ⟨F.1.2 3, rfl⟩

/-- An edge is one of a face, both at one point, exactly when they have a flag in common. -/
theorem mem_coneEnds_iff_flag {f : StarFace hT (cornerPoint hT t₀ a₀)}
    {e : StarEdge hT (cornerPoint hT t₀ a₀)} :
    e ∈ coneEnds hT _ f ↔ ∃ F : FlagAtCorner t₀ a₀, starFace hT F = f ∧ starEdge hT F = e := by
  constructor
  · intro h
    obtain ⟨hc, hcp⟩ := coneIndex_spec f.2
    have hi : (T.side.symm ((T.side (f.1, false)).1, (T.side (f.1, false)).2)).1 = f.1 := by simp
    obtain ⟨b, hb, hbc, he⟩ := (mem_coneEnds_iff hcp hi).1 h
    obtain ⟨σ, h0, h1, h3⟩ := exists_perm_eq _ b _ hbc.symm hc hb
    refine ⟨⟨((T.side (f.1, false)).1, σ), (vertex_eq_iff hT).2 (by rwa [h0])⟩, Subtype.ext ?_,
      Subtype.ext ?_⟩
    · exact (congrArg (fun i => (T.side.symm ((T.side (f.1, false)).1, i)).1) h3).trans hi
    · exact (congrArg₂ (edgeOf T _) h0 h1).trans he
  · rintro ⟨F, rfl, rfl⟩
    exact (mem_coneEnds_iff (cornerPoint_flag hT F) rfl).2 ⟨F.1.2 1, F.1.2.injective.ne (by decide),
      F.1.2.injective.ne (by decide), rfl⟩

/-- Every edge at a point is the edge of a flag there. -/
theorem starEdge_surjective : Function.Surjective (starEdge hT (t₀ := t₀) (a₀ := a₀)) := fun e =>
  let ⟨_, h⟩ := exists_mem_coneEnds_of_starEdge e
  ((mem_coneEnds_iff_flag hT).1 h).imp fun _ h => h.2

/-- Every face at a point is the face of a flag there. -/
theorem starFace_surjective : Function.Surjective (starFace hT (t₀ := t₀) (a₀ := a₀)) := fun f =>
  let ⟨_, h⟩ := Finset.card_pos.1 ((card_coneEnds f).symm ▸ Nat.two_pos)
  ((mem_coneEnds_iff_flag hT).1 h).imp fun _ h => h.1

/-- Every tetrahedron at a point is the tetrahedron of a flag there. -/
theorem starTet_surjective : Function.Surjective (starTet hT (t₀ := t₀) (a₀ := a₀)) := fun t =>
  let ⟨_, h⟩ := Finset.card_pos.1 ((card_coneSides t).symm ▸ Nat.succ_pos 2)
  ((mem_coneSides_iff_flag hT).1 h).imp fun _ h => h.1

/-- The triangles of the official link of a vertex are the tetrahedra there. -/
def triangleEquiv : (link (facePairing T) ((facePairing T).vertex t₀ a₀)).Cell 2 ≃
    StarTet hT (cornerPoint hT t₀ a₀) :=
  cellEquiv (starTet hT) (starTet_surjective hT) (starTet_eq_iff hT)

/-- The edges of the official link of a vertex are the faces of the triangulation there. -/
def edgeEquiv : (link (facePairing T) ((facePairing T).vertex t₀ a₀)).Cell 1 ≃
    StarFace hT (cornerPoint hT t₀ a₀) :=
  cellEquiv (starFace hT) (starFace_surjective hT) (starFace_eq_iff hT)

/-- The vertices of the official link of a vertex are the edges of the triangulation there. -/
def vertexEquiv : (link (facePairing T) ((facePairing T).vertex t₀ a₀)).Cell 0 ≃
    StarEdge hT (cornerPoint hT t₀ a₀) :=
  cellEquiv (starEdge hT) (starEdge_surjective hT) (starEdge_eq_iff hT)

include hT in
/-- The official link of a vertex of a quasi-regular triangulation is connected. -/
theorem isConnected_link :
    (link (facePairing T) ((facePairing T).vertex t₀ a₀)).IsConnected := by
  classical
  let L := link (facePairing T) ((facePairing T).vertex t₀ a₀)
  let s := Setoid.ker L.component
  have hs {i : Fin 3} {F G : FlagAtCorner t₀ a₀} (h : L.cellOf i F = L.cellOf i G) : s F G :=
    Published3.FlagSurface.eq_of_cellOf_eq (fun _ _ F => MulAction.orbit_eq_iff.2
      (Published3.FlagSurface.switch_mem_component_iff.2 (MulAction.mem_orbit_self F))) h
  obtain ⟨F, -⟩ := starTet_surjective hT (t₀ := t₀) ⟨t₀, a₀, rfl⟩
  refine ⟨F, Set.eq_univ_of_forall fun G => by_contra fun hFG => ?_⟩
  replace hFG : ¬s G F := fun h => hFG (h.le (MulAction.mem_orbit_self G))
  obtain ⟨t, ht, u, hu, f, hft, hfu⟩ := isLinkedSet_coneSides (hT := hT)
    (Finset.univ.filter fun t => ∃ G, starTet hT G = t ∧ s G F) (Finset.filter_subset _ _)
    ⟨starTet hT F, Finset.mem_filter.2 ⟨Finset.mem_univ _, F, rfl, s.refl F⟩⟩ ⟨starTet hT G, by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_exists]
      exact fun G' h => hFG (s.trans (s.symm (hs ((starTet_eq_iff hT).1 h.1))) h.2)⟩
  obtain ⟨F₁, h₁, hF₁⟩ := (mem_coneSides_iff_flag hT).1 hft
  obtain ⟨F₂, h₂, hF₂⟩ := (mem_coneSides_iff_flag hT).1 hfu
  obtain ⟨F₃, h₃, hF₃⟩ := (Finset.mem_filter.1 ht).2
  refine (Finset.mem_sdiff.1 hu).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, F₂, h₂, ?_⟩)
  exact s.trans (hs ((starFace_eq_iff hT).1 (hF₂.trans hF₁.symm)))
    (s.trans (hs ((starTet_eq_iff hT).1 (h₁.trans h₃.symm))) hF₃)

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

open scoped Classical in
/-- **The sides of a triangle** of the link in the proofs are the edges of the official link that
have a flag in common with it. -/
theorem mem_sides_vertexSphere {hp : ∃ t a, cornerPoint hT t a = cornerPoint hT t₀ a₀}
    (c : (link (facePairing T) ((facePairing T).vertex t₀ a₀)).Cell 2)
    (d : (link (facePairing T) ((facePairing T).vertex t₀ a₀)).Cell 1) :
    edgeEquiv hT d ∈ (vertexSphere hT _ hp).sides (triangleEquiv hT c) ↔
      ∃ F : FlagAtCorner t₀ a₀,
        (link (facePairing T) _).cellOf 2 F = c ∧ (link (facePairing T) _).cellOf 1 F = d := by
  obtain ⟨F, rfl⟩ := Quotient.exists_rep c
  obtain ⟨G, rfl⟩ := Quotient.exists_rep d
  exact (mem_coneSides_iff_flag hT).trans
    (exists_congr fun _ => and_congr (starTet_eq_iff hT) (starFace_eq_iff hT))

open scoped Classical in
/-- **The ends of an edge** of the link in the proofs are the vertices of the official link that
have a flag in common with it. -/
theorem mem_ends_vertexSphere {hp : ∃ t a, cornerPoint hT t a = cornerPoint hT t₀ a₀}
    (d : (link (facePairing T) ((facePairing T).vertex t₀ a₀)).Cell 1)
    (e : (link (facePairing T) ((facePairing T).vertex t₀ a₀)).Cell 0) :
    vertexEquiv hT e ∈ (vertexSphere hT _ hp).ends (edgeEquiv hT d) ↔
      ∃ F : FlagAtCorner t₀ a₀,
        (link (facePairing T) _).cellOf 1 F = d ∧ (link (facePairing T) _).cellOf 0 F = e := by
  obtain ⟨F, rfl⟩ := Quotient.exists_rep d
  obtain ⟨G, rfl⟩ := Quotient.exists_rep e
  exact (mem_coneEnds_iff_flag hT).trans
    (exists_congr fun _ => and_congr (starFace_eq_iff hT) (starEdge_eq_iff hT))

include hT in
/-- **The official link of a vertex is a sphere**: it has Euler characteristic two. -/
theorem eulerChar_link : (link (facePairing T) ((facePairing T).vertex t₀ a₀)).eulerChar = 2 := by
  classical
  have h := (vertexSphere hT (cornerPoint hT t₀ a₀) ⟨t₀, a₀, rfl⟩).euler
  rw [Published3.FlagSurface.eulerChar, Nat.card_congr (vertexEquiv hT),
    Nat.card_congr (edgeEquiv hT), Nat.card_congr (triangleEquiv hT)]
  simp only [Nat.card_eq_fintype_card]
  omega

end Published2.Links.VertexLink

end
