import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeCount
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.PuncturedNeighbourhood
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.Adjacency
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceCorrespondence
import Canon.QuantumTrace.Gluing

/-!
# Triangulated surfaces glued from two pieces

A triangulated marked surface that is cut along one arc into two triangulated pieces, a
`Canon.SurfaceGluing`, is glued from them along one edge of each: there is a gluing in the sense of
`Surface.IdealTriangulation.Gluing` with the same faces and the same edges.

## Main definitions

* `Published.Links.GluedPieces.realization A`: the ideal triangulation of the surface that is glued
  from triangles by the gluing data `A`.
* `Published.Links.GluedPieces.gluing`: a gluing of two such surfaces, from the maps of faces and
  edges.

## Main results

* `Published.Links.GluedPieces.exists_edge_eq`: two pieces of a connected surface have edges over
  the same edge.
* `Published.Links.GluedPieces.exists_gluing`: the gluing of a surface from its two pieces.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.GluedPieces

open Surface
open Canon (MarkedSurface SurfaceGluing TriangleGluing IsRotation)

section Realization

universe v w

variable {F₁ F₂ F : Type v} [Finite F₁] [Finite F₂] [Finite F] {E₁ E₂ E : Type w}

/-- The ideal triangulation of the surface that is glued from triangles by given gluing data. -/
def realization (A : TriangleGluing E F) : IdealTriangulation (IdealRealization A.side) F E where
  side := A.side
  finite_faces := inferInstance
  side_surjective e := by
    obtain ⟨p, hp⟩ := A.exists_side_eq e
    exact ⟨p.1, p.2, hp⟩
  side_le_two p q r hpq hqr := by
    have h := TriangleGluing.incidences_eq_or_eq_or_eq hpq rfl hqr.symm
    tauto
  toHomeomorph := Homeomorph.refl _

/-- Triangles glued to two surfaces and then along one side of each, as a gluing of ideal
triangulations. -/
def gluing {A₁ : TriangleGluing E₁ F₁} {A₂ : TriangleGluing E₂ F₂} {A : TriangleGluing E F}
    (φ : F₁ ⊕ F₂ ≃ F) (π₁ : E₁ → E) (π₂ : E₂ → E)
    (h₁ : ∀ f k, A.side (φ (.inl f)) k = π₁ (A₁.side f k))
    (h₂ : ∀ f k, A.side (φ (.inr f)) k = π₂ (A₂.side f k)) (hπ₁ : Injective π₁)
    (hπ₂ : Injective π₂) (e₁ : E₁) (e₂ : E₂) (he : ∀ a b, π₁ a = π₂ b ↔ a = e₁ ∧ b = e₂) :
    (realization A₁).Gluing (realization A₂) (realization A) where
  edge₁ := e₁
  edge₂ := e₂
  faceMap₁ f := φ (.inl f)
  faceMap₂ f := φ (.inr f)
  edgeMap₁ := π₁
  edgeMap₂ := π₂
  map₁ := Quot.map (fun p => ⟨φ (.inl p.1), p.2⟩) fun p q ⟨k, l, hne, hkl, h⟩ =>
    ⟨k, l, fun e => hne (Prod.ext (Sum.inl_injective (φ.injective (Prod.mk.inj e).1))
      (Prod.mk.inj e).2), (h₁ _ _).trans ((congrArg π₁ hkl).trans (h₁ _ _).symm), h⟩
  map₂ := Quot.map (fun p => ⟨φ (.inr p.1), p.2⟩) fun p q ⟨k, l, hne, hkl, h⟩ =>
    ⟨k, l, fun e => hne (Prod.ext (Sum.inr_injective (φ.injective (Prod.mk.inj e).1))
      (Prod.mk.inj e).2), (h₂ _ _).trans ((congrArg π₂ hkl).trans (h₂ _ _).symm), h⟩
  faceMap_bijective := by
    convert φ.bijective
    ext (f | f) <;> rfl
  side_faceMap₁ := h₁
  side_faceMap₂ := h₂
  edgeMap₁_injective := hπ₁
  edgeMap₂_injective := hπ₂
  edgeMap_eq_iff := he
  isBoundaryEdge₁ := by
    obtain ⟨p, hp⟩ := A₁.exists_side_eq e₁
    obtain ⟨r, hr⟩ := A₂.exists_side_eq e₂
    refine ⟨p, hp, fun q hq => ?_⟩
    rcases TriangleGluing.incidences_eq_or_eq_or_eq (G := A) (a := (φ (.inl q.1), q.2))
      (b := (φ (.inl p.1), p.2)) (c := (φ (.inr r.1), r.2)) ((h₁ _ _).trans (congrArg π₁ hq))
      ((h₁ _ _).trans (congrArg π₁ hp)) ((h₂ _ _).trans ((congrArg π₂ hr).trans
        ((he e₁ e₂).2 ⟨rfl, rfl⟩).symm)) with h | h | h <;>
      simp only [Prod.mk.injEq, φ.injective.eq_iff, Sum.inl.injEq, reduceCtorEq, false_and] at h
    exact Prod.ext h.1 h.2
  isBoundaryEdge₂ := by
    obtain ⟨p, hp⟩ := A₂.exists_side_eq e₂
    obtain ⟨r, hr⟩ := A₁.exists_side_eq e₁
    refine ⟨p, hp, fun q hq => ?_⟩
    rcases TriangleGluing.incidences_eq_or_eq_or_eq (G := A) (a := (φ (.inr q.1), q.2))
      (b := (φ (.inr p.1), p.2)) (c := (φ (.inl r.1), r.2)) ((h₂ _ _).trans (congrArg π₂ hq))
      ((h₂ _ _).trans (congrArg π₂ hp)) ((h₁ _ _).trans ((congrArg π₁ hr).trans
        ((he e₁ e₂).2 ⟨rfl, rfl⟩))) with h | h | h <;>
      simp only [Prod.mk.injEq, φ.injective.eq_iff, Sum.inr.injEq, reduceCtorEq, false_and] at h
    exact Prod.ext h.1 h.2
  map₁_faceMap _ _ := rfl
  map₂_faceMap _ _ := rfl

end Realization

/-- Near every point of a marked surface there are points that are not marked. -/
theorem frequently_mem_punctured {S : MarkedSurface} (p : S.carrier) :
    ∃ᶠ x in 𝓝 p, x ∈ S.punctured := by
  have hN : ((S.marked : Set S.carrier) \ {p})ᶜ ∈ 𝓝 p :=
    (S.marked.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  have := MarkedSurface.neBot_nhdsWithin_compl p
  have h : ∀ᶠ x in 𝓝[≠] p, x ∈ S.punctured := by
    filter_upwards [nhdsWithin_le_nhds hN, self_mem_nhdsWithin] with x hx hxp hm
    exact hx ⟨hm, hxp⟩
  exact h.frequently.filter_mono nhdsWithin_le_nhds

/-- A connected marked surface stays connected when the marked points are removed. -/
theorem isPreconnected_punctured (S : MarkedSurface) [ConnectedSpace S.carrier] :
    IsPreconnected (S.punctured : Set S.carrier) := by
  have hN : ∀ p : S.carrier, ((S.marked : Set S.carrier) \ {p})ᶜ ∈ 𝓝 p := fun p =>
    (S.marked.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  have hp : ∀ p : S.carrier, ∃ W ∈ 𝓝 p, W \ {p} ⊆ S.punctured ∧ IsPreconnected (W \ {p}) := by
    intro p
    obtain ⟨W, hW, hWN, hc⟩ := MarkedSurface.exists_nhds_preconnected_diff p (hN p)
    exact ⟨W, hW, fun x hx hm => hWN hx.1 ⟨hm, hx.2⟩, hc⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv hdisj
  let near : Set S.carrier → Set S.carrier := fun u => {p | ∀ᶠ x in 𝓝 p, x ∈ S.punctured → x ∈ u}
  have hcov : univ ⊆ near u ∪ near v := fun p _ => by
    obtain ⟨W, hW, hWs, hWc⟩ := hp p
    by_cases hps : p ∈ S.punctured
    · exact (huv hps).imp (fun h => (hu.eventually_mem h).mono fun x hx _ => hx)
        fun h => (hv.eventually_mem h).mono fun x hx _ => hx
    · have hx : ∀ u, W \ {p} ⊆ u → p ∈ near u := fun u h =>
        eventually_of_mem hW fun x hxW hxs => h ⟨hxW, fun e => hps (e ▸ hxs)⟩
      exact (isPreconnected_iff_subset_of_disjoint.1 hWc u v hu hv (hWs.trans huv)
        (subset_empty_iff.1 ((inter_subset_inter_left _ hWs).trans hdisj.subset))).imp (hx u) (hx v)
  have hdis : univ ∩ (near u ∩ near v) = ∅ := by
    refine eq_empty_of_forall_notMem fun p ⟨_, hpu, hpv⟩ => ?_
    obtain ⟨x, hxs, hxu, hxv⟩ := ((frequently_mem_punctured p).and_eventually (hpu.and hpv)).exists
    exact hdisj.subset ⟨hxs, hxu hxs, hxv hxs⟩
  exact (isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ _ _
    isOpen_setOfPred_eventually_nhds isOpen_setOfPred_eventually_nhds hcov hdis).imp
    (fun h x hx => (h (mem_univ x)).self_of_nhds hx) fun h x hx => (h (mem_univ x)).self_of_nhds hx

variable {S : MarkedSurface} {T : Canon.IdealTriangulation S} {G : SurfaceGluing S}
  {Tp : ∀ k, Canon.IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- When a connected surface is glued from two pieces, an edge of the first piece is glued to an
edge of the second. -/
theorem exists_edge_eq [ConnectedSpace S.carrier] (hG : ∀ k, Nonempty (G.piece k).carrier)
    (h : G.IsCompatible T Tp π) {k₁ k₂ : Fin G.numPieces} (hne : k₁ ≠ k₂)
    (hk : ∀ k, k = k₁ ∨ k = k₂) : ∃ e₁ e₂, π k₁ e₁ = π k₂ e₂ := by
  by_contra! hno
  have hdis : ∀ x y, G.proj k₁ x ≠ G.proj k₂ y := fun x y e => by
    have hcut : ∃ c, (G.proj k₁ x : S.carrier) ∈ (G.cutArc c).inner := by
      by_contra! hc
      exact hne (congrArg Sigma.fst (G.injective_off_cut ⟨k₁, x⟩ ⟨k₂, y⟩ e hc))
    have hedge : ∀ k (z : (G.piece k).punctured), G.proj k z = G.proj k₁ x →
        ∃ e, (G.proj k₁ x : S.carrier) ∈ (T.edge (π k e)).inner := fun k z hz => by
      rcases (Tp k).cover z.1 with hm | ⟨e, he⟩ | ⟨f, v, hv, hvz⟩
      · exact absurd hm z.2
      · exact ⟨e, (h.1 k e).subset ⟨z, he, congrArg Subtype.val hz⟩⟩
      · exact absurd ((G.fibre_cut _ hcut).2 ⟨k, z⟩ hz)
          ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
            (hvz ▸ (Tp k).face_mem_interior f hv))
    obtain ⟨e₁, h₁⟩ := hedge k₁ x rfl
    obtain ⟨e₂, h₂⟩ := hedge k₂ y e.symm
    exact (T.edge_disjoint (hno e₁ e₂)).notMem_of_mem_left h₁ h₂
  have hopen : ∀ k, IsOpen (range (G.proj k)) := fun k => by
    have e : (fun z : Σ k, (G.piece k).punctured => G.proj z.1 z.2) ⁻¹' range (G.proj k) =
        Sigma.fst ⁻¹' {k} := by
      ext ⟨j, x⟩
      refine ⟨fun ⟨y, hy⟩ => ?_, fun hj => ⟨(show j = k from hj) ▸ x, by cases hj; rfl⟩⟩
      rcases hk j with rfl | rfl <;> rcases hk k with rfl | rfl
      exacts [rfl, (hdis x y hy.symm).elim, (hdis y x hy).elim, rfl]
    exact G.isQuotientMap.isOpen_preimage.1 (e ▸ isOpen_sigma_fst_preimage {k})
  have hpt : ∀ k, Nonempty (G.piece k).punctured := fun k => by
    obtain ⟨p⟩ := hG k
    obtain ⟨x, hx⟩ := (frequently_mem_punctured p).exists
    exact ⟨⟨x, hx⟩⟩
  have := Subtype.preconnectedSpace (isPreconnected_punctured S)
  obtain ⟨_, -, ⟨x, hx⟩, y, hy⟩ := isPreconnected_univ (α := S.punctured) _ _ (hopen k₁) (hopen k₂)
    (fun z _ => by
      obtain ⟨⟨j, x⟩, rfl⟩ := G.isQuotientMap.surjective z
      rcases hk j with rfl | rfl
      exacts [.inl ⟨x, rfl⟩, .inr ⟨x, rfl⟩])
    ⟨_, mem_univ _, (hpt k₁).some, rfl⟩ ⟨_, mem_univ _, (hpt k₂).some, rfl⟩
  exact hdis x y (hx.trans hy.symm)

/-- Two maps into a set that cover it, and whose sources have one element more, are injective and
meet in one place only. -/
theorem injective_of_card {A B C : Type*} [Finite A] [Finite B] {f : A → C} {g : B → C}
    (hs : Surjective (Sum.elim f g)) (hc : Nat.card A + Nat.card B = Nat.card C + 1) {a₀ : A}
    {b₀ : B} (h : f a₀ = g b₀) :
    Injective f ∧ Injective g ∧ ∀ a b, f a = g b ↔ a = a₀ ∧ b = b₀ := by
  classical
  have hcard : Nat.card {x : A ⊕ B // x ≠ .inr b₀} ≤ Nat.card C := by
    have := Nat.card_congr (Equiv.optionSubtypeNe (.inr b₀ : A ⊕ B))
    rw [Finite.card_option, Nat.card_sum] at this
    omega
  have hsurj : Surjective fun x : {x : A ⊕ B // x ≠ .inr b₀} => Sum.elim f g x := fun c => by
    obtain ⟨x, rfl⟩ := hs c
    by_cases hx : x = .inr b₀
    · exact ⟨⟨.inl a₀, Sum.inl_ne_inr⟩, h.trans (congrArg (Sum.elim f g) hx).symm⟩
    · exact ⟨⟨x, hx⟩, rfl⟩
  have hinj : ∀ x y, x ≠ .inr b₀ → y ≠ .inr b₀ → Sum.elim f g x = Sum.elim f g y → x = y :=
    fun x y hx hy e => congrArg Subtype.val
      ((hsurj.bijective_of_nat_card_le hcard).1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) e)
  have hfg : ∀ a b, f a = g b → a = a₀ ∧ b = b₀ := fun a b e => by
    by_cases hb : b = b₀
    · exact ⟨Sum.inl_injective (hinj _ _ Sum.inl_ne_inr Sum.inl_ne_inr
        (e.trans ((congrArg g hb).trans h.symm))), hb⟩
    · exact absurd (hinj (.inl a) (.inr b) Sum.inl_ne_inr (fun e => hb (Sum.inr_injective e)) e)
        Sum.inl_ne_inr
  refine ⟨fun a a' e => Sum.inl_injective (hinj _ _ Sum.inl_ne_inr Sum.inl_ne_inr e),
    fun b b' e => ?_, fun a b => ⟨hfg a b, fun ⟨ha, hb⟩ => ha ▸ hb ▸ h⟩⟩
  by_cases hb : b = b₀
  · exact hb.trans (hfg a₀ b' (h.trans ((congrArg g hb).symm.trans e))).2.symm
  · by_cases hb' : b' = b₀
    · exact ((hfg a₀ b (h.trans ((congrArg g hb').symm.trans e.symm))).2).trans hb'.symm
    · exact Sum.inr_injective (hinj _ _ (fun e => hb (Sum.inr_injective e))
        (fun e => hb' (Sum.inr_injective e)) e)

/-- Gluing data with the sides of each face read from another corner. -/
def rotate {E F : Type*} (A : TriangleGluing E F) (side : F → Fin 3 → E)
    (h : ∀ f, IsRotation (side f) (A.side f)) : TriangleGluing E F where
  side := side
  ncard_incidences e := by
    choose d hd using h
    let σ : F × Fin 3 ≃ F × Fin 3 := (Equiv.refl F).prodShear fun f => Equiv.addRight (d f)
    have hσ : {p : F × Fin 3 | side p.1 p.2 = e} = σ ⁻¹' {p | A.side p.1 p.2 = e} := by
      ext p
      simp [σ, hd]
    rw [hσ, ncard_preimage_of_injective_subset_range σ.injective (by simp)]
    exact A.ncard_incidences e

/-- **Gluing two pieces.** A connected triangulated surface that is cut along one arc into two
triangulated pieces comes from a gluing of ideal triangulations along one edge of each piece. The
gluing has the faces of the pieces, with the same sides, and the same maps of edges; the faces of
the glued surface are read from suitable corners. -/
theorem exists_gluing [ConnectedSpace S.carrier] (hG : ∀ k, Nonempty (G.piece k).carrier)
    (hc : G.numCuts = 1) (h : G.IsCompatible T Tp π) {k₁ k₂ : Fin G.numPieces} (hne : k₁ ≠ k₂)
    (hk : ∀ k, k = k₁ ∨ k = k₂) :
    ∃ A : TriangleGluing (Fin T.numEdges) (Fin T.numFaces),
      (∀ f, IsRotation (A.side f) (T.gluing.side f)) ∧
      ∃ Γ : (realization (Tp k₁).gluing).Gluing (realization (Tp k₂).gluing) (realization A),
        Γ.edgeMap₁ = π k₁ ∧ Γ.edgeMap₂ = π k₂ := by
  obtain ⟨e₁, e₂, he⟩ := exists_edge_eq hG h hne hk
  obtain ⟨φ, hφ⟩ := h.exists_face_equiv
  let side : (Σ j, Fin (Tp j).numFaces) → Fin 3 → Fin T.numEdges := fun p =>
    π p.1 ∘ (Tp p.1).gluing.side p.2
  have hrot : ∀ f, IsRotation (side (φ.symm f)) (T.gluing.side f) := fun f => by
    have := (hφ (φ.symm f).1 (φ.symm f).2).2
    rwa [Sigma.eta, φ.apply_symm_apply] at this
  have hside : ∀ p k, side (φ.symm (φ p)) k = π p.1 ((Tp p.1).side p.2 k) := fun p k =>
    congrFun (congrArg side (φ.symm_apply_apply p)) k
  let ψ : Fin (Tp k₁).numFaces ⊕ Fin (Tp k₂).numFaces ≃ Σ j, Fin (Tp j).numFaces :=
    Equiv.ofBijective (Sum.elim (fun f => ⟨k₁, f⟩) fun f => ⟨k₂, f⟩) (by
      refine ⟨?_, fun ⟨j, f⟩ => ?_⟩
      · rintro (f | f) (g | g) e
        · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj e).2)
        · exact absurd (congrArg Sigma.fst e) hne
        · exact absurd (congrArg Sigma.fst e) hne.symm
        · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj e).2)
      · rcases hk j with rfl | rfl
        exacts [⟨.inl f, rfl⟩, ⟨.inr f, rfl⟩])
  have hsurj : Surjective (Sum.elim (π k₁) (π k₂)) := fun i => by
    obtain ⟨k, e, rfl⟩ := h.2.1 i
    rcases hk k with rfl | rfl
    exacts [⟨.inl e, rfl⟩, ⟨.inr e, rfl⟩]
  have hcard := h.sum_numEdges_eq hc
  rw [Fintype.sum_eq_add k₁ k₂ hne fun k hk' => absurd (hk k) (by tauto)] at hcard
  obtain ⟨hi₁, hi₂, hi⟩ := injective_of_card hsurj (by simpa using hcard) he
  exact ⟨rotate T.gluing (fun f => side (φ.symm f)) hrot, hrot, gluing (ψ.trans φ) (π k₁) (π k₂)
    (fun f k => hside ⟨k₁, f⟩ k) (fun f k => hside ⟨k₂, f⟩ k) hi₁ hi₂ e₁ e₂ hi, rfl, rfl⟩

end Published.Links.GluedPieces
