/-
Elements of the fundamental group which carry one lift of a surface to the next piece.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Exchange
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SeamGraph

/-!
# Ties between lifts of a surface

A space is the union of two sets along a surface.  In each of them lies a part which contains the
surface, and the two parts look the same from the surface: the path classes between its points
correspond.  So a path in the one part from one lift of the surface to another one closes up with
its mirror image in the other part.  The loop carries one lift to the next piece and commutes with
everything that keeps both lifts.

## Main definitions

* `UniversalPairing.RunsIn`: classes of paths in a set.

## Main results

* `UniversalPairing.exists_ties`: the elements of the group that belong to these loops.
* `UniversalPairing.eq_of_ofSubset_eq`: a lift is given by the pieces on its two sides.
-/

open CategoryTheory Function Set Topology
open Canon (Piece TwoSidedCut)

noncomputable section

namespace UniversalPairing

variable {M : Type*} [TopologicalSpace M] {W : Set M} {x₀ x y z : M}

/-- **A class of paths runs in a set** if it contains a path in the set. -/
def RunsIn (W : Set M) (p : FundamentalGroupoid.mk x ⟶ .mk y) : Prop :=
  ∃ η : Path x y, (∀ t, η t ∈ W) ∧ pathArrow η = p

theorem RunsIn.comp {p : FundamentalGroupoid.mk x ⟶ .mk y} {q : FundamentalGroupoid.mk y ⟶ .mk z}
    (hp : RunsIn W p) (hq : RunsIn W q) : RunsIn W (p ≫ q) := by
  obtain ⟨η, hη, rfl⟩ := hp
  obtain ⟨ζ, hζ, rfl⟩ := hq
  refine ⟨η.trans ζ, fun t => ?_, pathArrow_trans η ζ⟩
  have h := mem_range_self (f := ⇑(η.trans ζ)) t
  rw [Path.trans_range] at h
  rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
  exacts [hu ▸ hη u, hu ▸ hζ u]

theorem RunsIn.inv {p : FundamentalGroupoid.mk x ⟶ .mk y} (hp : RunsIn W p) :
    RunsIn W (inv p) := by
  obtain ⟨η, hη, rfl⟩ := hp
  exact ⟨η.symm, fun t => hη _, (Groupoid.inv_eq_inv (pathArrow η)).trans rfl⟩

/-- Two classes of paths to a set end in the same piece if they differ by a class in the set. -/
theorem of_eq_of_iff_runsIn {hx : x ∈ W} {hy : y ∈ W} {p : FundamentalGroupoid.mk x₀ ⟶ .mk x}
    {q : FundamentalGroupoid.mk x₀ ⟶ .mk y} :
    Piece.of hx p = Piece.of hy q ↔ RunsIn W (inv p ≫ q) := by
  rw [Piece.of_eq_of_iff]
  refine exists_congr fun η => and_congr_right fun _ => ?_
  change q = p ≫ pathArrow η ↔ _
  rw [IsIso.eq_inv_comp, eq_comm]

/-- The action of a loop on a piece. -/
theorem smul_of_arrow (g : FundamentalGroup M x₀) {hx : x ∈ W}
    (p : FundamentalGroupoid.mk x₀ ⟶ .mk x) :
    g • Piece.of hx p = Piece.of hx (inv (FundamentalGroup.toArrow g) ≫ p) := by
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- A class of paths, with other names of its ends. -/
def renameEnds {x y x' y' : M} (hx : x' = x) (hy : y' = y)
    (r : FundamentalGroupoid.mk x ⟶ .mk y) : FundamentalGroupoid.mk x' ⟶ .mk y' :=
  eqToHom (congrArg FundamentalGroupoid.mk hx) ≫ r ≫
    eqToHom (congrArg FundamentalGroupoid.mk hy.symm)

theorem renameEnds_comp {x y z x' y' z' : M} (hx : x' = x) (hy : y' = y) (hz : z' = z)
    (r : FundamentalGroupoid.mk x ⟶ .mk y) (r' : FundamentalGroupoid.mk y ⟶ .mk z) :
    renameEnds hx hz (r ≫ r') = renameEnds hx hy r ≫ renameEnds hy hz r' := by
  subst hx hy hz
  simp [renameEnds]

theorem renameEnds_injective {x y x' y' : M} (hx : x' = x) (hy : y' = y) :
    Injective (renameEnds hx hy) := by
  subst hx hy
  intro r r' h
  simpa [renameEnds] using h

theorem renameEnds_pathArrow {x y x' y' : M} (hx : x' = x) (hy : y' = y) {γ : Path x y}
    {γ' : Path x' y'} (h : ∀ t, γ t = γ' t) : renameEnds hx hy (pathArrow γ) = pathArrow γ' := by
  subst hx hy
  obtain rfl : γ = γ' := Path.ext (funext h)
  simp [renameEnds]

/-- Arrows are determined by their images if the fundamental group is. -/
theorem map_arrow_injective {X : Type*} [TopologicalSpace X] (f : C(X, M)) {x y : X}
    (hf : Injective (FundamentalGroup.map f x)) {p q : FundamentalGroupoid.mk x ⟶ .mk y}
    (h : (FundamentalGroupoid.map f).map p = (FundamentalGroupoid.map f).map q) : p = q := by
  have h1 : (FundamentalGroupoid.map f).map (p ≫ inv q) = 𝟙 _ := by
    rw [Functor.map_comp, h, ← Functor.map_comp, IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id]
  have h2 : p ≫ inv q = 𝟙 _ := hf (h1.trans (map_one (FundamentalGroup.map f x)).symm)
  exact (cancel_mono (inv q)).1 (h2.trans (IsIso.hom_inv_id q).symm)

section Surface

variable {S O O' : Type} [TopologicalSpace S] [TopologicalSpace O] [TopologicalSpace O']

/-- Classes in an embedded subspace come from the subspace. -/
theorem runsIn_range_iff {ι : C(S, M)} (hι : IsEmbedding ι) {s t : S}
    {r : FundamentalGroupoid.mk (ι s) ⟶ .mk (ι t)} :
    RunsIn (range ι) r ↔ ∃ β : Path s t, pathArrow (β.map ι.continuous) = r := by
  constructor
  · rintro ⟨η, hη, rfl⟩
    let β : C(unitInterval, S) := ⟨fun u => hι.toHomeomorph.symm ⟨η u, hη u⟩, by fun_prop⟩
    have hβ : ∀ u, ι (β u) = η u := fun u =>
      congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨η u, hη u⟩)
    exact ⟨⟨β, hι.injective ((hβ 0).trans η.source), hι.injective ((hβ 1).trans η.target)⟩,
      congrArg pathArrow (Path.ext (funext hβ))⟩
  · rintro ⟨β, rfl⟩
    exact ⟨_, fun u => mem_range_self (β u), rfl⟩

/-- **Ties from two parts that look the same from the surface.**  The space contains a part `O` in
`K`, with image `Q`, and a part `O'` in `L`, with a common surface, from which they look the same.
Then the lifts `e'` of the surface that are joined to a given one `e` by a path in `Q` have elements
`m e'` of the group: they carry the piece over `L` at `e` to that at `e'`, commute with everything
that keeps both lifts, and their inverses carry the piece over `K` to different pieces. -/
theorem exists_ties {σ : C(S, O)} {σ' : C(S, O')} (φ : ArcEquiv σ σ') {i : C(O, M)} {j : C(O', M)}
    (hij : ∀ s, i (σ s) = j (σ' s)) (hσ : IsEmbedding σ) (hi : IsEmbedding i)
    (hi' : ∀ s, Injective (FundamentalGroup.map i (σ s)))
    (hj' : ∀ s, Injective (FundamentalGroup.map j (σ' s))) {K L Q R : Set M}
    (hQ : range i = Q) (hR : range (i.comp σ) = R) (hRO : R ⊆ Q) (hRK : R ⊆ K) (hRL : R ⊆ L)
    (hK : Q ⊆ K) (hL : range j ⊆ L)
    (hends : ∀ e e' : Piece x₀ R, Piece.ofSubset hRK e = Piece.ofSubset hRK e' →
      Piece.ofSubset hRL e = Piece.ofSubset hRL e' → e = e') (e : Piece x₀ R) :
    ∃ m : Piece x₀ R → FundamentalGroup M x₀, m e = 1 ∧
      ∀ e', Piece.ofSubset hRO e = Piece.ofSubset hRO e' →
        m e' • Piece.ofSubset hRL e = Piece.ofSubset hRL e' ∧
        (∀ k : FundamentalGroup M x₀, k • e = e → k • e' = e' → Commute k (m e')) ∧
        ∀ e'', Piece.ofSubset hRO e = Piece.ofSubset hRO e'' →
          (m e')⁻¹ • Piece.ofSubset hRK e = (m e'')⁻¹ • Piece.ofSubset hRK e → e' = e'' := by
  subst hQ hR
  have hι : IsEmbedding (i.comp σ) := hi.comp hσ
  -- the classes in `M` of the classes in `O'`
  let J {s t : S} (r : FundamentalGroupoid.mk (σ' s) ⟶ .mk (σ' t)) :
      FundamentalGroupoid.mk (i (σ s)) ⟶ .mk (i (σ t)) :=
    renameEnds (hij s) (hij t) ((FundamentalGroupoid.map j).map r)
  have hJ {s t u : S} (r : FundamentalGroupoid.mk (σ' s) ⟶ .mk (σ' t))
      (r' : FundamentalGroupoid.mk (σ' t) ⟶ .mk (σ' u)) : J (r ≫ r') = J r ≫ J r' :=
    (congrArg (renameEnds _ _) ((FundamentalGroupoid.map j).map_comp r r')).trans
      (renameEnds_comp (hij s) (hij t) (hij u) _ _)
  have hJS {s t : S} (β : Path s t) :
      J (pathArrow (β.map σ'.continuous)) = pathArrow (β.map (i.comp σ).continuous) :=
    renameEnds_pathArrow (hij s) (hij t) fun u => (hij (β u)).symm
  have hJi {s t : S} {r r' : FundamentalGroupoid.mk (σ' s) ⟶ .mk (σ' t)} (h : J r = J r') :
      r = r' :=
    map_arrow_injective j (hj' s) (renameEnds_injective _ _ h)
  have hJL {s t : S} (r : FundamentalGroupoid.mk (σ' s) ⟶ .mk (σ' t)) : RunsIn L (J r) := by
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective r
    exact ⟨(γ.map j.continuous).cast (hij s) (hij t), fun u => hL ⟨γ u, rfl⟩,
      (renameEnds_pathArrow (hij s) (hij t) fun u => rfl).symm⟩
  -- the mirror image of a class in `O`
  let I {s t : S} (p : FundamentalGroupoid.mk (σ s) ⟶ .mk (σ t)) :
      FundamentalGroupoid.mk (i (σ s)) ⟶ .mk (i (σ t)) := (FundamentalGroupoid.map i).map p
  have hI {s t u : S} (p : FundamentalGroupoid.mk (σ s) ⟶ .mk (σ t))
      (p' : FundamentalGroupoid.mk (σ t) ⟶ .mk (σ u)) : I (p ≫ p') = I p ≫ I p' :=
    (FundamentalGroupoid.map i).map_comp p p'
  let D {s t : S} (p : FundamentalGroupoid.mk (σ s) ⟶ .mk (σ t)) :
      FundamentalGroupoid.mk (i (σ s)) ⟶ .mk (i (σ t)) := J (φ.toEquiv s t p)
  have hD {s t u : S} (p : FundamentalGroupoid.mk (σ s) ⟶ .mk (σ t))
      (p' : FundamentalGroupoid.mk (σ t) ⟶ .mk (σ u)) : D (p ≫ p') = D p ≫ D p' :=
    (congrArg J (φ.map_comp p p')).trans (hJ _ _)
  have hDS {s t : S} (β : Path s t) :
      D (pathArrow (β.map σ.continuous)) = I (pathArrow (β.map σ.continuous)) :=
    (congrArg J (φ.map_boundary β)).trans (hJS β)
  -- classes that run in the surface are their own mirror images
  have hsurf {s t : S} {p : FundamentalGroupoid.mk (σ s) ⟶ .mk (σ t)}
      (h : RunsIn (range (i.comp σ)) (I p)) : D p = I p := by
    obtain ⟨β, hβ⟩ := (runsIn_range_iff hι).1 h
    obtain rfl : pathArrow (β.map σ.continuous) = p := map_arrow_injective i (hi' s) hβ
    exact hDS β
  have hmirror {s t : S} {p : FundamentalGroupoid.mk (σ s) ⟶ .mk (σ t)}
      (h : RunsIn (range (i.comp σ)) (D p)) : RunsIn (range (i.comp σ)) (I p) := by
    obtain ⟨β, hβ⟩ := (runsIn_range_iff hι).1 h
    obtain rfl : pathArrow (β.map σ.continuous) = p :=
      (φ.toEquiv s t).injective ((φ.map_boundary β).trans (hJi ((hJS β).trans hβ)))
    exact (runsIn_range_iff hι).2 ⟨β, rfl⟩
  obtain ⟨_, ⟨s, rfl⟩, q, rfl⟩ := e.exists_of
  have hmem : ∀ t, i (σ t) ∈ range (i.comp σ) := fun t => ⟨t, rfl⟩
  revert q
  intro (q : FundamentalGroupoid.mk x₀ ⟶ .mk (i (σ s)))
  have H : ∀ e' : Piece x₀ (range (i.comp σ)), ∃ g : FundamentalGroup M x₀,
      Piece.ofSubset hRO (Piece.of (hmem s) q) = Piece.ofSubset hRO e' →
        ∃ (t : S) (p : FundamentalGroupoid.mk (σ s) ⟶ .mk (σ t)),
          Piece.of (hmem t) (q ≫ I p) = e' ∧ q ≫ D p ≫ inv (I p) ≫ inv q = g := fun e' => by
    by_cases h : Piece.ofSubset hRO (Piece.of (hmem s) q) = Piece.ofSubset hRO e'
    · obtain ⟨_, ⟨t, rfl⟩, r, rfl⟩ := e'.exists_of
      obtain ⟨β, hβ⟩ := (runsIn_range_iff hi).1 (of_eq_of_iff_runsIn.1 h)
      exact ⟨_, fun _ => ⟨t, pathArrow β, congrArg (Piece.of _) ((IsIso.eq_inv_comp q).1 hβ), rfl⟩⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose m hm using H
  refine ⟨m, ?_, fun e' he' => ?_⟩
  · obtain ⟨t, p, h1, h2⟩ := hm _ rfl
    rw [eq_comm, of_eq_of_iff_runsIn, IsIso.inv_hom_id_assoc] at h1
    refine h2.symm.trans ?_
    rw [hsurf h1]
    change _ = 𝟙 _
    simp
  -- the images of the two pieces at the given lift
  have hpieces : ∀ {t} (p : FundamentalGroupoid.mk (σ s) ⟶ .mk (σ t)) {g : FundamentalGroup M x₀},
      q ≫ D p ≫ inv (I p) ≫ inv q = g →
        g • Piece.of (hRL (hmem s)) q = Piece.of (hRL (hmem t)) (q ≫ I p) ∧
          g⁻¹ • Piece.of (hRK (hmem s)) q = Piece.of (hRK (hmem t)) (q ≫ D p) := by
    rintro t p g rfl
    constructor
    · rw [smul_of_arrow, of_eq_of_iff_runsIn]
      simpa [FundamentalGroup.toArrow] using hJL (φ.toEquiv s t p)
    · rw [inv_smul_eq_iff, smul_of_arrow, of_eq_of_iff_runsIn]
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      have h : RunsIn K (I (pathArrow γ)) := ⟨γ.map i.continuous, fun u => hK ⟨γ u, rfl⟩, rfl⟩
      simpa [FundamentalGroup.toArrow] using h
  obtain ⟨t, p, rfl, h2⟩ := hm e' he'
  refine ⟨(hpieces p h2).1, fun k hk hk' => ?_, fun e'' he'' h => ?_⟩
  · have hk := of_eq_of_iff_runsIn.1 ((smul_of_arrow k (hx := hmem s) q).symm.trans hk)
    have hk' := of_eq_of_iff_runsIn.1 ((smul_of_arrow k (hx := hmem t) (q ≫ I p)).symm.trans hk')
    obtain ⟨β, hβ⟩ := (runsIn_range_iff hι).1 hk
    obtain ⟨β', hβ'⟩ := (runsIn_range_iff hι).1 hk'
    -- the loops in the surface that belong to the element
    have e1 : I (pathArrow (β.map σ.continuous)) = inv q ≫ FundamentalGroup.toArrow k ≫ q :=
      hβ.trans (by simp)
    have e2 : I (pathArrow (β'.map σ.continuous)) =
        inv (q ≫ I p) ≫ FundamentalGroup.toArrow k ≫ q ≫ I p := hβ'.trans (by simp)
    have e3 : pathArrow (β.map σ.continuous) ≫ p = p ≫ pathArrow (β'.map σ.continuous) :=
      map_arrow_injective i (hi' s) ((hI _ _).trans (Eq.trans (by rw [e1, e2]; simp)
        (hI _ _).symm))
    have e4 := congrArg D e3
    rw [hD, hD, hDS, hDS, e1, e2] at e4
    rw [← h2]
    change (q ≫ D p ≫ inv (I p) ≫ inv q) ≫ FundamentalGroup.toArrow k =
      FundamentalGroup.toArrow k ≫ q ≫ D p ≫ inv (I p) ≫ inv q
    have e5 := congrArg (fun r => q ≫ r ≫ inv (I p) ≫ inv q) e4
    simpa using e5.symm
  · obtain ⟨t', p', rfl, h2'⟩ := hm e'' he''
    have h3 : Piece.of (hmem t) (q ≫ D p) = Piece.of (hmem t') (q ≫ D p') := by
      refine hends _ _ ((hpieces p h2).2.symm.trans (h.trans (hpieces p' h2').2)) ?_
      refine Eq.trans (b := Piece.of (hRL (hmem s)) q) ?_ ?_
      · exact (of_eq_of_iff_runsIn.2 (by simpa using hJL _)).symm
      · exact of_eq_of_iff_runsIn.2 (by simpa using hJL _)
    have h4 : D p' = D p ≫ D (inv p ≫ p') := by rw [← hD, IsIso.hom_inv_id_assoc]
    have h5 : I p' = I p ≫ I (inv p ≫ p') := by rw [← hI, IsIso.hom_inv_id_assoc]
    rw [of_eq_of_iff_runsIn, h4] at h3
    rw [of_eq_of_iff_runsIn, h5]
    simpa using hmirror (by simpa using h3)

end Surface

section Ends

variable (C : TwoSidedCut M)

/-- Lifts of a collared set in the same piece over one side have the same end on this side. -/
theorem side_eq_side {K : Set M} (hK : C.surface ⊆ K) {a : ℝ} (ha : a ≠ 0)
    (hcol : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, C.collar (s, t * a) ∈ K)
    (hpush : ∀ {x y : M}, x ∈ C.surfaceᶜ → y ∈ C.surfaceᶜ →
      ∀ p : FundamentalGroupoid.mk x ⟶ .mk y, RunsIn K p → RunsIn C.surfaceᶜ p)
    {e e' : Piece x₀ C.surface} (h : Piece.ofSubset hK e = Piece.ofSubset hK e') :
    C.side ha e = C.side ha e' := by
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  obtain ⟨y, hy, q, rfl⟩ := e'.exists_of
  have hout : ∀ {x} (hx : x ∈ C.surface),
      RunsIn (x := x) (y := C.collar (⟨x, hx⟩, a)) K (C.out ⟨x, hx⟩ a) := fun {x} hx =>
    ⟨(C.fibrePath ⟨x, hx⟩ 0 a).cast (C.collar_zero ⟨x, hx⟩).symm rfl, fun t => by
      have := hcol ⟨x, hx⟩ t t.2
      simpa [TwoSidedCut.fibrePath_apply, AffineMap.lineMap_apply_ring'] using this, rfl⟩
  have h' : RunsIn K (inv (C := FundamentalGroupoid M) (X := .mk x₀) (Y := .mk x) p ≫ q) :=
    of_eq_of_iff_runsIn.1 h
  have hoff : ∀ s, C.collar (s, a) ∈ C.surfaceᶜ := fun s h => ha (C.collar_mem_surface_iff.1 h)
  rw [C.side_of ha hx, C.side_of ha hy]
  refine of_eq_of_iff_runsIn.2 (hpush (hoff _) (hoff _) _ ?_)
  have h2 := ((hout hx).inv.comp h').comp (hout hy)
  convert h2 using 1
  change inv ((show FundamentalGroupoid.mk x₀ ⟶ .mk x from p) ≫ _) ≫
    (show FundamentalGroupoid.mk x₀ ⟶ .mk y from q) ≫ _ = _
  simp

/-- **A lift of a seam is given by the pieces on its two sides.** -/
theorem eq_of_ofSubset_eq [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a)) {K L : Set M}
    (hK : ∀ s t, C.collar (s, t) ∈ K ↔ 0 ≤ t) (hL : ∀ s t, C.collar (s, t) ∈ L ↔ t ≤ 0)
    (hCK : C.surface ⊆ K) (hCL : C.surface ⊆ L) {e e' : Piece x₀ C.surface}
    (h : Piece.ofSubset hCK e = Piece.ofSubset hCK e')
    (h' : Piece.ofSubset hCL e = Piece.ofSubset hCL e') : e = e' := by
  let C' : TwoSidedCut M :=
    { surface := C.surface
      collar := fun p => C.collar (p.1, -p.2)
      isCompact := C.isCompact
      isOpenEmbedding := C.isOpenEmbedding.comp
        ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
      collar_zero := fun s => by rw [neg_zero, C.collar_zero] }
  refine C.ends_injective hloc (side_eq_side C hCL _ (fun s t ht => (hL _ _).2 ?_) ?_ h')
    (side_eq_side C hCK _ (fun s t ht => (hK _ _).2 ?_) ?_ h)
  · linarith [ht.1]
  · rintro x y hx hy _ ⟨η, hη, rfl⟩
    obtain ⟨ζ, hζ, h⟩ := exists_path_push C' (fun s t => (hL s (-t)).trans neg_nonpos) hx hy η hη
    exact ⟨ζ, hζ, pathArrow_eq h⟩
  · linarith [ht.1]
  · rintro x y hx hy _ ⟨η, hη, rfl⟩
    obtain ⟨ζ, hζ, h⟩ := exists_path_push C hK hx hy η hη
    exact ⟨ζ, hζ, pathArrow_eq h⟩

end Ends

end UniversalPairing
