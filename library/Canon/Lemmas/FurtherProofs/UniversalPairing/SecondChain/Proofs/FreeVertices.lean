/-
Seifert vertices whose fibre does not move into the surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.InnerMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SideUnion
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.AllKinds

/-!
# Free Seifert vertices

A Seifert vertex of a three-manifold over a surface is free when no power of its fibre is freely
homotopic to a loop in the surface.  The marks of the other Seifert vertices are those that are seen
on a component of the surface.  So in a common completion of the marks of two manifolds the free
vertices correspond.

## Main results

* `UniversalPairing.IsTorusSide.exists_smul_seamMark_iff`: the marks of the vertices that are not
  free.
* `UniversalPairing.IsTorusSide.mem_freeVertices_iff`: vertices in a common completion.
-/

noncomputable section

open Function MulAction Set BordismB FieldTheoryResults.UniversalPairing
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)

namespace UniversalPairing

variable {S : BordismB.ClosedOrientedManifold 2} {A : Bool → SigmaManifold S}
  {a : ∀ x, (A x).carrier} (g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))) (hA : MarksAgree A)
  (hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s))

/-- Seifert vertices are inner vertices. -/
theorem IsTorusSide.mem_inner {A : SigmaManifold S} [ConnectedSpace A.carrier] [Nonempty S.carrier]
    {C : TwoSidedCut A.carrier} {a : A.carrier} {ι : Type*} {s : ι → S.carrier}
    {g : ∀ k, Path a (boundaryInclusion A (s k))} (h : IsTorusSide C g)
    {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)} {t : FundamentalGroup A.carrier a}
    (ht : IsSeifertVertex h.tree v t) : v ∈ h.inner := by
  have hT := h.isTorusTree
  refine ⟨fun hv => ?_, fun hv => (hv.isEmpty_fibreClass hT).false ht.exists_fibreClass.choose⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := ht.exists_not_commute
  obtain ⟨_, _, _, n, _, _, _, b, hL, -, -, hb⟩ := ht.exists_chart
  have hadj := hb.adj ⟨0, hL.bordered⟩
  have key : ∀ x : FundamentalGroup A.carrier a, x • v = v →
      x • b ⟨0, hL.bordered⟩ = b ⟨0, hL.bordered⟩ := fun x hx => by
    have h1 := hT.smul_adj x hadj
    rw [hx] at h1
    exact (h.isCuspVertex hv).eq_of_smul_eq h1 hadj ht.ne_one ht.smul_eq (ht.smul_eq_of_adj h1)
      (ht.smul_eq_of_adj hadj)
  exact hxy (hT.isCommutativeTree.commute hadj _ _ hx (key x hx) hy (key y hy))

/-- **The lifted components of the surface** are those at the given arcs and their translates. -/
theorem exists_smul_piece_eq {A : SigmaManifold S} {a : A.carrier}
    (g : ∀ k : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out k)))
    (e : Piece a (range (boundaryInclusion A))) : ∃ (y : FundamentalGroup A.carrier a) (k : _),
      y • Piece.of (W := range (boundaryInclusion A)) (mem_range_self _) (qmk (g k)) = e := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  obtain ⟨_, ⟨s, rfl⟩, c, rfl⟩ := e.exists_of
  obtain ⟨η⟩ : Joined (Quotient.out (s : ConnectedComponents S.carrier)) s :=
    (connectedComponent_eq_iff_joined _ _).1 (ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _))
  obtain ⟨y, hy⟩ := exists_smul_of (mem_range_self (f := boundaryInclusion A) _)
    (qmk (g (s : ConnectedComponents S.carrier)))
    (c.trans (qmk (η.symm.map (boundaryInclusion A).continuous)))
  exact ⟨y, s, hy.trans (of_range_trans c η.symm)⟩

variable [Nonempty S.carrier] {x : Bool} [ConnectedSpace (A x).carrier]
  {C : TwoSidedCut (A x).carrier} (h : IsTorusSide C (g x)) (w : sideMarks a x)
  {v : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)}
  {t : FundamentalGroup (A x).carrier (a x)}

/-- **The marks of the Seifert vertices that are not free** are seen on a component of the
surface. -/
theorem IsTorusSide.exists_smul_seamMark_iff (hv : v ∈ h.inner) (ht : IsSeifertVertex h.tree v t) :
    (∃ (y : FundamentalGroup (A x).carrier (a x)) (k : _) (u : seamMarks g k),
      y • seamMark g hA hinj x k u = h.innerMark w v) ↔
        ∃ e : Piece (a x) (range (boundaryInclusion (A x))),
          (PowerClass.mk t).Meets (stabilizer (FundamentalGroup (A x).carrier (a x)) e) := by
  have hfoot := (h.coe_innerMark w hv).trans (h.pieceFootprint_of_isSeifertVertex ht)
  have hstab : ∀ k, stabilizer (FundamentalGroup (A x).carrier (a x))
      (Piece.of (W := range (boundaryInclusion (A x))) (mem_range_self _) (qmk (g x k))) =
        (peripheral (boundaryInclusion (A x)) (g x k)).range := fun k =>
    stabilizer_of_range (A x).isBoundary_boundaryMap.2.1 _ _
  constructor
  · rintro ⟨y, k, u, hu⟩
    have h1 : u.1 = (y⁻¹ • (h.innerMark w v).1).comap
        (peripheral (boundaryInclusion (A x)) (g x k)) := by
      rw [← comap_seamMark g hA hinj x k u, ← hu]
      exact congrArg (Footprint.comap _) (inv_smul_smul y _).symm
    have h2 := u.2.1
    rw [h1, hfoot, Footprint.smul_def, inv_inv] at h2
    rcases h2 with ⟨σ, hσ⟩ | h2
    · refine ⟨y • Piece.of (mem_range_self _) (qmk (g x k)), _, ?_, hσ⟩
      have h3 := (hstab k).ge ⟨σ, rfl⟩
      change (y * _ * y⁻¹) • y • _ = y • _
      rw [mul_smul, inv_smul_smul, mul_smul, mem_stabilizer_iff.1 h3]
    · -- two elements of the group of the component would keep an edge
      obtain ⟨σ, hσ, τ, hτ, hne⟩ := h2.exists_not_commute
      have hT := h.isTorusTree
      have hfix : ∀ σ, (MulAut.conj y (peripheral (boundaryInclusion (A x)) (g x k) σ)) •
          y • h.vertex k = y • h.vertex k := fun σ => by
        rw [MulAut.conj_apply, mul_smul, inv_smul_smul, mul_smul, h.peripheral_smul_vertex]
      have hc := Canon.TreeSplitting.commute_of_fix_two hT.isTree (fun g _ _ h => hT.smul_adj g h)
        hT.isCommutativeTree.commute (u := v) (x := y • h.vertex k)
        (fun e => hv.1 ⟨k, y, e.symm⟩) (mul_mem hσ hσ) (hfix _) (mul_mem hτ hτ) (hfix _)
      exact (hne ((hc.of_map (MulAut.conj y).injective).of_map
        ((peripheral_injective_iff _ _).2 (hinj x _)))).elim
  · rintro ⟨e, r, hr, hrt⟩
    obtain ⟨y, k, rfl⟩ := exists_smul_piece_eq (g x) e
    obtain ⟨σ, hσ⟩ : y⁻¹ * r * y ∈ (peripheral (boundaryInclusion (A x)) (g x k)).range := by
      rw [← hstab, mem_stabilizer_iff, mul_smul, mul_smul, mem_stabilizer_iff.1 hr, inv_smul_smul]
    have hvis : ((y⁻¹ • h.innerMark w v).1.comap
        (peripheral (boundaryInclusion (A x)) (g x k))).IsVisible := by
      change ((y⁻¹ • (h.innerMark w v).1).comap _).IsVisible
      rw [hfoot, Footprint.smul_def, inv_inv]
      refine .inl ⟨σ, ?_⟩
      change PowerClass.mk (y * peripheral _ (g x k) σ * y⁻¹) = .mk t
      rw [hσ, ← hrt]
      group
    let u : seamMarks g k := ⟨_, hvis, x, _, (y⁻¹ • h.innerMark w v).2, rfl⟩
    refine ⟨y, k, u, eq_inv_smul_iff.1 (Subtype.ext ?_)⟩
    exact (existsUnique_sideMarks g hA hinj u x).unique ⟨(seamMark g hA hinj x k u).2,
      comap_seamMark g hA hinj x k u⟩ ⟨(y⁻¹ • h.innerMark w v).2, rfl⟩

section Completion

variable {hA hinj} {y : Bool} [ConnectedSpace (A y).carrier] {D : TwoSidedCut (A y).carrier}
  (h' : IsTorusSide D (g y)) {w' : sideMarks a y}
  {v' : Piece (a y) D.surfaceᶜ ⊕ Piece (a y) (torusBoundary (A y).carrier)}
  {t' : FundamentalGroup (A y).carrier (a y)} {Λ : Type} {O Q : Λ → Type} {K : Type}
  {P P' : Λ → Type} [∀ l, MulAction (FundamentalGroup (A x).carrier (a x)) (P l)]
  [∀ l, MulAction (FundamentalGroup (A y).carrier (a y)) (P' l)]
  {p : PieceMarking O Q K (FundamentalGroup (A x).carrier (a x)) (sideMarks a x) P}
  {p' : PieceMarking O Q K (FundamentalGroup (A y).carrier (a y)) (sideMarks a y) P'}
  {θ : ∀ k : ConnectedComponents S.carrier, FundamentalGroup S.carrier (Quotient.out k) →*
    FundamentalGroup (A x).carrier (a x)}
  {θ' : ∀ k : ConnectedComponents S.carrier, FundamentalGroup S.carrier (Quotient.out k) →*
    FundamentalGroup (A y).carrier (a y)}
  {j : FundamentalGroup (A y).carrier (a y) →* permLimit (FundamentalGroup (A x).carrier (a x))}
  {q : ConnectedComponents S.carrier → permLimit (FundamentalGroup (A x).carrier (a x))}
  {β : ∀ k, (sideMarks a y ⊕ Σ l, P' l) → OrbitQuotient (sideMarks a x ⊕ Σ l, P l)
    (permKernel (FundamentalGroup (A x).carrier (a x)) k)}
  {r : permLimit (FundamentalGroup (A x).carrier (a x))}

variable {g}

/-- The fibres of corresponding vertices are seen on the surface at the same time. -/
theorem IsTorusSide.exists_meets_iff
    (h₀ : IsMarkedCompletion p.total θ (fun k u => .inl (seamMark g hA hinj x k u)) p'.total θ'
      (fun k u => .inl (seamMark g hA hinj y k u)) j q β)
    (hr : Corresponds β (.inl (h'.innerMark w' v')) (.inl (h.innerMark w v)) r) (hv : v ∈ h.inner)
    (ht : IsSeifertVertex h.tree v t) (hv' : v' ∈ h'.inner) (ht' : IsSeifertVertex h'.tree v' t') :
    (∃ e : Piece (a x) (range (boundaryInclusion (A x))),
      (PowerClass.mk t).Meets (stabilizer (FundamentalGroup (A x).carrier (a x)) e)) ↔
        ∃ e : Piece (a y) (range (boundaryInclusion (A y))),
          (PowerClass.mk t').Meets (stabilizer (FundamentalGroup (A y).carrier (a y)) e) := by
  rw [← h.exists_smul_seamMark_iff g hA hinj w hv ht,
    ← h'.exists_smul_seamMark_iff g hA hinj w' hv' ht']
  constructor
  · rintro ⟨z, k, u, hu⟩
    have h1 := h₀.corresponds_smul (h₀.corresponds_mark k u) 1 z
    rw [one_smul, Sum.smul_inl, hu] at h1
    obtain ⟨z', hz'⟩ := h₀.exists_smul_eq h1 hr
    exact ⟨z', k, u, Sum.inl_injective hz'⟩
  · rintro ⟨z', k, u, hu⟩
    have h1 := h₀.corresponds_smul (h₀.corresponds_mark k u) z' 1
    rw [one_smul, Sum.smul_inl, hu] at h1
    obtain ⟨z, hz⟩ := h1.exists_smul_eq hr
    exact ⟨z, k, u, Sum.inl_injective hz⟩

/-- **Free vertices correspond to free vertices** in a common completion of the marks of two
manifolds. -/
theorem IsTorusSide.mem_freeVertices_iff {c : K}
    (hp : p.col (h.innerMark w v) = c ↔ ∃ t : FundamentalGroup (A x).carrier (a x),
      IsSeifertVertex h.tree v t)
    (hp' : p'.col (h'.innerMark w' v') = c ↔ ∃ t : FundamentalGroup (A y).carrier (a y),
      IsSeifertVertex h'.tree v' t)
    (h₀ : IsMarkedCompletion p.total θ (fun k u => .inl (seamMark g hA hinj x k u)) p'.total θ'
      (fun k u => .inl (seamMark g hA hinj y k u)) j q β)
    (hr : Corresponds β (.inl (h'.innerMark w' v')) (.inl (h.innerMark w v)) r) (hv : v ∈ h.inner)
    (hv' : v' ∈ h'.inner) : v ∈ h.freeVertices ↔ v' ∈ h'.freeVertices := by
  have h1 := hp.symm.trans ((Sum.inl_injective (h₀.col_eq hr)) ▸ hp')
  constructor
  · rintro ⟨t, ht, he⟩
    obtain ⟨t', ht'⟩ := h1.1 ⟨t, ht⟩
    refine ⟨t', ht', not_exists.1 ?_⟩
    rwa [← h.exists_meets_iff w h' h₀ hr hv ht hv' ht', not_exists]
  · rintro ⟨t', ht', he⟩
    obtain ⟨t, ht⟩ := h1.2 ⟨t', ht'⟩
    refine ⟨t, ht, not_exists.1 ?_⟩
    rwa [h.exists_meets_iff w h' h₀ hr hv ht hv' ht', not_exists]

end Completion

end UniversalPairing
