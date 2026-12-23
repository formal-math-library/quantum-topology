import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.BoundaryCorners
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.CornerCycle
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.CornerLimit

/-!
# The limit of the Weyl and rotation image at a corner

Let the coordinates of a family of framed local systems have limits, with the coordinates of the
side after a corner tending to zero.  Rotate the special points and apply the longest element at
the punctures.  In the frame of that side the new flag at the corner tends to the flag of the
following corner: at a special point it is carried back along the chain down to the boundary side,
at a puncture it is fixed by the monodromy round the cycle of corners.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_chain_to_boundary`: the chain at a special point.
* `GarsideBaxter.DonaldsonThomas.tendstoRep_cornerImage`: the limit.
-/

open Surface Filter Topology Function FockGoncharov
open scoped MatrixGroups Manifold

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] {P : Finset M} {F E : Type*}
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- **The chain at a special point** stops at a side without mate. -/
theorem exists_chain_to_boundary {q : F × Fin 3}
    (hq : (cornerPoint T q : M) ∈ TopManifold.boundary 2 M) :
    ∃ n, (∀ s < n, ∃ q', T.IsMate ((nextCorner T)^[s] q) q') ∧
      ¬ ∃ q', T.IsMate ((nextCorner T)^[n] q) q' := by
  induction q using wellFounded_boundaryStep.induction (r := BoundaryStep T) with
  | h q ih =>
    by_cases hm : ∃ q', T.IsMate q q'
    · have hglue := cornerGlued_nextCorner hm
      have hq' : (cornerPoint T (nextCorner T q) : M) ∈ TopManifold.boundary 2 M :=
        cornerPoint_eq_of_cornerGlued hglue ▸ hq
      obtain ⟨n, hlt, hn⟩ := ih _ ⟨hglue, hq⟩ hq'
      refine ⟨n + 1, fun s hs => ?_, by rwa [iterate_succ_apply]⟩
      cases s with
      | zero => exact hm
      | succ s => rw [iterate_succ_apply]; exact hlt s (by omega)
    · exact ⟨0, fun s hs => absurd hs (Nat.not_lt_zero s), hm⟩

variable {m : ℕ}

/-- **The new flag at a corner tends to the next one**, in the frame of the side after the corner,
when the coordinates on this side tend to zero. -/
theorem tendstoRep_cornerImage {α : Type*} {l : Filter α} (hm : 0 < m)
    {x : α → Cluster.InnerVertex T.side m → ℝ} {x₀ : Cluster.InnerVertex T.side m → ℝ}
    (hpos : ∀ᶠ a in l, ∀ v, 0 < x a v) (hx : Tendsto x l (𝓝 x₀))
    {L L₁ L₂ : α → FramedLocalSystem ℝ m P}
    (hL : ∀ᶠ a in l, HasInnerCoordinates T (L a) (x a) ∧ IsRotationImage T (L a) (L₁ a) ∧
      IsWeylImage (fun _ => Fin.revPerm) (L₁ a) (L₂ a))
    {G G₂ : α → F → Fin 3 → Flag ℝ m}
    (hG : ∀ a f i, IsCornerFlag T (L a) f i triangleCentre (G a f i))
    (hG₂ : ∀ a f i, IsCornerFlag T (L₂ a) f i triangleCentre (G₂ a f i)) (f : F) (i : Fin 3)
    (hside : (∃ q', T.IsMate (f, i) q') → ∀ k, 0 < k → k < m → sideValues T x₀ (f, i) k = 0) :
    TendstoRep QuotientGroup.mk l (fun a => projFrame (sideTriple (G a) (f, i)) • G₂ a f i)
      ((revFrame : GL (Fin m) ℝ) : Flag ℝ m) := by
  choose G₁ hG₁ using fun a => exists_centreFlags T (L₁ a)
  set c : ℕ → F × Fin 3 := fun s => (nextCorner T)^[s] (f, i)
  set q' : ℕ → F × Fin 3 := fun s => ((c (s + 1)).1, (c (s + 1)).2 + 2)
  have hc : ∀ s, c (s + 1) = ((q' s).1, (q' s).2 + 1) := fun s => by
    simp only [q', add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero]
  have hmate : ∀ s, (∃ p, T.IsMate (c s) p) → T.IsMate (c s) (q' s) := fun s hs => by
    have h := isMate_mateSide hs
    simp only [q', c, iterate_succ_apply', nextCorner_eq h, add_assoc,
      show (1 : Fin 3) + 2 = 0 from rfl, add_zero]
    exact h
  -- the limits of the coordinates along the chain
  have hev : ∀ᶠ a in l, ∀ v, x a v ≠ 0 := hpos.mono fun a ha v => (ha v).ne'
  have hspec : ∀ᶠ a in l, (∀ g, IsGenericTriple (G a g) ∧
      ∀ w, faceValues T (x a) g w = vertexCoordinate (G a g) w.1) ∧
      ∀ p p', T.IsMate p p' → centreCrossing T (L a) p p' =
        crossingElement (sideTriple (G a) p) (sideTriple (G a) p') (sideValues T (x a) p) := by
    filter_upwards [hL, hev] with a ha hne
    exact (hasInnerCoordinates_iff hm hne (hG a)).1 ha.1
  have hgen : ∀ᶠ a in l, ∀ g, IsGenericTriple (G a g) := hspec.mono fun a ha g => (ha.1 g).1
  have hξne : ∀ᶠ a in l, ∀ s k, 0 < k → k < m → sideValues T (x a) (c s) k ≠ 0 :=
    hev.mono fun a ha s k _ _ => sideValues_ne_zero ha (c s) k
  have hξ : ∀ s k, 0 < k → k < m →
      Tendsto (fun a => sideValues T (x a) (c s) k) l (𝓝 (sideValues T x₀ (c s) k)) := by
    intro s k _ _
    simp only [sideValues]
    split_ifs
    exacts [tendsto_pi_nhds.1 hx _, tendsto_const_nhds]
  have hr : ∀ s (w : TripleIndex m),
      ∃ b, Tendsto (fun a => vertexCoordinate (G a (q' s).1) w.1) l (𝓝 b) := fun s w =>
    ⟨faceValues T x₀ (q' s).1 w, (tendsto_pi_nhds.1 hx _).congr'
      (hspec.mono fun a ha => (ha.1 _).2 w)⟩
  have hchain : ∀ᶠ a in l, ∀ n, (∀ s < n, ∃ p, T.IsMate (c s) p) →
      chainProduct (fun s => crossingElement (sideTriple (G a) (c s)) (sideTriple (G a) (q' s))
        (sideValues T (x a) (c s))) n =
      chainProduct (fun s => glueCrossing T (L a) (c s)) n := by
    filter_upwards [hspec] with a ha n hn
    exact chainProduct_congr fun s hs => by
      rw [glueCrossing_eq (hmate s (hn s hs)), ha.2 _ _ (hmate s (hn s hs))]
  by_cases hb : (cornerPoint T (f, i) : M) ∈ TopManifold.boundary 2 M
  · -- a special point: back from the boundary side
    obtain ⟨n, hn, hend⟩ := exists_chain_to_boundary hb
    have hflag : ∀ᶠ a in l, G₂ a f i =
        (chainProduct (fun s => glueCrossing T (L a) (c s)) n)⁻¹ •
          G a (c n).1 ((c n).2 + 1) := by
      filter_upwards [hL] with a ha
      obtain ⟨hls, -, hbd⟩ := (isRotationImage_iff (hG a) (hG₁ a)).1 ha.2.1
      rw [eq_inv_smul_iff, ← hbd _ _ (isBoundaryEdge_side_iff.2 hend),
        (((isWeylImage_iff _ (hG₁ a) (hG₂ a)).1 ha.2.2).2 f i).1 hb]
      have hglue : IsGluedFlags T (glueCrossing T (L a)) (G₁ a) :=
        isGluedFlags_of_localSystem_eq hls (hG₁ a)
      suffices h : ∀ k ≤ n, chainProduct (fun s => glueCrossing T (L a) (c s)) k • G₁ a f i =
          G₁ a (c k).1 (c k).2 from h n le_rfl
      intro k hk
      induction k with
      | zero => simp [chainProduct, c]
      | succ k ih =>
        rw [chainProduct, mul_smul, ih (by omega), hc k]
        exact (hglue (hmate k (hn k (by omega)))).1
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · refine (tendstoRep_const revFrame).congr ?_
      filter_upwards [hflag, hgen] with a ha hg
      rw [ha]
      simpa [chainProduct, c, sideTriple] using (projFrame_smul_first ((hg f).rotate i) hm).2.symm
    · refine (tendstoRep_chain (q := c) (q' := q') hm hc hgen hξne hξ
        (hside (hn 0 hn0)) hr hn0).congr ?_
      filter_upwards [hflag, hchain] with a ha hch
      rw [ha, hch n hn]
      rfl
  · -- a puncture: the flag fixed by the monodromy
    have hclosed := isClosedCorner_of_notMem_boundary hb
    set n := minimalPeriod (nextCorner T) (f, i)
    have hn0 : 0 < n := minimalPeriod_pos_of_mem_periodicPts hclosed.mem_periodicPts
    have hper : c n = c 0 := iterate_minimalPeriod
    refine tendstoRep_fixed (q := c) (q' := q') hm hc hgen hξne hξ (hside (hclosed 0)) hr hn0 hper
      (X := fun a => G₂ a f i) ?_
    filter_upwards [hL, hchain] with a ha hch
    obtain ⟨hls, hpt, -⟩ := (isRotationImage_iff (hG a) (hG₁ a)).1 ha.2.1
    obtain ⟨hls₂, hw⟩ := (isWeylImage_iff _ (hG₁ a) (hG₂ a)).1 ha.2.2
    refine ⟨hpt f i hb ▸ (hw f i).2 hb, ?_⟩
    rw [hch n fun s _ => hclosed s]
    have h := chainProduct_glueCrossing_smul
      (isGluedFlags_of_localSystem_eq (hls₂.trans hls) (hG₂ a)) hclosed n
    rw [show (nextCorner T)^[n] (f, i) = (f, i) from hper] at h
    exact h

end GarsideBaxter.DonaldsonThomas
