/-
The edges of the framed pieces of a part of a closed manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.ClosedUnion
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.PieceExchange
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.TorusFlats
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.PushedCut
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.VertexTypes
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.SideFlats
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.UnionRegions

/-!
# The tori of the framed pieces

Let a closed three-manifold be the union of two manifolds with the same boundary.  Its framed tori
and darts carry elements of its group.  If these elements come from the first part, and the pieces
next to the torus are seen in this part, then the torus belongs to the tree of tori of the part: it
is no torus inside of a Seifert piece of the part.

## Main results

* `UniversalPairing.IsTorusSide.mem_range_of_conj_mem`: elements that are not in the boundary.
* `UniversalPairing.IsTorusSide.exists_adj_of_isFibreClass`,
  `UniversalPairing.IsTorusSide.exists_adj_of_isLatticeVertex`: tori next to two fibre classes, and
  tori next to a solid piece.
* `UniversalPairing.IsTorusSide.exists_adj_of_framedTori`,
  `UniversalPairing.IsTorusSide.exists_adj_of_framedDarts`: the free pieces of the part.
-/

noncomputable section

open Function MulAction Set Topology BordismB FieldTheoryResults.UniversalPairing
open LowDimensionalTopology.Splitting Canon.TreeSplitting
open Canon (Piece TwoSidedCut)
open NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold ContDiff

namespace UniversalPairing

/-- An element of the group of a Seifert vertex that fixes no other vertex, up to powers, is in no
fibre class of a larger group, unless it is in that of the fibre. -/
theorem IsSeifertVertex.mk_eq_of_isFibreClass {G Γ V : Type*} [Group G] [Group Γ] [MulAction G V]
    {T : SimpleGraph V} {v : V} {t x : G} (hv : IsSeifertVertex T v t) {f : G →* Γ}
    (hf : Injective f) (hxv : x • v = v)
    (huniq : ∀ u, (PowerClass.mk x).Meets (stabilizer G u) → u = v)
    (hmem : ∀ n : ℤ, n ≠ 0 → ∀ k : Γ, k⁻¹ * f (x ^ n) * k ∈ f.range → k ∈ f.range)
    (hc : IsFibreClass (PowerClass.mk (f x))) : PowerClass.mk x = .mk t := by
  let F : stabilizer G v →* Γ := f.comp (stabilizer G v).subtype
  have hF : Injective F := hf.comp (stabilizer G v).subtype_injective
  refine (hv.isFibreClass_iff (c := .mk ⟨x, hxv⟩)).1 ⟨fun e => hc.ne_one ?_,
    (isLarge_map_iff hF).1 (hc.isLarge.mono fun k hk => ?_)⟩
  · exact (congrArg (PowerClass.map F) e).trans (congrArg PowerClass.mk (map_one F))
  · obtain ⟨m, n, hm, hn, e⟩ := PowerClass.mem_stabilizer_mk.1 hk
    obtain ⟨g, rfl⟩ := hmem n hn k ⟨x ^ m, by rw [map_zpow, map_zpow, ← e]; group⟩
    have e' : g * x ^ m * g⁻¹ = x ^ n := hf (by
      rw [map_mul, map_mul, map_inv, map_zpow, map_zpow, e])
    have hg : g • v = v := huniq _ ⟨x ^ n, by
      rw [mem_stabilizer_iff, ← e', smul_smul, inv_mul_cancel_right, mul_smul,
        zpow_mem (mem_stabilizer_iff.2 hxv) m], PowerClass.mk_zpow x hn⟩
    exact ⟨⟨g, hg⟩, PowerClass.mem_stabilizer_mk.2 ⟨m, n, hm, hn, Subtype.ext e'⟩, rfl⟩

section Part

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {α : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {β : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B α β X i j)

variable {C : TwoSidedCut A.carrier} {p : A.carrier} {ι : Type*} {s : ι → S.carrier}
  {g : ∀ k, Path p (boundaryInclusion A (s k))} (hA : IsTorusSide C g)

include hA in
/-- What fixes a lifted component of the boundary fixes the vertex of this component. -/
theorem IsTorusSide.exists_mem_boundaryVertices (e : Piece p (range (boundaryInclusion A))) :
    ∃ b ∈ boundaryVertices (FundamentalGroup A.carrier p) hA.vertex,
      ∀ x : FundamentalGroup A.carrier p, x • e = e → x • b = b := by
  obtain ⟨_, ⟨t, rfl⟩, q, rfl⟩ := e.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have key := fun t => cutSet_subset_compl C (hA.isLeastCut.boundaryInclusion_mem t)
  refine ⟨_, hA.boundaryVertex_mem (key t) γ, fun x hx => ?_⟩
  obtain ⟨η, hη, rfl⟩ := (smul_of_eq_of_iff _ _ γ γ x).1 hx
  obtain ⟨η, rfl⟩ := exists_map_path_eq A.isBoundary_boundaryMap.2.1 (f := boundaryInclusion A) η hη
  by_cases ht : boundaryInclusion A t ∈ torusBoundary A.carrier
  · rw [boundaryVertex_of_mem _ ht]
    exact congrArg Sum.inr ((smul_of_eq_of_iff ht ht γ γ _).2
      ⟨_, apply_mem_torusBoundary (range_boundaryMap A) η ht, rfl⟩)
  · rw [boundaryVertex_of_notMem _ ht]
    exact congrArg Sum.inl ((smul_of_eq_of_iff (key t) (key t) γ γ _).2 ⟨_, fun r => key _, rfl⟩)

variable [ConnectedSpace X.carrier]
  (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p))
include hA hSB

/-- **Elements off the boundary** of a part of a union are carried to the part only by elements of
the part. -/
theorem IsTorusSide.mem_range_of_conj_mem {x : FundamentalGroup A.carrier p}
    (hx : ∀ b ∈ boundaryVertices (FundamentalGroup A.carrier p) hA.vertex, x • b ≠ b)
    {k : FundamentalGroup X.carrier (unionLeft h p)}
    (hk : k⁻¹ * FundamentalGroup.map (unionLeft h) p x * k ∈
      (FundamentalGroup.map (unionLeft h) p).range) :
    k ∈ (FundamentalGroup.map (unionLeft h) p).range := by
  have hrefl : peripheral (unionLeft h) (Path.refl _) = FundamentalGroup.map (unionLeft h) p := by
    rw [peripheral, mulEquivOfPath_refl]
    rfl
  have hT := isTree_union h (unionLeft h p)
  have hadj := preservesAdj_seamGraph (range i) (range j) (unionLeft h p)
  have hM := isVertexModel_left h hA.injective_map hSB (.refl (unionLeft h p))
  rw [hrefl] at hM
  generalize (Sum.inl (Piece.of (mem_range_self (f := i) p) (qmk (.refl (unionLeft h p)))) :
    Piece (unionLeft h p) (range i) ⊕ Piece (unionLeft h p) (range j)) = o at hM
  rw [hM.range_eq] at hk ⊢
  by_contra hne
  have hxo := hM.range_eq.le ⟨x, rfl⟩
  have hxk : FundamentalGroup.map (unionLeft h) p x • k • o = k • o := by
    rw [← inv_smul_eq_iff, smul_smul, smul_smul]
    exact hk
  obtain ⟨y, hy, hb⟩ := exists_adj_between hT (p := o) (q := k • o) (Ne.symm hne)
  have hxy := smul_eq_of_between hT hadj hxo hxk hb
  obtain ⟨e, rfl⟩ := hM.adj_iff.1 hy
  rw [← hM.smul_edge] at hxy
  obtain ⟨b, hb, hbe⟩ := hA.exists_mem_boundaryVertices e
  exact hx b hb (hbe x (hM.injective_edge hxy))

variable [ConnectedSpace A.carrier] [Nonempty S.carrier]
  {F : Subgroup (FundamentalGroup A.carrier p)}

/-- **The torus between two fibre classes** of a union, if it comes from a part. -/
theorem IsTorusSide.exists_adj_of_isFibreClass (hF : IsFlat F) (e : F ≃* Multiplicative (ℤ × ℤ))
    (hc : ∃ x ∈ F, ∃ y ∈ F, x ≠ 1 ∧ y ≠ 1 ∧ PowerClass.mk x ≠ .mk y ∧
      IsFibreClass (PowerClass.mk (FundamentalGroup.map (unionLeft h) p x)) ∧
      IsFibreClass (PowerClass.mk (FundamentalGroup.map (unionLeft h) p y))) :
    ∃ v w, hA.tree.Adj v w ∧ stabilizer (FundamentalGroup A.carrier p) (v, w) = F := by
  refine (hF.exists_adj_or hA.isTorusTree hA.isCuspVertex_or hA.not_isKleinVertex_of_adj
    (fun v t hv => hA.stabilizer_mk hv) e fun v w hvw => hA.isFlat hvw).resolve_right ?_
  rintro ⟨v, t, hv, hcusp, hFv, -, H⟩
  have key : ∀ x ∈ F, x ≠ 1 → PowerClass.mk x ≠ .mk t →
      ¬ IsFibreClass (PowerClass.mk (FundamentalGroup.map (unionLeft h) p x)) := by
    intro x hx hx1 hxt hc
    refine hxt (hv.mk_eq_of_isFibreClass ((injective_map_union h hA.injective_map hSB).1 p) (hFv hx)
      (H x hx hx1 hxt) (fun n hn k hk => hA.mem_range_of_conj_mem h hSB (fun b hb hb' => ?_) hk) hc)
    refine hcusp (H x hx hx1 hxt b ⟨x ^ n, hb', PowerClass.mk_zpow x hn⟩ ▸ hA.isCuspVertex hb)
  obtain ⟨x, hx, y, hy, hx1, hy1, hxy, h1, h2⟩ := hc
  by_cases hxt : PowerClass.mk x = .mk t
  · exact key y hy hy1 (fun e => hxy (hxt.trans e.symm)) h2
  · exact key x hx hx1 hxt h1

/-- **The torus of an edge at a solid piece** of a union, if it comes from a part in which the group
of the solid piece is not commutative. -/
theorem IsTorusSide.exists_adj_of_isLatticeVertex {U : Type}
    [MulAction (FundamentalGroup X.carrier (unionLeft h p)) U] {R : SimpleGraph U}
    (hR : IsTorusTree (FundamentalGroup X.carrier (unionLeft h p)) R) {u w : U}
    (hu : IsLatticeVertex (FundamentalGroup X.carrier (unionLeft h p)) R u) (huw : R.Adj u w)
    (hflat : IsFlat (F.map (FundamentalGroup.map (unionLeft h) p)))
    (hF : F.map (FundamentalGroup.map (unionLeft h) p) = stabilizer _ u ⊓ stabilizer _ w)
    (hK : ∃ x y : FundamentalGroup A.carrier p, FundamentalGroup.map (unionLeft h) p x • u = u ∧
      FundamentalGroup.map (unionLeft h) p y • u = u ∧ ¬ Commute x y) :
    ∃ v w, hA.tree.Adj v w ∧ stabilizer (FundamentalGroup A.carrier p) (v, w) = F := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) A.carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hinj := (injective_map_union h hA.injective_map hSB).1
  have hrefl : peripheral (unionLeft h) (Path.refl _) = FundamentalGroup.map (unionLeft h) p := by
    rw [peripheral, mulEquivOfPath_refl]
    rfl
  have hT := hA.isTorusTree
  have e := (F.equivMapOfInjective _ (hinj p)).trans
    ((MulEquiv.subgroupCongr hF).trans (hR.edge huw).some)
  refine ((IsFlat.of_map (hinj p) hflat).exists_adj_or hT hA.isCuspVertex_or
    hA.not_isKleinVertex_of_adj (fun v t hv => hA.stabilizer_mk hv) e
    fun v w hvw => hA.isFlat hvw).resolve_right ?_
  rintro ⟨v, t, hv, hcusp, hFv, ht, H⟩
  obtain ⟨v, rfl⟩ := hv.exists_inl hT
  -- the union cut along the surface in the part
  have hopen : IsOpenEmbedding (unionLeft h ∘ C.collar) := by
    refine ⟨(isClosedEmbedding_unionLeft h).isEmbedding.comp C.isOpenEmbedding.isEmbedding, ?_⟩
    rw [range_comp]
    exact isOpen_image_unionLeft h C.isOpenEmbedding.isOpen_range fun s hs =>
      disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (M := A.carrier))
        (hA.range_subset_interior hs) (A.isBoundary_boundaryMap.2.2.1.le ⟨s, rfl⟩)
  obtain ⟨D, φ, hD, hφ, hφs, hrange, hedge⟩ := exists_pushedTree
    (isClosedEmbedding_unionLeft h).isEmbedding C hopen (.refl (unionLeft h p)) hinj
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := A.carrier))
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 3) (M := X.carrier))
    fun v w hvw x y h1 h2 h3 h4 => hT.isCommutativeTree.commute (a := .inl v) (b := .inl w) hvw x y
      (congrArg Sum.inl h1) (congrArg Sum.inl h2) (congrArg Sum.inl h3) (congrArg Sum.inl h4)
  rw [hrefl] at hφs hrange
  obtain ⟨q, hq, -⟩ := hu.isUnsplit.existsUnique_le_stabilizer hD
  have hxF : ∀ x ∈ F, FundamentalGroup.map (unionLeft h) p x • u = u ∧
      FundamentalGroup.map (unionLeft h) p x • w = w := fun x hx => hF.le ⟨x, hx, rfl⟩
  have hfix : ∀ {x : FundamentalGroup A.carrier p} {v},
      FundamentalGroup.map (unionLeft h) p x • φ v = φ v ↔ x • v = v := fun {x v} => by
    rw [← hφs, hφ.eq_iff]
  -- the vertex of the solid piece
  obtain rfl : q = φ v := by
    by_contra hne
    obtain ⟨x, hx, hx1, hxt⟩ := (isTorusGroup_of_mulEquiv e).exists_mk_ne (.mk t)
    replace H := H x hx hx1 hxt
    have hxv := hfix.2 (Sum.inl_injective (hFv hx))
    obtain ⟨z, hz, hzb⟩ := exists_adj_between hD.isTree (Ne.symm hne)
    have hxz := smul_eq_of_between hD.isTree hD.adj_smul hxv (hq (hxF x hx).1) hzb
    obtain ⟨k, v₁, w₁, hvw, h1, rfl⟩ := hedge hz
    have hconj : ∀ {y}, FundamentalGroup.map (unionLeft h) p x • k • φ y = k • φ y →
        (k⁻¹ * FundamentalGroup.map (unionLeft h) p x * k) • φ y = φ y := fun hy => by
      rw [mul_smul, mul_smul, hy, inv_smul_smul]
    obtain ⟨k, rfl⟩ := hA.mem_range_of_conj_mem h hSB (x := x) (k := k) (fun b hb hb' =>
      hcusp (H b ⟨x, hb', rfl⟩ ▸ hA.isCuspVertex hb))
      (hrange hvw _ (hconj (h1.symm ▸ hxv)) (hconj hxz))
    rw [← hφs, hφ.eq_iff] at h1
    rw [← hφs, hfix] at hxz
    have h2 := H (.inl (k • w₁)) ⟨x, congrArg Sum.inl hxz, rfl⟩
    rw [← h1] at h2
    exact hvw.ne' (smul_left_cancel k (Sum.inl_injective h2))
  -- the elements of the solid piece that come from the part keep the class of the fibre
  have hmem : ∀ x, FundamentalGroup.map (unionLeft h) p x • u = u → x ∈ F := fun x hx => by
    have hxw := hR.smul_adj (FundamentalGroup.map (unionLeft h) p x) huw
    rw [hx] at hxw
    obtain ⟨htu, htw⟩ := hxF t ht
    have h1 : FundamentalGroup.map (unionLeft h) p (x * t * x⁻¹) •
        FundamentalGroup.map (unionLeft h) p x • w =
          FundamentalGroup.map (unionLeft h) p x • w := by
      rw [map_mul, map_mul, map_inv, mul_smul, inv_smul_smul, mul_smul, htw]
    refine (Subgroup.mem_map_iff_mem (hinj p)).1 (hF.ge ⟨hx, ?_⟩)
    refine hu.eq_of_smul_eq hxw huw ((map_ne_one_iff _ (hinj p)).2 hv.ne_one) htu ?_ htw
    rcases hv.isFibreOf.2 x (congrArg Sum.inl (hfix.1 (hq hx))) with h2 | h2
    · rwa [h2] at h1
    · rwa [h2, map_inv, inv_smul_eq_iff, eq_comm] at h1
  obtain ⟨x, y, hx, hy, hxy⟩ := hK
  exact hxy ((isTorusGroup_of_mulEquiv e).commute (hmem x hx) (hmem y hy))

end Part

section Pieces

variable {S : ClosedOrientedManifold 2} [Nonempty S.carrier] {X : ClosedOrientedManifold 3}
  [ConnectedSpace X.carrier] {A : Bool → SigmaManifold S} {M : ConnectedComponents S.carrier → Type}
  {J : Type} {s t : J → ConnectedComponents S.carrier} {W : ∀ x, BasedMarks (A x) (Fin 3) M s t}
  {U : UnionMarks marks W} {x y : Bool} [ConnectedSpace (A x).carrier]
  {α : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {β : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {i : (A x).carrier → X.carrier}
  {j : (A y).carrier → X.carrier} {h₀ : (A x).IsUnionAlong (A y) α β X i j}
  {C : TwoSidedCut (A x).carrier} (h : IsTorusSide C (W x).arc)
  (hB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion (A y)) p))
include hB

/-- **The free framed tori** of a part carry the groups of its tori. -/
theorem IsTorusSide.exists_adj_of_framedTori {m n : ℤ} (p : (U.freePieces (framedTori m n) h₀).Pt) :
    ∃ v w, h.tree.Adj v w ∧ range (fun q => (U.freePieces (framedTori m n) h₀).val q p) =
      stabilizer (FundamentalGroup (A x).carrier (W x).base) (v, w) := by
  obtain ⟨⟨⟨⟨τ, f⟩, hτ, -⟩, w, v⟩, -, hv, -⟩ := p
  replace hτ : IsTorusMarking {c | IsFibreClass c} τ m n := hτ
  replace hv : ∀ q, τ q = FundamentalGroup.map (unionLeft h₀) (W x).base (v q) := hv
  have hi := (injective_map_union h₀ h.injective_map hB).1 (W x).base
  have hF : (τ.range.comap (FundamentalGroup.map (unionLeft h₀) _)).map
      (FundamentalGroup.map (unionLeft h₀) (W x).base) = τ.range := Subgroup.map_comap_eq_self (by
    rintro _ ⟨q, rfl⟩
    exact ⟨v q, (hv q).symm⟩)
  have hmem : ∀ q, v q ∈ τ.range.comap (FundamentalGroup.map (unionLeft h₀) _) := fun q => ⟨q, hv q⟩
  have e := (Subgroup.equivMapOfInjective _ _ hi).trans
    ((MulEquiv.subgroupCongr hF).trans (MonoidHom.ofInjective hτ.injective).symm)
  have hE := isTorusGroup_of_mulEquiv e
  have hflat : IsFlat (τ.range.comap (FundamentalGroup.map (unionLeft h₀) (W x).base)) := by
    refine ⟨le_antisymm (fun z hz => ?_) fun z hz k hk => hE.commute hk hz, hE.not_isCyclic⟩
    have key : ∀ q, FundamentalGroup.map (unionLeft h₀) (W x).base z ∈
        stabilizer _ (PowerClass.mk (τ q)) := fun q => by
      rw [mem_stabilizer_iff, PowerClass.smul_mk, hv, ← map_mul, ← hz _ (hmem q), map_mul,
        mul_inv_cancel_right]
    exact hτ.range_eq.ge ⟨key _, key _⟩
  have key : ∀ {q}, IsFibreClass (PowerClass.mk (τ q)) → v q ≠ 1 ∧
      IsFibreClass (PowerClass.mk (FundamentalGroup.map (unionLeft h₀) (W x).base (v q))) :=
    fun {q} hc => ⟨fun e => hc.ne_one (by rw [hv, e, map_one]), hv q ▸ hc⟩
  have hne : PowerClass.mk (v (.ofAdd (1, 0))) ≠ .mk (v (.ofAdd (m, n))) := fun e => hτ.ne (by
    rw [hv, hv]
    exact congrArg (PowerClass.map _) e)
  obtain ⟨a, b, hab, e⟩ := h.exists_adj_of_isFibreClass h₀ hB hflat e ⟨_, hmem _, _, hmem _,
    (key hτ.left).1, (key hτ.right).1, hne, (key hτ.left).2, (key hτ.right).2⟩
  refine ⟨a, b, hab, Eq.trans ?_ (congrArg SetLike.coe e.symm)⟩
  exact Subset.antisymm (range_subset_iff.2 hmem) fun z ⟨q, hq⟩ => ⟨q, hi ((hv q).symm.trans hq)⟩

/-- **The free darts** of a part carry the groups of its tori, if their solid pieces are visible. -/
theorem IsTorusSide.exists_adj_of_framedDarts (hX : IsToral X) {Q : Type} [Group Q]
    {T₀ : Subgroup Q} (hT₀ : IsFlat T₀) (hvis : ∀ w, ((U.mark (isPart_left h₀) w).footprint
      (FundamentalGroup.map (unionLeft h₀) (W x).base)).IsVisible)
    (p : (U.freePieces (framedDarts T₀) h₀).Pt) :
    ∃ v w, h.tree.Adj v w ∧ range (fun q => (U.freePieces (framedDarts T₀) h₀).val q p) =
      stabilizer (FundamentalGroup (A x).carrier (W x).base) (v, w) := by
  obtain ⟨⟨⟨⟨θ, f⟩, ⟨hθ, hK, e⟩, -⟩, w, v⟩, hw, hv, -⟩ := p
  replace hθ : Injective θ := hθ.1
  replace hw : ∀ o, f o = U.mark (isPart_left h₀) (w o) := hw
  replace hv : ∀ q : T₀, θ q = FundamentalGroup.map (unionLeft h₀) (W x).base (v q) := hv
  have hi := (injective_map_union h₀ h.injective_map hB).1 (W x).base
  obtain ⟨V, _, R, hR, hV, hKK⟩ := hX.exists_isTorusTree (unionLeft h₀ (W x).base)
  obtain ⟨u, hu, hKu⟩ := (hR.isSolidPiece_iff hV).1 hK
  have hle : T₀.map θ ≤ stabilizer _ u := hKu ▸ Subgroup.map_le_range θ T₀
  obtain ⟨b, hb, hfix⟩ := hu.exists_adj hR hle (by
    rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩
    exact (hT₀.commute hq hr).map θ) fun hc => hT₀.not_isCyclic
      (isCyclic_of_surjective (T₀.equivMapOfInjective θ hθ).symm (MulEquiv.surjective _))
  have hE : T₀.map θ = stabilizer _ u ⊓ stabilizer _ b := by
    refine le_antisymm (fun z hz => ⟨hle hz, hfix z hz⟩) fun z hz => ?_
    obtain ⟨q, rfl⟩ := hKu.le hz.1
    refine ⟨q, hT₀.mem fun r hr => .of_map hθ ?_, rfl⟩
    exact hR.isCommutativeTree.commute hb _ _ (hle ⟨r, hr, rfl⟩) (hfix _ ⟨r, hr, rfl⟩) hz.1 hz.2
  have hF : ((T₀.map θ).comap (FundamentalGroup.map (unionLeft h₀) _)).map
      (FundamentalGroup.map (unionLeft h₀) (W x).base) = T₀.map θ := Subgroup.map_comap_eq_self (by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨v ⟨q, hq⟩, (hv ⟨q, hq⟩).symm⟩)
  have hK' := hvis (w false)
  rw [← hw, show f false = _ from e] at hK'
  obtain ⟨z, hz, z', hz', hne⟩ := hK'
  obtain ⟨c, d, hcd, e⟩ := h.exists_adj_of_isLatticeVertex h₀ hB hR hu hb
    (hF.symm ▸ hE.symm ▸ hR.isFlat hV hKK hb) (hF.trans hE) ⟨z, z', hKu.ge hz, hKu.ge hz', hne⟩
  refine ⟨c, d, hcd, Eq.trans ?_ (congrArg SetLike.coe e.symm)⟩
  refine Subset.antisymm (range_subset_iff.2 fun q => ⟨q, q.2, hv q⟩) fun z ⟨q, hq, hz⟩ => ?_
  exact ⟨⟨q, hq⟩, hi ((hv ⟨q, hq⟩).symm.trans hz)⟩

end Pieces

end UniversalPairing
