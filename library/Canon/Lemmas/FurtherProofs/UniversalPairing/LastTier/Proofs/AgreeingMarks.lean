/-
Marks with a common part agree over a common vertex group.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Footprints
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.MarkExchange
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.BareTori
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.RigidTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.Subtrees

/-!
# Marks with a common part

Two groups act on trees so that elements fixing one edge commute, and the stabilisers of a vertex of
the one and of a vertex of the other are the images of one group `H`.  When a mark of the one group
and a mark of the other have enough elements of `H` in common, they agree over `H`: two elements
that do not commute in two solid pieces, one element different from the identity in two bare tori,
or a large subgroup in the stabilisers of two fibre classes.  For bare tori one of them has to lie
in a solid piece of the vertex group.

## Main definitions

* `UniversalPairing.IsVertexMap T v f`: injective homomorphisms onto the stabiliser of a vertex.
* `UniversalPairing.Mark.HasSolidSide f`: marks that are no tori, and tori in solid pieces.

## Main results

* `UniversalPairing.Mark.agree_rigid`, `UniversalPairing.Mark.agree_torus`,
  `UniversalPairing.Mark.agree_fibre`: marks with a common part.
* `UniversalPairing.Mark.agree_of_footprint_eq`: marks with the same visible footprint.
-/

open SimpleGraph MulAction Function Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {G V : Type} [Group G] [MulAction G V] {T : SimpleGraph V}

/-- **Vertex maps**: a group acts on a tree so that the groups of the edges are commutative and not
cyclic, and an injective homomorphism maps another group onto the stabiliser of a vertex. -/
structure IsVertexMap {H : Type} [Group H] (T : SimpleGraph V) (v : V) (f : H →* G) : Prop extends
    IsCommutativeTree G T where
  /-- The group of an edge is not cyclic. -/
  not_isCyclic : ∀ ⦃u w : V⦄, T.Adj u w → ¬ IsCyclic ↥(stabilizer G u ⊓ stabilizer G w)
  /-- The homomorphism is injective. -/
  injective : Injective f
  /-- The image is the stabiliser of the vertex. -/
  range_eq : f.range = stabilizer G v

/-- **The maximal commutative subgroups of a solid piece** are flats. -/
theorem IsTorusTree.isFlat_of_le (hT : IsTorusTree G T)
    (hV : ∀ v, IsLatticeVertex G T v ∨ (∃ t : G, IsSeifertVertex T v t) ∨ IsKleinVertex G T v)
    (hKK : ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex G T v → ¬ IsKleinVertex G T w) {K B : Subgroup G}
    (hK : IsSolidPiece K) (hB : B ≤ K) (hcyc : ¬ IsCyclic B)
    (hcomm : ∀ g ∈ K, g ∈ B ↔ ∀ b ∈ B, Commute b g) : IsFlat B := by
  obtain ⟨v, hv, rfl⟩ := (hT.isSolidPiece_iff hV).1 hK
  obtain ⟨w, hw, hBw⟩ := hv.exists_adj hT hB (fun a ha b hb => (hcomm b (hB hb)).1 hb a ha) hcyc
  have e : B = stabilizer G v ⊓ stabilizer G w := le_antisymm (fun b hb => ⟨hB hb, hBw b hb⟩)
    fun g hg => (hcomm g hg.1).2 fun b hb =>
      hT.isCommutativeTree.commute hw _ _ (hB hb) (hBw b hb) hg.1 hg.2
  exact e ▸ hT.isFlat hV hKK hw

namespace Mark

variable {H G' V' : Type} [Group H] [Group G'] [MulAction G' V'] {T' : SimpleGraph V'} {v : V}
  {v' : V'} {f : H →* G} {f' : H →* G'}

variable (f) in
/-- **A mark that is no torus, or a torus in a solid piece** which comes from `H`. -/
def HasSolidSide : Mark G → Prop
  | torus P _ => ∃ K, IsSolidPiece K ∧ K ≤ f.range ∧ P ≤ K
  | _ => True

theorem IsRigid.hasSolidSide {w : Mark G} {K : Subgroup G} (hw : w.IsRigid K) :
    w.HasSolidSide f := by
  obtain ⟨_, rfl⟩ := hw
  trivial

theorem IsAt.hasSolidSide {w : Mark G} {P K : Subgroup G} (hw : w.IsAt P) (hK : IsSolidPiece K)
    (hKf : K ≤ f.range) (hPK : P ≤ K) : w.HasSolidSide f := by
  cases w with
  | torus P' hP' => exact ⟨K, hK, hKf, (show P' = P from hw) ▸ hPK⟩
  | fibre => trivial
  | rigid => trivial

variable (hf : IsVertexMap T v f) (hf' : IsVertexMap T' v' f')
include hf hf'

/-- **Solid pieces with two common elements that do not commute agree.** -/
theorem agree_rigid {K : Subgroup G} {K' : Subgroup G'} (hK : IsSolidPiece K)
    (hK' : IsSolidPiece K') {g k : H} (hg : f g ∈ K) (hk : f k ∈ K) (hg' : f' g ∈ K')
    (hk' : f' k ∈ K') (hgk : ¬ Commute g k) :
    (rigid K hK).Agree f f' (rigid K' hK') := by
  have key : ∀ {G V : Type} [Group G] [MulAction G V] {T : SimpleGraph V} {v : V} {f : H →* G},
      IsVertexMap T v f → ∀ {K : Subgroup G}, IsSolidPiece K → f g ∈ K → f k ∈ K →
        ∃ L : Subgroup H, L.map f = K ∧ IsRigidPiece L ∧ g ∈ L ∧ k ∈ L := by
    intro G V _ _ T v f hf K hK hg hk
    obtain ⟨w, hw, -⟩ :=
      IsUnsplit.existsUnique_le_stabilizer hK.isRigidPiece.1 hf.toIsCommutativeTree
    have hmem : ∀ x, f x • v = v := fun x => hf.range_eq.le ⟨x, rfl⟩
    obtain rfl : w = v := by
      by_contra hne
      exact hgk ((commute_of_fix_two hf.isTree hf.adj_smul hf.commute hne (hw hg) (hmem g) (hw hk)
        (hmem k)).of_map hf.injective)
    have e : (K.comap f).map f = K := Subgroup.map_comap_eq_self (hf.range_eq.symm ▸ hw)
    exact ⟨K.comap f, e, (isRigidPiece_map_iff hf.toIsCommutativeTree hf.injective hf.range_eq).1
      (e.symm ▸ hK.isRigidPiece), hg, hk⟩
  obtain ⟨L, hL, hL1, hL2, hL3⟩ := key hf hK hg hk
  obtain ⟨L', hL', hL1', hL2', hL3'⟩ := key hf' hK' hg' hk'
  exact ⟨L, hL, (hL1.eq_of_not_commute hL1' ⟨hL2, hL2'⟩ ⟨hL3, hL3'⟩ hgk) ▸ hL'⟩

/-- **Bare tori with a common element agree** when one of them lies in a solid piece. -/
theorem agree_torus {W : Type} [MulAction G' W] {R : SimpleGraph W} (hR : IsTorusTree G' R)
    (hV : ∀ v, IsLatticeVertex G' R v ∨ (∃ t : G', IsSeifertVertex R v t) ∨ IsKleinVertex G' R v)
    (hKK : ∀ ⦃v w⦄, R.Adj v w → IsKleinVertex G' R v → ¬ IsKleinVertex G' R w) {K P : Subgroup G}
    (hK : IsSolidPiece K) (hKf : K ≤ f.range) (hPK : P ≤ K) {P' : Subgroup G'} (hP : IsBareTorus P)
    (hP' : IsBareTorus P') {l : H} (hlP : f l ∈ P) (hlP' : f' l ∈ P') (hl : l ≠ 1) :
    (torus P hP).Agree f f' (torus P' hP') := by
  have e : (P.comap f).map f = P := Subgroup.map_comap_eq_self (hPK.trans hKf)
  have eK : (K.comap f).map f = K := Subgroup.map_comap_eq_self hKf
  have hK' : IsSolidPiece ((K.comap f).map f') :=
    (isSolidPiece_map_iff hf'.toIsCommutativeTree hf'.injective hf'.range_eq).2
      ((isSolidPiece_map_iff hf.toIsCommutativeTree hf.injective hf.range_eq).1 (eK.symm ▸ hK))
  have hflat : IsFlat ((P.comap f).map f') := by
    refine hR.isFlat_of_le hV hKK hK' (Subgroup.map_mono (Subgroup.comap_mono hPK))
      (fun h => hP.not_isCyclic ?_) ?_
    · have h1 := isCyclic_of_surjective (((P.comap f).equivMapOfInjective f'
        hf'.injective).symm.trans ((P.comap f).equivMapOfInjective f hf.injective))
        (MulEquiv.surjective _)
      rwa [e] at h1
    · rintro _ ⟨g, -, rfl⟩
      rw [Subgroup.mem_map_iff_mem hf'.injective]
      refine ⟨fun hg => ?_, fun hg => hP.toIsFlat.mem fun b hb => ?_⟩
      · rintro _ ⟨b, hb, rfl⟩
        exact ((hP.commute hb hg).of_map hf.injective).map f'
      · obtain ⟨b, rfl⟩ := hPK.trans hKf hb
        exact ((hg _ ⟨b, hb, rfl⟩).of_map hf'.injective).map f
  exact ⟨P.comap f, e, (hR.eq_of_isBareTorus hV hKK hP' hflat
    ((map_ne_one_iff _ hf'.injective).2 hl) hlP' ⟨l, hlP, rfl⟩).symm⟩

/-- **Fibre classes that are kept by one large subgroup agree.** -/
theorem agree_fibre
    (hG' : ∀ ⦃c d : PowerClass G'⦄, IsFibreClass c → IsFibreClass d →
      IsLarge (stabilizer G' c ⊓ stabilizer G' d) → c = d) {c : PowerClass G} {c' : PowerClass G'}
    (hc : IsFibreClass c) (hc' : IsFibreClass c') {M : Subgroup H} (hM : IsLarge M)
    (hMc : ∀ x ∈ M, f x • c = c) (hMc' : ∀ x ∈ M, f' x • c' = c') :
    (fibre c hc).Agree f f' (fibre c' hc') := by
  obtain ⟨a, ha, b, hb, hab⟩ := hM.exists_not_commute
  have hmem : ∀ x, f x • v = v := fun x => hf.range_eq.le ⟨x, rfl⟩
  obtain ⟨d, rfl⟩ := PowerClass.meets_range.1 (hf.range_eq.symm ▸ hc.meets_stabilizer
    hf.toIsCommutativeTree (hMc _ (mul_mem ha ha)) (hMc _ (mul_mem hb hb)) (hmem _) (hmem _)
    fun h => hab (h.of_map hf.injective))
  have hMd : ∀ x ∈ M, x • d = d := fun x hx => PowerClass.map_injective hf.injective
    ((PowerClass.map_smul f x d).trans (hMc x hx))
  have hle : M.map f' ≤ stabilizer G' (d.map f') := by
    rintro _ ⟨x, hx, rfl⟩
    exact (PowerClass.map_smul f' x d).symm.trans (congrArg _ (hMd x hx))
  have hle' : M.map f' ≤ stabilizer G' c' := by
    rintro _ ⟨x, hx, rfl⟩
    exact hMc' x hx
  have hM' := (isLarge_map_iff hf'.injective).2 hM
  refine ⟨d, rfl, (hG' hc' ⟨fun e => hc.ne_one ?_, hM'.mono hle⟩ (hM'.mono (le_inf hle' hle))).symm⟩
  have h1 : d = .mk 1 := PowerClass.map_injective hf'.injective (by
    rw [e, PowerClass.map_mk, map_one])
  rw [h1, PowerClass.map_mk, map_one]

/-- **Marks with the same visible footprint agree**, for tori if one of them has a solid side. -/
theorem agree_of_footprint_eq {W : Type} [MulAction G' W] {R : SimpleGraph W}
    (hR : IsTorusTree G' R)
    (hV : ∀ v, IsLatticeVertex G' R v ∨ (∃ t : G', IsSeifertVertex R v t) ∨ IsKleinVertex G' R v)
    (hKK : ∀ ⦃v w⦄, R.Adj v w → IsKleinVertex G' R v → ¬ IsKleinVertex G' R w)
    (hG' : ∀ ⦃c d : PowerClass G'⦄, IsFibreClass c → IsFibreClass d →
      IsLarge (stabilizer G' c ⊓ stabilizer G' d) → c = d) {P : Type} [Group P] {k : P →* H}
    (hk : Injective k) {w : Mark G} {w' : Mark G'} (hw : (w.footprint (f.comp k)).IsVisible)
    (h : w'.footprint (f'.comp k) = w.footprint (f.comp k)) (hs : w.HasSolidSide f) :
    w.Agree f f' w' := by
  obtain ⟨h1, h2, h3⟩ := Footprint.ext_iff.1 h
  have hc : w'.colour = w.colour :=
    (colour_toFootprint w').symm.trans (h1.trans (colour_toFootprint w))
  match w, w', hc with
  | fibre c hc, fibre c' hc', _ =>
    rcases hw with ⟨x, hx⟩ | hw
    · exact ⟨.mk (k x), hx, h2.ge hx⟩
    · refine agree_fibre hf hf' hG' hc hc' ((isLarge_map_iff hk).2 hw) ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact hx
      · rintro _ ⟨x, hx, rfl⟩
        exact h3.ge hx
  | rigid K hK, rigid K' hK', _ =>
    obtain ⟨x, hx, y, hy, hxy⟩ := hw
    exact agree_rigid hf hf' hK hK' hx hy (h3.ge hx) (h3.ge hy) fun h => hxy (h.of_map hk)
  | torus A hA, torus A' hA', _ =>
    obtain ⟨K, hK, hKf, hAK⟩ := hs
    obtain ⟨⟨x, hx⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hw
    exact agree_torus hf hf' hR hV hKK hK hKf hAK hA hA' hx (h3.ge hx)
      ((map_ne_one_iff k hk).2 fun e => hx1 (Subtype.ext e))

end Mark

end UniversalPairing
