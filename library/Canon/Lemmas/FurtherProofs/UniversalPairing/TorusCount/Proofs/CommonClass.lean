/-
Two boundary components of a three-manifold have at most one class in common.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FibreKinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.PartModel
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Side

/-!
# Common elements of two boundary components

Two elements of the fundamental group of a three-manifold with incompressible boundary belong to two
different lifted boundary components, and they commute.  If some component of the boundary has a
group of infinite index, they have a common power.  Otherwise they generate a free abelian group of
rank two, so that the components are tori, and the elements fix all the tori and pieces between
them.  The first piece is then fibred, and both elements are powers of its fibre.

## Main results

* `UniversalPairing.exists_injective_of_mk_ne`: free abelian groups of rank two.
* `UniversalPairing.IsTorusSide.mk_eq_mk`: the common elements of two boundary components.
* `UniversalPairing.mk_eq_mk_union`: the same on the tree of the surface of a union.
-/

noncomputable section

open Set Function Topology MulAction BordismB FieldTheoryResults.UniversalPairing
open SimpleGraph LowDimensionalTopology.Splitting LowDimensionalTopology.Chambers
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut manifoldBoundary)

namespace UniversalPairing

/-- Two commuting elements of different classes generate a free abelian group of rank two. -/
theorem exists_injective_of_mk_ne {G : Type*} [Group G] (htf : ∀ g : G, IsOfFinOrder g → g = 1)
    {x y : G} (hxy : Commute x y) (hx : x ≠ 1) (hy : y ≠ 1) (hne : PowerClass.mk x ≠ .mk y) :
    ∃ f : Multiplicative (ℤ × ℤ) →* G, Injective f ∧ ∀ p, f p = x ^ p.toAdd.1 * y ^ p.toAdd.2 := by
  have hpow : ∀ {z : G}, z ≠ 1 → ∀ n : ℤ, z ^ n = 1 → n = 0 := fun hz n hn => by
    by_contra h
    exact hz (htf _ (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, h, hn⟩))
  refine ⟨{ toFun := fun p => x ^ p.toAdd.1 * y ^ p.toAdd.2
            map_one' := by simp
            map_mul' := fun p q => by
              rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add,
                (hxy.zpow_zpow _ _).symm.mul_mul_mul_comm] },
    (injective_iff_map_eq_one _).2 fun p (hp : x ^ p.toAdd.1 * y ^ p.toAdd.2 = 1) => ?_,
    fun p => rfl⟩
  have h1 : p.toAdd.1 = 0 := by
    by_contra h1
    refine hne (PowerClass.mk_eq_mk.2 ⟨p.toAdd.1, -p.toAdd.2, h1, fun h2 => h1 (hpow hx _ ?_), ?_⟩)
    · rwa [neg_eq_zero.1 h2, zpow_zero, mul_one] at hp
    · rw [zpow_neg]
      exact eq_inv_of_mul_eq_one_left hp
  rw [h1, zpow_zero, one_mul] at hp
  exact Multiplicative.toAdd.injective (Prod.ext h1 (hpow hy _ hp))

/-- A boundary component whose group contains a free abelian group of rank two is a torus. -/
theorem mem_torusBoundary_of_range_le {M : Type} [TopologicalSpace M] [CompactSpace M]
    (hM : Canon.IsOrientableManifold 3 M) (hinj : Canon.IsPi1Injective (manifoldBoundary 3 M))
    {x z : M} (hz : z ∈ manifoldBoundary 3 M) (γ : Path x z)
    {f : Multiplicative (ℤ × ℤ) →* FundamentalGroup M x} (hf : Injective f)
    (h : f.range ≤ stabilizer (FundamentalGroup M x) (Piece.of hz (qmk γ))) :
    z ∈ torusBoundary M := by
  let Φ := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm).toMonoidHom.comp
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 M, M))
      ⟨z, hz⟩)
  have hΦ : Injective Φ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm).injective.comp (hinj ⟨z, hz⟩)
  have hr : f.range ≤ Φ.range := by
    rw [stabilizer_eq_peripheral] at h
    rwa [MonoidHom.range_comp]
  exact mem_torusBoundary_of_injective hM ⟨z, hz⟩
    (φ := (MonoidHom.ofInjective hΦ).symm.toMonoidHom.comp (f.codRestrict _ fun p => hr ⟨p, rfl⟩))
    ((MonoidHom.ofInjective hΦ).symm.injective.comp fun p q hpq => hf (congrArg Subtype.val hpq))

/-- **A Klein vertex with a leaf** is the whole tree with the orbit of the leaf, whose groups have
finite index. -/
theorem IsKleinVertex.finiteIndex_of_leaf {X V : Type*} [Group X] [MulAction X V]
    {T : SimpleGraph V} (hT : IsTorusTree X T) {z l : V} (hz : IsKleinVertex X T z)
    (hzl : T.Adj z l) (hl : ∀ u, T.Adj l u → u = z) {v : V} (hv : v ≠ z) :
    v ∈ orbit X l ∧ (stabilizer X v).FiniteIndex := by
  obtain ⟨k, b, hk, hb, hkb, hall, -⟩ := hz
  have hk' : k⁻¹ • z = z := inv_smul_eq_iff.2 hk.symm
  have hleaf : ∀ u, T.Adj z u → ∀ w, T.Adj u w → w = z := fun u hu w hw => by
    rcases hall l hzl with rfl | rfl <;> rcases hall u hu with rfl | rfl
    · exact hl w hw
    · have := hT.smul_adj k⁻¹ hw
      rw [inv_smul_smul] at this
      rw [← hk, ← hl _ this, smul_inv_smul]
    · rw [← hk', ← hl _ (hT.smul_adj k hw), inv_smul_smul]
    · exact hl w hw
  have hcl : ∀ v, v = z ∨ T.Adj z v := fun v => by
    obtain ⟨W⟩ := hT.isTree.connected.preconnected z v
    suffices key : ∀ u w, T.Walk u w → (u = z ∨ T.Adj z u) → w = z ∨ T.Adj z w from
      key z v W (.inl rfl)
    intro u w W
    induction W with
    | nil => exact id
    | cons h _ ih =>
      rintro (rfl | hu)
      exacts [ih (.inr h), ih (.inl (hleaf _ hu _ h))]
  have hfix : ∀ g : X, g • z = z := fun g => (hcl (g • z)).resolve_right fun h => hkb
    (smul_left_cancel g ((hleaf _ h _ (hT.smul_adj g (hk ▸ hT.smul_adj k hb))).trans
      (hleaf _ h _ (hT.smul_adj g hb)).symm))
  have hfin : (orbit X l).Finite := (toFinite {b, k • b}).subset <| by
    rintro _ ⟨g, rfl⟩
    exact hall _ (by simpa only [hfix g] using hT.smul_adj g hzl)
  have hvl : v ∈ orbit X l := by
    rcases hall l hzl with rfl | rfl <;> rcases hall v ((hcl v).resolve_left hv) with rfl | rfl
    exacts [mem_orbit_self _, mem_orbit _ k, ⟨k⁻¹, inv_smul_smul k _⟩, mem_orbit_self _]
  refine ⟨hvl, ⟨?_⟩⟩
  rw [index_stabilizer, orbit_eq_iff.2 hvl]
  exact ncard_ne_zero_of_mem (mem_orbit_self _) hfin

variable {S : BordismB.ClosedOrientedManifold 2}

section Side

variable {A : SigmaManifold S} {C : TwoSidedCut A.carrier} {a : A.carrier} {ι : Type*}
  {s : ι → S.carrier} {g : ∀ k, Path a (boundaryInclusion A (s k))} (h : IsTorusSide C g)
  [ConnectedSpace A.carrier] [Nonempty S.carrier]
  {t : S.carrier} (hfin : ¬ (FundamentalGroup.map (boundaryInclusion A) t).range.FiniteIndex)
  {x y : FundamentalGroup A.carrier a}
include h hfin

omit h hfin [ConnectedSpace A.carrier] [Nonempty S.carrier] in
/-- The index of a boundary component. -/
theorem finiteIndex_range_of_stabilizer (γ : Path a (boundaryInclusion A t))
    (hγ : (stabilizer (FundamentalGroup A.carrier a)
      (Piece.of (W := range (boundaryInclusion A)) (mem_range_self t) (qmk γ))).FiniteIndex) :
    (FundamentalGroup.map (boundaryInclusion A) t).range.FiniteIndex := by
  have hb : IsEmbedding (boundaryInclusion A) := A.isBoundary_boundaryMap.2.1
  rw [stabilizer_of_range hb t γ, MonoidHom.range_comp, MulEquiv.toMonoidHom_eq_coe] at hγ
  have h1 := hγ.index_ne_zero
  rw [Subgroup.index_map_equiv] at h1
  exact ⟨h1⟩

/-- Two boundary tori have at most one class in common. -/
theorem IsTorusSide.mk_eq_mk_of_tori {b c : Piece a (torusBoundary A.carrier)} (hbc : b ≠ c)
    (hx : x ≠ 1) (hy : y ≠ 1) (hxb : x • b = b) (hxc : x • c = c) (hyb : y • b = b)
    (hyc : y • c = c) : PowerClass.mk x = .mk y := by
  have hT := h.isTorusTree
  obtain ⟨z, hz, hzb⟩ := exists_adj_between hT.isTree (p := .inr b) (q := .inr c)
    fun e => hbc (Sum.inr_injective e)
  have hz' := torusTree_adj_inr.1 hz
  obtain ⟨u, hu, hub⟩ := exists_adj_between hT.isTree (p := z) (q := .inr c) (by simp [hz'])
  have hne : .inr b ≠ u := by
    rintro rfl
    have h1 : h.tree.dist (.inr b) z + h.tree.dist z (.inr c) = h.tree.dist (.inr b) (.inr c) := hzb
    have h2 : h.tree.dist z (.inr b) + h.tree.dist (.inr b) (.inr c) = h.tree.dist z (.inr c) := hub
    rw [dist_eq_one_iff_adj.2 hz] at h1
    rw [dist_eq_one_iff_adj.2 hu] at h2
    omega
  have hfix : ∀ g : FundamentalGroup A.carrier a, g • b = b → g • c = c → g • z = z ∧
      g • (.inr b : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) = .inr b ∧ g • u = u :=
    fun g hb hc => by
      have h1 := smul_eq_of_between hT.isTree (fun g _ _ h => hT.smul_adj g h)
        (congrArg Sum.inr hb) (congrArg Sum.inr hc) hzb
      exact ⟨h1, congrArg Sum.inr hb, smul_eq_of_between hT.isTree (fun g _ _ h => hT.smul_adj g h)
        h1 (congrArg Sum.inr hc) hub⟩
  obtain ⟨hxz, hxb', hxu⟩ := hfix x hxb hxc
  obtain ⟨hyz, hyb', hyu⟩ := hfix y hyb hyc
  rcases h.mem_boundaryVertices_or z with h1 | h1 | ⟨t, h1⟩ | h1
  · exact (hne ((h.isCuspVertex h1).eq_of_smul_eq hz.symm hu hx hxz hxb' hxu)).elim
  · exact (hne (h1.eq_of_smul_eq hz.symm hu hx hxz hxb' hxu)).elim
  · exact (h1.mk_eq_mk hz.symm hu hne hx hxz hxb' hxu).trans
      (h1.mk_eq_mk hz.symm hu hne hy hyz hyb' hyu).symm
  · have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) A.carrier
    have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    let γ : Path a (boundaryInclusion A t) := PathConnectedSpace.somePath _ _
    have hC := cutSet_subset_compl C (h.isLeastCut.boundaryInclusion_mem t)
    obtain ⟨⟨q, hq⟩, h2⟩ := h1.finiteIndex_of_leaf hT hz.symm
      (fun w hw => (torusTree_adj_inr.1 hw).trans hz'.symm) (v := boundaryVertex hC γ) fun h3 =>
        hne ((h.isCuspVertex (h3 ▸ h.boundaryVertex_mem hC γ)).eq_of_smul_eq hz.symm hu hx hxz
          hxb' hxu)
    by_cases ht : boundaryInclusion A t ∈ torusBoundary A.carrier
    · rw [boundaryVertex_of_mem _ ht] at h2
      refine (hfin (finiteIndex_range_of_stabilizer γ (Subgroup.finiteIndex_of_le
        (H := stabilizer (FundamentalGroup A.carrier a)
          (.inr (Piece.of ht (qmk γ)) : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)))
        fun g hg => ?_))).elim
      exact (Piece.ofSubset_smul (fun _ hw => (range_boundaryMap A).superset (And.left hw))
        g _).symm.trans (congrArg _ (Sum.inr_injective hg))
    · rw [boundaryVertex_of_notMem _ ht] at hq
      exact (Sum.inr_ne_inl hq).elim

/-- **Two boundary components have at most one class in common**, as far as commuting elements are
concerned. -/
theorem IsTorusSide.mk_eq_mk {e e' : Piece a (range (boundaryInclusion A))} (hne : e ≠ e')
    (hxy : Commute x y) (hx : x ≠ 1) (hy : y ≠ 1) (hxe : x • e = e) (hxe' : x • e' = e')
    (hye : y • e = e) (hye' : y • e' = e') : PowerClass.mk x = .mk y := by
  by_contra hmk
  obtain ⟨f, hf, hf'⟩ := exists_injective_of_mk_ne h.isTorusTree.torsionFree hxy hx hy hmk
  have hr : range (boundaryInclusion A) = manifoldBoundary 3 A.carrier := range_boundaryMap A
  have key : ∀ e : Piece a (range (boundaryInclusion A)), x • e = e → y • e = e →
      ∃ b : Piece a (torusBoundary A.carrier),
        Piece.ofSubset (fun _ hw => hr.superset (And.left hw)) b = e ∧ x • b = b ∧ y • b = b := by
    intro e hxe hye
    obtain ⟨w, hw, q, rfl⟩ := e.exists_of
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    have hfix : ∀ g : FundamentalGroup A.carrier a, g • Piece.of hw (qmk γ) = Piece.of hw (qmk γ) →
        g ∈ stabilizer (FundamentalGroup A.carrier a) (Piece.of (hr.subset hw) (qmk γ)) :=
      fun g hg => (Piece.ofSubset_smul hr.subset g _).symm.trans (congrArg _ hg)
    have hw' : w ∈ torusBoundary A.carrier := mem_torusBoundary_of_range_le
      isOrientableManifold_carrier h.isPi1Injective (hr.subset hw) γ hf <| by
        rintro _ ⟨p, rfl⟩
        rw [hf']
        exact mul_mem (zpow_mem (hfix x hxe) _) (zpow_mem (hfix y hye) _)
    refine ⟨Piece.of hw' (qmk γ), rfl, ?_⟩
    rw [← mem_stabilizer_iff, ← mem_stabilizer_iff, stabilizer_of_torusBoundary]
    exact ⟨hfix x hxe, hfix y hye⟩
  obtain ⟨b, rfl, hxb, hyb⟩ := key e hxe hye
  obtain ⟨c, rfl, hxc, hyc⟩ := key e' hxe' hye'
  exact hmk (h.mk_eq_mk_of_tori hfin (ne_of_apply_ne _ hne) hx hy hxb hxc hyb hyc)

/-- The common elements of two edges at a vertex over the manifold. -/
theorem IsTorusSide.mk_eq_mk_of_isVertexModel {Γ V : Type*} [Group Γ] [MulAction Γ V]
    {T : SimpleGraph V} {v b c : V} {f : FundamentalGroup A.carrier a →* Γ}
    {ε : Piece a (range (boundaryInclusion A)) → V} (hv : IsVertexModel T v f ε)
    (hb : T.Adj v b) (hc : T.Adj v c) (hbc : b ≠ c) {x y : Γ} (hxy : Commute x y) (hx : x ≠ 1)
    (hy : y ≠ 1) (hxv : x ∈ stabilizer Γ v ⊓ stabilizer Γ b ⊓ stabilizer Γ c)
    (hyv : y ∈ stabilizer Γ v ⊓ stabilizer Γ b ⊓ stabilizer Γ c) :
    PowerClass.mk x = .mk y := by
  obtain ⟨e, rfl⟩ := hv.adj_iff.1 hb
  obtain ⟨e', rfl⟩ := hv.adj_iff.1 hc
  obtain ⟨x, rfl⟩ := hv.range_eq.ge hxv.1.1
  obtain ⟨y, rfl⟩ := hv.range_eq.ge hyv.1.1
  have hxy' : Commute x y :=
    hv.injective ((map_mul f x y).trans (hxy.eq.trans (map_mul f y x).symm))
  exact congrArg (PowerClass.map f) (h.mk_eq_mk hfin (ne_of_apply_ne _ hbc) hxy'
    (ne_of_apply_ne f (by rwa [map_one])) (ne_of_apply_ne f (by rwa [map_one]))
    (hv.map_mem_stabilizer.1 hxv.1.2) (hv.map_mem_stabilizer.1 hxv.2)
    (hv.map_mem_stabilizer.1 hyv.1.2) (hv.map_mem_stabilizer.1 hyv.2))

end Side

variable [Nonempty S.carrier] {A B : SigmaManifold S} [ConnectedSpace A.carrier]
  [ConnectedSpace B.carrier] {u : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {u' : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : BordismB.ClosedOrientedManifold 3}
  [ConnectedSpace X.carrier] {i : A.carrier → X.carrier} {j : B.carrier → X.carrier}
  {C : TwoSidedCut A.carrier} {D : TwoSidedCut B.carrier} {a : A.carrier} {b : B.carrier}
  {ι κ : Type*} {s : ι → S.carrier} {r : κ → S.carrier}
  {g : ∀ k, Path a (boundaryInclusion A (s k))} {d : ∀ k, Path b (boundaryInclusion B (r k))}

/-- **The common elements of two edges of the tree of a union**, one of which is a torus, are in one
class. -/
theorem mk_eq_mk_union (h : A.IsUnionAlong B u u' X i j) (hA : IsTorusSide C g)
    (hB : IsTorusSide D d)
    {p q : S.carrier} (hfA : ¬ (FundamentalGroup.map (boundaryInclusion A) p).range.FiniteIndex)
    (hfB : ¬ (FundamentalGroup.map (boundaryInclusion B) q).range.FiniteIndex)
    (x₀ : X.carrier) ⦃v w w' : Piece x₀ (range i) ⊕ Piece x₀ (range j)⦄
    (hw : (seamGraph (range i) (range j) x₀).Adj v w)
    (hw' : (seamGraph (range i) (range j) x₀).Adj v w') (hne : w ≠ w')
    (hL : IsTorusGroup (stabilizer (FundamentalGroup X.carrier x₀) v ⊓ stabilizer _ w))
    ⦃x y : FundamentalGroup X.carrier x₀⦄ (hx : x ≠ 1) (hy : y ≠ 1)
    (hxv : x ∈ stabilizer (FundamentalGroup X.carrier x₀) v ⊓ stabilizer _ w ⊓ stabilizer _ w')
    (hyv : y ∈ stabilizer (FundamentalGroup X.carrier x₀) v ⊓ stabilizer _ w ⊓ stabilizer _ w') :
    PowerClass.mk x = .mk y := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) A.carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) B.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace B.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hxy := hL.commute hxv.1 hyv.1
  rcases v with v | v
  · obtain ⟨p, rfl⟩ := exists_of_range (f := unionLeft h) a v
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    exact hA.mk_eq_mk_of_isVertexModel hfA
      (isVertexModel_left h hA.injective_map hB.injective_map γ) hw hw' hne hxy hx hy hxv hyv
  · obtain ⟨p, rfl⟩ := exists_of_range (f := unionRight h) b v
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    exact hB.mk_eq_mk_of_isVertexModel hfB
      (isVertexModel_right h hA.injective_map hB.injective_map γ) hw hw' hne hxy hx hy hxv hyv

end UniversalPairing
