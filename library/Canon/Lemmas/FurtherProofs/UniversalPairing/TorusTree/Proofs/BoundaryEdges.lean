/-
The edges at the boundary of two manifolds that are cut along tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.AllKinds

/-!
# Edges at the boundary

Two three-manifolds with the same boundary are cut along tori, and their fundamental groups have a
common profinite completion over the components of the boundary.  It carries the groups of the
vertices at the boundary to each other, so it matches the edges at these vertices.  If the marks
next to these edges belong to marks on the boundary, then they correspond.

## Main results

* `UniversalPairing.IsTorusSide.exists_carriesStabilizer`: the edges at the boundary.
* `UniversalPairing.IsTorusSide.corresponds_near`: the marks next to them.
-/

open Function Set MulAction BordismB FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)

noncomputable section

namespace UniversalPairing

/-- **The edges at two vertices whose groups are carried to each other** are carried to each other.
-/
theorem IsCuspVertex.exists_carriesStabilizer {P X Y V V' : Type*} [Group P] [Group X] [Group Y]
    [MulAction X V] [MulAction Y V'] {i : X →* P} {j : Y →* P} {T : SimpleGraph V}
    {T' : SimpleGraph V'} {v : V} {v' : V'} {p : P} (hv : IsCuspVertex X T v)
    (hv' : IsCuspVertex Y T' v') (hi : Injective i) (hj : Injective j)
    (h : CarriesStabilizer i j v v' p) {a : V} (ha : T.Adj v a) :
    ∃ b, T'.Adj v' b ∧ CarriesStabilizer i j (v, a) (v', b) p := by
  obtain ⟨φ, hφ⟩ := h.exists_mulEquiv hi hj
  obtain ⟨b, hb, hab⟩ := hv.exists_edge_iff hv' φ ha
  refine ⟨b, hb, fun {x} hx => ?_, fun {y} hy => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
    exact ⟨φ ⟨x, h1⟩, Prod.ext (φ ⟨x, h1⟩).2 ((hab ⟨x, h1⟩).1 h2), hφ ⟨x, h1⟩⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
    obtain ⟨x, hx⟩ := φ.surjective ⟨y, h1⟩
    have h3 := hφ x
    rw [hx] at h3
    exact ⟨x, Prod.ext x.2 ((hab x).2 (by rw [hx]; exact h2)), h3⟩

namespace IsTorusSide

variable {S : BordismB.ClosedOrientedManifold 2} {A B : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {D : TwoSidedCut B.carrier} {a : A.carrier} {b : B.carrier}
  {g : ∀ k : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out k))}
  {d : ∀ k : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out k))}
  (hA : IsTorusSide C g) (hB : IsTorusSide D d) [ConnectedSpace A.carrier]
  [ConnectedSpace B.carrier]
  {j : FundamentalGroup B.carrier b →* permLimit (FundamentalGroup A.carrier a)}
  {q : ConnectedComponents S.carrier → permLimit (FundamentalGroup A.carrier a)}
  (hj : IsCompletionMap j)
  (hq : ∀ k c, j (peripheral (boundaryInclusion B) (d k) c) =
    q k * toPermLimit _ (peripheral (boundaryInclusion A) (g k) c) * (q k)⁻¹)
include hj hq

/-- The groups of the vertices at the boundary are carried to each other. -/
theorem carriesStabilizer_vertex (k : ConnectedComponents S.carrier) :
    CarriesStabilizer (toPermLimit _) j (hA.vertex k) (hB.vertex k) (q k) where
  exists_right {x} hx := (hA.exists_smul_vertex_iff hB hj hq k k _).1 ⟨x, hx, rfl⟩
  exists_left {y} hy := by
    obtain ⟨x, hx, e⟩ := (hA.exists_smul_vertex_iff hB hj hq k k ((q k)⁻¹ * j y * q k)).2
      ⟨y, hy, by group⟩
    exact ⟨x, hx, by rw [e]; group⟩

variable [Nonempty S.carrier]

/-- **The edges at the boundary** are carried to each other. -/
theorem exists_carriesStabilizer (k : ConnectedComponents S.carrier) :
    (∀ v, hA.tree.Adj (hA.vertex k) v → ∃ v', hB.tree.Adj (hB.vertex k) v' ∧
      CarriesStabilizer (toPermLimit _) j (hA.vertex k, v) (hB.vertex k, v') (q k)) ∧
    ∀ v', hB.tree.Adj (hB.vertex k) v' → ∃ v, hA.tree.Adj (hA.vertex k) v ∧
      CarriesStabilizer (toPermLimit _) j (hA.vertex k, v) (hB.vertex k, v') (q k) := by
  have := hA.residuallyFinite
  have := hB.residuallyFinite
  have hv := hA.isCuspVertex ⟨k, 1, one_smul _ _⟩
  have hv' := hB.isCuspVertex ⟨k, 1, one_smul _ _⟩
  have hi := (isCompletionMap_toPermLimit (X := FundamentalGroup A.carrier a)).injective
  have h := hA.carriesStabilizer_vertex hB hj hq k
  refine ⟨fun v => hv.exists_carriesStabilizer hv' hi hj.injective h, fun v' hvv => ?_⟩
  obtain ⟨v, h1, h2⟩ := hv'.exists_carriesStabilizer hv hj.injective hi h.symm hvv
  exact ⟨v, h1, inv_inv (q k) ▸ h2.symm⟩

omit hj hq in
/-- **The marks next to the edges at the boundary correspond**, if they belong to marks on `S`. -/
theorem corresponds_near {O Q K W W' : Type} {M : ConnectedComponents S.carrier → Type}
    [MulAction (FundamentalGroup A.carrier a) W] [MulAction (FundamentalGroup B.carrier b) W']
    {P : Marking O Q K (FundamentalGroup A.carrier a) W}
    {P' : Marking O Q K (FundamentalGroup B.carrier b) W'} {m : ∀ k, M k → W} {n : ∀ k, M k → W'}
    {β : ∀ k, W' → OrbitQuotient W (permKernel (FundamentalGroup A.carrier a) k)}
    (h : IsMarkedCompletion P (fun k => peripheral (boundaryInclusion A) (g k)) m P'
      (fun k => peripheral (boundaryInclusion B) (d k)) n j q β)
    {near : (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) ×
      (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) → W}
    {near' : (Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier)) ×
      (Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier)) → W'}
    (hs : ∀ (x : FundamentalGroup A.carrier a) k v, hA.tree.Adj (hA.vertex k) v →
      near (x • hA.vertex k, x • v) = x • near (hA.vertex k, v))
    (hs' : ∀ (y : FundamentalGroup B.carrier b) k v, hB.tree.Adj (hB.vertex k) v →
      near' (y • hB.vertex k, y • v) = y • near' (hB.vertex k, v))
    (hm : ∀ k v, hA.tree.Adj (hA.vertex k) v →
      ∃ l, ∃ x : FundamentalGroup A.carrier a, ∃ z, x • hA.vertex l = hA.vertex k ∧
        near (hA.vertex k, v) = x • m l z)
    (hmn : ∀ k v v' z, hA.tree.Adj (hA.vertex k) v → hB.tree.Adj (hB.vertex k) v' →
      CarriesStabilizer (toPermLimit _) j (hA.vertex k, v) (hB.vertex k, v') (q k) →
        near (hA.vertex k, v) = m k z → near' (hB.vertex k, v') = n k z)
    {k : ConnectedComponents S.carrier} {v v'} (hv : hA.tree.Adj (hA.vertex k) v)
    (hv' : hB.tree.Adj (hB.vertex k) v')
    (hc : CarriesStabilizer (toPermLimit _) j (hA.vertex k, v) (hB.vertex k, v') (q k)) :
    Corresponds β (near' (hB.vertex k, v')) (near (hA.vertex k, v)) (q k) := by
  obtain ⟨l, x, z, hx, e⟩ := hm k v hv
  obtain ⟨y, hy, hjy⟩ := (hA.exists_smul_vertex_iff hB h.isCompletionMap
    (fun k c => Subtype.ext <| funext fun i => (h.isMarkedExtension i).map_hom k c) l k _).1
      ⟨x, hx, rfl⟩
  have hx' : x⁻¹ • hA.vertex k = hA.vertex l := inv_smul_eq_iff.2 hx.symm
  have hy' : y⁻¹ • hB.vertex k = hB.vertex l := inv_smul_eq_iff.2 hy.symm
  have h1 := hA.isTorusTree.smul_adj x⁻¹ hv
  have h2 := hB.isTorusTree.smul_adj y⁻¹ hv'
  have e1 := hs x⁻¹ k v hv
  rw [hx'] at h1 e1
  rw [hy'] at h2
  have e2 := hmn l _ _ z h1 h2 ?_ (by rw [e1, e, inv_smul_smul])
  · have e3 := hs' y l _ h2
    rw [hy, smul_inv_smul, e2] at e3
    have h3 := h.corresponds_smul (h.corresponds_mark l z) y x
    rwa [← e3, ← e, hjy, inv_mul_cancel_right, mul_inv_cancel_right] at h3
  · have h3 := ((CarriesStabilizer.of_smul (toPermLimit _) x⁻¹
      (hA.vertex k, v)).symm.trans hc).trans (.of_smul j y⁻¹ (hB.vertex k, v'))
    rw [Prod.smul_mk, Prod.smul_mk, hx', hy', map_inv, map_inv, hjy] at h3
    convert h3 using 1
    group

end IsTorusSide

end UniversalPairing
