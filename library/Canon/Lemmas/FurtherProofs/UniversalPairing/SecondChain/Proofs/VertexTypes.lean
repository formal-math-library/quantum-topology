/-
The types of the fibre classes of a vertex group.
-/
import Canon.Bridge.Proofs.JSJ.TreeCommensurable
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Types

/-!
# Types of fibre classes of a vertex group

A group acts on a tree, such that elements fixing one edge commute and the stabiliser of each fibre
class fixes a vertex.  Let the edges at one vertex be boundary flats of its stabiliser.  Then the
boundary flats of a subgroup of the stabiliser are its boundary flats there and the edges at the
vertex that it contains.  So the types of the fibre classes at the vertex are determined by its
stabiliser with its edges.

## Main definitions

* `UniversalPairing.IsPieceVertex`: the vertices.
* `UniversalPairing.edgeSubgroups`: the edges at a vertex, as subgroups of a given group.

## Main results

* `UniversalPairing.IsPieceVertex.map_mem_boundaryFlats_iff`: the boundary flats.
* `UniversalPairing.hasSeifertType_map_iff_of_edgeSubgroups_eq`: vertices with the same group and
  the same edges have the same types.
-/

open Function MulAction LowDimensionalTopology.SeifertBordered Canon.TreeSplitting

namespace UniversalPairing

/-- Flats that contain each other are equal. -/
theorem IsFlat.eq_of_le {G : Type*} [Group G] {F E : Subgroup G} (hF : IsFlat F) (hE : IsFlat E)
    (h : F ≤ E) : F = E :=
  h.antisymm ((hE.centralizer_eq.ge.trans (Subgroup.centralizer_le h)).trans hF.centralizer_eq.le)

/-- A subgroup is a flat if its image is one. -/
theorem IsFlat.of_map {G H : Type*} [Group G] [Group H] {f : H →* G} (hf : Injective f)
    {F : Subgroup H} (h : IsFlat (F.map f)) : IsFlat F where
  centralizer_eq := by
    ext x
    rw [← Subgroup.mem_map_iff_mem hf (K := F), ← h.centralizer_eq]
    simp only [Subgroup.mem_centralizer_iff, Subgroup.coe_map, Set.forall_mem_image, ← map_mul,
      hf.eq_iff]
  not_isCyclic h' := h.not_isCyclic
    (isCyclic_of_surjective (F.equivMapOfInjective f hf) (MulEquiv.surjective _))

variable {Γ Γ' H V V' : Type} [Group Γ] [Group Γ'] [Group H] [MulAction Γ V] [MulAction Γ' V']
  {T : SimpleGraph V} {T' : SimpleGraph V'} {f : H →* Γ} {f' : H →* Γ'} {v w : V} {v' : V'}

/-- **A vertex whose edges are boundary flats**, in a tree in which elements fixing one edge commute
and the stabiliser of each fibre class fixes a vertex. -/
structure IsPieceVertex (Γ : Type) [Group Γ] {V : Type} [MulAction Γ V] (T : SimpleGraph V)
    (v : V) : Prop extends IsCommutativeTree Γ T where
  exists_stabilizer_le {d : PowerClass Γ} (hd : IsFibreClass d) :
    ∃ w : V, stabilizer Γ d ≤ stabilizer Γ w
  edge_mem (w : V) (hw : T.Adj v w) :
    stabilizer Γ v ⊓ stabilizer Γ w ∈ boundaryFlats (stabilizer Γ v)

variable (T) in
/-- The edges at the vertex `v`, as subgroups of a group that maps to its stabiliser. -/
def edgeSubgroups (f : H →* Γ) (v : V) : Set (Subgroup H) :=
  {F | ∃ w, T.Adj v w ∧ F.map f = stabilizer Γ v ⊓ stabilizer Γ w}

namespace IsPieceVertex

variable (hT : IsPieceVertex Γ T v)
include hT

/-- What fixes the vertex and another one is at an edge. -/
theorem exists_adj_le {F : Subgroup Γ} (hv : F ≤ stabilizer Γ v) (hvw : v ≠ w)
    (hw : F ≤ stabilizer Γ w) : ∃ a, T.Adj v a ∧ F ≤ stabilizer Γ v ⊓ stabilizer Γ a := by
  obtain ⟨a, ha, had⟩ := exists_adj_dist_add_one hT.isTree.connected hvw
  exact ⟨a, ha, le_inf hv fun g hg => smul_eq_of_step hT.isTree hT.adj_smul (hv hg) (hw hg) ha had⟩

/-- A flat that fixes the vertex and another one is an edge. -/
theorem exists_adj_eq {F : Subgroup Γ} (hF : IsFlat F) (hv : F ≤ stabilizer Γ v) (hvw : v ≠ w)
    (hw : F ≤ stabilizer Γ w) : ∃ a, T.Adj v a ∧ F = stabilizer Γ v ⊓ stabilizer Γ a := by
  obtain ⟨a, ha, h⟩ := hT.exists_adj_le hv hvw hw
  exact ⟨a, ha, hF.eq_of_le (hT.edge_mem a ha).1 h⟩

/-- The vertex of a piece. -/
theorem exists_le_stabilizer {K : Subgroup Γ} (hK : IsPieceGroup K) :
    ∃ w : V, K ≤ stabilizer Γ w := by
  rcases hK with hK | ⟨d, hd, rfl⟩
  · exact (IsUnsplit.existsUnique_le_stabilizer hK.isRigidPiece.1 hT.toIsCommutativeTree).exists
  · exact hT.exists_stabilizer_le hd

/-- A fibre class that is fixed by two elements of the stabiliser which do not commute belongs to
the vertex. -/
theorem stabilizer_le {d : PowerClass Γ} (hd : IsFibreClass d) {K : Subgroup Γ} (hK : IsLarge K)
    (hKd : K ≤ stabilizer Γ d) (hKv : K ≤ stabilizer Γ v) : stabilizer Γ d ≤ stabilizer Γ v := by
  obtain ⟨w, hw⟩ := hT.exists_stabilizer_le hd
  obtain rfl : v = w := by
    by_contra hvw
    obtain ⟨a, ha, b, hb, hab⟩ := hK.exists_not_commute
    obtain ⟨u, hu, h⟩ := hT.exists_adj_le hKv hvw (hKd.trans hw)
    exact hab (hT.commute hu _ _ (h (mul_mem ha ha)).1 (h (mul_mem ha ha)).2 (h (mul_mem hb hb)).1
      (h (mul_mem hb hb)).2)
  exact hw

variable (hf : Injective f) (hv : f.range = stabilizer Γ v)
include hf hv

/-- The stabiliser of the image of a fibre class. -/
theorem stabilizer_map {d : PowerClass H} (hd : IsFibreClass d) :
    stabilizer Γ (d.map f) = (stabilizer H d).map f := by
  refine PowerClass.stabilizer_map hf ?_
  have h1 : (stabilizer H d).map f ≤ stabilizer Γ (d.map f) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (PowerClass.map_smul f x d).symm.trans (congrArg _ hx)
  have h2 : IsLarge ((stabilizer H d).map f) := (isLarge_map_iff hf).2 hd.isLarge
  rw [hv]
  refine hT.stabilizer_le ⟨fun h => hd.ne_one (PowerClass.map_injective hf (h.trans ?_)),
    h2.mono h1⟩ h2 h1 (hv ▸ Subgroup.map_le_range f _)
  simp

/-- The images of the fibre classes. -/
theorem isFibreClass_map {d : PowerClass H} (hd : IsFibreClass d) : IsFibreClass (d.map f) := by
  refine ⟨fun h => hd.ne_one (PowerClass.map_injective hf (h.trans (by simp))), ?_⟩
  rw [hT.stabilizer_map hf hv hd]
  exact (isLarge_map_iff hf).2 hd.isLarge

/-- The flats of the group of the vertex. -/
theorem isFlat_map_iff {F : Subgroup H} : IsFlat (F.map f) ↔ IsFlat F := by
  refine ⟨.of_map hf, fun hF => ?_⟩
  have hFv : F.map f ≤ stabilizer Γ v := hv ▸ Subgroup.map_le_range f F
  by_cases hw : ∃ w, v ≠ w ∧ F.map f ≤ stabilizer Γ w
  · obtain ⟨w, hvw, hw⟩ := hw
    obtain ⟨a, ha, h⟩ := hT.exists_adj_le hFv hvw hw
    obtain ⟨E, hE⟩ : ∃ E : Subgroup H, E.map f = stabilizer Γ v ⊓ stabilizer Γ a :=
      ⟨_, Subgroup.map_comap_eq_self (inf_le_left.trans hv.ge)⟩
    have h1 := (hT.edge_mem a ha).1
    rw [← hE] at h h1
    rwa [hF.eq_of_le (.of_map hf h1) ((Subgroup.map_le_map_iff_of_injective hf).1 h)]
  · refine ⟨le_antisymm (fun g hg => ?_) ?_, fun h => hF.not_isCyclic ?_⟩
    · have hgv : g ∈ stabilizer Γ v := by
        by_contra h
        refine hw ⟨g • v, fun e => h e.symm, fun x hx => ?_⟩
        rw [mem_stabilizer_iff, smul_smul, hg x hx, mul_smul, hFv hx]
      obtain ⟨x, rfl⟩ := hv.ge hgv
      refine ⟨x, hF.centralizer_eq.le fun y hy => hf ?_, rfl⟩
      rw [map_mul, map_mul]
      exact hg (f y) ⟨y, hy, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← map_mul, ← map_mul, hF.centralizer_eq.ge hx y hy]
    · exact isCyclic_of_surjective (F.equivMapOfInjective f hf).symm (MulEquiv.surjective _)

/-- The pieces of the group of the vertex. -/
theorem isPieceGroup_map {K : Subgroup H} (hK : IsPieceGroup K) : IsPieceGroup (K.map f) := by
  rcases hK with hK | ⟨d, hd, rfl⟩
  · exact .inl ((isSolidPiece_map_iff hT.toIsCommutativeTree hf hv).2 hK)
  · exact .inr ⟨_, hT.isFibreClass_map hf hv hd, (hT.stabilizer_map hf hv hd).symm⟩

/-- A piece at the vertex is a piece of the group of the vertex. -/
theorem exists_isPieceGroup_map {K : Subgroup Γ} (hK : IsPieceGroup K)
    (hKv : K ≤ stabilizer Γ v) : ∃ K₀ : Subgroup H, IsPieceGroup K₀ ∧ K₀.map f = K := by
  rcases hK with hK | ⟨d, hd, rfl⟩
  · obtain ⟨K, rfl⟩ : ∃ K₀ : Subgroup H, K₀.map f = K :=
      ⟨_, Subgroup.map_comap_eq_self (hKv.trans hv.ge)⟩
    exact ⟨K, .inl ((isSolidPiece_map_iff hT.toIsCommutativeTree hf hv).1 hK), rfl⟩
  · obtain ⟨t, rfl⟩ := PowerClass.mk_surjective d
    obtain ⟨t, rfl⟩ := hv.ge (hKv (PowerClass.mem_stabilizer_self t))
    have h1 := PowerClass.stabilizer_map (c := .mk t) hf (hKv.trans hv.ge)
    refine ⟨stabilizer H (PowerClass.mk t), .inr ⟨_, ⟨fun h => hd.ne_one ?_, ?_⟩, rfl⟩, h1.symm⟩
    · exact (congrArg (PowerClass.map f) h).trans (by simp)
    · rw [← isLarge_map_iff hf, ← h1]
      exact hd.isLarge

/-- **The boundary flats** of a subgroup of the stabiliser are its boundary flats there and the
edges at the vertex that it contains. -/
theorem map_mem_boundaryFlats_iff {N F : Subgroup H} : F.map f ∈ boundaryFlats (N.map f) ↔
    F ∈ boundaryFlats N ∨ F ∈ edgeSubgroups T f v ∧ F ≤ N := by
  have hle : ∀ K : Subgroup H, K.map f ≤ stabilizer Γ v := fun K => hv ▸ Subgroup.map_le_range f K
  constructor
  · rintro ⟨hF, hFN, h⟩
    rw [Subgroup.map_le_map_iff_of_injective hf] at hFN
    have hedge : ∀ {w}, v ≠ w → F.map f ≤ stabilizer Γ w → F ∈ edgeSubgroups T f v ∧ F ≤ N :=
      fun hvw hw => ⟨hT.exists_adj_eq hF (hle F) hvw hw, hFN⟩
    rcases h with ⟨K, hK, hNK⟩ | h
    · obtain ⟨w, hw⟩ := hT.exists_le_stabilizer hK
      by_cases hvw : v = w
      · subst hvw
        obtain ⟨K, hK', rfl⟩ := hT.exists_isPieceGroup_map hf hv hK hw
        refine .inl ⟨.of_map hf hF, hFN, .inl ⟨K, hK', Subgroup.map_injective hf ?_⟩⟩
        rw [← hNK, Subgroup.map_inf _ _ _ hf]
      · exact .inr (hedge hvw (hNK.ge.trans (inf_le_right.trans hw)))
    · obtain ⟨g, hg, hgN⟩ := SetLike.not_le_iff_exists.1 h
      by_cases hgv : g ∈ stabilizer Γ v
      · obtain ⟨x, rfl⟩ := hv.ge hgv
        refine .inl ⟨.of_map hf hF, hFN, .inr fun h => hgN ⟨x, h ?_, rfl⟩⟩
        refine Subgroup.mem_normalizer_iff.2 fun y => ?_
        have := Subgroup.mem_normalizer_iff.1 hg (f y)
        rwa [Subgroup.mem_map_iff_mem hf, ← map_inv, ← map_mul, ← map_mul,
          Subgroup.mem_map_iff_mem hf] at this
      · refine .inr (hedge (w := g • v) (fun e => hgv e.symm) fun x hx => ?_)
        have := hle F ((Subgroup.mem_normalizer_iff''.1 hg x).1 hx)
        rwa [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff] at this
  · rintro (⟨hF, hFN, h⟩ | ⟨⟨w, hw, hF⟩, hFN⟩)
    · refine ⟨(hT.isFlat_map_iff hf hv).2 hF, Subgroup.map_mono hFN, ?_⟩
      rcases h with ⟨K, hK, rfl⟩ | h
      · exact .inl ⟨_, hT.isPieceGroup_map hf hv hK, (Subgroup.map_inf _ _ _ hf).symm⟩
      · refine .inr fun h' => h ?_
        rw [← Subgroup.map_le_map_iff_of_injective hf]
        exact (Subgroup.le_normalizer_map f).trans h'
    · obtain ⟨h1, h2, h3⟩ := hT.edge_mem w hw
      rw [← hF] at h1 h2 h3
      refine ⟨h1, Subgroup.map_mono hFN, h3.imp (fun ⟨K, hK, h⟩ => ⟨K, hK, ?_⟩) fun h h' =>
        h (h'.trans (hle N))⟩
      exact le_antisymm ((inf_le_inf_right K (hle N)).trans h.le)
        (le_inf (Subgroup.map_mono hFN) (h.ge.trans inf_le_right))

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- **The types of the fibre classes at the vertex.** -/
theorem hasSeifertType_map_iff {t u : H} (ht : IsFibreClass (.mk t)) :
    HasSeifertType ε g α β (f t) (f u) ↔ HasSeifertModel ε g α β
      {F | F ∈ boundaryFlats (stabilizer H (PowerClass.mk t)) ∨ F ∈ edgeSubgroups T f v ∧
        F ≤ stabilizer H (PowerClass.mk t)} t u := by
  have h1 : stabilizer Γ (PowerClass.mk (f t)) = (stabilizer H (PowerClass.mk t)).map f :=
    hT.stabilizer_map hf hv ht
  have h2 : stabilizer Γ (PowerClass.mk (f t)) ≤ f.range := h1.le.trans (Subgroup.map_le_range f _)
  refine (and_iff_right (hT.isFibreClass_map hf hv ht)).trans
    ((hasSeifertModel_map_iff hf (fun F hF => hF.2.1.trans h2) h2).trans ?_)
  rw [h1]
  exact iff_of_eq (congrArg (HasSeifertModel ε g α β · t u)
    (Set.ext fun F => hT.map_mem_boundaryFlats_iff hf hv))

end IsPieceVertex

/-- **Vertices with the same group and the same edges have the same types.** -/
theorem hasSeifertType_map_iff_of_edgeSubgroups_eq (hT : IsPieceVertex Γ T v)
    (hT' : IsPieceVertex Γ' T' v') (hf : Injective f) (hf' : Injective f')
    (hv : f.range = stabilizer Γ v) (hv' : f'.range = stabilizer Γ' v')
    (h : edgeSubgroups T f v = edgeSubgroups T' f' v') {ε : Bool} {g r : ℕ} {α : Fin r → ℕ}
    {β : Fin r → ℤ} {t u : H} (ht : IsFibreClass (.mk t)) :
    HasSeifertType ε g α β (f t) (f u) ↔ HasSeifertType ε g α β (f' t) (f' u) := by
  rw [hT.hasSeifertType_map_iff hf hv ht, hT'.hasSeifertType_map_iff hf' hv' ht, h]

end UniversalPairing
