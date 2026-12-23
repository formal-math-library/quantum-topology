import Canon.Bridge.Proofs.CharacterVariety.Tree

/-!
# The tree of `SL₂` of the proofs and the Bruhat–Tits tree

The proofs build the tree of `SL₂` from a valuation subring `O` of a field `F`
(`Canon.BassSerreTree.Vertex O` and `Canon.BassSerreTree.graph O`). The official tree belongs to a
discrete valuation ring `R` with fraction field `K` (`BruhatTitsB.Vertex R K` and
`BruhatTitsB.tree R K`). The two agree whenever both are defined: for a valuation subring `O` of `F`
that is a discrete valuation ring the official tree of `O` and `F` is the graph of the proofs, and
for every `R` and `K` the official tree is the graph of the proofs of the image of `R` in `K`.

## Main results

* `Published2.Links.CharacterVariety.existsUnique_vertexEquiv`: the vertices agree.
* `Published2.Links.CharacterVariety.existsUnique_graphIso`: the trees agree.
* `Published2.Links.CharacterVariety.existsUnique_graphIso_range`: every official tree is a graph of
  the proofs.
-/

open scoped MatrixGroups Pointwise

noncomputable section

namespace Published2.Links.CharacterVariety

open Canon.BassSerreTree (PlaneLattice)

section Subring

variable {F : Type*} [Field F] (O : ValuationSubring F) [IsDiscreteValuationRing O]

/-- The graph of the proofs of a valuation subring `O` of `F` that is a discrete valuation ring is
the Bruhat–Tits tree of `O` and `F`. -/
def graphIso : Canon.BassSerreTree.graph O ≃g BruhatTitsB.tree O F where
  toEquiv := BruhatTitsB.vertexEquiv (e := RingEquiv.refl F) (O := O) (O' := O) fun _ => Iff.rfl
  map_rel_iff' := BruhatTitsB.vertexEquiv_adj_iff _

/-- The isomorphism of trees sends the class of a lattice to the class of the same lattice. -/
theorem graphIso_of (L : PlaneLattice O) :
    graphIso O (Canon.BassSerreTree.Vertex.of L) = BruhatTitsB.Vertex.mk L :=
  rfl

/-- The isomorphism of trees is equivariant for the actions of `SL₂`. -/
theorem graphIso_smul (g : SL(2, F)) (v : Canon.BassSerreTree.Vertex O) :
    graphIso O (g • v) = g • graphIso O v := by
  have hg : Matrix.SpecialLinearGroup.map (RingEquiv.refl F).toRingHom g = g := by
    ext i j
    rfl
  refine (BruhatTitsB.vertexEquiv_smul (e := RingEquiv.refl F) (O' := O) (fun _ => Iff.rfl)
    g v).trans ?_
  rw [hg]
  rfl

/-- **The vertices agree.** Let the valuation subring `O` of `F` be a discrete valuation ring. Then
exactly one bijection from the vertices of the proofs, `Canon.BassSerreTree.Vertex O`, to the
vertices of the Bruhat–Tits tree, `BruhatTitsB.Vertex O F`, sends the class of each lattice of the
plane to the class of the same lattice. It respects the actions of `SL₂`. -/
theorem existsUnique_vertexEquiv :
    (∃! e : Canon.BassSerreTree.Vertex O ≃ BruhatTitsB.Vertex O F,
      ∀ L : PlaneLattice O, e (Canon.BassSerreTree.Vertex.of L) = BruhatTitsB.Vertex.mk L) ∧
    ∀ e : Canon.BassSerreTree.Vertex O ≃ BruhatTitsB.Vertex O F,
      (∀ L : PlaneLattice O, e (Canon.BassSerreTree.Vertex.of L) = BruhatTitsB.Vertex.mk L) →
      ∀ (g : SL(2, F)) (v : Canon.BassSerreTree.Vertex O), e (g • v) = g • e v := by
  have key : ∀ e : Canon.BassSerreTree.Vertex O ≃ BruhatTitsB.Vertex O F,
      (∀ L : PlaneLattice O, e (Canon.BassSerreTree.Vertex.of L) = BruhatTitsB.Vertex.mk L) →
      e = (graphIso O).toEquiv := fun e he => Equiv.ext fun v => by
    obtain ⟨L, rfl⟩ := v.exists_of
    exact (he L).trans (graphIso_of O L).symm
  refine ⟨⟨(graphIso O).toEquiv, graphIso_of O, key⟩, fun e he g v => ?_⟩
  rw [key e he]
  exact graphIso_smul O g v

/-- **The trees agree.** Let the valuation subring `O` of `F` be a discrete valuation ring. Then
exactly one isomorphism of graphs from `Canon.BassSerreTree.graph O` to the Bruhat–Tits tree
`BruhatTitsB.tree O F` sends the class of each lattice of the plane to the class of the same
lattice. -/
theorem existsUnique_graphIso :
    ∃! e : Canon.BassSerreTree.graph O ≃g BruhatTitsB.tree O F,
      ∀ L : PlaneLattice O, e (Canon.BassSerreTree.Vertex.of L) = BruhatTitsB.Vertex.mk L :=
  ⟨graphIso O, graphIso_of O, fun e he => RelIso.ext fun v => by
    obtain ⟨L, rfl⟩ := v.exists_of
    exact (he L).trans (graphIso_of O L).symm⟩

end Subring

section Range

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {O : ValuationSubring K}
  (hO : ∀ x, x ∈ O ↔ ∃ r : R, algebraMap R K r = x)

/-- A submodule of the plane over the image `O` of `R` in `K`, read as a submodule over `R` with the
same vectors. -/
def overRing (L : Submodule O (Fin 2 → K)) : Submodule R (Fin 2 → K) where
  carrier := L
  zero_mem' := L.zero_mem
  add_mem' := L.add_mem
  smul_mem' r v hv := by
    have : r • v = (⟨algebraMap R K r, (hO _).2 ⟨r, rfl⟩⟩ : O) • v :=
      funext fun i => Algebra.smul_def r (v i)
    rw [this]
    exact L.smul_mem _ hv

/-- A submodule of the plane over `R`, read as a submodule over the image `O` of `R` in `K` with the
same vectors. -/
def overSubring (L : Submodule R (Fin 2 → K)) : Submodule O (Fin 2 → K) where
  carrier := L
  zero_mem' := L.zero_mem
  add_mem' := L.add_mem
  smul_mem' x v hv := by
    obtain ⟨r, hr⟩ := (hO x).1 x.2
    have : x • v = r • v := funext fun i => by
      change (x : K) * v i = r • v i
      rw [Algebra.smul_def, hr]
    rw [this]
    exact L.smul_mem _ hv

/-- A submodule over `R` has the same vectors as its reading over the image of `R`. -/
theorem mem_overSubring {L : Submodule R (Fin 2 → K)} {v : Fin 2 → K} :
    v ∈ overSubring hO L ↔ v ∈ L :=
  Iff.rfl

/-- A submodule over the image of `R` has the same vectors as its reading over `R`. -/
theorem mem_overRing {L : Submodule O (Fin 2 → K)} {v : Fin 2 → K} : v ∈ overRing hO L ↔ v ∈ L :=
  Iff.rfl

/-- Submodules over the image of `R` are determined by their readings over `R`. -/
theorem overRing_injective : Function.Injective (overRing (R := R) hO) := fun L L' h => by
  ext v
  rw [← mem_overRing hO, h, mem_overRing]

/-- A span over the image of `R` is the span over `R`. -/
theorem overRing_span (s : Set (Fin 2 → K)) :
    overRing hO (Submodule.span O s) = Submodule.span R s :=
  le_antisymm
    (show Submodule.span O s ≤ overSubring hO (Submodule.span R s) from
      Submodule.span_le.2 Submodule.subset_span)
    (Submodule.span_le.2 Submodule.subset_span)

/-- A submodule is a lattice over the image of `R` exactly when it is a lattice over `R`. -/
theorem isLattice_overRing_iff {L : Submodule O (Fin 2 → K)} :
    (overRing hO L).IsLattice K ↔ L.IsLattice K := by
  refine ⟨fun h => ⟨?_, h.span_eq_top⟩, fun h => ⟨?_, h.span_eq_top⟩⟩
  · obtain ⟨s, hs⟩ := h.fg
    rw [← overRing_span hO] at hs
    exact ⟨s, overRing_injective hO hs⟩
  · obtain ⟨s, hs⟩ := h.fg
    exact ⟨s, by rw [← overRing_span hO, hs]⟩

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

/-- The ring `R` is isomorphic to its image in `K`. -/
def ringEquivRange : R ≃+* O :=
  RingEquiv.ofBijective
    ((algebraMap R K).codRestrict O.toSubring fun r => (hO _).2 ⟨r, rfl⟩)
    ⟨fun _ _ h => IsFractionRing.injective R K (congrArg Subtype.val h), fun x =>
      let ⟨r, hr⟩ := (hO x).1 x.2
      ⟨r, Subtype.ext hr⟩⟩

/-- Multiplication by the maximal ideal gives the same submodule over `R` and over its image. -/
theorem overRing_maximalIdeal_smul (L : Submodule O (Fin 2 → K)) :
    overRing hO (IsLocalRing.maximalIdeal O • L) =
      IsLocalRing.maximalIdeal R • overRing hO L := by
  have hmem (r : R) : ringEquivRange hO r ∈ IsLocalRing.maximalIdeal O ↔
      r ∈ IsLocalRing.maximalIdeal R := by
    simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hsmul (r : R) (v : Fin 2 → K) : ringEquivRange hO r • v = r • v :=
    funext fun i => (Algebra.smul_def r (v i)).symm
  apply le_antisymm
  · have : IsLocalRing.maximalIdeal O • L ≤
        overSubring hO (IsLocalRing.maximalIdeal R • overRing hO L) := by
      refine Submodule.smul_le.2 fun x hx v hv => ?_
      obtain ⟨r, rfl⟩ := (ringEquivRange hO).surjective x
      rw [mem_overSubring, hsmul]
      exact Submodule.smul_mem_smul ((hmem r).1 hx) ((mem_overRing hO).2 hv)
    exact this
  · refine Submodule.smul_le.2 fun r hr v hv => ?_
    rw [mem_overRing, ← hsmul]
    exact Submodule.smul_mem_smul ((hmem r).2 hr) ((mem_overRing hO).1 hv)

/-- The lattices over the image of `R` are the lattices over `R`. -/
def latticeEquiv : PlaneLattice O ≃ BruhatTitsB.Lattice R K where
  toFun L := ⟨overRing hO L.1, (isLattice_overRing_iff hO).2 L.2⟩
  invFun L := ⟨overSubring hO L.1, (isLattice_overRing_iff hO).1 L.2⟩

/-- The homothety classes of lattices over the image of `R` are those of lattices over `R`. -/
def vertexEquivRange : Canon.BassSerreTree.Vertex O ≃ BruhatTitsB.Vertex R K :=
  Quotient.congr (latticeEquiv hO) fun L L' =>
    ⟨fun ⟨a, ha⟩ => ⟨a⁻¹, Subtype.ext (by
        change a⁻¹ • overRing hO L'.1 = overRing hO L.1
        rw [← ha]
        exact inv_smul_smul a (overRing hO L.1))⟩,
      fun ⟨a, ha⟩ => ⟨a⁻¹, overRing_injective hO (by
        have ha' : a • overRing hO L'.1 = overRing hO L.1 := congrArg Subtype.val ha
        change a⁻¹ • overRing hO L.1 = overRing hO L'.1
        rw [← ha', inv_smul_smul])⟩⟩

/-- The correspondence of homothety classes on the class of a lattice. -/
theorem mk_latticeEquiv (L : PlaneLattice O) :
    BruhatTitsB.Vertex.mk (latticeEquiv (R := R) hO L) =
      vertexEquivRange hO (Canon.BassSerreTree.Vertex.of L) :=
  rfl

/-- The graph of the proofs of the image of `R` in its fraction field `K` is the Bruhat–Tits tree of
`R` and `K`. -/
def graphIsoRange : Canon.BassSerreTree.graph O ≃g BruhatTitsB.tree R K where
  toEquiv := vertexEquivRange hO
  map_rel_iff' {v w} := by
    have key (v w : Canon.BassSerreTree.Vertex O) :
        (∃ L L' : BruhatTitsB.Lattice R K, BruhatTitsB.Vertex.mk L = vertexEquivRange hO v ∧
          BruhatTitsB.Vertex.mk L' = vertexEquivRange hO w ∧
          IsLocalRing.maximalIdeal R • L'.1 < L.1 ∧ L.1 < L'.1) ↔
        ∃ L L' : PlaneLattice O, Canon.BassSerreTree.Vertex.of L = v ∧
          Canon.BassSerreTree.Vertex.of L' = w ∧
          IsLocalRing.maximalIdeal O • L'.1 < L.1 ∧ L.1 < L'.1 := by
      rw [(latticeEquiv hO).surjective.exists]
      refine exists_congr fun L => ?_
      rw [(latticeEquiv hO).surjective.exists]
      refine exists_congr fun L' => ?_
      rw [mk_latticeEquiv, mk_latticeEquiv, (vertexEquivRange hO).apply_eq_iff_eq,
        (vertexEquivRange hO).apply_eq_iff_eq]
      refine and_congr_right' (and_congr_right' (and_congr_left' ?_))
      change _ • overRing hO L'.1 < overRing hO L.1 ↔ _
      rw [← overRing_maximalIdeal_smul]
      rfl
    rw [BruhatTitsB.tree, Canon.BassSerreTree.graph, SimpleGraph.fromRel_adj,
      SimpleGraph.fromRel_adj, key, key, (vertexEquivRange hO).injective.ne_iff]

include hO in
/-- **Every Bruhat–Tits tree is a graph of the proofs.** Let `R` be a discrete valuation ring with
fraction field `K` and let the valuation subring `O` of `K` be the image of `R`. Then exactly one
isomorphism of graphs from `Canon.BassSerreTree.graph O` to `BruhatTitsB.tree R K` sends the class
of a lattice over `O` to the class of the lattice over `R` with the same vectors. -/
theorem existsUnique_graphIso_range :
    ∃! e : Canon.BassSerreTree.graph O ≃g BruhatTitsB.tree R K,
      ∀ (L : PlaneLattice O) (L' : BruhatTitsB.Lattice R K),
        (L.1 : Set (Fin 2 → K)) = L'.1 →
          e (Canon.BassSerreTree.Vertex.of L) = BruhatTitsB.Vertex.mk L' := by
  refine ⟨graphIsoRange hO, fun L L' h => ?_, fun e he => RelIso.ext fun v => ?_⟩
  · have : latticeEquiv hO L = L' := Subtype.ext (SetLike.coe_injective h)
    rw [← this]
    rfl
  · obtain ⟨L, rfl⟩ := v.exists_of
    exact he L (latticeEquiv hO L) rfl

end Range

end Published2.Links.CharacterVariety
