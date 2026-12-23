/-
Determinant lines of surfaces with renumbered boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.GluingLaws

/-!
# Renumbered boundaries

The disjoint unions of surfaces that are formed in another order are the same surface with another
numbering of its boundaries.  The isomorphisms of determinant lines agree, up to sign.

## Main definitions

* `FurtherNotions.OpenClosedModuli.IsRenumbering`: isomorphisms of surfaces that renumber boundaries.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_pull_tmul_assoc`, `exists_pull_tmul_swap`: disjoint unions of
  three surfaces, and of two surfaces in the other order.
-/

open AlgebraicTopology ChainFactorization DetCohomology Function Module Set StatementNotions.OpenModuli
  TensorProduct PairOrientation Topology

universe u

noncomputable section

namespace StatementNotions.OpenModuli

theorem IsPairIso.isLineIso {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {A : Set S}
    {B : Set T} {f : C(S, T)} (h : IsPairIso A B f) : IsLineIso f h.mapsTo := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain rfl : A = f ⁻¹' B := Set.ext h₃
  have k : IsPairIso (∅ : Set S) (∅ : Set T) f := ⟨h₁, h₂, fun _ => .rfl⟩
  have k' : IsPairIso (∅ : Set (f ⁻¹' B)) (∅ : Set B) (restrictPair f fun _ => id) :=
    ⟨h₁.restrictPreimage B, h₂.restrictPreimage B, fun _ => .rfl⟩
  exact ⟨k.bijective, k'.bijective 0 two_pos⟩

end StatementNotions.OpenModuli

namespace FurtherNotions.OpenClosedModuli

open FurtherNotions

variable {L K : Type u} [CommRing K] {d : ℤ} {α α' β β' γ γ' : OpenClosedBoundary L} {n : ℕ}

/-- The map of closed collars for a numbering of closed boundaries. -/
def collarsMap (n : ℕ) (e : Fin β.numClosed ≃ Fin β'.numClosed) :
    C(Σ k, ClosedCollar β n k, Σ k, ClosedCollar β' n k) :=
  ⟨fun q => ⟨e q.1, q.2⟩, continuous_sigma fun k =>
    continuous_sigmaMk (σ := ClosedCollar β' n) (i := e k)⟩

theorem isPairIso_collarsMap (e : Fin β.numClosed ≃ Fin β'.numClosed) :
    IsPairIso (∅ : Set (Σ k, ClosedCollar β n k)) (∅ : Set (Σ k, ClosedCollar β' n k))
      (collarsMap n e) where
  isOpenEmbedding := by
    refine .of_continuous_injective_isOpenMap (collarsMap n e).continuous ?_
      (isOpenMap_sigma.2 fun k => isOpenMap_sigmaMk (σ := ClosedCollar β' n) (i := e k))
    rintro ⟨k, p⟩ ⟨l, q⟩ h
    obtain rfl : k = l := e.injective (congrArg Sigma.fst h)
    exact congrArg (Sigma.mk k) (eq_of_heq (Sigma.mk.inj h).2)
  surjective := fun ⟨k, q⟩ => by
    obtain ⟨l, rfl⟩ := e.surjective k
    exact ⟨⟨l, q⟩, rfl⟩
  mem_iff _ := .rfl

theorem AreDual.map_collarsMap (e : Fin β.numClosed ≃ Fin β'.numClosed)
    {a : relativeCohomology ℤ (Σ k, ClosedCollar β' n k) ℤ ∅ 0}
    {b : relativeCohomology ℤ (Σ k, ClosedCollar β' n k) ℤ ∅ 1} (h : AreDual a b) :
    AreDual (relativeCohomology.map ℤ ℤ 0 (collarsMap n e) (mapsTo_empty _ _) a)
      (relativeCohomology.map ℤ ℤ 1 (collarsMap n e) (mapsTo_empty _ _) b) := by
  intro k p
  rw [relativeCohomology.map_map ℤ ℤ 0 (collarsMap n e) (.sigmaMk k) (mapsTo_empty _ _)
    (mapsTo_empty _ _) a (mapsTo_empty _ _), relativeCohomology.map_map ℤ ℤ 1 (collarsMap n e)
      (.sigmaMk k) (mapsTo_empty _ _) (mapsTo_empty _ _) b (mapsTo_empty _ _)]
  exact h (e k) p

/-- The maps `φ` are holomorphic isomorphisms of the surfaces `X` with the surfaces `Y` that respect
labels and collars, up to the numberings `a` of the incoming and `e` of the outgoing boundaries. -/
structure IsRenumbering (a : BoundaryIso α α') (e : BoundaryIso β β') (X : OpenClosedFamily α β n)
    (Y : OpenClosedFamily α' β' n) (φ : ExtendedSimplex n → X.carrier → Y.carrier) : Prop where
  isEmbedding : X.IsEmbedding Y φ
  surjective b : Surjective (φ b)
  inPoint b p : φ b (X.inPoint b p) = Y.inPoint b (p.map a)
  outPoint b p : φ b (X.outPoint b p) = Y.outPoint b (p.map e)

namespace IsRenumbering

variable {a : BoundaryIso α α'} {e : BoundaryIso β β'} {X : OpenClosedFamily α β n}
  {Y : OpenClosedFamily α' β' n} {φ : ExtendedSimplex n → X.carrier → Y.carrier}
  (h : IsRenumbering a e X Y φ)

include h

theorem isEmbeddingFamily : IsEmbeddingFamily φ := h.isEmbedding.isEmbeddingFamily

theorem surjective_totalMap : Surjective (totalMap h.isEmbeddingFamily) := fun q =>
  (h.surjective q.1 q.2).elim fun x hx => ⟨(q.1, x), Prod.ext rfl hx⟩

theorem isPairIso_outgoingEnds :
    IsPairIso (outgoingEnds X) (outgoingEnds Y) (totalMap h.isEmbeddingFamily) where
  isOpenEmbedding := isOpenEmbedding_totalMap _
  surjective := h.surjective_totalMap
  mem_iff := fun ⟨b, x⟩ => by
    rw [totalMap_apply, mk_mem_outgoingEnds_iff, mk_mem_outgoingEnds_iff]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, (h.outPoint b p).symm⟩
    · rintro ⟨p, hp⟩
      obtain ⟨p, rfl⟩ := EndPoint.map_surjective e p
      exact ⟨p, h.isEmbeddingFamily.1 b ((h.outPoint b p).trans hp)⟩

theorem isPairIso_outgoingPart :
    IsPairIso X.outgoingPart Y.outgoingPart (totalMap h.isEmbeddingFamily) where
  isOpenEmbedding := isOpenEmbedding_totalMap _
  surjective := h.surjective_totalMap
  mem_iff := fun ⟨b, x⟩ => by
    constructor
    · rintro ⟨k, z, hz⟩
      exact ⟨e.intervals k, z, (h.outPoint b ⟨.inr k, z⟩).symm.trans (congrArg (φ b) hz)⟩
    · rintro ⟨k, z, hz⟩
      obtain ⟨k, rfl⟩ := e.intervals.surjective k
      exact ⟨k, z, h.isEmbeddingFamily.1 b ((h.outPoint b ⟨.inr k, z⟩).trans hz)⟩

/-- Corresponding elements correspond for the other numbering. -/
theorem isEndRelative_pull {s : surfaceLine K d Y.outgoingPart} {t : pairLine K d (outgoingEnds Y)}
    (H : IsEndRelative Y s t) : IsEndRelative X
      (surfaceLine.pull _ _ h.isPairIso_outgoingPart.isLineIso s)
      (pairLine.pull _ _ h.isPairIso_outgoingEnds.bijective t) := by
  obtain ⟨r, u, k, x, y, hr, hxy, hu, H⟩ := H
  have hb := (isPairIso_collarsMap (n := n) e.closed).bijective
  refine ⟨_, pairLine.pull _ _ hb u, k, x.map (.ofBijective _ (hb 0 two_pos)),
    y.map (.ofBijective _ (hb 1 one_lt_two)), hr.pull _ h.isPairIso_outgoingPart.bijective,
    fun i => ?_, ?_, (isPairGluing_circleMap Y).isLineProduct_pull (isPairGluing_circleMap X)
      (fun _ => rfl) (fun q => Prod.ext rfl (h.outPoint q.2.1 ⟨.inl q.1, q.2.2⟩)) _ _ _ H⟩
  · rw [Basis.map_apply, Basis.map_apply]
    exact (hxy i).map_collarsMap e.closed
  · exact (congrArg₂ (u.1 _ _) (map_map_symm _ x) (map_map_symm _ y)).trans hu

/-- The pullback of a section in coordinates. -/
theorem endEquiv_pull {s : surfaceLine K d Y.outgoingPart} {o : PairOrientation (outgoingEnds X)}
    {o' : PairOrientation (outgoingEnds Y)} (ho : IsPullback (totalMap h.isEmbeddingFamily) o o')
    {r : K} (hs : endEquiv Y s = r • o'.power K d) :
    endEquiv X (surfaceLine.pull _ _ h.isPairIso_outgoingPart.isLineIso s) = r • o.power K d := by
  obtain ⟨_, hf, rfl⟩ := ho
  exact (isEndRelative_iff.1 (h.isEndRelative_pull (isEndRelative_iff.2 hs))).trans
    (PairOrientation.pull_smul_power hf rfl)

end IsRenumbering

/-- A sign can be moved to the other factor. -/
theorem eq_sign_mul_smul {M : Type*} [AddCommGroup M] [Module K M] {m : ℤ} {r : K} {v c c' : M}
    (h : v = r • c) (hc : c' = ((m.negOnePow : ℤ) : K) • c) :
    v = (((m.negOnePow : ℤ) : K) * r) • c' := by
  rw [h, hc, smul_smul, mul_right_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, Int.cast_one, one_mul]

theorem eq_sign_smul {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (e : M ≃ₗ[K] N) {v w : M} {c : N} {r r' k : K} (hv : e v = r • c) (hw : e w = (k * r') • c)
    (hr : r' = r) : w = k • v := e.injective (by rw [hw, hr, map_smul, hv, mul_smul])

section Unions

variable {X : OpenClosedFamily α α' n} {Y : OpenClosedFamily β β' n} {W : OpenClosedFamily γ γ' n}
  {Z : OpenClosedFamily (α.union β) (α'.union β') n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
  {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : OpenClosedFamily.IsUnion X Y Z i j)

include h

/-- Disjoint unions in the other order are the same surfaces with another numbering. -/
theorem exists_isRenumbering_swap {Z' : OpenClosedFamily (β.union α) (β'.union α') n}
    {i' : ExtendedSimplex n → Y.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → X.carrier → Z'.carrier} (h' : OpenClosedFamily.IsUnion Y X Z' i' j') :
    ∃ φ, IsRenumbering (.swap α β) (.swap α' β') Z Z' φ ∧ (∀ b x, φ b (i b x) = j' b x) ∧
      ∀ b y, φ b (j b y) = i' b y := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := h.left.exists_desc h.right h.mem_range h'.right h'.left fun b x y =>
    iff_of_false (h.ne b x y) (h'.ne b y x).symm
  refine ⟨φ, ⟨hφ, fun b z => ?_, fun b p => ?_, fun b p => ?_⟩, h₁, h₂⟩
  · rcases h'.mem_range b z with ⟨y, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨_, h₂ b y⟩
    · exact ⟨_, h₁ b x⟩
  · rcases p.exists_inl_or_inr with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [EndPoint.map_swap_inl, h.inPoint_inl, h'.inPoint_inr, h₁]
    · rw [EndPoint.map_swap_inr, h.inPoint_inr, h'.inPoint_inl, h₂]
  · rcases p.exists_inl_or_inr with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [EndPoint.map_swap_inl, h.outPoint_inl, h'.outPoint_inr, h₁]
    · rw [EndPoint.map_swap_inr, h.outPoint_inr, h'.outPoint_inl, h₂]

/-- The unions of three surfaces are the same surfaces with another numbering. -/
theorem exists_isRenumbering_assoc {T : OpenClosedFamily ((α.union β).union γ) _ n}
    {k : ExtendedSimplex n → Z.carrier → T.carrier} {l : ExtendedSimplex n → W.carrier → T.carrier}
    {V : OpenClosedFamily (β.union γ) (β'.union γ') n}
    {p : ExtendedSimplex n → Y.carrier → V.carrier} {q : ExtendedSimplex n → W.carrier → V.carrier}
    {Q : OpenClosedFamily (α.union (β.union γ)) _ n} {f : ExtendedSimplex n → X.carrier → Q.carrier}
    {g : ExtendedSimplex n → V.carrier → Q.carrier} (hT : OpenClosedFamily.IsUnion Z W T k l)
    (hV : OpenClosedFamily.IsUnion Y W V p q) (hQ : OpenClosedFamily.IsUnion X V Q f g) :
    ∃ φ, IsRenumbering (.assoc α β γ) (.assoc α' β' γ') T Q φ ∧ (∀ b x, φ b (k b (i b x)) = f b x) ∧
      (∀ b y, φ b (k b (j b y)) = g b (p b y)) ∧ ∀ b w, φ b (l b w) = g b (q b w) := by
  obtain ⟨ψ, hψ, ψ₁, ψ₂⟩ := h.left.exists_desc h.right h.mem_range hQ.left
    (hQ.right.comp hV.left) fun b x y => iff_of_false (h.ne b x y) (hQ.ne b x _)
  obtain ⟨φ, hφ, φ₁, φ₂⟩ := hT.left.exists_desc hT.right hT.mem_range hψ
    (hQ.right.comp hV.right) fun b z w => by
      refine iff_of_false (hT.ne b z w) fun e => ?_
      rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact hQ.ne b x _ ((ψ₁ b x).symm.trans e)
      · exact hV.ne b y w (hQ.right.injective b ((ψ₂ b y).symm.trans e))
  have h₁ : ∀ b x, φ b (k b (i b x)) = f b x := fun b x => (φ₁ b _).trans (ψ₁ b x)
  have h₂ : ∀ b y, φ b (k b (j b y)) = g b (p b y) := fun b y => (φ₁ b _).trans (ψ₂ b y)
  have h₃ : ∀ b w, φ b (l b w) = g b (q b w) := φ₂
  refine ⟨φ, ⟨hφ, fun b t => ?_, fun b c => ?_, fun b c => ?_⟩, h₁, h₂, h₃⟩
  · rcases hQ.mem_range b t with ⟨x, rfl⟩ | ⟨v, rfl⟩
    · exact ⟨_, h₁ b x⟩
    · rcases hV.mem_range b v with ⟨y, rfl⟩ | ⟨w, rfl⟩
      · exact ⟨_, h₂ b y⟩
      · exact ⟨_, h₃ b w⟩
  · rcases c.exists_inl_or_inr with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rcases c.exists_inl_or_inr with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · rw [EndPoint.map_assoc_inl_inl, hT.inPoint_inl, h.inPoint_inl, hQ.inPoint_inl, h₁]
      · rw [EndPoint.map_assoc_inl_inr, hT.inPoint_inl, h.inPoint_inr, hQ.inPoint_inr,
          hV.inPoint_inl, h₂]
    · rw [EndPoint.map_assoc_inr, hT.inPoint_inr, hQ.inPoint_inr, hV.inPoint_inr, h₃]
  · rcases c.exists_inl_or_inr with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rcases c.exists_inl_or_inr with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · rw [EndPoint.map_assoc_inl_inl, hT.outPoint_inl, h.outPoint_inl, hQ.outPoint_inl, h₁]
      · rw [EndPoint.map_assoc_inl_inr, hT.outPoint_inl, h.outPoint_inr, hQ.outPoint_inr,
          hV.outPoint_inl, h₂]
    · rw [EndPoint.map_assoc_inr, hT.outPoint_inr, hQ.outPoint_inr, hV.outPoint_inr, h₃]

/-- The isomorphisms for the unions of three surfaces agree. -/
theorem exists_pull_tmul_assoc {T : OpenClosedFamily ((α.union β).union γ) _ n}
    {k : ExtendedSimplex n → Z.carrier → T.carrier} {l : ExtendedSimplex n → W.carrier → T.carrier}
    {V : OpenClosedFamily (β.union γ) (β'.union γ') n}
    {p : ExtendedSimplex n → Y.carrier → V.carrier} {q : ExtendedSimplex n → W.carrier → V.carrier}
    {Q : OpenClosedFamily (α.union (β.union γ)) _ n} {f : ExtendedSimplex n → X.carrier → Q.carrier}
    {g : ExtendedSimplex n → V.carrier → Q.carrier} (hT : OpenClosedFamily.IsUnion Z W T k l)
    (hV : OpenClosedFamily.IsUnion Y W V p q) (hQ : OpenClosedFamily.IsUnion X V Q f g)
    {φ₁ φ₂ φ₃ φ₄} (h₁ : IsUnionIso (K := K) (d := d) h φ₁) (h₂ : IsUnionIso hT φ₂)
    (h₃ : IsUnionIso hV φ₃) (h₄ : IsUnionIso hQ φ₄) :
    ∃ (u : C(ExtendedSimplex n × T.carrier, ExtendedSimplex n × Q.carrier))
      (hu : MapsTo u T.outgoingPart Q.outgoingPart) (hu' : IsLineIso u hu),
      (∀ b x, u (b, k b (i b x)) = (b, f b x)) ∧ (∀ b y, u (b, k b (j b y)) = (b, g b (p b y))) ∧
      (∀ b w, u (b, l b w) = (b, g b (q b w))) ∧ ∀ x y w,
        surfaceLine.pull u hu hu' (φ₄ (x ⊗ₜ φ₃ (y ⊗ₜ w))) = φ₂ (φ₁ (x ⊗ₜ y) ⊗ₜ w) := by
  obtain ⟨u, hu, u₁, u₂, u₃⟩ := exists_isRenumbering_assoc h hT hV hQ
  refine ⟨_, _, hu.isPairIso_outgoingPart.isLineIso, fun b x => Prod.ext rfl (u₁ b x),
    fun b y => Prod.ext rfl (u₂ b y), fun b w => Prod.ext rfl (u₃ b w), fun x y w => ?_⟩
  have a := (nonempty_orientation X).some
  have b := (nonempty_orientation Y).some
  have c := (nonempty_orientation W).some
  have hx := (exists_eq_smul_power (endEquiv X x) a).choose_spec
  have hy := (exists_eq_smul_power (endEquiv Y y) b).choose_spec
  have hw := (exists_eq_smul_power (endEquiv W w) c).choose_spec
  have hz := ((isPairGluing_union h).exists_isGlued b a).choose_spec
  have ht := ((isPairGluing_union hT).exists_isGlued c
    ((isPairGluing_union h).exists_isGlued b a).choose).choose_spec
  have hv := ((isPairGluing_union hV).exists_isGlued c b).choose_spec
  have ho := ((isPairGluing_union hQ).exists_isGlued
    ((isPairGluing_union hV).exists_isGlued c b).choose a).choose_spec
  have key := ((isPairGluing_union hV).isPullback_assoc_iff (isPairGluing_union hQ)
    (isPairGluing_union h) (isPairGluing_union hT) (M := .id _) ⟨.id, surjective_id, fun _ => .rfl⟩
    hu.isPairIso_outgoingEnds (fun q => Prod.ext rfl (u₃ q.1 q.2))
    (fun q => Prod.ext rfl (u₂ q.1 q.2)) (fun q => Prod.ext rfl (u₁ q.1 q.2)) hv ho hz ht).1
      (isPullback_of_eq_id (fun _ => rfl) _)
  exact (endEquiv T).injective ((hu.endEquiv_pull key (IsProductIso.endEquiv_eq h₄
    (isPairGluing_union hQ) ho (IsProductIso.endEquiv_eq h₃ (isPairGluing_union hV) hv hw hy)
      hx)).trans (Eq.trans (congrArg (· • _) (mul_assoc _ _ _).symm) (IsProductIso.endEquiv_eq h₂
        (isPairGluing_union hT) ht hw
          (IsProductIso.endEquiv_eq h₁ (isPairGluing_union h) hz hy hx)).symm))

/-- The isomorphisms for the two orders of the parts of a disjoint union agree up to sign. -/
theorem exists_pull_tmul_swap {Z' : OpenClosedFamily (β.union α) (β'.union α') n}
    {i' : ExtendedSimplex n → Y.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → X.carrier → Z'.carrier} (h' : OpenClosedFamily.IsUnion Y X Z' i' j')
    {φ φ'} (hφ : IsUnionIso (K := K) (d := d) h φ) (hφ' : IsUnionIso h' φ') :
    ∃ (u : C(ExtendedSimplex n × Z.carrier, ExtendedSimplex n × Z'.carrier))
      (hu : MapsTo u Z.outgoingPart Z'.outgoingPart) (hu' : IsLineIso u hu),
      (∀ b x, u (b, i b x) = (b, j' b x)) ∧ (∀ b y, u (b, j b y) = (b, i' b y)) ∧ ∀ x y,
        surfaceLine.pull u hu hu' (φ' (y ⊗ₜ x)) =
          (((d * X.degree * (d * Y.degree)).negOnePow : ℤ) : K) • φ (x ⊗ₜ y) := by
  obtain ⟨u, hu, u₁, u₂⟩ := exists_isRenumbering_swap h h'
  refine ⟨_, _, hu.isPairIso_outgoingPart.isLineIso, fun b x => Prod.ext rfl (u₁ b x),
    fun b y => Prod.ext rfl (u₂ b y), fun x y => ?_⟩
  have a := (nonempty_orientation X).some
  have b := (nonempty_orientation Y).some
  have hx := (exists_eq_smul_power (endEquiv X x) a).choose_spec
  have hy := (exists_eq_smul_power (endEquiv Y y) b).choose_spec
  obtain ⟨z, hz⟩ := (isPairGluing_union h).exists_isGlued b a
  obtain ⟨o, ho⟩ := (isPairGluing_union h').exists_isGlued a b
  have key := (isPairGluing_union h').isPullback_swap (isPairGluing_union h) (M := .id _)
    ⟨.id, surjective_id, fun _ => .rfl⟩ hu.isPairIso_outgoingEnds
    (fun q => Prod.ext rfl (u₂ q.1 q.2)) (fun q => Prod.ext rfl (u₁ q.1 q.2)) ho hz
      (isPullback_of_eq_id (fun _ => rfl) o)
  exact eq_sign_smul (endEquiv Z) (IsProductIso.endEquiv_eq hφ (isPairGluing_union h) hz hy hx)
    (hu.endEquiv_pull key (eq_sign_mul_smul (IsProductIso.endEquiv_eq hφ' (isPairGluing_union h') ho
      hx hy) ((power_ite _ _ _).trans (by rw [← degree_eq_eulerChar, ← degree_eq_eulerChar]))))
      (mul_comm _ _)

end Unions

end FurtherNotions.OpenClosedModuli
