import Canon.Lemmas.Links.Proofs.Ptolemy.SquaredCoordinate
import Canon.Published3.Bloch.Decoration
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.EdgeCount
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.HolonomyDecoration

/-!
# Decorations of the complex of a triangulation

The proofs about the quantum hyperbolic invariants decorate the complex of tetrahedra of a
triangulation by a cocycle and a vector at each vertex, `SpineCalculus.TetComplex.Decoration`. The
values of the edges are a cocycle on the triangulation, `QuantumHyperbolic.IsCocycle`. The vectors,
when they are not zero, are a decoration of the representation of the cocycle by cosets of the
unipotent group, `Published3.Decoration`, at the vertices of the lifted triangulation.

## Main definition

* `Published2.Links.DecoratedCocycle.LiftedVertex H x₀`: the vertices of the lifted triangulation.

## Main statements

* `Published2.Links.DecoratedCocycle.isCocycle_edgeValue`: the values of a decoration are a cocycle.
* `Published2.Links.DecoratedCocycle.exists_edgeValue_eq`: every cocycle arises, with any vectors.
* `Published2.Links.DecoratedCocycle.exists_decoration`: the vectors decorate the representation.
* `Published2.Links.DecoratedCocycle.exists_vector`: every decoration of it comes from vectors.
* `Published2.Links.DecoratedCocycle.isFull_iff`: in a full decoration the vectors at the ends of
  each edge are independent.
* `Published2.Links.DecoratedCocycle.edgeValue_holonomyDecoration`: the decoration of a path
  holonomy has the values of the paths of the edges.
-/

open TuraevViro QuantumHyperbolic SpineCalculus
open scoped Manifold

noncomputable section

namespace Published2.Links.DecoratedCocycle

section Space

variable {M : Type} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L}

open Classical in
/-- Values on the oriented edges that agree on glued edges depend only on the edge and on the point
at its beginning. -/
theorem eq_of_edgeOf_eq {A : Type*} {z : H.tri.Tet → Fin 4 → Fin 4 → A}
    (hz : ∀ (f : H.tri.Face) (a b : Fin 4), a ≠ (H.tri.side (f, false)).2 →
      b ≠ (H.tri.side (f, false)).2 → z (H.tri.side (f, true)).1 (H.tri.perm f a) (H.tri.perm f b) =
        z (H.tri.side (f, false)).1 a b) {t t' : H.tri.Tet} {a b a' b' : Fin 4} (hab : a ≠ b)
    (hab' : a' ≠ b') (he : edgeOf H.tri t a b = edgeOf H.tri t' a' b')
    (hv : cornerVertex H t a = cornerVertex H t' a') : z t a b = z t' a' b' := by
  let values : H.tri.Tet × TetEdge → Set (M × A) := fun p => {x | ∃ c d, c ≠ d ∧
    ({c, d} : Finset (Fin 4)) = p.2.1 ∧ (cornerPoint H.quasiRegular p.1 c, z p.1 c d) = x}
  have hstep : ∀ p q, H.tri.EdgeStep p q → values p = values q := by
    rintro p q ⟨f, h1, h2, h3, h4⟩
    ext x
    constructor
    · rintro ⟨c, d, hcd, hp, rfl⟩
      have hc : c ≠ (H.tri.side (f, false)).2 := ne_of_mem_of_not_mem (by simp [← hp]) h2
      have hd : d ≠ (H.tri.side (f, false)).2 := ne_of_mem_of_not_mem (by simp [← hp]) h2
      refine ⟨H.tri.perm f c, H.tri.perm f d, (H.tri.perm f).injective.ne hcd, ?_, ?_⟩
      · rw [h4, ← hp, Finset.image_insert, Finset.image_singleton]
      · rw [h1, h3, hz f c d hc hd, cornerPoint_perm _ f hc]
    · rintro ⟨c', d', hcd, hq, rfl⟩
      obtain ⟨c, hcp, rfl⟩ := Finset.mem_image.1 (show c' ∈ p.2.1.image (H.tri.perm f) by
        simp [← h4, ← hq])
      obtain ⟨d, hdp, rfl⟩ := Finset.mem_image.1 (show d' ∈ p.2.1.image (H.tri.perm f) by
        simp [← h4, ← hq])
      refine ⟨c, d, fun h => hcd (congrArg _ h), Finset.image_injective (H.tri.perm f).injective ?_,
        ?_⟩
      · rw [← h4, ← hq, Finset.image_insert, Finset.image_singleton]
      · rw [h1, h3, hz f c d (ne_of_mem_of_not_mem hcp h2) (ne_of_mem_of_not_mem hdp h2),
          cornerPoint_perm _ f (ne_of_mem_of_not_mem hcp h2)]
  rw [edgeOf_eq hab, edgeOf_eq hab'] at he
  have h' : values (t, ⟨{a, b}, Finset.card_pair hab⟩) =
      values (t', ⟨{a', b'}, Finset.card_pair hab'⟩) := congrArg (Quot.lift values hstep) he
  obtain ⟨c, d, hcd, hset, hx⟩ : (cornerPoint H.quasiRegular t' a', z t' a' b') ∈
      values (t, ⟨{a, b}, Finset.card_pair hab⟩) := h' ▸ ⟨a', b', hab', rfl, rfl⟩
  obtain ⟨hc, hd⟩ := Prod.mk.inj hx
  obtain rfl : c = a := cornerPoint_injective H.quasiRegular t
    (hc.trans (congrArg Subtype.val hv).symm)
  have hdb : d ∈ ({c, b} : Finset (Fin 4)) := by
    change _ = ({c, b} : Finset (Fin 4)) at hset
    simp [← hset]
  obtain rfl : d = b := by simpa [hcd.symm] using hdb
  exact hd

end Space

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {L : Set M} {H : HTriangulation M L}
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Equiv.Perm (Fin 4)}
  {hπ : H.tri.IsPositiveNumbering o π}

/-- The values of a decoration multiply along the triangles. -/
theorem value_mul (D : (toTetComplex H hπ).Decoration) {t : H.tri.Tet} {a b c : Fin 4}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    D.value (edgeOf H.tri t a c) (cornerVertex H t a) =
      D.value (edgeOf H.tri t a b) (cornerVertex H t a) *
        D.value (edgeOf H.tri t b c) (cornerVertex H t b) := by
  obtain ⟨a, rfl⟩ := (π t).surjective a
  obtain ⟨b, rfl⟩ := (π t).surjective b
  obtain ⟨c, rfl⟩ := (π t).surjective c
  exact D.value_mul t a b c (ne_of_apply_ne _ hab) (ne_of_apply_ne _ hbc) (ne_of_apply_ne _ hac)

/-- The values of a decoration at the two ends of an edge are inverse. -/
theorem value_swap (D : (toTetComplex H hπ).Decoration) {t : H.tri.Tet} {a b : Fin 4}
    (hab : a ≠ b) : D.value (edgeOf H.tri t b a) (cornerVertex H t b) =
      (D.value (edgeOf H.tri t a b) (cornerVertex H t a))⁻¹ := by
  rw [edgeOf_swap]
  exact D.value_inv _ _ _ (vertexEnds_edgeOf H hab)

/-- The value of a decoration on the edge from one vertex of a tetrahedron to another. -/
def edgeValue (D : (toTetComplex H hπ).Decoration) (t : H.tri.Tet) (a b : Fin 4) : PSL2 :=
  if a = b then 1 else D.value (edgeOf H.tri t a b) (cornerVertex H t a)

theorem edgeValue_self (D : (toTetComplex H hπ).Decoration) (t : H.tri.Tet) (a : Fin 4) :
    edgeValue D t a a = 1 :=
  if_pos rfl

theorem edgeValue_of_ne (D : (toTetComplex H hπ).Decoration) (t : H.tri.Tet) {a b : Fin 4}
    (hab : a ≠ b) : edgeValue D t a b = D.value (edgeOf H.tri t a b) (cornerVertex H t a) :=
  if_neg hab

/-- **The values of a decoration are a cocycle** on the triangulation. -/
theorem isCocycle_edgeValue (D : (toTetComplex H hπ).Decoration) :
    IsCocycle H.tri (edgeValue D) := by
  refine ⟨fun t a b c => ?_, fun f a b ha hb => ?_⟩
  · rcases eq_or_ne a b with rfl | hab
    · rw [edgeValue_self, one_mul]
    rcases eq_or_ne b c with rfl | hbc
    · rw [edgeValue_self, mul_one]
    rw [edgeValue_of_ne D t hab, edgeValue_of_ne D t hbc]
    rcases eq_or_ne a c with rfl | hac
    · rw [edgeValue_self, value_swap D hab, mul_inv_cancel]
    · rw [edgeValue_of_ne D t hac, value_mul D hab hbc hac]
  · rcases eq_or_ne a b with rfl | hab
    · rw [edgeValue_self, edgeValue_self]
    · rw [edgeValue_of_ne D _ hab, edgeValue_of_ne D _ ((H.tri.perm f).injective.ne hab),
        edgeOf_perm f hab ha hb]
      exact congrArg (D.value _) (Subtype.ext (cornerPoint_perm H.quasiRegular f ha))

open Classical in
/-- **Every cocycle arises**, with any vectors at the vertices. -/
theorem exists_edgeValue_eq (hπ : H.tri.IsPositiveNumbering o π)
    {z : H.tri.Tet → Fin 4 → Fin 4 → PSL2} (hz : IsCocycle H.tri z) (u : cornerSet H → Fin 2 → ℂ) :
    ∃ D : (toTetComplex H hπ).Decoration, edgeValue D = z ∧ D.point = u := by
  let value : H.tri.Edge → cornerSet H → PSL2 := fun e v =>
    if h : ∃ t a b, a ≠ b ∧ edgeOf H.tri t a b = e ∧ cornerVertex H t a = v then
      z h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
    else 1
  have hvalue {t a b} (hab : a ≠ b) :
      value (edgeOf H.tri t a b) (cornerVertex H t a) = z t a b := by
    have h : ∃ t' a' b', a' ≠ b' ∧ edgeOf H.tri t' a' b' = edgeOf H.tri t a b ∧
        cornerVertex H t' a' = cornerVertex H t a := ⟨t, a, b, hab, rfl, rfl⟩
    obtain ⟨hne, he, hv⟩ := h.choose_spec.choose_spec.choose_spec
    exact (dif_pos h).trans (eq_of_edgeOf_eq hz.2 hne hab he hv)
  have hone t a : z t a a = 1 := by simpa using hz.1 t a a a
  have hinv t a b : z t b a = (z t a b)⁻¹ :=
    eq_inv_of_mul_eq_one_right ((hz.1 t a b a).trans (hone t a))
  let D : (toTetComplex H hπ).Decoration :=
    { value
      value_inv e u v he := by
        obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
        rw [show (toTetComplex H hπ).ends (edgeOf H.tri t a b) = _ from vertexEnds_edgeOf H hab,
          Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hvalue hab, ← edgeOf_swap, hvalue hab.symm, hinv]
        · rw [hvalue hab, ← edgeOf_swap, hvalue hab.symm, hinv t b a]
      value_mul t a b c hab hbc hac := by
        have h := fun i j (hij : i ≠ j) => hvalue (t := t) ((π t).injective.ne hij)
        exact (h a c hac).trans ((hz.1 t _ (π t b) _).symm.trans
          (congrArg₂ (· * ·) (h a b hab) (h b c hbc)).symm)
      point := u }
  refine ⟨D, ?_, rfl⟩
  funext t a b
  rcases eq_or_ne a b with rfl | hab
  · rw [edgeValue_self, hone]
  · rw [edgeValue_of_ne D t hab]
    exact hvalue hab

/-- **In a full decoration the vectors at the ends of each edge are independent**, when they are
compared at one of them. -/
theorem isFull_iff (D : (toTetComplex H hπ).Decoration) : D.IsFull ↔ ∀ t a b, a ≠ b →
    det2 (D.point (cornerVertex H t a))
      (moveVec (edgeValue D t a b) (D.point (cornerVertex H t b))) ≠ 0 := by
  have key {t a b} (hab : a ≠ b) : D.sqBracket (edgeOf H.tri t a b) =
      det2 (D.point (cornerVertex H t a))
        (moveVec (edgeValue D t a b) (D.point (cornerVertex H t b))) ^ 2 := by
    rw [D.sqBracket_eq (vertexEnds_edgeOf H hab), edgeValue_of_ne D t hab]
  constructor
  · intro h t a b hab h0
    exact h (edgeOf H.tri t a b) (by rw [key hab, h0, zero_pow two_ne_zero])
  · intro h e
    obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
    rw [key hab]
    exact pow_ne_zero 2 (h t a b hab)

/-- **The decoration of a path holonomy** has on an edge the value of its path. -/
theorem edgeValue_holonomyDecoration (P : PathHolonomy M) (u : M → Fin 2 → ℂ) (t : H.tri.Tet)
    (a b : Fin 4) : edgeValue (holonomyDecoration H P u hπ) t a b =
      P.toFun (edgePath H.tri H.quasiRegular.1 t a b) := by
  rcases eq_or_ne a b with rfl | hab
  · refine ((edgeValue_self _ t a).trans
      (P.apply_refl (corner H.tri H.quasiRegular.1 t a)).symm).trans (P.apply_congr _ _ fun s => ?_)
    refine congrArg (point H.tri H.quasiRegular.1 t) (a₁ := ⟨Pi.single a 1, _⟩)
      (Subtype.ext (funext fun i => ?_))
    show (Pi.single a 1 : Fin 4 → ℝ) i = (1 - (s : ℝ)) * _ + (s : ℝ) * _
    ring
  · exact (edgeValue_of_ne _ t hab).trans (holonomyValue_edgeOf H P hab)

/-! ### The vectors as a decoration of the representation -/

section Lifted

open Published.Links.SquaredCoordinate Published.Ptolemy

variable {M : Type} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L} {x₀ : M}

variable (H x₀) in
/-- A vertex of the lift of the triangulation to the universal cover: a vertex with a class of paths
to it from the base point. -/
def LiftedVertex : Type :=
  Σ v : cornerSet H, Path.Homotopic.Quotient x₀ (v : M)

instance : MulAction (FundamentalGroup M x₀) (LiftedVertex H x₀) where
  smul p x := ⟨x.1, (FundamentalGroup.toPath p⁻¹).trans x.2⟩
  one_smul x := congrArg (Sigma.mk x.1) (Path.Homotopic.Quotient.refl_trans x.2)
  mul_smul p q x := by
    refine congrArg (Sigma.mk x.1) ?_
    rw [mul_inv_rev]
    exact Path.Homotopic.Quotient.trans_assoc (FundamentalGroup.toPath p⁻¹)
      (FundamentalGroup.toPath q⁻¹) x.2

variable {ρ : FundamentalGroup M x₀ →* PSL2} {F : ∀ p : M, Path.Homotopic.Quotient x₀ p → PSL2}

/-- A frame of a representation is equivariant. -/
theorem frame_smul (hF : ∀ (p : M) (ℓ : Path.Homotopic.Quotient x₀ x₀)
      (ξ : Path.Homotopic.Quotient x₀ p),
      F p (ℓ.trans ξ) = (ρ (FundamentalGroup.fromPath ℓ))⁻¹ * F p ξ)
    (p : FundamentalGroup M x₀) (x : LiftedVertex H x₀) :
    F _ (p • x).2 = ρ p * F _ x.2 := by
  refine (hF _ _ _).trans (congrArg (· * _) ?_)
  rw [← map_inv]
  exact congrArg ρ (inv_inv p)

/-- **The vectors decorate the representation.** Nonzero vectors at the vertices, moved by a frame
of the representation `ρ` as in `QuantumHyperbolic.Represents`, are a decoration of `ρ` by cosets of
the unipotent group. -/
theorem exists_decoration (hF : ∀ (p : M) (ℓ : Path.Homotopic.Quotient x₀ x₀)
      (ξ : Path.Homotopic.Quotient x₀ p),
      F p (ℓ.trans ξ) = (ρ (FundamentalGroup.fromPath ℓ))⁻¹ * F p ξ)
    (u : cornerSet H → {p : Fin 2 → ℂ // p ≠ 0}) :
    ∃ d : Published3.Decoration (pslEquiv.toMonoidHom.comp ρ) (unipotentModSigns 2)
      (LiftedVertex H x₀), ∀ x, d x = pslEquiv (F _ x.2) • vectorCoset (u x.1) :=
  ⟨⟨fun x => pslEquiv (F _ x.2) • vectorCoset (u x.1), fun p x => by
    rw [frame_smul hF, map_mul, mul_smul]
    rfl⟩, fun _ => rfl⟩

/-- **Every decoration of the representation comes from vectors.** -/
theorem exists_vector (hF : ∀ (p : M) (ℓ : Path.Homotopic.Quotient x₀ x₀)
      (ξ : Path.Homotopic.Quotient x₀ p),
      F p (ℓ.trans ξ) = (ρ (FundamentalGroup.fromPath ℓ))⁻¹ * F p ξ)
    (d : Published3.Decoration (pslEquiv.toMonoidHom.comp ρ) (unipotentModSigns 2)
      (LiftedVertex H x₀)) : ∃ u : cornerSet H → {p : Fin 2 → ℂ // p ≠ 0},
      ∀ x, d x = pslEquiv (F _ x.2) • vectorCoset (u x.1) := by
  have key : ∀ v : cornerSet H, ∃ u : {p : Fin 2 → ℂ // p ≠ 0},
      ∀ ξ : Path.Homotopic.Quotient x₀ (v : M), d ⟨v, ξ⟩ = pslEquiv (F _ ξ) • vectorCoset u := by
    intro v
    rcases isEmpty_or_nonempty (Path.Homotopic.Quotient x₀ (v : M)) with h | ⟨⟨ξ₀⟩⟩
    · exact ⟨⟨![1, 0], by simp⟩, fun ξ => (h.false ξ).elim⟩
    · obtain ⟨u, hu⟩ := vectorCoset_surjective ((pslEquiv (F _ ξ₀))⁻¹ • d ⟨v, ξ₀⟩)
      refine ⟨u, fun ξ => ?_⟩
      let p : FundamentalGroup M x₀ := (FundamentalGroup.fromPath (ξ.trans ξ₀.symm))⁻¹
      have hp : (p • ⟨v, ξ₀⟩ : LiftedVertex H x₀) = ⟨v, ξ⟩ := by
        refine congrArg (Sigma.mk v) ?_
        rw [inv_inv]
        exact (Path.Homotopic.Quotient.trans_assoc ξ ξ₀.symm ξ₀).trans (by
          rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl])
      have h1 := map_smulₛₗ d p ⟨v, ξ₀⟩
      have h2 := frame_smul hF p (⟨v, ξ₀⟩ : LiftedVertex H x₀)
      rw [hp] at h1 h2
      rw [h1, h2, hu, map_mul, mul_smul, smul_inv_smul]
      rfl
  choose u hu using key
  exact ⟨u, fun x => hu x.1 x.2⟩

end Lifted

end Published2.Links.DecoratedCocycle
