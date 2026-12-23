/-
Loops which run through a given part of a space.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Peripheral

/-!
# Loops through a piece

Let `P` be a part of a space `M`, and join the base point to points `x`, `y` of `P` by arcs.  The
loops which run along the first arc, then inside `P`, and back along the second arc form a set of
elements of the fundamental group.  For one arc this is a subgroup, the image of the fundamental
group of `P`; if both arcs reach `P` at the same point and run inside it afterwards, it is the
image of the fundamental group of `P` at that point.

## Main definitions

* `UniversalPairing.pieceArcs P g g'`: the set of loops through `P`.

## Main results

* `UniversalPairing.mem_pieceArcs_iff`, `UniversalPairing.exists_conj_of_arcs`: other arcs.
* `UniversalPairing.pieceArcs_trans`: the loops through a piece which the arcs enter at one point.
* `UniversalPairing.peripheral_mem_pieceArcs`: peripheral elements of a surface in the piece.
-/

open CategoryTheory Function Set

noncomputable section

namespace UniversalPairing

variable {M : Type*} [TopologicalSpace M] {a x y z : M} {P : Set M}

/-- The elements of the fundamental group given by the loops which run along `g`, then inside
`P`, and back along `g'`. -/
def pieceArcs (P : Set M) (g : Path a x) (g' : Path a y) : Set (FundamentalGroup M a) :=
  {l | ∃ γ : Path x y, (∀ t, γ t ∈ P) ∧
    l = FundamentalGroup.fromPath (.mk (g.trans (γ.trans g'.symm)))}

/-- The inclusion of a part of a space. -/
def inclusionMap (P : Set M) : C(P, M) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The loops through a piece along one arc are the image of its fundamental group. -/
theorem pieceArcs_self {x : P} (g : Path a (inclusionMap P x)) :
    pieceArcs P g g = (peripheral (inclusionMap P) g).range := by
  ext l
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨FundamentalGroup.fromPath (.mk ⟨⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩,
      Subtype.ext γ.source, Subtype.ext γ.target⟩), rfl⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    exact ⟨γ.map continuous_subtype_val, fun t => (γ t).2, rfl⟩

/-- The peripheral elements of a surface whose component lies in the piece. -/
theorem peripheral_mem_pieceArcs {S : Type*} [TopologicalSpace S] (f : C(S, M)) {s : S}
    (g : Path a (f s)) (h : ∀ t ∈ connectedComponent s, f t ∈ P) (l : FundamentalGroup S s) :
    peripheral f g l ∈ pieceArcs P g g := by
  obtain ⟨c, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
  exact ⟨c.map f.continuous, fun t => h _ ((isPreconnected_range
    c.continuous).subset_connectedComponent ⟨0, c.source⟩ ⟨t, rfl⟩), rfl⟩

/-- Classes of paths, as arrows of the fundamental groupoid. -/
abbrev arrow (γ : Path x y) : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
  FundamentalGroupoid.fromPath (.mk γ)

/-- Two arrows with a common first part. -/
theorem conj_comp {C : Type*} [Groupoid C] {a b c d : C} (u : a ⟶ b) (v : b ⟶ c) (w : c ⟶ d)
    (t : b ⟶ d) : (u ≫ v) ≫ w ≫ Groupoid.inv (u ≫ t) =
      u ≫ (v ≫ w ≫ Groupoid.inv t) ≫ Groupoid.inv u := by
  simp

/-- **Peripheral homomorphisms compose**: first inside a piece, then along an arc to the piece. -/
theorem peripheral_peripheral {S N : Type*} [TopologicalSpace S] [TopologicalSpace N] (f : C(S, N))
    (i : C(N, M)) {x : N} {s : S} (g : Path a (i x)) (γ : Path x (f s)) (c : FundamentalGroup S s) :
    peripheral i g (peripheral f γ c) =
      peripheral (i.comp f) (s := s) (g.trans (γ.map i.continuous)) c := by
  rw [peripheral_apply i g, map_peripheral, peripheral_apply (i.comp f) (s := s),
    peripheral_apply (i.comp f) (s := s)]
  change arrow g ≫ (arrow (γ.map i.continuous) ≫ _ ≫ inv (arrow (γ.map i.continuous))) ≫
    inv (arrow g) = (arrow g ≫ arrow (γ.map i.continuous)) ≫ _ ≫
      inv (arrow g ≫ arrow (γ.map i.continuous))
  simp

/-- **Change of the arcs**: loops through a piece along other arcs. -/
theorem mem_pieceArcs_iff (g h : Path a x) (g' h' : Path a y) {l : FundamentalGroup M a} :
    l ∈ pieceArcs P g g' ↔ FundamentalGroup.fromPath (.mk (g'.trans h'.symm)) * l *
      (FundamentalGroup.fromPath (.mk (g.trans h.symm)))⁻¹ ∈ pieceArcs P h h' := by
  have key : ∀ γ : Path x y, FundamentalGroup.fromPath (.mk (g'.trans h'.symm)) *
      FundamentalGroup.fromPath (.mk (g.trans (γ.trans g'.symm))) *
      (FundamentalGroup.fromPath (.mk (g.trans h.symm)))⁻¹ =
      FundamentalGroup.fromPath (.mk (h.trans (γ.trans h'.symm))) := fun γ => by
    change Groupoid.inv (arrow g ≫ Groupoid.inv (arrow h)) ≫
      (arrow g ≫ arrow γ ≫ Groupoid.inv (arrow g')) ≫ arrow g' ≫ Groupoid.inv (arrow h') =
      arrow h ≫ arrow γ ≫ Groupoid.inv (arrow h')
    simp
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ, key γ⟩
  · rintro ⟨γ, hγ, h⟩
    rw [← key γ] at h
    exact ⟨γ, hγ, mul_left_cancel (mul_right_cancel h)⟩

/-- Change of the arcs for the images of loops through a piece under a homomorphism. -/
theorem mem_image_pieceArcs_iff {Q : Type*} [Group Q] (i : FundamentalGroup M a →* Q)
    (g h : Path a x) (g' h' : Path a y) {p : Q} :
    p ∈ i '' pieceArcs P g g' ↔ i (FundamentalGroup.fromPath (.mk (g'.trans h'.symm))) * p *
      (i (FundamentalGroup.fromPath (.mk (g.trans h.symm))))⁻¹ ∈ i '' pieceArcs P h h' := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, (mem_pieceArcs_iff g h g' h').1 hl, by simp only [map_mul, map_inv]⟩
  · rintro ⟨l, hl, hp⟩
    refine ⟨(FundamentalGroup.fromPath (.mk (g'.trans h'.symm)))⁻¹ * l *
      FundamentalGroup.fromPath (.mk (g.trans h.symm)), (mem_pieceArcs_iff g h g' h').2 ?_, ?_⟩
    · simpa only [mul_assoc, mul_inv_cancel, mul_inv_cancel_left, mul_one] using hl
    · simp only [map_mul, map_inv, hp, mul_assoc, inv_mul_cancel, inv_mul_cancel_left, mul_one]

/-- **Two spaces with loops in one group, compared along other arcs.**  If the peripheral
homomorphisms are conjugate in a group by given elements, then they are so for other arcs, by other
elements, and it does not matter for which arcs the loops through two pieces are compared. -/
theorem exists_conj_of_arcs {S N Q I : Type*} [TopologicalSpace S] [TopologicalSpace N] [Group Q]
    {f : C(S, M)} {f' : C(S, N)} {b : N} (i : FundamentalGroup M a →* Q)
    (j : FundamentalGroup N b →* Q) {s : I → S} (g h : ∀ k, Path a (f (s k)))
    (d e : ∀ k, Path b (f' (s k))) (q : I → Q)
    (hq : ∀ k c, j (peripheral f' (d k) c) = q k * i (peripheral f (g k) c) * (q k)⁻¹) :
    ∃ r : I → Q, (∀ k c, j (peripheral f' (e k) c) = r k * i (peripheral f (h k) c) * (r k)⁻¹) ∧
      ∀ (U : Set M) (U' : Set N) (k l : I),
        (∀ p, p ∈ i '' pieceArcs U (h k) (h l) ↔
          r l * p * (r k)⁻¹ ∈ j '' pieceArcs U' (e k) (e l)) →
        ∀ p, p ∈ i '' pieceArcs U (g k) (g l) ↔
          q l * p * (q k)⁻¹ ∈ j '' pieceArcs U' (d k) (d l) := by
  refine ⟨fun k => j (FundamentalGroup.fromPath (.mk ((d k).trans (e k).symm))) * q k *
    (i (FundamentalGroup.fromPath (.mk ((g k).trans (h k).symm))))⁻¹, fun k c => ?_,
    fun U U' k l H p => ?_⟩
  · rw [peripheral_eq_conj f' (d k) (e k), peripheral_eq_conj f (g k) (h k)]
    simp only [map_mul, map_inv, hq, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  · rw [mem_image_pieceArcs_iff i (g k) (h k) (g l) (h l), H,
      mem_image_pieceArcs_iff j (d k) (e k) (d l) (e l)]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

/-- **Loops through a piece which both arcs enter at one point** and do not leave afterwards. -/
theorem pieceArcs_trans {x y z : P} (g : Path a (inclusionMap P x)) (γ : Path x y) (δ : Path x z) :
    pieceArcs P (g.trans (γ.map (inclusionMap P).continuous))
      (g.trans (δ.map (inclusionMap P).continuous)) = (peripheral (inclusionMap P) g).range := by
  have key (ε : Path y z) : FundamentalGroup.fromPath
      (.mk ((g.trans (γ.map (inclusionMap P).continuous)).trans
        ((ε.map (inclusionMap P).continuous).trans
          (g.trans (δ.map (inclusionMap P).continuous)).symm))) = peripheral (inclusionMap P) g
      (FundamentalGroup.fromPath (.mk (γ.trans (ε.trans δ.symm)))) := by
    let m := FundamentalGroupoid.map (inclusionMap P)
    change (arrow g ≫ m.map (arrow γ)) ≫ m.map (arrow ε) ≫
      Groupoid.inv (arrow g ≫ m.map (arrow δ)) =
      arrow g ≫ m.map (arrow γ ≫ arrow ε ≫ Groupoid.inv (arrow δ)) ≫ Groupoid.inv (arrow g)
    have e : m.map (arrow γ ≫ arrow ε ≫ Groupoid.inv (arrow δ)) =
        m.map (arrow γ) ≫ m.map (arrow ε) ≫ Groupoid.inv (m.map (arrow δ)) := by
      simp only [Groupoid.inv_eq_inv, Functor.map_comp, Functor.map_inv]
    rw [e]
    exact conj_comp (arrow g) (m.map (arrow γ)) (m.map (arrow ε)) (m.map (arrow δ))
  ext l
  constructor
  · rintro ⟨ε, hε, rfl⟩
    exact ⟨_, (key ⟨⟨fun t => ⟨ε t, hε t⟩, by fun_prop⟩, Subtype.ext ε.source,
      Subtype.ext ε.target⟩).symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨c, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    refine ⟨(γ.symm.trans (c.trans δ)).map (inclusionMap P).continuous, fun t => Subtype.prop _, ?_⟩
    refine Eq.trans ?_ (key (γ.symm.trans (c.trans δ))).symm
    refine congrArg (peripheral (inclusionMap P) g) ?_
    change arrow c = arrow γ ≫ (Groupoid.inv (arrow γ) ≫ arrow c ≫ arrow δ) ≫
      Groupoid.inv (arrow δ)
    simp

end UniversalPairing
