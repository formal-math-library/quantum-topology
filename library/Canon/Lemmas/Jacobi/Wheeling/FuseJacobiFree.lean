import Canon.Lemmas.Jacobi.PBW.FuseJacobi

/-!
# The Jacobi identity for merged legs, with one leg kept

Three distinct legs `x`, `y`, `z` of a Jacobi diagram on a skeleton, at any sites, can be merged
into the leg `x` in three ways: as `[[x, y], z]`, as `[[x, z], y]` and as `[x, [y, z]]`. The three
diagrams have the same lists of legs, and their classes satisfy the Jacobi identity
`[[x, y], z] - [[x, z], y] = [x, [y, z]]`.

The diagram `[[x, z], y]` is the diagram `[y, [x, z]]` of the library's Jacobi identity for three
legs that follow each other at one site, with the two partners at the second new vertex exchanged
and with `x` as the remaining leg. Since no leg changes its place, the identity holds here
without a condition on the sites of the three legs.
-/

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} {M : Type*} [AddCommGroup M]

/-- A diagram in which two legs are merged, and then two legs of the result, is identified with
a diagram `E` in which two half-edges at a vertex have exchanged their partners, as soon as
bijections of vertices and legs respect, up to this exchange, the pairing of the old half-edges
and the edges at slot `0` of the two new vertices. -/
theorem Iso.of_fuse_fuse_swapSlots {κ : S → SiteKind} (X : TangleDiagram S) {p q : X.L}
    (hpq : p ≠ q) {p' q' : {l : X.L // l ≠ q}} (h' : p' ≠ q') {E : TangleDiagram S} (v : E.V)
    (i j : Fin 3) (f : Option (Option X.V) ≃ E.V) (g : {l : {l : X.L // l ≠ q} // l ≠ q'} ≃ E.L)
    (h1 : ∀ a : HalfEdge X.V X.L,
      E.graph.pair (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (halfEdgeEquiv f g
          (fuseEquiv p' q' h' (Sum.inl (fuseEquiv p q hpq (Sum.inl a))))))
        = Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (halfEdgeEquiv f g
          (fuseEquiv p' q' h' (Sum.inl (fuseEquiv p q hpq (Sum.inl (X.graph.pair a)))))))
    (h2 : E.graph.pair (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (f (some none), 0)))
        = Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
          (halfEdgeEquiv f g (fuseEquiv p' q' h' (Sum.inl (Sum.inr ⟨p, hpq⟩)))))
    (h3 : E.graph.pair (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (f none, 0)))
        = Sum.inr (g ⟨p', h'⟩))
    (hlegs : ∀ s, (κ s).SameLegs (E.legs s) ((((X.fuse p q hpq).fuse p' q' h').legs s).map g)) :
    Iso κ ((X.fuse p q hpq).fuse p' q' h') (E.swapSlots v i j) := by
  refine Iso.of_fuse_fuse X hpq h' f g (fun a => ?_) ?_ ?_ hlegs
  · exact (swapSlots_pair E v i j _).trans
      ((congrArg (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) (h1 a)).trans
        (Equiv.swap_apply_self _ _ _))
  · exact (swapSlots_pair E v i j _).trans
      ((congrArg (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) h2).trans
        (Equiv.swap_apply_self _ _ _))
  · exact (swapSlots_pair E v i j _).trans
      ((congrArg (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) h3).trans
        (Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl))

section jacobi

variable (X : TangleDiagram S) {x y z : X.L} (hxz : x ≠ z) (hyz : y ≠ z)
  (hC : (⟨x, hxz⟩ : {l : X.L // l ≠ z}) ≠ ⟨y, hyz⟩)

/-- The diagram `[[x, z], y]` is identified with a diagram obtained from `[x, [y, z]]` by four
exchanges of partners: a reversal of the cyclic order at the second new vertex, the exchange of
the second term of the IHX relation at the edge joining the two new vertices, and two more
reversals at the second new vertex. The legs keep their places. -/
theorem iso_fuse_fuse_ihxSwap_two_keep (κ : S → SiteKind)
    (hD : (((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).graph.pair
      (Sum.inl (some none, 0)) = Sum.inl (none, 0)) :
    Iso κ ((X.fuse x z hxz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC)
      ((((((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).ihxSwap
        (some none) none 2 hD (by decide)).swapSlots none 0 1).swapSlots none 1 2) := by
  have hxy : x ≠ y := fun h => hC (Subtype.ext h)
  -- the first three exchanges, as one map of the half-edges, and the fourth one
  obtain ⟨τ, hτ⟩ : ∃ τ : HalfEdge (Option (Option X.V)) {l : {l : X.L // l ≠ z} // l ≠ ⟨y, hyz⟩} →
      HalfEdge (Option (Option X.V)) {l : {l : X.L // l ≠ z} // l ≠ ⟨y, hyz⟩},
      ∀ c, τ c = Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1))
        (Equiv.swap (Sum.inl (some none, 2)) (Sum.inl (none, 2))
          (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1)) c)) := ⟨_, fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : HalfEdge (Option (Option X.V)) {l : {l : X.L // l ≠ z} // l ≠ ⟨y, hyz⟩} →
      HalfEdge (Option (Option X.V)) {l : {l : X.L // l ≠ z} // l ≠ ⟨y, hyz⟩},
      ∀ c, σ c = Equiv.swap (Sum.inl (none, 1)) (Sum.inl (none, 2)) c := ⟨_, fun _ => rfl⟩
  have hpair : ∀ c, (((((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).ihxSwap
        (some none) none 2 hD (by decide)).swapSlots none 0 1).graph.pair (τ c)
      = τ (((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).graph.pair c) := fun c =>
    (congrArg _ (hτ c)).trans
      ((swapSlots_ihxSwap_swapSlots_pair ((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC)
        (some none) none none 2 0 1 hD (by decide) c).trans (hτ _).symm)
  have τv : ∀ (w : X.V) (i : Fin 3),
      τ (Sum.inl (some (some w), i)) = Sum.inl (some (some w), i) := by
    intro w i
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τl : ∀ l, τ (Sum.inr l) = Sum.inr l := by
    intro l
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ10 : τ (Sum.inl (some none, 0)) = Sum.inl (some none, 0) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ11 : τ (Sum.inl (some none, 1)) = Sum.inl (some none, 1) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ12 : τ (Sum.inl (some none, 2)) = Sum.inl (none, 2) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ20 : τ (Sum.inl (none, 0)) = Sum.inl (none, 0) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ21 : τ (Sum.inl (none, 1)) = Sum.inl (none, 1) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ22 : τ (Sum.inl (none, 2)) = Sum.inl (some none, 2) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have σv : ∀ (w : Option X.V) (i : Fin 3),
      σ (Sum.inl (some w, i)) = Sum.inl (some w, i) := by
    intro w i
    rw [hσ]
    simp [Equiv.swap_apply_def]
  have σl : ∀ l, σ (Sum.inr l) = Sum.inr l := by
    intro l
    rw [hσ]
    simp [Equiv.swap_apply_def]
  have σ0 : σ (Sum.inl (none, 0)) = Sum.inl (none, 0) := by
    rw [hσ]
    simp [Equiv.swap_apply_def]
  have σ1 : σ (Sum.inl (none, 1)) = Sum.inl (none, 2) :=
    (hσ _).trans (Equiv.swap_apply_left _ _)
  have σ2 : σ (Sum.inl (none, 2)) = Sum.inl (none, 1) :=
    (hσ _).trans (Equiv.swap_apply_right _ _)
  -- the half-edges of `X` sit in the two diagrams in corresponding places
  have key : ∀ a : HalfEdge X.V X.L,
      σ (fuseEquiv (⟨x, hxz⟩ : {l : X.L // l ≠ z}) ⟨y, hyz⟩ hC
            (Sum.inl (fuseEquiv x z hxz (Sum.inl a))))
        = τ (fuseEquiv (⟨x, hxz⟩ : {l : X.L // l ≠ z}) ⟨y, hyz⟩ hC
                (Sum.inl (fuseEquiv y z hyz (Sum.inl a)))) := by
    rintro (⟨w, i⟩ | l)
    · rw [fuseEquiv_inl_inl, fuseEquiv_inl_inl, fuseEquiv_inl_inl, fuseEquiv_inl_inl, τv, σv]
    · by_cases h1 : l = x
      · rw [h1, fuseEquiv_inl_inr_left, fuseEquiv_inl_inl,
          fuseEquiv_inl_inr_of_ne y z hyz hxz hxy, fuseEquiv_inl_inr_left, τ22, σv]
      · by_cases h2 : l = y
        · rw [h2, fuseEquiv_inl_inr_of_ne x z hxz hyz (Ne.symm hxy), fuseEquiv_inl_inr_right,
            fuseEquiv_inl_inr_left, fuseEquiv_inl_inl, τ12, σ1]
        · by_cases h3 : l = z
          · rw [h3, fuseEquiv_inl_inr_right, fuseEquiv_inl_inl, fuseEquiv_inl_inr_right,
              fuseEquiv_inl_inl, τ11, σv]
          · rw [fuseEquiv_inl_inr_of_ne x z hxz h3 h1,
              fuseEquiv_inl_inr_of_ne _ _ hC (fun h => h2 (congrArg Subtype.val h))
                (fun h => h1 (congrArg Subtype.val h)),
              fuseEquiv_inl_inr_of_ne y z hyz h3 h2,
              fuseEquiv_inl_inr_of_ne _ _ hC (fun h => h2 (congrArg Subtype.val h))
                (fun h => h1 (congrArg Subtype.val h)), τl, σl]
  have hE : ∀ w : HalfEdge (Option (Option X.V)) {l : {l : X.L // l ≠ z} // l ≠ ⟨y, hyz⟩},
      halfEdgeEquiv (Equiv.refl (Option (Option X.V)))
        (Equiv.refl {l : {l : X.L // l ≠ z} // l ≠ ⟨y, hyz⟩}) w = w := fun w => by
    rw [halfEdgeEquiv_refl]
    rfl
  refine @Iso.of_fuse_fuse_swapSlots S κ X x z hxz ⟨x, hxz⟩ ⟨y, hyz⟩ hC
    (((((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).ihxSwap
      (some none) none 2 hD (by decide)).swapSlots none 0 1) none 1 2
    (Equiv.refl (Option (Option X.V))) (Equiv.refl {l : {l : X.L // l ≠ z} // l ≠ ⟨y, hyz⟩})
    (fun a => ?_) ?_ ?_ (fun t => ?_)
  · exact ((congrArg _ (((hσ _).symm.trans (congrArg σ (hE _))).trans (key a))).trans
      ((hpair _).trans ((congrArg τ (fuse_fuse_pair_emb X hyz hC a)).trans (key _).symm))).trans
      ((congrArg σ (hE _)).symm.trans (hσ _))
  · refine Eq.trans ?_ ((congrArg σ (hE _)).symm.trans (hσ _))
    refine Eq.trans (congrArg _ ((hσ _).symm.trans ((σv none 0).trans τ10.symm))) ?_
    refine (hpair _).trans ?_
    refine ((congrArg τ (fuse_fuse_pair_some_none_right X hxz hyz hC)).trans τ21).trans ?_
    exact σ2.symm.trans (congrArg σ (fuseEquiv_inl_inr_left _ _ hC).symm)
  · refine Eq.trans (congrArg _ ((hσ _).symm.trans (σ0.trans τ20.symm))) ?_
    refine (hpair _).trans ?_
    exact (congrArg τ (fuse_pair_none_zero (X.fuse y z hyz) hC)).trans (τl _)
  · exact SiteKind.SameLegs.of_eq _ (List.map_id _).symm

end jacobi

/-- The Jacobi identity for three distinct legs at any sites, for a function `G` on diagrams
that respects the identification of diagrams, AS and IHX: merging `y` into `x` and then `z`
into the result, minus merging `z` into `x` and then `y` into the result, is merging `z` into
`y` and then the result into `x`. The leg `x` is the one that remains in all three. -/
theorem jacobi_fuse_keep (κ : S → SiteKind) (G : TangleDiagram S → M)
    (hiso : ∀ D E : TangleDiagram S, Iso κ D E → G E = G D)
    (has : ∀ (D : TangleDiagram S) (v : D.V) (i j : Fin 3), i ≠ j →
      G (D.swapSlots v i j) = - G D)
    (hihx : ∀ (D : TangleDiagram S) (v w : D.V)
      (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w →
      G D = G (D.ihxSwap v w 1 hD (by decide)) + G (D.ihxSwap v w 2 hD (by decide)))
    (X : TangleDiagram S) {x y z : X.L} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    G ((X.fuse x y hxy).fuse ⟨x, hxy⟩ ⟨z, hyz.symm⟩ fun h => hxz (congrArg Subtype.val h))
      - G ((X.fuse x z hxz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ fun h => hxy (congrArg Subtype.val h))
      = G ((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ fun h => hxy (congrArg Subtype.val h)) := by
  have hA : (⟨x, hxy⟩ : {l : X.L // l ≠ y}) ≠ ⟨z, hyz.symm⟩ :=
    fun h => hxz (congrArg Subtype.val h)
  have hC : (⟨x, hxz⟩ : {l : X.L // l ≠ z}) ≠ ⟨y, hyz⟩ :=
    fun h => hxy (congrArg Subtype.val h)
  have hD := fuse_fuse_swapSlots_pair X hxz hyz hC
  have e1 := has ((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC) none 0 1 (by decide)
  have e2 := hihx (((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1)
    (some none) none hD (Option.some_ne_none none)
  have e3 := has ((((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).ihxSwap
    (some none) none 1 hD (by decide)) (some none) 0 2 (by decide)
  have e4 := has ((((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).ihxSwap
    (some none) none 2 hD (by decide)) none 0 1 (by decide)
  have e7 := has (((((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).ihxSwap
    (some none) none 2 hD (by decide)).swapSlots none 0 1) none 1 2 (by decide)
  have e5 := hiso _ _ (iso_fuse_fuse_ihxSwap_one X hxy hxz hyz hC κ hA hD)
  have e6 := hiso _ _ (iso_fuse_fuse_ihxSwap_two_keep X hxz hyz hC κ hD)
  have h1 := e5.symm.trans e3
  have h2 := e6.symm.trans (e7.trans ((congrArg Neg.neg e4).trans (neg_neg _)))
  exact (congrArg₂ (· - ·) h1 h2).trans ((neg_add' _ _).symm.trans
    ((congrArg Neg.neg (e2.symm.trans e1)).trans (neg_neg _)))

end TangleDiagram

namespace TangleSpace

variable {S : Type} {k : Type*} [CommRing k] {κ : S → SiteKind}

/-- The Jacobi identity for the classes of the three diagrams in which three distinct legs `x`,
`y`, `z`, at any sites, are merged into the leg `x`: `[[x, y], z] - [[x, z], y] = [x, [y, z]]`. -/
theorem of_fuse_fuse_sub (X : TangleDiagram S) {x y z : X.L} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    of k κ ((X.fuse x y hxy).fuse ⟨x, hxy⟩ ⟨z, hyz.symm⟩ fun h => hxz (congrArg Subtype.val h))
      - of k κ ((X.fuse x z hxz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ fun h => hxy (congrArg Subtype.val h))
      = of k κ ((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ fun h => hxy (congrArg Subtype.val h)) :=
  TangleDiagram.jacobi_fuse_keep κ (of k κ) (fun _ _ h => of_iso h)
    (fun D v _ _ hij => of_swapSlots D v hij) (fun D _ _ hD hvw => of_ihx D hD hvw) X hxy hxz hyz

end TangleSpace

end Jacobi
