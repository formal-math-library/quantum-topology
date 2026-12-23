import Canon.Lemmas.HigherCat.ConnectedFibreProduct
import Canon.Lemmas.HigherCat.LoopClasses
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Components of homotopy fibre products by their legs

When the legs of a homotopy fibre product are connected and the classes of loops at a common
image form an abelian group, its components are the cokernel of the two maps of loops.  When the
loops of the base vanish, they are the pairs of components of the legs with one image.

## Main results

* `HigherCat.exists_π₀_hoPullback_equiv_quotient`: connected legs.
* `HigherCat.bijective_mapπ₀_hoPullback_map_of_connected`: maps between such products.
* `HigherCat.bijective_π₀_hoPullback_legs`: connected loops.
-/

universe u v

open CategoryTheory Simplicial

noncomputable section

namespace HigherCat

variable {A B C : SSet.{u}}

/-- A morphism between vertices equal to `c` and `c'` as a morphism between these. -/
def loopAt {p q c c' : C _⦋0⦌} (hp : p = c) (hq : q = c') (m : hoVertex p ⟶ hoVertex q) :
    hoVertex c ⟶ hoVertex c' :=
  eqToHom (congrArg hoVertex hp.symm) ≫ m ≫ eqToHom (congrArg hoVertex hq)

/-- Composites give composites. -/
theorem loopAt_comp {p q r c c' c'' : C _⦋0⦌} (hp : p = c) (hq : q = c') (hr : r = c'')
    (m : hoVertex p ⟶ hoVertex q) (n : hoVertex q ⟶ hoVertex r) :
    loopAt hp hr (m ≫ n) = loopAt hp hq m ≫ loopAt hq hr n := by
  subst hp hq hr
  simp [loopAt]

/-- The class of an edge between equal vertices. -/
theorem loopAt_edgeHom {p q c c' : C _⦋0⦌} (hp : p = c) (hq : q = c') (e : SSet.Edge p q) :
    loopAt hp hq (edgeHom e) = edgeHom (e.ofEq hp hq) := by
  subst hp hq
  simp [loopAt]
  rfl

/-- Morphisms between vertices equal to `c` are the endomorphisms of `c`. -/
theorem bijective_loopAt {p q c : C _⦋0⦌} (hp : p = c) (hq : q = c) :
    Function.Bijective (loopAt hp hq) := by
  subst hp hq
  exact ⟨fun m n h => by simpa [loopAt] using h, fun m => ⟨m, by simp [loopAt]⟩⟩

/-- The image of a morphism between vertices, between their images. -/
abbrev imageHom (f : A ⟶ C) {p q : A _⦋0⦌} (α : hoVertex p ⟶ hoVertex q) :
    hoVertex (f.app _ p) ⟶ hoVertex (f.app _ q) :=
  (hoMap f).map α

/-- Classes of paths of images are the images of classes of paths. -/
theorem pathClass_map {A' B' C' : SSet.{u}} {a : A ⟶ C} {b : B ⟶ C} {a' : A' ⟶ C'}
    {b' : B' ⟶ C'} (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C') (hα : a ≫ γ = α ≫ a')
    (hβ : b ≫ γ = β ≫ b') {x : A _⦋0⦌} {y : B _⦋0⦌} {v : (hoPullback a b) _⦋0⦌}
    (hx : (hoPullback.fst a b).app _ v = x) (hy : (hoPullback.snd a b).app _ v = y)
    (hx' : (hoPullback.fst a' b').app _ ((hoPullback.map α β γ hα hβ).app _ v) = α.app _ x)
    (hy' : (hoPullback.snd a' b').app _ ((hoPullback.map α β γ hα hβ).app _ v) = β.app _ y) :
    pathClass _ hx' hy' = loopAt (congrArg (fun f => f.app (Opposite.op ⦋0⦌) x) hα)
      (congrArg (fun f => f.app (Opposite.op ⦋0⦌) y) hβ) (imageHom γ (pathClass v hx hy)) := by
  have e : (pathEdge a' b' ((hoPullback.map α β γ hα hβ).app _ v)).edge =
      γ.app _ (pathEdge a b v).edge := by
    change SSet.yonedaEquiv (pathSpace.toHom (SSet.yonedaEquiv.symm _ ≫ hoPullback.path a' b')) =
      γ.app _ (SSet.yonedaEquiv (pathSpace.toHom (SSet.yonedaEquiv.symm v ≫ hoPullback.path a b)))
    rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hoPullback.map_path, ← Category.assoc,
      pathSpace.toHom_comp_map, SSet.yonedaEquiv_comp]
  rw [pathClass, pathClass, imageHom, hoMap_edgeHom]
  refine Eq.trans ?_ (loopAt_edgeHom _ _ _).symm
  exact congrArg edgeHom (SSet.Edge.ext e)

variable [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex C] {a : A ⟶ C} {b : B ⟶ C}
  {x : A _⦋0⦌} {y : B _⦋0⦌} (m : hoVertex (b.app _ y) ⟶ hoVertex (a.app _ x))
  {G : Type v} [AddCommGroup G] (θ : (hoVertex (a.app _ x) ⟶ hoVertex (a.app _ x)) → G)
  (hθ : Function.Bijective θ) (hadd : ∀ l n, θ (l ≫ n) = θ l + θ n)
  (SA SB : AddSubgroup G)
  (hSA : ∀ g, g ∈ SA ↔ ∃ α : hoVertex x ⟶ hoVertex x, θ (imageHom a α) = g)
  (hSB : ∀ g, g ∈ SB ↔
    ∃ (β : hoVertex y ⟶ hoVertex y) (l : hoVertex (a.app _ x) ⟶ hoVertex (a.app _ x)),
      imageHom b β ≫ m = m ≫ l ∧ θ l = g)

include hθ hadd hSA hSB in
/-- Points with the given legs are in one component exactly when their classes, closed up by a
fixed path, differ by those of the loops of the legs. -/
theorem π₀_mk_eq_iff_sub_mem_sup {v w : (hoPullback a b) _⦋0⦌}
    (hx : (hoPullback.fst a b).app _ v = x) (hy : (hoPullback.snd a b).app _ v = y)
    (hx' : (hoPullback.fst a b).app _ w = x) (hy' : (hoPullback.snd a b).app _ w = y) :
    SSet.π₀.mk v = SSet.π₀.mk w ↔
      θ (pathClass v hx hy ≫ m) - θ (pathClass w hx' hy' ≫ m) ∈ SA ⊔ SB := by
  have := isIso_of_kanComplex m
  have key : ∀ (α : hoVertex x ⟶ hoVertex x) (β : hoVertex y ⟶ hoVertex y)
      (l : hoVertex (a.app _ x) ⟶ hoVertex (a.app _ x)), imageHom b β ≫ m = m ≫ l →
      (pathClass v hx hy ≫ imageHom b β = imageHom a α ≫ pathClass w hx' hy' ↔
        θ (pathClass v hx hy ≫ m) + θ l = θ (imageHom a α) + θ (pathClass w hx' hy' ≫ m)) := by
    intro α β l hl
    rw [← hadd, ← hadd, hθ.1.eq_iff, ← cancel_mono m, Category.assoc, Category.assoc, hl,
      Category.assoc]
  rw [π₀_mk_eq_iff_pathClass hx hy hx' hy']
  constructor
  · rintro ⟨α, β, h⟩
    have hl : imageHom b β ≫ m = m ≫ (inv m ≫ imageHom b β ≫ m) :=
      (IsIso.hom_inv_id_assoc _ _).symm
    rw [show θ (pathClass v hx hy ≫ m) - θ (pathClass w hx' hy' ≫ m) =
        θ (imageHom a α) - θ (inv m ≫ imageHom b β ≫ m) by
      rw [eq_sub_of_add_eq ((key α β _ hl).1 h)]; abel]
    exact sub_mem (AddSubgroup.mem_sup_left ((hSA _).2 ⟨α, rfl⟩))
      (AddSubgroup.mem_sup_right ((hSB _).2 ⟨β, _, hl, rfl⟩))
  · intro h
    obtain ⟨sA, hsA, sB, hsB, hs⟩ := AddSubgroup.mem_sup.1 h
    obtain ⟨α, hα⟩ := (hSA _).1 hsA
    obtain ⟨β, l, hl, hβ⟩ := (hSB _).1 (neg_mem hsB)
    refine ⟨α, β, (key α β l hl).2 ?_⟩
    rw [hα, hβ, eq_add_of_sub_eq hs.symm]
    abel

include hθ hadd hSA hSB in
/-- **Connected legs: the components are a cokernel.** -/
theorem exists_π₀_hoPullback_equiv_quotient [Subsingleton (SSet.π₀ A)]
    [Subsingleton (SSet.π₀ B)] :
    ∃ E : SSet.π₀ (hoPullback a b) ≃ G ⧸ (SA ⊔ SB),
      ∀ (v : (hoPullback a b) _⦋0⦌) (hx : (hoPullback.fst a b).app _ v = x)
        (hy : (hoPullback.snd a b).app _ v = y),
        E (SSet.π₀.mk v) = QuotientAddGroup.mk (θ (pathClass v hx hy ≫ m)) := by
  have := isIso_of_kanComplex m
  choose v hvx hvy hv using fun g : G =>
    exists_pathClass_eq (a := a) (b := b) (x := x) (y := y) (Function.surjInv hθ.2 g ≫ inv m)
  have hcl : ∀ g, θ (pathClass (v g) (hvx g) (hvy g) ≫ m) = g := fun g => by
    rw [hv, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Function.surjInv_eq hθ.2]
  have hiff := fun {p q : (hoPullback a b) _⦋0⦌} => π₀_mk_eq_iff_sub_mem_sup (v := p) (w := q)
    m θ hθ hadd SA SB hSA hSB
  let Ψ : G ⧸ (SA ⊔ SB) → SSet.π₀ (hoPullback a b) :=
    Quotient.lift (fun g => SSet.π₀.mk (v g)) fun g g' h =>
      (hiff (hvx g) (hvy g) (hvx g') (hvy g')).2 (by
        rw [hcl, hcl]
        simpa [sub_eq_add_neg, add_comm] using neg_mem (QuotientAddGroup.leftRel_apply.1 h))
  have hΨ : ∀ (p : (hoPullback a b) _⦋0⦌) (hx : (hoPullback.fst a b).app _ p = x)
      (hy : (hoPullback.snd a b).app _ p = y),
      Ψ (QuotientAddGroup.mk (θ (pathClass p hx hy ≫ m))) = SSet.π₀.mk p :=
    fun p hx hy => (hiff (hvx _) (hvy _) hx hy).2 (by rw [hcl, sub_self]; exact zero_mem _)
  have hb' : Function.Bijective Ψ := by
    refine ⟨fun s t h => ?_, fun s => ?_⟩
    · induction s using QuotientAddGroup.induction_on with
      | _ g =>
        induction t using QuotientAddGroup.induction_on with
        | _ g' =>
          have h' := (hiff (hvx g) (hvy g) (hvx g') (hvy g')).1 h
          rw [hcl, hcl] at h'
          exact (QuotientAddGroup.eq_iff_sub_mem).2 h'
    · obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective s
      obtain ⟨w, hx, hy, hw⟩ := exists_legs_of_connected x y p
      exact ⟨_, (hΨ w hx hy).trans hw.symm⟩
  refine ⟨(Equiv.ofBijective Ψ hb').symm, fun p hx hy => ?_⟩
  rw [← hΨ p hx hy]
  exact (Equiv.symm_apply_eq _).2 rfl

section Map

variable {A' B' C' : SSet.{u}} [SSet.KanComplex A'] [SSet.KanComplex B'] [SSet.KanComplex C']
  {a' : A' ⟶ C'} {b' : B' ⟶ C'} (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C')
  (hα : a ≫ γ = α ≫ a') (hβ : b ≫ γ = β ≫ b') {G' : Type v} [AddCommGroup G']
  (θ' : (hoVertex (a'.app _ (α.app _ x)) ⟶ hoVertex (a'.app _ (α.app _ x))) → G')
  (hθ' : Function.Bijective θ') (hadd' : ∀ l n, θ' (l ≫ n) = θ' l + θ' n)
  (SA' SB' : AddSubgroup G')
  (hSA' : ∀ g, g ∈ SA' ↔ ∃ p : hoVertex (α.app _ x) ⟶ hoVertex (α.app _ x),
    θ' (imageHom a' p) = g)
  (hSB' : ∀ g, g ∈ SB' ↔ ∃ (q : hoVertex (β.app _ y) ⟶ hoVertex (β.app _ y))
      (l : hoVertex (a'.app _ (α.app _ x)) ⟶ hoVertex (a'.app _ (α.app _ x))),
    imageHom b' q ≫ loopAt (congrArg (fun f => f.app (Opposite.op ⦋0⦌) y) hβ)
        (congrArg (fun f => f.app (Opposite.op ⦋0⦌) x) hα) (imageHom γ m) =
      loopAt (congrArg (fun f => f.app (Opposite.op ⦋0⦌) y) hβ)
        (congrArg (fun f => f.app (Opposite.op ⦋0⦌) x) hα) (imageHom γ m) ≫ l ∧ θ' l = g)
  (φ : G →+ G')
  (hφ : ∀ l, θ' (loopAt (congrArg (fun f => f.app (Opposite.op ⦋0⦌) x) hα)
    (congrArg (fun f => f.app (Opposite.op ⦋0⦌) x) hα) (imageHom γ l)) = φ (θ l))

include hθ hadd hSA hSB hθ' hadd' hSA' hSB' hφ in
/-- **Connected legs: a map is bijective on components when it is one of cokernels.** -/
theorem bijective_mapπ₀_hoPullback_map_of_connected [Subsingleton (SSet.π₀ A)]
    [Subsingleton (SSet.π₀ B)] [Subsingleton (SSet.π₀ A')] [Subsingleton (SSet.π₀ B')]
    (hsurj : ∀ g', ∃ g, g' - φ g ∈ SA' ⊔ SB')
    (hinj : ∀ g, φ g ∈ SA' ⊔ SB' → g ∈ SA ⊔ SB) :
    Function.Bijective (SSet.mapπ₀ (hoPullback.map α β γ hα hβ)) := by
  have := isIso_of_kanComplex m
  obtain ⟨E, hE⟩ := exists_π₀_hoPullback_equiv_quotient m θ hθ hadd SA SB hSA hSB
  obtain ⟨E', hE'⟩ := exists_π₀_hoPullback_equiv_quotient _ θ' hθ' hadd' SA' SB' hSA' hSB'
  have key : ∀ (v : (hoPullback a b) _⦋0⦌) (hx : (hoPullback.fst a b).app _ v = x)
      (hy : (hoPullback.snd a b).app _ v = y),
      E' (SSet.mapπ₀ (hoPullback.map α β γ hα hβ) (SSet.π₀.mk v)) =
        QuotientAddGroup.mk (φ (θ (pathClass v hx hy ≫ m))) := by
    intro v hx hy
    have hx' : (hoPullback.fst a' b').app _ ((hoPullback.map α β γ hα hβ).app _ v) = α.app _ x :=
      (congrArg (fun f : hoPullback a b ⟶ A' => f.app (Opposite.op ⦋0⦌) v)
        (hoPullback.map_fst α β γ hα hβ)).trans (congrArg (fun t => α.app _ t) hx)
    have hy' : (hoPullback.snd a' b').app _ ((hoPullback.map α β γ hα hβ).app _ v) = β.app _ y :=
      (congrArg (fun f : hoPullback a b ⟶ B' => f.app (Opposite.op ⦋0⦌) v)
        (hoPullback.map_snd α β γ hα hβ)).trans (congrArg (fun t => β.app _ t) hy)
    rw [SSet.mapπ₀_mk, hE' _ hx' hy', pathClass_map α β γ hα hβ hx hy hx' hy']
    refine congrArg QuotientAddGroup.mk (Eq.trans (congrArg θ' ?_) (hφ _))
    exact (loopAt_comp _ _ _ _ _).symm.trans
      (congrArg (loopAt _ _) ((hoMap γ).map_comp _ _).symm)
  have hrep : ∀ s, ∃ (v : (hoPullback a b) _⦋0⦌) (hx : (hoPullback.fst a b).app _ v = x)
      (hy : (hoPullback.snd a b).app _ v = y), s = SSet.π₀.mk v ∧
      E s = QuotientAddGroup.mk (θ (pathClass v hx hy ≫ m)) := by
    intro s
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective s
    obtain ⟨v, hx, hy, hv⟩ := exists_legs_of_connected x y p
    exact ⟨v, hx, hy, hv, hv ▸ hE v hx hy⟩
  refine ⟨fun s t hst => E.injective ?_, fun t => ?_⟩
  · obtain ⟨v, hx, hy, rfl, hs⟩ := hrep s
    obtain ⟨w, hx', hy', rfl, ht⟩ := hrep t
    rw [hs, ht, QuotientAddGroup.eq_iff_sub_mem]
    refine hinj _ ?_
    rw [map_sub, ← QuotientAddGroup.eq_iff_sub_mem, ← key v hx hy, ← key w hx' hy', hst]
  · obtain ⟨g', hg'⟩ := QuotientAddGroup.mk_surjective (E' t)
    obtain ⟨g, hg⟩ := hsurj g'
    obtain ⟨v, hx, hy, hv⟩ := exists_pathClass_eq (a := a) (b := b) (x := x) (y := y)
      (Function.surjInv hθ.2 g ≫ inv m)
    refine ⟨SSet.π₀.mk v, E'.injective ?_⟩
    rw [key v hx hy, hv, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Function.surjInv_eq hθ.2, ← hg', eq_comm, QuotientAddGroup.eq_iff_sub_mem]
    exact hg

end Map

/-- **Connected loops: the components are the pairs with one image.** -/
theorem bijective_π₀_hoPullback_legs
    (h : ∀ z : Δ[0] ⟶ A, Subsingleton (SSet.π₀ (hoPullback (z ≫ a) (z ≫ a)))) :
    Function.Bijective fun s : SSet.π₀ (hoPullback a b) =>
      (⟨(SSet.mapπ₀ (hoPullback.fst a b) s, SSet.mapπ₀ (hoPullback.snd a b) s), by
          obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective s
          exact SSet.π₀.sound (pathEdge a b p)⟩ :
        {p : SSet.π₀ A × SSet.π₀ B // SSet.mapπ₀ a p.1 = SSet.mapπ₀ b p.2}) := by
  refine ⟨fun s t hst => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective s
    obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective t
    exact π₀_mk_eq_of_legs a b (congrArg (fun r => r.1.1) hst) (congrArg (fun r => r.1.2) hst) (h _)
  · rintro ⟨⟨s, t⟩, hst⟩
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective s
    obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective t
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq C hst
    obtain ⟨v, hx, hy, -⟩ := exists_pathClass_eq (a := a) (b := b) (x := p) (y := q) (edgeHom e)
    exact ⟨SSet.π₀.mk v, Subtype.ext (Prod.ext (congrArg SSet.π₀.mk hx) (congrArg SSet.π₀.mk hy))⟩

end HigherCat
