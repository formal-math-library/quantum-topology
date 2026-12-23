/-
Hubs that are attached to others.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Leaf
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Rows

/-!
# Attached hubs

A hub is attached to another one if they are joined at an edge and the place where one reads the
ends of the second one remains.  A point of a region has the unit as its object, so it does not
change the states.

## Main results

* `FurtherNotions.RTDefect.Hub.joinStep_beside`: a hub of a net is attached to another one.
* `FurtherNotions.RTDefect.Hub.nonempty_linearEquiv_beside_unit`: a point of a region is attached.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect.Hub

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] {W : Type w}
  {A : W → B} {θ : 𝟭 B ≅ 𝟭 B}

section Net

variable {V : Type*} {N N' : Multiset (Quotient (turnedSetoid θ (V × V) A))}

/-- Further hubs of a net do not matter. -/
theorem JoinStep.cons (h : JoinStep θ N N') (c : Quotient (turnedSetoid θ (V × V) A)) :
    JoinStep θ (c ::ₘ N) (c ::ₘ N') := by
  obtain ⟨F, G, x, R, hF, hG⟩ := h
  rw [Multiset.cons_swap c, Multiset.cons_swap c, Multiset.cons_swap c]
  exact .intro F G x _ hF hG

/-- The ends of the edges in a net remain the same. -/
theorem bind_cycle_eq (h : Relation.ReflTransGen (JoinStep θ) N N') :
    (N.bind fun c => (cycle c).toMultiset) = N'.bind fun c => (cycle c).toMultiset := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨F, G, x, R, hF, hG⟩ := h
    rw [ih]
    simp only [Multiset.cons_bind, ← add_assoc]
    rfl

/-- Two hubs of a net are joined at an edge, the first one at its last end. -/
theorem joinStep_beside (hθ : IsTwist θ) {F G : Hub (V × V) A} {n l l' : List (V × V)} {x : V × V}
    (hF : F.ends = n ++ [x]) (hG : G.ends = l ++ x.swap :: l') (hn : G.ends.Nodup)
    (hd : F.ends.Disjoint G.ends) (R : Multiset (Quotient (turnedSetoid θ (V × V) A))) :
    JoinStep θ (Quotient.mk _ F ::ₘ Quotient.mk _ G ::ₘ R)
      (Quotient.mk _ (beside l (x.swap :: l') F G) ::ₘ R) := by
  obtain ⟨X, _, b⟩ := F
  obtain ⟨M, _, c⟩ := G
  subst hF hG
  have h := RowHub.joinStep_attach hθ (F := ⟨X, [], n ++ [x], b⟩) (G := ⟨M, l, x.swap :: l', c⟩)
    ⟨x, by simp, rfl⟩ hd (List.disjoint_of_nodup_append hn) R
  have e : (RowHub.attach ⟨X, [], n ++ [x], b⟩ ⟨M, l, x.swap :: l', c⟩ : RowHub (V × V) A).hub =
      beside l (x.swap :: l') ⟨X, n ++ [x], b⟩ ⟨M, l ++ x.swap :: l', c⟩ :=
    congrArg (fun e => (⟨_, e, _⟩ : Hub (V × V) A)) (by simp)
  rwa [e] at h

end Net

variable {D : Type*} (k : Type*) [CommRing k] [Preadditive B] [Linear k B]
  [MonoidalPreadditive B] [MonoidalLinear k B]

/-- A point of a region, between whose ends there are no walls, is put beside a hub. -/
theorem nonempty_linearEquiv_beside_unit {σ : D → ℤˣ} {m m' : W → D → D → Prop} {G : Hub D A}
    {n l l' : List D} {act : D → ∀ i, A i ⊗ 𝟙_ B ⟶ 𝟙_ B} (hG : G.ends = l ++ l')
    (hn : n.Disjoint G.ends) (hm : ∀ i x y, m' i x y → x ∉ n ∧ y ∉ n)
    (hm' : ∀ i, ∀ x ∈ G.ends, ∀ y ∈ G.ends, (m' i x y ↔ m i x y)) :
    Nonempty (states k θ σ m' (beside l l' ⟨𝟙_ B, n, act⟩ G) ≃ₗ[k] states k θ σ m G) := by
  let H : Hub D A := beside l l' ⟨𝟙_ B, n, act⟩ G
  have h₁ (f : 𝟙_ B ⟶ G.obj) {x : D} (hx : x ∈ G.ends) (i : W) :
      strandOn (f ≫ (λ_ G.obj).symm.hom) (H.act x i) =
        strandOn f (G.act x i) ≫ (λ_ G.obj).symm.hom := by
    rw [← strandOn_conjAct, conjAct_leftUnitor]
    exact congrArg _ (if_neg fun h => hn h hx)
  have h₂ (f : 𝟙_ B ⟶ G.obj) {x y : D} (hx : x ∈ G.ends) (hy : y ∈ G.ends) (i : W) :
      endTurn θ (σ x) (A i) ≫ strandOn (f ≫ (λ_ G.obj).symm.hom) (H.act x i) =
        strandOn (f ≫ (λ_ G.obj).symm.hom) (H.act y i) ↔
      endTurn θ (σ x) (A i) ≫ strandOn f (G.act x i) = strandOn f (G.act y i) := by
    rw [h₁ f hx, h₁ f hy, ← Category.assoc]
    exact cancel_mono _
  suffices h : Nonempty (states k θ σ m G ≃ₗ[k] states k θ σ m' H) from ⟨h.some.symm⟩
  refine nonempty_linearEquiv_of_iff (k := k) (G := H) (λ_ G.obj).symm
    fun f => ⟨fun h i x y hxy hl => ?_, fun h i x y hxy hl => ?_⟩
  · have hs := hl.subset
    refine (h₂ f (hs (by simp)) (hs (by simp)) i).1 (h i x y ((hm' i x (hs (by simp)) y
      (hs (by simp))).2 hxy) (hl.trans ?_))
    rw [hG]
    exact (List.sublist_append_left l n).append_right l'
  · obtain ⟨hx, hy⟩ := hm i x y hxy
    have hl' : [x, y].Sublist G.ends := by
      have hl : [x, y].Sublist (l ++ n ++ l') := hl
      have hn : ¬ [x, y].Sublist n := fun h => hx (h.subset (by simp))
      rw [hG, pair_sublist_append]
      simpa [pair_sublist_append, hx, hy, hn, or_assoc] using hl
    have hs := hl'.subset
    exact (h₂ f (hs (by simp)) (hs (by simp)) i).2 (h i x y ((hm' i x (hs (by simp)) y
      (hs (by simp))).1 hxy) hl')

end FurtherNotions.RTDefect.Hub

end
