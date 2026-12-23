/-
Places in parts of a piece which are given by maps on open subsets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LiftedPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn

/-!
# Places in parts

Maps between pieces are open embeddings on open subsets.  Surfaces which lie in the images are the
images of surfaces in the subsets.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPartOn.exists_places`: one map.
* `FurtherProofs.PropertyP.Piece.IsPartOn.exists_places_parts`: several maps.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.Piece.IsPartOn

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {f : X → Y} {U : Set X}

/-- A surface in the image is the image of a surface. -/
private theorem exists_place (hf : IsPartOn f U) {p : Place Y} (hp : p.zeros ⊆ f '' U) :
    ∃ (r : Place X) (p' : Place Y), r.region ⊆ U ∧ r.IsImage f p' ∧ p.zeros = p'.zeros ∧
      p.IsMove p' := by
  let V : Opens X := ⟨U, hf.isOpen⟩
  have hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V := fun g x => hf.smul_mem g
  have hi : IsPart (X := X.restrict V hV) fun x : V => f x := isPartOn_iff_isPart_restrict.1 hf
  have hp' : p.zeros ⊆ range fun x : V => f x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hp hx
    exact ⟨⟨y, hy⟩, rfl⟩
  refine ⟨(p.comap hi hp').map (isEmbedding_val V hV).isPart, (p.comap hi hp').map hi, ?_,
    Place.IsImage.of_comp (g := f) (isEmbedding_val V hV).isPart (Place.isImage_map hi _),
    p.map_comap hi hp'⟩
  rintro _ ⟨x, -, rfl⟩
  exact x.2

/-- **Surfaces in the image** are the images of surfaces. -/
theorem exists_places (hf : IsPartOn f U) {l : List (Place Y)} (hl : ∀ p ∈ l, p.zeros ⊆ f '' U) :
    ∃ (l' : List (Place X)) (l₁ : List (Place Y)), (∀ p ∈ l', p.region ⊆ U) ∧
      List.Forall₂ (Place.IsImage f) l' l₁ ∧
        List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l l₁ := by
  induction l with
  | nil => exact ⟨[], [], by simp⟩
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨l', l₁, h1, h2, h3⟩ := ih hl
    obtain ⟨r, p', h4, h5, h6⟩ := hf.exists_place hp
    exact ⟨r :: l', p' :: l₁, List.forall_mem_cons.2 ⟨h4, h1⟩, .cons h5 h2, .cons h6 h3⟩

/-- **Surfaces in the images of several maps** are the images of surfaces. -/
theorem exists_places_parts {α : Type*} [Fintype α] {M : α → Piece G q} {m : ∀ a, M a → Y}
    {W : ∀ a, Set (M a)} (hm : ∀ a, IsPartOn (m a) (W a)) {l : List (Place Y)}
    (hl : ∀ p ∈ l, ∃ a, p.zeros ⊆ m a '' W a) :
    ∃ (n : ∀ a, List (Place (M a))) (k : ∀ _ : α, List (Place Y)) (l₁ : List (Place Y)),
      (∀ a, ∀ p ∈ n a, p.region ⊆ W a ∧ ∃ p' ∈ l, MapsTo (m a) p.zeros p'.zeros) ∧
      (IsSeparated l → ∀ a, IsSeparated (n a)) ∧
      (∀ a, List.Forall₂ (Place.IsImage (m a)) (n a) (k a)) ∧
      (l₁ : Multiset (Place Y)) = ∑ a, (k a : Multiset (Place Y)) ∧
        List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l l₁ := by
  classical
  induction l with
  | nil => exact ⟨fun _ => [], fun _ => [], [], by simp [IsSeparated]⟩
  | cons p l ih =>
    obtain ⟨⟨a, hp⟩, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨n, k, l₁, h1, h0, h2, h3, h4⟩ := ih hl
    obtain ⟨r, p', h5, h6, h7⟩ := (hm a).exists_place hp
    have hr : MapsTo (m a) r.zeros p.zeros := fun x hx =>
      (h7.1.trans h6.zeros_eq).superset ⟨x, hx, rfl⟩
    have h1' : ∀ b, ∀ r ∈ n b, r.region ⊆ W b ∧ ∃ p' ∈ p :: l, MapsTo (m b) r.zeros p'.zeros :=
      fun b r hr => (h1 b r hr).imp_right fun ⟨p', hp', h⟩ => ⟨p', List.mem_cons_of_mem _ hp', h⟩
    refine ⟨update n a (r :: n a), update k a (p' :: k a), p' :: l₁, fun b => ?_, fun hs b => ?_,
      fun b => ?_, ?_, .cons h7 h4⟩
    · rcases eq_or_ne b a with rfl | h
      · rw [update_self]
        exact List.forall_mem_cons.2 ⟨⟨h5, p, List.mem_cons_self, hr⟩, h1' b⟩
      · rw [update_of_ne h]
        exact h1' b
    · obtain ⟨hs, hs'⟩ := List.pairwise_cons.1 hs
      rcases eq_or_ne b a with rfl | h
      · rw [update_self]
        refine List.pairwise_cons.2 ⟨fun r' hr' => ?_, h0 hs' b⟩
        obtain ⟨-, p₁, hp₁, h8⟩ := h1 b r' hr'
        exact disjoint_left.2 fun x hx hx' => disjoint_left.1 (hs p₁ hp₁) (hr hx) (h8 hx')
      · rw [update_of_ne h]
        exact h0 hs' b
    · rcases eq_or_ne b a with rfl | h
      · rw [update_self, update_self]
        exact .cons h6 (h2 b)
      · rw [update_of_ne h, update_of_ne h]
        exact h2 b
    · have h8 : ∀ b ∈ Finset.univ.erase a,
          (update k a (p' :: k a) b : Multiset (Place Y)) = k b := fun b hb => by
        rw [update_of_ne (Finset.ne_of_mem_erase hb)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Finset.sum_congr rfl h8, update_self,
        ← Multiset.cons_coe, ← Multiset.cons_coe, h3, Multiset.cons_add,
        Finset.add_sum_erase _ (fun b => (k b : Multiset (Place Y))) (Finset.mem_univ a)]

end FurtherProofs.PropertyP.Piece.IsPartOn
