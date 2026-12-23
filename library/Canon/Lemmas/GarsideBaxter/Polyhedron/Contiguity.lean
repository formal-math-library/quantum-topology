import Canon.Lemmas.GarsideBaxter.Polyhedron.Collapse
import Mathlib.Order.Preorder.Chain

/-!
# Contiguous maps

A map of vertices pushes weights forward.  Two such maps are *contiguous* when their images of
each face are in one face; they are then homotopic, and so are monotone maps `f ≤ g` of ordered
sets, through maps that change the values from the top down.

* `GarsideBaxter.Polyhedron.pushforward`: the map of weights.
* `GarsideBaxter.Polyhedron.IsContiguous`: contiguity.
* `GarsideBaxter.Polyhedron.exists_homotopic_of_contiguous`: contiguous maps are homotopic.
* `GarsideBaxter.Polyhedron.contiguous_of_monotone`: monotone maps.
* `GarsideBaxter.Polyhedron.isFinitelyNull_of_contiguous`: the criterion for nullity.
-/

open Set Topology

namespace GarsideBaxter.Polyhedron

variable {V W : Type*} [DecidableEq W] {L : PreAbstractSimplicialComplex V}
  {K : PreAbstractSimplicialComplex W} {f g : V → W}

/-- The weights on `W` that the weights on the vertices in `s` have along `f`. -/
def pushforward (s : Finset V) (f : V → W) : C(V → ℝ, W → ℝ) :=
  ⟨fun z w => ∑ v ∈ s with f v = w, z v, by fun_prop⟩

/-- The simplex on a subset of `s` goes to the simplex on its image. -/
theorem pushforward_mem_simplex {s σ : Finset V} (hσ : σ ⊆ s) {z : V → ℝ} (hz : z ∈ simplex σ) :
    pushforward s f z ∈ simplex (σ.image f) := by
  classical
  have h : ∀ w, pushforward s f z w = ∑ v ∈ σ with f v = w, z v := fun w =>
    (Finset.sum_subset (Finset.filter_subset_filter _ hσ) fun v hv hv' =>
      hz.2.1 v fun h => hv' (Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 hv).2⟩)).symm
  refine ⟨fun w => Finset.sum_nonneg fun v _ => hz.1 v, fun w hw => ?_, ?_⟩
  · rw [h]
    refine Finset.sum_eq_zero fun v hv => absurd (Finset.mem_image.2 ?_) hw
    exact ⟨v, Finset.mem_filter.1 hv⟩
  · simp only [h]
    rw [Finset.sum_fiberwise_of_maps_to fun v hv => Finset.mem_image_of_mem f hv]
    exact hz.2.2

/-- Along a map that fixes the vertices in `s` the weights on `s` stay. -/
theorem pushforward_eq_self [DecidableEq V] {s σ : Finset V} {f : V → V} (hσ : σ ⊆ s)
    (hf : ∀ v ∈ s, f v = v) {z : V → ℝ} (hz : z ∈ simplex σ) : pushforward s f z = z := by
  funext w
  change ∑ v ∈ s with f v = w, z v = z w
  rw [Finset.sum_filter, Finset.sum_congr rfl fun v hv => by rw [hf v hv], Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hz.2.1 w fun h' => h (hσ h')).symm

/-- The map of polyhedra of a map of vertices that sends faces to faces. -/
def pushMap (s : Finset V) (hs : ∀ σ ∈ L.faces, σ ⊆ s) (f : V → W)
    (hf : ∀ σ ∈ L.faces, σ.image f ∈ K.faces) : C(carrier L, carrier K) :=
  ⟨fun z => ⟨pushforward s f z, by
    obtain ⟨σ, hσ, hz⟩ := mem_carrier.1 z.2
    exact mem_carrier.2 ⟨_, hf σ hσ, pushforward_mem_simplex (hs σ hσ) hz⟩⟩, by fun_prop⟩

variable (K L) in
/-- `f` and `g` send each face of `L` into one face of `K`. -/
def IsContiguous (f g : V → W) : Prop :=
  ∀ σ ∈ L.faces, σ.image f ∪ σ.image g ∈ K.faces

/-- Contiguity is symmetric. -/
theorem IsContiguous.symm (h : IsContiguous L K f g) : IsContiguous L K g f := fun σ hσ => by
  rw [Finset.union_comm]
  exact h σ hσ

/-- **Contiguity.**  Maps joined by a sequence of contiguous ones are homotopic in a finite
subcomplex. -/
theorem exists_homotopic_of_contiguous {L' : PreAbstractSimplicialComplex W}
    (hL : L.faces.Finite) (s : Finset V) (hs : ∀ σ ∈ L.faces, σ ⊆ s)
    (hL' : L'.faces.Finite) (hL'K : L' ≤ K) (hf : ∀ σ ∈ L.faces, σ.image f ∈ L'.faces)
    (h : Relation.ReflTransGen (IsContiguous L K) f g) :
    ∃ (L₁ : PreAbstractSimplicialComplex W) (hle : L' ≤ L₁)
      (hg : ∀ σ ∈ L.faces, σ.image g ∈ L₁.faces), L₁.faces.Finite ∧ L₁ ≤ K ∧
        (pushMap s hs f fun σ hσ => hle (hf σ hσ)).Homotopic (pushMap s hs g hg) := by
  induction h with
  | refl => exact ⟨L', le_rfl, hf, hL', hL'K, .refl _⟩
  | @tail b c _ hbc ih =>
    obtain ⟨L₁, hle, hb, hL₁, hL₁K, hfb⟩ := ih
    let S : Set (Finset W) := (fun σ : Finset V => σ.image b ∪ σ.image c) '' L.faces
    have hS : generated S ≤ K := generated_le (by rintro _ ⟨σ, hσ, rfl⟩; exact hbc σ hσ)
    have hc : ∀ σ ∈ L.faces, σ.image c ∈ (L₁ ⊔ generated S).faces := fun σ hσ =>
      .inr ⟨(L.isRelLowerSet_faces hσ).1.image c, _, ⟨σ, hσ, rfl⟩, Finset.subset_union_right⟩
    refine ⟨L₁ ⊔ generated S, hle.trans le_sup_left, hc,
      finite_sup hL₁ (finite_generated (hL.image _)), sup_le hL₁K hS, ?_⟩
    refine ((ContinuousMap.Homotopic.refl (inclusion le_sup_left)).comp hfb).trans ?_
    refine homotopic_of_face _ _ fun z => ?_
    obtain ⟨σ, hσ, hz⟩ := mem_carrier.1 z.2
    exact ⟨σ.image b ∪ σ.image c, .inr (mem_generated ⟨σ, hσ, rfl⟩
      ((L.isRelLowerSet_faces hσ).1.image b).inl),
      simplex_mono Finset.subset_union_left (pushforward_mem_simplex (hs σ hσ) hz),
      simplex_mono Finset.subset_union_right (pushforward_mem_simplex (hs σ hσ) hz)⟩

/-- **Monotone maps.**  Monotone maps `f ≤ g` on the vertices of a complex of chains are joined
by contiguous ones, if the chains among the values of both on a face are faces. -/
theorem contiguous_of_monotone [PartialOrder V] [Preorder W] (s : Finset V)
    (hs : ∀ σ ∈ L.faces, σ ⊆ s)
    (hchain : ∀ σ ∈ L.faces, IsChain (· ≤ ·) (σ : Set V)) (hf : MonotoneOn f s)
    (hg : MonotoneOn g s) (hfg : ∀ v ∈ s, f v ≤ g v)
    (hK : ∀ σ ∈ L.faces, ∀ ρ : Finset W, ρ.Nonempty → ρ ⊆ σ.image f ∪ σ.image g →
      IsChain (· ≤ ·) (ρ : Set W) → ρ ∈ K.faces) :
    Relation.ReflTransGen (IsContiguous L K) f g := by
  classical
  let rank : V → ℕ := fun x => (s.filter (· < x)).card
  have hrank : ∀ x ∈ s, ∀ y, x < y → rank x < rank y := fun x hx y hxy =>
    Finset.card_lt_card (Finset.ssubset_iff_of_subset
      (fun z hz => by simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hxy⟩) |>.2
        ⟨x, Finset.mem_filter.2 ⟨hx, hxy⟩, fun h => lt_irrefl x (Finset.mem_filter.1 h).2⟩)
  have htop : ∀ x ∈ s, rank x < s.card := fun x hx => Finset.card_lt_card
    (Finset.filter_ssubset.2 ⟨x, hx, lt_irrefl x⟩)
  -- the `g`-values on the top `k` ranks, the `f`-values below
  let F : ℕ → V → W := fun k x =>
    if x ∈ s then if s.card ≤ rank x + k then g x else f x
    else if k = 0 then f x else g x
  have hF0 : F 0 = f := funext fun x => by
    by_cases hx : x ∈ s <;> simp [F, hx]
    intro h
    exact absurd (htop x hx) (by omega)
  have hFN : F (s.card + 1) = g := funext fun x => by
    by_cases hx : x ∈ s <;> simp [F, hx]
    intro h
    omega
  have hle : ∀ a b, a ≤ b + 1 → ∀ x ∈ s, ∀ y ∈ s, x < y → F a x ≤ F b y := by
    intro a b hab x hx y hy hxy
    have := hrank x hx y hxy
    simp only [F, hx, hy, if_true]
    split_ifs with h1 h2 h2
    · exact hg hx hy hxy.le
    · omega
    · exact (hfg x hx).trans (hg hx hy hxy.le)
    · exact hf hx hy hxy.le
  have hval : ∀ a, ∀ x ∈ s, F a x = f x ∨ F a x = g x := fun a x hx => by
    simp only [F, hx, if_true]
    exact (ite_eq_or_eq _ _ _).symm
  have hstep : ∀ k, IsContiguous L K (F k) (F (k + 1)) := fun k σ hσ => by
    have hmem : ∀ w ∈ σ.image (F k) ∪ σ.image (F (k + 1)),
        ∃ x ∈ σ, ∃ a, (a = k ∨ a = k + 1) ∧ F a x = w := fun w hw => by
      rcases Finset.mem_union.1 hw with hw | hw <;> obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
      exacts [⟨x, hx, k, .inl rfl, rfl⟩, ⟨x, hx, k + 1, .inr rfl, rfl⟩]
    refine hK σ hσ _ ((L.isRelLowerSet_faces hσ).1.image _).inl (fun w hw => ?_) ?_
    · obtain ⟨x, hx, a, -, rfl⟩ := hmem w hw
      rcases hval a x (hs σ hσ hx) with h | h <;> rw [h]
      exacts [Finset.mem_union_left _ (Finset.mem_image_of_mem f hx),
        Finset.mem_union_right _ (Finset.mem_image_of_mem g hx)]
    · intro w hw w' hw' hne
      obtain ⟨x, hx, a, ha, rfl⟩ := hmem w hw
      obtain ⟨y, hy, b, hb, rfl⟩ := hmem w' hw'
      rcases eq_or_ne x y with rfl | hxy
      · have := hfg x (hs σ hσ hx)
        rcases hval a x (hs σ hσ hx) with h | h <;> rcases hval b x (hs σ hσ hx) with h' | h' <;>
          simp only [h, h'] at hne ⊢
        exacts [absurd rfl hne, .inl this, .inr this, absurd rfl hne]
      rcases hchain σ hσ hx hy hxy with h | h
      · exact .inl (hle a b (by omega) x (hs σ hσ hx) y (hs σ hσ hy) (h.lt_of_ne hxy))
      · exact .inr (hle b a (by omega) y (hs σ hσ hy) x (hs σ hσ hx) (h.lt_of_ne hxy.symm))
  have : ∀ k, Relation.ReflTransGen (IsContiguous L K) (F 0) (F k) := fun k => by
    induction k with
    | zero => exact .refl
    | succ k ih => exact ih.tail (hstep k)
  simpa [hF0, hFN] using this (s.card + 1)

end GarsideBaxter.Polyhedron

namespace GarsideBaxter.Polyhedron

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- **Criterion.**  A complex is finitely null when on each finite subcomplex the identity is
joined by contiguous maps to one into a finitely null subcomplex. -/
theorem isFinitelyNull_of_contiguous (hne : K.faces.Nonempty)
    (h : ∀ L : PreAbstractSimplicialComplex V, L.faces.Finite → L ≤ K →
      ∃ (K' : PreAbstractSimplicialComplex V) (g : V → V), IsFinitelyNull K' ∧ K' ≤ K ∧
        (∀ σ ∈ L.faces, σ.image g ∈ K'.faces) ∧
          Relation.ReflTransGen (IsContiguous L K) id g) :
    IsFinitelyNull K := by
  refine isFinitelyNull_of_deformation hne fun L hLf hLK => ?_
  obtain ⟨K', g, hK', hK'K, hg, hchain⟩ := h L hLf hLK
  let s := hLf.toFinset.biUnion id
  have hs : ∀ σ ∈ L.faces, σ ⊆ s := fun σ hσ =>
    Finset.subset_biUnion_of_mem id (hLf.mem_toFinset.2 hσ)
  obtain ⟨L₁, hle, hg₁, hL₁f, hL₁K, hhom⟩ := exists_homotopic_of_contiguous hLf s hs hLf hLK
    (f := id) (fun σ hσ => by rwa [Finset.image_id]) hchain
  have hmap : L.map g ≤ L₁ := by rintro _ ⟨σ, hσ, rfl⟩; exact hg₁ σ hσ
  refine ⟨K', L.map g, L₁, hle, hmap, pushMap s hs g fun σ hσ => ⟨σ, hσ, rfl⟩, hK', hK'K,
    hLf.image _, by rintro _ ⟨σ, hσ, rfl⟩; exact hg σ hσ, hL₁f, hL₁K, ?_⟩
  refine hhom.symm.trans ?_
  have hid : ∀ h, pushMap (K := L₁) s hs id h = inclusion hle := fun h => by
    ext z : 2
    obtain ⟨σ, hσ, hz⟩ := mem_carrier.1 z.2
    exact pushforward_eq_self (hs σ hσ) (fun _ _ => rfl) hz
  rw [hid]

end GarsideBaxter.Polyhedron
