/-
Surfaces in two twisted spaces with a common part.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LiftedPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckRest

/-!
# Surfaces in a common part

The rest of a twisted space without its necks is the disjoint union of two halves, and one of them
is a part of another space, too.  Surfaces off the necks are surfaces in these halves.

## Main results

* `FurtherProofs.PropertyP.Place.exists_comap_image`: places are lifted and carried on.
* `FurtherProofs.PropertyP.TwistedHalf.IsRest.exists_places_sum`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

namespace Place

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y Z : Piece G q} {f : X → Y}

/-- The images of a place and of its lift are the same, up to the region. -/
theorem IsImage.map_comap (hf : Piece.IsPart f) {g : Y → Z} (hg : Piece.IsPart g) {p : Place Y}
    (hp : p.zeros ⊆ range f) {r : Place Z} (hr : p.IsImage g r) :
    r.zeros = ((p.comap hf hp).map (hg.comp hf)).zeros ∧
      r.IsMove ((p.comap hf hp).map (hg.comp hf)) := by
  have h0 := isImage_map (hg.comp hf) (p.comap hf hp)
  have h1 : r.zeros = ((p.comap hf hp).map (hg.comp hf)).zeros := by
    rw [h0.zeros_eq, hr.zeros_eq, image_comp]
    exact congrArg (g '' ·) (image_preimage_eq_of_subset hp).symm
  have h2 : ((p.comap hf hp).map (hg.comp hf)).region ⊆ r.region := by
    rw [h0.region_eq, hr.region_eq, image_comp]
    exact image_mono (image_preimage_subset _ _)
  refine ⟨h1, isMove_of_eqOn ((p.comap hf hp).map (hg.comp hf)).isOpen_region
    (fun g x => ((p.comap hf hp).map (hg.comp hf)).smul_mem g) (subset_inter h2 subset_rfl)
    (union_subset (h1 ▸ fun x hx => hx.1) fun x hx => hx.1) ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := h0.region_eq.subset hx
  exact (hr.apply_eq _ hy).trans (h0.apply_eq y hy).symm

/-- **Lists of places are lifted** to a part of the piece, and then carried to another piece. -/
theorem exists_comap_image (hf : Piece.IsPart f) {l : List (Place Y)}
    (h : ∀ p ∈ l, p.zeros ⊆ range f) :
    ∃ l' : List (Place X), ∀ ⦃Z : Piece G q⦄ ⦃g : Y → Z⦄ (hg : Piece.IsPart g)
      ⦃l₁ : List (Place Z)⦄, List.Forall₂ (IsImage g) l l₁ →
        List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l₁
          (l'.map (map (hg.comp hf))) := by
  induction l with
  | nil => exact ⟨[], fun Z g hg l₁ hl => List.forall₂_nil_left_iff.1 hl ▸ .nil⟩
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.forall_mem_cons.1 h
    obtain ⟨l', h1⟩ := ih hl
    refine ⟨p.comap hf hp :: l', fun Z g hg l₁ hl₁ => ?_⟩
    obtain ⟨r, l₂, hr, hl₂, rfl⟩ := List.forall₂_cons_left_iff.1 hl₁
    exact .cons (hr.map_comap hf hg hp) (h1 hg hl₂)

end Place

variable {N Q E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace Q] [ChartedSpace H' Q] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) Q]
  {f₁ : Fin 3 → (y : Q) → TangentSpace J y} {A : Q → Matrix (Fin 4) (Fin 4) ℝ} {c : Q → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {X : TwistedSpace}

variable {α : Type} [Fintype α] {K : α → Type} [∀ a, TopologicalSpace (K a)]
  [∀ a, ChartedSpace H' (K a)] [∀ a, MulAction (Fin 2 → ℤˣ) (K a)]
  {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y} {B' : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ}
  {b' : ∀ a, K a → ℍ[ℝ]} {L : TwistedHalf f B b} {M : ∀ a, TwistedHalf (e a) (B' a) (b' a)}
  {φ : ∀ a, K a → N} {m : ∀ a, (M a).toPiece → L.toPiece}

/-- **Surfaces off the necks lie in the parts of the rest.** -/
theorem TwistedHalf.IsRest.exists_places_sum (hM : L.IsSum M φ m) {φ₁ : ℤˣ → Q → N}
    {Ψ : ℝ × Q → X.toPiece} {p : L.toPiece → X.toPiece} {ε : ℤˣ}
    (hL : L.IsRest f₁ A c φ₁ X Ψ p ε) {Y : TwistedSpace} {V : Opens X.toPiece}
    {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V} {ι : X.toPiece.restrict V hV → Y.toPiece}
    (hι : Piece.IsPart ι) {o : α} {p' : (M o).toPiece → Y.toPiece}
    (ho : ∀ x, (M o).neckTime x < 1 / 2 → ∃ hx : p (m o x) ∈ V, p' x = ι ⟨_, hx⟩)
    (ha : ∀ a ≠ o, ∀ x, (M a).neckTime x < 1 / 2 → p (m a x) ∉ V) (hs : ∀ a ≠ o, ∀ b ≠ o, a = b)
    {l₀ l₁ : List (Place X.toPiece)} {l : List (Place (X.toPiece.restrict V hV))}
    {l₂ : List (Place Y.toPiece)} (hl₀ : ∀ q ∈ l₀, Disjoint q.zeros V)
    (hΨ : ∀ q ∈ l₀ ++ l₁, Disjoint q.zeros (range Ψ))
    (hl₁ : List.Forall₂ (Place.IsImage (X := X.toPiece.restrict V hV) (Subtype.val : V → X.toPiece))
      l l₁) (hl₂ : List.Forall₂ (Place.IsImage ι) l l₂) :
    ∃ (n : ∀ a, List (Place (M a).toPiece)) (k : ∀ _ : α, List (Place X.toPiece))
      (k' : List (Place Y.toPiece)), (∀ a, ∀ q ∈ n a, q.region ⊆ {x | (M a).neckTime x < 1 / 2}) ∧
      (∀ a, List.Forall₂ (Place.IsImage fun x => p (m a x)) (n a) (k a)) ∧
      List.Forall₂ (Place.IsImage p') (n o) k' ∧
      List.Forall₂ (fun q q' => q.zeros = q'.zeros ∧ q.IsMove q') l₂ k' ∧
      ((∃ q ∈ l₀, q.zeros = ∅) ∨ ∃ k₀ : List (Place X.toPiece),
        (k₀ : Multiset (Place X.toPiece)) = ∑ a, (k a : Multiset (Place X.toPiece)) ∧
        List.Forall₂ (fun q q' => q.zeros = q'.zeros ∧ q.IsMove q') (l₀ ++ l₁) k₀) := by
  classical
  let U (a : α) : Opens (M a).toPiece := ⟨{x | (M a).neckTime x < 1 / 2},
    isOpen_lt (M a).isNeckTimeFunction.contMDiff.continuous continuous_const⟩
  have hU (a) : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U a, g • x ∈ U a := fun g x hx =>
    ((M a).isNeckTimeFunction.smul g x).trans_lt hx
  have hu (a) := (Piece.isEmbedding_val (U a) (hU a)).isPart
  have hp (a) : Piece.IsPart (X := (M a).toPiece.restrict (U a) (hU a)) (Y := X.toPiece)
      fun x : U a => p (m a x) :=
    Piece.isPartOn_iff_isPart_restrict.1 (hL.isPartOn.comp ((Piece.isPartOn_univ.2
      (hM.isEmbedding a).isPart).mono (U a).isOpen (hU a) (subset_univ _)) fun x hx =>
        (hM.neckTime_eq a x).trans_lt hx)
  have hV' := (hp o).isPart_codRestrict V hV fun x => (ho x.1 x.2).1
  have hIm : ∀ {a} {Z : Piece (Fin 2 → ℤˣ) pairTwist} {g : (M a).toPiece → Z}
      {g' : (M a).toPiece.restrict (U a) (hU a) → Z} (hg' : Piece.IsPart g')
      (_ : ∀ x : U a, g x = g' x) (c : List (Place ((M a).toPiece.restrict (U a) (hU a)))),
      (∀ q ∈ c.map (Place.map (hu a)), q.region ⊆ {x | (M a).neckTime x < 1 / 2}) ∧
        List.Forall₂ (Place.IsImage g) (c.map (Place.map (hu a))) (c.map (Place.map hg')) :=
    fun {a Z g g'} hg' h c => by
    refine ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hq
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.2 fun q _ => Place.IsImage.of_comp (g := g) (hu a) ?_
      rw [show g ∘ _ = g' from funext h]
      exact Place.isImage_map hg' q
  have hx : ∀ x ∉ range Ψ, ∃ (a : α) (z : U a), p (m a z) = x := fun x hx => by
    obtain ⟨R, τ, j, X', i, k, F, -, -, -, h4, -, -⟩ := hL
    obtain ⟨z, hz, rfl⟩ := h4 hx
    obtain ⟨⟨a, z⟩, rfl⟩ := hM.bijective.2 z
    exact ⟨a, ⟨z, (hM.neckTime_eq a z).symm.trans_lt hz⟩, rfl⟩
  -- the surfaces in the common part
  obtain ⟨c, hc⟩ := Place.exists_comap_image hV' (l := l) fun r hr x hxr => by
    obtain ⟨a, z, hz⟩ := hx x.1 ((Place.forall_zeros_iff hl₁ (P := (· ∉ range Ψ))).1
      (fun q hq y hy => disjoint_left.1 (hΨ q (List.mem_append_right _ hq)) hy) r hr x hxr)
    obtain rfl : a = o := by
      by_contra h
      exact ha a h z.1 z.2 (hz ▸ x.2)
    exact ⟨z, Subtype.ext hz⟩
  -- the other surfaces
  have hn : ∀ a, ∃ c : List (Place ((M a).toPiece.restrict (U a) (hU a))), a ≠ o →
      List.Forall₂ (fun q q' => q.zeros = q'.zeros ∧ q.IsMove q') l₀ (c.map (Place.map (hp a))) :=
    fun a => by
    by_cases h : a = o
    · exact ⟨[], fun h' => (h' h).elim⟩
    · obtain ⟨c, hc, -⟩ := Place.exists_comap (hp a) (l := l₀) fun q hq x hxq => by
        obtain ⟨a', z, hz⟩ := hx x (disjoint_left.1 (hΨ q (List.mem_append_left _ hq)) hxq)
        obtain rfl : a' = a := hs _ (by
          rintro rfl
          exact disjoint_left.1 (hl₀ q hq) hxq (hz ▸ (ho z.1 z.2).1)) _ h
        exact ⟨z, hz⟩
      exact ⟨c, fun _ => hc⟩
  choose c₀ hc₀ using hn
  have hιV := (Piece.isEmbedding_val V hV).isPart
  obtain ⟨h1, h2⟩ := hIm (g := fun x => p (m o x)) (hιV.comp hV') (fun x => rfl) c
  have h3 := (hIm (g := p') (hι.comp hV') (fun x => (ho x.1 x.2).2) c).2
  refine ⟨update (fun a => (c₀ a).map (Place.map (hu a))) o (c.map (Place.map (hu o))),
    update (fun a => (c₀ a).map (Place.map (hp a))) o (c.map (Place.map (hιV.comp hV'))),
    c.map (Place.map (hι.comp hV')), fun a => ?_, fun a => ?_, ?_, hc hι hl₂, ?_⟩
  · rcases eq_or_ne a o with rfl | h
    · rwa [update_self]
    · rw [update_of_ne h]
      exact (hIm (g := fun x => p (m a x)) (hp a) (fun x => rfl) (c₀ a)).1
  · rcases eq_or_ne a o with rfl | h
    · rwa [update_self, update_self]
    · rw [update_of_ne h, update_of_ne h]
      exact (hIm (hp a) (fun x => rfl) (c₀ a)).2
  · rwa [update_self]
  · by_cases hw : ∃ w, w ≠ o
    · obtain ⟨w, hw⟩ := hw
      refine .inr ⟨_ ++ _, ?_, List.rel_append (hc₀ w hw) (hc hιV hl₁)⟩
      rw [← Multiset.coe_add, Fintype.sum_eq_add w o hw fun a h =>
        (h.1 (hs a h.2 w hw)).elim, update_self, update_of_ne hw]
    · push Not at hw
      rcases l₀ with _ | ⟨q, l₀⟩
      · refine .inr ⟨_, ?_, hc hιV hl₁⟩
        rw [Fintype.sum_eq_single o fun a h => (h (hw a)).elim, update_self]
      · refine .inl ⟨q, List.mem_cons_self, eq_empty_of_forall_notMem fun x hxq => ?_⟩
        obtain ⟨a, z, hz⟩ := hx x (disjoint_left.1 (hΨ q List.mem_cons_self) hxq)
        obtain rfl := hw a
        exact disjoint_left.1 (hl₀ q List.mem_cons_self) hxq (hz ▸ (ho z.1 z.2).1)

end FurtherProofs.PropertyP
