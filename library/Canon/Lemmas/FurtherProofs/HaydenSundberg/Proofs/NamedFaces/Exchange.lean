/-
Exchanging tetrahedra of a 4-simplex in a glued space.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TableKernel
import Mathlib.Topology.Order.Lattice

/-!
# Tetrahedra whose faces have names

Tetrahedra stand in slots, their faces have names, and faces with one name are glued; some corners
are ideal.  When some of the five tetrahedra in the boundary of a 4-simplex are there and are
exchanged for the others, the glued space stays the same: the points are pushed across the
4-simplex, along the lines that join the barycentres of opposite faces.

## Main definitions

* `FurtherProofs.HaydenSundberg.NamedTetra.space`

## Main results

* `FurtherProofs.HaydenSundberg.NamedTetra.IsPart.nonempty_homeomorph`
-/

noncomputable section

open Set Topology

namespace FurtherProofs.HaydenSundberg

open Canon.GluedTetrahedra (corner)

/-- A tetrahedron whose faces have names. -/
structure NamedTetra where
  /-- The name of the face opposite a corner. -/
  name : Fin 4 → ℕ
  /-- The corners of that face in order, and then the opposite corner. -/
  order : Fin 4 → Equiv.Perm (Fin 4)
  /-- The ideal corners. -/
  ideal : Fin 4 → Bool

namespace NamedTetra

/-- Tetrahedra in slots, some of which may be free. -/
abbrev Slots : Type := ℕ → Option NamedTetra

/-- Points of faces with one name and the same weights in order are glued. -/
def Glue (f : Slots) (q q' : ℕ × stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ X ∈ f q.1, ∃ X' ∈ f q'.1, ∃ a a', X.name a = X'.name a' ∧ q.2.1 (X.order a 3) = 0 ∧
    ∀ t, q.2.1 (X.order a t) = q'.2.1 (X'.order a' t)

/-- The class of a point of a tetrahedron. -/
def cls (f : Slots) (i : ℕ) (w : stdSimplex ℝ (Fin 4)) : Quot (Glue f) := Quot.mk _ (i, w)

/-- The classes of the points of the tetrahedra that are no ideal corners. -/
def space (f : Slots) : Set (Quot (Glue f)) :=
  {x | (∃ i w, (f i).isSome ∧ x = cls f i w) ∧
    ¬∃ i, ∃ X ∈ f i, ∃ a, X.ideal a ∧ x = cls f i (corner a)}

/-! ### The boundary of the 4-simplex -/

/-- The weights on five vertices of a point of a tetrahedron. -/
def spread (l : Fin 4 → Fin 5) (w : stdSimplex ℝ (Fin 4)) (u : Fin 5) : ℝ :=
  ∑ b, if l b = u then w.1 b else 0

theorem spread_apply {l : Fin 4 → Fin 5} (hl : Function.Injective l) (w : stdSimplex ℝ (Fin 4))
    (b : Fin 4) : spread l w (l b) = w.1 b := by
  rw [spread, Finset.sum_eq_single b (fun c _ hc => if_neg fun e => hc (hl e))
    fun hb => absurd (Finset.mem_univ b) hb, if_pos rfl]

theorem spread_of_forall_ne {l : Fin 4 → Fin 5} {u : Fin 5} (hu : ∀ b, l b ≠ u)
    (w : stdSimplex ℝ (Fin 4)) : spread l w u = 0 :=
  Finset.sum_eq_zero fun b _ => if_neg (hu b)

theorem continuous_spread (l : Fin 4 → Fin 5) : Continuous (spread l) :=
  continuous_pi fun u => continuous_finsetSum _ fun b _ => by
    split_ifs
    exacts [(continuous_apply b).comp continuous_subtype_val, continuous_const]

theorem spread_nonneg (l : Fin 4 → Fin 5) (w : stdSimplex ℝ (Fin 4)) (u : Fin 5) :
    0 ≤ spread l w u :=
  Finset.sum_nonneg fun b _ => by
    split_ifs
    exacts [w.2.1 b, le_rfl]

theorem sum_spread (l : Fin 4 → Fin 5) (w : stdSimplex ℝ (Fin 4)) : ∑ u, spread l w u = 1 := by
  simp only [spread]
  rw [Finset.sum_comm]
  simpa using w.2.2

/-- Vertices of a tetrahedron are all but one. -/
theorem exists_of_ne {l : Fin 4 → Fin 5} (hl : Function.Injective l) {v : Fin 5}
    (hv : ∀ b, l b ≠ v) {u : Fin 5} (hu : u ≠ v) : ∃ b, l b = u := by
  by_contra h
  push Not at h
  have h1 : (Finset.univ.image l).card = 4 := by
    rw [Finset.card_image_of_injective _ hl]
    rfl
  have h2 : Finset.univ.image l ⊆ (Finset.univ.erase v).erase u := fun x hx => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx
    simp [h b, hv b]
  have h3 := Finset.card_le_card h2
  rw [Finset.card_erase_of_mem (by simpa using hu), Finset.card_erase_of_mem (Finset.mem_univ v),
    h1] at h3
  simp at h3

/-- A point of the boundary of the 4-simplex with no weight at `v` lies in the tetrahedron
opposite `v`. -/
theorem exists_spread_eq {l : Fin 4 → Fin 5} (hl : Function.Injective l) {v : Fin 5}
    (hv : ∀ b, l b ≠ v) {x : Fin 5 → ℝ} (h0 : ∀ u, 0 ≤ x u) (h1 : ∑ u, x u = 1) (hx : x v = 0) :
    ∃ w, spread l w = x := by
  have hs : ∑ b, x (l b) = 1 := by
    rw [← h1, ← Finset.sum_image (f := x) fun a _ b _ e => hl e]
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
    by_cases e : u = v
    · rw [e, hx]
    · obtain ⟨b, rfl⟩ := exists_of_ne hl hv e
      exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ b)) hu
  refine ⟨⟨fun b => x (l b), fun b => h0 _, hs⟩, funext fun u => ?_⟩
  by_cases e : u = v
  · rw [e, spread_of_forall_ne hv, hx]
  · obtain ⟨b, rfl⟩ := exists_of_ne hl hv e
    exact spread_apply hl _ b

/-- The point pushed along the line that joins the barycentres of the opposite faces `S` and `S'`,
until a weight at `S` vanishes. -/
def push {S : Finset (Fin 5)} (hS : S.Nonempty) (S' : Finset (Fin 5)) (x : Fin 5 → ℝ)
    (u : Fin 5) : ℝ :=
  if u ∈ S then x u - S.inf' hS x else x u + (S.card : ℝ) / (S'.card : ℝ) * S.inf' hS x

section push

variable {S : Finset (Fin 5)} (hS : S.Nonempty) (S' : Finset (Fin 5))

theorem continuous_push : Continuous (push hS S') := by
  have h : Continuous fun x : Fin 5 → ℝ => S.inf' hS x :=
    Continuous.finset_inf'_apply hS fun u _ => continuous_apply u
  refine continuous_pi fun u => ?_
  unfold push
  split_ifs
  exacts [(continuous_apply u).sub h, (continuous_apply u).add (continuous_const.mul h)]

theorem push_nonneg {x : Fin 5 → ℝ} (hx : ∀ u, 0 ≤ x u) (u : Fin 5) : 0 ≤ push hS S' x u := by
  unfold push
  split_ifs with h
  · exact sub_nonneg.2 (Finset.inf'_le _ h)
  · have : 0 ≤ S.inf' hS x := (Finset.le_inf'_iff hS x).2 fun v _ => hx v
    have := hx u
    positivity

theorem exists_push_eq_zero (x : Fin 5 → ℝ) : ∃ u ∈ S, push hS S' x u = 0 := by
  obtain ⟨u, hu, e⟩ := Finset.exists_mem_eq_inf' hS x
  exact ⟨u, hu, by rw [push, if_pos hu, e, sub_self]⟩

theorem push_eq_self {x : Fin 5 → ℝ} (hx : ∀ u, 0 ≤ x u) {v : Fin 5} (hv : v ∈ S)
    (h0 : x v = 0) : push hS S' x = x := by
  have hm : S.inf' hS x = 0 := le_antisymm (h0 ▸ Finset.inf'_le _ hv)
    ((Finset.le_inf'_iff hS _).2 fun u _ => hx u)
  funext u
  rw [push, hm]
  split_ifs <;> ring

variable {S'} (hc : ∀ u, u ∈ S' ↔ u ∉ S) (hS' : S'.Nonempty)
include hc hS'

theorem sum_push (x : Fin 5 → ℝ) : ∑ u, push hS S' x u = ∑ u, x u := by
  obtain rfl : S' = Sᶜ := Finset.ext fun u => by rw [hc, Finset.mem_compl]
  have hc : (Sᶜ.card : ℝ) ≠ 0 := by exact_mod_cast hS'.card_pos.ne'
  have e : ∀ u ∈ S, push hS Sᶜ x u = x u - S.inf' hS x := fun u hu => if_pos hu
  have e' : ∀ u ∈ Sᶜ, push hS Sᶜ x u = x u + (S.card : ℝ) / (Sᶜ.card : ℝ) * S.inf' hS x :=
    fun u hu => if_neg (Finset.mem_compl.1 hu)
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S x, Finset.sum_congr rfl e,
    Finset.sum_congr rfl e', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

/-- Points opposite the other vertices come back. -/
theorem push_push {x : Fin 5 → ℝ} (hx : ∀ u, 0 ≤ x u) {v : Fin 5} (hv : v ∈ S') (h0 : x v = 0) :
    push hS' S (push hS S' x) = x := by
  have hc' : (S'.card : ℝ) ≠ 0 := by exact_mod_cast hS'.card_pos.ne'
  have hd : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hm : S'.inf' hS' (push hS S' x) = (S.card : ℝ) / (S'.card : ℝ) * S.inf' hS x := by
    refine le_antisymm ((Finset.inf'_le _ hv).trans (le_of_eq ?_))
      ((Finset.le_inf'_iff hS' _).2 fun u hu => ?_)
    · rw [push, if_neg ((hc v).1 hv), h0, zero_add]
    · rw [push, if_neg ((hc u).1 hu)]
      linarith [hx u]
  funext u
  rw [push, hm]
  by_cases hu : u ∈ S
  · rw [if_neg fun h => (hc u).1 h hu, push, if_pos hu]
    field_simp
    ring
  · rw [if_pos ((hc u).2 hu), push, if_neg hu]
    ring

end push

/-! ### Exchanging tetrahedra -/

/-- Five tetrahedra with the vertices of a 4-simplex at their corners: that with the index `v` is
opposite the vertex `v`, and any two have a common face. -/
structure IsFourSimplex (T : Fin 5 → NamedTetra) (l : Fin 5 → Fin 4 → Fin 5) : Prop where
  injective : ∀ v, Function.Injective (l v)
  ne : ∀ v b, l v b ≠ v
  last : ∀ v a, (T v).order a 3 = a
  name_eq : ∀ v w a b, l v a = w → l w b = v → (T v).name a = (T w).name b
  order_eq : ∀ v w a b, l v a = w → l w b = v → ∀ t, t ≠ 3 →
    l v ((T v).order a t) = l w ((T w).order b t)

/-- The tetrahedra opposite the vertices in `S` are in slots of `f` and are exchanged for those
opposite the vertices in `S'`. -/
structure IsPart (f f' : Slots) (S S' : Finset (Fin 5)) (s : Fin 5 → ℕ) (T : Fin 5 → NamedTetra)
    (l : Fin 5 → Fin 4 → Fin 5) : Prop where
  slot : ∀ v ∈ S, f (s v) = some (T v)
  injOn : Set.InjOn s S
  rest : ∀ i, ∀ X ∈ f i, (∀ v ∈ S, s v ≠ i) → f' i = some X ∧ ∀ v ∈ S', s v ≠ i
  inner : ∀ v ∈ S, ∀ a, l v a ∈ S → ∀ k, ∀ Z ∈ f k, ∀ c, Z.name c = (T v).name a →
    (k = s v ∧ c = a) ∨ (k = s (l v a) ∧ l (l v a) c = v)
  ideal : ∀ v ∈ S, ∀ b, (T v).ideal b → ∃ w ∈ S', ∃ c, (T w).ideal c ∧ l w c = l v b

/-- A map is continuous if it factors through a continuous one to a Hausdorff space which is the
image of a compact space. -/
theorem continuous_of_factor {X Y Z W : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [TopologicalSpace W] {π : X → Y}
    (hπ : Continuous π) {g : X → Z} (hg : Continuous g) (h : ∀ x x', π x = π x' → g x = g x')
    {u : W → Y} (hu : Continuous u) {r : W → Z} (hr : ∀ w, ∃ x, π x = u w ∧ g x = r w) :
    Continuous r := by
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have : r ⁻¹' C = u ⁻¹' (π '' (g ⁻¹' C)) := by
    ext w
    obtain ⟨x, hx, hgx⟩ := hr w
    constructor
    · exact fun hw => ⟨x, by rwa [mem_preimage, hgx], hx⟩
    · rintro ⟨x', hx', e⟩
      rw [mem_preimage, ← hgx, h x x' (hx.trans e.symm)]
      exact hx'
  rw [this]
  exact ((hC.preimage hg).isCompact.image hπ).isClosed.preimage hu

variable {f f' : Slots} {S S' : Finset (Fin 5)} {s : Fin 5 → ℕ} {T : Fin 5 → NamedTetra}
  {l : Fin 5 → Fin 4 → Fin 5}

theorem IsFourSimplex.exists_apply_eq (hT : IsFourSimplex T l) {v w : Fin 5} (h : w ≠ v) :
    ∃ a, l v a = w := exists_of_ne (hT.injective v) (hT.ne v) h

/-- Points of tetrahedra with the same weights on the vertices are glued. -/
theorem IsPart.cls_eq (h : IsPart f f' S S' s T l) (hT : IsFourSimplex T l) {v v' : Fin 5}
    (hv : v ∈ S) (hv' : v' ∈ S) {w w' : stdSimplex ℝ (Fin 4)}
    (e : spread (l v) w = spread (l v') w') : cls f (s v) w = cls f (s v') w' := by
  by_cases hne : v' = v
  · subst hne
    refine congrArg _ (Subtype.ext (funext fun b => ?_))
    have := congrFun e (l v' b)
    rwa [spread_apply (hT.injective v'), spread_apply (hT.injective v')] at this
  obtain ⟨a, ha⟩ := hT.exists_apply_eq hne
  obtain ⟨b, hb⟩ := hT.exists_apply_eq (Ne.symm hne)
  have h0 : w.1 a = 0 := by
    rw [← spread_apply (hT.injective v), e, ha, spread_of_forall_ne (hT.ne v')]
  have h0' : w'.1 b = 0 := by
    rw [← spread_apply (hT.injective v'), ← e, hb, spread_of_forall_ne (hT.ne v)]
  refine Quot.sound ⟨_, h.slot v hv, _, h.slot v' hv', a, b, hT.name_eq v v' a b ha hb,
    by rwa [hT.last], fun t => ?_⟩
  by_cases ht : t = 3
  · rw [ht, hT.last, hT.last]
    exact h0.trans h0'.symm
  · show w.1 _ = w'.1 _
    rw [← spread_apply (hT.injective v), ← spread_apply (hT.injective v'), e,
      hT.order_eq v v' a b ha hb t ht]

/-- The pushed points lie in the other tetrahedra. -/
theorem IsFourSimplex.exists_spread_push (hT : IsFourSimplex T l) (hc : ∀ u, u ∈ S ↔ u ∉ S')
    (hS : S.Nonempty) (hS' : S'.Nonempty) (v : Fin 5) (w : stdSimplex ℝ (Fin 4)) :
    ∃ u ∈ S', ∃ w', spread (l u) w' = push hS' S (spread (l v) w) := by
  obtain ⟨u, hu, h0⟩ := exists_push_eq_zero hS' S (spread (l v) w)
  refine ⟨u, hu, exists_spread_eq (hT.injective u) (hT.ne u)
    (push_nonneg hS' S (spread_nonneg _ _)) ?_ h0⟩
  rw [sum_push hS' hc hS, sum_spread]

/-- The map of the glued tetrahedra that exchanges some of them. -/
theorem IsPart.exists_map (h : IsPart f f' S S' s T l) (h' : IsPart f' f S' S s T l)
    (hT : IsFourSimplex T l) (hc : ∀ u, u ∈ S ↔ u ∉ S') (hS : S.Nonempty) (hS' : S'.Nonempty) :
    ∃ Φ : Quot (Glue f) → Quot (Glue f'), Continuous Φ ∧
      (∀ i, ∀ X ∈ f i, (∀ v ∈ S, s v ≠ i) → ∀ w, Φ (cls f i w) = cls f' i w) ∧
      ∀ v ∈ S, ∀ u ∈ S', ∀ w w', spread (l u) w' = push hS' S (spread (l v) w) →
        Φ (cls f (s v) w) = cls f' (s u) w' := by
  have hex := hT.exists_spread_push hc hS hS'
  have hF : ∀ (i : ℕ) (w : stdSimplex ℝ (Fin 4)), ∃ z : Quot (Glue f'),
      ((∀ v ∈ S, s v ≠ i) → z = cls f' i w) ∧ ∀ v ∈ S, s v = i → ∀ u ∈ S', ∀ w',
        spread (l u) w' = push hS' S (spread (l v) w) → z = cls f' (s u) w' := fun i w => by
    by_cases hi : ∃ v ∈ S, s v = i
    · obtain ⟨v, hv, rfl⟩ := hi
      obtain ⟨u, hu, w', e⟩ := hex v w
      refine ⟨cls f' (s u) w', fun hn => absurd rfl (hn v hv), fun v₁ hv₁ e₁ u₁ hu₁ w₁ e₂ => ?_⟩
      obtain rfl := h.injOn hv₁ hv e₁
      exact h'.cls_eq hT hu hu₁ (e.trans e₂.symm)
    · push Not at hi
      exact ⟨_, fun _ => rfl, fun v hv e => absurd e (hi v hv)⟩
  choose F hF₀ hF₁ using hF
  -- a face that two exchanged tetrahedra have in common
  have hin : ∀ v ∈ S, ∀ a, l v a ∈ S → ∀ (x : stdSimplex ℝ (Fin 4)) (k : ℕ)
      (y : stdSimplex ℝ (Fin 4)), x.1 a = 0 → ∀ Z ∈ f k, ∀ c, (T v).name a = Z.name c →
      (∀ t, x.1 ((T v).order a t) = y.1 (Z.order c t)) → F (s v) x = F k y := by
    intro v hv a ha x k y h0 Z hZ c hn hw
    obtain ⟨u, hu, w', e⟩ := hex v x
    rw [hF₁ (s v) x v hv rfl u hu w' e]
    rcases h.inner v hv a ha k Z hZ c hn.symm with ⟨rfl, rfl⟩ | ⟨rfl, hlc⟩
    · obtain rfl : T v = Z := Option.some_inj.1 ((h.slot v hv).symm.trans hZ)
      obtain rfl : x = y := Subtype.ext (funext fun b => by
        obtain ⟨t, rfl⟩ := ((T v).order c).surjective b
        exact hw t)
      exact (hF₁ (s v) x v hv rfl u hu w' e).symm
    · obtain rfl : T (l v a) = Z := Option.some_inj.1 ((h.slot _ ha).symm.trans hZ)
      refine (hF₁ _ y (l v a) ha rfl u hu w' (e.trans (congrArg _ (funext fun p => ?_)))).symm
      have hc0 : y.1 c = 0 := by
        have := hw 3
        rwa [hT.last, hT.last, h0, eq_comm] at this
      by_cases hpv : p = v
      · have := spread_apply (hT.injective (l v a)) y c
        rw [hlc, hc0] at this
        rw [hpv, spread_of_forall_ne (hT.ne v), this]
      by_cases hpa : p = l v a
      · rw [hpa, spread_apply (hT.injective v), spread_of_forall_ne (hT.ne _), h0]
      obtain ⟨b, rfl⟩ := hT.exists_apply_eq hpv
      obtain ⟨t, rfl⟩ := ((T v).order a).surjective b
      have ht : t ≠ 3 := fun e => hpa (by rw [e, hT.last])
      rw [spread_apply (hT.injective v), hT.order_eq v _ a c rfl hlc t ht,
        spread_apply (hT.injective _), hw]
  -- any other face keeps its name and the weights in order
  have hout : ∀ (i : ℕ) (x : stdSimplex ℝ (Fin 4)), ∀ X ∈ f i, ∀ a, x.1 (X.order a 3) = 0 →
      (∀ v ∈ S, s v = i → l v a ∉ S) → ∃ j x', ∃ X' ∈ f' j, ∃ b, F i x = cls f' j x' ∧
        X'.name b = X.name a ∧ x'.1 (X'.order b 3) = 0 ∧
          ∀ t, x'.1 (X'.order b t) = x.1 (X.order a t) := by
    intro i x X hX a h0 hno
    by_cases hi : ∃ v ∈ S, s v = i
    · obtain ⟨v, hv, rfl⟩ := hi
      obtain rfl : T v = X := Option.some_inj.1 ((h.slot v hv).symm.trans hX)
      have hu : l v a ∈ S' := by
        have := hno v hv rfl
        rw [hc] at this
        exact not_not.1 this
      obtain ⟨b, hb⟩ := hT.exists_apply_eq (hT.ne v a).symm
      rw [hT.last] at h0
      have hx0 : spread (l v) x (l v a) = 0 := by rw [spread_apply (hT.injective v), h0]
      obtain ⟨x', hx'⟩ := exists_spread_eq (hT.injective (l v a)) (hT.ne _)
        (spread_nonneg (l v) x) (sum_spread _ _) hx0
      have hb0 : x'.1 b = 0 := by
        rw [← spread_apply (hT.injective (l v a)), hb, hx', spread_of_forall_ne (hT.ne v)]
      refine ⟨s (l v a), x', _, h'.slot _ hu, b, hF₁ _ x v hv rfl _ hu x' ?_,
        (hT.name_eq v _ a b rfl hb).symm, by rwa [hT.last], fun t => ?_⟩
      · rw [hx', push_eq_self hS' S (spread_nonneg _ _) hu hx0]
      · by_cases ht : t = 3
        · rw [ht, hT.last, hT.last, hb0, h0]
        · rw [← spread_apply (hT.injective (l v a)), ← hT.order_eq v _ a b rfl hb t ht, hx',
            spread_apply (hT.injective v)]
    · push Not at hi
      exact ⟨i, x, X, (h.rest i X hX hi).1, a, hF₀ i x hi, rfl, h0, fun _ => rfl⟩
  have hresp : ∀ q q' : ℕ × stdSimplex ℝ (Fin 4), Glue f q q' → F q.1 q.2 = F q'.1 q'.2 := by
    rintro ⟨i, x⟩ ⟨k, y⟩ hg
    have hin' : ∀ (i k : ℕ) (x y : stdSimplex ℝ (Fin 4)), ∀ X ∈ f i, ∀ Y ∈ f k, ∀ a c,
        X.name a = Y.name c → x.1 (X.order a 3) = 0 →
        (∀ t, x.1 (X.order a t) = y.1 (Y.order c t)) →
        (∃ v ∈ S, s v = i ∧ l v a ∈ S) → F i x = F k y := by
      rintro i k x y X hX Y hY a c hn h0 hw ⟨v, hv, rfl, ha⟩
      obtain rfl : T v = X := Option.some_inj.1 ((h.slot v hv).symm.trans hX)
      exact hin v hv a ha x k y (by rwa [hT.last] at h0) Y hY c hn hw
    obtain ⟨X, hX, Y, hY, a, c, hn, h0, hw⟩ := hg
    by_cases h1 : ∃ v ∈ S, s v = i ∧ l v a ∈ S
    · exact hin' i k x y X hX Y hY a c hn h0 hw h1
    by_cases h2 : ∃ v ∈ S, s v = k ∧ l v c ∈ S
    · exact (hin' k i y x Y hY X hX c a hn.symm ((hw 3).symm.trans h0) (fun t => (hw t).symm)
        h2).symm
    push Not at h1 h2
    obtain ⟨j, x', X', hX', b, e, hn', h0', hw'⟩ := hout i x X hX a h0 h1
    obtain ⟨j₁, y', Y', hY', b₁, e₁, hn₁, -, hw₁⟩ :=
      hout k y Y hY c ((hw 3).symm.trans h0) h2
    show F i x = F k y
    rw [e, e₁]
    exact Quot.sound ⟨X', hX', Y', hY', b, b₁, hn'.trans (hn.trans hn₁.symm), h0',
      fun t => (hw' t).trans ((hw t).trans (hw₁ t).symm)⟩
  have hcls : ∀ i, Continuous (cls f' i) := fun i =>
    continuous_quot_mk.comp (Continuous.prodMk_right i)
  refine ⟨Quot.lift (fun q => F q.1 q.2) hresp, continuous_quot_lift _
    (continuous_prod_of_discrete_left.2 fun i => ?_), fun i X hX hi w => hF₀ i w hi,
    fun v hv u hu w w' e => hF₁ _ w v hv rfl u hu w' e⟩
  show Continuous (F i)
  by_cases hi : ∃ v ∈ S, s v = i
  · obtain ⟨v, hv, rfl⟩ := hi
    refine continuous_of_factor (X := S' × stdSimplex ℝ (Fin 4))
      (π := fun q => spread (l q.1) q.2) (g := fun q => cls f' (s q.1) q.2)
      (continuous_prod_of_discrete_left.2 fun u => continuous_spread (l u))
      (continuous_prod_of_discrete_left.2 fun u => hcls (s u))
      (fun q q' e => h'.cls_eq hT q.1.2 q'.1.2 e)
      ((continuous_push hS' S).comp (continuous_spread (l v))) fun w => ?_
    obtain ⟨u, hu, w', e⟩ := hex v w
    exact ⟨⟨⟨u, hu⟩, w'⟩, e, (hF₁ _ w v hv rfl u hu w' e).symm⟩
  · push Not at hi
    have : F i = cls f' i := funext fun w => hF₀ i w hi
    rw [this]
    exact hcls i

/-- The weights of a corner. -/
theorem spread_corner (l : Fin 4 → Fin 5) (a : Fin 4) :
    spread l (corner a) = Pi.single (l a) 1 := by
  funext u
  rw [spread, Finset.sum_eq_single a (fun b _ hb => by simp [corner, hb])
    fun hb => absurd (Finset.mem_univ a) hb]
  by_cases h : l a = u
  · subst h
    simp [corner]
  · simp [h, Ne.symm h]

/-- **Exchanging tetrahedra of a 4-simplex for the others** does not change the glued space. -/
theorem IsPart.nonempty_homeomorph (h : IsPart f f' S S' s T l) (h' : IsPart f' f S' S s T l)
    (hT : IsFourSimplex T l) (hc : ∀ u, u ∈ S ↔ u ∉ S') (hS : S.Nonempty) (hS' : S'.Nonempty) :
    Nonempty (space f ≃ₜ space f') := by
  have hc' : ∀ u, u ∈ S' ↔ u ∉ S := fun u => by rw [hc, not_not]
  obtain ⟨Φ, hΦ, hΦ₀, hΦ₁⟩ := h.exists_map h' hT hc hS hS'
  obtain ⟨Ψ, hΨ, hΨ₀, hΨ₁⟩ := h'.exists_map h hT hc' hS' hS
  -- the two maps are inverse to one another
  have key : ∀ {f f' : Slots} {S S' : Finset (Fin 5)} (h : IsPart f f' S S' s T l)
      (h' : IsPart f' f S' S s T l) (hc : ∀ u, u ∈ S ↔ u ∉ S') (hS : S.Nonempty)
      (hS' : S'.Nonempty) {Φ : Quot (Glue f) → Quot (Glue f')} {Ψ : Quot (Glue f') → Quot (Glue f)}
      (_ : ∀ i, ∀ X ∈ f i, (∀ v ∈ S, s v ≠ i) → ∀ w, Φ (cls f i w) = cls f' i w)
      (_ : ∀ v ∈ S, ∀ u ∈ S', ∀ w w', spread (l u) w' = push hS' S (spread (l v) w) →
        Φ (cls f (s v) w) = cls f' (s u) w')
      (_ : ∀ i, ∀ X ∈ f' i, (∀ v ∈ S', s v ≠ i) → ∀ w, Ψ (cls f' i w) = cls f i w)
      (_ : ∀ v ∈ S', ∀ u ∈ S, ∀ w w', spread (l u) w' = push hS S' (spread (l v) w) →
        Ψ (cls f' (s v) w) = cls f (s u) w'),
      ∀ x ∈ space f, Φ x ∈ space f' ∧ Ψ (Φ x) = x := by
    intro f f' S S' h h' hc hS hS' Φ Ψ hΦ₀ hΦ₁ hΨ₀ hΨ₁ x hx
    have hlive : (∃ i w, (f' i).isSome ∧ Φ x = cls f' i w) ∧ Ψ (Φ x) = x := by
      obtain ⟨⟨i, w, hi, rfl⟩, -⟩ := hx
      obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 hi
      by_cases hv : ∃ v ∈ S, s v = i
      · obtain ⟨v, hv, rfl⟩ := hv
        obtain ⟨u, hu, w', e⟩ := hT.exists_spread_push hc hS hS' v w
        rw [hΦ₁ v hv u hu w w' e]
        refine ⟨⟨_, _, by rw [h'.slot u hu]; rfl, rfl⟩, hΨ₁ u hu v hv w' w ?_⟩
        rw [e, push_push hS' hc hS (spread_nonneg _ _) hv (spread_of_forall_ne (hT.ne v) w)]
      · push Not at hv
        obtain ⟨hX', hn⟩ := h.rest i X hX hv
        rw [hΦ₀ i X hX hv]
        exact ⟨⟨_, _, by rw [hX']; rfl, rfl⟩, hΨ₀ i X hX' hn w⟩
    refine ⟨⟨hlive.1, ?_⟩, hlive.2⟩
    rintro ⟨i, X, hX, a, ha, e⟩
    refine hx.2 ?_
    rw [← hlive.2, e]
    by_cases hv : ∃ u ∈ S', s u = i
    · obtain ⟨u, hu, rfl⟩ := hv
      obtain rfl : T u = X := Option.some_inj.1 ((h'.slot u hu).symm.trans hX)
      obtain ⟨v, hv, c, hc, hl⟩ := h'.ideal u hu a ha
      refine ⟨s v, T v, h.slot v hv, c, hc, hΨ₁ u hu v hv _ _ ?_⟩
      rw [push_eq_self hS S' (spread_nonneg _ _) hv, spread_corner, spread_corner, hl]
      rw [spread_corner, ← hl, Pi.single_apply, if_neg (hT.ne v c).symm]
    · push Not at hv
      exact ⟨i, X, (h'.rest i X hX hv).1, a, ha, hΨ₀ i X hX hv _⟩
  have k₁ := key h h' hc hS hS' hΦ₀ hΦ₁ hΨ₀ hΨ₁
  have k₂ := key h' h hc' hS' hS hΨ₀ hΨ₁ hΦ₀ hΦ₁
  exact ⟨{
    toFun := fun x => ⟨Φ x, (k₁ x x.2).1⟩
    invFun := fun x => ⟨Ψ x, (k₂ x x.2).1⟩
    left_inv := fun x => Subtype.ext (k₁ x x.2).2
    right_inv := fun x => Subtype.ext (k₂ x x.2).2
    continuous_toFun := (hΦ.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (hΨ.comp continuous_subtype_val).subtype_mk _ }⟩

end NamedTetra

end FurtherProofs.HaydenSundberg

end
