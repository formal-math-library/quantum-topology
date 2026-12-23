/-
The regions of a link as the cycles of a map of corners.
-/
import Canon.LinkPoly.FoamEvaluation.Embedded
import Canon.Lemmas.LinkPoly.FoamEvaluation.StarGlue
import Canon.Lemmas.LinkPoly.FoamEvaluation.TurnRightHand

/-!
# Corners of a link

A corner at a vertex is a triangle there with one of its other two points, a node of the link.
Crossing the triangle and turning at the node it leads to gives a map of the corners, and the
regions of the link are its cycles.  Two triangulations by the right-hand rule turn alike at two
edges from the vertex when their triangles there correspond with apexes in the same half-planes.

## Main definitions

* `FloerLinks.LinkCorners.Corner`: a triangle at a vertex with another of its points.
* `FloerLinks.LinkCorners.Follows`: one triangle turns to another at a node.
* `FloerLinks.LinkCorners.cornerStep`: across the triangle and on to the next one.

## Main results

* `FloerLinks.LinkCorners.card_linkFace`: regions are cycles of corners.
* `FloerLinks.LinkCorners.exists_follows_pair_of_order`: edges with the same orders turn alike.
* `FloerLinks.LinkCorners.exists_follows_pair`: edges with the same half-planes turn alike.
-/

noncomputable section

open GlFoam GlFoam.Triangulation Set

namespace FloerLinks.LinkCorners

section General

variable {α : Type} {T : ℕ} {vertex : Fin T → Fin 3 → α}

/-- A triangle at the vertex with another of its points. -/
abbrev Corner (vertex : Fin T → Fin 3 → α) (v : α) : Type :=
  {x : Fin T × α // v ∈ range (vertex x.1) ∧ x.2 ∈ range (vertex x.1) ∧ x.2 ≠ v}

variable {v : α} (hinj : ∀ t, Function.Injective (vertex t))

include hinj

/-- A triangle at the vertex has one further point besides the node of a corner. -/
theorem exists_third (x : Corner vertex v) :
    ∃ w, w ≠ v ∧ w ≠ x.1.2 ∧ range (vertex x.1.1) = {v, x.1.2, w} := by
  obtain ⟨⟨t, a⟩, ⟨i, hi⟩, ⟨j, hj⟩, hne⟩ := x
  subst hi
  dsimp only at hj hne ⊢
  subst hj
  have hij : i ≠ j := fun e => hne (by rw [e])
  obtain ⟨l, hil, hjl⟩ :=
    (by decide : ∀ i j : Fin 3, i ≠ j → ∃ l : Fin 3, i ≠ l ∧ j ≠ l) i j hij
  refine ⟨vertex t l, fun e => hil (hinj t e).symm, fun e => hjl (hinj t e).symm, ?_⟩
  ext z
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rcases (show k = i ∨ k = j ∨ k = l by omega) with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- The corner at the other point of the same triangle. -/
def flip (x : Corner vertex v) : Corner vertex v :=
  ⟨(x.1.1, (exists_third hinj x).choose), x.2.1,
    (exists_third hinj x).choose_spec.2.2.ge (Or.inr (Or.inr rfl)),
    (exists_third hinj x).choose_spec.1⟩

/-- The triangle of the flipped corner. -/
theorem flip_tri (x : Corner vertex v) : (flip hinj x).1.1 = x.1.1 := rfl

/-- The node of the flipped corner is the other one. -/
theorem flip_node (x : Corner vertex v) :
    (flip hinj x).1.2 ≠ x.1.2 ∧ range (vertex x.1.1) = {v, x.1.2, (flip hinj x).1.2} :=
  (exists_third hinj x).choose_spec.2

/-- The flipped corner is the only other one of its triangle. -/
theorem eq_flip {x y : Corner vertex v} (ht : y.1.1 = x.1.1) (hn : y.1.2 ≠ x.1.2) :
    y = flip hinj x := by
  have h := (flip_node hinj x).2
  have hy : y.1.2 ∈ range (vertex x.1.1) := ht ▸ y.2.2.1
  rw [h] at hy
  simp only [mem_insert_iff, mem_singleton_iff] at hy
  exact Subtype.ext (Prod.ext ht ((hy.resolve_left y.2.2.2).resolve_left hn))

/-- Flipping twice does nothing. -/
theorem flip_flip (x : Corner vertex v) : flip hinj (flip hinj x) = x :=
  (eq_flip hinj (flip_tri hinj x).symm (flip_node hinj x).1.symm).symm

variable [DecidableEq α] {next : Fin T × Fin 3 → Fin T × Fin 3}

omit hinj in
/-- At the node the triangle `t` turns to `u` and to no other. -/
def Follows (vertex : Fin T → Fin 3 → α) (next : Fin T × Fin 3 → Fin T × Fin 3) (v w : α)
    (t u : Fin T) : Prop :=
  u ≠ t ∧ v ∈ range (vertex u) ∧ w ∈ range (vertex u) ∧
    ∀ d y, IsDartAt vertex t v w d → (TurnsTo vertex next d y ↔ IsDartAt vertex u v w y)

omit hinj in
/-- A triangle has one follower at a node. -/
theorem follows_unique {w : α} (hw : w ≠ v) {t u u' : Fin T} (hv : v ∈ range (vertex t))
    (ht : w ∈ range (vertex t)) (h : Follows vertex next v w t u)
    (h' : Follows vertex next v w t u') : u' = u := by
  obtain ⟨d, hd⟩ := exists_dart hv ht hw.symm
  obtain ⟨y, hy⟩ := exists_dart h.2.1 h.2.2.1 hw.symm
  exact ((h'.2.2.2 d y hd).1 ((h.2.2.2 d y hd).2 hy)).1.symm.trans hy.1

/-- Where every triangle has a follower at every node: the next corner at a node. -/
def turn (hf : ∀ x : Corner vertex v, ∃ u, Follows vertex next v x.1.2 x.1.1 u)
    (x : Corner vertex v) : Corner vertex v :=
  ⟨((hf x).choose, x.1.2), (hf x).choose_spec.2.1, (hf x).choose_spec.2.2.1, x.2.2.2⟩

/-- Across the triangle and on to the next one at the node there. -/
def cornerStep (hf : ∀ x : Corner vertex v, ∃ u, Follows vertex next v x.1.2 x.1.1 u)
    (x : Corner vertex v) : Corner vertex v :=
  turn hf (flip hinj x)

/-- The step from a corner in terms of the follower at the other node. -/
theorem cornerStep_eq (hf : ∀ x : Corner vertex v, ∃ u, Follows vertex next v x.1.2 x.1.1 u)
    {x y : Corner vertex v} {w : α} (hw : w ≠ x.1.2) (hwv : w ≠ v)
    (hwx : w ∈ range (vertex x.1.1)) (hy : y.1.2 = w)
    (hF : Follows vertex next v w x.1.1 y.1.1) : cornerStep hinj hf x = y := by
  have hfl : (flip hinj x).1.2 = w := by
    have := congrArg (fun z : Corner vertex v => z.1.2)
      (eq_flip hinj (x := x) (y := ⟨(x.1.1, w), x.2.1, hwx, hwv⟩) rfl hw)
    exact this.symm
  refine Subtype.ext (Prod.ext ?_ (hfl.trans hy.symm))
  have h : ∀ u, Follows vertex next v (flip hinj x).1.2 (flip hinj x).1.1 u →
      Follows vertex next v w x.1.1 u := fun u hu => hfl ▸ hu
  exact follows_unique hwv x.2.1 hwx hF (h _ (hf (flip hinj x)).choose_spec)

/-- **The regions of the link are the cycles of the corners.** -/
theorem card_linkFace (hf : ∀ x : Corner vertex v, ∃ u, Follows vertex next v x.1.2 x.1.1 u) :
    Nat.card (LinkFace vertex next v) =
      Nat.card (Quot fun x y : Corner vertex v => y = cornerStep hinj hf x) := by
  have hex := fun x : Corner vertex v => exists_dart x.2.1 x.2.2.1 x.2.2.2.symm
  choose D hD using hex
  let ψ : Corner vertex v → {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v} :=
    fun x => ⟨D x, (hD x).2.1⟩
  have hψ : Function.Bijective ψ := by
    constructor
    · intro x y h
      have e : D x = D y := congrArg Subtype.val h
      have e₂ : s(v, x.1.2) = s(v, y.1.2) := by rw [← (hD x).2.2, e, (hD y).2.2]
      exact Subtype.ext (Prod.ext ((hD x).1.symm.trans (e ▸ (hD y).1)) (Sym2.congr_right.1 e₂))
    · rintro ⟨⟨⟨t, k⟩, b⟩, hd⟩
      obtain ⟨w, hw⟩ : ∃ w, edge vertex (t, k) = s(v, w) := by
        cases b
        · exact ⟨tail vertex (t, k), by rw [← hd]; simp [edge, dartPoint, Sym2.eq_swap]⟩
        · exact ⟨head vertex (t, k), by rw [← hd]; simp [edge, dartPoint]⟩
      obtain ⟨h₁, h₂⟩ := mem_range_of_edge hw
      have hne : w ≠ v := fun e => by
        rw [e] at hw
        rcases Sym2.eq_iff.1 hw with ⟨a, c⟩ | ⟨a, c⟩ <;>
          exact absurd (hinj t (a.trans c.symm)) (by omega)
      let x : Corner vertex v := ⟨(t, w), h₁, h₂, hne⟩
      exact ⟨x, Subtype.ext (dart_unique hinj (hD x).1.symm (hd.trans (hD x).2.1.symm)
        (hw.trans (hD x).2.2.symm)).symm⟩
  have hoc : ∀ x, IsDartAt vertex x.1.1 v (flip hinj x).1.2 (otherCorner (D x)) := fun x => by
    obtain ⟨h₁, h₂, h₃⟩ := edge_otherCorner hinj (hD x).2.1 (hD x).2.2
      ((hD x).1.symm ▸ (flip_node hinj x).2)
    exact ⟨h₁.trans (hD x).1, h₂, h₃⟩
  refine (Nat.card_congr (Quot.congr (Equiv.ofBijective ψ hψ) fun x y => ?_)).symm
  show y = cornerStep hinj hf x ↔ TurnsTo vertex next (otherCorner (D x)) (D y)
  have h := (hf (flip hinj x)).choose_spec
  rw [h.2.2.2 (otherCorner (D x)) (D y) (hoc x)]
  constructor
  · rintro rfl
    exact hD _
  · rintro ⟨h₁, -, h₃⟩
    exact Subtype.ext (Prod.ext ((hD y).1.symm.trans h₁)
      (Sym2.congr_right.1 ((hD y).2.2.symm.trans h₃)))

end General

section Space

variable {F : Foam ((ℝ × ℝ) × ℝ)} {T' : ℕ} {vertex' : Fin T' → Fin 3 → (ℝ × ℝ) × ℝ}
  {next' : Fin T' × Fin 3 → Fin T' × Fin 3} {v w : (ℝ × ℝ) × ℝ}

/-- A factor of the half-plane about an axis does not change the sign of a determinant. -/
theorem det3_half_plane (d x y : (ℝ × ℝ) × ℝ) (c m c' m' : ℝ) :
    det3 d (c • x + m • d) (c' • y + m' • d) = c * c' * det3 d x y := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- **Edges with the same orders turn alike.**  The triangles of two triangulations at an edge
correspond, with third points in the same cyclic order about the edge; the first is of a foam in
space, the second follows the right-hand rule. -/
theorem exists_follows_pair_of_order (hF : F.IsEmbedded id) (h' : IsRightHanded vertex' next')
    (hvw : v ≠ w) {v' w' : (ℝ × ℝ) × ℝ} (hvw' : v' ≠ w')
    (β : {t // v ∈ range (F.vertex t) ∧ w ∈ range (F.vertex t)} ≃
      {t // v' ∈ range (vertex' t) ∧ w' ∈ range (vertex' t)})
    (hcard : Nat.card {t // v ∈ range (F.vertex t) ∧ w ∈ range (F.vertex t)} = 2 ∨
      Nat.card {t // v ∈ range (F.vertex t) ∧ w ∈ range (F.vertex t)} = 3)
    (horder : ∀ (t : Fin 3 → {t // v ∈ range (F.vertex t) ∧ w ∈ range (F.vertex t)})
      (p p' : Fin 3 → (ℝ × ℝ) × ℝ), (∀ i, range (F.vertex (t i).1) = {v, w, p i}) →
      (∀ i, range (vertex' (β (t i)).1) = {v', w', p' i}) →
      RightHandOrder (w - v) (p 0 - v) (p 1 - v) (p 2 - v) →
        RightHandOrder (w' - v') (p' 0 - v') (p' 1 - v') (p' 2 - v'))
    (t : {t // v ∈ range (F.vertex t) ∧ w ∈ range (F.vertex t)}) :
    ∃ u, Follows F.vertex F.prev v w t.1 u.1 ∧ Follows vertex' next' v' w' (β t).1 (β u).1 := by
  classical
  obtain ⟨d, hd⟩ := exists_dart t.2.1 t.2.2 hvw
  rcases hcard with h2 | h3
  · obtain ⟨u, hne, hall⟩ : ∃ u, u ≠ t ∧ ∀ z, z = t ∨ z = u := by
      obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card
        (by rw [← Nat.card_eq_fintype_card, h2]; norm_num) t
      refine ⟨u, hu, fun z => ?_⟩
      have := Finset.eq_univ_of_card ({t, u} : Finset _)
        (by rw [Finset.card_pair hu.symm, ← Nat.card_eq_fintype_card, h2])
      have hz := Finset.mem_univ z
      rw [← this] at hz
      simpa using hz
    refine ⟨u, ⟨fun e => hne (Subtype.ext e), u.2.1, u.2.2, fun x y hx => ?_⟩,
      ⟨fun e => hne (β.injective (Subtype.ext e)), (β u).2.1, (β u).2.2, fun x y hx => ?_⟩⟩
    · refine turnsTo_pair F.vertex_injective (fun z => ⟨fun hz => ?_, ?_⟩)
        (fun e => hne (Subtype.ext e.symm)) hx
      · exact (hall ⟨z, hz⟩).imp (congrArg Subtype.val) (congrArg Subtype.val)
      · rintro (rfl | rfl)
        exacts [t.2, u.2]
    · refine turnsTo_pair h'.vertex_injective (fun z => ⟨fun hz => ?_, ?_⟩)
        (fun e => hne (β.injective (Subtype.ext e.symm))) hx
      · obtain ⟨z₀, hz₀⟩ := β.surjective ⟨z, hz⟩
        have e : z = (β z₀).1 := (congrArg Subtype.val hz₀).symm
        exact (hall z₀).imp (fun e' => by rw [e, e']) fun e' => by rw [e, e']
      · rintro (rfl | rfl)
        exacts [(β t).2, (β u).2]
  have hb : ∀ x, edge F.vertex x = s(v, w) → IsBinding F.vertex x := fun x hx => by
    rw [IsBinding, card_sidesAlong_eq F.vertex_injective hx, h3]
  obtain ⟨d₁, d₂, t₁, t₂, n₁, n₂, n₃, u₁, ho⟩ :=
    F.exists_turn_of_rightHandOrder (hb _ hd.2.2) hd.2.1 hd.2.2 fun s hs _ => hF.2.2.2 s hs
  have he₁ : edge F.vertex d₁.1 = s(v, w) := t₁.2.1.trans hd.2.2
  have he₂ : edge F.vertex d₂.1 = s(v, w) := t₂.2.1.trans he₁
  have hd₁ : dartPoint F.vertex d₁ = v := t₁.1.trans hd.2.1
  let u : {t // v ∈ range (F.vertex t) ∧ w ∈ range (F.vertex t)} :=
    ⟨d₁.1.1, mem_range_of_edge he₁⟩
  let u₂ : {t // v ∈ range (F.vertex t) ∧ w ∈ range (F.vertex t)} :=
    ⟨d₂.1.1, mem_range_of_edge he₂⟩
  have side_ne : ∀ {x y : F.Side}, edge F.vertex x = s(v, w) → edge F.vertex y = s(v, w) →
      x ≠ y → x.1 ≠ y.1 := fun {x y} hx hy hne e => hne (Prod.ext e (by
    obtain ⟨a, i⟩ := x
    obtain ⟨b, j⟩ := y
    obtain rfl : a = b := e
    exact side_unique F.vertex_injective (hx.trans hy.symm)))
  have hut : u ≠ t := fun e =>
    side_ne he₁ hd.2.2 n₁ ((congrArg Subtype.val e).trans hd.1.symm)
  refine ⟨u, ⟨fun e => hut (Subtype.ext e), u.2.1, u.2.2, fun x y hx => ?_⟩,
    ⟨fun e => hut (β.injective (Subtype.ext e)), (β u).2.1, (β u).2.2, fun x y hx => ?_⟩⟩
  · obtain rfl : x = d := dart_unique F.vertex_injective (hx.1.trans hd.1.symm)
      (hx.2.1.trans hd.2.1.symm) (hx.2.2.trans hd.2.2.symm)
    refine ⟨fun hy => u₁ y hy ▸ ⟨rfl, hd₁, he₁⟩, fun hy => ?_⟩
    rw [dart_unique F.vertex_injective (d := d₁) (e := y) hy.1 (hy.2.1.trans hd₁.symm)
      (hy.2.2.trans he₁.symm)]
    exact t₁
  obtain ⟨e₁, h₁⟩ := exists_dart (β u).2.1 (β u).2.2 hvw'
  obtain ⟨e₂, h₂⟩ := exists_dart (β u₂).2.1 (β u₂).2.2 hvw'
  have tri_ne : ∀ {a b : {t // v ∈ range (F.vertex t) ∧ w ∈ range (F.vertex t)}}
      {p q : (Fin T' × Fin 3) × Bool}, a.1 ≠ b.1 → p.1.1 = (β a).1 → q.1.1 = (β b).1 →
      p.1 ≠ q.1 := fun hab hp hq e =>
    hab (congrArg Subtype.val (β.injective (Subtype.ext (hp.symm.trans ((congrArg Prod.fst e).trans
      hq)))))
  have apex : ∀ {T : ℕ} {V : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {z : (Fin T × Fin 3) × Bool}
      {v w : (ℝ × ℝ) × ℝ}, edge V z.1 = s(v, w) →
      range (V z.1.1) = {v, w, V z.1.1 (z.1.2 + 2)} := by
    intro T V z v w hz
    obtain ⟨⟨a, k⟩, b⟩ := z
    ext p
    simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨m, rfl⟩
      rcases (show m = k ∨ m = k + 1 ∨ m = k + 2 by omega) with rfl | rfl | rfl
      · rcases Sym2.eq_iff.1 hz with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [tail] at e <;> simp [e]
      · rcases Sym2.eq_iff.1 hz with ⟨-, e⟩ | ⟨-, e⟩ <;> simp [head] at e <;> simp [e]
      · simp
    · intro hp
      obtain ⟨⟨i, hi⟩, j, hj⟩ := mem_range_of_edge hz
      rcases hp with rfl | rfl | rfl
      exacts [⟨i, hi⟩, ⟨j, hj⟩, ⟨_, rfl⟩]
  have hb' : IsBinding vertex' x.1 := by
    rw [IsBinding, card_sidesAlong_eq h'.vertex_injective hx.2.2, ← Nat.card_congr β, h3]
  rw [h'.turnsTo_iff hx.2.1 h₁.2.1 hx.2.2 h₁.2.2 h₂.2.2
    (tri_ne (side_ne he₁ hd.2.2 n₁ |> fun hne e => hne (e.trans hd.1.symm)) h₁.1 hx.1)
    (tri_ne (side_ne he₂ hd.2.2 n₂ |> fun hne e => hne (e.trans hd.1.symm)) h₂.1 hx.1)
    (tri_ne (side_ne he₂ he₁ n₃) h₂.1 h₁.1) hb' (horder ![t, u, u₂]
      ![F.vertex d.1.1 (d.1.2 + 2), F.vertex d₁.1.1 (d₁.1.2 + 2), F.vertex d₂.1.1 (d₂.1.2 + 2)]
      ![vertex' x.1.1 (x.1.2 + 2), vertex' e₁.1.1 (e₁.1.2 + 2), vertex' e₂.1.1 (e₂.1.2 + 2)]
      (fun i => by
        fin_cases i
        exacts [hd.1 ▸ apex hd.2.2, apex he₁, apex he₂])
      (fun i => by
        fin_cases i
        exacts [hx.1 ▸ apex hx.2.2, h₁.1 ▸ apex h₁.2.2, h₂.1 ▸ apex h₂.2.2]) ho)]
  refine ⟨fun hy => hy ▸ h₁, fun hy => ?_⟩
  exact dart_unique h'.vertex_injective (hy.1.trans h₁.1.symm) (hy.2.1.trans h₁.2.1.symm)
    (hy.2.2.trans h₁.2.2.symm)

/-- **Edges with the same half-planes turn alike.**  The triangles of two triangulations at an
edge from `v` to `w` correspond, with third points in the same half-planes; the first is of a foam
in space, the second follows the right-hand rule. -/
theorem exists_follows_pair (hF : F.IsEmbedded id) (h' : IsRightHanded vertex' next')
    (hvw : v ≠ w)
    (β : {t // v ∈ range (F.vertex t) ∧ w ∈ range (F.vertex t)} ≃
      {t // v ∈ range (vertex' t) ∧ w ∈ range (vertex' t)})
    (hcard : Nat.card {t // v ∈ range (F.vertex t) ∧ w ∈ range (F.vertex t)} = 2 ∨
      Nat.card {t // v ∈ range (F.vertex t) ∧ w ∈ range (F.vertex t)} = 3)
    (hhalf : ∀ t, ∀ p p' : (ℝ × ℝ) × ℝ, range (F.vertex t.1) = {v, w, p} →
      range (vertex' (β t).1) = {v, w, p'} →
      ∃ c m : ℝ, 0 < c ∧ p' - v = c • (p - v) + m • (w - v))
    (t : {t // v ∈ range (F.vertex t) ∧ w ∈ range (F.vertex t)}) :
    ∃ u, Follows F.vertex F.prev v w t.1 u.1 ∧ Follows vertex' next' v w (β t).1 (β u).1 := by
  refine exists_follows_pair_of_order hF h' hvw hvw β hcard (fun t p p' hp hp' ho => ?_) t
  choose c m hc e using fun i => hhalf (t i) (p i) (p' i) (hp i) (hp' i)
  have key : ∀ (a b : (ℝ × ℝ) × ℝ) (c c' m m' : ℝ), 0 < c → 0 < c' →
      (0 < det3 (w - v) (c • a + m • (w - v)) (c' • b + m' • (w - v)) ↔
        0 < det3 (w - v) a b) := fun a b c c' m m' hc hc' => by
    rw [det3_half_plane, mul_pos_iff_of_pos_left (mul_pos hc hc')]
  unfold RightHandOrder at ho ⊢
  rw [e, e, e, key _ _ _ _ _ _ (hc 0) (hc 1), key _ _ _ _ _ _ (hc 1) (hc 2),
    key _ _ _ _ _ _ (hc 2) (hc 0)]
  exact ho

end Space

end FloerLinks.LinkCorners

end
