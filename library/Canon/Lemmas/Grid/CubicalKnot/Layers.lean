/-
Lemmas only: straight drawings of a piece of the lattice graph that respect the levels.
-/
import Canon.Lemmas.Grid.CubicalTiles.Order
import Canon.Lemmas.Knot.PolygonFamily
import Canon.Lemmas.Knot.Polygonal

/-!
# Straight drawings of the lattice graph

A map of a set of lattice vertices into a real vector space draws every edge as a segment.  The
drawing is an embedding (`Grid.Cubical.IsEdgeEmbedding`) when two segments meet only in a common
end.  An edge is directed from its lower level to its higher level, and edges of different layers
are kept apart by functionals, so only the edges inside one layer need an argument of their own.

## Main results

* `Grid.Cubical.injOn_polygonPath_of_isEdgeEmbedding`: lattice loops are drawn as simple polygons.
* `Grid.Cubical.nearIso_iff_of_forall_isEdgeEmbedding`: motions of drawings keep their classes.
* `Grid.Cubical.IsEdgeEmbedding.map`: injective linear maps keep embeddings.
* `Grid.Cubical.isEdgeEmbedding_of_layered`: drawings with the level as height.
* `Grid.Cubical.isEdgeEmbedding_of_cluster`: drawings with the vertices of each level on a short
  piece of a line.
-/

open Set

open scoped Manifold

namespace Grid.Cubical

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The time `t` on the edge from `a` to `b` is at the vertex `w`. -/
def IsEdgeEnd (a b : Vertex) (t : ℝ) (w : Vertex) : Prop :=
  (t = 0 ∧ w = a) ∨ (t = 1 ∧ w = b)

/-- The straight drawing `f` of the edges inside `S`, each directed upwards, is an embedding. -/
def IsEdgeEmbedding (S : Set Vertex) (f : Vertex → E) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, Adjacent a b → Adjacent c d →
    b.level = a.level + 1 → d.level = c.level + 1 →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - s) • f a + s • f b = (1 - t) • f c + t • f d →
      (a = c ∧ b = d ∧ s = t) ∨ ∃ w, IsEdgeEnd a b s w ∧ IsEdgeEnd c d t w

/-- An edge joins neighbouring levels. -/
theorem Adjacent.level_eq_or {v w : Vertex} (h : Adjacent v w) :
    w.level = v.level + 1 ∨ v.level = w.level + 1 := by
  unfold Adjacent Vertex.level at *
  omega

/-- An injective linear map keeps an embedding. -/
theorem IsEdgeEmbedding.map {F : Type*} [AddCommGroup F] [Module ℝ F] {S : Set Vertex}
    {f : Vertex → E} (h : IsEdgeEmbedding S f) (M : E →ₗ[ℝ] F) (hM : Function.Injective M) :
    IsEdgeEmbedding S fun v => M (f v) := by
  intro a ha b hb c hc d hd hab hcd hl hl' s hs t ht he
  refine h a ha b hb c hc d hd hab hcd hl hl' s hs t ht (hM ?_)
  simpa only [map_add, map_smul] using he

/-- Translating the whole drawing keeps an embedding. -/
theorem IsEdgeEmbedding.add_const {S : Set Vertex} {f : Vertex → E} (h : IsEdgeEmbedding S f)
    (e : E) : IsEdgeEmbedding S fun v => f v + e := by
  intro a ha b hb c hc d hd hab hcd hl hl' s hs t ht he
  refine h a ha b hb c hc d hd hab hcd hl hl' s hs t ht ?_
  have e₁ : (1 - s) • (f a + e) + s • (f b + e) = (1 - s) • f a + s • f b + e := by module
  have e₂ : (1 - t) • (f c + e) + t • (f d + e) = (1 - t) • f c + t • f d + e := by module
  rw [e₁, e₂] at he
  exact add_right_cancel he

/-- A loop of the lattice, drawn by an embedding, is a simple polygon. -/
theorem injOn_polygonPath_of_isEdgeEmbedding {S : Set Vertex} {f : Vertex → E}
    (hf : IsEdgeEmbedding S f) {m : ℕ} {u : Fin (m + 1) → Vertex} (hu : Function.Injective u)
    (hS : ∀ r, u r ∈ S) (hadj : ∀ r, Adjacent (u r) (u (r + 1))) (hm : 2 ≤ m) :
    InjOn (Knot.polygonPath fun r => f (u r)) (univ ×ˢ Ico (0 : ℝ) 1) := by
  rintro ⟨r, s⟩ ⟨-, hs⟩ ⟨r', t⟩ ⟨-, ht⟩ h
  simp only [Knot.polygonPath, AffineMap.lineMap_apply_module] at h
  have hne : ∀ q : Fin (m + 1), q + 1 + 1 ≠ q := fun q hq => by
    rw [add_assoc, add_eq_left] at hq
    have h1 : ((1 : Fin (m + 1)) : ℕ) = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have := congrArg Fin.val hq
    rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at this
    omega
  -- an edge directed upwards, with its time
  have key : ∀ (q : Fin (m + 1)) (x : ℝ), x ∈ Ico (0 : ℝ) 1 → ∃ a b y, a ∈ S ∧ b ∈ S ∧
      Adjacent a b ∧ b.level = a.level + 1 ∧ y ∈ Icc (0 : ℝ) 1 ∧
      (1 - x) • f (u q) + x • f (u (q + 1)) = (1 - y) • f a + y • f b ∧
      ((a = u q ∧ b = u (q + 1) ∧ y = x) ∨ (a = u (q + 1) ∧ b = u q ∧ y = 1 - x)) ∧
      ∀ w, IsEdgeEnd a b y w → x = 0 ∧ w = u q := by
    intro q x hx
    rcases (hadj q).level_eq_or with hl | hl
    · refine ⟨_, _, x, hS _, hS _, hadj q, hl, ⟨hx.1, hx.2.le⟩, rfl, Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
      rintro w (⟨h0, rfl⟩ | ⟨h1, -⟩)
      · exact ⟨h0, rfl⟩
      · exact absurd h1 hx.2.ne
    · refine ⟨_, _, 1 - x, hS _, hS _, (hadj q).symm, hl,
        ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_, Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
      · rw [sub_sub_cancel, add_comm]
      · rintro w (⟨h0, -⟩ | ⟨h1, rfl⟩)
        · exact absurd (by linarith : x = 1) hx.2.ne
        · exact ⟨by linarith, rfl⟩
  obtain ⟨a, b, y, ha, hb, hab, hl, hy, e, ho, hend⟩ := key r s hs
  obtain ⟨c, d, y', hc, hd, hcd, hl', hy', e', ho', hend'⟩ := key r' t ht
  rw [e, e'] at h
  rcases hf a ha b hb c hc d hd hab hcd hl hl' y hy y' hy' h with
    ⟨rfl, rfl, rfl⟩ | ⟨w, hw, hw'⟩
  · rcases ho with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
      rcases ho' with ⟨h₁', h₂', h₃'⟩ | ⟨h₁', h₂', h₃'⟩
    · exact Prod.ext (hu (h₁.symm.trans h₁')) (h₃.symm.trans h₃')
    · have hr := hu (h₁.symm.trans h₁')
      have hr' := hu (h₂.symm.trans h₂')
      subst hr
      exact absurd hr' (hne r')
    · have hr := hu (h₂.symm.trans h₂')
      have hr' := hu (h₁.symm.trans h₁')
      subst hr
      exact absurd hr' (hne r')
    · exact Prod.ext (hu (h₂.symm.trans h₂')) (by linarith)
  · obtain ⟨h₁, h₂⟩ := hend w hw
    obtain ⟨h₁', h₂'⟩ := hend' w hw'
    exact Prod.ext (hu (h₂.symm.trans h₂')) (h₁.trans h₁'.symm)

/-- Along a continuous motion through embedded drawings the class of a lattice loop does not
change. -/
theorem nearIso_iff_of_forall_isEdgeEmbedding {S : Set Vertex}
    (f : ℝ → Vertex → EuclideanSpace ℝ (Fin 3))
    (hc : ∀ v, ContinuousOn (fun s => f s v) (Icc 0 1))
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, IsEdgeEmbedding S (f s)) {m : ℕ} {u : Fin (m + 1) → Vertex}
    (hu : Function.Injective u) (hS : ∀ r, u r ∈ S) (hadj : ∀ r, Adjacent (u r) (u (r + 1)))
    (hm : 2 ≤ m)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    Knot.NearIso (fun _ : Fin 1 => Diagram.polygonLoop fun r => f 0 (u r)) L ↔
      Knot.NearIso (fun _ : Fin 1 => Diagram.polygonLoop fun r => f 1 (u r)) L :=
  Knot.nearIso_polygonLoop_of_continuousOn (v := fun s r => f s (u r))
    (continuousOn_pi.2 fun r => hc (u r))
    (fun s hs => injOn_polygonPath_of_isEdgeEmbedding (hf s hs) hu hS hadj hm)

/-- **Edges of different layers.**  A drawing is an embedding once edges of one layer meet only
in common ends and, for edges of different layers, the lower edge lies weakly below the higher
one, touching it only at a common vertex. -/
theorem isEdgeEmbedding_of_layers {S : Set Vertex} {f : Vertex → E}
    (hsame : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, Adjacent a b → Adjacent c d →
      b.level = a.level + 1 → d.level = c.level + 1 → a.level = c.level →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - s) • f a + s • f b = (1 - t) • f c + t • f d →
        (a = c ∧ b = d ∧ s = t) ∨ ∃ w, IsEdgeEnd a b s w ∧ IsEdgeEnd c d t w)
    (hcross : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, Adjacent a b → Adjacent c d →
      b.level = a.level + 1 → d.level = c.level + 1 → a.level < c.level →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - s) • f a + s • f b = (1 - t) • f c + t • f d → s = 1 ∧ t = 0 ∧ b = c) :
    IsEdgeEmbedding S f := by
  intro a ha b hb c hc d hd hab hcd hl hl' s hs t ht h
  rcases lt_trichotomy a.level c.level with hk | hk | hk
  · obtain ⟨rfl, rfl, rfl⟩ := hcross a ha b hb c hc d hd hab hcd hl hl' hk s hs t ht h
    exact Or.inr ⟨b, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact hsame a ha b hb c hc d hd hab hcd hl hl' hk s hs t ht h
  · obtain ⟨rfl, rfl, rfl⟩ := hcross c hc d hd a ha b hb hcd hab hl' hl hk t ht s hs h.symm
    exact Or.inr ⟨d, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- **Layered drawings.**  The height is the level, the vertices of each level are at different
places of their plane and the differences along two edges of one layer are never opposite. -/
theorem isEdgeEmbedding_of_layered {S : Set Vertex} {f : Vertex → E} {F : Type*} [AddCommGroup F]
    [Module ℝ F] (ht : E →ₗ[ℝ] ℝ) (pr : E →ₗ[ℝ] F) (hlev : ∀ v, ht (f v) = (v.level : ℝ))
    (hinj : ∀ a ∈ S, ∀ b ∈ S, a.level = b.level → pr (f a) = pr (f b) → a = b)
    (hpar : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, Adjacent a b → Adjacent c d →
      b.level = a.level + 1 → d.level = c.level + 1 → a.level = c.level → a ≠ c → b ≠ d →
      ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) • (pr (f a) - pr (f c)) + t • (pr (f b) - pr (f d)) ≠ 0) :
    IsEdgeEmbedding S f := by
  have hh : ∀ {a b : Vertex}, b.level = a.level + 1 → ∀ s : ℝ,
      ht ((1 - s) • f a + s • f b) = a.level + s := by
    intro a b hl s
    simp only [map_add, map_smul, hlev, hl, smul_eq_mul]
    push_cast
    ring
  refine isEdgeEmbedding_of_layers (fun a ha b hb c hc d hd hab hcd hl hl' hk s hs t ht' h => ?_)
    (fun a ha b hb c hc d hd _ _ hl hl' hk s hs t ht' h => ?_)
  · have e := congrArg ht h
    rw [hh hl, hh hl', hk] at e
    obtain rfl : s = t := by linarith
    have e' : (1 - s) • (pr (f a) - pr (f c)) + s • (pr (f b) - pr (f d)) = 0 := by
      have := congrArg pr h
      simp only [map_add, map_smul] at this
      rw [← sub_eq_zero] at this
      rw [← this]
      module
    rcases hs.1.eq_or_lt with rfl | hs0
    · simp only [sub_zero, one_smul, zero_smul, add_zero, sub_eq_zero] at e'
      exact Or.inr ⟨a, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, hinj a ha c hc hk e'⟩⟩
    rcases hs.2.eq_or_lt with rfl | hs1
    · simp only [sub_self, one_smul, zero_smul, zero_add, sub_eq_zero] at e'
      exact Or.inr ⟨b, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, hinj b hb d hd (by omega) e'⟩⟩
    by_cases hac : a = c
    · subst hac
      simp only [sub_self, smul_zero, zero_add, smul_eq_zero, hs0.ne', false_or, sub_eq_zero] at e'
      exact Or.inl ⟨rfl, hinj b hb d hd (by omega) e', rfl⟩
    by_cases hbd : b = d
    · subst hbd
      simp only [sub_self, smul_zero, add_zero, smul_eq_zero, sub_eq_zero, hs1.ne', false_or] at e'
      exact absurd (hinj a ha c hc hk e') hac
    exact absurd e' (hpar a ha b hb c hc d hd hab hcd hl hl' hk hac hbd s ⟨hs0, hs1⟩)
  · have e := congrArg ht h
    rw [hh hl, hh hl'] at e
    have h1 : (a.level : ℝ) + 1 ≤ c.level := by exact_mod_cast hk
    obtain rfl : s = 1 := by linarith [hs.2, ht'.1]
    obtain rfl : t = 0 := by linarith [ht'.1]
    have hbc : b.level = c.level := by
      have h3 : (c.level : ℝ) = (a.level : ℝ) + 1 := by linarith
      have h4 : c.level = a.level + 1 := by exact_mod_cast h3
      omega
    refine ⟨rfl, rfl, hinj b hb c hc hbc ?_⟩
    simpa using congrArg pr h

/-- **Clustered drawings.**  The vertices of a level lie on a short piece of a line.  For every
layer the directions of its two lines and the vector between their centres are independent; a
functional separates the two layers at each level and another one tells distant layers apart. -/
theorem isEdgeEmbedding_of_cluster {S : Set Vertex} (α : Vertex → ℝ) (c U : ℤ → E)
    (hα : ∀ a ∈ S, ∀ b ∈ S, a.level = b.level → α a = α b → a = b)
    (hind : ∀ (k : ℤ) (x y z : ℝ),
      x • U k + y • U (k + 1) + z • (c (k + 1) - c k) = 0 → x = 0 ∧ y = 0 ∧ z = 0)
    (G : E →ₗ[ℝ] ℝ) (hG : ∀ k, G (c k) = k) (hG' : ∀ v ∈ S, |α v * G (U v.level)| ≤ 1 / 4)
    (φ : ℤ → E →ₗ[ℝ] ℝ) (hφ : ∀ k, φ k (U k) = 0)
    (hup : ∀ v ∈ S, ∀ k, v.level = k + 1 →
      0 < φ k (c v.level - c k + α v • U v.level))
    (hdown : ∀ v ∈ S, ∀ k, v.level = k - 1 →
      φ k (c v.level - c k + α v • U v.level) < 0) :
    IsEdgeEmbedding S fun v => c v.level + α v • U v.level := by
  refine isEdgeEmbedding_of_layers
    (fun a ha b hb c' hc d hd _ _ hl hl' hk s hs t ht h => ?_)
    (fun a ha b hb c' hc d hd _ _ hl hl' hk s hs t ht h => ?_)
  · simp only [hl, hl', ← hk] at h
    obtain ⟨h₁, h₂, h₃⟩ := hind a.level ((1 - s) * α a - (1 - t) * α c') (s * α b - t * α d)
      (s - t) (by rw [← sub_eq_zero] at h; rw [← h]; module)
    obtain rfl : s = t := by linarith
    have ea : 1 - s = 0 ∨ a = c' := by
      rcases mul_eq_zero.1 (show (1 - s) * (α a - α c') = 0 by linarith) with e | e
      exacts [Or.inl e, Or.inr (hα a ha c' hc hk (by linarith))]
    have eb : s = 0 ∨ b = d := by
      rcases mul_eq_zero.1 (show s * (α b - α d) = 0 by linarith) with e | e
      exacts [Or.inl e, Or.inr (hα b hb d hd (by omega) (by linarith))]
    rcases ea with e | rfl
    · obtain rfl : s = 1 := by linarith
      rcases eb with e' | rfl
      · exact absurd e' one_ne_zero
      · exact Or.inr ⟨b, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rcases eb with rfl | rfl
      · exact Or.inr ⟨a, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
  · set k := a.level with hk'
    rcases eq_or_lt_of_le (show k + 1 ≤ c'.level by omega) with hj | hj
    · -- the layers share the level `k + 1`
      have hd' := hup d hd (k + 1) (by omega)
      have ha' := hdown a ha (k + 1) (by omega)
      have e := congrArg (fun X => φ (k + 1) (X - c (k + 1))) h
      simp only [hl, hl', ← hj, map_sub, map_add, map_smul, hφ, smul_eq_mul, mul_zero,
        add_zero] at e hd' ha'
      rw [← hk'] at ha'
      have hA : (1 - s) *
          (φ (k + 1) (c k) - φ (k + 1) (c (k + 1)) + α a * φ (k + 1) (U k)) =
          t * (φ (k + 1) (c (k + 1 + 1)) - φ (k + 1) (c (k + 1)) +
            α d * φ (k + 1) (U (k + 1 + 1))) := by linear_combination e
      have h₁ : (1 - s) *
          (φ (k + 1) (c k) - φ (k + 1) (c (k + 1)) + α a * φ (k + 1) (U k)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.2]) ha'.le
      have h₂ := mul_nonneg ht.1 hd'.le
      obtain rfl : t = 0 :=
        (mul_eq_zero.1 (by linarith)).resolve_right hd'.ne'
      obtain rfl : s = 1 := by
        linarith [(mul_eq_zero.1 (show (1 - s) * _ = 0 by linarith)).resolve_right ha'.ne]
      refine ⟨rfl, rfl, hα b hb c' hc (by omega) ?_⟩
      simp only [hl, hl', ← hj, sub_self, zero_smul, zero_add, one_smul, sub_zero, add_zero,
        add_right_inj] at h
      have e0 : (α b - α c') • U (k + 1) = 0 := by rw [sub_smul, h, sub_self]
      have hU : U (k + 1) ≠ 0 := fun e => by
        have := (hind (k + 1) 1 0 0 (by simp [e])).1
        exact one_ne_zero this
      linarith [(smul_eq_zero.1 e0).resolve_right hU]
    · -- the layers are apart
      exfalso
      have e := congrArg G h
      simp only [map_add, map_smul, hG, smul_eq_mul] at e
      have h₁ := abs_le.1 (hG' a ha)
      have h₂ := abs_le.1 (hG' b hb)
      have h₃ := abs_le.1 (hG' c' hc)
      have h₄ := abs_le.1 (hG' d hd)
      have hj' : (k : ℝ) + 2 ≤ c'.level := by exact_mod_cast (show k + 2 ≤ c'.level by omega)
      have hb' : (b.level : ℝ) = k + 1 := by exact_mod_cast hl
      have hd'' : (d.level : ℝ) = c'.level + 1 := by exact_mod_cast hl'
      rw [hb', hd''] at e
      have hak : (a.level : ℝ) = k := by rw [hk']
      nlinarith [hs.1, hs.2, ht.1, ht.2,
        mul_le_mul_of_nonneg_left h₁.2 (sub_nonneg.2 hs.2), mul_le_mul_of_nonneg_left h₂.2 hs.1,
        mul_le_mul_of_nonneg_left h₃.1 (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left h₄.1 ht.1]

end Grid.Cubical
