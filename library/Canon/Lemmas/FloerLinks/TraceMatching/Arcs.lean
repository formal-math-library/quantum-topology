/-
The circles of coloured traces run along the columns over vertices.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Colourings
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamPairs

/-!
# Arcs of traces

In a coloured trace foam the circle sides of two pigments are the edges of the columns over the
vertices of the web at which one thin segment carries the one pigment and the other segment the
other.  Each such column is one path from the bottom to the top.

## Main definitions

* `FloerLinks.TraceMatching.columnArc`: the circle sides, pointing up.
* `FloerLinks.TraceMatching.IsCircleVertex`: the vertices under them.

## Main results

* `FloerLinks.TraceMatching.eqvGen_columnArc`: a column is one path.
* `FloerLinks.TraceMatching.isArcPairing_columnArc`: traces with one image of the vertices pair
  the points of the planes alike.
-/

open GlFoam GlFoam.Triangulation GlFoam.SlabFoam FloerLinks.Trace Set Filter Topology

namespace FloerLinks.TraceMatching

variable {Γ Γ' : PlaneWeb} {ψ : FoamCat.PlaneIsotopy} {W : FoamBetween Γ Γ'}
  (hW : polyhedron W.vertex = tracePoint ψ '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1))
  {N : ℕ} (y : Colouring N W.toFoam) (i j : Fin N)

/-- The circle sides of two pigments, pointing up. -/
def columnArc (a b : Trace.Space) : Prop :=
  ∃ u, y.IsCircleSide i j u ∧ edge W.vertex u = s(a, b) ∧ a.2 < b.2

/-- The vertices at which two segments separate the two pigments. -/
def IsCircleVertex (Γ : PlaneWeb) (γ : Fin Γ.numEdges → Finset (Fin N)) (i j : Fin N)
    (p : ℝ × ℝ) : Prop :=
  Γ.IsVertex p ∧ ∃ a b : Fin Γ.numEdges, (Γ.tail a = p ∨ Γ.head a = p) ∧
    (Γ.tail b = p ∨ Γ.head b = p) ∧ i ∈ γ a ∧ j ∉ γ a ∧ j ∈ γ b ∧ i ∉ γ b

variable {y i j}

omit hW in
/-- A vertex is an end of a segment. -/
theorem exists_end_of_isVertex {p : ℝ × ℝ} (hv : Γ.IsVertex p) :
    ∃ e, (Γ.tail e = p ∨ Γ.head e = p) ∧ p ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
  obtain ⟨e, he⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_eq (Nat.succ_pos 2) (hv : _ = 3).symm)
  refine ⟨e, (Finset.mem_filter.1 he).2, ?_⟩
  rcases (Finset.mem_filter.1 he).2 with h | h <;> rw [← h]
  exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

omit hW in
/-- Of two sets and their union two that separate two elements are the two sets. -/
theorem separated_of_union {α : Type*} [DecidableEq α] {S A B X Y : Finset α} (hS : S = A ∪ B)
    (hX : X = S ∨ X = A ∨ X = B) (hY : Y = S ∨ Y = A ∨ Y = B) {i j : α} (hiX : i ∈ X) (hjX : j ∉ X)
    (hjY : j ∈ Y) (hiY : i ∉ Y) : (i ∈ A ∧ j ∈ B) ∨ (j ∈ A ∧ i ∈ B) := by
  subst hS
  rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
    (try simp only [Finset.mem_union, not_or] at *) <;> tauto

include hW in
/-- The points of a thick side lie over vertices. -/
theorem exists_vertex_of_thick {u : Fin W.numTriangles × Fin 3} (hu : IsThick W.vertex W.prev u)
    (y : Colouring N W.toFoam) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ p z, Γ.IsVertex p ∧ z ∈ Icc (0 : ℝ) 1 ∧
      tail W.vertex u + θ • (head W.vertex u - tail W.vertex u) = tracePoint ψ (p, z) := by
  obtain ⟨p, z, hp, hz, hx⟩ := exists_param_point hW u θ ⟨hθ.1.le, hθ.2.le⟩
  refine ⟨p, z, ?_, hz, hx⟩
  by_contra hv
  obtain ⟨e, hpe⟩ := mem_iUnion.1 hp
  have hγ := W.isColouring_bottomPigments y
  obtain ⟨he₁, -, -⟩ := W.prev_of_binding u hu.1
  have hin : ∀ s' ∈ sidesAlong W.vertex u, traceColour hW hγ s'.1 = W.bottomPigments y e :=
    fun s' hs' => (colour_eq_of_mem hW hγ
      (hx ▸ IsSpatial.mem_hull_of_mem_sidesAlong hs' ⟨hθ.1.le, hθ.2.le⟩) hv hpe).symm
  obtain ⟨-, -, e₀, a, b, -, -, -, -, ha, hb, hd, hu₀, hcs, hc⟩ := exists_colours_of_thick hW hγ hu
  have hne : ∀ c, (W.bottomPigments y c).Nonempty := fun c =>
    Finset.card_pos.1 ((hγ.1 c).symm ▸ Γ.thickness_pos c)
  have heq : traceColour hW hγ (W.prev u).1 = traceColour hW hγ u.1 :=
    (hin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, he₁⟩)).trans
      (hin u (mem_sidesAlong_self u)).symm
  have hU := congrArg Finset.card hu₀
  rw [Finset.card_union_of_disjoint hd] at hU
  have pa := (hne a).card_pos
  have pb := (hne b).card_pos
  rcases hc with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;>
  · rw [hcs, h₁] at heq
    have := congrArg Finset.card heq
    omega

omit hW in
/-- The columns over different points are apart. -/
theorem eq_of_mem_columns {p q : ℝ × ℝ} {z z' : ℝ}
    (h : tracePoint ψ (p, z) = tracePoint ψ (q, z')) :
    p = q ∧ z = z' :=
  Prod.mk.inj (tracePoint_injective ψ h)

include hW in
/-- **A circle side runs along the column of a circle vertex.** -/
theorem exists_column {u : Fin W.numTriangles × Fin 3} (hu : y.IsCircleSide i j u) :
    ∃ p, IsCircleVertex Γ (W.bottomPigments y) i j p ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∃ z ∈ Icc (0 : ℝ) 1,
      tail W.vertex u + θ • (head W.vertex u - tail W.vertex u) = tracePoint ψ (p, z) := by
  classical
  have hγ := W.isColouring_bottomPigments y
  obtain ⟨p, z, e, a, b, hv, hz, hx, he, ha, hb, hd, hu₀, -, hc⟩ :=
    exists_colours_of_thick hW hγ hu.1
  have hpat : IsCircleVertex Γ (W.bottomPigments y) i j p := by
    have hi := hu.2
    simp only [pigments_eq hW y] at hi
    have dl : ∀ {x}, x ∈ W.bottomPigments y a → x ∉ W.bottomPigments y b := fun {x} h =>
      Finset.disjoint_left.1 hd h
    have dr : ∀ {x}, x ∈ W.bottomPigments y b → x ∉ W.bottomPigments y a := fun {x} h =>
      Finset.disjoint_right.1 hd h
    rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at hi <;>
      rcases hi with ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩
    exacts [⟨hv, a, b, ha, hb, k₁, dr k₂, k₂, dl k₁⟩, ⟨hv, b, a, hb, ha, k₂, dl k₁, k₁, dr k₂⟩,
      ⟨hv, b, a, hb, ha, k₁, dl k₂, k₂, dr k₁⟩, ⟨hv, a, b, ha, hb, k₂, dr k₁, k₁, dl k₂⟩]
  refine ⟨p, hpat, ?_⟩
  let f : ℝ → Trace.Space := fun θ => tail W.vertex u + θ • (head W.vertex u - tail W.vertex u)
  have hf : Continuous f := by fun_prop
  let col : ℝ × ℝ → Set Trace.Space := fun q => tracePoint ψ '' ({q} ×ˢ Icc (0 : ℝ) 1)
  have hcol : ∀ q, IsClosed (col q) := fun q =>
    (((isCompact_singleton).prod isCompact_Icc).image (continuous_tracePoint ψ)).isClosed
  have hmem : ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ q ∈ Γ.points, f θ ∈ col q := fun θ hθ => by
    obtain ⟨q, z, hq, hz, hx⟩ := exists_vertex_of_thick hW hu.1 y hθ
    obtain ⟨e', he', -⟩ := exists_end_of_isVertex hq
    refine ⟨q, ?_, (q, z), ⟨rfl, hz⟩, hx.symm⟩
    rw [PlaneWeb.points, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    exact he'.imp (fun h => ⟨e', Finset.mem_univ _, h⟩) fun h => ⟨e', Finset.mem_univ _, h⟩
  have hIoo : Ioo (0 : ℝ) 1 ⊆ f ⁻¹' col p := by
    intro θ hθ
    by_contra hne
    obtain ⟨q, hq, hfq⟩ := hmem θ hθ
    have hqp : q ≠ p := fun h => hne (h ▸ hfq : f θ ∈ col p)
    obtain ⟨η, hη, hηp, hηo⟩ := isPreconnected_closed_iff.1
      (isPreconnected_Ioo (a := (0 : ℝ)) (b := 1)) (f ⁻¹' col p)
      (⋃ r ∈ Γ.points.erase p, f ⁻¹' col r) ((hcol p).preimage hf)
      (isClosed_biUnion_finset fun r _ => (hcol r).preimage hf)
      (fun η hη => by
        obtain ⟨r, hr, hfr⟩ := hmem η hη
        rcases eq_or_ne r p with rfl | hrp
        exacts [Or.inl hfr, Or.inr (mem_iUnion₂.2 ⟨r, Finset.mem_erase.2 ⟨hrp, hr⟩, hfr⟩)])
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, (p, z), ⟨rfl, hz⟩, hx.symm⟩
      ⟨θ, hθ, mem_iUnion₂.2 ⟨q, Finset.mem_erase.2 ⟨hqp, hq⟩, hfq⟩⟩
    obtain ⟨r, hr, hfr⟩ := mem_iUnion₂.1 hηo
    obtain ⟨⟨p', z₁⟩, ⟨hp', -⟩, h₁⟩ := hηp
    obtain ⟨⟨r', z₂⟩, ⟨hr', -⟩, h₂⟩ := hfr
    exact (Finset.mem_erase.1 hr).1 (by
      rw [← mem_singleton_iff.1 hr', ← mem_singleton_iff.1 hp']
      exact (eq_of_mem_columns (h₂.trans h₁.symm)).1)
  have hIcc : Icc (0 : ℝ) 1 ⊆ f ⁻¹' col p := by
    rw [← closure_Ioo (zero_ne_one (α := ℝ))]
    exact ((hcol p).preimage hf).closure_subset_iff.2 hIoo
  intro θ hθ
  obtain ⟨⟨p', z'⟩, ⟨hp', hz'⟩, h'⟩ := hIcc hθ
  exact ⟨z', hz', mem_singleton_iff.1 hp' ▸ h'.symm⟩

include hW in
/-- The ends of an arc lie on one column, one above the other. -/
theorem exists_column_of_arc {a b : Trace.Space} (h : columnArc y i j a b) :
    ∃ p, IsCircleVertex Γ (W.bottomPigments y) i j p ∧ a = tracePoint ψ (p, a.2) ∧
      b = tracePoint ψ (p, b.2) ∧ a.2 ∈ Icc (0 : ℝ) 1 ∧ b.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨u, hu, he, -⟩ := h
  obtain ⟨p, hp, hon⟩ := exists_column hW hu
  have key : ∀ v, v = tail W.vertex u ∨ v = head W.vertex u →
      v = tracePoint ψ (p, v.2) ∧ v.2 ∈ Icc (0 : ℝ) 1 := by
    rintro v (rfl | rfl)
    · obtain ⟨z, hz, hx⟩ := hon 0 ⟨le_rfl, zero_le_one⟩
      rw [zero_smul, add_zero] at hx
      exact hx ▸ ⟨rfl, hz⟩
    · obtain ⟨z, hz, hx⟩ := hon 1 ⟨zero_le_one, le_rfl⟩
      rw [one_smul, add_sub_cancel] at hx
      exact hx ▸ ⟨rfl, hz⟩
  rcases Sym2.eq_iff.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨p, hp, (key a (Or.inl h₁.symm)).1, (key b (Or.inr h₂.symm)).1,
      (key a (Or.inl h₁.symm)).2, (key b (Or.inr h₂.symm)).2⟩
  · exact ⟨p, hp, (key a (Or.inr h₂.symm)).1, (key b (Or.inl h₁.symm)).1,
      (key a (Or.inr h₂.symm)).2, (key b (Or.inl h₁.symm)).2⟩

include hW in
/-- The circle sides run along the arcs. -/
theorem hasArcs_columnArc : HasArcs (W := W.toSlab) y i j (columnArc y i j) := by
  refine ⟨fun u hu => ?_, fun a b ⟨u, hu, he, _⟩ => ⟨u, hu, he⟩⟩
  obtain ⟨p, -, hon⟩ := exists_column hW (y := y) hu
  obtain ⟨z₀, -, h₀⟩ := hon 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨z₁, -, h₁⟩ := hon 1 ⟨zero_le_one, le_rfl⟩
  rw [zero_smul, add_zero] at h₀
  rw [one_smul, add_sub_cancel] at h₁
  have hne : tail W.vertex u ≠ head W.vertex u := fun h =>
    (IsSpatial.of_isEmbedded W.embedded).edge_ne_zero u (sub_eq_zero.2 h.symm)
  have hz : z₀ ≠ z₁ := fun h => hne (by rw [h₀, h₁, h])
  have h₀' : (tail W.vertex u).2 = z₀ := by rw [h₀]; rfl
  have h₁' : (head W.vertex u).2 = z₁ := by rw [h₁]; rfl
  rcases hz.lt_or_gt with hlt | hlt
  · exact ⟨_, _, ⟨u, hu, rfl, by rw [h₀', h₁']; exact hlt⟩, rfl⟩
  · exact ⟨_, _, ⟨u, hu, Sym2.eq_swap, by rw [h₀', h₁']; exact hlt⟩, Sym2.eq_swap⟩

include hW in
/-- Two arcs on one column with heights in common are one. -/
theorem arc_eq_of_overlap {a b a' b' : Trace.Space} (h : columnArc y i j a b)
    (h' : columnArc y i j a' b') {z : ℝ} (hz : z ∈ Ioo a.2 b.2) (hz' : z ∈ Ioo a'.2 b'.2)
    {p : ℝ × ℝ} (ha : a = tracePoint ψ (p, a.2)) (ha' : a' = tracePoint ψ (p, a'.2)) :
    a = a' ∧ b = b' := by
  have key : ∀ {a b : Trace.Space}, columnArc y i j a b → a = tracePoint ψ (p, a.2) →
      z ∈ Ioo a.2 b.2 → ∃ u, edge W.vertex u = s(a, b) ∧ ∃ θ ∈ Ioo (0 : ℝ) 1,
        tail W.vertex u + θ • (head W.vertex u - tail W.vertex u) = tracePoint ψ (p, z) := by
    rintro a b ⟨u, hu, he, hlt⟩ ha hz
    obtain ⟨q, -, hon⟩ := exists_column hW hu
    set θ₀ := (z - a.2) / (b.2 - a.2)
    have hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (sub_pos.2 hz.1) (sub_pos.2 hlt),
      (div_lt_one (sub_pos.2 hlt)).2 (by linarith [hz.2])⟩
    obtain ⟨θ, hθ, hpt, hta⟩ : ∃ θ ∈ Ioo (0 : ℝ) 1,
        (tail W.vertex u + θ • (head W.vertex u - tail W.vertex u)).2 = z ∧
          ∃ η ∈ Icc (0 : ℝ) 1, tail W.vertex u + η • (head W.vertex u - tail W.vertex u) = a := by
      have hb : (b.2 - a.2) ≠ 0 := (sub_pos.2 hlt).ne'
      rcases Sym2.eq_iff.1 he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · refine ⟨θ₀, hθ₀, ?_, 0, ⟨le_rfl, zero_le_one⟩, by simp [e₁]⟩
        simp [e₁, e₂, θ₀]
        field_simp
        ring
      · refine ⟨1 - θ₀, ⟨by linarith [hθ₀.2], by linarith [hθ₀.1]⟩, ?_, 1,
          ⟨zero_le_one, le_rfl⟩, by simp [e₂]⟩
        simp [e₁, e₂, θ₀]
        field_simp
        ring
    obtain ⟨η, hη, hηa⟩ := hta
    obtain ⟨z₁, -, hx₁⟩ := hon η hη
    obtain ⟨z₂, -, hx₂⟩ := hon θ ⟨hθ.1.le, hθ.2.le⟩
    obtain ⟨rfl, -⟩ := eq_of_mem_columns (hx₁.symm.trans (hηa.trans ha))
    refine ⟨u, he, θ, hθ, ?_⟩
    rw [hx₂] at hpt ⊢
    rw [show z₂ = z from hpt]
  obtain ⟨u, he, θ, hθ, hx⟩ := key h ha hz
  obtain ⟨u', he', θ', hθ', hx'⟩ := key h' ha' hz'
  have := edge_eq_of_param_eq (.of_isEmbedded W.embedded) hθ hθ' (hx.trans hx'.symm)
  rw [he, he'] at this
  obtain ⟨-, -, -, hlt⟩ := h
  obtain ⟨-, -, -, hlt'⟩ := h'
  rcases Sym2.eq_iff.1 this with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact ⟨e₁, e₂⟩
  · rw [e₁, e₂] at hlt
    exact absurd hlt' hlt.not_gt

include hW in
/-- A point of a circle column that is no vertex of the foam lies inside a circle side. -/
theorem exists_side_of_mem_column {p : ℝ × ℝ} (hp : IsCircleVertex Γ (W.bottomPigments y) i j p)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hv : tracePoint ψ (p, z) ∉ points W.vertex) :
    ∃ a b, columnArc y i j a b ∧ tracePoint ψ (p, z) ∈ segment ℝ a b := by
  classical
  have h := IsSpatial.of_isEmbedded W.embedded
  have hγ := W.isColouring_bottomPigments y
  obtain ⟨hvert, a, b, ha, hb, hia, hja, hjb, hib⟩ := hp
  obtain ⟨e₀, he₀, hpe₀⟩ := exists_end_of_isVertex hvert
  have hP : tracePoint ψ (p, z) ∈ polyhedron W.vertex := by
    rw [hW]
    exact ⟨(p, z), ⟨mem_iUnion.2 ⟨e₀, hpe₀⟩, hz⟩, rfl⟩
  rcases IsSpatial.exists_weights_or_side hP hv with ⟨t, w, hw₀, hw, hwx⟩ | ⟨s, θ, hθ, hx⟩
  · exact absurd hvert (not_isVertex_of_mem_inner hW ⟨w, hw₀, hw, hwx⟩)
  obtain ⟨hbind, -⟩ := exists_colours_of_side hW hγ hθ hvert hz hx
  obtain ⟨u, hue, hu⟩ : ∃ u, edge W.vertex u = edge W.vertex s ∧ IsThick W.vertex W.prev u := by
    obtain ⟨e₁, -, -⟩ := W.prev_of_binding s hbind
    have hb₁ : IsBinding W.vertex (W.prev s) := by
      rw [Triangulation.IsBinding, sidesAlong_eq_of_mem (Finset.mem_filter.2
        ⟨Finset.mem_univ _, e₁⟩ : W.prev s ∈ sidesAlong W.vertex s)]
      exact hbind
    rcases W.exists_thick s hbind with k | k | k
    exacts [⟨s, rfl, k⟩, ⟨_, e₁, k⟩, ⟨_, (W.prev_of_binding _ hb₁).1.trans e₁, k⟩]
  obtain ⟨q, -, e, a', b', -, -, -, -, -, -, hd, hu₀, hcs, hc⟩ := exists_colours_of_thick hW hγ hu
  obtain ⟨hu₁, -, h3⟩ := W.prev_of_binding u hu.1
  have hleg : ∀ c, (Γ.tail c = p ∨ Γ.head c = p) →
      W.bottomPigments y c = W.bottomPigments y e ∨ W.bottomPigments y c = W.bottomPigments y a' ∨
        W.bottomPigments y c = W.bottomPigments y b' := by
    intro c hc'
    have hpc : p ∈ segment ℝ (Γ.tail c) (Γ.head c) := by
      rcases hc' with h | h <;> rw [← h]
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    obtain ⟨t, ht, hcol⟩ := exists_triangle_of_leg hW hγ hpc hz
    obtain ⟨s', hs', rfl⟩ := h.exists_side_of_mem hθ (t := t) (hx ▸ ht)
    have hs'u : s' ∈ sidesAlong W.vertex u := Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs').2.trans hue.symm⟩
    have hall : s' = u ∨ s' = W.prev u ∨ s' = W.prev (W.prev u) := by
      have hb₁ : IsBinding W.vertex (W.prev u) := by
        rw [Triangulation.IsBinding, sidesAlong_eq_of_mem (Finset.mem_filter.2
          ⟨Finset.mem_univ _, hu₁⟩ : W.prev u ∈ sidesAlong W.vertex u)]
        exact hu.1
      obtain ⟨hu₂, hn₂, -⟩ := W.prev_of_binding _ hb₁
      have hn₃ : W.prev (W.prev u) ≠ u := fun h =>
        (W.prev_of_binding u hu.1).2.1 ((congrArg W.prev h).symm.trans h3)
      have hset : ({u, W.prev u, W.prev (W.prev u)} : Finset _) = sidesAlong W.vertex u := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · simp [Finset.insert_subset_iff, Triangulation.sidesAlong, hu₁, hu₂.trans hu₁]
        · rw [show (sidesAlong W.vertex u).card = 3 from hu.1]
          exact (Finset.card_eq_three.2
            ⟨_, _, _, (W.prev_of_binding u hu.1).2.1.symm, hn₃.symm, hn₂.symm, rfl⟩).ge
      rw [← hset] at hs'u
      simpa using hs'u
    rcases hall with rfl | rfl | rfl
    · exact Or.inl (hcol.symm.trans hcs)
    · rcases hc with ⟨k, -⟩ | ⟨k, -⟩
      exacts [Or.inr (Or.inl (hcol.symm.trans k)), Or.inr (Or.inr (hcol.symm.trans k))]
    · rcases hc with ⟨-, k⟩ | ⟨-, k⟩
      exacts [Or.inr (Or.inr (hcol.symm.trans k)), Or.inr (Or.inl (hcol.symm.trans k))]
  have hcircle : y.IsCircleSide i j u := by
    refine ⟨hu, ?_⟩
    rw [pigments_eq hW y, pigments_eq hW y]
    have hpair : (i ∈ W.bottomPigments y a' ∧ j ∈ W.bottomPigments y b') ∨
        (j ∈ W.bottomPigments y a' ∧ i ∈ W.bottomPigments y b') :=
      separated_of_union hu₀ (hleg a ha) (hleg b hb) hia hja hjb hib
    rcases hc with ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩ <;> rw [k₁, k₂]
    · exact hpair
    · exact hpair.elim (fun k => Or.inr ⟨k.2, k.1⟩) fun k => Or.inl ⟨k.2, k.1⟩
  obtain ⟨a₁, b₁, harc, he'⟩ := (hasArcs_columnArc hW).1 u hcircle
  refine ⟨a₁, b₁, harc, ?_⟩
  rw [← hx]
  have hseg : tail W.vertex s + θ • (head W.vertex s - tail W.vertex s) ∈
      segment ℝ (tail W.vertex s) (head W.vertex s) := by
    rw [segment_eq_image']
    exact ⟨θ, ⟨hθ.1.le, hθ.2.le⟩, rfl⟩
  rcases Sym2.eq_iff.1 (he'.symm.trans hue) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [e₁, e₂]; exact hseg
  · rw [e₁, e₂, segment_symm]; exact hseg

include hW in
/-- **A column is one path**, through all its arcs. -/
theorem eqvGen_columnArc {p : ℝ × ℝ} (hp : IsCircleVertex Γ (W.bottomPigments y) i j p) :
    Relation.EqvGen (columnArc y i j) ((p, 0) : Trace.Space) (ψ.toFun 1 p, 1) ∧
      ∀ a b, columnArc y i j a b → a = tracePoint ψ (p, a.2) →
        Relation.EqvGen (columnArc y i j) ((p, 0) : Trace.Space) a := by
  classical
  let J : ℝ → Trace.Space := fun z => tracePoint ψ (p, z)
  have hJ : Continuous J := (continuous_tracePoint ψ).comp (by fun_prop)
  let C : ({x : Trace.Space × Trace.Space // columnArc y i j x.1 x.2}) → Set ℝ :=
    fun x => J ⁻¹' segment ℝ x.1.1 x.1.2
  have hfin : Finite {x : Trace.Space × Trace.Space // columnArc y i j x.1 x.2} := by
    have : {x : Trace.Space × Trace.Space | columnArc y i j x.1 x.2}.Finite := by
      refine ((points W.vertex).finite_toSet.prod (points W.vertex).finite_toSet).subset ?_
      rintro ⟨a, b⟩ ⟨u, -, he, -⟩
      have hm : ∀ v, v = tail W.vertex u ∨ v = head W.vertex u → v ∈ points W.vertex := by
        rintro v (rfl | rfl)
        exacts [Finset.mem_image.2 ⟨(u.1, u.2), Finset.mem_univ _, rfl⟩,
          Finset.mem_image.2 ⟨(u.1, u.2 + 1), Finset.mem_univ _, rfl⟩]
      rcases Sym2.eq_iff.1 he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      exacts [⟨hm a (Or.inl e₁.symm), hm b (Or.inr e₂.symm)⟩,
        ⟨hm a (Or.inr e₂.symm), hm b (Or.inl e₁.symm)⟩]
    exact this.to_subtype
  have hCcl : ∀ x, IsClosed (C x) := fun x => by
    refine IsClosed.preimage hJ ?_
    rw [segment_eq_image']
    exact ((isCompact_Icc.image (by fun_prop))).isClosed
  -- the arcs cover the column
  have hcover : ∀ z ∈ Icc (0 : ℝ) 1, ∃ x, z ∈ C x := by
    intro z hz
    have hbad : {w : ℝ | J w ∈ points W.vertex}.Finite :=
      (points W.vertex).finite_toSet.preimage fun a _ b _ h => (eq_of_mem_columns h).2
    have hU : IsClosed (⋃ x, C x) := isClosed_iUnion_of_finite hCcl
    suffices z ∈ ⋃ x, C x from mem_iUnion.1 this
    refine hU.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨w, hw, hwb⟩ := ((Ioo_infinite (show max 0 (z - ε) < min 1 (z + ε) from
      max_lt (lt_min zero_lt_one (by linarith [hz.1])) (lt_min (by linarith [hz.2])
        (by linarith)))).sdiff hbad).nonempty
    obtain ⟨h₁, h₂⟩ := max_lt_iff.1 hw.1
    obtain ⟨h₃, h₄⟩ := lt_min_iff.1 hw.2
    obtain ⟨a, b, hab, hmem⟩ := exists_side_of_mem_column hW hp ⟨h₁.le, h₃.le⟩ hwb
    exact ⟨w, mem_iUnion.2 ⟨⟨(a, b), hab⟩, hmem⟩, by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith⟩
  -- arcs on this column
  have hon : ∀ x : {x : Trace.Space × Trace.Space // columnArc y i j x.1 x.2}, ∀ z, z ∈ C x →
      x.1.1 = J x.1.1.2 ∧ x.1.2 = J x.1.2.2 ∧ z ∈ Icc x.1.1.2 x.1.2.2 := by
    rintro ⟨⟨a, b⟩, hab⟩ z hz
    obtain ⟨q, -, ha, hb, -, -⟩ := exists_column_of_arc hW hab
    obtain ⟨u, hu, he, hlt⟩ := hab
    obtain ⟨q', -, hon'⟩ := exists_column hW hu
    simp only [C, mem_preimage, segment_eq_image'] at hz
    obtain ⟨θ, hθ, hx⟩ := hz
    obtain ⟨η, hη, hη'⟩ : ∃ η ∈ Icc (0 : ℝ) 1,
        tail W.vertex u + η • (head W.vertex u - tail W.vertex u) = J z := by
      rcases Sym2.eq_iff.1 he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact ⟨θ, hθ, by rw [e₁, e₂]; exact hx⟩
      · refine ⟨1 - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
        rw [e₁, e₂, ← hx]
        module
    obtain ⟨z', -, hz'⟩ := hon' η hη
    obtain ⟨rfl, -⟩ := eq_of_mem_columns (hη'.symm.trans hz')
    obtain ⟨η₀, hη₀, hηa⟩ : ∃ η ∈ Icc (0 : ℝ) 1,
        tail W.vertex u + η • (head W.vertex u - tail W.vertex u) = a := by
      rcases Sym2.eq_iff.1 he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      exacts [⟨0, ⟨le_rfl, zero_le_one⟩, by simp [e₁]⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [e₂]⟩]
    obtain ⟨z₀, -, hz₀⟩ := hon' η₀ hη₀
    obtain ⟨rfl, -⟩ := eq_of_mem_columns (ha.symm.trans (hηa.symm.trans hz₀))
    refine ⟨ha, hb, ?_⟩
    have := congrArg Prod.snd hx
    simp [J, tracePoint] at this
    constructor <;> nlinarith [hθ.1, hθ.2]
  -- arcs that meet are joined
  have hmeet : ∀ x x', (C x ∩ C x').Nonempty →
      Relation.EqvGen (columnArc y i j) x.1.1 x'.1.1 := by
    rintro x x' ⟨z, hz, hz'⟩
    obtain ⟨ha, hb, hm⟩ := hon x z hz
    obtain ⟨ha', hb', hm'⟩ := hon x' z hz'
    have r := Relation.EqvGen.rel _ _ x.2
    have r' := Relation.EqvGen.rel _ _ x'.2
    rcases eq_or_lt_of_le hm.1 with e₁ | l₁ <;> rcases eq_or_lt_of_le hm'.1 with e₁' | l₁'
    · rw [ha, ha', e₁, e₁']
      exact .refl _
    · rcases eq_or_lt_of_le hm'.2 with e₂' | l₂'
      · refine Relation.EqvGen.trans _ x'.1.2 _ ?_ (r'.symm _ _)
        rw [ha, hb', e₁, ← e₂']
        exact .refl _
      · exfalso
        obtain ⟨w, hw⟩ := exists_between (lt_min x.2.choose_spec.2.2
          (show x.1.1.2 < x'.1.2.2 by rw [e₁]; exact l₂'))
        have := arc_eq_of_overlap hW x.2 x'.2 (z := w) ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
          ⟨by linarith [hw.1], hw.2.trans_le (min_le_right _ _)⟩ ha ha'
        rw [this.1] at e₁
        linarith
    · rcases eq_or_lt_of_le hm.2 with e₂ | l₂
      · refine Relation.EqvGen.trans _ x.1.2 _ r ?_
        rw [hb, ha', ← e₂, e₁']
        exact .refl _
      · exfalso
        obtain ⟨w, hw⟩ := exists_between (lt_min x'.2.choose_spec.2.2
          (show x'.1.1.2 < x.1.2.2 by rw [e₁']; exact l₂))
        have := arc_eq_of_overlap hW x.2 x'.2 (z := w)
          ⟨by linarith [hw.1], hw.2.trans_le (min_le_right _ _)⟩
          ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩ ha ha'
        rw [← this.1] at e₁'
        linarith
    · rcases eq_or_lt_of_le hm.2 with e₂ | l₂ <;> rcases eq_or_lt_of_le hm'.2 with e₂' | l₂'
      · refine Relation.EqvGen.trans _ x.1.2 _ r (Relation.EqvGen.trans _ x'.1.2 _ ?_ (r'.symm _ _))
        rw [hb, hb', ← e₂, ← e₂']
        exact .refl _
      all_goals
        obtain ⟨w, hw⟩ := exists_between
          (show max x.1.1.2 x'.1.1.2 < min x.1.2.2 x'.1.2.2 from
            max_lt (lt_min x.2.choose_spec.2.2 (l₁.trans_le hm'.2))
              (lt_min (l₁'.trans_le hm.2) x'.2.choose_spec.2.2))
        obtain ⟨w₁, w₂⟩ := max_lt_iff.1 hw.1
        obtain ⟨w₃, w₄⟩ := lt_min_iff.1 hw.2
        rw [(arc_eq_of_overlap hW x.2 x'.2 ⟨w₁, w₃⟩ ⟨w₂, w₄⟩ ha ha').1]
        exact .refl _
  obtain ⟨x₀, hx₀⟩ := hcover 0 ⟨le_rfl, zero_le_one⟩
  have hstart : x₀.1.1 = ((p, 0) : Trace.Space) := by
    obtain ⟨ha, -, hm⟩ := hon x₀ 0 hx₀
    obtain ⟨-, -, -, -, h0, -⟩ := exists_column_of_arc hW x₀.2
    rw [ha, show x₀.1.1.2 = 0 from le_antisymm hm.1 h0.1]
    exact Prod.ext (ψ.2.2 p) rfl
  have hall : ∀ x, ∀ z ∈ Icc (0 : ℝ) 1, z ∈ C x →
      Relation.EqvGen (columnArc y i j) x₀.1.1 x.1.1 := by
    intro x z hz hzx
    by_contra hne
    let S : Set {x : Trace.Space × Trace.Space // columnArc y i j x.1 x.2} :=
      {x' | Relation.EqvGen (columnArc y i j) x₀.1.1 x'.1.1}
    obtain ⟨w, -, hwA, hwB⟩ := isPreconnected_closed_iff.1
      (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) (⋃ x ∈ S, C x) (⋃ x ∈ Sᶜ, C x)
      ((Set.toFinite _).isClosed_biUnion fun x _ => hCcl x)
      ((Set.toFinite _).isClosed_biUnion fun x _ => hCcl x)
      (fun w hw => by
        obtain ⟨x, hx⟩ := hcover w hw
        exact (em (x ∈ S)).imp (fun h => mem_iUnion₂.2 ⟨x, h, hx⟩)
          fun h => mem_iUnion₂.2 ⟨x, h, hx⟩)
      ⟨0, ⟨le_rfl, zero_le_one⟩, mem_iUnion₂.2 ⟨x₀, Relation.EqvGen.refl x₀.1.1, hx₀⟩⟩
      ⟨z, hz, mem_iUnion₂.2 ⟨x, hne, hzx⟩⟩
    obtain ⟨x₁, hx₁, hwx₁⟩ := mem_iUnion₂.1 hwA
    obtain ⟨x₂, hx₂, hwx₂⟩ := mem_iUnion₂.1 hwB
    exact hx₂ ((hx₁ : Relation.EqvGen _ _ _).trans _ _ _ (hmeet x₁ x₂ ⟨w, hwx₁, hwx₂⟩))
  obtain ⟨x₁, hx₁⟩ := hcover 1 ⟨zero_le_one, le_rfl⟩
  have hend : x₁.1.2 = ((ψ.toFun 1 p, 1) : Trace.Space) := by
    obtain ⟨-, hb, hm⟩ := hon x₁ 1 hx₁
    obtain ⟨-, -, -, -, -, h1⟩ := exists_column_of_arc hW x₁.2
    rw [hb, show x₁.1.2.2 = 1 from le_antisymm h1.2 hm.2]
    rfl
  refine ⟨?_, fun a b hab ha => ?_⟩
  · rw [← hstart, ← hend]
    exact (hall x₁ 1 ⟨zero_le_one, le_rfl⟩ hx₁).trans _ _ _ (.rel _ _ x₁.2)
  · obtain ⟨-, -, -, -, ia, -⟩ := exists_column_of_arc hW hab
    rw [← hstart]
    refine hall ⟨(a, b), hab⟩ a.2 ia ?_
    show tracePoint ψ (p, a.2) ∈ segment ℝ a b
    rw [← ha]
    exact left_mem_segment ℝ _ _

include hW in
/-- Joined points lie on one column of a circle vertex. -/
theorem eq_or_column_of_eqvGen {v w : Trace.Space}
    (h : Relation.EqvGen (columnArc y i j) v w) : v = w ∨
      ∃ p, IsCircleVertex Γ (W.bottomPigments y) i j p ∧ v = tracePoint ψ (p, v.2) ∧
        w = tracePoint ψ (p, w.2) ∧ v.2 ∈ Icc (0 : ℝ) 1 ∧ w.2 ∈ Icc (0 : ℝ) 1 := by
  induction h with
  | rel a b h => exact Or.inr (exists_column_of_arc hW h)
  | refl a => exact Or.inl rfl
  | symm a b _ ih =>
    exact ih.imp Eq.symm fun ⟨p, hp, ha, hb, ha', hb'⟩ => ⟨p, hp, hb, ha, hb', ha'⟩
  | trans a b c _ _ ih ih' =>
    rcases ih with rfl | ⟨p, hp, ha, hb, ha', hb'⟩
    · exact ih'
    rcases ih' with rfl | ⟨q, -, hb₁, hc, -, hc'⟩
    · exact Or.inr ⟨p, hp, ha, hb, ha', hb'⟩
    · obtain ⟨rfl, -⟩ := eq_of_mem_columns (hb.symm.trans hb₁)
      exact Or.inr ⟨p, hp, ha, hc, ha', hc'⟩

/-- **Traces with one image of the vertices pair the points of the planes alike.** -/
theorem isArcPairing_columnArc {ψ' : FoamCat.PlaneIsotopy} {W' : FoamBetween Γ Γ'}
    (hW : polyhedron W.vertex = tracePoint ψ '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1))
    (hW' : polyhedron W'.vertex = tracePoint ψ' '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1))
    {y' : Colouring N W'.toFoam} (hy : W'.bottomPigments y' = W.bottomPigments y)
    (hend : ∀ p, Γ.IsVertex p → ψ.toFun 1 p = ψ'.toFun 1 p) :
    IsArcPairing (columnArc y i j) (columnArc y' i j) := by
  have uniq : ∀ {χ : FoamCat.PlaneIsotopy} {V : FoamBetween Γ Γ'} {z : Colouring N V.toFoam},
      polyhedron V.vertex = tracePoint χ '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1) →
      ∀ a b a' b' v, columnArc z i j a b → columnArc z i j a' b' → IsOutside v →
        (v = a ∨ v = b) → (v = a' ∨ v = b') → a = a' ∧ b = b' := by
    intro χ V z hV a b a' b' v h h' hv hva hva'
    obtain ⟨p, -, ha, hb, ia, ib⟩ := exists_column_of_arc hV h
    obtain ⟨p', -, ha', hb', ia', ib'⟩ := exists_column_of_arc hV h'
    have hlt := h.choose_spec.2.2
    have hlt' := h'.choose_spec.2.2
    obtain rfl : p = p' := by
      rcases hva with rfl | rfl <;> rcases hva' with e | e
      exacts [(eq_of_mem_columns (ha.symm.trans (e.trans ha'))).1,
        (eq_of_mem_columns (ha.symm.trans (e.trans hb'))).1,
        (eq_of_mem_columns (hb.symm.trans (e.trans ha'))).1,
        (eq_of_mem_columns (hb.symm.trans (e.trans hb'))).1]
    have hmm : max a.2 a'.2 < min b.2 b'.2 := by
      rcases hva with rfl | rfl <;> rcases hva' with e | e
      · exact max_lt (lt_min hlt (by rw [e]; exact hlt'))
          (lt_min (by rw [← e]; exact hlt) hlt')
      · rcases hv with k | k
        · rw [e] at k; linarith [ia'.1]
        · linarith [ib.2]
      · rcases hv with k | k
        · linarith [ia.1]
        · rw [e] at k; linarith [ib'.2]
      · exact max_lt (lt_min hlt (by rw [← e]; exact hlt))
          (lt_min (by rw [e]; exact hlt') hlt')
    obtain ⟨w, hw⟩ := exists_between hmm
    exact arc_eq_of_overlap hV h h' ⟨(le_max_left _ _).trans_lt hw.1,
      hw.2.trans_le (min_le_left _ _)⟩ ⟨(le_max_right _ _).trans_lt hw.1,
      hw.2.trans_le (min_le_right _ _)⟩ ha ha'
  have exit : ∀ {χ : FoamCat.PlaneIsotopy} {V : FoamBetween Γ Γ'} {z : Colouring N V.toFoam},
      polyhedron V.vertex = tracePoint χ '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1) →
      ∀ a b, columnArc z i j a b → ∃ w, IsOutside w ∧ Relation.EqvGen (columnArc z i j) a w := by
    intro χ V z hV a b h
    obtain ⟨p, hp, ha, -, -, -⟩ := exists_column_of_arc hV h
    exact ⟨(p, 0), Or.inl le_rfl, ((eqvGen_columnArc hV hp).2 a b h ha).symm _ _⟩
  have same : ∀ {χ χ' : FoamCat.PlaneIsotopy} {V V' : FoamBetween Γ Γ'}
      {z : Colouring N V.toFoam} {z' : Colouring N V'.toFoam},
      polyhedron V.vertex = tracePoint χ '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1) →
      polyhedron V'.vertex = tracePoint χ' '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1) →
      V'.bottomPigments z' = V.bottomPigments z →
      (∀ p, Γ.IsVertex p → χ.toFun 1 p = χ'.toFun 1 p) → ∀ v w, IsOutside v → IsOutside w →
        Relation.EqvGen (columnArc z i j) v w → Relation.EqvGen (columnArc z' i j) v w := by
    intro χ χ' V V' z z' hV hV' hz he v w hv hw hvw
    rcases eq_or_column_of_eqvGen hV hvw with rfl | ⟨p, hp, hv₁, hw₁, iv, iw⟩
    · exact .refl _
    have key := (eqvGen_columnArc hV' (hz.symm ▸ hp : IsCircleVertex Γ _ i j p)).1
    rw [← he p hp.1] at key
    have pos : ∀ u : Trace.Space, IsOutside u → u = tracePoint χ (p, u.2) →
        u.2 ∈ Icc (0 : ℝ) 1 → u = ((p, 0) : Trace.Space) ∨ u = (χ.toFun 1 p, 1) := by
      intro u hu hu' iu
      rcases hu with k | k
      · exact Or.inl (by rw [hu', le_antisymm k iu.1]; exact Prod.ext (χ.2.2 p) rfl)
      · exact Or.inr (by rw [hu', le_antisymm iu.2 k]; rfl)
    rcases pos v hv hv₁ iv with rfl | rfl <;> rcases pos w hw hw₁ iw with rfl | rfl
    exacts [.refl _, key, key.symm _ _, .refl _]
  exact ⟨uniq hW, uniq hW', exit hW, exit hW', fun v w hv hw =>
    ⟨same hW hW' hy hend v w hv hw,
      same hW' hW hy.symm (fun p hp => (hend p hp).symm) v w hv hw⟩⟩

end FloerLinks.TraceMatching
