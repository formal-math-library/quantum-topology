/-
Stars carried to another triangulation by a map of their points.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.FanEdges
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.SameStar

/-!
# Carried stars

When the triangles at two vertices correspond by a map of points that is injective on the first
star and keeps the cyclic orders about its edges, the edges keep their kinds and the two laws of a
foam are kept.

## Main definitions

* `Surroundings.IsStarMap`: the star of a vertex is carried.
* `Surroundings.IsLawfulAt`: edges and laws at a vertex.

## Main results

* `Surroundings.IsStarMap.edgeShape`: the edges keep their kinds.
* `Surroundings.IsStarMap.laws`: the two laws are kept.
* `Surroundings.IsStarMap.isLawfulAt`: the image of a vertex off the planes is lawful.
-/

noncomputable section

open GlFoam GlFoam.Triangulation Set

namespace FloerLinks.TangleMaps.Surroundings

open LinkCorners

variable {T T' : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}
  {vertex' : Fin T' → Fin 3 → (ℝ × ℝ) × ℝ} {label : Fin T → ℕ} {label' : Fin T' → ℕ}
  {φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} {v : (ℝ × ℝ) × ℝ}

/-- The triangles at `v` go, point by point and with their labels, to all those at the image, in
the same cyclic orders about the edges. -/
structure IsStarMap (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ)
    (vertex' : Fin T' → Fin 3 → (ℝ × ℝ) × ℝ) (label : Fin T → ℕ) (label' : Fin T' → ℕ)
    (φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (v : (ℝ × ℝ) × ℝ) : Prop where
  /-- The triangles of the first have distinct vertices. -/
  injective : ∀ t, Function.Injective (vertex t)
  /-- The first has one triangle on three points. -/
  triangle_injective : Function.Injective fun t => Finset.univ.image (vertex t)
  /-- The second has one triangle on three points. -/
  triangle_injective' : Function.Injective fun t => Finset.univ.image (vertex' t)
  /-- The map is injective on the star. -/
  injOn : InjOn φ {w | ∃ t, v ∈ range (vertex t) ∧ w ∈ range (vertex t)}
  /-- Every triangle at the vertex is carried. -/
  exists_image : ∀ t, v ∈ range (vertex t) →
    ∃ t', (∀ k, vertex' t' k = φ (vertex t k)) ∧ label' t' = label t
  /-- Every triangle at the image is reached. -/
  exists_preimage : ∀ t', φ v ∈ range (vertex' t') →
    ∃ t, v ∈ range (vertex t) ∧ ∀ k, vertex' t' k = φ (vertex t k)
  /-- Three triangles at an edge keep their order. -/
  order : ∀ (t : Fin 3 → Fin T) (w : (ℝ × ℝ) × ℝ) (p : Fin 3 → (ℝ × ℝ) × ℝ),
    (∀ i, range (vertex (t i)) = {v, w, p i}) →
    RightHandOrder (w - v) (p 0 - v) (p 1 - v) (p 2 - v) →
      RightHandOrder (φ w - φ v) (φ (p 0) - φ v) (φ (p 1) - φ v) (φ (p 2) - φ v)

namespace IsStarMap

/-- The points of the star. -/
theorem mem_star {t : Fin T} (ht : v ∈ range (vertex t)) (k : Fin 3) :
    vertex t k ∈ {w | ∃ t, v ∈ range (vertex t) ∧ w ∈ range (vertex t)} :=
  ⟨t, ht, mem_range_self k⟩

variable (M : IsStarMap vertex vertex' label label' φ v)
include M

/-- The carried triangle is one. -/
theorem eq_of_image {t' u' : Fin T'} {t : Fin T} (h : ∀ k, vertex' t' k = φ (vertex t k))
    (h' : ∀ k, vertex' u' k = φ (vertex t k)) : t' = u' :=
  M.triangle_injective' (Finset.image_congr fun k _ => (h k).trans (h' k).symm)

/-- The carried triangle comes from one. -/
theorem eq_of_preimage {t' : Fin T'} {t u : Fin T} (ht : v ∈ range (vertex t))
    (hu : v ∈ range (vertex u)) (h : ∀ k, vertex' t' k = φ (vertex t k))
    (h' : ∀ k, vertex' t' k = φ (vertex u k)) : t = u :=
  M.triangle_injective (Finset.image_congr fun k _ =>
    M.injOn (mem_star ht k) (mem_star hu k) ((h k).symm.trans (h' k)))

/-- The sides along a carried edge are the carried ones. -/
theorem exists_side {s : Fin T × Fin 3} (hs : v ∈ edge vertex s) {t' : Fin T'}
    (ht' : ∀ k, vertex' t' k = φ (vertex s.1 k)) {y : Fin T' × Fin 3}
    (hy : edge vertex' y = edge vertex' (t', s.2)) :
    ∃ x, edge vertex x = edge vertex s ∧ x.2 = y.2 ∧ ∀ k, vertex' y.1 k = φ (vertex x.1 k) := by
  have hed : edge vertex' (t', s.2) = (edge vertex s).map φ := by
    simp [edge, tail, head, ht']
  have hvs : v ∈ range (vertex s.1) := by
    obtain ⟨h₁, h₂⟩ := ends_mem_range (vertex := vertex) s
    exact (Sym2.mem_iff.1 hs).elim (fun e => e ▸ h₁) fun e => e ▸ h₂
  have hvy : φ v ∈ range (vertex' y.1) := by
    have : φ v ∈ edge vertex' y := by rw [hy, hed]; exact Sym2.mem_map.2 ⟨v, hs, rfl⟩
    obtain ⟨h₁, h₂⟩ := ends_mem_range (vertex := vertex') y
    exact (Sym2.mem_iff.1 this).elim (fun e => e ▸ h₁) fun e => e ▸ h₂
  obtain ⟨t, hvt, ht⟩ := M.exists_preimage y.1 hvy
  refine ⟨(t, y.2), ?_, rfl, ht⟩
  rw [hed] at hy
  simp only [edge, tail, head, ht, Sym2.map_mk] at hy ⊢
  rcases Sym2.eq_iff.1 hy with ⟨a, b⟩ | ⟨a, b⟩
  · rw [M.injOn (mem_star hvt _) (mem_star hvs _) a,
      M.injOn (mem_star hvt _) (mem_star hvs _) b]
  · rw [M.injOn (mem_star hvt _) (mem_star hvs _) a,
      M.injOn (mem_star hvt _) (mem_star hvs _) b]
    exact Sym2.eq_swap

/-- **The edges of a carried star keep their kinds.** -/
theorem edgeShape (hshape : ∀ s, EdgeShape vertex label s) (hz : v.2 ∈ Ioo (0 : ℝ) 1)
    {y : Fin T' × Fin 3} (hy : φ v ∈ edge vertex' y) : EdgeShape vertex' label' y := by
  classical
  have hvy : φ v ∈ range (vertex' y.1) := by
    obtain ⟨h₁, h₂⟩ := ends_mem_range (vertex := vertex') y
    exact (Sym2.mem_iff.1 hy).elim (fun e => e ▸ h₁) fun e => e ▸ h₂
  obtain ⟨t, hvt, ht⟩ := M.exists_preimage y.1 hvy
  obtain ⟨f, hf⟩ : ∃ f : Fin T → Fin T', ∀ u, v ∈ range (vertex u) →
      (∀ k, vertex' (f u) k = φ (vertex u k)) ∧ label' (f u) = label u := by
    refine ⟨fun u => if hu : v ∈ range (vertex u) then (M.exists_image u hu).choose else y.1,
      fun u hu => ?_⟩
    simp only [dif_pos hu]
    exact (M.exists_image u hu).choose_spec
  set s : Fin T × Fin 3 := (t, y.2)
  have hs : v ∈ edge vertex s := by
    simp only [edge, tail, head, ht, Sym2.mem_iff] at hy ⊢
    exact hy.imp (fun e => M.injOn ⟨t, hvt, hvt⟩ (mem_star hvt _) e)
      fun e => M.injOn ⟨t, hvt, hvt⟩ (mem_star hvt _) e
  have hon : ∀ x ∈ sidesAlong vertex s, v ∈ edge vertex x := fun x hx => by
    have he : edge vertex x = edge vertex s := by simpa [sidesAlong] using hx
    exact he ▸ hs
  have hat : ∀ x ∈ sidesAlong vertex s, v ∈ range (vertex x.1) := fun x hx => by
    obtain ⟨h₁, h₂⟩ := ends_mem_range (vertex := vertex) x
    exact (Sym2.mem_iff.1 (hon x hx)).elim (fun e => e ▸ h₁) fun e => e ▸ h₂
  have hedge : ∀ x, v ∈ range (vertex x.1) →
      edge vertex' (f x.1, x.2) = (edge vertex x).map φ := fun x hx => by
    simp [edge, tail, head, (hf x.1 hx).1]
  have hy' : (f s.1, s.2) = y := Prod.ext (M.eq_of_image (hf t hvt).1 ht) rfl
  suffices h : EdgeShape vertex' label' (f s.1, s.2) by rwa [hy'] at h
  refine edgeShape_carry (hshape s) (fun x => (f x.1, x.2)) φ (fun a ha b hb e => ?_)
    (fun x hx => ?_) (fun x hx => (hf _ (hat x hx)).1 _) (fun x hx => (hf _ (hat x hx)).1 _)
    (fun x hx => (hf _ (hat x hx)).2) (fun z h h01 => ?_) (fun a ha b hb c hc ho => ?_)
    (self_mem_sidesAlong s)
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (M.eq_of_preimage (hat a ha) (hat b hb) (hf _ (hat a ha)).1
      (e₁ ▸ (hf _ (hat b hb)).1)) e₂
  · have he : edge vertex x = edge vertex s := by simpa [sidesAlong] using hx
    ext z
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      hedge x (hat x hx)]
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨u, hu, hu₂, huz⟩ := M.exists_side hs (hf t hvt).1
        (hz.trans (by rw [he]; exact (hedge s hvt).symm))
      have humem : u ∈ sidesAlong vertex s := by simp [sidesAlong, hu]
      exact ⟨u, hu, Prod.ext (M.eq_of_image (hf _ (hat u humem)).1 huz) hu₂⟩
    · rintro ⟨u, hu, rfl⟩
      rw [hedge u (hat u (by simp [sidesAlong, hu])), hu, he]
  · have hv : v.2 = z := (Sym2.mem_iff.1 hs).elim (fun e => e ▸ h.1) fun e => e ▸ h.2
    rcases h01 with rfl | rfl
    exacts [absurd hv hz.1.ne', absurd hv hz.2.ne]
  · have same : ∀ x ∈ sidesAlong vertex s, edge vertex x = edge vertex a := fun x hx => by
      have h₁ : edge vertex x = edge vertex s := by simpa [sidesAlong] using hx
      have h₂ : edge vertex a = edge vertex s := by simpa [sidesAlong] using ha
      exact h₁.trans h₂.symm
    have hr : ∀ x ∈ sidesAlong vertex s,
        range (vertex x.1) = {tail vertex a, head vertex a, vertex x.1 (x.2 + 2)} := fun x hx => by
      rw [range_eq_side x]
      rcases Sym2.eq_iff.1 (same x hx) with ⟨i, j⟩ | ⟨i, j⟩ <;> rw [i, j]
      exact insert_comm _ _ _
    simp only [(hf _ (hat _ ha)).1, (hf _ (hat _ hb)).1, (hf _ (hat _ hc)).1]
    rcases Sym2.mem_iff.1 (hon a ha) with e | e
    · rw [← e] at ho hr ⊢
      have turn : ∀ {x w p q r : (ℝ × ℝ) × ℝ}, RightHandOrder (x - w) (p - w) (q - w) (r - w) →
          RightHandOrder (w - x) (p - x) (r - x) (q - x) := fun h => by simpa using h.reverse
      exact turn (M.order ![a.1, c.1, b.1] (head vertex a)
        ![vertex a.1 (a.2 + 2), vertex c.1 (c.2 + 2), vertex b.1 (b.2 + 2)]
        (fun i => by fin_cases i; exacts [hr a ha, hr c hc, hr b hb]) (turn ho))
    · rw [← e] at ho hr ⊢
      exact M.order ![a.1, b.1, c.1] (tail vertex a)
        ![vertex a.1 (a.2 + 2), vertex b.1 (b.2 + 2), vertex c.1 (c.2 + 2)]
        (fun i => by
          fin_cases i
          exacts [(hr a ha).trans (insert_comm _ _ _), (hr b hb).trans (insert_comm _ _ _),
            (hr c hc).trans (insert_comm _ _ _)]) ho

end IsStarMap

/-- **A carried star keeps the two laws.**  The first is a foam in space. -/
theorem IsStarMap.laws {F : Foam ((ℝ × ℝ) × ℝ)}
    {vertex' : Fin T' → Fin 3 → (ℝ × ℝ) × ℝ} {label : Fin F.numTriangles → ℕ}
    {label' : Fin T' → ℕ} (M : IsStarMap F.vertex vertex' label label' φ v)
    (hF : F.IsEmbedded id) {next' : Fin T' × Fin 3 → Fin T' × Fin 3}
    (hR : IsRightHanded vertex' next') (hv : v ∈ points F.vertex)
    (hnb : ∀ s, v ∈ edge F.vertex s → ¬ IsBoundary F.vertex s) :
    IsInteriorLink (linkGraph vertex' (φ v)) ∧ IsCompatibleAt vertex' next' (φ v) := by
  classical
  have himg : ∀ t : {t // v ∈ range (F.vertex t)},
      ∃ t' : {t' // φ v ∈ range (vertex' t')}, ∀ k, vertex' t'.1 k = φ (F.vertex t.1 k) := fun t =>
    let ⟨t', ht', _⟩ := M.exists_image t.1 t.2
    let ⟨k, hk⟩ := t.2
    ⟨⟨t', k, (ht' k).trans (congrArg φ hk)⟩, ht'⟩
  choose g hg using himg
  have hgb : Function.Bijective g := by
    refine ⟨fun a b e => Subtype.ext (M.eq_of_preimage a.2 b.2 (hg a) (e ▸ hg b)),
      fun ⟨t', ht'⟩ => ?_⟩
    obtain ⟨t, ht, h⟩ := M.exists_preimage t' ht'
    exact ⟨⟨t, ht⟩, Subtype.ext (M.eq_of_image (hg ⟨t, ht⟩) h)⟩
  let β := Equiv.ofBijective g hgb
  have hrange : ∀ t, range (vertex' (β t).1) = φ '' range (F.vertex t.1) := fun t => by
    rw [← range_comp]
    exact congrArg range (funext (hg t))
  refine laws_of_carried_star F.vertex_injective hR.vertex_injective M.injOn β hrange
    (fun t w hw hwv => ?_) (isInteriorLink_of_no_boundary F hv hnb) (F.compatible v hv)
  have hwv' : φ w ≠ φ v := fun e => hwv (M.injOn ⟨t.1, t.2, hw⟩ ⟨t.1, t.2, t.2⟩ e)
  have back : ∀ u : {t // v ∈ range (F.vertex t)}, φ w ∈ range (vertex' (β u).1) →
      w ∈ range (F.vertex u.1) := fun u hu => by
    rw [hrange] at hu
    obtain ⟨x, hx, e⟩ := hu
    exact M.injOn ⟨u.1, u.2, hx⟩ ⟨t.1, t.2, hw⟩ e ▸ hx
  let γ : {t // v ∈ range (F.vertex t) ∧ w ∈ range (F.vertex t)} ≃
      {t // φ v ∈ range (vertex' t) ∧ φ w ∈ range (vertex' t)} :=
    { toFun := fun u => ⟨(β ⟨u.1, u.2.1⟩).1, (β ⟨u.1, u.2.1⟩).2,
        hrange ⟨u.1, u.2.1⟩ ▸ mem_image_of_mem φ u.2.2⟩
      invFun := fun u => ⟨(β.symm ⟨u.1, u.2.1⟩).1, (β.symm ⟨u.1, u.2.1⟩).2,
        back _ (by rw [Equiv.apply_symm_apply]; exact u.2.2)⟩
      left_inv := fun u => Subtype.ext (by simp)
      right_inv := fun u => Subtype.ext (by simp) }
  have hcard : Nat.card {u // v ∈ range (F.vertex u) ∧ w ∈ range (F.vertex u)} = 2 ∨
      Nat.card {u // v ∈ range (F.vertex u) ∧ w ∈ range (F.vertex u)} = 3 := by
    obtain ⟨k, hk⟩ := Triangulation.exists_side t.2 hw hwv.symm
    rw [← card_sidesAlong_eq F.vertex_injective hk]
    have h₁ := F.sides_le (t.1, k)
    have h₂ : 0 < (sidesAlong F.vertex (t.1, k)).card :=
      Finset.card_pos.2 ⟨(t.1, k), by simp [sidesAlong]⟩
    have h₃ := hnb (t.1, k) (hk ▸ Sym2.mem_mk_left _ _)
    unfold IsBoundary at h₃
    omega
  obtain ⟨u, hu, hu'⟩ := exists_follows_pair_of_order hF hR hwv.symm hwv'.symm γ hcard
    (fun s p p' hp hp' ho => by
      have e : ∀ i, p' i = φ (p i) := fun i => by
        obtain ⟨n₁, n₂⟩ := third_ne (hR.vertex_injective _) hwv'.symm (hp' i)
        have := (hp' i).symm.trans (hrange ⟨(s i).1, (s i).2.1⟩)
        rw [hp i, image_insert_eq, image_pair] at this
        exact eq_of_range_triple this n₁ n₂
      rw [e, e, e]
      exact M.order (fun i => (s i).1) w p hp ho) ⟨t.1, t.2, hw⟩
  exact ⟨⟨u.1, u.2.1⟩, hu, hu'⟩

/-- At the vertex the edges are those of foams and, with the right-hand rule, the laws hold. -/
def IsLawfulAt (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ) (label : Fin T → ℕ)
    (v : (ℝ × ℝ) × ℝ) : Prop :=
  (∀ y, v ∈ edge vertex y → EdgeShape vertex label y) ∧
    (IsRightHanded vertex (rightHandNext vertex) →
      IsInteriorLink (linkGraph vertex v) ∧ IsCompatibleAt vertex (rightHandNext vertex) v)

/-- **The image of a vertex of a foam off the planes is lawful.** -/
theorem IsStarMap.isLawfulAt {F : Foam ((ℝ × ℝ) × ℝ)}
    {vertex' : Fin T' → Fin 3 → (ℝ × ℝ) × ℝ} {label : Fin F.numTriangles → ℕ}
    {label' : Fin T' → ℕ} (M : IsStarMap F.vertex vertex' label label' φ v)
    (hF : F.IsEmbedded id) (hshape : ∀ s, EdgeShape F.vertex label s) (hz : v.2 ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ points F.vertex) : IsLawfulAt vertex' label' (φ v) := by
  refine ⟨fun y hy => M.edgeShape hshape hz hy, fun hR => M.laws hF hR hv fun s hs hb => ?_⟩
  rcases Sym2.mem_iff.1 hs with e | e <;>
    rcases boundary_of_edgeShape hshape s hb with ⟨i, j⟩ | ⟨i, j⟩ <;> rw [e] at hz
  exacts [hz.1.ne' i, hz.2.ne i, hz.1.ne' j, hz.2.ne j]

end FloerLinks.TangleMaps.Surroundings

end
