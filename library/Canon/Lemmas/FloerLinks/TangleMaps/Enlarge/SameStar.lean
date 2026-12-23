/-
Vertices with the same star, and vertices off the boundary.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Collapse
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.ShorteningFaces

/-!
# Stars that are kept

Where the triangles at a vertex are kept with their turns, the two laws of a foam there are kept.
A vertex on no boundary edge has the link of an interior point.

## Main results

* `FloerLinks.LinkCorners.laws_of_carried_star`: carried stars keep the laws.
* `FloerLinks.LinkCorners.laws_of_same_star`: kept stars keep the laws.
* `FloerLinks.LinkCorners.isInteriorLink_of_no_boundary`: links off the boundary are interior.
-/

noncomputable section

open GlFoam GlFoam.Triangulation Set

namespace FloerLinks.LinkCorners

/-- **A vertex on no boundary edge has the link of an interior point.** -/
theorem isInteriorLink_of_no_boundary {α : Type} [DecidableEq α] (F : Foam α) {v : α}
    (hv : v ∈ points F.vertex) (h : ∀ s, v ∈ edge F.vertex s → ¬ IsBoundary F.vertex s) :
    IsInteriorLink (linkGraph F.vertex v) := by
  classical
  refine (F.link v hv).resolve_right fun ⟨hT, hcard, _, _⟩ => ?_
  have toN : ∀ x : Corner F.vertex v, x.1.2 ∈ neighbours F.vertex v := fun x =>
    (mem_neighbours_iff F.vertex_injective).2 ⟨x.2.2.2, _, x.2.1, x.2.2.1⟩
  have : Finite (neighbours F.vertex v) := Finite.of_surjective
    (fun x : Corner F.vertex v => (⟨x.1.2, toN x⟩ : neighbours F.vertex v)) fun z => by
      obtain ⟨hne, t, hvt, hz⟩ := (mem_neighbours_iff F.vertex_injective).1 z.2
      exact ⟨⟨(t, z.1), hvt, hz, hne⟩, rfl⟩
  have : Fintype (neighbours F.vertex v) := Fintype.ofFinite _
  have : Nontrivial (neighbours F.vertex v) := by
    rw [Nat.card_eq_fintype_card] at hcard
    exact Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨z, hz⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.1
    (show ((linkGraph F.vertex v).neighborSet z).ncard = 1 by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
        hz])
  obtain ⟨hzv, t, hvt, hzt⟩ := (mem_neighbours_iff F.vertex_injective).1 z.2
  -- a triangle at the end has the one neighbour as its third point
  have third : ∀ t', v ∈ range (F.vertex t') → (z : α) ∈ range (F.vertex t') →
      range (F.vertex t') = {v, (z : α), (y : α)} := fun t' hv' hz' => by
    obtain ⟨w, hwv, hwz, hr⟩ := exists_third F.vertex_injective
      (⟨(t', (z : α)), hv', hz', hzv⟩ : Corner F.vertex v)
    dsimp only at hwz hr
    have hwt : w ∈ range (F.vertex t') := hr ▸ by simp
    have hwn : w ∈ neighbours F.vertex v :=
      (mem_neighbours_iff F.vertex_injective).2 ⟨hwv, _, hv', hwt⟩
    have hmem : (⟨w, hwn⟩ : neighbours F.vertex v) ∈ (linkGraph F.vertex v).neighborSet z :=
      ⟨fun e => hwz (congrArg Subtype.val e).symm, t', hv', hz', hwt⟩
    rw [hy] at hmem
    rw [hr, show w = (y : α) from congrArg Subtype.val hmem]
  obtain ⟨k, hk⟩ := exists_side hvt hzt hzv.symm
  refine h (t, k) (hk ▸ Sym2.mem_mk_left _ _) ?_
  unfold IsBoundary
  rw [card_sidesAlong_eq F.vertex_injective hk, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun t₁ t₂ => Subtype.ext (F.triangle_injective (Finset.coe_injective ?_))⟩,
    ⟨⟨t, hvt, hzt⟩⟩⟩
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [third t₁.1 t₁.2.1 t₁.2.2, third t₂.1 t₂.2.1 t₂.2.2]

variable {α α' : Type} [DecidableEq α] [DecidableEq α'] {T T' : ℕ} {vertex : Fin T → Fin 3 → α}
  {vertex' : Fin T' → Fin 3 → α'} {next : Fin T × Fin 3 → Fin T × Fin 3}
  {next' : Fin T' × Fin 3 → Fin T' × Fin 3} {v : α}

/-- **Carried stars keep the laws.**  The triangles at the vertex go to those at another vertex by
an injective map of their points, and turns correspond. -/
theorem laws_of_carried_star (hinj : ∀ t, Function.Injective (vertex t))
    (hinj' : ∀ t, Function.Injective (vertex' t)) {φ : α → α'}
    (hφ : InjOn φ {w | ∃ t, v ∈ range (vertex t) ∧ w ∈ range (vertex t)})
    (β : {t // v ∈ range (vertex t)} ≃ {t' // φ v ∈ range (vertex' t')})
    (hrange : ∀ t, range (vertex' (β t).1) = φ '' range (vertex t.1))
    (hfollow : ∀ (t : {t // v ∈ range (vertex t)}) (w : α), w ∈ range (vertex t.1) → w ≠ v →
      ∃ u : {t // v ∈ range (vertex t)}, Follows vertex next v w t.1 u.1 ∧
        Follows vertex' next' (φ v) (φ w) (β t).1 (β u).1)
    (hI : IsInteriorLink (linkGraph vertex v)) (hC : IsCompatibleAt vertex next v) :
    IsInteriorLink (linkGraph vertex' (φ v)) ∧ IsCompatibleAt vertex' next' (φ v) := by
  classical
  have star : ∀ {t}, v ∈ range (vertex t) → ∀ {w}, w ∈ range (vertex t) →
      w ∈ {w | ∃ t, v ∈ range (vertex t) ∧ w ∈ range (vertex t)} := fun ht _ hw => ⟨_, ht, hw⟩
  have move : ∀ {t} (ht : v ∈ range (vertex t)) {w}, w ∈ range (vertex t) →
      φ w ∈ range (vertex' (β ⟨t, ht⟩).1) := fun ht _ hw => hrange ⟨_, ht⟩ ▸ mem_image_of_mem φ hw
  have hn : neighbours vertex' (φ v) = φ '' neighbours vertex v := by
    ext w'
    rw [mem_neighbours_iff hinj', mem_image]
    constructor
    · rintro ⟨hne, t', hv, hw⟩
      obtain ⟨t, ht⟩ := β.surjective ⟨t', hv⟩
      obtain rfl : (β t).1 = t' := congrArg Subtype.val ht
      rw [hrange] at hw
      obtain ⟨w, hw, rfl⟩ := hw
      exact ⟨w, (mem_neighbours_iff hinj).2 ⟨fun e => hne (e ▸ rfl), t.1, t.2, hw⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hne, t, hv, hw⟩ := (mem_neighbours_iff hinj).1 hw
      exact ⟨fun e => hne (hφ (star hv hw) (star hv hv) e), _, (β ⟨t, hv⟩).2, move hv hw⟩
  have hnφ : InjOn φ (neighbours vertex v) := hφ.mono fun w hw => by
    obtain ⟨-, t, hv, hw⟩ := (mem_neighbours_iff hinj).1 hw
    exact ⟨t, hv, hw⟩
  let e₀ : neighbours vertex v ≃ neighbours vertex' (φ v) :=
    (Equiv.Set.imageOfInjOn φ _ hnφ).trans (Equiv.setCongr hn.symm)
  have he₀ : ∀ x, (e₀ x : α') = φ x := fun x => rfl
  let e : linkGraph vertex v ≃g linkGraph vertex' (φ v) :=
    { toEquiv := e₀
      map_rel_iff' := fun {a b} => by
        refine ⟨fun ⟨hne, t', hv, ha, hb⟩ => ⟨fun e' => hne (congrArg _ e'), ?_⟩,
          fun ⟨hne, t, hv, ha, hb⟩ => ⟨fun e' => hne (e₀.injective e'), ?_⟩⟩
        · obtain ⟨t, ht⟩ := β.surjective ⟨t', hv⟩
          obtain rfl : (β t).1 = t' := congrArg Subtype.val ht
          have back : ∀ x : neighbours vertex v, (e₀ x : α') ∈ range (vertex' (β t).1) →
              (x : α) ∈ range (vertex t.1) := fun x hx => by
            rw [hrange, he₀] at hx
            obtain ⟨y, hy, exy⟩ := hx
            obtain ⟨-, s, hs, hxs⟩ := (mem_neighbours_iff hinj).1 x.2
            exact hφ (star t.2 hy) (star hs hxs) exy ▸ hy
          exact ⟨t.1, t.2, back a ha, back b hb⟩
        · exact ⟨_, (β ⟨t, hv⟩).2, move hv ha, move hv hb⟩ }
  refine ⟨hI.of_iso e, ?_⟩
  have hf : ∀ x : Corner vertex v, ∃ u, Follows vertex next v x.1.2 x.1.1 u := fun x =>
    let ⟨u, hu, _⟩ := hfollow ⟨x.1.1, x.2.1⟩ _ x.2.2.1 x.2.2.2
    ⟨_, hu⟩
  let ψ : Corner vertex v → Corner vertex' (φ v) := fun x =>
    ⟨((β ⟨x.1.1, x.2.1⟩).1, φ x.1.2), (β ⟨x.1.1, x.2.1⟩).2, move x.2.1 x.2.2.1,
      fun e' => x.2.2.2 (hφ (star x.2.1 x.2.2.1) (star x.2.1 x.2.1) e')⟩
  have hψ : Function.Bijective ψ := by
    refine ⟨fun x y exy => ?_, fun ⟨⟨t', w'⟩, hv, hw, hne⟩ => ?_⟩
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (congrArg Subtype.val exy)
      exact Subtype.ext (Prod.ext (congrArg Subtype.val (β.injective (Subtype.ext e₁)))
        (hφ (star x.2.1 x.2.2.1) (star y.2.1 y.2.2.1) e₂))
    · obtain ⟨t, ht⟩ := β.surjective ⟨t', hv⟩
      obtain rfl : (β t).1 = t' := congrArg Subtype.val ht
      obtain ⟨w, hw', rfl⟩ := (hrange t).le hw
      exact ⟨⟨(t.1, w), t.2, hw', fun e' => hne (congrArg φ e')⟩, rfl⟩
  have hf' : ∀ x : Corner vertex' (φ v), ∃ u, Follows vertex' next' (φ v) x.1.2 x.1.1 u :=
    fun x => by
      obtain ⟨y, rfl⟩ := hψ.2 x
      obtain ⟨u, -, hu⟩ := hfollow ⟨y.1.1, y.2.1⟩ _ y.2.2.1 y.2.2.2
      exact ⟨_, hu⟩
  have hstep : ∀ x, ψ (cornerStep hinj hf x) = cornerStep hinj' hf' (ψ x) := fun x => by
    obtain ⟨u, hu, hu'⟩ := hfollow ⟨x.1.1, x.2.1⟩ _ (flip hinj x).2.2.1 (flip hinj x).2.2.2
    refine (cornerStep_eq hinj' hf' (x := ψ x) (y := ψ (cornerStep hinj hf x))
      (fun e' => (flip_node hinj x).1 (hφ (star x.2.1 (flip hinj x).2.2.1) (star x.2.1 x.2.2.1) e'))
      (ψ (flip hinj x)).2.2.2 (move x.2.1 (flip hinj x).2.2.1) rfl ?_).symm
    have e₁ : (cornerStep hinj hf x).1.1 = u.1 :=
      follows_unique (flip hinj x).2.2.2 x.2.1 (flip hinj x).2.2.1 hu
        (hf (flip hinj x)).choose_spec
    have e₂ : (⟨(cornerStep hinj hf x).1.1, (cornerStep hinj hf x).2.1⟩ :
        {t // v ∈ range (vertex t)}) = u := Subtype.ext e₁
    change Follows vertex' next' (φ v) _ (β ⟨x.1.1, x.2.1⟩).1
      (β ⟨(cornerStep hinj hf x).1.1, (cornerStep hinj hf x).2.1⟩).1
    rw [e₂]
    exact hu'
  have faces : Nat.card (LinkFace vertex' next' (φ v)) = Nat.card (LinkFace vertex next v) := by
    rw [card_linkFace hinj' hf', card_linkFace hinj hf]
    refine (Nat.card_congr (Quot.congr (Equiv.ofBijective ψ hψ) fun x y => ?_)).symm
    change y = cornerStep hinj hf x ↔ ψ y = cornerStep hinj' hf' (ψ x)
    rw [← hstep x]
    exact hψ.1.eq_iff.symm
  unfold IsCompatibleAt at hC ⊢
  rw [IsShortening.card_star] at hC ⊢
  rw [faces, ← Nat.card_congr e₀, ← Nat.card_congr β]
  exact hC

/-- **Kept stars keep the laws.**  The triangles at the vertex correspond with the same points,
and turns correspond. -/
theorem laws_of_same_star {vertex' : Fin T' → Fin 3 → α} (hinj : ∀ t, Function.Injective (vertex t))
    (hinj' : ∀ t, Function.Injective (vertex' t))
    (β : {t' // v ∈ range (vertex' t')} ≃ {t // v ∈ range (vertex t)})
    (hrange : ∀ t', range (vertex (β t').1) = range (vertex' t'.1))
    (hfollow : ∀ (t' : {t' // v ∈ range (vertex' t')}) (w : α), w ∈ range (vertex' t'.1) → w ≠ v →
      ∃ u' : {t' // v ∈ range (vertex' t')}, Follows vertex' next' v w t'.1 u'.1 ∧
        Follows vertex next v w (β t').1 (β u').1)
    (hI : IsInteriorLink (linkGraph vertex v)) (hC : IsCompatibleAt vertex next v) :
    IsInteriorLink (linkGraph vertex' v) ∧ IsCompatibleAt vertex' next' v := by
  have hr : ∀ t, range (vertex' (β.symm t).1) = range (vertex t.1) := fun t => by
    rw [← hrange, Equiv.apply_symm_apply]
  refine laws_of_carried_star (φ := id) hinj hinj' Function.injective_id.injOn β.symm
    (fun t => (hr t).trans (image_id _).symm) (fun t w hw hwv => ?_) hI hC
  obtain ⟨u, hu, hu'⟩ := hfollow (β.symm t) w (hr t ▸ hw) hwv
  rw [Equiv.apply_symm_apply] at hu'
  exact ⟨β u, hu', by rwa [Equiv.symm_apply_apply]⟩

end FloerLinks.LinkCorners

end
