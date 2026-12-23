/-
Lemmas only: a sole free square of higher level avoids the vertices of the first level.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.Transfer
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Sector
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sector

/-!
# Sole free squares and the first level

The squares of level `0` at a vertex `v` off the curve leave every edge at `v` in pairs of opposite
signs.  If a square `r` of higher level is free at `v`, none of them is on a side of `r`, so they
bound one octant or two neighbouring ones opposite `r`, and there a sector sees one sign.  So if
`r` is the sole free square, no square of level `0` has the vertex `v`
(`FloerLinks.Detection.IsSampledChain.lev_ne_zero_of_isSoleFreeAt`).
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace SameSector IsExposed)

variable {ι : Type*} [Fintype ι] {lo hi : Vertex} {S : Finset Vertex}
  {next : Equiv.Perm Vertex} {sq : ι → Square} {τ : ι → ℤˣ} {lev : ι → ℕ}

/-- A face depends on the sides in its plane only. -/
theorem octantFace_congr {v : Vertex} {a b : Lattice.Octant} {s : Plane}
    (h : ∀ r, r ≠ s → a.side r = b.side r) : octantFace v a s = octantFace v b s := by
  obtain ⟨i, j, k⟩ := a
  obtain ⟨i', j', k'⟩ := b
  have h₁ := h .xy
  have h₂ := h .xz
  have h₃ := h .yz
  cases s <;> simp [Lattice.Octant.side] at h₁ h₂ h₃ <;> simp [octantFace, *]

/-- An edge off the curve of a square of level `0` has just one other square of level `0`, with the
opposite sign. -/
theorem IsSampledChain.exists_levelPartner (h : IsSampledChain lo hi S next sq τ lev) {x : ι}
    {v w : Vertex} (hc : curveChain S next v w = 0) (hx : edgeSign sq τ x v w ≠ 0)
    (hl : lev x = 0) :
    ∃ y, y ≠ x ∧ lev y = 0 ∧ edgeSign sq τ y v w = -edgeSign sq τ x v w ∧
      ∀ e, edgeSign sq τ e v w ≠ 0 → lev e = 0 → e = x ∨ e = y := by
  obtain ⟨r, r', hlev, hr, hr', hothers⟩ := h.edges v w x hc hx
  have hlow : ∀ e, edgeSign sq τ e v w ≠ 0 → lev e = 0 → e = r ∨ e = r' := fun e he h0 =>
    by_contra fun hn => by
      push Not at hn
      have := (hothers e he hn.1 hn.2).1
      omega
  have hne : r ≠ r' := fun e => by rw [← e] at hr'; omega
  rcases hlow x hx hl with rfl | rfl
  · exact ⟨r', hne.symm, by omega, hr', hlow⟩
  · exact ⟨r, hne, by omega, by omega, fun e he h0 => (hlow e he h0).symm⟩

/-- **A sole free square of higher level avoids the first level.** -/
theorem IsSampledChain.lev_ne_zero_of_isSoleFreeAt (h : IsSampledChain lo hi S next sq τ lev)
    {r x : ι} {v : Vertex} (hv : v ∉ S) (hf : IsSoleFreeAt sq τ r v) (hl : lev r ≠ 0)
    (hx : v ∈ squareVertices (sq x)) : lev x ≠ 0 := by
  intro hx0
  obtain ⟨o, p, hface, hone, hone', hsole⟩ := hf
  have hfree : IsFreeAt sq τ r v := ⟨o, p, hface, hone, hone'⟩
  have hoff : ∀ w, curveChain S next v w = 0 := fun w => by
    have : ¬(w ∈ S ∧ next w = v) := fun hw => hv (hw.2 ▸ (h.curve.mem _).1 hw.1)
    simp [curveChain, hv, this]
  have hedge : ∀ {t : ι} {b : Lattice.Octant} {s A : Plane}, sq t = octantFace v b s → s ≠ A →
      edgeSign sq τ t v (axisStep v A (b.side A)) ≠ 0 := fun {t b s A} ht hs =>
    mul_ne_zero (Units.ne_zero _) (by
      rw [ht]
      rcases boundary_octantFace_units (v := v) hs b with e | e <;> rw [e] <;> norm_num)
  -- no square of level 0 is on a side of `r`
  have hside : ∀ {t : ι} {b : Lattice.Octant} {s A : Plane}, lev t = 0 →
      sq t = octantFace v b s → A ≠ p → A ≠ s → b.side A = !o.side A := by
    intro t b s A ht hb hA hAs
    rcases Bool.eq_or_eq_not (b.side A) (o.side A) with e | e
    swap
    · exact e
    exfalso
    have htA := hedge hb hAs.symm
    rw [e] at htA
    have hal := h.isAloneAt_of_isFreeAt hv hfree (hedge hface hA.symm)
    obtain ⟨y, hy, hy0, hys, hall⟩ := h.exists_levelPartner (hoff _) htA ht
    have hrt : r ≠ t := fun k => hl (k ▸ ht)
    have hry : r ≠ y := fun k => hl (k ▸ hy0)
    rcases edgeSign_cases (sq := sq) (τ := τ) r v (axisStep v A (o.side A)) with k | k | k <;>
      rcases edgeSign_cases (sq := sq) (τ := τ) t v (axisStep v A (o.side A)) with k' | k' | k' <;>
      first
        | exact hal.1 k
        | exact htA k'
        | exact hrt (hal.2 t (by omega)).symm
        | exact hry (hal.2 y (by omega)).symm
  let st : ι → Lattice.Octant → Plane → Bool := fun t b s =>
    b.side s == (sq t).negSide (τ t)
  -- two squares of level 0 opposite at an edge show an octant between them one sign
  have hsame : ∀ {t t' : ι} {b b' : Lattice.Octant} {s s' A : Plane}, lev t = 0 → lev t' = 0 →
      t ≠ t' → sq t = octantFace v b s → sq t' = octantFace v b' s' → s ≠ A → s' ≠ A →
      b'.side A = b.side A →
      octantOrientation b' * planeTurn A s' = -(octantOrientation b * planeTurn A s) →
      st t' b' s' = st t b s := by
    intro t t' b b' s s' A ht ht' hne hb hb' hs hs' hA hturn
    obtain ⟨y, -, -, hys, hall⟩ := h.exists_levelPartner (hoff _) (hedge hb hs) ht
    have ht'e := hedge hb' hs'
    rw [hA] at ht'e
    obtain rfl : t' = y := (hall t' ht'e ht').resolve_left hne.symm
    show (b'.side s' == (sq t').negSide (τ t')) = (b.side s == (sq t).negSide (τ t))
    rw [side_beq_negSide (r := A) hs' hb', side_beq_negSide (r := A) hs hb, hA, hys, mul_assoc,
      mul_assoc, hturn, neg_mul_neg]
  obtain ⟨q₁, q₂, h₁, h₂, h₁₂, hplanes⟩ :
      ∃ q₁ q₂, q₁ ≠ p ∧ q₂ ≠ p ∧ q₁ ≠ q₂ ∧ ∀ s, s = p ∨ s = q₁ ∨ s = q₂ := by
    cases p
    · exact ⟨.xz, .yz, by decide, by decide, by decide, fun s => by cases s <;> simp⟩
    · exact ⟨.xy, .yz, by decide, by decide, by decide, fun s => by cases s <;> simp⟩
    · exact ⟨.xy, .xz, by decide, by decide, by decide, fun s => by cases s <;> simp⟩
  -- an octant with one square of level 0 opposite `r` has two
  have hcorner : ∀ {qa qb : Plane}, qa ≠ p → qb ≠ p → qa ≠ qb →
      (∀ s, s = p ∨ s = qa ∨ s = qb) → ∀ {t : ι} {b : Lattice.Octant}, lev t = 0 →
      sq t = octantFace v b qa → ∃ (z : Lattice.Octant) (t' : ι), z.side qa = (!o.side qa) ∧
        z.side qb = (!o.side qb) ∧ z.side p = b.side p ∧ sq t = octantFace v z qa ∧ lev t' = 0 ∧
        sq t' = octantFace v z qb ∧ st t' z qb = st t z qa := by
    intro qa qb ha hb hab hall t b ht hbt
    have hbb := hside ht hbt hb hab.symm
    obtain ⟨z, hz₁, hz₂, hz₃⟩ : ∃ z : Lattice.Octant, z.side qa = (!o.side qa) ∧
        z.side qb = b.side qb ∧ z.side p = b.side p := by
      rcases Bool.eq_or_eq_not (b.side qa) (!o.side qa) with e | e
      · exact ⟨b, e, rfl, rfl⟩
      · exact ⟨b.flip qa, by simp [e], b.side_flip_of_ne hab.symm, b.side_flip_of_ne ha.symm⟩
    have hzt : sq t = octantFace v z qa := hbt.trans (octantFace_congr fun s hs => by
      rcases hall s with rfl | rfl | rfl
      exacts [hz₃.symm, absurd rfl hs, hz₂.symm])
    obtain ⟨y, hyt, hy0, hys, -⟩ := h.exists_levelPartner (hoff _) (hedge hzt (A := p) ha) ht
    obtain ⟨a, hap, hapl, hya⟩ := exists_face_of_boundary_ne_zero (s := sq y) (r := p)
      (right_ne_zero_of_mul (hys.trans_ne (neg_ne_zero.2 (hedge hzt ha))))
    have hyb : sq y = octantFace v z qb := by
      rcases hall (sq y).plane with e | e | e
      · exact absurd e hapl
      · rw [e] at hya
        refine absurd (h.injective (hya.trans ((octantFace_congr fun s hs => ?_).trans hzt.symm)))
          hyt
        rcases hall s with rfl | rfl | rfl
        exacts [hap, absurd rfl hs, (hside hy0 hya hb hab.symm).trans (hz₂.trans hbb).symm]
      · rw [e] at hya
        refine hya.trans (octantFace_congr fun s hs => ?_)
        rcases hall s with rfl | rfl | rfl
        exacts [hap, (hside hy0 hya ha hab).trans hz₁.symm, absurd rfl hs]
    exact ⟨z, y, hz₁, hz₂.trans hbb, hz₃, hzt, hy0, hyb,
      hsame ht hy0 hyt.symm hzt hyb ha hb rfl (corner_turn ha hb hab z)⟩
  -- some octant opposite `r` has both
  obtain ⟨z, y₁, y₂, hz₁, hz₂, hy₁, hy₂, e₁, e₂, est⟩ : ∃ (z : Lattice.Octant) (y₁ y₂ : ι),
      z.side q₁ = (!o.side q₁) ∧ z.side q₂ = (!o.side q₂) ∧ lev y₁ = 0 ∧ lev y₂ = 0 ∧
      sq y₁ = octantFace v z q₁ ∧ sq y₂ = octantFace v z q₂ ∧ st y₂ z q₂ = st y₁ z q₁ := by
    have hswap : ∀ s, s = p ∨ s = q₂ ∨ s = q₁ := fun s => (hplanes s).imp_right Or.symm
    have hend : ∀ {t : ι} {b : Lattice.Octant}, lev t = 0 → sq t = octantFace v b q₂ →
        ∃ (z : Lattice.Octant) (y₁ y₂ : ι), z.side q₁ = (!o.side q₁) ∧
          z.side q₂ = (!o.side q₂) ∧ lev y₁ = 0 ∧ lev y₂ = 0 ∧ sq y₁ = octantFace v z q₁ ∧
          sq y₂ = octantFace v z q₂ ∧ st y₂ z q₂ = st y₁ z q₁ := by
      intro t b ht hb
      obtain ⟨z, t', hzb, hza, -, hzt, ht', hzt', est⟩ := hcorner h₂ h₁ h₁₂.symm hswap ht hb
      exact ⟨z, t', t, hza, hzb, ht', ht, hzt', hzt, est.symm⟩
    obtain ⟨b, hb, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hx) true
    rcases hplanes (sq x).plane with e | e | e <;> rw [e] at hb
    · have hA := hedge hb.symm (A := q₁) h₁.symm
      obtain ⟨y, hyx, hy0, hys, -⟩ := h.exists_levelPartner (hoff _) hA hx0
      obtain ⟨a, ha, hapl, hya⟩ := exists_face_of_boundary_ne_zero (s := sq y) (r := q₁)
        (right_ne_zero_of_mul (hys.trans_ne (neg_ne_zero.2 hA)))
      rcases hplanes (sq y).plane with e' | e' | e'
      · rw [e'] at hya
        refine absurd (h.injective (hya.trans ((octantFace_congr fun s hs => ?_).trans hb))) hyx
        rcases hplanes s with rfl | rfl | rfl
        exacts [absurd rfl hs, ha,
          (hside hy0 hya h₂ h₂).trans (hside hx0 hb.symm h₂ h₂).symm]
      · exact absurd e' hapl
      · rw [e'] at hya
        exact hend hy0 hya
    · obtain ⟨z, t', hz₁, hz₂, -, hzt, ht', hzt', est⟩ := hcorner h₁ h₂ h₁₂ hplanes hx0 hb.symm
      exact ⟨z, x, t', hz₁, hz₂, hx0, ht', hzt, hzt', est⟩
    · exact hend hx0 hb.symm
  -- a sector there that sees one sign
  have hbad : ∀ w : Lattice.Octant, SeesOneSign sq τ v w →
      ¬∀ a, SameSector (Set.range sq) v w a → a.side q₁ = !o.side q₁ := fun w hw hall => by
    rcases hsole w hw with hs | hs
    · simpa using hall o hs
    · simpa [Lattice.Octant.side_flip_of_ne o h₁] using hall _ hs
  have hsingle : ∀ {w : Lattice.Octant} {c₀ c₁ c₂ : ι}, sq c₀ = octantFace v w p →
      sq c₁ = octantFace v w q₁ → sq c₂ = octantFace v w q₂ → w.side q₁ = (!o.side q₁) →
      st c₁ w q₁ = st c₀ w p → st c₂ w q₂ = st c₀ w p → False := by
    intro w c₀ c₁ c₂ k₀ k₁ k₂ hw s₁ s₂
    have honly : ∀ a, SameSector (Set.range sq) v w a → a = w := fun a ha => by
      induction ha with
      | refl => rfl
      | tail _ hstep ih =>
        obtain ⟨s, hs, -⟩ := hstep
        subst ih
        rcases hplanes s with rfl | rfl | rfl
        exacts [absurd ⟨c₀, k₀⟩ hs, absurd ⟨c₁, k₁⟩ hs, absurd ⟨c₂, k₂⟩ hs]
    refine hbad w ⟨st c₀ w p, fun a s t ha ht => ?_⟩ fun a ha => by rw [honly a ha, hw]
    obtain rfl := honly a ha
    rcases hplanes s with rfl | rfl | rfl
    · rw [h.injective (ht.trans k₀.symm)]
    · rw [h.injective (ht.trans k₁.symm)]; exact s₁
    · rw [h.injective (ht.trans k₂.symm)]; exact s₂
  have hA := hedge e₁ (A := q₂) h₁₂
  obtain ⟨y, hy, hy0, hys, -⟩ := h.exists_levelPartner (hoff _) hA hy₁
  obtain ⟨a, ha, hapl, hya⟩ := exists_face_of_boundary_ne_zero (s := sq y) (r := q₂)
    (right_ne_zero_of_mul (hys.trans_ne (neg_ne_zero.2 hA)))
  rcases hplanes (sq y).plane with e | e | e
  rotate_left 1
  · -- two octants
    rw [e] at hya
    have hap : a.side p ≠ z.side p := fun k => hy (h.injective (hya.trans
      ((octantFace_congr fun s hs => by
        rcases hplanes s with rfl | rfl | rfl
        exacts [k, absurd rfl hs, ha]).trans e₁.symm)))
    have e₃ : sq y = octantFace v (z.flip p) q₁ := hya.trans (octantFace_congr fun s hs => by
      rcases hplanes s with rfl | rfl | rfl
      · rw [Lattice.Octant.side_flip_self]
        revert hap
        cases a.side s <;> cases z.side s <;> simp
      · exact absurd rfl hs
      · rw [Lattice.Octant.side_flip_of_ne z h₂, ha])
    have est₃ : st y (z.flip p) q₁ = st y₁ z q₁ := hsame hy₁ hy0 hy.symm e₁ e₃ h₁₂ h₁₂
      (z.side_flip_of_ne h₂) (flip_turn q₂ q₁ p z)
    obtain ⟨z', y₄, hw₁, hw₂, hwp, hy', hy₄, e₄, est₄⟩ := hcorner h₁ h₂ h₁₂ hplanes hy0 e₃
    obtain rfl : z' = z.flip p := Lattice.Octant.ext_side fun s => by
      rcases hplanes s with rfl | rfl | rfl
      exacts [hwp, hw₁.trans ((z.side_flip_of_ne h₁).trans hz₁).symm,
        hw₂.trans ((z.side_flip_of_ne h₂).trans hz₂).symm]
    by_cases hch : IsExposed (Set.range sq) v z p
    · obtain ⟨c, hc⟩ := hch
      have hc' : sq c = octantFace v (z.flip p) p := hc.trans (Lattice.octantFace_flip v z p).symm
      have hflip : st c (z.flip p) p = !st c z p := by
        show ((z.flip p).side p == _) = !(z.side p == _)
        rw [Lattice.Octant.side_flip_self]
        cases z.side p <;> cases (sq c).negSide (τ c) <;> rfl
      rcases Bool.eq_or_eq_not (st y₁ z q₁) (st c z p) with k | k
      · exact hsingle hc e₁ e₂ hz₁ k (est.trans k)
      · exact hsingle hc' e₃ e₄ ((z.side_flip_of_ne h₁).trans hz₁)
          (est₃.trans (k.trans hflip.symm)) (est₄.trans (est₃.trans (k.trans hflip.symm)))
    · have honly : ∀ a, SameSector (Set.range sq) v z a → a = z ∨ a = z.flip p := fun a ha => by
        induction ha with
        | refl => exact .inl rfl
        | tail _ hstep ih =>
          obtain ⟨s, hs, rfl⟩ := hstep
          rcases hplanes s with rfl | rfl | rfl
          · rcases ih with rfl | rfl
            exacts [.inr rfl, .inl (Lattice.Octant.flip_flip _ _)]
          · rcases ih with rfl | rfl
            exacts [absurd ⟨y₁, e₁⟩ hs, absurd ⟨y, e₃⟩ hs]
          · rcases ih with rfl | rfl
            exacts [absurd ⟨y₂, e₂⟩ hs, absurd ⟨y₄, e₄⟩ hs]
      refine hbad z ⟨st y₁ z q₁, fun b s t hb ht => ?_⟩ fun b hb => ?_
      · rcases honly b hb with rfl | rfl <;> rcases hplanes s with rfl | rfl | rfl
        · exact absurd ⟨t, ht⟩ hch
        · rw [h.injective (ht.trans e₁.symm)]
        · rw [h.injective (ht.trans e₂.symm)]; exact est
        · exact absurd ⟨t, ht.trans (Lattice.octantFace_flip v z _)⟩ hch
        · rw [h.injective (ht.trans e₃.symm)]; exact est₃
        · rw [h.injective (ht.trans e₄.symm)]; exact est₄.trans est₃
      · rcases honly b hb with rfl | rfl
        exacts [hz₁, (z.side_flip_of_ne h₁).trans hz₁]
  · exact absurd e hapl
  · -- one octant
    rw [e] at hya
    have ha₁ : a.side q₁ = z.side q₁ := (hside hy0 hya h₁ h₁).trans hz₁.symm
    have e₀ : sq y = octantFace v z p := hya.trans (octantFace_congr fun s hs => by
      rcases hplanes s with rfl | rfl | rfl
      exacts [absurd rfl hs, ha₁, ha])
    have est₀ := hsame hy₁ hy0 hy.symm e₁ e₀ h₁₂ h₂.symm rfl (corner_turn h₁₂ h₂.symm h₁ z)
    exact hsingle e₀ e₁ e₂ hz₁ est₀.symm (est.trans est₀.symm)

end FloerLinks.Detection
