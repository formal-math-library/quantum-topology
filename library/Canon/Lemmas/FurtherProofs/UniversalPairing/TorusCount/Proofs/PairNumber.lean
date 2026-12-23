/-
The number of pairs of commuting fibre classes of a manifold that is cut along a surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.BareNumber
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.FibrePairs

/-!
# The number of pairs of fibre classes

A closed three-manifold is cut into two parts along a surface.  The number of its pairs of fibre
classes is the sum of the numbers of inner pairs of the two parts, twice the number of the thick
pairs of one part, and the number of pairs of classes at the sides of the tori of the surface.

## Main definitions

* `UniversalPairing.torusPairs`: pairs of different classes at the same torus.

## Main results

* `UniversalPairing.IsSurfaceTree.exists_bijOn_torusPairs`: the pairs of fibre classes that meet a
  torus of the surface.
* `UniversalPairing.IsSurfaceTree.ncard_fibrePairs`: the number of pairs of fibre classes.
-/

open SimpleGraph MulAction Function Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

attribute [local instance] conjSubgroup

variable {Γ V : Type*} [Group Γ] [MulAction Γ V] {T : SimpleGraph V}
  {J : Type*} {L : J → Type*} [∀ t, Group (L t)] {θ : ∀ t, L t →* Γ} {p q : J → V}

/-- Pairs of different classes at the same torus. -/
def torusPairs (U : ∀ t, Set (PowerClass (L t))) : Set (Σ t, PowerClass (L t) × PowerClass (L t)) :=
  {s | s.2.1 ∈ U s.1 ∧ s.2.2 ∈ U s.1 ∧ s.2.1 ≠ s.2.2}

namespace IsSurfaceTree

section Edges

variable (hT : IsSurfaceTree Γ T)
include hT

/-- Two classes at a torus meet no other vertex. -/
theorem eq_or_eq_of_meets_of_ne {x y u : V} (hxy : T.Adj x y)
    (hL : IsTorusGroup (stabilizer Γ x ⊓ stabilizer Γ y)) {c d : PowerClass Γ} (hcd : c ≠ d)
    (hc1 : c ≠ .mk 1) (hd1 : d ≠ .mk 1) (hc : c.Meets (stabilizer Γ x ⊓ stabilizer Γ y))
    (hd : d.Meets (stabilizer Γ x ⊓ stabilizer Γ y)) (hcu : c.Meets (stabilizer Γ u))
    (hdu : d.Meets (stabilizer Γ u)) : u = x ∨ u = y := by
  by_contra! hne
  have key : ∀ {x y : V}, T.Adj x y → IsTorusGroup (stabilizer Γ x ⊓ stabilizer Γ y) →
      c.Meets (stabilizer Γ x ⊓ stabilizer Γ y) → d.Meets (stabilizer Γ x ⊓ stabilizer Γ y) →
        ¬ ∃ z, T.Adj x z ∧ z ≠ y ∧ Between T x u z := fun {x y} hxy hL hc hd ⟨z, hz, hzy, hz'⟩ => by
    have hm : ∀ {c : PowerClass Γ}, c.Meets (stabilizer Γ x ⊓ stabilizer Γ y) →
        c.Meets (stabilizer Γ u) → c.Meets (stabilizer Γ x ⊓ stabilizer Γ y ⊓ stabilizer Γ z) :=
      fun {c} hc hcu => hc.exists_mem_inf (PowerClass.Meets.of_between hT.isTree hT.adj_smul
        (v := x) (hc.imp fun _ h => ⟨h.1.1, h.2⟩) hcu hz')
    obtain ⟨k, hk, rfl⟩ := hm hc hcu
    obtain ⟨l, hl, rfl⟩ := hm hd hdu
    exact hcd (hT.mk_eq_mk hxy hz hzy.symm hL (fun e => hc1 (by rw [e])) (fun e => hd1 (by rw [e]))
      hk hl)
  rcases exists_adj_between_of_adj hT.isTree hxy hne.1 hne.2 with h | h
  · exact key hxy hL hc hd h
  · rw [inf_comm] at hL hc hd
    exact key hxy.symm hL hc hd h

/-- Different commuting classes that meet an edge meet a torus. -/
theorem isTorusGroup_of_commutes {x y : V} (hxy : T.Adj x y) {c d : PowerClass Γ} (hcd : c ≠ d)
    (hc1 : c ≠ .mk 1) (hd1 : d ≠ .mk 1) (h : c.Commutes d)
    (hc : c.Meets (stabilizer Γ x ⊓ stabilizer Γ y))
    (hd : d.Meets (stabilizer Γ x ⊓ stabilizer Γ y)) :
    IsTorusGroup (stabilizer Γ x ⊓ stabilizer Γ y) := by
  refine (hT.isTorusGroup_or hxy).resolve_right fun hH => hcd ?_
  obtain ⟨k, hk, rfl⟩ := hc
  obtain ⟨l, hl, rfl⟩ := hd
  obtain ⟨m, n, hm, hn, e⟩ := h.exists_zpow
  have hle : Subgroup.closure {k ^ m, l ^ n} ≤ stabilizer Γ x ⊓ stabilizer Γ y := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    exacts [zpow_mem hk m, zpow_mem hl n]
  have hcomm : ∀ a ∈ Subgroup.closure {k ^ m, l ^ n}, ∀ b ∈ Subgroup.closure {k ^ m, l ^ n},
      Commute a b := fun a ha b hb => by
    have := Subgroup.isMulCommutative_closure (k := {k ^ m, l ^ n}) (by
      rintro _ (rfl | rfl) _ (rfl | rfl)
      exacts [rfl, e, e.symm, rfl])
    exact congrArg Subtype.val (this.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  obtain ⟨⟨z, hz⟩, hcyc⟩ := hH _ hle hcomm
  have key : ∀ a ∈ Subgroup.closure {k ^ m, l ^ n}, a ≠ 1 → PowerClass.mk a = .mk z :=
    fun a ha ha1 => by
      obtain ⟨i, hi⟩ := hcyc ⟨a, ha⟩
      replace hi : z ^ i = a := congrArg Subtype.val hi
      rw [← hi]
      exact PowerClass.mk_zpow _ fun h0 => ha1 (by rw [← hi, h0, zpow_zero])
  rw [← PowerClass.mk_zpow k hm, ← PowerClass.mk_zpow l hn,
    key _ (Subgroup.subset_closure (.inl rfl)) fun e => hc1 (by rw [← PowerClass.mk_zpow k hm, e]),
    key _ (Subgroup.subset_closure (.inr rfl)) fun e => hd1 (by rw [← PowerClass.mk_zpow l hn, e])]

/-- **The pairs of fibre classes at the tori of the surface.** -/
theorem exists_bijOn_torusPairs (h : IsTorusSystem T θ p q) :
    ∃ F : (Σ t, PowerClass (L t) × PowerClass (L t)) → Set (PowerClass Γ × PowerClass Γ),
      Set.BijOn F (torusPairs fun t => sideClasses T (θ t) (p t) (q t) ∪
          sideClasses T (θ t) (q t) (p t))
        (orbit Γ '' {c | c ∈ fibrePairs Γ ∧ ∃ x y : V, T.Adj x y ∧
          c.1.Meets (stabilizer Γ x ⊓ stabilizer Γ y) ∧
          c.2.Meets (stabilizer Γ x ⊓ stabilizer Γ y)}) := by
  have hfib : ∀ t (c : PowerClass (L t)), IsFibreClass (c.map (θ t)) ↔ _ := fun t c =>
    hT.isFibreClass_map_iff (h.adj t) (h.isTorusGroup t) (h.injective t) (h.range_eq t)
  have hmeets : ∀ t (c : PowerClass (L t)),
      (c.map (θ t)).Meets (stabilizer Γ (p t) ⊓ stabilizer Γ (q t)) := fun t c => by
    rw [← h.range_eq, PowerClass.meets_range]
    exact ⟨c, rfl⟩
  refine ⟨fun s => orbit Γ (s.2.1.map (θ s.1), s.2.2.map (θ s.1)), ?_, ?_, ?_⟩
  · rintro ⟨t, c, d⟩ ⟨hc, hd, hcd⟩
    refine ⟨_, ⟨⟨(hfib t c).2 hc, (hfib t d).2 hd,
      (PowerClass.map_injective (h.injective t)).ne hcd, ?_⟩, p t, q t, h.adj t, hmeets t c,
      hmeets t d⟩, rfl⟩
    obtain ⟨x, rfl⟩ := PowerClass.mk_surjective c
    obtain ⟨y, rfl⟩ := PowerClass.mk_surjective d
    exact ⟨θ t x, θ t y, rfl, rfl, (h.isTorusGroup t).commute ((h.range_eq t).le ⟨x, rfl⟩)
      ((h.range_eq t).le ⟨y, rfl⟩)⟩
  · rintro ⟨t, c, d⟩ ⟨hc, hd, hcd⟩ ⟨t', c', d'⟩ ⟨hc', hd', hcd'⟩ e
    obtain ⟨γ, hγ⟩ := orbit_eq_iff.1 e.symm
    have h1 : γ • c.map (θ t) = c'.map (θ t') := congrArg Prod.fst hγ
    have h2 : γ • d.map (θ t) = d'.map (θ t') := congrArg Prod.snd hγ
    have hfc := (hfib t' c').2 hc'
    have hfd := (hfib t' d').2 hd'
    have key : ∀ u : V, (c.map (θ t)).Meets (stabilizer Γ u) →
        (d.map (θ t)).Meets (stabilizer Γ u) → γ • u = p t' ∨ γ • u = q t' := fun u hu hu' =>
      hT.eq_or_eq_of_meets_of_ne (h.adj t') (h.isTorusGroup t')
        ((PowerClass.map_injective (h.injective t')).ne hcd') hfc.ne_one hfd.ne_one (hmeets t' c')
        (hmeets t' d') (h1 ▸ (PowerClass.meets_stabilizer_smul γ).2 hu)
        (h2 ▸ (PowerClass.meets_stabilizer_smul γ).2 hu')
    obtain ⟨h3, h4⟩ := h.smul_eq_and
      (key (p t) ((hmeets t c).imp fun _ h => ⟨h.1.1, h.2⟩)
        ((hmeets t d).imp fun _ h => ⟨h.1.1, h.2⟩))
      (key (q t) ((hmeets t c).imp fun _ h => ⟨h.1.2, h.2⟩)
        ((hmeets t d).imp fun _ h => ⟨h.1.2, h.2⟩))
    obtain rfl := h.eq_of_smul_eq h3 h4
    have hfix : ∀ c : PowerClass (L t), γ • c.map (θ t) = c.map (θ t) := fun c => by
      obtain ⟨x, rfl⟩ := PowerClass.mk_surjective c
      rw [PowerClass.map_mk, PowerClass.smul_mk,
        ((h.isTorusGroup t).commute ⟨h3, h4⟩ ((h.range_eq t).le ⟨x, rfl⟩)).eq, mul_inv_cancel_right]
    rw [hfix] at h1 h2
    rw [PowerClass.map_injective (h.injective t) h1, PowerClass.map_injective (h.injective t) h2]
  · rintro _ ⟨⟨c, d⟩, ⟨⟨hc, hd, hcd, hcomm⟩, x, y, hxy, hcx, hdx⟩, rfl⟩
    obtain ⟨t, γ, hγ⟩ := h.exists_smul_eq hxy
      (hT.isTorusGroup_of_commutes hxy hcd hc.ne_one hd.ne_one hcomm hcx hdx)
    have e : γ • (stabilizer Γ (p t) ⊓ stabilizer Γ (q t)) = stabilizer Γ x ⊓ stabilizer Γ y := by
      rw [smul_inf_stabilizer]
      rcases hγ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, inf_comm]
    have key : ∀ {c : PowerClass Γ}, c.Meets (stabilizer Γ x ⊓ stabilizer Γ y) →
        ∃ c' : PowerClass (L t), γ • c'.map (θ t) = c := by
      rintro _ ⟨k, hk, rfl⟩
      rw [← e, ← h.range_eq] at hk
      obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hk
      exact ⟨.mk k, rfl⟩
    obtain ⟨c, rfl⟩ := key hcx
    obtain ⟨d, rfl⟩ := key hdx
    refine ⟨⟨t, c, d⟩, ⟨(hfib t c).1 ?_, (hfib t d).1 ?_, fun e => hcd (by
      dsimp only at e ⊢
      rw [e])⟩, ?_⟩
    · have := hc.smul γ⁻¹
      rwa [inv_smul_smul] at this
    · have := hd.smul γ⁻¹
      rwa [inv_smul_smul] at this
    · exact (orbit_smul γ _).symm

end Edges

variable {G E G' E' : Type*} [Group G] [MulAction G E] [Group G'] [MulAction G' E']
  {f : G →* Γ} {ε : E → V} {f' : G' →* Γ} {ε' : E' → V} {v w : V}
  (hT : IsSurfaceTree Γ T) (h : IsTorusSystem T θ p q) (hv : IsVertexModel T v f ε)
  (hw : IsVertexModel T w f' ε') (hvw : Odd (T.dist v w))
  (hcov : ∀ x : V, (∃ γ : Γ, γ • v = x) ∨ ∃ γ : Γ, γ • w = x)
include hT h hv hw hvw hcov

/-- **The number of pairs of fibre classes**, and the set of pairs at the tori of the surface, which
is finite. -/
theorem ncard_fibrePairs (hfin : (orbit Γ '' fibrePairs Γ).Finite) :
    (torusPairs fun t => sideClasses T (θ t) (p t) (q t) ∪
        sideClasses T (θ t) (q t) (p t)).Finite ∧
      fibrePairNumber Γ =
        (orbit G '' innerPairs G E).ncard + ((orbit G' '' innerPairs G' E').ncard +
          ((orbit G '' thickPairs G E).ncard + ((orbit G '' thickPairs G E).ncard +
            (torusPairs fun t => sideClasses T (θ t) (p t) (q t) ∪
              sideClasses T (θ t) (q t) (p t)).ncard))) := by
  set Z : V → Set (PowerClass Γ × PowerClass Γ) := fun v => {c | c ∈ fibrePairs Γ ∧ ∃ γ : Γ,
    ∀ u : V, c.1.Meets (stabilizer Γ u) ∧ c.2.Meets (stabilizer Γ u) ↔ u = γ • v}
  set X : Set (PowerClass Γ × PowerClass Γ) := {c | c ∈ fibrePairs Γ ∧ c.2.IsHorizontal V}
  set Y : Set (PowerClass Γ × PowerClass Γ) := {c | c ∈ fibrePairs Γ ∧
      ∃ x y : V, T.Adj x y ∧ c.1.Meets (stabilizer Γ x ⊓ stabilizer Γ y) ∧
        c.2.Meets (stabilizer Γ x ⊓ stabilizer Γ y)} with hY
  have hmeets : ∀ (γ : Γ) (c : PowerClass Γ) (u : V), (γ • c).Meets (stabilizer Γ u) ↔
      c.Meets (stabilizer Γ (γ⁻¹ • u)) := fun γ c u => by
    rw [← PowerClass.meets_stabilizer_smul (c := c) (v := γ⁻¹ • u) γ, smul_inv_smul]
  have hZ : ∀ v, ∀ γ : Γ, ∀ c ∈ Z v, γ • c ∈ Z v := fun v γ c ⟨hc, δ, hδ⟩ =>
    ⟨smul_mem_fibrePairs hc γ, γ * δ, fun u => by
      rw [Prod.smul_fst, Prod.smul_snd, hmeets, hmeets, hδ, inv_smul_eq_iff, mul_smul]⟩
  have hX : ∀ γ : Γ, ∀ c ∈ X, γ • c ∈ X := fun γ c ⟨hc, hh⟩ =>
    ⟨smul_mem_fibrePairs hc γ, fun u hu => hh _ ((hmeets γ _ u).1 hu)⟩
  have hX' : ∀ γ : Γ, ∀ c ∈ Prod.swap '' X, γ • c ∈ Prod.swap '' X := by
    rintro γ _ ⟨c, hc, rfl⟩
    exact ⟨γ • c, hX γ c hc, rfl⟩
  have hsymm : ∀ {c d : PowerClass Γ}, (c, d) ∈ fibrePairs Γ → (d, c) ∈ fibrePairs Γ :=
    fun ⟨hc, hd, hne, hcd⟩ => ⟨hd, hc, hne.symm, hcd.symm⟩
  -- at most one of the classes is horizontal
  have hone : ∀ {c d : PowerClass Γ}, (c, d) ∈ X → ¬ c.IsHorizontal V := fun ⟨hc, hh⟩ hh' => by
    obtain ⟨k, hk, e⟩ := hT.meets_axisFixer hc hh
    obtain ⟨u, hu⟩ := PowerClass.exists_livesAt hT.isTree hT.adj_smul _
    exact hh' u ⟨k, PowerClass.mem_axisFixer.1 hk u hu, e⟩
  have e : fibrePairs Γ = Z v ∪ (Z w ∪ (X ∪ (Prod.swap '' X ∪ Y))) := by
    refine subset_antisymm ?_ ?_
    · rintro ⟨c, d⟩ hcd
      by_cases hd : d.IsHorizontal V
      · exact .inr (.inr (.inl ⟨hcd, hd⟩))
      by_cases hc : c.IsHorizontal V
      · exact .inr (.inr (.inr (.inl ⟨(d, c), ⟨hsymm hcd, hc⟩, rfl⟩)))
      rw [PowerClass.IsHorizontal] at hc hd
      push Not at hc hd
      obtain ⟨u₁, hc⟩ := hc
      obtain ⟨u₂, hd⟩ := hd
      obtain ⟨u, hcu, hdu⟩ := hcd.2.2.2.exists_meets hT.isTree hT.adj_smul hc hd
      by_cases h2 : ∀ u' : V, c.Meets (stabilizer Γ u') ∧ d.Meets (stabilizer Γ u') → u' = u
      · rcases hcov u with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
        · exact .inl ⟨hcd, γ, fun u' => ⟨h2 u', fun e => e ▸ ⟨hcu, hdu⟩⟩⟩
        · exact .inr (.inl ⟨hcd, γ, fun u' => ⟨h2 u', fun e => e ▸ ⟨hcu, hdu⟩⟩⟩)
      push Not at h2
      obtain ⟨u', ⟨hcu', hdu'⟩, hne⟩ := h2
      obtain ⟨x, hx, hx'⟩ := exists_adj_between hT.isTree hne.symm
      exact .inr (.inr (.inr (.inr ⟨hcd, u, x, hx,
        hcu.exists_mem_inf (hcu.of_between hT.isTree hT.adj_smul hcu' hx'),
        hdu.exists_mem_inf (hdu.of_between hT.isTree hT.adj_smul hdu' hx')⟩)))
    · rintro c (hc | hc | hc | hc | hc)
      · exact hc.1
      · exact hc.1
      · exact hc.1
      · obtain ⟨c, hc, rfl⟩ := hc
        exact hsymm hc.1
      · exact hc.1
  have hZY : ∀ {v : V} {c : PowerClass Γ × PowerClass Γ}, c ∈ Z v → c ∉ Y :=
    fun ⟨_, γ, hγ⟩ ⟨_, x, y, hxy, hc, hd⟩ => hxy.ne
      (((hγ x).1 ⟨hc.imp fun _ h => ⟨h.1.1, h.2⟩, hd.imp fun _ h => ⟨h.1.1, h.2⟩⟩).trans
        ((hγ y).1 ⟨hc.imp fun _ h => ⟨h.1.2, h.2⟩, hd.imp fun _ h => ⟨h.1.2, h.2⟩⟩).symm)
  have hmono : ∀ {A B : Set (PowerClass Γ × PowerClass Γ)}, (orbit Γ '' (A ∪ B)).Finite →
      (orbit Γ '' B).Finite := fun h => h.subset (Set.image_mono Set.subset_union_right)
  rw [fibrePairNumber]
  rw [e] at hfin ⊢
  obtain ⟨F, hF⟩ := hT.exists_bijOn_torusPairs h
  rw [← hY] at hF
  refine ⟨hF.finite_iff_finite.2 (hmono (hmono (hmono (hmono hfin)))), ?_⟩
  rw [← hF.injOn.ncard_image, hF.image_eq,
    ncard_image_orbit_union (hZ v) ?_ hfin, ncard_image_orbit_union (hZ w) ?_ (hmono hfin),
    ncard_image_orbit_union hX ?_ (hmono (hmono hfin)),
    ncard_image_orbit_union hX' ?_ (hmono (hmono (hmono hfin))),
    ncard_image_orbit_map (e := id) surjective_id Prod.swap_injective fun _ _ => rfl,
    hT.ncard_innerPairs hv, hT.ncard_innerPairs hw,
    hT.ncard_thickPairs hv fun x y => hT.exists_smul_eq_or hcov]
  · rintro _ ⟨⟨c, d⟩, hc, rfl⟩ ⟨-, x, y, -, ⟨k, hk, e⟩, -⟩
    exact hc.2 x ⟨k, hk.1, e⟩
  · rintro ⟨c, d⟩ hc (⟨⟨d', c'⟩, hc', e⟩ | ⟨-, x, y, -, -, ⟨k, hk, e⟩⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact hone hc hc'.2
    · exact hc.2 x ⟨k, hk.1, e⟩
  · rintro ⟨c, d⟩ hc (⟨-, hP⟩ | ⟨⟨d', c'⟩, hc', e⟩ | hP)
    · exact hP _ ((hc.2.choose_spec _).2 rfl).2
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact hc'.2 _ ((hc.2.choose_spec _).2 rfl).1
    · exact hZY hc hP
  · rintro ⟨c, d⟩ hc (⟨-, δ, hδ⟩ | ⟨-, hP⟩ | ⟨⟨d', c'⟩, hc', e⟩ | hP)
    · exact hT.smul_ne_smul hvw _ δ ((hδ _).1 ((hc.2.choose_spec _).2 rfl))
    · exact hP _ ((hc.2.choose_spec _).2 rfl).2
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact hc'.2 _ ((hc.2.choose_spec _).2 rfl).1
    · exact hZY hc hP

end IsSurfaceTree

end UniversalPairing
