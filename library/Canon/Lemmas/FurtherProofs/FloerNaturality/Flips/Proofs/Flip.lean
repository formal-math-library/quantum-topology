/-
The flip of the two sides of a splitting surface is read by towers.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.DoubleLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensExists
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Rolling

/-!
# The flip of the two sides

Steps lead from the other side of a splitting surface to the complement of a lens over it, from
there by rolling the basepoint over the edge to the complement of a lens over the side, and back to
the side. On the double of the surface the composite is read by two towers, one along circles that
bound on the one side, one along circles that bound on the other.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.Lens.IsOpposite.isUpperCollapse`: the maps of the
  double for the other side;
* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_flip`: the flip and its readings.
-/

noncomputable section

open CategoryTheory Set Filter Function Canon FloerAnalysis FundamentalGroup
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {V : BasedSide X} {R : SideReading S T}

namespace SideReading.Lens

/-- A diffeomorphism carries a pair there and back. -/
private theorem map_comp_inv {F F' : BasedSurface} (g : Diffeo F F') {P Q : T.Pair F}
    {Q' : T.Pair F'} (h : P = Q) (h' : T.move g Q = Q') (h'' : T.move g P = Q') {A : C}
    (b : A ≅ T.obj P) :
    ((b ≪≫ T.map g rfl) ≪≫ eqToIso (congrArg T.obj h'')).hom ≫ (T.map g h').inv =
      (b ≪≫ eqToIso (congrArg T.obj h)).hom := by
  subst h h'
  simp

/-- **The maps of the double for the other side.** The roll carries the lens to the lens over the
other side, and the maps of the latter have the faces exchanged. -/
theorem IsOpposite.isUpperCollapse {L : R.Lens V} {L' : R.Lens (otherSide V)}
    {σ : R.surface (otherSide V) ≃ₘ⟮𝓡 2, 𝓡 2⟯ R.surface V} (ho : L.IsOpposite L' σ) {c : ℝ}
    (hc : 0 < c) {r : X.carrier → X.carrier} (hr : Injective r)
    (hrf : ∀ x, c ≤ L.height x → ∀ t ∈ Icc (0 : ℝ) 3,
      r (L.flow t (R.incl V x)) = L.flow (t - 2 - 2 * L.height x) (R.incl V x))
    {g : Diffeo (R.surface L.side) (R.surface L'.side)}
    (hg : ∀ x, R.incl L'.side (g x) = r (R.incl L.side x))
    {p q : C(R.surface L'.side, R.surface (otherSide V))} (h : L'.IsCollapse p q) :
    L.IsUpperCollapse c σ (p.comp ⟨g, g.toDiffeomorph.continuous⟩)
      (q.comp ⟨g, g.toDiffeomorph.continuous⟩) := by
  have hσ : ∀ x, R.incl (otherSide V) (σ.symm x) = R.incl V x := fun x => by
    rw [← ho.incl_eq, σ.apply_symm_apply]
  -- the roll over a high point
  have key : ∀ y x t, c < L.height x → R.incl L.side y = L.flow t (R.incl V x) →
      R.incl L'.side (g y) =
        L'.flow (2 + 2 * L.height x - t) (R.incl (otherSide V) (σ.symm x)) := by
    intro y x t hx hy
    have h1 := L.isLensHeight.mem_Icc x
    have h2 : t ∈ Icc (0 : ℝ) 3 := by
      rcases L.eq_zero_or_eq (by linarith) hy with rfl | rfl
      · exact ⟨le_rfl, by norm_num⟩
      · constructor <;> linarith [h1.2]
    rw [hg, hy, hrf x hx.le t h2, ho.flow_eq, hσ]
    congr 1
    ring
  have hq : ∀ y x t, c < L.height x → R.incl L.side y = L.flow t (R.incl V x) →
      q (g y) = σ.symm x := by
    intro y x t hx hy
    obtain ⟨t', -, ht'⟩ := h.exists_flow_eq (g y)
    exact (L'.eq_of_flow_eq (ht'.symm.trans (key y x t hx hy))).2
  have hle : ∀ y x t, L.height x ≤ c → R.incl L.side y = L.flow t (R.incl V x) →
      L.height (σ (q (g y))) ≤ c := by
    intro y x t hx hy
    by_contra! hlt
    obtain ⟨t', -, ht'⟩ := h.exists_flow_eq (g y)
    have h1 := L.isLensHeight.mem_Icc (σ (q (g y)))
    have h2 : 2 + 2 * L.height (σ (q (g y))) - t' ∈ Icc (0 : ℝ) 3 := by
      rcases L'.eq_zero_or_eq (by rw [ho.height_eq]; linarith) ht' with rfl | rfl
      · constructor <;> linarith [h1.2]
      · rw [ho.height_eq]
        constructor <;> linarith
    have h3 := hrf _ hlt.le _ h2
    rw [hg, ho.flow_eq, ← ho.incl_eq] at ht'
    have h4 := hr (ht'.trans ((congrArg (L.flow · _) (by ring)).trans h3.symm))
    have h5 := (L.eq_of_flow_eq (hy.symm.trans h4)).2
    exact hlt.not_ge (h5 ▸ hx)
  refine ⟨⟨?_, ?_⟩, fun y x t hx hy => ?_, fun y x hx hy => ?_, fun y x hx hy => ?_,
    fun y x t hx hy => ⟨?_, hle y x t hx hy⟩⟩
  · exact (congrArg p g.map_point).trans h.map_point.1
  · exact (congrArg q g.map_point).trans h.map_point.2
  · exact (congrArg σ (hq y x t hx hy)).trans (σ.apply_symm_apply x)
  · have h1 := hq y x _ hx hy
    have h2 := key y x _ hx hy
    rw [sub_self, L'.isCollared.isFlowOf.map_zero, ← h1] at h2
    have h3 := h.lower (g y) (by rw [h1, ho.height_eq, σ.apply_symm_apply]; linarith) h2
    exact (congrArg σ (h3.trans h1)).trans (σ.apply_symm_apply x)
  · have h0 : R.incl L.side y = L.flow 0 (R.incl V x) := by
      rw [hy, L.isCollared.isFlowOf.map_zero]
    have h1 := hq y x _ hx h0
    have h2 := key y x _ hx h0
    refine (congrArg σ (h.upper (g y) (by rw [h1, ho.height_eq, σ.apply_symm_apply]; linarith)
      fun h3 => ?_)).trans ho.centre_eq
    rw [← L'.isCollared.isFlowOf.map_zero (R.incl (otherSide V) (q (g y))), h2] at h3
    linarith [(L'.eq_of_flow_eq h3).1]
  · have h1 := hle y x t hx hy
    show L.height (σ (p (g y))) ≤ c
    rcases le_total (L'.height (q (g y))) (-1 / 2) with h2 | h2
    · have h3 := h.hole (g y) h2
      rw [ho.height_eq] at h3
      linarith
    · by_cases h3 : R.incl L'.side (g y) = R.incl (otherSide V) (q (g y))
      · rwa [h.lower (g y) h2 h3]
      · rw [h.upper (g y) h2 h3, ho.centre_eq]
        linarith [L.isLensHeight.apply_lt]

variable (L : R.Lens V) {c : ℝ} {σ : R.surface (otherSide V) ≃ₘ⟮𝓡 2, 𝓡 2⟯ R.surface V}

/-- There are maps of the double for the side. -/
theorem exists_isCollapse : ∃ p q, L.IsCollapse p q := by
  obtain ⟨a, ha⟩ := L.exists_isCore
  obtain ⟨p, q, -, h1, h2, h3, h4, -⟩ := L.exists_collapse ha
  exact ⟨p, q, h1, h2, h3, h4⟩

/-- The lens over the other side, the roll to it, and the maps of the double. -/
theorem exists_roll_of_isOpposite (hc : 0 < c)
    (hσ : ∀ y, R.incl V (σ y) = R.incl (otherSide V) y) :
    ∃ (L' : R.Lens (otherSide V)) (r : BasedDiffeomorphism X X) (_ : r.IsIsotopicToId)
      (_ : r.toDiffeomorph '' L.side.carrier = L'.side.carrier)
      (g : Diffeo (R.surface L.side) (R.surface L'.side)), L.IsOpposite L' σ ∧
      (∀ x, R.incl L'.side (g x) = r (R.incl L.side x)) ∧
      ∀ x, c ≤ L.height x → ∀ t ∈ Icc (0 : ℝ) 3,
        r (L.flow t (R.incl V x)) = L.flow (t - 2 - 2 * L.height x) (R.incl V x) := by
  obtain ⟨L', σ', ho⟩ := L.exists_isOpposite
  obtain rfl : σ' = σ := Diffeomorph.ext fun y =>
    (R.isSmoothEmbedding V).isEmbedding.injective ((ho.incl_eq y).trans (hσ y).symm)
  obtain ⟨r, hr, hrs, hrf, -⟩ := L.exists_roll L' ho.time_eq ho.flow_eq ho.fold_eq (fun x y h => by
    rw [ho.height_eq, (R.isSmoothEmbedding V).isEmbedding.injective ((ho.incl_eq y).trans h)]) hc
  obtain ⟨g, hg⟩ := R.exists_diffeo r hrs
  exact ⟨L', r, hr, hrs, g, ho, hg, hrf⟩

/-- There are maps of the double for the other side. -/
theorem exists_isUpperCollapse (hc : 0 < c) (hσ : ∀ y, R.incl V (σ y) = R.incl (otherSide V) y) :
    ∃ p q, L.IsUpperCollapse c σ p q := by
  obtain ⟨L', r, -, -, g, ho, hg, hrf⟩ := L.exists_roll_of_isOpposite hc hσ
  obtain ⟨p, q, h⟩ := L'.exists_isCollapse
  exact ⟨_, _, ho.isUpperCollapse hc r.toDiffeomorph.injective hrf hg h⟩

/-- **The flip of the two sides.** Steps from the other side to the side are read on the double of
the surface by two towers: one along upper copies of circles that bound outside the side, and one
along lower copies of circles that bound in it. The part of the surface below the height `c` is in a
disc. -/
theorem exists_flip (hT : T.TowersAgree) (hn : S.IsNatural) [(T.upper (R.pair V)).Normal]
    [(T.upper (R.pair (otherSide V))).Normal] (hc : 0 < c)
    (hσ : ∀ y, R.incl V (σ y) = R.incl (otherSide V) y)
    {d : EuclideanSpace ℝ (Fin 2) → R.surface V} (hd : Topology.IsOpenEmbedding d)
    (hdL : ∀ x, L.height x ≤ c → x ∈ range d) :
    ∃ φ : S.obj (otherSide V) ≅ S.obj V, S.IsCompositeOff (fun _ => True) ∅ φ ∧
      ∀ {p q : C(R.surface L.side, R.surface V)} (h : L.IsCollapse p q)
        {p' q' : C(R.surface L.side, R.surface (otherSide V))} (h' : L.IsUpperCollapse c σ p' q')
        {t : Tower (R.surface V) (R.surface L.side)}
        {t' : Tower (R.surface (otherSide V)) (R.surface L.side)}
        (hP : T.towerPair t (R.pair V) = R.pair L.side)
        (hP' : T.towerPair t' (R.pair (otherSide V)) = R.pair L.side),
        t.IsOver ((MonoidHom.id _).prod (QuotientGroup.mk' (T.upper (R.pair V))))
          (MonoidHom.snd _ _) h.loops →
        (∀ {G : Type} [Group G] {ψ : R.surface L.side → R.surface L.side → G},
          (R.surface L.side).IsCocycle ψ →
            (∀ γ γ', L.IsUpperCopy γ γ' → (T.upper (R.pair V)).Bounds γ → Killed ψ γ'.range) →
              t.Extends ψ) →
        t'.IsOver ((MonoidHom.id _).prod (QuotientGroup.mk' (T.upper (R.pair (otherSide V)))))
          (MonoidHom.snd _ _) h'.loops →
        (∀ {G : Type} [Group G] {ψ : R.surface L.side → R.surface L.side → G},
          (R.surface L.side).IsCocycle ψ →
            (∀ γ γ', L.IsLowerCopy c σ γ γ' → (T.upper (R.pair (otherSide V))).Bounds γ →
              Killed ψ γ'.range) → t'.Extends ψ) →
        φ.hom ≫ R.hom V ≫ (T.towerBend t (R.pair V) ≪≫ eqToIso (congrArg T.obj hP)).hom =
          R.hom (otherSide V) ≫
            (T.towerBend t' (R.pair (otherSide V)) ≪≫ eqToIso (congrArg T.obj hP')).hom := by
  obtain ⟨L', r, hr, hrs, g, ho, hg, hrf⟩ := L.exists_roll_of_isOpposite hc hσ
  obtain ⟨p₀, q₀, h₀, φ, K, -, hφ, hR⟩ := L.exists_reading hT hn
  obtain ⟨p₁, q₁, h₁, φ₁, K₁, -, hφ₁, hR₁⟩ := L'.exists_reading hT hn
  refine ⟨φ₁ ≪≫ (S.carry r hr hrs).symm ≪≫ φ.symm, ?_,
    fun h p' q' h' t t' hP hP' ht hk ht' hk' => ?_⟩
  · exact (hφ₁.mono (fun _ _ => trivial) (empty_subset _)).trans
      ((SideFunctor.IsCompositeOff.carry r hr trivial trivial hrs (by simp)).symm.trans
        (hφ.mono (fun _ _ => trivial) (empty_subset _)).symm)
  have hm := R.move_pair r hr hrs g hg
  have hP₁ : T.towerPair (.move g t') (R.pair (otherSide V)) = R.pair L'.side :=
    (congrArg (T.move g) hP').trans hm
  have h1 := hR₁ (t := .move g t') hP₁ ?_ ?_
  · have h2 : (S.carry r hr hrs).inv ≫ R.hom L.side = R.hom L'.side ≫ (T.map g hm).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, R.carry_hom r hr hrs g hg, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [← hR hP (h.loops_eq h₀ hd (fun x hx => hdL x (by linarith)) ▸ ht) hk, Iso.trans_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, h2, ← Category.assoc, h1, Category.assoc]
    exact congrArg (R.hom (otherSide V) ≫ ·) (map_comp_inv g hP' hm hP₁ (T.towerBend t' _))
  · have h2 := ho.isUpperCollapse hc r.toDiffeomorph.injective hrf hg h₁
    rw [h'.loops_eq hc h2 hd hdL] at ht'
    show t'.IsOver _ _ (h₁.loops.comp g.loops)
    convert ht' using 1
    exact MonoidHom.ext fun x => Prod.ext (mapOfEq_comp p₁ _ g.map_point h₁.map_point.1 _ x)
      (congrArg (QuotientGroup.mk' _) (mapOfEq_comp q₁ _ g.map_point h₁.map_point.2 _ x))
  · intro G _ ψ hψ hk₁
    refine hk' (isLocalCocycle_comap hψ (g := fun x : ({(R.surface L.side).point}ᶜ : Set _) =>
      (⟨g x, fun h => x.2 (g.toDiffeomorph.injective (h.trans g.map_point.symm))⟩ :
        ({(R.surface L'.side).point}ᶜ : Set _)))
          ((g.toDiffeomorph.continuous.comp continuous_subtype_val).subtype_mk _)) ?_
    intro γ γ' hγ hB
    have h2 := hk₁ γ (γ'.mapDiffeomorph g.toDiffeomorph) ⟨fun s => ?_, fun s => ?_⟩ hB
    · rw [SimpleClosedCurve.range_mapDiffeomorph] at h2
      exact h2.comap g.toDiffeomorph.continuous
    · rw [ho.height_eq]
      exact hc.trans (hγ.1 s)
    · rw [SimpleClosedCurve.mapDiffeomorph_apply]
      refine (hg (γ' s)).trans ?_
      rw [hγ.2 s, ← L.isCollared.isFlowOf.map_zero (R.incl V (σ (γ s))), hrf _ (hγ.1 s).le 0
        ⟨le_rfl, by norm_num⟩, ho.flow_eq, ho.height_eq, ← ho.incl_eq]
      congr 1
      ring

end SideReading.Lens

end FurtherProofs.FloerNaturality

end
