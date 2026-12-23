/-
Composites of steps off a core of a side, read by towers of handles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TowerComposites
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.CoreLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.TowerDiscs

/-!
# Composites of steps read by towers

A composite of steps off a core of a side `U` leads to a side `W` with the same core. In a theory of
bends it is the composite of the bends of every tower from the boundary of `U` to that of `W` which
has the right discs and lies over the right homomorphism: the one that is given by the collapse of
`W` to the boundary of `U`, and by the way from `W` to `U` outside the core.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.hom_eq_towerBend`
-/

noncomputable section

open CategoryTheory Set Filter Function Metric Canon FloerAnalysis FundamentalGroup IsLocalCocycle
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {U V W : BasedSide X} {N : Set X.carrier}

namespace SideReading

variable {R : SideReading S T}

/-- A cocycle that extends over the last side without the set extends over a tower when those of the
first side extend over the part of the tower below it. -/
theorem IsTower.extends_append {G : Type} [Group G] {F : BasedSurface}
    {t₀ : Tower F (R.surface U)} {t : Tower (R.surface U) (R.surface V)} (ht : R.IsTower N U t)
    (hN : frontier U.carrier ∩ N = {X.basepoint})
    (h₀ : ∀ {φ : R.surface U → R.surface U → G}, (R.surface U).IsCocycle φ →
      R.ExtendsOff N U φ → t₀.Extends φ)
    {φ : R.surface V → R.surface V → G} (hφ : (R.surface V).IsCocycle φ)
    (h : R.ExtendsOff N V φ) : (t₀.append t).Extends φ := by
  induction ht with
  | refl => exact h₀ hφ h
  | @bend V W ψ t ht hψ hw hψN K e d hc he hh ih =>
    obtain ⟨φ', u, hφ', hu, h'⟩ := h.exists_old hψ hψN hc hh
      ((ht.bend hψ hw hψN hc he hh).incl_mem_iff hN) (ht.incl_mem_iff hN)
    exact ⟨φ', u, hφ', hu, ih (hφ'.comp d) h'⟩

/-- **Composites of steps off a core are read by towers.** -/
theorem hom_eq_towerBend (R : SideReading S T) (hT : T.TowersAgree) (hn : S.IsNatural)
    {f a k : X.carrier → ℝ} {Z : X.carrier → E3} {Φ : ℝ → X.carrier → X.carrier}
    (hf : IsMorseFunction (𝓡 3) f) (ha : IsSplitting f Z a) (hk : IsSplitting f Z k)
    (hΦ : IsFlowOf Φ Z) (haw : a X.basepoint = 0) (hkw : k X.basepoint = 0)
    (hle : ∀ x, x ≠ X.basepoint → a x ≤ 0 → k x < 0) (hU : U.carrier = {x | k x < 0})
    {P : BasedSide X → Prop} {φ : S.obj U ≅ S.obj W} (hφ : S.IsCompositeOff P {x | a x ≤ 0} φ)
    {c : X.carrier → R.surface U} (hc : ContinuousOn c (closure W.carrier ∩ {x | 0 ≤ a x}))
    (hcL : ∀ x, a x = 0 → ∃ t, Φ t x = R.incl U (c x))
    {p q : C(R.surface W, R.surface U)} (hp : ∀ x, p x = c (R.incl W x))
    (hp₀ : p (R.surface W).point = (R.surface U).point)
    (hq₀ : q (R.surface W).point = (R.surface U).point)
    (hq : ∃ H : ℝ → R.surface W → X.carrier, Continuous (uncurry H) ∧ (∀ x, H 0 x = R.incl W x) ∧
      (∀ x, H 1 x = R.incl U (q x)) ∧ (∀ s x, 0 ≤ a (H s x)) ∧
        ∀ s, H s (R.surface W).point = X.basepoint)
    [(T.upper (R.pair U)).Normal] {t : Tower (R.surface U) (R.surface W)}
    (hP : T.towerPair t (R.pair U) = R.pair W)
    (ht : t.IsOver ((MonoidHom.id _).prod (QuotientGroup.mk' (T.upper (R.pair U))))
      (MonoidHom.snd _ _)
      ((mapOfEq p hp₀).prod ((QuotientGroup.mk' (T.upper (R.pair U))).comp (mapOfEq q hq₀))))
    (hd : ∀ {G : Type} [Group G] {ψ : R.surface W → R.surface W → G}, (R.surface W).IsCocycle ψ →
      R.ExtendsOff {x | a x ≤ 0} W ψ → t.Extends ψ) :
    φ.hom ≫ R.hom W =
      R.hom U ≫ (T.towerBend t (R.pair U) ≪≫ eqToIso (congrArg T.obj hP)).hom := by
  obtain ⟨G, H, _, _, s, χ, θ, hs⟩ := R.exists_isCoreCollar hf hΦ ha hk haw hkw hle hU
  have hA : {x | a x ≤ 0}ᶜ ⊆ {x | 0 ≤ a x} := fun x (hx : ¬a x ≤ 0) => (not_le.1 hx).le
  -- the composite is a fraction of composites of bends
  have h0 : IsFraction {x | a x ≤ 0} (Iso.refl (S.obj U)) :=
    ⟨U, U, _, _, .refl, .refl, by rw [Iso.refl_trans]; exact .refl hn _⟩
  obtain ⟨hWN, h1⟩ := isFraction_trans_iff hn (bendsCommute_of_bendsAgreeOff hn
    fun hf ha hh haw hhw hle hU => R.bendsAgreeOff hT hf ha hh haw hhw hle hU)
    (isClosed_le ha.cut.contMDiff.continuous continuous_const) haw.le hφ
  replace hWN := hWN.trans hs.frontier_inter
  obtain ⟨V, V', σ, σ', hσ, hσ', d, hdi, hV, hdN, e⟩ := (h1 hs.frontier_inter.subset U _).2 h0
  rw [Iso.refl_trans] at e
  have hdN' : ∀ x, a x ≤ 0 → d x = x := fun x hx => (hdN x hx).self_of_nhds
  obtain ⟨τ, hτP, hτ, h2⟩ := R.exists_isTower hσ
  obtain ⟨τ', hτP', hτ', h2'⟩ := R.exists_isTower hσ'
  obtain ⟨g, hg⟩ := R.exists_diffeo d hV
  -- the cocycle of the side `W`
  have hφ₀ := hs.isCollarCocycle hc fun x hx => let ⟨t, ht⟩ := hcL x hx; hs.apply_eq x hx t _ ht
  have hW := hφ₀.isCocycleOn.isLocalCocycle_comp (R.incl W).continuous
    (IsTower.refl.incl_mem_inter hWN hA haw.ge)
  obtain ⟨ρ, hρ, hρ'⟩ := hs.exists_isOver haw hφ₀ hW hWN hτ hτ' hdN' hV hg
  -- the tower `t` lies over its holonomy
  have ht' : t.IsOver hs.holonomy (MonoidHom.snd G H) (hW.holonomy (R.surface W).point) := by
    obtain ⟨M, hMc, hM0, hM1, hMa, hMw⟩ := hq
    have h3 := isLocalCocycle_comap hs.isLocalCocycle p.continuous
    have h4 := isLocalCocycle_comap hs.isLocalCocycle_incl q.continuous
    have h5 := hs.isCocycleOn.isLocalCocycle_comp (R.incl W).continuous fun x => by
      rw [← hM0]
      exact hMa 0 x
    have h6 : h4.holonomy (R.surface W).point = h5.holonomy (R.surface W).point := by
      obtain ⟨u, hu, hu'⟩ := hs.isCocycleOn.exists_gauge_of_homotopy (S := univ) hMc.continuousOn
        fun x _ => hMa x.1 x.2
      refine holonomy_eq_of_gauge h4 h5 (hu _ (mem_univ _) fun s _ => (hMw s).trans (hMw 0).symm)
        fun x => ?_
      have h7 := hu' x (mem_univ x)
      simpa only [nhdsWithin_univ, uncurry_apply_pair, hM0, hM1] using h7
    have h7 : hW.holonomy (R.surface W).point =
        (h3.holonomy (R.surface W).point).prod (h5.holonomy (R.surface W).point) := by
      rw [← holonomy_prodMk h3 h5 (isLocalCocycle_prodMk h3 h5)]
      exact holonomy_eq_of_gauge _ _ (u := fun _ => 1) rfl fun x => .of_forall fun y => by simp [hp]
    let η := QuotientGroup.lift (T.upper (R.pair U))
      (hs.isLocalCocycle_incl.holonomy (R.surface U).point) hs.upper_eq.le
    have h8 := ht.map (α := (hs.isLocalCocycle.holonomy (R.surface U).point).prodMap η) (β := η)
      (κ' := MonoidHom.snd G H) rfl
    rw [h7, ← h6, ← holonomy_comp_mapOfEq hs.isLocalCocycle hp₀ h3,
      ← holonomy_comp_mapOfEq hs.isLocalCocycle_incl hq₀ h4]
    exact h8
  -- it is read together with the bends after the composite
  have hPV : T.towerPair (t.append τ) (R.pair U) = R.pair V := by
    rw [← T.towerPair_append, hP, hτP]
  have hdt : Tower.SameDiscs τ' (.move g (t.append τ)) := by
    refine Tower.sameDiscs_of_extends fun {K} _ ψ hψ h => ?_
    refine hτ.extends_append (φ := fun x y => ψ (g x) (g y)) hWN hd (hψ.comp g)
      (((hτ'.extends_iff hs.frontier_inter hs.extendsOff hψ).1 h).comp d.toDiffeomorph.continuous
        (fun x hx => hV.subset (mem_image_of_mem _ hx)) (fun x hx => ?_) hg)
    rwa [← d.toDiffeomorph.injective (hdN' _ hx)]
  have h9 := hom_eq_of_carry (hP := hPV) (hP' := hτP') hT h2' hs.injective_holonomy hs.upper_eq hdi
    hV e hg (ht'.append hρ) hρ' fun hψ => (hdt hψ).symm
  refine (cancel_mono (T.towerBend τ (R.pair W) ≪≫ eqToIso (congrArg T.obj hτP)).hom).1 ?_
  rw [Category.assoc, ← h2, ← Category.assoc, ← Iso.trans_hom, h9, Category.assoc, ← Iso.trans_hom,
    T.towerBend_trans hP hτP hPV]

end SideReading

end FurtherProofs.FloerNaturality

end
