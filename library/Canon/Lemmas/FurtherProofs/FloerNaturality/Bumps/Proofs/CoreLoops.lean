/-
Steps that are read off a theory of bends of curves: loops off a core are trivial.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.BendsCommute
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.CoreCollars
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.Functor

/-!
# Loops of steps off a core

Let the steps of a based manifold be read off a theory of bends of curves in which towers agree.
Two composites of bends off a core of a side then agree as soon as a diffeomorphism at rest near the
core carries the end of one to that of the other.  So the loops of steps off a parallel copy of the
lower part of a splitting are trivial.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.bendsAgreeOff`: composites of bends off a core agree.
* `FurtherProofs.FloerNaturality.SideReading.isSimpleOffLower`: loops of steps are trivial.
-/

noncomputable section

open CategoryTheory Set Filter Function Metric Canon FloerAnalysis IsLocalCocycle
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {U V V' W : BasedSide X} {N : Set X.carrier}

namespace SideReading

variable {R : SideReading S T}

/-- Extension over a side is carried along by homeomorphisms. -/
theorem ExtendsOff.comp {G : Type} [Group G] {φ : R.surface V' → R.surface V' → G}
    (h : R.ExtendsOff N V' φ) {e : X.carrier → X.carrier} (he : Continuous e)
    (hV : MapsTo e V.carrier V'.carrier) (hN : ∀ x, e x ∈ N → x ∈ N)
    {g : Diffeo (R.surface V) (R.surface V')} (hg : ∀ x, R.incl V' (g x) = e (R.incl V x)) :
    R.ExtendsOff N V fun x y => φ (g x) (g y) := by
  obtain ⟨ψ, u, hψ, hu⟩ := h
  refine ⟨fun x y => ψ (e x) (e y), fun x => u (g x), hψ.comap he.continuousOn fun x hx =>
    ⟨map_mem_closure he hx.1 hV, fun h => hx.2 (hN x h)⟩, fun x hx => ?_⟩
  filter_upwards [(g.toDiffeomorph.continuous.tendsto x).eventually
    (hu (g x) fun e => hx (g.toDiffeomorph.injective (e.trans g.map_point.symm)))] with y hy
  rw [hy, hg, hg]

/-- The discs of two towers are the same when a diffeomorphism carries the one side to the other. -/
theorem IsTower.sameDiscs {t : Tower (R.surface U) (R.surface V)}
    {t' : Tower (R.surface U) (R.surface V')} (ht : R.IsTower N U t) (ht' : R.IsTower N U t')
    (hN : frontier U.carrier ∩ N = {X.basepoint})
    (hU : ∀ {G : Type} [Group G] (φ : R.surface U → R.surface U → G), (R.surface U).IsCocycle φ →
      R.ExtendsOff N U φ) {d : BasedDiffeomorphism X X} (hd : ∀ x ∈ N, d x = x)
    (h : d.toDiffeomorph '' V.carrier = V'.carrier) {g : Diffeo (R.surface V) (R.surface V')}
    (hg : ∀ x, R.incl V' (g x) = d (R.incl V x)) : Tower.SameDiscs (.move g t) t' := by
  intro G _ φ hφ
  show t.Extends (fun x y => φ (g x) (g y)) ↔ _
  rw [ht.extends_iff hN hU (hφ.comp g), ht'.extends_iff hN hU hφ]
  have hdN : ∀ x, d x ∈ N → x ∈ N := fun x hx => by
    rwa [← d.toDiffeomorph.injective (hd _ hx)]
  have hs : ∀ x, d (d.toDiffeomorph.symm x) = x := d.toDiffeomorph.apply_symm_apply
  have hg' : ∀ x, g (g.symm x) = x := g.toDiffeomorph.apply_symm_apply
  refine ⟨fun h' => ?_, fun h' => h'.comp d.toDiffeomorph.continuous
    (fun x hx => h.subset (mem_image_of_mem _ hx)) hdN hg⟩
  have h2 := h'.comp (g := g.symm) d.toDiffeomorph.symm.continuous (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := h.symm.subset hx
    exact (d.toDiffeomorph.symm_apply_apply y).symm ▸ hy)
    (fun x hx => by rw [← hs x, hd _ hx]; exact hx) fun x =>
      d.toDiffeomorph.injective ((hg _).symm.trans (by rw [hg']; exact (hs _).symm))
  simpa only [hg'] using h2

/-- Two towers whose last sides are carried to each other lie over one homomorphism when the first
one begins with a cocycle of the collar. -/
theorem IsCoreCollar.exists_isOver {a : X.carrier → ℝ} {Φ : ℝ → X.carrier → X.carrier} {G H : Type}
    [Group G] [Group H] {s : X.carrier → R.surface U} {χ : R.surface U → R.surface U → G}
    {θ : X.carrier → X.carrier → H} (hs : R.IsCoreCollar U a Φ s χ θ) (haw : a X.basepoint = 0)
    {φ : X.carrier → X.carrier → G × H}
    (hφ : IsCollarCocycle (fun x y => (χ (s x) (s y), θ x y)) (MonoidHom.snd G H) {x | 0 ≤ a x}
      {x | a x = 0} X.basepoint (closure W.carrier) φ)
    (hW : IsLocalCocycle fun x y => φ (R.incl W x) (R.incl W y))
    (hWN : frontier W.carrier ∩ {x | a x ≤ 0} = {X.basepoint})
    {t : Tower (R.surface W) (R.surface V)} {t' : Tower (R.surface U) (R.surface V')}
    (ht : R.IsTower {x | a x ≤ 0} W t) (ht' : R.IsTower {x | a x ≤ 0} U t')
    {d : BasedDiffeomorphism X X} (hd : ∀ x, a x ≤ 0 → d x = x)
    (h : d.toDiffeomorph '' V.carrier = V'.carrier) {g : Diffeo (R.surface V) (R.surface V')}
    (hg : ∀ x, R.incl V' (g x) = d (R.incl V x)) :
    ∃ ρ : FundamentalGroup (R.surface V') (R.surface V').point →* G × H,
      t.IsOver (hW.holonomy (R.surface W).point) (MonoidHom.snd G H) (ρ.comp g.loops) ∧
        t'.IsOver hs.holonomy (MonoidHom.snd G H) ρ := by
  have hA : {x | a x ≤ 0}ᶜ ⊆ {x | 0 ≤ a x} := fun x (hx : ¬a x ≤ 0) => (not_le.1 hx).le
  have hL : {x | a x = 0} ⊆ {x | a x ≤ 0} := fun x hx => le_of_eq hx
  obtain ⟨φ₁, hφ₁, ht₁⟩ := ht.exists_isCollarCocycle hWN hA haw.ge hL hφ hW
  have hds : ∀ x, d.toDiffeomorph.symm (d x) = x := d.toDiffeomorph.symm_apply_apply
  have hsd : ∀ x, d (d.toDiffeomorph.symm x) = x := d.toDiffeomorph.apply_symm_apply
  have hd' : ∀ x, a x ≤ 0 → d.toDiffeomorph.symm x = x := fun x hx =>
    (congrArg d.toDiffeomorph.symm (hd x hx)).symm.trans (hds x)
  have hφ₂ := hφ₁.comp_continuous (d := d.toDiffeomorph.symm) (W := closure V'.carrier)
    d.toDiffeomorph.symm.continuous (fun x hx => map_mem_closure d.toDiffeomorph.symm.continuous hx
      fun y hy => by
        obtain ⟨z, hz, rfl⟩ := h.symm.subset hy
        exact (hds z).symm ▸ hz)
    (fun x hx => not_lt.1 fun hlt : a (d.toDiffeomorph.symm x) < 0 =>
      ((congrArg a ((hsd x).symm.trans (hd _ hlt.le))).trans_lt hlt).not_ge hx)
    fun x hx => hd' x (hL hx)
  have h₁ := hφ₁.isCocycleOn.isLocalCocycle_comp (R.incl V).continuous
    (ht.incl_mem_inter hWN hA haw.ge)
  have h₂ := hφ₂.isCocycleOn.isLocalCocycle_comp (R.incl V').continuous
    (ht'.incl_mem_inter hs.frontier_inter hA haw.ge)
  refine ⟨h₂.holonomy (R.surface V').point, ?_,
    ht'.isOver hs.frontier_inter hA haw.ge hL hs.holonomy_eq hφ₂ h₂⟩
  rw [holonomy_comp_loops h₁ h₂ g fun x y => by rw [hg, hg, hds, hds]]
  exact ht₁ h₁

/-- **Composites of bends off a core do not depend on the bends.** -/
theorem bendsAgreeOff (R : SideReading S T) (hT : T.TowersAgree) {f a k : X.carrier → ℝ}
    {Z : X.carrier → E3} (hf : IsMorseFunction (𝓡 3) f) (ha : IsSplitting f Z a)
    (hk : IsSplitting f Z k) (haw : a X.basepoint = 0) (hkw : k X.basepoint = 0)
    (hle : ∀ x, x ≠ X.basepoint → a x ≤ 0 → k x < 0) (hU : U.carrier = {x | k x < 0}) :
    BendsAgreeOff S {x | a x ≤ 0} U := by
  obtain ⟨Φ, hΦ⟩ := exists_isFlowOf ha.pseudoGradient.contMDiff_field
  obtain ⟨G, H, _, _, s, χ, θ, hs⟩ := R.exists_isCoreCollar hf hΦ ha hk haw hkw hle hU
  intro V V' φ φ' hφ hφ' d hd h hdN
  obtain ⟨t, hP, ht, h1⟩ := R.exists_isTower hφ
  obtain ⟨t', hP', ht', h1'⟩ := R.exists_isTower hφ'
  obtain ⟨g, hg⟩ := R.exists_diffeo d h
  have hdN' : ∀ x, a x ≤ 0 → d x = x := fun x hx => (hdN x hx).self_of_nhds
  have hA : {x | a x ≤ 0}ᶜ ⊆ {x | 0 ≤ a x} := fun x (hx : ¬a x ≤ 0) => (not_le.1 hx).le
  have hχ := hs.isCollarCocycle hs.continuousOn fun _ _ => rfl
  have hχU := hχ.isCocycleOn.isLocalCocycle_comp (R.incl U).continuous
    (IsTower.refl.incl_mem_inter hs.frontier_inter hA haw.ge)
  obtain ⟨ρ, hρ, hρ'⟩ := hs.exists_isOver haw hχ hχU hs.frontier_inter ht ht' hdN' h hg
  rw [hs.holonomy_eq _ hχ hχU] at hρ
  exact bends_carry hT (hP := hP) (hP' := hP') h1 h1' hs.injective_holonomy hs.upper_eq hd h hg hρ
    hρ' (ht.sameDiscs ht' hs.frontier_inter hs.extendsOff hdN' h hg)

/-- **Loops of steps off a parallel copy of the lower part are trivial** when the steps are read off
a theory of bends of curves in which towers agree. -/
theorem isSimpleOffLower (R : SideReading S T) (hT : T.TowersAgree) (hn : S.IsNatural) :
    IsSimpleOffLower S := fun f a Z U hf ha hZ haw hfw hle hU => by
  refine isSimpleOff_of_isBendComposite hn (bendsCommute_of_bendsAgreeOff hn
    fun hf ha hh haw hhw hle hU => R.bendsAgreeOff hT hf ha hh haw hhw hle hU)
    (isClosed_le ha.cut.contMDiff.continuous continuous_const) haw.le
    (fun x hx => by_contra fun hne => (hle x hne hx.2).ne ?_)
    (R.bendsAgreeOff hT hf ha hZ haw hfw hle hU) _
  exact frontier_lt_subset_eq hZ.cut.contMDiff.continuous continuous_const (hU ▸ hx.1)

end SideReading

end FurtherProofs.FloerNaturality

end
