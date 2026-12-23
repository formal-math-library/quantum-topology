/-
Births do not see pushes of a new point round circles that bound.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeOfBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.HalfTurnLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.HandleWindows
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.NoExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.PushedBirths
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StackedArch
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StackedExistence
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StackedPushes
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StackedRounds

/-!
# Births do not see pushes

The second foot of a handle is pushed round a circle that bounds in the second handlebody. A second
handle is attached below the foot, on a band about the circle. After a birth along the second handle
half a turn of the band near its feet keeps births, and so does a push of the foot along the second
handle. Together they push the foot round the band. The second handle is removed.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.CommutesUpTo.pushesAgree`: births do not see pushes;
* `FurtherProofs.FloerNaturality.BendTheory.commutes_and_birthsAgree`: **disjoint bends commute**,
  and births see only the class of the dual circle.
-/

noncomputable section

open CategoryTheory Set Filter Topology Canon
open scoped Manifold ContDiff unitInterval

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface Cut

/-- A closed curve bounds if it is a loop that dies when it is joined to the basepoint. -/
theorem Body.bounds_iff_path {F : BasedSurface} {V : Body F} {c : SimpleClosedCurve (𝓡 2) F} {q : F}
    {p : Path q q} (hp : ∀ t, p t = c t) : V.Bounds c ↔ ∃ u : Path F.point q,
      FundamentalGroup.fromPath (.mk ((u.trans p).trans u.symm)) ∈ V := by
  obtain rfl : q = c 0 := p.source.symm.trans (hp 0)
  refine ⟨fun ⟨u, r, hr, hu⟩ => ⟨u, ?_⟩, fun ⟨u, hu⟩ => ⟨u, p, hp, hu⟩⟩
  rwa [show p = r from Path.ext (funext fun t => (hp t).trans (hr t).symm)]

variable {F : BasedSurface} {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
  {h : Diffeo L'.base L.base} {B : ℝ × ℝ → L.base} {e : K.Dual} {d : L.Dual}

/-- A diffeomorphism that comes from the surface with both handles carries lifted dual circles
along. -/
theorem Cut.Dual.IsCarried.image (he : e.IsCarried d) {g : Diffeo F F}
    {g' : Diffeo K'.base K'.base} (hg : K'.Induces K' g g') {e₁ : K.Dual} {d₁ : L.Dual}
    (he₁ : g '' e.curve.range = e₁.curve.range) (hd₁ : g' '' d.curve.range = d₁.curve.range) :
    e₁.IsCarried d₁ := by
  refine ⟨?_, ?_⟩
  · rw [← he₁, ← hg.image_curve]
    exact (disjoint_image_iff g.toDiffeomorph.injective).2 he.disjoint
  · rw [← he₁, ← hd₁, ← he.image_curve]
    exact (image_image K'.cap.toFun g _).trans ((image_congr fun x hx => (hg.apply_toFun x
      fun h' => Set.disjoint_left.1 he.disjoint hx h').symm).trans
        (image_image g' K'.cap.toFun _).symm)

namespace BendTheory

variable {C : Type u} [Category.{v} C] {T : BendTheory C}
  {ε : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ≅ T.obj P}

/-- A push round a circle through the second foot that meets the arc of the dual circle there only
and bounds after a birth along the second handle. -/
theorem CommutesUpTo.fixes_of_isFootPush (hT : T.CommutesUpTo ε) {L' : Cut K.base} {m μ : L'.Dual}
    {P : T.Pair L'.base} (hm : T.birth L' m P = T.birth L' μ P) {ζ : SimpleClosedCurve (𝓡 2) K.base}
    {γ : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0)} (hγ : ∀ t, γ t = ζ t)
    (hζm : m.curve.range = ζ.range) (hζ : ζ.range ⊆ K.offFoot)
    (he : e.arc ∩ ζ.range = {(K.cap.disc₂ 0 : K.base)}) {k : Diffeo F F}
    {k₁ : Diffeo K.base K.base} (hk₁ : K.IsFootPush γ k₁) (hk : K.Induces K k k₁) :
    ((⟨P, 𝟙 _⟩ : T.Arrow P L'.base).handle L' μ).Fixes e k k₁ := by
  obtain ⟨e₁, he₁⟩ := e.exists_image_of_image_curve hk.image_curve
  have h1 := hT.birth_eq_of_push hγ hζ he (T.bend L' m P)
    ((T.adds_upper_bend L' m P).bounds.of_range_eq hζm) hk₁ hk he₁
  have h2 := birth_comp_eq_of_bend h1
  refine ⟨hk, Arrow.move_of_isTrivial hk₁.isTrivial _, e₁, he₁, ?_⟩
  rw [hm] at h2
  simp only [Arrow.handle, Category.assoc, h2]

/-- **The second handle turned by half**: a push of the second foot of the first handle round the
band keeps births. -/
theorem CommutesUpTo.exists_push_of_isStacked (hT : T.CommutesUpTo ε) (hS : K.IsStacked K' L' L h B)
    (hd : d.HasWindow B) (P : T.Pair L'.base)
    (hP : (T.upper (T.move h P)).Bounds (hS.isAnnularBand.parallel 0))
    {β : Path (L.cap.disc₂ 0 : L.base) (L.cap.disc₂ 0)} (hβ : ∀ t, β t = B (1 / 4 + t, 0)) :
    ∃ (k₂ : Diffeo K'.base K'.base) (k₃ : Diffeo L.base L.base) (d₁ : L.Dual), L.IsFootPush β k₃ ∧
      L.Induces L k₂ k₃ ∧ k₂ '' d.curve.range = d₁.curve.range ∧
        T.birth L d (T.move h P) = T.birth L d₁ (T.move h P) := by
  obtain ⟨e, he⟩ := hS.exists_isCarried hd
  -- the round dual circles of the second handle and half a turn
  obtain ⟨m, m', μ, μ', hm, hm', ha, ha'⟩ := hS.exists_round
  obtain ⟨hμ, hmm⟩ := hT.birth_eq_of_round hS hm hm' ha ha' P hP
  obtain ⟨g, g₁, g₂, r, ρ, hg⟩ := hS.exists_isHalfTurn
  obtain ⟨hgm, hgμ⟩ := hg.image_round hS hm hm' ha ha'
  have hem := hS.disjoint_round hd he ha
  have h1 : ((⟨P, 𝟙 _⟩ : T.Arrow P L'.base).handle L' μ).Fixes e g g₁ :=
    Arrow.fixes_of_isTrivial hT hS.isSquare he hm hem ⟨P, 𝟙 _⟩ hg.induces₁ hg.induces₂
      hg.isTrivial₂ (Arrow.move_handle_eq hg.induces' (hg.isTrivial.conj h.symm) hgμ hμ) hgm hmm
  -- a push along the arch
  obtain ⟨a, c, hA, hc0, hc⟩ := hS.exists_arch
  have hcK := hS.arch_subset hA hc0 hc
  obtain ⟨ζ, γ, k, k₁, hζ, hγ, hk₁, hk⟩ := exists_isFootPush_of_curve (x := 1 / 2) hcK (by
    rw [← hS.foot_eq, ← hA.apply_zero]
    exact (hc (1 / 2) (by norm_num)).trans (by norm_num))
  have hζc : c.curve.range = ζ.range := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨t - 1 / 2, (hζ _).trans (by simp)⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, (hζ t).symm⟩
  have h2 : ((⟨P, 𝟙 _⟩ : T.Arrow P L'.base).handle L' μ).Fixes e k k₁ :=
    hT.fixes_of_isFootPush (hT.birth_eq_of_arch hS hm ha hA hc0 hc P) hγ hζc (hζc ▸ hcK)
      (hζc ▸ hS.arc_inter_arch hA hc0 hc hd he) hk₁ hk
  -- the push along the band
  obtain ⟨p, p₁, p₂, p₃, γ₁, hp, hp', hpL, hp₃, hp₁, hγ₁, hpB⟩ := hS.exists_push hβ
  have hgq : g₁ (K.cap.disc₂ 0) = K.cap.disc₂ 0 := (hg.eventually_eq _ (.inr rfl)).self_of_nhds
  let γ' : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0) :=
    ⟨⟨fun t => g₁ (γ t), g₁.toDiffeomorph.continuous.comp γ.continuous⟩,
      (congrArg g₁ γ.source).trans hgq, (congrArg g₁ γ.target).trans hgq⟩
  have hγ' : ∀ t, γ' t = g₁ (γ t) := fun _ => rfl
  obtain ⟨H, hH⟩ := hg.exists_homotopy hS hA hc0 hc (fun t => (hγ t).trans (hζ t)) hγ' hγ₁
  have h3 := ((hk₁.conj hg.eventually_eq hγ').trans hk₁).congr H hH
  obtain ⟨e₁, he₁⟩ := e.exists_image_of_image_curve hp.image_curve
  obtain ⟨d₁, hd₁⟩ := d.exists_image_of_image_curve hpL.image_curve
  have hpm : p '' m.curve.range = m.curve.range := hp'.image_eq_of_arc (by
    rw [ha]
    refine (image_congr ?_).trans (image_id _)
    rintro _ ⟨_, ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩, rfl⟩
    obtain rfl : s = -1 := hs
    exact hpB x _ (by norm_num))
  have hem₁ : Disjoint e₁.curve.range m.curve.range := by
    rw [← he₁, ← hpm]
    exact (disjoint_image_iff p.toDiffeomorph.injective).2 hem
  exact ⟨p₂, p₃, d₁, hp₃, hpL, hd₁, hT.birth_eq_of_fixes hS.isSquare he
    (he.image hp' he₁ hd₁) hm hem hem₁
    ((h1.symm.trans (h2.trans h1)).trans h2) hp he₁ h3.eventually_eq hp₁.eventually_eq
    (h3.isotopicThrough hp₁)⟩

/-- **Births do not see pushes** of the second new point round circles that bound, if disjoint bends
commute up to an automorphism. -/
theorem CommutesUpTo.pushesAgree (hT : T.CommutesUpTo ε) : T.PushesAgree := by
  intro F₀ L Q δ γ hγ hδ hδL d hd
  obtain ⟨B, β, H, hW, hβ, hH⟩ := hd.exists_hasWindow hγ hδL
  obtain ⟨F, K', hF, hK'⟩ := exists_isBelow hW.isAnnularBand hW.range_subset hW.apply_foot
  subst hF
  obtain ⟨K, L', h, hS⟩ := IsBelow.exists_isStacked hK' hW.isAnnularBand hW.range_subset
    hW.apply_foot
  have hQ : T.move h (T.move h.symm Q) = Q := by
    rw [← T.move_trans, T.move_of_isTrivial _ (Diffeo.isTrivial_of_apply_eq _
      h.toDiffeomorph.apply_symm_apply)]
  have hQB : (T.upper Q).Bounds (hW.isAnnularBand.parallel 0) := by
    obtain ⟨u, hu⟩ := (Body.bounds_iff_path hγ).1 hδ
    refine Body.Bounds.of_range_eq ((Body.bounds_iff_path (c := (isAnnularBand_shift
      hW.isAnnularBand (1 / 4)).parallel 0) hβ).2 ⟨u, ?_⟩) ?_
    · refine (congrArg (· ∈ T.upper Q) (congrArg FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.eq.2 ?_))).mp hu
      exact ((Path.Homotopic.refl u).hcomp ⟨H.symm⟩).hcomp (.refl _)
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, rfl⟩
        exact ⟨_, rfl⟩
      · rintro _ ⟨t, rfl⟩
        exact ⟨t - 1 / 4, congrArg B (by simp)⟩
  obtain ⟨k₂, k₃, d₁, hk₃, hk, hd₁, hb⟩ :=
    hT.exists_push_of_isStacked hS hW (T.move h.symm Q) (by rwa [hQ]) hβ
  rw [hQ] at hb
  exact ⟨k₂, k₃, d₁, hk₃.congr H hH, hk, hd₁, hb⟩

variable (T) in
/-- **Disjoint bends commute**, and births see only the class of the dual circle, when the groups of
automorphisms are residually finite. -/
theorem commutes_and_birthsAgree
    (hT : ∀ {F : BasedSurface} (P : T.Pair F), Group.ResiduallyFinite (Aut (T.obj P))) :
    T.Commutes ∧ T.BirthsAgree := by
  obtain ⟨ε, hε⟩ := exists_commutesUpTo hT
  have hB : T.BirthsAgree := PushesAgree.birthsAgree hε.pushesAgree
  exact ⟨hε.commutes (hε.eq_refl hB), hB⟩

end BendTheory

end FurtherProofs.FloerNaturality

end
