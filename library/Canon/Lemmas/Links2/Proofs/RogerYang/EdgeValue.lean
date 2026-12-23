/-
Values of the skein module at a point of decorated Teichmüller space and the official ones.
-/
import Canon.Bridge.Proofs.RogerYang.SpanReduced
import Canon.Lemmas.Skein.RogerYang.Classical.Assembly
import Canon.Lemmas.Skein.RogerYang.Classical.PointValues
import Canon.Lemmas.Skein.RogerYang.ClassicalLimit
import Canon.Lemmas.Skein.RogerYang.Poisson.ArcDeterminantsTransfer
import Canon.Lemmas.Skein.RogerYang.Poisson.TwoEdges
import Canon.Published2.RogerYang.ClassicalEvaluation

/-!
# Values of the skein module at a point of decorated Teichmüller space

`Skein.RogerYang.Poisson.IsEdgeValue` describes an additive function on the skein module of arcs and
links, over coefficients whose `q ^ (1/2)` has the value `1`.  Apart from the values of curves
without crossings it prescribes the absolute values of single arcs.  The official
`Published2.RogerYang.IsClassicalEvaluation` describes a homomorphism on the classical limit and
prescribes the values of curves without crossings only.

## Main results

* `Published2.Links.RogerYang.isEdgeValue_iff`: on a surface with punctures the functions of the
  first kind are those induced by homomorphisms of the second kind.
-/

open Set Skein.RogerYang Teichmuller
open scoped Manifold ContDiff

namespace Published2.Links.RogerYang

open Published2.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*}
  [CommRing R] {s : Rˣ}

/-- Two functions on the skein module of a punctured surface that are linear over the same values of
the coefficients and agree on curves without crossings are equal. -/
private theorem eq_of_isCrossingless {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) {u : ((range ι)ᶜ : Set Sbar) → Rˣ} {ev : R →+* ℂ}
    {Φ Ψ : SkeinModule o R s u →+ ℂ} (hΦ : ∀ (r : R) a, Φ (r • a) = ev r * Φ a)
    (hΨ : ∀ (r : R) a, Ψ (r • a) = ev r * Ψ a)
    (h : ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
      (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a →
        Φ (SkeinModule.mk o R s u L) = Ψ (SkeinModule.mk o R s u L)) : Φ = Ψ := by
  let := ev.toAlgebra
  have key : ({ Φ with map_smul' := hΦ } : SkeinModule o R s u →ₗ[R] ℂ) =
      { Ψ with map_smul' := hΨ } :=
    LinearMap.ext_on (Span.span_reduced_of_isPuncturedSurface o R s u hS) <| by
      rintro _ ⟨L, p, q, c, a, hL, -, -, rfl⟩
      exact h L p q c a hL
  exact AddMonoidHom.ext fun a => DFunLike.congr_fun key a

/-- **Values at a point.**  Let the surface have a puncture.  A function on the skein module of arcs
and links is a value at the point `x` in the sense of the proofs exactly when `q ^ (1/2)` has the
value `1` and the function comes from an official evaluation at `x` of the classical limit with
complex coefficients, the units of the punctures being the lengths of their horocycles. -/
theorem isEdgeValue_iff {U : TopologicalSpace.Opens Sbar}
    {u : ((range (Subtype.val : U → Sbar))ᶜ : Set Sbar) → Rˣ} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    {x : DecoratedSpace (Subtype.val : U → Sbar)} {ev : R →+* ℂ} {Ψ : SkeinModule o R s u →+ ℂ} :
    Poisson.IsEdgeValue R s u x ev Ψ ↔ ev s = 1 ∧
      ∃ φ : ClassicalLimit o ℂ (fun v => Units.map ev.toMonoidHom (u v)) →+* ℂ,
        IsClassicalEvaluation x (RingHom.id ℂ) φ ∧ ∀ (r : R) L,
          Ψ (r • SkeinModule.mk o R s u L) = ev r * φ (ClassicalLimit.mk o ℂ _ L) := by
  obtain ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, p, hp, hx, harc⟩ :=
    Classical.exists_linkValue o hS hn x
  have hW : Poisson.HasArcDeterminants x W := .of_exists hS ⟨p, hp, hx,
    fun L β hβ hL σ l q q' a b h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      harc L β hβ hL σ h1 h2 h3 h4 l h5 q q' a b h6 h7 h8 h9⟩
  set u' : ((range (Subtype.val : U → Sbar))ᶜ : Set Sbar) → ℂˣ :=
    fun v => Units.map ev.toMonoidHom (u v)
  constructor
  · rintro ⟨hsmul, hs, hu, hc, -⟩
    obtain ⟨Φ, hΦ, hΦW⟩ := exists_addMonoidHom_of_linkValue o (u := u) (s := s) ev hs W h₁ h₂
      (fun v Lp Ll Lr h => by rw [hu, h₃ v Lp Ll Lr h]) h₄ h₅
    obtain rfl : Ψ = Φ := eq_of_isCrossingless hS hsmul hΦ fun L p q c a h => by
      rw [hc L p q c a h, hΦW, h₈ L p q c a h]
    obtain ⟨Φ', hΦ', hΦW'⟩ := exists_addMonoidHom_of_linkValue o (u := u') (s := 1)
      (RingHom.id ℂ) (map_one _) W h₁ h₂
      (fun v Lp Ll Lr h => (congrArg (· * W Lp) (hu v)).trans (h₃ v Lp Ll Lr h)) h₄ h₅
    obtain ⟨φ, hφ⟩ := ClassicalLimit.exists_algHom o ℂ u' { Φ' with map_smul' := hΦ' }
      (fun α β => by
        change Φ' _ = Φ' _ * Φ' _
        rw [hΦW', hΦW', hΦW', h₆]) (by
        change Φ' _ = 1
        rw [hΦW', h₇])
    have hval : ∀ L, φ (ClassicalLimit.mk o ℂ u' L) = W L := fun L => (hφ L).trans (hΦW' L)
    exact ⟨hs, φ, ⟨φ.commutes, hu, fun L n m c a h => (hval L).trans (h₈ L n m c a h)⟩,
      fun r L => (hΦ r _).trans (congrArg (ev r * ·) ((hΦW L).trans (hval L).symm))⟩
  · rintro ⟨hs, φ, ⟨hφ, hu, hc⟩, h⟩
    have hmk : ∀ L, Ψ (SkeinModule.mk o R s u L) = φ (ClassicalLimit.mk o ℂ u' L) := fun L => by
      simpa using h 1 L
    obtain ⟨Φ', hΦ', hΦW'⟩ := exists_addMonoidHom_of_linkValue o (u := u') (s := 1)
      (RingHom.id ℂ) (map_one _) W h₁ h₂
      (fun v Lp Ll Lr h => (congrArg (· * W Lp) (hu v)).trans (h₃ v Lp Ll Lr h)) h₄ h₅
    obtain ⟨e, he⟩ := ClassicalLimit.exists_linearEquiv_skeinModule o ℂ u'
    have hφW : ∀ L, φ (ClassicalLimit.mk o ℂ u' L) = W L := fun L => by
      have := eq_of_isCrossingless hS (ev := RingHom.id ℂ) (Φ := Φ')
        (Ψ := φ.toAddMonoidHom.comp e.symm.toLinearMap.toAddMonoidHom) hΦ' (fun r a => ?_)
        fun L p q c a h => ?_
      · rw [← hΦW' L, this, ← he L]
        simp
      · simp [Algebra.smul_def, hφ]
      · rw [hΦW', h₈ L p q c a h, ← he L]
        simpa using (hc L p q c a h).symm
    have hsmul : ∀ (a : SkeinModule o R s u) (r : R), Ψ (r • a) = ev r * Ψ a := fun a => by
      have ha : a ∈ Submodule.span R (Span.reducedSet (Subtype.val : U → Sbar) o R s u) := by
        rw [Span.span_reduced_of_isPuncturedSurface o R s u hS]
        exact Submodule.mem_top
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨L, -, -, -, -, -, -, -, rfl⟩ := ha
        exact fun r => by rw [h, hmk]
      | zero => simp
      | add a b _ _ ha hb => exact fun r => by rw [smul_add, map_add, map_add, mul_add, ha, hb]
      | smul t a _ ha => exact fun r => by rw [smul_smul, ha, ha, map_mul, mul_assoc]
    refine ⟨fun r a => hsmul a r, hs, hu, fun L p q c a hL => (hmk L).trans (hc L p q c a hL), ?_⟩
    rwa [show (fun L => Ψ (SkeinModule.mk o R s u L)) = W from
      funext fun L => (hmk L).trans (hφW L)]

end Published2.Links.RogerYang
