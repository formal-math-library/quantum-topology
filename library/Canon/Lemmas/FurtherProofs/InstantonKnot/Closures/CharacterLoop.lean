/-
Characters of double covers are values on loops.
-/
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Covering.TransportTube
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.Skein.Homotopy.CarriedClasses
import Canon.Lemmas.Skein.LinkingSign.ClassTransport
import Mathlib.RingTheory.IntegralDomain

/-!
# Characters of double covers and loops

A character of a finite group of characters with values in the signs is the value at an element
(`Subgroup.exists_forall_coe_apply_eq`): otherwise the sum of its products with all the values
vanishes by orthogonality, summed over the group and over the values in turn.  The fundamental group
of a closed manifold has finitely many characters, and so a character of the double covers of a
space that depends on their restrictions to a closed manifold is the value on a loop.

## Main results

* `PathTransport.exists_loop_forall_toFun_eq`: the loop.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

/-- A character of a finite group of characters modulo 2 is the value at an element. -/
theorem Subgroup.exists_forall_coe_apply_eq {G : Type*} [Group G] {W : Subgroup (G →* ℤˣ)}
    [Finite W] (φ : W →* ℤˣ) : ∃ g, ∀ α : W, (α : G →* ℤˣ) g = φ α := by
  classical
  let ev : G →* W →* ℤˣ := W.subtype.flip
  by_contra! h
  have : Finite (W →* ℤˣ) := Finite.of_injective _ DFunLike.coe_injective
  have := Fintype.ofFinite W
  have := Fintype.ofFinite ev.range
  have h1 : ∀ b : ev.range, ∑ α : W, ((φ α * (b : W →* ℤˣ) α : ℤˣ) : ℤ) = 0 := fun b => by
    refine sum_hom_units_eq_zero ((Units.coeHom ℤ).comp (φ * (b : W →* ℤˣ))) fun h0 => ?_
    obtain ⟨g, hg⟩ := b.2
    obtain ⟨α, hα⟩ := h g
    refine hα ?_
    have h2 : φ α * (b : W →* ℤˣ) α = 1 := Units.ext (DFunLike.congr_fun h0 α)
    rw [← hg, ← Int.units_inv_eq_self (φ α), inv_mul_eq_one] at h2
    exact h2.symm
  have h2 : ∀ α : W, α ≠ 1 → ∑ b : ev.range, (((b : W →* ℤˣ) α : ℤˣ) : ℤ) = 0 := fun α hα => by
    refine sum_hom_units_eq_zero ((Units.coeHom ℤ).comp
      ((MonoidHom.eval α).comp ev.range.subtype)) fun h0 =>
        hα (Subtype.ext (MonoidHom.ext fun g => ?_))
    exact Units.ext (DFunLike.congr_fun h0 (⟨ev g, g, rfl⟩ : ev.range))
  have h3 : ∑ α : W, ∑ b : ev.range, ((φ α * (b : W →* ℤˣ) α : ℤˣ) : ℤ) =
      Fintype.card ev.range := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro α _ hα
      simp only [Units.val_mul, ← Finset.mul_sum, h2 α hα, mul_zero]
    · simp
  rw [Finset.sum_comm, Finset.sum_eq_zero fun b _ => h1 b] at h3
  exact Fintype.card_ne_zero (α := ev.range) (by exact_mod_cast h3.symm)

namespace PathTransport

variable {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z]

/-- The value of a double cover on a loop of another space is the holonomy of its pullback. -/
theorem toFun_circleLoop_comp (ρ : PathTransport Z ℤˣ) (v : C(S, Z)) {x : S}
    {a : FundamentalGroup S x} {c : C(Circle, S)} (h : FundamentalGroup.RepresentsLoop a c) :
    ρ.toFun (FundamentalGroup.circleLoop (v.comp c)) = (ρ.comap v).holonomyHom x a := by
  rw [holonomyHom_of_representsLoop _ h, Int.units_inv_eq_self]
  rfl

/-- **Loops and characters of double covers.**  A character of the double covers of a space that is
trivial where they are trivial on a closed manifold is the value on a loop of the manifold. -/
theorem exists_loop_forall_toFun_eq {m : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin m)) S]
    [IsManifold (𝓡 m) ∞ S] [CompactSpace S] [T2Space S] [ConnectedSpace S] (v : C(S, Z))
    {χ : PathTransport Z ℤˣ → ℤˣ} (hχ : ∀ ρ ρ', χ (ρ.mul ρ') = χ ρ * χ ρ')
    (h1 : ∀ ρ, (∀ c : C(Circle, S), ρ.toFun (FundamentalGroup.circleLoop (v.comp c)) = 1) →
      χ ρ = 1) :
    ∃ d : C(Circle, S), ∀ ρ : PathTransport Z ℤˣ,
      ρ.toFun (FundamentalGroup.circleLoop (v.comp d)) = χ ρ := by
  obtain ⟨x⟩ : Nonempty S := inferInstance
  have : PathConnectedSpace S := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 m) S
  have hfin := ChartedSpace.finite_monoidHom_fundamentalGroup (EuclideanSpace ℝ (Fin m)) S x ℤˣ
  -- the restriction to the manifold
  let r : PathTransport Z ℤˣ → FundamentalGroup S x →* ℤˣ := fun ρ => (ρ.comap v).holonomyHom x
  have hmul : ∀ ρ ρ', r (ρ.mul ρ') = r ρ * r ρ' := fun ρ ρ' => MonoidHom.ext fun a => by
    obtain ⟨c, hc, -⟩ := Skein.Homotopy.exists_representsLoop_isInteriorPoint (I := 𝓡 m) a
    exact (toFun_circleLoop_comp _ v hc).symm.trans (congrArg₂ (· * ·)
      (toFun_circleLoop_comp ρ v hc) (toFun_circleLoop_comp ρ' v hc))
  have hr1 : ∀ ρ, r ρ = 1 → χ ρ = 1 := fun ρ h => h1 ρ fun c => by
    obtain ⟨a, ha⟩ := FundamentalGroup.exists_representsLoop x c
    exact (toFun_circleLoop_comp ρ v ha).trans (DFunLike.congr_fun h a)
  have hsq : ∀ ρ ρ', r ρ = r ρ' → χ ρ = χ ρ' := fun ρ ρ' h => by
    have h2 := hr1 (ρ.mul ρ') (by
      rw [hmul, h]
      exact MonoidHom.ext fun a => Int.units_mul_self _)
    rwa [hχ, ← Int.units_inv_eq_self (χ ρ), inv_mul_eq_one] at h2
  have htriv : r (trivial Z ℤˣ) = 1 := MonoidHom.ext fun a => by
    obtain ⟨c, hc, -⟩ := Skein.Homotopy.exists_representsLoop_isInteriorPoint (I := 𝓡 m) a
    exact (toFun_circleLoop_comp _ v hc).symm
  -- the restrictions form a finite group
  let W : Subgroup (FundamentalGroup S x →* ℤˣ) :=
    { carrier := range r
      mul_mem' := by
        rintro _ _ ⟨ρ, rfl⟩ ⟨ρ', rfl⟩
        exact ⟨_, hmul ρ ρ'⟩
      one_mem' := ⟨_, htriv⟩
      inv_mem' := by
        rintro _ ⟨ρ, rfl⟩
        exact ⟨ρ, MonoidHom.ext fun a => (Int.units_inv_eq_self _).symm⟩ }
  choose s hs using fun α : W => α.2
  let φ : W →* ℤˣ :=
    { toFun α := χ (s α)
      map_one' := hr1 _ (hs 1)
      map_mul' α β := by
        rw [← hχ]
        exact hsq _ _ (by rw [hmul, hs, hs, hs]; rfl) }
  obtain ⟨g, hg⟩ := Subgroup.exists_forall_coe_apply_eq φ
  obtain ⟨d, hd, -⟩ := Skein.Homotopy.exists_representsLoop_isInteriorPoint (I := 𝓡 m) g
  exact ⟨d, fun ρ => (toFun_circleLoop_comp ρ v hd).trans
    ((hg ⟨r ρ, ρ, rfl⟩).trans (hsq _ _ (hs ⟨r ρ, ρ, rfl⟩)))⟩

end PathTransport

end
