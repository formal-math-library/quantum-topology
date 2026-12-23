/-
Terms of equations on orbifolds which live on a set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CylindricalData

/-!
# Terms which live on a set

The values of a term in an equation on a four-orbifold with a bundle may vanish off a set and depend
only on the connection on this set.  For example late terms live late on the ends.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.LivesOn F C τ`: the term `τ` lives on the set `C`.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.livesOn_of_mem_lateData`: late terms.
-/

open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {C C' : Set M}
  {τ τ' : (M → FormSpace) → M → FormSpace}

namespace QuaternionBundle

/-- The values of the term `τ` vanish off the set `C`, and they only depend on the connection on
this set. -/
structure LivesOn (F : QuaternionBundle T) (C : Set M) (τ : (M → FormSpace) → M → FormSpace) :
    Prop where
  eq_zero {A : M → FormSpace} {x : M} : F.IsConnection A → x ∉ C → τ A x = 0
  congr {A B : M → FormSpace} : F.IsConnection A → F.IsConnection B → EqOn A B C → τ A = τ B

namespace LivesOn

theorem mono (h : F.LivesOn C τ) (hC : C ⊆ C') : F.LivesOn C' τ :=
  ⟨fun hA hx => h.eq_zero hA fun h => hx (hC h), fun hA hB hAB => h.congr hA hB (hAB.mono hC)⟩

/-- Sums of multiples. -/
theorem smul_add_smul (h : F.LivesOn C τ) (h' : F.LivesOn C τ') (a b : ℝ) :
    F.LivesOn C fun A x => a • τ A x + b • τ' A x :=
  ⟨fun hA hx => by rw [h.eq_zero hA hx, h'.eq_zero hA hx, smul_zero, smul_zero, add_zero],
    fun hA hB hAB => by simp only [h.congr hA hB hAB, h'.congr hA hB hAB]⟩

/-- Terms which agree at connections. -/
theorem of_forall_eq (h : F.LivesOn C τ) (hτ : ∀ A, F.IsConnection A → τ' A = τ A) :
    F.LivesOn C τ' :=
  ⟨fun hA hx => (congrFun (hτ _ hA) _).trans (h.eq_zero hA hx), fun hA hB hAB =>
    (hτ _ hA).trans ((h.congr hA hB hAB).trans (hτ _ hB).symm)⟩

end LivesOn

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {R : ℝ}

/-- **Late terms** live late on the ends. -/
theorem Ends.livesOn_of_mem_lateData {z : T.Stretch × ((M → FormSpace) → M → FormSpace)}
    (h : z ∈ W.lateData R) (hR : 0 < R) : F.LivesOn {x | R ≤ W.time x} z.2 := by
  refine ⟨fun _ hx => h.2.1 _ _ (not_le.1 hx), fun {A B} hA hB hAB => funext fun x => ?_⟩
  rcases lt_or_ge (W.time x) R with hx | hx
  · rw [h.2.1 A x hx, h.2.1 B x hx]
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (W.isEndSystem.iUnion_target.superset (hR.trans_le hx))
    refine h.2.2.eq_of_slice k hA hB hk fun y hy hyx => hAB ?_
    show R ≤ W.time y
    rwa [W.time_eq hy, hyx, ← W.time_eq hk]

end QuaternionBundle

end FurtherProofs.Orbifold
