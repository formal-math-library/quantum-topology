/-
The symmetrically coloured invariants of the closure of a trivial braid.
-/
import Canon.Lemmas.Braid.ClosureComponents
import Canon.Lemmas.QuiverSeries.Bridge.Unique

/-!
# Coloured invariants of unlinks

The closure of the trivial braid on `k` strands is a link of `k` unlinked circles. In the colour
`S^r` its invariant with all framings zero is the `k`-th power of that of the unknot.

## Main results

* `FurtherTheory.ColouredHomfly.apply_of_isClosedBraid_nil`: this value.
-/

open CategoryTheory MonoidalCategory
open Homfly QuiverSeries QuiverSeries.RibbonSkein QuiverSeries.SkeinModel BraidRep
open Homfly.SymColour (Specialises powHom)
open scoped Manifold

noncomputable section

namespace FurtherTheory.ColouredHomfly

attribute [local instance] Idempotents.Karoubi.monoidalCategoryStruct
  Idempotents.Karoubi.monoidalCategory Idempotents.Karoubi.braidedCategory
  Idempotents.Karoubi.rightRigidCategory Idempotents.Karoubi.linear

universe w v u

section Trace

variable {K : Type w} [Field K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [Linear K C] [MonoidalLinear K C]
  {θ : 𝟭 C ≅ 𝟭 C} {X : C}

/-- The dimension of a symmetric power is a multiple of the identity of the unit. -/
theorem ribbonDim_symPower {q a : K} (hX : IsHeckeObject θ X q a)
    (ε : (𝟙_ C ⟶ 𝟙_ C) →ₗ[K] K) (hε : ε (𝟙 (𝟙_ C)) = 1) {r : ℕ} (V : SymPowerData X q r) :
    TensorCat.ribbonDim θ V.obj = symTrace q a 0 r • 𝟙 (𝟙_ C) := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff K (_ : 𝟙_ C ⟶ 𝟙_ C)).1
    fun φ : (𝟙_ C ⟶ 𝟙_ C) →ₗ[K] K => ?_
  have h := hX.apply_ribbonDim (φ + (1 - φ (𝟙 (𝟙_ C))) • ε) (by simp [hε]) V
  have h' := hX.apply_ribbonDim ε hε V
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
  rw [h'] at h
  rw [map_sub, map_smul, smul_eq_mul]
  linear_combination h

/-- The value of the trivial braid with a symmetriser on every strand. -/
theorem rowCableTrace_nil [IsIdempotentComplete C] {q a : Kˣ}
    (hX : IsHeckeObject θ X (q : K) (a : K)) (ha : (a : K) ^ 2 ≠ 1)
    (ε : (𝟙_ C ⟶ 𝟙_ C) →ₗ[K] K) (hε : ε (𝟙 (𝟙_ C)) = 1) {k p : ℕ} {f : Fin p → Fin k}
    (hf : ∀ j, ∃! c, (Braid.strandPerm ([] : List (Fin (k - 1) × Bool))).SameCycle (f c) j)
    (r : ℕ) : rowCableTrace a⁻¹ q r ([] : List (Fin (k - 1) × Bool)) f =
      symTrace (q : K) (a : K) 0 r ^ k := by
  obtain ⟨V⟩ := hX.nonempty_symPowerData r
  rw [rowCableTrace_eq_ribbonTrace hX ha ε hε V [] hf]
  have h1 : (rep V.obj k (Braid.BraidGroup.mk k (FreeGroup.mk []))).hom = 𝟙 _ :=
    congrArg Iso.hom (map_one (rep V.obj k))
  rw [h1]
  have h2 : ∀ n, TensorCat.ribbonDim θ (tensorPow V.obj n) =
      symTrace (q : K) (a : K) 0 r ^ n • 𝟙 (𝟙_ C) := by
    intro n
    induction n with
    | zero => exact (ribbonTrace_unit hX.isRibbon _).trans (by rw [pow_zero, one_smul]; rfl)
    | succ n ih =>
      refine (TensorCat.ribbonDim_tensor hX.isRibbon.1 V.obj (tensorPow V.obj n)).trans ?_
      rw [ih, ribbonDim_symPower hX ε hε V, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
        smul_smul, pow_succ']
  exact (congrArg ε (h2 k)).trans (by rw [map_smul, hε, smul_eq_mul, mul_one])

end Trace

/-- The framing zero closure of the trivial braid. -/
theorem isFramedClosure_nil {k p : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p}
    (hL : Braid.IsClosedBraid ([] : List (Fin (k - 1) × Bool)) L) :
    ∃ e, Braid.IsFramedClosure ([] : List (Fin (k - 1) × Bool)) ⟨L.toSphere, fun _ => 0⟩ e := by
  obtain ⟨f, hf⟩ := hL
  exact ⟨_, f, L, hf, Knot.Link.IsotopicB.refl _, fun _ => rfl, fun _ => by
    simp [ReshetikhinTuraev.linkingMatrix, ReshetikhinTuraev.crossing,
      ReshetikhinTuraev.crossingAux]⟩

/-- **The unlink.** The closure of the trivial braid on `k` strands has in every colour the `k`-th
power of the value of the unknot. -/
theorem apply_of_isClosedBraid_nil {k p : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p}
    (hL : Braid.IsClosedBraid ([] : List (Fin (k - 1) × Bool)) L) {P : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly L P) (r : ℕ) : P r = symmetricUnknotValue r ^ k := by
  obtain ⟨e, hfc⟩ := isFramedClosure_nil hL
  refine SymColour.eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
  set n := 2 * B + 1 with hn
  set t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  set u := SLnSkein.qParam n t with hu
  have hn2 : 0 < 2 * n := by omega
  have huQ : Transcendental ℚ (u : RatFunc ℚ) := by
    simpa [hu, SLnSkein.qParam, t] using SymColour.transcendental_t.2.pow hn2
  have huZ : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _) (u : RatFunc ℚ) :=
    (transcendental_int_unit_pow (u := t) SymColour.transcendental_t.1).1 _ hn2
  have hq : ∀ m, 0 < m → (u : RatFunc ℚ) ^ m ≠ 1 :=
    fun m hm => (transcendental_int_unit_pow huZ).2 m hm.ne'
  have : MonoidalLinear (RatFunc ℚ)
      (Idempotents.Karoubi (SLnSkein.HeckeCat (RatFunc ℚ) n t)) :=
    Idempotents.Karoubi.monoidalLinear _
  have hX := SLnSkein.HeckeCat.isHeckeObject_envelopeStrand t ⟨B, hn⟩ hq
  have ha : ((u ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 ≠ 1 := by
    rw [Units.val_pow_eq_pow_val, ← pow_mul]
    exact hq _ (by omega)
  obtain ⟨f, hf, hPf⟩ := specialises_rowCableTrace hP hfc r huZ (show 0 < n by omega)
  obtain ⟨g, hg, hPg⟩ := specialises_rowCableTrace SymColour.isSymmetricColouredHomfly_unknot
    Braid.isFramedClosure_nil_unknot r huZ (show 0 < n by omega)
  rw [rowCableTrace_nil hX ha (SLnSkein.HeckeCat.unitEntry n t)
    (SLnSkein.HeckeCat.unitEntry_id t) hf r] at hPf
  rw [rowCableTrace_nil hX ha (SLnSkein.HeckeCat.unitEntry n t)
    (SLnSkein.HeckeCat.unitEntry_id t) hg r, pow_one] at hPg
  exact ⟨u, n, _, huQ, by simp; omega, hPf, hPg.pow k⟩

end FurtherTheory.ColouredHomfly
