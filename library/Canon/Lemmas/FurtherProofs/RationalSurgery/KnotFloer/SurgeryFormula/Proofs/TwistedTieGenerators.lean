/-
The parameters and places of the generators of the twisted surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmall
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSpiral
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTiePlaces

/-!
# The generators and their places

The generators of the lower circles with the first family and with the cores have a place in
every band, and the matched generators of the second family have the same.  So the windows of a
far picture along an edge on the lower circles compare these places.  The parameters of the
matched generators and of the two corners on the second family are those of their strands.

## Main definitions

* `KnotFloer.SurgeryFormula.corePlaces`, `IsTwistedSystem.firstPlaces`: the places.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.torusParam_inl`, `torusParam_inr`: the parameters.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isAtPlace_first`, `isAtPlace_inl`, `isAtPlace_inr`:
  the places.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.torusParam_firstCorner`, `torusParam_spiralCorner`:
  the corners.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

/-- The places of a generator of the lower circles with the cores. -/
def corePlaces (P : Type*) (y : Gen F.lower F.core) : Fin (t + 1) → Circle ⊕ P :=
  fun j => .inl (torusParam F.core y.1 j)

/-- The crossing of the meridian of a generator of the lower circles with the cores. -/
def coreCrossing (y : Gen F.lower F.core) : CoreCrossing F :=
  ⟨torusParam F.core y.1 F.μ, by
    obtain ⟨p, hp⟩ := (generatorEquiv F.isCurveFamily_core (range ∘ F.lower) y).2
    exact ⟨p F.μ, core_mem_lower_iff.1 (hp F.μ)⟩⟩

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  {P : Type*} {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ}
  (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)

include D hX hη

/-- The places of a generator of the lower circles with the first family. -/
def firstPlaces (x : Gen F.lower (shiftedFamily F φ γ)) : Fin (t + 1) → Circle ⊕ P :=
  update (fun j => .inl (torusParam (shiftedFamily F φ γ) x.1 j)) F.μ
    (crossingPlace (D.meridianCrossing hX hη x))

/-- The parameter of a generator on the meridian's curve is that of its crossing. -/
theorem crossingParam_meridianCrossing (x : Gen F.lower (shiftedFamily F φ γ)) :
    crossingParam F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) X
        (D.meridianCrossing hX hη x) = torusParam (shiftedFamily F φ γ) x.1 F.μ := by
  have h := (D.firstCrossings hX hη).apply_symm_apply
  simp only [meridianCrossing]
  exact congrArg Subtype.val (h _)

/-- The components of a generator of the first family are at its places. -/
theorem isAtPlace_first (x : Gen F.lower (shiftedFamily F φ γ)) (j : Fin (t + 1)) :
    IsAtPlace T ι F a₀ δ₀ σ η X j
      (shiftedFamily F φ γ j (torusParam (shiftedFamily F φ γ) x.1 j))
      (D.firstPlaces hX hη x j) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [firstPlaces, update_self, shiftedFamily_self, ← D.crossingParam_meridianCrossing hX hη]
    exact D.first.isAtPlace_crossingParam hX
      (fun r => by simpa using D.residue_near hη (d := 0) ⟨D.neg.le, le_rfl⟩ r) _
  · rw [firstPlaces, update_of_ne hj]
    exact (isAtPlace_wave (δ := δ) hj _).1

variable [NeZero m] (wt : Gen F.lower F.core × Fin q → ZMod m)

/-- **The parameters of a matched generator of the first family.** -/
theorem torusParam_inl (x : Gen F.lower (shiftedFamily F φ γ)) :
    torusParam (fractionalFamily F δ) (D.generators hX hη wt (.inl x)).1 =
      update (torusParam (shiftedFamily F φ γ) x.1) F.μ
        (crossingParam F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) X
          (D.twistCrossing (.inl (D.meridianCrossing hX hη x)))) := by
  rw [(D.torusParam_generators hX hη wt).1 x]
  simp only [twistTuple, meridianEquiv, secondCrossings, meridianCrossing, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.ofBijective_apply]
  rfl

/-- **The parameters of a matched generator of the cores.** -/
theorem torusParam_inr (y : Gen F.lower F.core) (k : Fin q) (l : ZMod m) :
    torusParam (fractionalFamily F δ) (D.generators hX hη wt (.inr ((y, k), l))).1 =
      update (torusParam F.core y.1) F.μ
        (crossingParam F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) X
          (D.twistCrossing (.inr ((coreCrossing y, k), l - wt (y, k))))) := by
  rw [(D.torusParam_generators hX hη wt).2 y k l]
  simp only [twistTuple, meridianEquiv, secondCrossings, Equiv.trans_apply, Equiv.sumCongr_apply,
    Sum.map_inr, Equiv.ofBijective_apply]
  rfl

/-- The components of a matched generator of the first family are at the same places. -/
theorem isAtPlace_inl (x : Gen F.lower (shiftedFamily F φ γ)) (j : Fin (t + 1)) :
    IsAtPlace T ι F a₀ δ₀ σ η X j
      (fractionalFamily F δ j
        (torusParam (fractionalFamily F δ) (D.generators hX hη wt (.inl x)).1 j))
      (D.firstPlaces hX hη x j) := by
  rw [D.torusParam_inl hX hη wt x]
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [firstPlaces, update_self, update_self, fractionalFamily_self,
      ← D.crossingPlace_twistCrossing_inl]
    exact D.second.isAtPlace_crossingParam hX
      (fun r => D.residue_near hη (d := c) ⟨le_rfl, D.neg.le⟩ r) _
  · rw [firstPlaces, update_of_ne hj, update_of_ne hj]
    exact (isAtPlace_wave (φ := φ) (γ := γ) hj _).2

/-- The components of a matched generator of the cores are at the places of that generator. -/
theorem isAtPlace_inr (y : Gen F.lower F.core) (k : Fin q) (l : ZMod m) (j : Fin (t + 1)) :
    IsAtPlace T ι F a₀ δ₀ σ η X j
      (fractionalFamily F δ j
        (torusParam (fractionalFamily F δ) (D.generators hX hη wt (.inr ((y, k), l))).1 j))
      (corePlaces P y j) := by
  rw [D.torusParam_inr hX hη wt y k l]
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [update_self, fractionalFamily_self]
    have := D.second.isAtPlace_crossingParam hX
      (fun r => D.residue_near hη (d := c) ⟨le_rfl, D.neg.le⟩ r)
      (D.twistCrossing (.inr ((coreCrossing y, k), l - wt (y, k))))
    rwa [D.crossingPlace_twistCrossing_inr] at this
  · rw [update_of_ne hj]
    exact (isAtPlace_wave (φ := φ) (γ := γ) hj _).2

omit hX hη

omit [RiemannSurface S] [NeZero m] in
/-- At the height of the first corner the two strands have one level. -/
theorem corner_level (i : ℤ) :
    twistLevel q n m a ε (b + c) (i + m * q) (cornerHeight m a c) =
      b + turnLevel q n ε i (cornerHeight m a c) := by
  rw [twistLevel, D.cornerHeight_spec.2, turnLevel_add_mul D.first.strands.pos]
  push_cast
  ring

omit [NeZero m] in
/-- **The parameters of a first corner** on the two families. -/
theorem torusParam_firstCorner (i : ℤ) :
    torusParam (shiftedFamily F φ γ) (D.firstCorner i).1 =
        update (fun _ => Circle.exp (cornerAngle φ)) F.μ
          (strandParam a₀ δ₀ q n i (cornerHeight m a c)) ∧
      torusParam (fractionalFamily F δ) (D.firstCorner i).1 =
        update (fun _ => Circle.exp (cornerAngle φ)) F.μ
          (strandParam a₀ δ₀ q (n + q * m) (i + m * q) (cornerHeight m a c)) := by
  refine ⟨?_, ?_⟩
  · rw [firstCorner, torusParam_mk D.isCurveFamily_first]
    rfl
  · have hfam : ∀ k, fractionalFamily F δ k
        (update (fun _ => Circle.exp (cornerAngle φ)) F.μ
          (strandParam a₀ δ₀ q (n + q * m) (i + m * q) (cornerHeight m a c)) k) =
        shiftedFamily F φ γ k (D.cornerTuple i k) := by
      intro k
      rcases eq_or_ne k F.μ with rfl | hk
      · have habs : |cornerHeight m a c| ≤ 3 / 4 := abs_le.2
          ⟨by linarith [D.cornerHeight_spec.1.1], by linarith [D.cornerHeight_spec.1.2]⟩
        rw [cornerTuple, update_self, update_self, fractionalFamily_self, shiftedFamily_self,
          cornerParam, D.second.apply_strandParam _ habs, D.first.apply_strandParam _ habs,
          D.corner_level i]
      · rw [cornerTuple, update_of_ne hk, update_of_ne hk, shiftedFamily_exp φ γ hk,
          fractionalFamily_exp δ hk]
        obtain ⟨A, -, hA⟩ := exists_translateHeight_sub_shiftHeight φ
        have h := hA (cornerAngle φ)
        rw [sub_self, Real.sin_zero, mul_zero, sub_eq_zero] at h
        rw [h]
    have h2 := torusParam_mk (D.second.curve.isCurveFamily D.second.strands D.second.frame
      D.second.injective D.second.gap D.second.slots)
      (update (fun _ => Circle.exp (cornerAngle φ)) F.μ
        (strandParam a₀ δ₀ q (n + q * m) (i + m * q) (cornerHeight m a c)))
    simp only [hfam] at h2
    exact h2

omit [NeZero m] in
/-- **The parameters of a second corner** on the two families. -/
theorem torusParam_spiralCorner (k : Fin q) {Θ : SymmetricProductSpace S (t + 1)}
    (hΘ : Θ = SymmetricProductSpace.mk fun i =>
      fractionalFamily F δ i (spiralCorner F.μ a₀ δ₀ q (n + q * m) k i)) :
    torusParam (fractionalFamily F δ) Θ = spiralCorner F.μ a₀ δ₀ q (n + q * m) k ∧
      torusParam F.core Θ = update (fun _ => Circle.exp π) F.μ
        (Circle.exp (twistLevel q n m a ε (b + c) (k : ℕ) 0)) := by
  refine ⟨?_, ?_⟩
  · rw [hΘ]
    exact torusParam_mk (D.second.curve.isCurveFamily D.second.strands D.second.frame
      D.second.injective D.second.gap D.second.slots) _
  · have hfam : ∀ i, F.core i (update (fun _ => Circle.exp π) F.μ
        (Circle.exp (twistLevel q n m a ε (b + c) (k : ℕ) 0)) i) =
        fractionalFamily F δ i (spiralCorner F.μ a₀ δ₀ q (n + q * m) k i) := by
      intro i
      rcases eq_or_ne i F.μ with rfl | hi
      · rw [spiralCorner, update_self, update_self, fractionalFamily_self, F.core_exp,
          D.second.apply_strandParam _ (by norm_num)]
      · rw [spiralCorner, update_of_ne hi, update_of_ne hi, F.core_exp, fractionalFamily_exp δ hi,
          translateHeight, Real.sin_pi, zero_div]
    have h2 := torusParam_mk F.isCurveFamily_core
      (update (fun _ => Circle.exp π) F.μ (Circle.exp (twistLevel q n m a ε (b + c) (k : ℕ) 0)))
    simp only [hfam, ← hΘ] at h2
    exact h2

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
