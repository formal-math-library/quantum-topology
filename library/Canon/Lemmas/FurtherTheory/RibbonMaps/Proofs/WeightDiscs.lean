/-
Discs weighted by functions of their classes, and the pairs of discs weighted by their class.
-/
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.LevelParity
import Canon.Lemmas.FloerTheory.SignedRectangles.DerivedLevels

/-!
# Discs weighted by their classes

The pairs of discs of index one over each class are evenly many, also when the pairs whose class is
that of the whole surface are taken together.  So they remain evenly many after any weight of the
classes.  Where such a weight splits into products of weights of the two discs, the compositions of
the weighted counts add up to zero: these are the derivatives of `∂ ∘ ∂ = 0`.

## Main definitions

* `FurtherTheory.RibbonMaps.weightDiscs`: the discs of each multiplicity, weighted by their classes.

## Main results

* `FurtherTheory.RibbonMaps.sum_convolve_weightDiscs`: the compositions of weighted counts.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory.SignedRectangles (IsLevelledPair sum_convolve_eq_zero_of_classes)
open FloerAnalysis.FlavourLevels (convolve)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.RibbonMaps

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The discs of index one of multiplicity `n` at `z`, weighted by a function of their classes. -/
def weightDiscs (α β : Fin d → Circle → S) (z : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (w : ∀ x y : Gen α β, Cls α β x y → ZMod 2) (x y : Gen α β) (n : ℤ) : ZMod 2 :=
  FloerTheory.SignedRectangles.levelCount (fun t : Disc α β J x y => w x y t.1.1)
    (fun t => IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1) n

variable {α β : Fin d → Circle → S} {z : S} {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- A weighted count that is not zero has a disc. -/
theorem nonempty_disc_of_weightDiscs_ne_zero {w : ∀ x y : Gen α β, Cls α β x y → ZMod 2}
    {x y : Gen α β} {n : ℤ} (h : weightDiscs α β z J w x y n ≠ 0) : Nonempty (Disc α β J x y) := by
  by_contra hc
  rw [not_nonempty_iff] at hc
  exact h (finsum_of_isEmpty _)

variable {G : Set (Gen α β)} [Finite G] (h : DiscLevels.Inputs α β z J G) (hα : IsCurveFamily α)
  (hβ : IsCurveFamily β) (hαβ : Crosses α β)

include h hα hβ hαβ

omit [Finite G] in
/-- The discs of weight one are the counts. -/
theorem weightDiscs_one (a b : G) (k : ℤ) :
    weightDiscs α β z J (fun _ _ _ => 1) a b k = DiscLevels.count α β z J a b k :=
  FurtherTheory.TriangleEdges.weightCount_one_eq_count hα hβ hαβ
    (by simpa [offCurves, curveUnion, forall_and] using h.off)
    (fun x y t => h.nonneg x y _ ⟨_, t.2.2⟩) a b k (h.finite _ a.2 _ b.2 k)

/-- **Pairs of discs weighted by their class.**  Where a weight of the classes, with one value on
those of the whole surface, splits into products of weights of two discs, the compositions of the
weighted counts add up to zero. -/
theorem sum_convolve_weightDiscs {ι : Type*} [Fintype ι] (x v : G) (n : ℤ)
    (f g : ι → ∀ a b : Gen α β, Cls α β a b → ZMod 2) (Ω : Cls α β x.1 v.1 → ZMod 2) (c : ZMod 2)
    (hfull : ∀ χ, IsFull α β χ → Ω χ = c)
    (hΩ : ∀ (y : G) (φ : Cls α β x.1 y.1) (ψ : Cls α β y.1 v.1),
      Ω (juxtapose φ ψ) = ∑ j, f j x y φ * g j y v ψ) :
    ∑ j, convolve (fun a b : G => weightDiscs α β z J (f j) a b)
      (fun a b : G => weightDiscs α β z J (g j) a b) x v n = 0 := by
  classical
  let full : (Σ y : G, Disc α β J x.1 y.1 × Disc α β J y.1 v.1) → Prop :=
    fun t => x = v ∧ IsFull α β (juxtapose t.2.1.1.1 t.2.2.1.1)
  let gl : (Σ y : G, Disc α β J x.1 y.1 × Disc α β J y.1 v.1) → Option (Cls α β x.1 v.1) :=
    fun t => if full t then none else some (juxtapose t.2.1.1.1 t.2.2.1.1)
  let MK : Option (Cls α β x.1 v.1) → ℤ → Prop := fun k r =>
    k.elim (r = 1) fun χ => IsClassMultiplicity (range ∘ α) (range ∘ β) z χ r
  have hfull' : ∀ t, full t → gl t = none := fun t ht => if_pos ht
  have hnot : ∀ t, ¬ full t → gl t = some (juxtapose t.2.1.1.1 t.2.2.1.1) := fun t ht => if_neg ht
  have hu := fun {a b : Gen α β} (φ : Cls α β a b) => existsUnique_mult φ h.off
  have hlev : ∀ y : G, IsLevelledPair
      (fun (t : Disc α β J x.1 y.1) r => IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1 r)
      (fun (t : Disc α β J y.1 v.1) r => IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1 r)
      fun e m => MK (gl ⟨y, e⟩) m := fun y =>
    { unique_left := fun t => hu t.1.1
      unique_right := fun t => hu t.1.1
      nonneg_left := fun t k => h.nonneg _ _ _ ⟨_, t.2.2⟩ k
      nonneg_right := fun t k => h.nonneg _ _ _ ⟨_, t.2.2⟩ k
      finite_left := fun _ k => h.finite _ x.2 _ y.2 k
      finite_right := fun _ k => h.finite _ y.2 _ v.2 k
      add := fun t u k m n hk hm => by
        have hj := isClassMultiplicity_juxtapose h.off x.1.2 y.1.2 v.1.2 hk hm
        by_cases hf : full ⟨y, t, u⟩
        · rw [hfull' _ hf]
          have := (hu _).unique hj (hf.2 z h.off)
          exact this ▸ eq_comm
        · rw [hnot _ hf]
          exact ⟨fun h' => (hu _).unique hj h', fun e => e ▸ hj⟩ }
  -- the pairs over a class of the set as pairs of all generators
  let e : (Σ y : G, Disc α β J x.1 y.1 × Disc α β J y.1 v.1) ≃ Composable α β J x.1 v.1 :=
    { toFun := fun t => ⟨t.1.1, t.2⟩
      invFun := fun t => ⟨⟨t.1, h.closed _ _ x.2 ⟨t.2.1.1.1⟩⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum : ∀ k, MK k n → Finite {t // gl t = k} →
      ∑ᶠ t : {t // gl t = k}, (1 : ZMod 2) * 1 = 0 := fun k _ hfin => by
    simp only [mul_one]
    rw [FurtherTheory.TriangleEdges.finsum_one_eq_natCard]
    rcases k with _ | χ
    · by_cases hxv : x = v
      · subst hxv
        rw [← h.parity_eq_zero x x.2, parity, ← Nat.card_congr (fullPairsEquiv x.1)]
        refine congrArg Nat.cast (Nat.card_congr (e.subtypeEquiv fun t => ?_))
        refine ⟨fun ht => ?_, fun ht => hfull' t ⟨rfl, ht⟩⟩
        by_contra hf
        exact absurd (ht.symm.trans (hnot t fun h' => hf h'.2)) (by simp)
      · have : IsEmpty {t // gl t = none} := ⟨fun t => by
          have := t.2.symm.trans (hnot t.1 fun h' => hxv h'.1)
          simp at this⟩
        simp
    · by_cases hχ : x = v ∧ IsFull α β χ
      · have : IsEmpty {t // gl t = some χ} := ⟨fun t => by
          by_cases hf : full t.1
          · exact absurd (t.2.symm.trans (hfull' _ hf)) (by simp)
          · have := Option.some.inj (t.2.symm.trans (hnot _ hf))
            exact hf ⟨hχ.1, this ▸ hχ.2⟩⟩
        simp
      · by_cases h2 : IsMaslovIndex (range ∘ α) (range ∘ β) χ 2
        · rw [← h.even x v χ h2 fun h' => hχ ⟨Subtype.ext h'.1, h'.2⟩,
            ← Nat.card_congr (pairsOverEquiv χ)]
          refine congrArg Nat.cast (Nat.card_congr (e.subtypeEquiv fun t => ?_))
          refine ⟨fun ht => ?_, fun ht => ?_⟩
          · by_cases hf : full t
            · exact absurd (ht.symm.trans (hfull' _ hf)) (by simp)
            · exact (Option.some.inj (ht.symm.trans (hnot _ hf))).symm
          · exact (hnot t fun hf => hχ ⟨hf.1, ht ▸ hf.2⟩).trans (congrArg some ht)
        · have : IsEmpty {t // gl t = some χ} := ⟨fun ⟨t, ht⟩ => h2 (by
            by_cases hf : full t
            · exact absurd (ht.symm.trans (hfull' _ hf)) (by simp)
            · exact Option.some.inj (ht.symm.trans (hnot _ hf)) ▸
                (isMaslovIndex_juxtapose hα hβ hαβ x.1.2 t.1.1.2 v.1.2 t.2.1.1.2 t.2.2.1.2 2).2
                  rfl)⟩
          simp
  refine sum_convolve_eq_zero_of_classes (R := ZMod 2) (G := G) (x := x) (z := v)
    (T := fun a b => Disc α β J a.1 b.1) (glue := gl) (MK := MK)
    (M := fun _ _ t => IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1)
    (σ := fun _ _ _ => 1) n hlev hsum (fun k => k.elim c Ω)
    (fun j a b t => f j a b t.1.1) (fun j a b t => g j a b t.1.1) fun t => ?_
  rw [mul_one, mul_one]
  refine Eq.trans ?_ (hΩ t.1 t.2.1.1.1 t.2.2.1.1)
  by_cases hf : full t
  · rw [hfull' _ hf]
    exact (hfull _ hf.2).symm
  · rw [hnot _ hf]
    rfl

end FurtherTheory.RibbonMaps

end
