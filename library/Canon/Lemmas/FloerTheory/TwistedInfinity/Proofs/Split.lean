/-
Lemmas only: the signed twisted matrix of a winding splits along each wound direction.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.StepBundle
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.HatTips
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.PartBounds
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.SplitCounts
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Square
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.TwistedSystems

/-!
# The signed twisted matrix splits along each direction

On a torsion part of a winding with many turns the exponent of a direction is zero or one on each
disc, and one only from the generators on its rising piece to the others.  At the two high tips the
signed hat complexes are exact, for every system of orientations, in particular for those changed by
signs at the turn points.  So the signed twisted matrix splits along the direction (Ozsváth and
Szabó, *Holomorphic disks and three-manifold invariants: properties and applications*, Section 10).

## Main results

* `FloerTheory.TwistedInfinity.signedTwistedMatrix_apply`: an entry in the values of domains.
* `FloerTheory.TwistedInfinity.signedTwistedMatrix_append`: the same with units at pairs of points.
* `FloerTheory.TwistedInfinity.exists_split`: the splitting.
-/

open scoped Manifold ContDiff ENNReal
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory.TorsionNonvanishing
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FloerAnalysis.Weighted (weight)

noncomputable section

namespace FloerTheory.TwistedInfinity

section Entries

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {G : Set (Gen α β)}
  {R : Type*} [CommRing R] (os : CoherentOrientation 𝒥 (torus (range ∘ α)) (torus (range ∘ β)))
  {y x : G} [Fintype (Disc α β J x.1 y.1)] {g : Disc α β J x.1 y.1 → S → ℤ}
  (hg : ∀ t, IsDomain (range ∘ α) (range ∘ β) t.1.1 (g t))

include hg

/-- An entry of the signed twisted matrix in the values of domains of the discs. -/
theorem signedTwistedMatrix_apply {l : ℕ} {q : Fin l → S}
    (hq : ∀ j, q j ∈ offCurves (range ∘ α) (range ∘ β)) (u : Fin l → R) :
    signedTwistedMatrix os J q u G y x =
      ∑ t : Disc α β J x.1 y.1, ((os.diskSign (x := x.1) (y := y.1) J t.1.1 t.2.1 : ℤ) : R) *
        ∏ j, u j ^ (g t (q j)).toNat := by
  rw [signedTwistedMatrix, Matrix.of_apply, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun t _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  rw [exponent_apply hq ((hg t _ (hq j) _).2 rfl)]

/-- The same with a unit at the second of each pair of points and its inverse at the first. -/
theorem signedTwistedMatrix_append {m : ℕ} {p q : Fin m → S}
    (hp : ∀ j, p j ∈ offCurves (range ∘ α) (range ∘ β))
    (hq : ∀ j, q j ∈ offCurves (range ∘ α) (range ∘ β)) (h₀ : ∀ t j, 0 ≤ g t (p j))
    (h₁ : ∀ t j, 0 ≤ g t (q j)) (v : Fin m → Rˣ) :
    signedTwistedMatrix os J (Fin.append p q)
        (Fin.append (fun j => (((v j)⁻¹ : Rˣ) : R)) fun j => (v j : R)) G y x =
      ∑ t : Disc α β J x.1 y.1, ((os.diskSign (x := x.1) (y := y.1) J t.1.1 t.2.1 : ℤ) : R) *
        ((∏ j, v j ^ (g t (q j) - g t (p j)) : Rˣ) : R) := by
  rw [signedTwistedMatrix_apply os hg (Fin.addCases (fun j => by rw [Fin.append_left]; exact hp j)
    fun j => by rw [Fin.append_right]; exact hq j)]
  refine Finset.sum_congr rfl fun t _ => congrArg _ ?_
  rw [Fin.prod_univ_add, Units.coe_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (h₀ t j)
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (h₁ t j)
  simp only [Fin.append_left, Fin.append_right, ha, hb, Int.toNat_natCast]
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, sub_eq_neg_add,
    zpow_add, zpow_neg, zpow_natCast, zpow_natCast, inv_pow]

end Entries

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} (F : WindFrame X d k) (hd : 0 < d)

/-- **The signed twisted matrix splits along each wound direction.** -/
theorem exists_split {s : ℕ} (e : Fin (s + 1) ↪ Fin k) (i : Fin (s + 1)) :
    HoldsForWindings F fun N h hw => ∀ Δ : AnalyticData (windDiagram hd (Finset.univ.map e) hw),
      Δ.HoldsForGenericPath fun J =>
        ∀ (os : TamedSystem (windDiagram hd (Finset.univ.map e) hw)) x, IsTorsionAt _ x →
          ∀ [Fintype (part _ x)], IsSplitAlong i
            (fun y : part (windDiagram hd (Finset.univ.map e) hw) x =>
              F.IsRisenAt (-(N : ℤ)) h (e i) y.1.1)
            (signedTwistedMatrix os J (windPoints F e) (laurentTurns (s + 1)) (part _ x))
            (signedTwistedMatrix os J (windPoints F (withoutDirection e i)) (laurentTurns s)
              (part _ x)) := by
  have hi : e i ∈ Finset.univ.map e := Finset.mem_map_of_mem e (Finset.mem_univ i)
  obtain ⟨B, C, hbound⟩ := exists_partBounds F hd (Finset.univ.map e) (e i) hi
  refine (hbound.and (exists_hatTips F hd e i)).mono fun N h hw hN ⟨⟨hB, hC, hpart⟩, hhat⟩ Δ => ?_
  have : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_both
    (Δ.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num) ENNReal.ofNat_ne_top)
    (holdsForGenericPath_both (hhat Δ _ (.inl rfl)) (hhat Δ _ (.inr rfl)))
  refine ⟨U, hU, hUd, fun J hJ os x hx inst => ?_⟩
  obtain ⟨⟨hpath, hreg⟩, hhatT, hhatB⟩ := hUP J hJ
  let D := windDiagram hd (Finset.univ.map e) hw
  have hadm : D.IsAdmissible := hw.isAdmissible hd (by omega) _
  have hN' : |(N : ℤ) - 1| ≤ |(-(N : ℤ))| := by
    rw [abs_neg, Nat.abs_cast, abs_of_nonneg (by omega)]
    omega
  -- the points are off the circles
  have hL (j) : F.turnLeft (e j) ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (hw.turn_notMem (by omega) _ (e j)).1
  have hR (j) : F.turnRight (e j) ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (hw.turn_notMem (by omega) _ (e j)).2
  have hz : F.z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := hw.z_notMem _
  have hT : F.tipPoint (-(N : ℤ)) (N - 1) (e i) ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    hw.tipPoint_notMem _ _ _ hN' (.inl hi)
  have hB' : F.tipPoint (-(N : ℤ)) (-(N - 1)) (e i) ∈
      offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    hw.tipPoint_notMem _ _ _ (by rwa [abs_neg]) (.inl hi)
  have hin : TwistedInputs D.lower D.upper (Fin.elim0 : Fin 0 → D.Surface) J.1 (part D x) :=
    twistedInputs_part Δ rfl hadm hpath hreg hx fun j => j.elim0
  have (a b : part D x) : Finite (Disc D.lower D.upper J.1 a.1 b.1) := hin.finite _ a.2 _ b.2
  have (a b : part D x) := Fintype.ofFinite (Disc D.lower D.upper J.1 a.1 b.1)
  choose g hg using fun (a b : part D x) (t : Disc D.lower D.upper J.1 a.1 b.1) =>
    exists_isDomain t.1.1
  obtain ⟨M, σ, σ', hgrade, hexp, hTT, hBB⟩ := WindFrame.exists_stepBundle hd hw hi Δ hpath hx
    (hpart x hx).1 (hpart x hx).2 (l := (N : ℤ) - 1) hB (by omega) hC
  have hmul (a b t) {p : X} (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :=
    (hg a b t p hp _).2 rfl
  have hpos (a b t) {p : X} (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
      0 ≤ g a b t p := by
    obtain ⟨-, u, hu, -⟩ := (⟨_, t.2.2⟩ : (Orbits D.lower D.upper J.1 t.1.1).Nonempty)
    exact GLUA.isClassMultiplicity_nonneg Δ.toNearlySymmetricData hpath hu hp (hmul a b t hp)
  -- signs at the turn points belong to other systems of orientations
  have hsys (ε : Fin (s + 1) → ℤˣ) : ∃ o : TamedSystem D, ∀ a b t,
      ((∏ j, ε j ^ (g a b t (F.turnRight (e j)) - g a b t (F.turnLeft (e j))) : ℤˣ) : ℤ) *
        os.diskSign (x := a.1) (y := b.1) J.1 t.1.1 t.2.1 =
          o.diskSign (x := a.1) (y := b.1) J.1 t.1.1 t.2.1 := by
    obtain ⟨o, ho⟩ := exists_twistedSystem os hL hR ε
    exact ⟨o, fun a b t => (ho J.1 a.1 b.1 t _ _ (fun j => hmul a b t (hL j))
      fun j => hmul a b t (hR j)).symm⟩
  have htip {p : X} (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
      (h : ∀ o : TamedSystem D, IsExact (signedTwistedMatrix o J.1 (fun _ : Fin 1 => p)
        (fun _ => (0 : ℤ)) (part D x))) (ε : Fin (s + 1) → ℤˣ) :
      IsExact (Matrix.of fun b a : part D x => ∑ t, if g a b t p = 0 then
        ((∏ j, ε j ^ (g a b t (F.turnRight (e j)) - g a b t (F.turnLeft (e j))) : ℤˣ) : ℤ) *
          os.diskSign (x := a.1) (y := b.1) J.1 t.1.1 t.2.1 else 0) := by
    obtain ⟨o, ho⟩ := hsys ε
    refine (congrArg IsExact (Matrix.ext fun b a => ?_)).mpr (h o)
    refine Eq.trans ?_ (signedTwistedMatrix_apply o (hg a b) (fun _ => hp) _).symm
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ho, Fin.prod_univ_one, zero_pow_eq, Int.cast_id, mul_ite, mul_one, mul_zero]
    exact if_congr (by have := hpos a b t hp; omega) rfl rfl
  have key := isSplitAlong_of_counts i
    (r := fun y : part D x => F.IsRisenAt (-(N : ℤ)) h (e i) y.1.1)
    (f := fun a b t => os.diskSign (x := a.1) (y := b.1) J.1 t.1.1 t.2.1)
    (m := fun a b t => g a b t F.z)
    (n := fun a b t j => g a b t (F.turnRight (e j)) - g a b t (F.turnLeft (e j)))
    (σ := σ) (σ' := σ') (fun a b t => (hgrade a b t _ (hmul a b t hz)).2)
    (fun a b t => by
      have := hexp a b t _ _ (hmul a b t (hL i)) (hmul a b t (hR i))
      simp only [sub_eq_iff_eq_add', add_zero]
      exact this)
    (fun a b t => by
      have := hTT a b t _ _ _ _ (hmul a b t hz) (hmul a b t hT) (hmul a b t (hL i))
        (hmul a b t (hR i))
      simp only [sub_eq_zero, ne_eq]
      exact this)
    (fun a b t => by
      have := hBB a b t _ _ _ _ (hmul a b t hz) (hmul a b t hB') (hmul a b t (hL i))
        (hmul a b t (hR i))
      simp only [sub_eq_zero, ne_eq]
      exact this)
    (fun ε => by
      obtain ⟨o, ho⟩ := hsys ε
      refine Eq.trans (congrArg (fun K => K * K) (Matrix.ext fun b a => ?_))
        (signedTwistedMatrix_mul_self Δ rfl hadm hpath hreg o hx (q := Fin.elim0)
          (fun j => j.elim0) (Fin.elim0 : Fin 0 → ℤ))
      refine Eq.trans ?_ (signedTwistedMatrix_apply o (hg a b) (fun j => j.elim0) _).symm
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [ho, Fin.prod_univ_zero, mul_one, Int.cast_id])
    (htip hT fun o => hhatT o x hx) (htip hB' fun o => hhatB o x hx)
  refine (congrArg₂ (IsSplitAlong i _) (Matrix.ext fun b a => ?_)
    (Matrix.ext fun b a => ?_)).mpr key
  · exact signedTwistedMatrix_append os (hg a b) hL hR (fun t j => hpos a b t (hL j))
      (fun t j => hpos a b t (hR j)) laurentUnit
  · exact signedTwistedMatrix_append os (hg a b) (fun j => hL (i.succAbove j))
      (fun j => hR (i.succAbove j)) (fun t j => hpos a b t (hL _)) (fun t j => hpos a b t (hR _))
      laurentUnit

end FloerTheory.TwistedInfinity

end
