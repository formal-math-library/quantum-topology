/-
Specialisation of the amplitudes of the vertex from generic to rational weights.
-/
import Canon.Lemmas.Homfly.FangZong.VertexSpecialisation
import Canon.Lemmas.TopologicalVertex.HodgeSide.Assembly

/-!
# Amplitudes at rational weights

A series in the coupling whose coefficients are regular at `t = 0` has the series of their values
as its value, and taking values commutes with sums and products.  The Hodge amplitude is such a
series as long as no two-pointed vertex of the markings has a pole, and so is the framed amplitude
of the vertex.  So an equality of the two on the line through rational weights gives it at them.

## Main definitions

* `Homfly.TorusKnot.SpecializesSeries X X₀`: the coefficients of `X` specialise to those of `X₀`.

## Main results

* `Homfly.TorusKnot.SpecializesSeries.hodgeAmplitude`: the Hodge amplitude.
* `Homfly.TorusKnot.SpecializesSeries.markingAmplitude`: the framed amplitude.
* `Homfly.TorusKnot.hodgeAmplitude_eq_markingAmplitude_of_movedWeights`: the value at rational
  weights.
-/

noncomputable section

open Finset GraphSum TopologicalVertex TopologicalVertex.HodgeSide TopologicalVertex.Continuation

namespace Homfly.TorusKnot

variable {F : Type*} [Field F]

/-- The coefficients of the series `X` in the coupling are regular at `t = 0` and their values are
those of `X₀`. -/
def SpecializesSeries (X : LaurentSeries (LaurentSeries F)) (X₀ : LaurentSeries F) : Prop :=
  ∃ Y : LaurentSeries (PowerSeries F), laurentMap (HahnSeries.ofPowerSeries ℤ F) Y = X ∧
    laurentMap PowerSeries.constantCoeff Y = X₀

/-- A map of coefficients commutes with monomials. -/
theorem laurentMap_single {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℤ) (r : R) :
    laurentMap φ (HahnSeries.single n r) = HahnSeries.single n (φ r) :=
  HahnSeries.ext (funext fun m => by
    change φ _ = _
    rw [HahnSeries.coeff_single, HahnSeries.coeff_single, apply_ite φ, map_zero])

namespace SpecializesSeries

variable {X Y : LaurentSeries (LaurentSeries F)} {X₀ Y₀ : LaurentSeries F}

/-- The coefficients specialise. -/
theorem coeff (hX : SpecializesSeries X X₀) (n : ℤ) : Specializes (X.coeff n) (X₀.coeff n) := by
  obtain ⟨Z, rfl, rfl⟩ := hX
  exact ⟨Z.coeff n, rfl, rfl⟩

/-- A series with specialising coefficients specialises. -/
theorem of_coeff (h : ∀ n, Specializes (X.coeff n) (X₀.coeff n)) : SpecializesSeries X X₀ := by
  choose φ hφ hφ₀ using h
  refine ⟨⟨φ, X.isPWO_support.mono fun n hn h0 => hn ?_⟩, HahnSeries.ext (funext hφ),
    HahnSeries.ext (funext hφ₀)⟩
  exact HahnSeries.ofPowerSeries_injective ((hφ n).trans (h0.trans (map_zero _).symm))

/-- **The value is unique.** -/
theorem unique (hX : SpecializesSeries X X₀) (hX' : SpecializesSeries X Y₀) : X₀ = Y₀ :=
  HahnSeries.ext (funext fun n => (hX.coeff n).unique (hX'.coeff n))

/-- Zero. -/
theorem zero : SpecializesSeries (0 : LaurentSeries (LaurentSeries F)) 0 :=
  ⟨0, map_zero _, map_zero _⟩

/-- One. -/
theorem one : SpecializesSeries (1 : LaurentSeries (LaurentSeries F)) 1 :=
  ⟨1, map_one _, map_one _⟩

/-- Rational constants. -/
theorem algebraMap [Algebra ℚ F] (q : ℚ) :
    SpecializesSeries (algebraMap ℚ _ q) (algebraMap ℚ (LaurentSeries F) q) :=
  ⟨Algebra.algebraMap ℚ (LaurentSeries (PowerSeries F)) q,
    RingHom.congr_fun (RingHom.ext_rat ((laurentMap (HahnSeries.ofPowerSeries ℤ F)).comp
      (Algebra.algebraMap ℚ (LaurentSeries (PowerSeries F)))) _) q,
    RingHom.congr_fun (RingHom.ext_rat ((laurentMap PowerSeries.constantCoeff).comp
      (Algebra.algebraMap ℚ (LaurentSeries (PowerSeries F)))) _) q⟩

/-- Monomials. -/
theorem single {x : LaurentSeries F} {a : F} (hx : Specializes x a) (n : ℤ) :
    SpecializesSeries (HahnSeries.single n x) (HahnSeries.single n a) := by
  obtain ⟨φ, rfl, rfl⟩ := hx
  exact ⟨HahnSeries.single n φ, laurentMap_single _ _ _, laurentMap_single _ _ _⟩

/-- Constants. -/
theorem C {x : LaurentSeries F} {a : F} (hx : Specializes x a) :
    SpecializesSeries (HahnSeries.C x) (HahnSeries.C a) := by
  rw [HahnSeries.C_apply, HahnSeries.C_apply]
  exact single hx 0

/-- Power series. -/
theorem toLaurent_mk {c : ℕ → LaurentSeries F} {c₀ : ℕ → F} (h : ∀ j, Specializes (c j) (c₀ j)) :
    SpecializesSeries (toLaurent (PowerSeries.mk c)) (toLaurent (PowerSeries.mk c₀)) := by
  choose φ hφ hφ₀ using h
  exact ⟨HahnSeries.ofPowerSeries ℤ (PowerSeries F) (PowerSeries.mk φ),
    (laurentMap_ofPowerSeries _ _).trans (congrArg _ (PowerSeries.ext fun j => by simp [hφ j])),
    (laurentMap_ofPowerSeries _ _).trans (congrArg _ (PowerSeries.ext fun j => by simp [hφ₀ j]))⟩

/-- Products. -/
theorem mul (hX : SpecializesSeries X X₀) (hY : SpecializesSeries Y Y₀) :
    SpecializesSeries (X * Y) (X₀ * Y₀) := by
  obtain ⟨Z, rfl, rfl⟩ := hX
  obtain ⟨W, rfl, rfl⟩ := hY
  exact ⟨Z * W, map_mul _ _ _, map_mul _ _ _⟩

/-- Finite products. -/
theorem prod {ι : Type*} {s : Finset ι} {X : ι → LaurentSeries (LaurentSeries F)}
    {X₀ : ι → LaurentSeries F} (h : ∀ i ∈ s, SpecializesSeries (X i) (X₀ i)) :
    SpecializesSeries (∏ i ∈ s, X i) (∏ i ∈ s, X₀ i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using one
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (h i (Finset.mem_cons_self i s)).mul (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

/-- Finite sums. -/
theorem sum {ι : Type*} {s : Finset ι} {X : ι → LaurentSeries (LaurentSeries F)}
    {X₀ : ι → LaurentSeries F} (h : ∀ i ∈ s, SpecializesSeries (X i) (X₀ i)) :
    SpecializesSeries (∑ i ∈ s, X i) (∑ i ∈ s, X₀ i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    obtain ⟨Z, hZ, hZ₀⟩ := h i (Finset.mem_cons_self i s)
    obtain ⟨W, hW, hW₀⟩ := ih fun j hj => h j (Finset.mem_cons_of_mem hj)
    exact ⟨Z + W, by rw [map_add, hZ, hW], by rw [map_add, hZ₀, hW₀]⟩

variable [Algebra ℚ F]

/-- Sums over gatherings. -/
theorem setPartitionSum {A H : Type*} [Fintype H] {φ : Multiset A → LaurentSeries (LaurentSeries F)}
    {φ₀ : Multiset A → LaurentSeries F} (w : H → A)
    (h : ∀ M, M ≤ univ.val.map w → SpecializesSeries (φ M) (φ₀ M)) :
    SpecializesSeries (setPartitionSum φ w) (setPartitionSum φ₀ w) := by
  classical
  simp only [GraphSum.setPartitionSum, GraphSum.invFactorial, GraphSum.labelledSum, GraphSum.weight]
  exact sum fun a _ => (algebraMap _).mul (sum fun f _ => prod fun v _ =>
    h _ (Multiset.map_le_map (Finset.val_le_iff.2 (Finset.subset_univ _))))

/-- **The connected vertex**, away from the poles of the two-pointed one. -/
theorem vertexSeries {w : Fin 3 → LaurentSeries F} {w₀ : Fin 3 → F}
    (hw : ∀ i, Specializes (w i) (w₀ i)) (hw₀ : ∀ i, w₀ i ≠ 0) {M : Multiset (Fin 3 × ℕ)}
    (hM : ∀ p ∈ M, 0 < p.2)
    (hpole : ∀ p ∈ M, ∀ q ∈ M, flagParameter w₀ p + flagParameter w₀ q ≠ 0) :
    SpecializesSeries (vertexSeries w M) (vertexSeries w₀ M) := by
  have hnum : ∀ g, Specializes (vertexNumber g w M) (vertexNumber g w₀ M) := fun g => by
    have : CharZero F := charZero_of_injective_ringHom (Algebra.algebraMap ℚ F).injective
    have hpos : ∀ j : Fin M.toList.length, (M.toList[j].2 : F) ≠ 0 := fun j =>
      Nat.cast_ne_zero.2 (hM _ (Multiset.mem_toList.1 (List.getElem_mem j.2))).ne'
    refine Specializes.flagNumber g hw hw₀
      (fun j => (hw _).div (Specializes.natCast _) (hpos j))
      (fun j => div_ne_zero (hw₀ _) (hpos j)) fun _ h2 => ?_
    rw [← (finCongr h2.symm).sum_comp, Fin.sum_univ_two]
    exact hpole _ (Multiset.mem_toList.1 (List.getElem_mem _)) _
      (Multiset.mem_toList.1 (List.getElem_mem _))
  rw [HodgeSide.vertexSeries, HodgeSide.vertexSeries]
  split_ifs with h
  · exact zero
  refine (single Specializes.one _).mul (toLaurent_mk fun j => ?_)
  split_ifs with hj
  · exact (Specializes.one.neg.pow _).mul (hnum _)
  · exact Specializes.zero

/-- **The Hodge amplitude**, away from the poles of the two-pointed vertices. -/
theorem hodgeAmplitude {w : Fin 3 → LaurentSeries F} {w₀ : Fin 3 → F}
    (hw : ∀ i, Specializes (w i) (w₀ i)) (hw₀ : ∀ i, w₀ i ≠ 0) {L : Multiset (Fin 3 × ℕ)}
    (hL : ∀ p ∈ L, 0 < p.2)
    (hpole : ∀ p ∈ L, ∀ q ∈ L, flagParameter w₀ p + flagParameter w₀ q ≠ 0) :
    SpecializesSeries (hodgeAmplitude w L) (hodgeAmplitude w₀ L) := by
  rw [HodgeSide.hodgeAmplitude, HodgeSide.hodgeAmplitude]
  refine (C ?_).mul (setPartitionSum _ fun M hM => ?_)
  · rw [legProduct, legProduct]
    induction L using Multiset.induction with
    | empty => simpa using Specializes.one
    | cons p L ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (Specializes.legWeight hw hw₀ p.1 p.2).neg.mul
        (ih (fun q hq => hL q (Multiset.mem_cons_of_mem hq)) fun q hq r hr =>
          hpole q (Multiset.mem_cons_of_mem hq) r (Multiset.mem_cons_of_mem hr))
  · rw [map_univ_toList] at hM
    exact vertexSeries hw hw₀ (fun p hp => hL p (Multiset.mem_of_le hM hp))
      fun p hp q hq => hpole p (Multiset.mem_of_le hM hp) q (Multiset.mem_of_le hM hq)

/-- **The framed amplitude.** -/
theorem markingAmplitude {f : Fin 3 → LaurentSeries F} {f₀ : Fin 3 → F}
    (h : ∀ i, Specializes (f i) (f₀ i)) (L : Multiset (Fin 3 × ℕ)) :
    SpecializesSeries (markingAmplitude f L) (markingAmplitude f₀ L) :=
  of_coeff fun n => Specializes.coeff_amplitude h _ _ _ n

end SpecializesSeries

/-- **Hodge and framed amplitude at rational weights**: they agree away from the poles of the
two-pointed vertices if they do on the line through the weights. -/
theorem hodgeAmplitude_eq_markingAmplitude_of_movedWeights {w : Fin 3 → ℚ} (hw : ∀ i, w i ≠ 0)
    {L : Multiset (Fin 3 × ℕ)} (hL : ∀ p ∈ L, 0 < p.2)
    (hpole : ∀ p ∈ L, ∀ q ∈ L, flagParameter w p + flagParameter w q ≠ 0)
    (h : hodgeAmplitude (movedWeights w) L =
      markingAmplitude (fun i => movedWeights w (i + 1) / movedWeights w i) L) :
    hodgeAmplitude w L = markingAmplitude (fun i => w (i + 1) / w i) L :=
  (SpecializesSeries.hodgeAmplitude (specializes_movedWeights w) hw hL hpole).unique (by
    rw [h]
    exact SpecializesSeries.markingAmplitude
      (fun i => (specializes_movedWeights w _).div (specializes_movedWeights w i) (hw i)) L)

end Homfly.TorusKnot

end
