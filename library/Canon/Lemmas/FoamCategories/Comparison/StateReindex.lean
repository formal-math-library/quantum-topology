/-
Renaming the bases of factors and shifting their degrees.
-/
import Canon.Lemmas.FoamCategories.Comparison.StateCrossings

/-!
# Renamed and shifted factors

A renaming of the bases of factors that keeps `d` and shifts the parities and degrees by constants
gives an isomorphism of the homology of the factorizations; the signs are those of moving the
shifts of parity to the front.  A crossing at a state is the web of the state, shifted.

* `FoamCat.ColouredKR.totalReindex`: the isomorphism of tensor products.
* `FoamCat.ColouredKR.homologyPartReindex`: the isomorphism of homology.
* `FoamCat.ColouredKR.crossingStateEquiv`: a crossing at a state.
-/

noncomputable section

namespace FoamCat.ColouredKR

open MvPolynomial

variable {k σ : Type} [CommRing k] {m : ℕ} {F F' : Fin m → Factor k σ}
  (e : ∀ i, (F i).Gen ≃ (F' i).Gen) (p : Fin m → ZMod 2)

/-- The sign of moving shifts of parity in front of a tuple of the basis. -/
def reindexSign (g : ∀ i, (F i).Gen) : ℤ :=
  ((∑ l, (((F l).parity (g l)).val : ℤ) *
    ∑ i ∈ Finset.univ.filter (· < l), ((p i).val : ℤ)).negOnePow : ℤ)

/-- The map of tensor products of renamed factors. -/
def totalReindex : Total F →ₗ[MvPolynomial σ k] Total F' :=
  Finsupp.linearCombination (MvPolynomial σ k) fun g =>
    reindexSign p g • Finsupp.single (fun i => e i (g i)) 1

/-- The coefficients of a renamed element. -/
theorem totalReindex_apply (x : Total F) (g : ∀ i, (F i).Gen) :
    totalReindex e p x (fun i => e i (g i)) = reindexSign p g • x g := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, smul_add]
  | single g₀ c =>
    rw [totalReindex, Finsupp.linearCombination_single]
    by_cases hg : g₀ = g
    · subst hg
      simp [mul_comm]
    · have hne : (fun i => e i (g₀ i)) ≠ fun i => e i (g i) := fun h =>
        hg (funext fun i => (e i).injective (congrFun h i))
      simp [hg, hne]

/-- The sign is a sign. -/
theorem reindexSign_mul_self (g : ∀ i, (F i).Gen) : reindexSign p g * reindexSign p g = 1 := by
  rw [reindexSign, ← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- A renaming is bijective. -/
theorem totalReindex_bijective : Function.Bijective (totalReindex e p) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => Finsupp.ext fun g => ?_, fun y => ?_⟩
  · have h := congrArg (fun z : Total F' => reindexSign p g • z fun i => e i (g i)) hx
    simpa only [totalReindex_apply, smul_smul, reindexSign_mul_self, one_smul, Finsupp.coe_zero,
      Pi.zero_apply, smul_zero] using h
  · induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add u v hu hv =>
      obtain ⟨u, rfl⟩ := hu
      obtain ⟨v, rfl⟩ := hv
      exact ⟨u + v, map_add _ _ _⟩
    | single g' c =>
      refine ⟨Finsupp.single (fun i => (e i).symm (g' i))
        (reindexSign p (fun i => (e i).symm (g' i)) • c), ?_⟩
      rw [totalReindex, Finsupp.linearCombination_single, smul_comm, smul_assoc, smul_smul,
        reindexSign_mul_self, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp

variable (hd : ∀ i g, (F' i).d (e i g) = ((F i).d g).mapDomain (e i))
  (hp : ∀ i g, (F' i).parity (e i g) = (F i).parity g + p i)
  (hflip : ∀ i g h, (F i).d g h ≠ 0 → (F i).parity h = (F i).parity g + 1)
include hd hp hflip

/-- A renaming commutes with the differential of the factorizations. -/
theorem totalReindex_totalD (x : Total F) :
    totalReindex e p (totalD F x) = totalD F' (totalReindex e p x) := by
  classical
  refine LinearMap.congr_fun (f := totalReindex e p ∘ₗ totalD F)
    (g := totalD F' ∘ₗ totalReindex e p) (Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_) x
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, totalD, totalReindex,
    Finsupp.linearCombination_single, one_smul, map_sum, map_zsmul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hd, ← Finsupp.mapDomain_comp, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.mapDomain, Finsupp.sum, Finset.smul_sum,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Function.comp_apply, Function.comp_apply, smul_comm ((F l).d (g l) u), Finsupp.smul_single,
    smul_eq_mul, mul_one, smul_smul, smul_smul,
    show (fun i => e i (Function.update g l u i)) =
      Function.update (fun i => e i (g i)) l (e l u) from
      funext fun i => Function.apply_update (fun i => e i) g l u i]
  refine congrArg (· • Finsupp.single _ ((F l).d (g l) u)) ?_
  have hu' := hflip l (g l) u (Finsupp.mem_support_iff.1 hu)
  simp only [reindexSign, parityBefore, ← Units.val_mul, ← Int.negOnePow_add]
  refine congrArg Units.val ((Int.negOnePow_eq_iff _ _).2 ?_)
  rw [even_iff_two_dvd]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
  simp only [Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, sum_update (fun l x => ((F l).parity x) *
      ∑ i ∈ Finset.univ.filter (· < l), p i) g l u, Finset.mem_univ, if_true, hu', hp,
    Finset.sum_add_distrib]
  ring

variable {wt : σ → ℤ} (h : Fin m → ℤ) (c : Fin m → ℤ)
  (hh : ∀ i g, (F' i).homDegree (e i g) = (F i).homDegree g + h i)
  (hc : ∀ i g, (F' i).qDegree (e i g) = (F i).qDegree g + c i)
include hh hc

omit hd hflip in
/-- A renaming shifts the pieces. -/
theorem totalReindex_mem_totalPiece_iff {ε : ZMod 2} {i j : ℤ} (x : Total F) :
    totalReindex e p x ∈ totalPiece F' wt (ε + ∑ l, p l) (i + ∑ l, h l) (j + ∑ l, c l) ↔
      x ∈ totalPiece F wt ε i j := by
  have key : ∀ g : ∀ l, (F l).Gen,
      ((¬(∑ l, (F' l).parity (e l (g l)) = ε + ∑ l, p l ∧
          ∑ l, (F' l).homDegree (e l (g l)) = i + ∑ l, h l) →
            totalReindex e p x (fun l => e l (g l)) = 0) ∧
        IsWeightedHomogeneous wt (totalReindex e p x fun l => e l (g l))
          (j + ∑ l, c l - ∑ l, (F' l).qDegree (e l (g l)))) ↔
      ((¬(∑ l, (F l).parity (g l) = ε ∧ ∑ l, (F l).homDegree (g l) = i) → x g = 0) ∧
        IsWeightedHomogeneous wt (x g) (j - ∑ l, (F l).qDegree (g l))) := fun g => by
    simp only [hp, hh, hc, Finset.sum_add_distrib, add_left_inj, add_sub_add_right_eq_sub,
      totalReindex_apply]
    rcases Int.units_eq_one_or ((∑ l, (((F l).parity (g l)).val : ℤ) *
        ∑ i ∈ Finset.univ.filter (· < l), ((p i).val : ℤ)).negOnePow) with hs | hs
    · simp only [reindexSign, hs, Units.val_one, one_smul]
    · simp only [reindexSign, hs, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_eq_zero]
      exact and_congr_right fun _ =>
        ⟨fun hn => by simpa using (weightedHomogeneousSubmodule k wt _).neg_mem hn,
          fun hn => (weightedHomogeneousSubmodule k wt _).neg_mem hn⟩
  refine ⟨fun hx g => (key g).1 (hx _), fun hx g' => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g : ∀ l, (F l).Gen, (fun l => e l (g l)) = g' :=
    ⟨fun l => (e l).symm (g' l), by simp⟩
  exact (key g).2 (hx g)

/-- **The isomorphism of homology of renamed and shifted factors.** -/
def homologyPartReindex (ε : ZMod 2) (i j : ℤ) :
    homologyPart F wt ε i j ≃ₗ[k]
      homologyPart F' wt (ε + ∑ l, p l) (i + ∑ l, h l) (j + ∑ l, c l) :=
  let T : Total F ≃ₗ[k] Total F' :=
    LinearEquiv.ofBijective ((totalReindex e p).restrictScalars k) (totalReindex_bijective e p)
  have hB : (boundaryPart F).map T.toLinearMap = boundaryPart F' := by
    ext y
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨totalReindex e p u, (totalReindex_totalD e p hd hp hflip u).symm⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨u, rfl⟩ := (totalReindex_bijective e p).2 v
      exact ⟨totalD F u, ⟨u, rfl⟩, totalReindex_totalD e p hd hp hflip u⟩
  let Q := Submodule.Quotient.equiv (boundaryPart F) (boundaryPart F') T hB
  (Q.submoduleMap (homologyPart F wt ε i j)).trans <| LinearEquiv.ofEq _ _ <| by
    have hcyc : (cyclePart F wt ε i j).map T.toLinearMap =
        cyclePart F' wt (ε + ∑ l, p l) (i + ∑ l, h l) (j + ∑ l, c l) := by
      ext y
      obtain ⟨x, rfl⟩ := (totalReindex_bijective e p).2 y
      rw [show totalReindex e p x = T x from rfl, Submodule.mem_map_equiv, T.symm_apply_apply]
      refine and_congr (totalReindex_mem_totalPiece_iff e p hp h c hh hc x).symm ?_
      refine ⟨fun hx => LinearMap.mem_ker.2 ((totalReindex_totalD e p hd hp hflip x).symm.trans ?_),
        fun hx => LinearMap.mem_ker.2 ((totalReindex_bijective e p).1 ?_)⟩
      · rw [show totalD F x = 0 from hx, map_zero]
      · exact (totalReindex_totalD e p hd hp hflip x).trans (hx.trans (map_zero _).symm)
    rw [homologyPart, homologyPart, ← hcyc, ← Submodule.map_comp, ← Submodule.map_comp]
    rfl

/-- The isomorphism on the class of an element. -/
theorem homologyPartReindex_apply {ε : ZMod 2} {i j : ℤ} (q : homologyPart F wt ε i j)
    {x : Total F} (hq : (q : Total F ⧸ boundaryPart F) = Submodule.Quotient.mk x) :
    (homologyPartReindex e p hd hp hflip h c hh hc ε i j q : Total F' ⧸ boundaryPart F') =
      Submodule.Quotient.mk (totalReindex e p x) := by
  have hle : boundaryPart F ≤ (boundaryPart F').comap ((totalReindex e p).restrictScalars k) := by
    rintro _ ⟨u, rfl⟩
    exact ⟨totalReindex e p u, (totalReindex_totalD e p hd hp hflip u).symm⟩
  exact (congrArg ((boundaryPart F).mapQ _ ((totalReindex e p).restrictScalars k) hle) hq).trans rfl

end FoamCat.ColouredKR

namespace FoamCat.ColouredKR

variable {k P : Type} [CommRing k] {colP : P → ℕ} {N a b : ℕ} {positive : Bool}
  {χ : ∀ t t' : CrossingState a b,
    (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
  {φ : Fin 4 → P} {hφ : ∀ i, colP (φ i) = cornerColour a b i}

/-- The homological degree of a state of a crossing. -/
def stateDegree (positive : Bool) (t : CrossingState a b) : ℤ :=
  signOf positive * ((b : ℤ) - (t.1 : ℕ) - commonColour a b)

/-- The basis of a crossing at a state is that of the web of the state. -/
def crossingStateEquiv (t : CrossingState a b) :
    ((Factor.ofCrossing N a b positive χ φ hφ).restrict fun g => g.1 = t).Gen ≃
      (Factor.ofWeb k N (crossingWeb a b t) φ hφ).Gen :=
  Equiv.sigmaSubtype t

/-- **A crossing at a state is the web of the state, shifted.** -/
theorem crossingStateEquiv_spec (t : CrossingState a b)
    (g : ((Factor.ofCrossing N a b positive χ φ hφ).restrict fun g => g.1 = t).Gen) :
    let F := Factor.ofWeb k N (crossingWeb a b t) φ hφ
    let G := (Factor.ofCrossing N a b positive χ φ hφ).restrict fun g => g.1 = t
    F.d (crossingStateEquiv t g) = (G.d g).mapDomain (crossingStateEquiv t) ∧
      F.parity (crossingStateEquiv t g) = G.parity g + commonColour a b ∧
      F.homDegree (crossingStateEquiv t g) = G.homDegree g + -stateDegree positive t ∧
      F.qDegree (crossingStateEquiv t g) = G.qDegree g + -(signOf positive *
        ((commonColour a b : ℤ) * (N + 1 - commonColour a b) - ((b : ℤ) - (t.1 : ℕ)))) := by
  classical
  obtain ⟨⟨t₀, g₀⟩, hg⟩ := g
  obtain rfl : t₀ = t := hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Finsupp.ext fun h => ?_
    obtain ⟨h', hh'⟩ :=
      (crossingStateEquiv (k := k) (N := N) (positive := positive) (χ := χ) (φ := φ) (hφ := hφ)
        t₀).surjective h
    rw [← hh']
    obtain ⟨⟨t₁, h₁⟩, hh⟩ := h'
    obtain rfl : t₁ = t₀ := hh
    refine Eq.trans ?_ (Finsupp.mapDomain_apply (Equiv.injective _) _ _).symm
    exact (Finsupp.mapDomain_apply
      (sigma_mk_injective (β := fun t' : CrossingState a b =>
        Finset (Fin (crossingWeb a b t').numRows) × ((crossingWeb a b t').InnerVar →₀ ℕ)) (i := t₁))
      (expand (crossingWeb a b t₁) φ hφ ((crossingWeb a b t₁).differential k N
        (basisElement k (crossingWeb a b t₁) g₀))) h₁).symm
  · exact ((add_assoc _ _ _).trans
      ((congrArg _ (CharTwo.add_self_eq_zero _)).trans (add_zero _))).symm
  · exact (add_neg_cancel (stateDegree positive t₀)).symm
  · exact (add_neg_cancel_right _ _).symm

end FoamCat.ColouredKR

end
