import Canon.Lemmas.KhovanovRozansky.Rasmussen.CubeHomologyModel
import Canon.Lemmas.KhovanovRozansky.Rasmussen.LinkHomologyCube
import Canon.Lemmas.Soergel.Rasmussen.ModelConcentrated
import Canon.Lemmas.Soergel.Rasmussen.BalancedModel
import Canon.Lemmas.Soergel.Rasmussen.Staircase

/-!
# The `sl(n)` homology of a closed braid as the homology of one row of its cube

The model of the Rouquier complex of a braid word `w` is concentrated, so the `sl(n)` homology
of the closure of `w` is computed by the top row of its Koszul chains. Read on the cube of
quotients, this row puts at a resolution `ε` the quotient `vertexCycles / vertexBoundaries` of
two spaces of classes in `ℚ[Mark w] ⧸ innerIdeal n w ε`:

* the classes of one degree that the differences of the two marks of every closing arc kill;
* the sums `∑ s, π_s z_s`, over the families `z` with `θ_s z_t = θ_t z_s`, where `θ_s` and `π_s`
  are the two entries of the Koszul pair of the closing arc at the position `s`.

The differential is the signed sum of the maps `edgeMap` along the edges of the cube. No matrix
factorization is left in this description.

## Main definitions

* `KhovanovRozansky.Rasmussen.vertexCycles`, `vertexBoundaries`: the two spaces of a resolution.
* `KhovanovRozansky.Rasmussen.cubeRow`: families over the resolutions of one cube degree.
* `KhovanovRozansky.Rasmussen.cubeRowDiff`: the differential of the row.
* `KhovanovRozansky.Rasmussen.rowCycles`, `rowBoundaries`, `rowHomology`: the cycles, the
  boundaries and the homology of the row.

## Main result

* `KhovanovRozansky.Rasmussen.nonempty_linkHomology_linearEquiv_cubeRow`: the `sl(n)` homology of
  the closure diagram of `w` is the homology of the row.
-/

noncomputable section

open MvPolynomial MatrixFactorization

namespace KhovanovRozansky

namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-! ### The spaces of one resolution -/

/-- The classes, in the quotient by the ideal of a resolution, of the polynomials of degree `d`,
every mark having degree two. -/
def classPiece (ε : Fin w.length → Bool) (d : ℤ) :
    Submodule ℚ (MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) :=
  (weightedHomogeneousSubmodule ℚ (fun _ : Mark w => (2 : ℤ)) d).map
    (Ideal.Quotient.mkₐ ℚ (innerIdeal n w ε)).toLinearMap

/-- A class of degree `d` is one with a representative of degree `d`. -/
theorem mem_classPiece_iff {ε : Fin w.length → Bool} {d : ℤ}
    {x : MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε} :
    x ∈ classPiece n w ε d ↔
      ∃ q, HasDegree q d ∧ x = Ideal.Quotient.mk (innerIdeal n w ε) q :=
  ⟨fun ⟨q, hq, hqx⟩ => ⟨q, hq, hqx.symm⟩, fun ⟨q, hq, hqx⟩ => ⟨q, hq, hqx.symm⟩⟩

/-- The class of the difference `θ_s` of the two marks of the closing arc at the position `s`. -/
def arcTheta (ε : Fin w.length → Bool) (s : Fin m) :
    MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε :=
  Ideal.Quotient.mk (innerIdeal n w ε) (rowPair n w X ε (outerMark w s)).2

/-- The class of `π_s`, the first entry of the Koszul pair of the closing arc at the
position `s`. -/
def arcPi (ε : Fin w.length → Bool) (s : Fin m) :
    MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε :=
  Ideal.Quotient.mk (innerIdeal n w ε) (rowPair n w X ε (outerMark w s)).1

/-- The cycles of a resolution in degree `d`: the classes of that degree killed by the
differences of the marks of all the closing arcs. -/
def vertexCycles (ε : Fin w.length → Bool) (d : ℤ) :
    Submodule ℚ (MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) :=
  classPiece n w ε d ⊓ ⨅ s, LinearMap.ker (LinearMap.mulLeft ℚ (arcTheta n w ε s))

/-- A cycle is a class of the degree killed by every `θ` of a closing arc. -/
theorem mem_vertexCycles_iff {ε : Fin w.length → Bool} {d : ℤ}
    {x : MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε} :
    x ∈ vertexCycles n w ε d ↔ x ∈ classPiece n w ε d ∧ ∀ s, arcTheta n w ε s * x = 0 := by
  simp [vertexCycles, Submodule.mem_iInf]

/-- The boundaries of a resolution in degree `d`: the sums `∑ s, π_s z_s` over the families `z`
of classes of degree `d - 2 n` with `θ_s z_t = θ_t z_s`. -/
def vertexBoundaries (ε : Fin w.length → Bool) (d : ℤ) :
    Submodule ℚ (MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) :=
  (Submodule.pi Set.univ (fun _ : Fin m => classPiece n w ε (d - 2 * n)) ⊓
      ⨅ s, ⨅ t, LinearMap.ker
        (LinearMap.mulLeft ℚ (arcTheta n w ε s) ∘ₗ LinearMap.proj t -
          LinearMap.mulLeft ℚ (arcTheta n w ε t) ∘ₗ LinearMap.proj s)).map
    (∑ s, LinearMap.mulLeft ℚ (arcPi n w ε s) ∘ₗ LinearMap.proj s)

/-- A boundary is a sum `∑ π_s z_s` over a compatible family. -/
theorem mem_vertexBoundaries_iff {ε : Fin w.length → Bool} {d : ℤ}
    {x : MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε} :
    x ∈ vertexBoundaries n w ε d ↔ ∃ z : Fin m → MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε,
      (∀ s, z s ∈ classPiece n w ε (d - 2 * n)) ∧
      (∀ s t, arcTheta n w ε s * z t = arcTheta n w ε t * z s) ∧
      ∑ s, arcPi n w ε s * z s = x := by
  simp [vertexBoundaries, Submodule.mem_iInf, sub_eq_zero, and_assoc]

/-! ### The row -/

/-- The degree at the resolution `ε` of the row of quantum degree `j`. -/
def vertexDegree (j : ℤ) (ε : Fin w.length → Bool) : ℤ :=
  j - ((n : ℤ) - 1) * writhe w + ((n : ℤ) - 1) * m +
    2 * ((Finset.univ.filter fun l : Fin w.length => ε l = true ∧ (w.get l).2 = false).card : ℤ)

/-- The families over the resolutions that lie in the given subspaces at the resolutions of
cube degree `i` and vanish at the others. -/
def cubeRow
    (S : ∀ ε : Fin w.length → Bool, Submodule ℚ (MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε))
    (i : ℤ) :
    Submodule ℚ (∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) :=
  Submodule.pi Set.univ fun ε => if cubeDegree w ε = i then S ε else ⊥

/-- An element of a row is supported on the resolutions of its degree, with values in their
spaces. -/
theorem mem_cubeRow_iff
    {S : ∀ ε : Fin w.length → Bool, Submodule ℚ (MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε)}
    {i : ℤ} {z : ∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε} :
    z ∈ cubeRow n w S i ↔
      ∀ ε, (cubeDegree w ε = i → z ε ∈ S ε) ∧ (cubeDegree w ε ≠ i → z ε = 0) := by
  simp only [cubeRow, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  refine forall_congr' fun ε => ?_
  by_cases h : cubeDegree w ε = i <;> simp [h]

/-- The differential of the row: at a resolution, the sum over the crossings of the maps from
the other resolution of the crossing, with the sign of the wide edges before it. -/
def cubeRowDiff :
    (∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) →ₗ[ℚ]
      ∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε :=
  LinearMap.pi fun ε => ∑ j : Fin w.length,
    if ε j = !(w.get j).2 then
      ((-1 : ℤ) ^ (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card) •
        ((edgeMap n w ε j).restrictScalars ℚ ∘ₗ LinearMap.proj (Function.update ε j (w.get j).2))
    else 0

/-- The differential of the cube is the signed sum of the edge maps. -/
theorem cubeRowDiff_apply
    (z : ∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε)
    (ε : Fin w.length → Bool) :
    cubeRowDiff n w z ε = ∑ j : Fin w.length,
      if ε j = !(w.get j).2 then
        ((-1 : ℤ) ^ (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card) •
          edgeMap n w ε j (z (Function.update ε j (w.get j).2))
      else 0 := by
  simp only [cubeRowDiff, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h <;> rfl

/-- The cycles of the row in cube degree `i` and quantum degree `j`: the families of cycles
whose image under the differential consists of boundaries. -/
def rowCycles (i j : ℤ) :
    Submodule ℚ (∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) :=
  cubeRow n w (fun ε => vertexCycles n w ε (vertexDegree n w j ε)) i ⊓
    (cubeRow n w (fun ε => vertexBoundaries n w ε (vertexDegree n w j ε)) (i + 1)).comap
      (cubeRowDiff n w)

/-- The boundaries of the row in cube degree `i` and quantum degree `j`: the families of
boundaries and the images of the families of cycles under the differential. -/
def rowBoundaries (i j : ℤ) :
    Submodule ℚ (∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) :=
  cubeRow n w (fun ε => vertexBoundaries n w ε (vertexDegree n w j ε)) i ⊔
    (cubeRow n w (fun ε => vertexCycles n w ε (vertexDegree n w j ε)) (i - 1)).map
      (cubeRowDiff n w)

set_option maxSynthPendingDepth 3 in
/-- The homology of the row in cube degree `i` and quantum degree `j`. -/
abbrev rowHomology (i j : ℤ) : Type :=
  ↥(rowCycles n w i j) ⧸ (rowBoundaries n w i j).submoduleOf (rowCycles n w i j)

/-! ### The row and the top row of the model -/

section Model

variable {n} {w}
  {θ : (Soergel.rouquierModel ℚ m w).carrier ≃ₗ[ℚ]
    (∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε)}

/-- The chain supported on the set of all the variables whose value corresponds to a family
over the resolutions. -/
def topEmbed (θ : (Soergel.rouquierModel ℚ m w).carrier ≃ₗ[ℚ]
    (∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε)) :
    (∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) →ₗ[ℚ]
      (Finset (Fin m) → (Soergel.rouquierModel ℚ m w).carrier) :=
  LinearMap.single ℚ (fun _ : Finset (Fin m) => (Soergel.rouquierModel ℚ m w).carrier)
      Finset.univ ∘ₗ θ.symm.toLinearMap

/-- The embedding into the top row has its value at the full set of arcs. -/
theorem topEmbed_apply_univ
    (z : ∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) :
    topEmbed θ z Finset.univ = θ.symm z :=
  Pi.single_eq_same _ _

/-- The embedding into the top row vanishes off the full set of arcs. -/
theorem topEmbed_apply_of_ne
    (z : ∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε)
    {I : Finset (Fin m)} (h : I ≠ Finset.univ) : topEmbed θ z I = 0 :=
  Pi.single_eq_of_ne h _

/-- The sets of `m - 1` positions are the complements of the single positions. -/
private theorem exists_eq_erase_univ {I : Finset (Fin m)} (h : (I.card : ℤ) = (m : ℤ) - 1) :
    ∃ s, I = Finset.univ.erase s := by
  have h1 : Iᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h1
  refine ⟨s, ?_⟩
  rw [← compl_compl I, hs, Finset.compl_singleton]

/-- Leaving out one of the `m` arcs leaves `m - 1`. -/
private theorem card_erase_univ (s : Fin m) :
    ((Finset.univ.erase s : Finset (Fin m)).card : ℤ) = (m : ℤ) - 1 := by
  have := Finset.card_erase_add_one (Finset.mem_univ s)
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

/-- The set of all the positions is the only set of `m` positions. -/
private theorem card_ne_of_ne_univ {I : Finset (Fin m)} (h : I ≠ Finset.univ) : (I.card : ℤ) ≠ m :=
  fun hc => h ((Finset.card_eq_iff_eq_univ I).1 (by
    rw [Fintype.card_fin]
    exact_mod_cast hc))

/-- The number of elements of `univ` before `s` is `s`. -/
private theorem card_filter_lt (s : Fin m) :
    ((Finset.univ : Finset (Fin m)).filter fun i => i < s).card = (s : ℕ) := by
  rw [show (Finset.univ.filter fun i => i < s) = Finset.Iio s by ext i; simp, Fin.card_Iio]

variable (hdeg : ∀ a b u, u ∈ (Soergel.rouquierModel ℚ m w).piece a b ↔ ∀ ε,
    (cubeDegree w ε + writhe w ≠ b → θ u ε = 0) ∧
    ∃ q, HasDegree q (a + writhe w + 2 * ((Finset.univ.filter
        fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ)) ∧
      θ u ε = Ideal.Quotient.mk (innerIdeal n w ε) q)

include hdeg

/-- The pieces of the model are the rows of classes: the cube degree `i` is the homological
degree `i + writhe w`, and the degree `d` of a resolution is that of the bigrading. -/
theorem mem_piece_iff_mem_cubeRow {a i : ℤ} {d : (Fin w.length → Bool) → ℤ}
    (hd : ∀ ε, a + writhe w + 2 * ((Finset.univ.filter
        fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ) = d ε)
    (u : (Soergel.rouquierModel ℚ m w).carrier) :
    u ∈ (Soergel.rouquierModel ℚ m w).piece a (i + writhe w) ↔
      θ u ∈ cubeRow n w (fun ε => classPiece n w ε (d ε)) i := by
  rw [hdeg, mem_cubeRow_iff]
  refine forall_congr' fun ε => ?_
  rw [hd ε, mem_classPiece_iff]
  have he : cubeDegree w ε + writhe w ≠ i + writhe w ↔ cubeDegree w ε ≠ i := by simp
  rw [he]
  constructor
  · exact fun h => ⟨fun _ => h.2, h.1⟩
  · intro h
    refine ⟨h.2, ?_⟩
    by_cases hi : cubeDegree w ε = i
    · exact h.1 hi
    · exact ⟨0, HasDegree.zero _, by rw [h.2 hi, map_zero]⟩

variable
  (hl : ∀ s u ε, θ ((Soergel.rouquierModel ℚ m w).xl s u) ε =
    (X (outerMark w s) : MvPolynomial (Mark w) ℚ) • θ u ε)
  (hr : ∀ s u ε, θ ((Soergel.rouquierModel ℚ m w).xr s u) ε =
    (X (lastMark w s) : MvPolynomial (Mark w) ℚ) • θ u ε)

include hl hr

/-- The chain of a family is a Koszul cycle exactly when the family consists of cycles of the
resolutions. -/
theorem topEmbed_mem_hochschildCycles_iff {g i : ℤ} {d : (Fin w.length → Bool) → ℤ}
    (hg : ∀ ε, g + writhe w + 2 * ((Finset.univ.filter
        fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ) = d ε)
    (z : ∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) :
    topEmbed θ z ∈ (Soergel.rouquierModel ℚ m w).hochschildCycles m g (i + writhe w) ↔
      z ∈ cubeRow n w (fun ε => vertexCycles n w ε (d ε)) i := by
  have hch : topEmbed θ z ∈ (Soergel.rouquierModel ℚ m w).koszulChains m g (i + writhe w) ↔
      z ∈ cubeRow n w (fun ε => classPiece n w ε (d ε)) i := by
    rw [(Soergel.rouquierModel ℚ m w).mem_koszulChains]
    constructor
    · intro h
      have h1 := (h Finset.univ).1 (by simp)
      rwa [topEmbed_apply_univ, mem_piece_iff_mem_cubeRow hdeg hg,
        LinearEquiv.apply_symm_apply] at h1
    · intro h I
      refine ⟨fun hI => ?_, fun hI => topEmbed_apply_of_ne z fun e => hI (by simp [e])⟩
      rw [show I = Finset.univ from not_not.1 fun e => card_ne_of_ne_univ e hI,
        topEmbed_apply_univ, mem_piece_iff_mem_cubeRow hdeg hg, LinearEquiv.apply_symm_apply]
      exact h
  have hker : (Soergel.rouquierModel ℚ m w).hochschildDiff (topEmbed θ z) = 0 ↔
      ∀ ε s, arcTheta n w ε s * z ε = 0 := by
    have hval : ∀ (s : Fin m) (ε : Fin w.length → Bool),
        θ ((Soergel.rouquierModel ℚ m w).theta s (θ.symm z)) ε = arcTheta n w ε s * z ε :=
            fun s ε => by
      rw [apply_theta hl hr, LinearEquiv.apply_symm_apply]
      rfl
    have hterm : ∀ J : Finset (Fin m),
        (Soergel.rouquierModel ℚ m w).hochschildDiff (topEmbed θ z) J =
        ∑ s ∈ Jᶜ, Soergel.BimoduleComplex.koszulSign J s •
          (Soergel.rouquierModel ℚ m w).theta s (topEmbed θ z (insert s J)) := fun J => by
      rw [Soergel.BimoduleComplex.hochschildDiff_eq, Soergel.koszulDiff_apply']
    constructor
    · intro h ε s
      have h1 := congrFun h (Finset.univ.erase s)
      rw [hterm, ← Finset.compl_singleton, compl_compl, Finset.sum_singleton,
        Finset.compl_singleton, Finset.insert_erase (Finset.mem_univ s), topEmbed_apply_univ,
        Pi.zero_apply] at h1
      rw [← hval s ε]
      rw [Soergel.BimoduleComplex.koszulSign] at h1
      rcases neg_one_pow_eq_or ℤ
        ((Finset.univ.erase s).filter fun j => j < s).card with e | e <;>
        rw [e] at h1 <;> simp only [one_smul, neg_smul, neg_eq_zero] at h1 <;>
        rw [h1, map_zero] <;> rfl
    · intro h
      funext J
      rw [hterm, Pi.zero_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hJ : insert s J = Finset.univ
      · have h0 : (Soergel.rouquierModel ℚ m w).theta s (θ.symm z) = 0 := by
          apply θ.injective
          funext ε
          rw [hval, h ε s, map_zero]
          rfl
        rw [hJ, topEmbed_apply_univ, h0, smul_zero]
      · rw [topEmbed_apply_of_ne z hJ, map_zero, smul_zero]
  rw [Soergel.BimoduleComplex.hochschildCycles, Submodule.mem_inf, LinearMap.mem_ker, hch, hker,
    mem_cubeRow_iff, mem_cubeRow_iff]
  constructor
  · exact fun h ε => ⟨fun hi => (mem_vertexCycles_iff n w).2 ⟨(h.1 ε).1 hi, h.2 ε⟩, (h.1 ε).2⟩
  · refine fun h => ⟨fun ε => ⟨fun hi => ((mem_vertexCycles_iff n w).1 ((h ε).1 hi)).1, (h ε).2⟩,
      fun ε s => ?_⟩
    by_cases hi : cubeDegree w ε = i
    · exact ((mem_vertexCycles_iff n w).1 ((h ε).1 hi)).2 s
    · rw [(h ε).2 hi, mul_zero]

/-- The exterior products of the Koszul cycles on the sets of all the variables but one are the
chains of the families of boundaries of the resolutions. -/
theorem map_dMinus_hochschildCycles {g i : ℤ} {d : (Fin w.length → Bool) → ℤ}
    (hg : ∀ ε, g + writhe w + 2 * ((Finset.univ.filter
        fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ) = d ε) :
    ((Soergel.rouquierModel ℚ m w).hochschildCycles ((m : ℤ) - 1) (g - 2 * n)
        (i + writhe w)).map ((Soergel.rouquierModel ℚ m w).dMinus n) =
      (cubeRow n w (fun ε => vertexBoundaries n w ε (d ε)) i).map (topEmbed θ) := by
  classical
  have hg' : ∀ ε, g - 2 * n + writhe w + 2 * ((Finset.univ.filter
      fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ) = d ε - 2 * n :=
    fun ε => by rw [← hg ε]; ring
  -- the value of the exterior product at the set of all the positions
  have hwedge : ∀ (y : Finset (Fin m) → (Soergel.rouquierModel ℚ m w).carrier) (ε :
      Fin w.length → Bool),
      θ ((Soergel.rouquierModel ℚ m w).dMinus n y Finset.univ) ε = ∑ s : Fin m,
        arcPi n w ε s * (((-1 : ℤ) ^ (s : ℕ)) • θ (y (Finset.univ.erase s)) ε) := by
    intro y ε
    rw [(Soergel.rouquierModel ℚ m w).dMinus_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_zsmul, Pi.smul_apply, apply_arcOp hl hr, mul_smul_comm,
      Soergel.BimoduleComplex.koszulSign, card_filter_lt]
    rfl
  -- the Koszul differential at the complement of two positions
  have hdiff : ∀ (y : Finset (Fin m) → (Soergel.rouquierModel ℚ m w).carrier) (s t : Fin m), s < t →
      ∀ ε, θ ((Soergel.rouquierModel ℚ m w).hochschildDiff y ((Finset.univ.erase s).erase t)) ε =
        ((-1 : ℤ) ^ (s : ℕ)) • (arcTheta n w ε s * θ (y (Finset.univ.erase t)) ε) -
          ((-1 : ℤ) ^ (t : ℕ)) • (arcTheta n w ε t * θ (y (Finset.univ.erase s)) ε) := by
    intro y s t hst ε
    have hc : ((Finset.univ.erase s).erase t)ᶜ = {s, t} := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton, not_and, not_not]
      tauto
    have ht : t ∈ Finset.univ.erase s := Finset.mem_erase.2 ⟨hst.ne', Finset.mem_univ t⟩
    have hs1 : insert s ((Finset.univ.erase s).erase t) = Finset.univ.erase t := by
      rw [Finset.erase_right_comm, Finset.insert_erase]
      exact Finset.mem_erase.2 ⟨hst.ne, Finset.mem_univ s⟩
    have hs2 : insert t ((Finset.univ.erase s).erase t) = Finset.univ.erase s :=
      Finset.insert_erase ht
    have hn1 : Soergel.BimoduleComplex.koszulSign ((Finset.univ.erase s).erase t) s =
        (-1 : ℤ) ^ (s : ℕ) := by
      rw [Soergel.BimoduleComplex.koszulSign, Finset.filter_erase, Finset.filter_erase,
        Finset.erase_eq_of_notMem (s := Finset.univ.filter fun j => j < s) (by simp),
        Finset.erase_eq_of_notMem (by simp [hst.le]), card_filter_lt]
    have hn2 : Soergel.BimoduleComplex.koszulSign ((Finset.univ.erase s).erase t) t =
        -((-1 : ℤ) ^ (t : ℕ)) := by
      have h2 : (((Finset.univ.erase s).erase t).filter fun j => j < t).card + 1 = (t : ℕ) := by
        rw [Finset.filter_erase, Finset.filter_erase,
          Finset.erase_eq_of_notMem (a := t) (by simp),
          Finset.card_erase_add_one (by simp [hst]), card_filter_lt]
      rw [Soergel.BimoduleComplex.koszulSign, ← h2, pow_succ, mul_neg_one, neg_neg]
    rw [Soergel.BimoduleComplex.hochschildDiff_eq, Soergel.koszulDiff_apply', hc,
      Finset.sum_pair hst.ne, hs1, hs2, hn1, hn2, map_add, Pi.add_apply, map_zsmul,
      map_zsmul, Pi.smul_apply, Pi.smul_apply, apply_theta hl hr, apply_theta hl hr, neg_smul,
      ← sub_eq_add_neg]
    rfl
  have hsq : ∀ (k : ℕ) {ε : Fin w.length → Bool}
      (x : MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε),
      ((-1 : ℤ) ^ k) • ((-1 : ℤ) ^ k) • x = x := fun k ε x => by
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hyc, hy0⟩ := Submodule.mem_inf.1 hy
    have hy1 := ((Soergel.rouquierModel ℚ m w).mem_koszulChains).1 hyc
    refine ⟨θ ((Soergel.rouquierModel ℚ m w).dMinus n y Finset.univ), ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_cubeRow_iff]
      intro ε
      have hp : ∀ s, θ (y (Finset.univ.erase s)) ∈
          cubeRow n w (fun ε => classPiece n w ε (d ε - 2 * n)) i := fun s =>
        (mem_piece_iff_mem_cubeRow hdeg hg' _).1 ((hy1 _).1 (card_erase_univ s))
      refine ⟨fun hi => (mem_vertexBoundaries_iff n w).2
        ⟨fun s => ((-1 : ℤ) ^ (s : ℕ)) • θ (y (Finset.univ.erase s)) ε, fun s =>
          Submodule.smul_of_tower_mem _ _ (((mem_cubeRow_iff n w).1 (hp s) ε).1 hi), ?_,
          (hwedge y ε).symm⟩, fun hi => ?_⟩
      · -- the relations of the family
        suffices h : ∀ s t, s < t →
            arcTheta n w ε s * (((-1 : ℤ) ^ (t : ℕ)) • θ (y (Finset.univ.erase t)) ε) =
            arcTheta n w ε t * (((-1 : ℤ) ^ (s : ℕ)) • θ (y (Finset.univ.erase s)) ε) by
          intro s t
          rcases lt_trichotomy s t with hst | rfl | hst
          · exact h s t hst
          · rfl
          · exact (h t s hst).symm
        intro s t hst
        have h0 := hdiff y s t hst ε
        rw [LinearMap.mem_ker.1 hy0, Pi.zero_apply, map_zero, Pi.zero_apply, eq_comm,
          sub_eq_zero] at h0
        have h1 := congrArg (fun x => (((-1 : ℤ) ^ (s : ℕ)) * ((-1 : ℤ) ^ (t : ℕ))) • x) h0
        simp only [← smul_smul] at h1
        rw [smul_comm ((-1 : ℤ) ^ (t : ℕ)) ((-1 : ℤ) ^ (s : ℕ)), hsq, hsq] at h1
        rw [mul_smul_comm, mul_smul_comm]
        exact h1
      · rw [hwedge]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [((mem_cubeRow_iff n w).1 (hp s) ε).2 hi, smul_zero, mul_zero]
    · funext I
      by_cases hI : I = Finset.univ
      · subst hI
        rw [topEmbed_apply_univ, LinearEquiv.symm_apply_apply]
      · rw [topEmbed_apply_of_ne _ hI, (Soergel.rouquierModel ℚ m w).dMinus_apply]
        refine (Finset.sum_eq_zero fun s hs => ?_).symm
        have hne : ((I.erase s).card : ℤ) ≠ (m : ℤ) - 1 := fun h => card_ne_of_ne_univ hI (by
          have := Finset.card_erase_add_one hs
          omega)
        rw [(hy1 _).2 hne, map_zero, smul_zero]
  · rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_cubeRow_iff] at hx
    have hex : ∀ ε, ∃ z : Fin m → MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε,
        (∀ s, (cubeDegree w ε = i → z s ∈ classPiece n w ε (d ε - 2 * n)) ∧
          (cubeDegree w ε ≠ i → z s = 0)) ∧
        (∀ s t, arcTheta n w ε s * z t = arcTheta n w ε t * z s) ∧
        ∑ s, arcPi n w ε s * z s = x ε := by
      intro ε
      by_cases hi : cubeDegree w ε = i
      · obtain ⟨z, hz, hrel, hsum⟩ := (mem_vertexBoundaries_iff n w).1 ((hx ε).1 hi)
        exact ⟨z, fun s => ⟨fun _ => hz s, fun h => absurd hi h⟩, hrel, hsum⟩
      · exact ⟨0, fun s => ⟨fun h => absurd h hi, fun _ => rfl⟩, fun _ _ => by simp,
          by simp [(hx ε).2 hi]⟩
    choose z hz hrel hsum using hex
    let y : Finset (Fin m) → (Soergel.rouquierModel ℚ m w).carrier := fun J => ∑ s : Fin m,
      if J = Finset.univ.erase s then θ.symm (fun ε => ((-1 : ℤ) ^ (s : ℕ)) • z ε s) else 0
    have hinj : ∀ {s t : Fin m},
        (Finset.univ.erase t : Finset (Fin m)) = Finset.univ.erase s → t = s := by
      intro s t h
      by_contra hne
      have := Finset.mem_erase.2 ⟨hne, Finset.mem_univ t⟩
      rw [← h] at this
      exact Finset.notMem_erase t _ this
    have hye : ∀ t, y (Finset.univ.erase t) =
        θ.symm (fun ε => ((-1 : ℤ) ^ (t : ℕ)) • z ε t) := fun t => by
      change ∑ s : Fin m, _ = _
      rw [Finset.sum_eq_single t (fun s _ hs => if_neg fun h => hs (hinj h).symm)
        (fun h => absurd (Finset.mem_univ t) h), if_pos rfl]
    have hy0 : ∀ J : Finset (Fin m), (J.card : ℤ) ≠ (m : ℤ) - 1 → y J = 0 := fun J hJ =>
      Finset.sum_eq_zero fun s _ => if_neg fun (h : J = _) => hJ (h ▸ card_erase_univ s)
    refine ⟨y, Submodule.mem_inf.2 ⟨(Soergel.rouquierModel ℚ m w).mem_koszulChains.2 fun J =>
        ⟨fun hJ => ?_, hy0 J⟩, ?_⟩, ?_⟩
    · obtain ⟨t, rfl⟩ := exists_eq_erase_univ hJ
      rw [hye, mem_piece_iff_mem_cubeRow hdeg hg', LinearEquiv.apply_symm_apply,
        mem_cubeRow_iff]
      exact fun ε => ⟨fun hi => Submodule.smul_of_tower_mem _ _ ((hz ε t).1 hi),
        fun hi => by rw [(hz ε t).2 hi, smul_zero]⟩
    · rw [LinearMap.mem_ker]
      funext J
      rw [Pi.zero_apply]
      by_cases hJ : (J.card : ℤ) = (m : ℤ) - 2
      · have h2 : Jᶜ.card = 2 := by
          rw [Finset.card_compl, Fintype.card_fin]
          omega
        obtain ⟨s, t, hst, hc⟩ := Finset.card_eq_two.1 h2
        have key : ∀ s t : Fin m, s < t →
            (Soergel.rouquierModel ℚ m w).hochschildDiff y ((Finset.univ.erase s).erase t) = 0 :=
                fun s t hlt => by
          apply θ.injective
          funext ε
          rw [hdiff y s t hlt, hye, hye, LinearEquiv.apply_symm_apply,
            LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply, mul_smul_comm, mul_smul_comm,
            hrel ε s t, smul_comm, sub_self]
        have hJe : J = (Finset.univ.erase s).erase t := by
          rw [← compl_compl J, hc]
          ext x
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
            Finset.mem_univ, and_true, not_or]
          tauto
        rcases lt_or_gt_of_ne hst with hlt | hlt
        · rw [hJe]
          exact key s t hlt
        · rw [hJe, Finset.erase_right_comm]
          exact key t s hlt
      · rw [Soergel.BimoduleComplex.hochschildDiff_eq, Soergel.koszulDiff_apply']
        refine Finset.sum_eq_zero fun s hs => ?_
        rw [hy0 _ (by
          rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hs)]
          push_cast
          omega), map_zero, smul_zero]
    · funext I
      by_cases hI : I = Finset.univ
      · subst hI
        rw [topEmbed_apply_univ]
        apply θ.injective
        funext ε
        rw [LinearEquiv.apply_symm_apply, hwedge, ← hsum ε]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hye, LinearEquiv.apply_symm_apply, hsq]
      · rw [topEmbed_apply_of_ne _ hI, (Soergel.rouquierModel ℚ m w).dMinus_apply]
        refine Finset.sum_eq_zero fun s hs => ?_
        have hne : ((I.erase s).card : ℤ) ≠ (m : ℤ) - 1 := fun h => card_ne_of_ne_univ hI (by
          have := Finset.card_erase_add_one hs
          omega)
        rw [hy0 _ hne, map_zero, smul_zero]

omit hdeg hl hr

/-- The signed differential of the model at the set of all the positions is the differential of
the row, up to the sign of `m`. -/
theorem vertSigned_topEmbed
    (hd : ∀ u ε, θ ((Soergel.rouquierModel ℚ m w).d u) ε = ∑ j : Fin w.length,
      if ε j = !(w.get j).2 then
        ((-1 : MvPolynomial (Mark w) ℚ) ^
            (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card) •
          edgeMap n w ε j (θ u (Function.update ε j (w.get j).2))
      else 0)
    (z : ∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) :
    (Soergel.rouquierModel ℚ m w).vertSigned (topEmbed θ z) =
      topEmbed θ (((-1 : ℤ) ^ m) • cubeRowDiff n w z) := by
  funext I
  rw [Soergel.BimoduleComplex.vertSigned_apply]
  by_cases hI : I = Finset.univ
  · subst hI
    rw [topEmbed_apply_univ, topEmbed_apply_univ, Finset.card_univ, Fintype.card_fin, map_zsmul]
    congr 1
    apply θ.injective
    funext ε
    rw [hd, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, cubeRowDiff_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [neg_one_pow_smul_eq]
    · rfl
  · rw [topEmbed_apply_of_ne _ hI, topEmbed_apply_of_ne _ hI, map_zero, smul_zero]

end Model

/-! ### The homology of the closure -/

set_option maxSynthPendingDepth 3 in
/-- **The `sl(n)` homology of a closed braid is the homology of one row of its cube of
quotients.** -/
theorem nonempty_linkHomology_linearEquiv_cubeRow (i j : ℤ) :
    Nonempty (linkHomology n (Braid.closureDiagram w) (Braid.closureOrientation w) i j ≃ₗ[ℚ]
      rowHomology n w i j) := by
  obtain ⟨θ, hl, hr, hd, hdeg⟩ := exists_linearEquiv_rouquierModel n w
  obtain ⟨e₁⟩ := nonempty_linkHomology_linearEquiv_krHomology n w i j
  obtain ⟨e₂⟩ := nonempty_krHomology_linearEquiv_totalHomology n w i j
  have hg : ∀ ε, j - n * writhe w + ((n : ℤ) - 1) * m + writhe w + 2 * ((Finset.univ.filter
      fun l : Fin w.length => ε l = true ∧ (w.get l).2 = false).card : ℤ) =
      vertexDegree n w j ε := fun ε => by
    unfold vertexDegree
    ring
  obtain ⟨e₃⟩ := (Soergel.isConcentrated_rouquierModel n w).nonempty_top_equiv_totalHomology
    (Soergel.isBalanced_rouquierModel ℚ m w n) (s := j - n * writhe w)
    (g := j - n * writhe w + ((n : ℤ) - 1) * m) rfl (i + writhe w)
  set g := j - n * writhe w + ((n : ℤ) - 1) * m
  set C := fun i' : ℤ => cubeRow n w (fun ε => vertexCycles n w ε (vertexDegree n w j ε)) i'
  set B := fun i' : ℤ => cubeRow n w (fun ε => vertexBoundaries n w ε (vertexDegree n w j ε)) i'
  have hC : ∀ i' z, topEmbed θ z ∈ (Soergel.rouquierModel ℚ m w).hochschildCycles m g (i' + writhe
      w) ↔ z ∈ C i' :=
    fun i' z => topEmbed_mem_hochschildCycles_iff hdeg hl hr hg z
  have hB : ∀ i', ((Soergel.rouquierModel ℚ m w).hochschildCycles ((m :
      ℤ) - 1) (g - 2 * n) (i' + writhe w)).map
      ((Soergel.rouquierModel ℚ m w).dMinus n) = (B i').map (topEmbed θ) :=
    fun i' => map_dMinus_hochschildCycles hdeg hl hr hg
  have hinj : Function.Injective (topEmbed θ) := fun a b h => by
    have h1 := congrFun h Finset.univ
    rw [topEmbed_apply_univ, topEmbed_apply_univ] at h1
    exact θ.symm.injective h1
  have hv := vertSigned_topEmbed hd
  have hunit : ∀ (S : Submodule ℚ (∀ ε : Fin w.length → Bool,
      MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε)) x, ((-1 : ℤ) ^ m) • x ∈ S ↔ x ∈ S := by
    intro S x
    rcases neg_one_pow_eq_or ℤ m with e | e <;> simp [e]
  -- the chains on the set of all the positions are those of the families
  have htop : ∀ {c b : ℤ} {y : Finset (Fin m) → (Soergel.rouquierModel ℚ m w).carrier},
      y ∈ (Soergel.rouquierModel ℚ m w).hochschildCycles m c b →
      topEmbed θ (θ (y Finset.univ)) = y := fun {c b y} hy => funext fun I => by
    by_cases hI : I = Finset.univ
    · rw [hI, topEmbed_apply_univ, LinearEquiv.symm_apply_apply]
    · rw [topEmbed_apply_of_ne _ hI, Soergel.BimoduleComplex.eq_zero_of_mem_koszulChains
        (Submodule.mem_inf.1 hy).1 I (card_ne_of_ne_univ hI)]
  have hbd : ∀ z, topEmbed θ z ∈ (Soergel.rouquierModel ℚ m w).topBoundaries n g (i + writhe w) ↔
      z ∈ rowBoundaries n w i j := by
    intro z
    rw [Soergel.BimoduleComplex.topBoundaries, hB, show i + writhe w - 1 = i - 1 + writhe w by ring]
    constructor
    · intro h
      obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨e, he, rfl⟩, hsum⟩ := Submodule.mem_sup.1 h
      refine Submodule.mem_sup.2 ⟨x, hx, ((-1 : ℤ) ^ m) • cubeRowDiff n w (θ (e Finset.univ)),
        Submodule.smul_of_tower_mem _ _ (Submodule.mem_map_of_mem
          ((hC _ _).1 (by rw [htop he]; exact he))), hinj ?_⟩
      rw [map_add, ← hv, htop he, hsum]
    · intro h
      obtain ⟨x, hx, _, ⟨c, hc, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
      rw [map_add]
      refine Submodule.add_mem_sup (Submodule.mem_map_of_mem hx)
        ⟨((-1 : ℤ) ^ m) • topEmbed θ c, Submodule.smul_of_tower_mem _ _ ((hC _ _).2 hc), ?_⟩
      rw [map_zsmul, hv, map_zsmul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have hcy : ∀ z, topEmbed θ z ∈ (Soergel.rouquierModel ℚ m w).topCycles n g (i + writhe w) ↔
      z ∈ rowCycles n w i j := by
    intro z
    rw [Soergel.BimoduleComplex.topCycles, Submodule.mem_inf, Submodule.mem_comap, hC,
      show i + writhe w + 1 = i + 1 + writhe w by ring, hB, hv,
      rowCycles, Submodule.mem_inf, Submodule.mem_comap]
    refine and_congr_right fun _ => ?_
    exact (hinj.mem_set_image).trans (hunit _ _)
  obtain ⟨e₄⟩ := Submodule.nonempty_quotient_equiv_of_map (rowCycles n w i j)
    (rowBoundaries n w i j) ((Soergel.rouquierModel ℚ m w).topCycles n g (i + writhe w))
    ((Soergel.rouquierModel ℚ m w).topBoundaries n g (i + writhe w)) (topEmbed θ) (fun z hz =>
        (hcy z).2 hz)
    (fun z _ hz => (hbd z).2 hz) (fun z _ hz => (hbd z).1 hz)
    (fun y hy => ⟨θ (y Finset.univ), (hcy _).1 (by rwa [htop (Submodule.mem_inf.1 hy).1]),
      by rw [htop (Submodule.mem_inf.1 hy).1, sub_self]; exact zero_mem _⟩)
  exact ⟨e₁.trans (e₂.trans (e₃.symm.trans e₄.symm))⟩

end Rasmussen

end KhovanovRozansky
