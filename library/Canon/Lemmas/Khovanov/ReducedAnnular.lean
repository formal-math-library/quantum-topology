/-
Reduced Khovanov homology inside the annular homology of a marked arc.
-/
import Canon.Lemmas.Homology.HomogeneousClasses
import Canon.Lemmas.Khovanov.Basepoint.Equiv
import Canon.Lemmas.Khovanov.ReducedSlide
import Canon.Lemmas.Khovanov.WeightedMoveEquiv

/-!
# Reduced homology as a part of an annular homology

Give the marked arc the weight one and the others zero.  Then the annular degree of a generator is
the sign of the label of the marked circle, so the part of Khovanov's differential that keeps it
is, on the generators of annular degree one, the differential of the reduced complex.  Equivalences
of weighted cubes therefore give isomorphisms of reduced Khovanov homology.

## Main results

* `KhovanovB.nonempty_classesIn_equiv_reducedBracketHomology`: the reduced homology is the part
  of annular degree one.
* `KhovanovB.nonempty_reducedBracketHomology_equiv_of_planarEquiv`: from equivalences of
  weighted cubes.
-/

namespace KhovanovB

open Diagram Cancellation WeightedCube CircleWeight
open ReidemeisterII (Gen)

universe u

variable {R : Type u} [CommRing R] {D : PD}

/-- A marked arc bounds the weights of the circles by one. -/
theorem abs_circleWeight_single_le (p : D.Edge) (s : D.State) (C : D.Circle s) :
    |circleWeight (D.circleOf s) (Pi.single p 1) C| ≤ 1 := by
  show |markWeight D p s C| ≤ 1
  rw [markWeight_eq]
  split_ifs <;> simp

/-- The annular degree of a marked arc is the sign of the label of its circle. -/
theorem annularDeg_single (p : D.Edge) (x : Gen D.Circle) :
    annularDeg D.circleOf (Pi.single p 1) x = labelSign (x.2 (D.circleOf x.1 p)) := by
  show ∑ C, |markWeight D p x.1 C| * labelSign (x.2 C) = _
  rw [Finset.sum_eq_single (D.circleOf x.1 p) (fun C _ hC => by
    rw [markWeight_eq, if_neg (Ne.symm hC), abs_zero, zero_mul])
    fun h => absurd (Finset.mem_univ _) h, markWeight_eq, if_pos rfl, abs_one, one_mul]

/-- The sign of a label is one exactly for the label `1`. -/
theorem labelSign_eq_one_iff (b : Bool) : labelSign b = 1 ↔ b = false := by
  cases b <;> simp [labelSign]

/-- An entry of the annular part of a marked arc from a generator with the marked circle labelled
`1`. -/
theorem annularPart_single_apply (p : D.Edge) (x : ReducedState D p) (g : Gen D.Circle) :
    annularPart R D.circleOf (Pi.single p 1) (planarLeeCube D) 0
        (EnhancedState.equivSigma D x.1) g =
      if g.2 (D.circleOf g.1 p) = false then
        (differentialCoeff D ((EnhancedState.equivSigma D).symm g) x.1 : R) else 0 := by
  rw [← part_khovanov_eq R (isLeeCube_planar D _ (abs_circleWeight_single_le p)),
    HomogeneousPart.part_apply, annularDeg_single, annularDeg_single, add_zero,
    show (EnhancedState.equivSigma D x.1).2 (D.circleOf (EnhancedState.equivSigma D x.1).1 p) =
      false from x.2]
  refine if_congr (labelSign_eq_one_iff _) ?_ rfl
  rw [Matrix.of_apply]
  unfold differentialCoeff
  rw [incidence_eq_planarCube D.isPlanar, Equiv.apply_symm_apply]
  rfl

/-- The annular part of a marked arc restricts to the differential of the reduced complex. -/
theorem annularPart_extendReduced (p : D.Edge) (z : ReducedState D p → R) :
    (annularPart R D.circleOf (Pi.single p 1) (planarLeeCube D) 0).vecMulLinear
        (extendReduced p z) = extendReduced p (reducedDifferential R D p z) := by
  funext g
  simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
  rw [← (EnhancedState.equivSigma D).sum_comp,
    ← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.map ⟨fun x : ReducedState D p => x.1, Subtype.val_injective⟩)) fun x _ hx => ?_,
    Finset.sum_map]
  swap
  · have hl : ¬ x.label (D.circleOf x.state p) = false := fun hl =>
      hx (Finset.mem_map.2 ⟨⟨x, hl⟩, Finset.mem_univ _, rfl⟩)
    simp [extendReduced, EnhancedState.equivSigma, hl]
  have hz : ∀ x : ReducedState D p, extendReduced p z (EnhancedState.equivSigma D x.1) = z x :=
    fun x => dif_pos x.2
  refine (Finset.sum_congr rfl fun (x : ReducedState D p) _ =>
    congrArg₂ (· * ·) (hz x) (annularPart_single_apply p x g)).trans ?_
  by_cases hg : g.2 (D.circleOf g.1 p) = false
  · simp only [hg, if_true, extendReduced, LinearMap.coe_mk, AddHom.coe_mk, dif_pos]
    simp only [reducedDifferential, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      reducedIncidence]
    rfl
  · simp [extendReduced, hg]

/-- A reduced chain of height `i` and degree `j` lies in one degree of the three gradings. -/
theorem supportedIn_extendReduced {p : D.Edge} {i j a b : ℤ} {z : ReducedState D p → R}
    (hz : z ∈ reducedPiece R D p i j) :
    SupportedIn (triDeg D.circleOf (Pi.single p 1) a b) (i + a, j + 1 + b, 1)
      (extendReduced p z) := by
  intro g hg
  simp only [extendReduced, LinearMap.coe_mk, AddHom.coe_mk] at hg
  split_ifs at hg with h
  · obtain ⟨h1, h2⟩ := hz _ hg
    rw [height_eq_cube, Equiv.apply_symm_apply] at h1
    rw [qDegree_eq_cube, Equiv.apply_symm_apply] at h2
    simp only [triDeg, annularDeg_single, h, Prod.ext_iff]
    exact ⟨by omega, by omega, rfl⟩
  · exact absurd rfl hg

/-- A chain of one degree with annular degree one is a reduced chain. -/
theorem exists_eq_extendReduced {p : D.Edge} {i j a b : ℤ} {v : Gen D.Circle → R}
    (hv : SupportedIn (triDeg D.circleOf (Pi.single p 1) a b) (i + a, j + 1 + b, 1) v) :
    ∃ z ∈ reducedPiece R D p i j, extendReduced p z = v := by
  refine ⟨fun x => v (EnhancedState.equivSigma D x.1), fun x hx => ?_, funext fun g => ?_⟩
  · have h := hv _ hx
    simp only [triDeg, Prod.ext_iff] at h
    rw [height_eq_cube, qDegree_eq_cube]
    omega
  · simp only [extendReduced, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · rw [Equiv.apply_symm_apply]
    · by_contra hne
      have h' := hv g (Ne.symm hne)
      simp only [triDeg, annularDeg_single, Prod.ext_iff] at h'
      exact h ((labelSign_eq_one_iff _).1 h'.2.2)

variable (R) in
/-- The annular part of a marked arc raises the height by one and keeps the other degrees. -/
theorem annularPart_single_supportedIn (p : D.Edge) (a b : ℤ) (γ : ℤ × ℤ × ℤ)
    (v : Gen D.Circle → R)
    (hv : SupportedIn (triDeg D.circleOf (Pi.single p 1) a b) γ v) :
    SupportedIn (triDeg D.circleOf (Pi.single p 1) a b) (γ.1 + 1, γ.2)
      ((annularPart R D.circleOf (Pi.single p 1) (planarLeeCube D) 0).vecMulLinear v) := by
  intro g hg
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  have hγ := hv x (left_ne_zero_of_mul hx)
  have hne : annularPart R D.circleOf (Pi.single p 1) (planarLeeCube D) 0 x g ≠ 0 :=
    right_ne_zero_of_mul hx
  rw [← part_khovanov_eq R (isLeeCube_planar D _ (abs_circleWeight_single_le p)),
    HomogeneousPart.part_apply, add_zero] at hne
  split_ifs at hne with h
  · rw [Matrix.of_apply] at hne
    obtain ⟨h1, h2, -⟩ := degree_of_khovanov_ne_zero
      (isLeeCube_planar D _ (abs_circleWeight_single_le p))
      (x := x) (y := g) fun h0 => hne (by rw [h0, Int.cast_zero])
    rw [← hγ]
    simp only [triDeg, h1, h2, h]
    exact Prod.ext (by ring) rfl
  · exact absurd rfl hne

variable (R) in
/-- **Reduced homology as the part of annular degree one.** -/
theorem nonempty_classesIn_equiv_reducedBracketHomology (p : D.Edge) (a b i j : ℤ) :
    Nonempty (classesIn (annularPart R D.circleOf (Pi.single p 1) (planarLeeCube D) 0).vecMulLinear
        (triDeg D.circleOf (Pi.single p 1) a b) (i + a, j + 1 + b, 1) ≃ₗ[R]
      reducedBracketHomology R D p i j) := by
  let d := (annularPart R D.circleOf (Pi.single p 1) (planarLeeCube D) 0).vecMulLinear
  let deg := triDeg D.circleOf (Pi.single p 1) a b
  let C := LinearMap.ker (reducedDifferential R D p) ⊓ reducedPiece R D p i j
  let ψ : C →ₗ[R] LinearMap.ker d :=
    LinearMap.codRestrict _ ((extendReduced p).comp C.subtype) fun z => by
      rw [LinearMap.mem_ker]
      show d (extendReduced p z.1) = 0
      rw [annularPart_extendReduced, LinearMap.mem_ker.1 z.2.1, map_zero]
  let Ψ : C →ₗ[R] classesIn d deg (i + a, j + 1 + b, 1) :=
    LinearMap.codRestrict _ ((Submodule.mkQ _).comp ψ) fun z =>
      mem_classesIn_iff.2 ⟨ψ z, supportedIn_extendReduced z.2.2, rfl⟩
  have hinj : ∀ {w : ReducedState D p → R}, extendReduced p w = 0 → w = 0 := fun {w} hw =>
    funext fun x => (dif_pos x.2).symm.trans (congrFun hw (EnhancedState.equivSigma D x.1))
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨c, hc⟩
    obtain ⟨⟨v, hv⟩, hs, rfl⟩ := mem_classesIn_iff.1 hc
    obtain ⟨z, hz, rfl⟩ := exists_eq_extendReduced hs
    have hker : reducedDifferential R D p z = 0 :=
      hinj (by rw [← annularPart_extendReduced]; exact hv)
    exact ⟨⟨z, hker, hz⟩, rfl⟩
  refine ⟨(Ψ.quotKerEquivOfSurjective hsurj).symm.trans (Submodule.quotEquivOfEq _ _ ?_)⟩
  ext ⟨z, hz⟩
  rw [LinearMap.mem_ker]
  refine Iff.trans Subtype.ext_iff ?_
  refine Iff.trans (Submodule.Quotient.mk_eq_zero _) ?_
  show extendReduced p z ∈ LinearMap.range d ↔
    z ∈ (reducedPiece R D p (i - 1) j).map (reducedDifferential R D p)
  have hσ : Function.Injective fun γ : ℤ × ℤ × ℤ => (γ.1 + 1, γ.2) := fun γ γ' h => by
    simp only [Prod.ext_iff] at h
    exact Prod.ext (by omega) (Prod.ext h.2.1 h.2.2)
  constructor
  · rintro ⟨u, hu⟩
    have h := restrictTo_comp_of_mapsTo (σ := fun γ => (γ.1 + 1, γ.2)) hσ
      (annularPart_single_supportedIn R p a b) (i - 1 + a, j + 1 + b, 1) u
    rw [hu, show (i - 1 + a + 1, (j + 1 + b, (1 : ℤ))) = (i + a, j + 1 + b, 1) from
      Prod.ext (by ring) rfl, restrictTo_of_supportedIn (supportedIn_extendReduced hz.2),
      if_pos rfl] at h
    obtain ⟨w, hw, hwu⟩ := exists_eq_extendReduced
      (supportedIn_restrictTo (R := R) deg (i - 1 + a, j + 1 + b, 1) u)
    rw [← hwu, annularPart_extendReduced] at h
    refine ⟨w, hw, ?_⟩
    have h0 := hinj (w := reducedDifferential R D p w - z) (by rw [map_sub, ← h, sub_self])
    exact sub_eq_zero.1 h0
  · rintro ⟨w, -, rfl⟩
    exact ⟨extendReduced p w, annularPart_extendReduced p w⟩

/-- **Equivalent weighted cubes have isomorphic reduced homologies**, with the bidegrees shifted by
the shifts of the gradings. -/
theorem nonempty_reducedBracketHomology_equiv_of_planarEquiv {D' : PD} {p : D.Edge} {p' : D'.Edge}
    {a b a' b' : ℤ}
    (h : PlanarEquiv R D' (Pi.single p' 1) a' b' D (Pi.single p 1) a b)
    {i j i' j' : ℤ} (hi : i' + a' = i + a) (hj : j' + b' = j + b) :
    Nonempty (reducedBracketHomology R D' p' i' j' ≃ₗ[R] reducedBracketHomology R D p i j) := by
  obtain ⟨Φ, hΦ, -⟩ := HomologyEquivOver.exists_linearEquiv_classesIn h
  obtain ⟨e'⟩ := nonempty_classesIn_equiv_reducedBracketHomology R p' a' b' i' j'
  obtain ⟨e⟩ := nonempty_classesIn_equiv_reducedBracketHomology R p a b i j
  have hγ : (i' + a', j' + 1 + b', (1 : ℤ)) = (i + a, j + 1 + b, 1) :=
    Prod.ext hi (Prod.ext (by show j' + 1 + b' = j + 1 + b; omega) rfl)
  exact ⟨(e'.symm.trans (Φ.ofSubmodules _ _ (by rw [← hγ]; exact hΦ _))).trans e⟩

end KhovanovB
