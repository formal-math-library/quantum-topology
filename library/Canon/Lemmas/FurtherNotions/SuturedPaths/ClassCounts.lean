/-
The signed disks of one class do not depend on the path, up to the signs of its ends.
-/
import Canon.Lemmas.FurtherNotions.SuturedPaths.Continuation

/-!
# The signed count of one class

Let a regular family join two paths that are regular for the hat complex.  It gives each generator
the sign of the constant solution.  For a class of index one that avoids the basepoints and cannot
break at another generator the signed numbers of its disks for the two paths differ by the signs of
its two ends (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, p.52).

## Main results

* `FurtherNotions.SuturedPaths.RegularJoining.exists_member`: the solution from a generator to itself.
* `FurtherNotions.SuturedPaths.exists_units_of_isHatRegular`: the counts of one class.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Continuation
open HeegaardFloer.WhitneyPath
open FarFloer FarFloer.Based FarFloer.Signs

noncomputable section

namespace FurtherNotions.SuturedPaths

variable {D : BasedDiagram} {A : Based.AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}

/-- The signed number of the disks of a path in one class. -/
abbrev discCount (o : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    {x y : D.Generator} (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) : ℤ :=
  ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) x.1 y.1 φ, o.diskSign (x := x) (y := y) J φ O

/-- The solution of index zero from a generator to itself is in the constant class. -/
theorem RegularJoining.exists_member (H : RegularJoining A p J₀ J₁ K) (x : D.Generator) :
    ∃ t : HatMember K x x, (∀ t', t' = t) ∧
      t.1.1 = (classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _) := by
  let c : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) := ContinuousMap.const _ x.1
  have hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1 c :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩
  let ι : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1 :=
    Quot.mk _ ⟨c, hW⟩
  have hι : (classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _) = ι :=
    (Equiv.symm_apply_eq _).2 rfl
  have h0 : Avoids 0 ι :=
    ⟨(isWFree_iff fun i => D.w_notMem i).2 fun i => hasClassMultiplicity_refl
        SymmetricProductSpace.mk_eq_mk_iff (notMem_of_mem_offCurves (D.w_notMem i)).1 x.2 rfl,
      hι ▸ MaslovSplice.maslovIndex_refl D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2⟩
  have hev : ∀ z ∈ ball (0 : ℂ) 1, diskExtension c z = x.1 := fun z hz => by
    simp [c, diskExtension, dif_pos (ball_subset_closedBall hz)]
  have hc : c ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1 ι := by
    refine ⟨H.joins.isAlmostComplexFamily, hW, rfl, contMDiffOn_const.congr hev, fun z hz => ?_⟩
    rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hev).mfderiv_eq, mfderiv_const]
    exact (map_zero (K (stripTime z) (stripCoordinate z) (diskExtension c z))).symm
  obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.1 (H.natCard_hatMember_self x)
  exact ⟨⟨⟨ι, h0⟩, c, hc⟩, fun _ => Subsingleton.elim _ _, hι.symm⟩

/-- **The signed count of one class**: for two regular paths there are signs of the generators such
that the counts of each class of index one that avoids the basepoints, and that no disk of either
path can be a part of at another generator, differ by the signs of the two ends. -/
theorem RegularJoining.exists_units (H : RegularJoining A p J₀ J₁ K) (h𝒥 : ∀ J, A.IsPath J → J ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D)) :
    ∃ m : D.Generator → ℤˣ, ∀ (x v : D.Generator)
      (χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) v), Avoids 1 χ →
      (∀ y, Nonempty (HatOrbit J₀ x y) → y = v) → (∀ y, Nonempty (HatOrbit J₁ y v) → y = x) →
        discCount o J₀ χ * m v = m x * discCount o J₁ χ := by
  choose t ht ht' using H.exists_member
  have hu : ∀ x, ∃ m : ℤˣ, memberSign (a := x) (b := x) o K (t x).1.1 (t x).2.1 = m := fun x => by
    rcases H.memberSign_eq_one_or h𝒥 o (t x) with h | h
    exacts [⟨1, h⟩, ⟨-1, h⟩]
  choose m hm using hu
  refine ⟨m, fun x v χ hχ h₀ h₁ => ?_⟩
  have hr : ∀ {a b : D.Generator} (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (a : SymmetricProductSpace D.Surface D.d) b),
      juxtapose φ (t b).1.1 = φ ∧ juxtapose (t a).1.1 φ = φ := fun {a b} φ => by
    rw [ht', ht']
    exact juxtapose_refl a.2 b.2 φ
  let M := fun J => unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) x.1 v.1 χ
  have hL : discCount o J₀ χ * m v = ∑ᶠ O : M J₀, o.diskSign (x := x) (y := v) J₀ χ O * m v :=
    (congrArg (· * _) (finsum_set_coe_eq_finsum_mem (M J₀)).symm).trans (finsum_mul _ _)
  have hR : m x * discCount o J₁ χ = ∑ᶠ O : M J₁, m x * o.diskSign (x := x) (y := v) J₁ χ O :=
    (congrArg (_ * ·) (finsum_set_coe_eq_finsum_mem (M J₁)).symm).trans (mul_finsum _ _)
  rw [hL, hR]
  refine Eq.trans ?_ ((H.finsum_pairs_eq h𝒥 o x v χ).trans (Eq.symm ?_))
  · refine finsum_eq_of_bijective (fun O => ⟨⟨v, ⟨⟨χ, hχ⟩, O⟩, t v⟩, (hr χ).1⟩)
      ⟨fun O O' h => Subtype.ext (congrArg (fun s => s.1.2.1.2.1) h), ?_⟩ fun O => by rw [← hm]
    rintro ⟨⟨y, ⟨⟨φ, hφ⟩, O⟩, s⟩, h⟩
    obtain rfl := h₀ y ⟨⟨⟨φ, hφ⟩, O⟩⟩
    obtain rfl := ht y s
    obtain rfl := (hr φ).1.symm.trans h
    exact ⟨O, rfl⟩
  · refine finsum_eq_of_bijective (fun O => ⟨⟨x, t x, ⟨⟨χ, hχ⟩, O⟩⟩, (hr χ).2⟩)
      ⟨fun O O' h => Subtype.ext (congrArg (fun s => s.1.2.2.2.1) h), ?_⟩ fun O => by rw [← hm]
    rintro ⟨⟨y, s, ⟨⟨φ, hφ⟩, O⟩⟩, h⟩
    obtain rfl := h₁ y ⟨⟨⟨φ, hφ⟩, O⟩⟩
    obtain rfl := ht y s
    obtain rfl := (hr φ).2.symm.trans h
    exact ⟨O, rfl⟩

/-- **The signed counts of one class for any two regular paths** of an admissible diagram differ by
the signs of its two ends. -/
theorem exists_units_of_isHatRegular (hD : D.IsAdmissible) (hp : 2 < p) (hp' : p ≠ ⊤)
    (h𝒥 : ∀ J, A.IsPath J → J ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D))
    (hJ₀ : A.IsPath J₀) (hJ₁ : A.IsPath J₁) (hr₀ : D.IsHatRegular p J₀)
    (hr₁ : D.IsHatRegular p J₁) :
    ∃ m : D.Generator → ℤˣ, ∀ (x v : D.Generator)
      (χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) v), Avoids 1 χ →
      (∀ y, Nonempty (HatOrbit J₀ x y) → y = v) → (∀ y, Nonempty (HatOrbit J₁ y v) → y = x) →
        discCount o J₀ χ * m v = m x * discCount o J₁ χ := by
  obtain ⟨K, h, hK, hreg⟩ := Based.Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  exact RegularJoining.exists_units ⟨hD, hp, hp', h, hK, hr₀, hr₁,
    fun x y φ _ u hu => hreg x y φ u hu⟩ h𝒥 o

end FurtherNotions.SuturedPaths
