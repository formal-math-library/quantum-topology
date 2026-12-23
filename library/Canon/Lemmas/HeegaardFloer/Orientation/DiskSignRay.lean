/-
The sign of a rigid disk compares the orientation of its determinant line with the direction of
translation.
-/
import Canon.Lemmas.HeegaardFloer.Orientation.LineSections
import Canon.Lemmas.Supplements.DeterminantLine.ComplexFraming
import Canon.Lemmas.Supplements.DeterminantLine.SolutionBases

/-!
# Signs of disks and determinant lines

At a rigid disk the linearised operator is onto, and its kernel is the line of the velocity of
translation.  So this velocity is a generator of the determinant line.  The sign of the disk says
whether it has the orientation that the coherent system gives to the line.

## Main result

* `HeegaardFloer.LineSection.IsOf.hasDiskSign_iff`: the sign of a rigid disk, by the orientation of
  its determinant line and the direction of translation.
-/

open scoped Manifold ContDiff
open Set Module SingularInstanton FloerAnalysis.Orientation Supplements.DeterminantLine
open FurtherNotions.OrientationTransport (gen)
open FiniteDimensional (basisSingleton basisSingleton_apply)

noncomputable section

namespace HeegaardFloer

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- If an operator has a framing with one equation and no unknown, and the equation is positive on
an element `v` of the kernel, then the operator is onto, `v` is a basis of the kernel, and the
framing induces the orientation of this basis. -/
theorem exists_basis_isInducedBy {r : StripRep d X} {b : StripBorder d} (hm : b.m = 0)
    (hn : b.n = 1)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    {v : sectionSubmodule d} (h0 : r.operator J v = 0) (hpos : ∀ i, 0 < b.Q v i) :
    ∃ (k : Basis (Fin 1) ℝ (kernel (isLinearMap_operator r J)))
      (c : Basis (Fin 0) ℝ
        (targetSubmodule d ⧸ image (isLinearMap_operator r J) (targetSubmodule d))),
      (k 0 : sectionSubmodule d) = v ∧
        IsInducedBy b (rayOfNeZero ℝ (gen k c) (gen_ne_zero k c)) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain rfl : m = 0 := hm
  obtain rfl : n = 1 := hn
  replace hpos : 0 < Q v 0 := hpos 0
  have hD := isLinearMap_operator r J
  have hs : Subsingleton (targetSubmodule d ⧸ image hD (targetSubmodule d)) := by
    refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun t _ => ?_)
    obtain ⟨⟨u, q⟩, ⟨hu, hx⟩, -⟩ := hb.2.2.2.2 t t.2 0
    exact ⟨⟨u, hu⟩, by simpa [Border.extend] using congrArg Prod.fst hx⟩
  obtain ⟨E, hE⟩ := exists_equiv_extendedKernel (hD := hD) (U0 := sectionSubmodule d)
    (T0 := targetSubmodule d) hb
  let v' : kernel hD := ⟨v, h0⟩
  have hv : v' ≠ 0 := fun h => hpos.ne' (by
    have h1 : v = 0 := congrArg Subtype.val h
    exact h1 ▸ congrFun (hb.Q_zero (sectionSubmodule d).zero_mem :) 0)
  have hz (w : kernel hD) : ((w : sectionSubmodule d), 0) ∈ extendedKernel hD ψ :=
    mem_extendedKernel.2 ((add_zero _).trans (LinearMap.mem_ker.1 w.2))
  have hspan (w : kernel hD) : ∃ a : ℝ, a • v' = w := by
    refine ⟨Q w 0 / Q v 0, Subtype.ext (congrArg (fun z => z.1.1)
      (E.injective ?_ : (Q w 0 / Q v 0) • (⟨_, hz v'⟩ : extendedKernel hD ψ) = ⟨_, hz w⟩))⟩
    rw [map_smul, hE, hE]
    funext i
    obtain rfl := Subsingleton.elim i 0
    simpa [v'] using div_mul_cancel₀ _ hpos.ne'
  refine ⟨basisSingleton (Fin 1) (finrank_eq_one v' hv hspan) v' hv, Basis.empty _, by simp [v'],
    isInducedBy_gen ?_ _⟩
  rw [Matrix.det_fin_one, Matrix.of_apply, basisSingleton_apply]
  exact hpos

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
  {o : CoherentOrientation 𝒥 Tα Tβ} {ν : LineSection 𝒥 Tα Tβ}
  {O : Set C(Metric.closedBall (0 : ℂ) 1, X)}

/-- **The sign of a rigid disk.** Let `ν` be the orientations of the determinant lines that the
coherent system `o` chooses.  An orbit of disks has the sign `ε` if and only if for the linearised
operator of a disk in it, which is onto, the velocity of translation is a basis of the kernel, and
`ν` is `ε` times the orientation of the determinant line by this basis. -/
theorem LineSection.IsOf.hasDiskSign_iff (h : ν.IsOf o) (ε : ℤˣ) :
    o.HasDiskSign J φ O ε ↔
      O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ ∧
        ∃ u ∈ O, ∃ (r : StripRep d X) (hJ : J ∈ 𝒥) (hr : r.IsSmoothlyOver φ)
          (k : Basis (Fin 1) ℝ (kernel (isLinearMap_operator r J)))
          (c : Basis (Fin 0) ℝ
            (targetSubmodule d ⧸ image (isLinearMap_operator r J) (targetSubmodule d))),
          (∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) ∧ r.IsLinearization J ∧
            r.IsTranslationVelocity J (k 0 : sectionSubmodule d) ∧
              ν φ J r hJ hr.1 =
                ε • (rayOfNeZero ℝ (gen k c) (gen_ne_zero k c) : Ray ℝ (StripLine J r)) := by
  constructor
  · rintro ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, ⟨v, hv, hvel, hpos⟩, hε⟩
    obtain ⟨k, c, hk, hi⟩ := exists_basis_isInducedBy hm hn hb (v := ⟨v, hv⟩) hvel.2 hpos
    refine ⟨hO, u, hu, r, hJ, hr, k, c, hmap, hlin, by rwa [hk], ?_⟩
    rw [hi.unique hb ((h φ J r b hJ hr.1 hb ε).1 hε), smul_smul, Int.units_mul_self, one_smul]
  · rintro ⟨hO, u, hu, r, hJ, hr, k, c, hmap, hlin, hvel, hν⟩
    obtain ⟨p, hp⟩ : ∃ p, (k 0 : sectionSubmodule d).1 p ≠ 0 := by
      by_contra! h0
      exact k.ne_zero 0 (Subtype.ext (Subtype.ext (funext h0)))
    have hps : p ∈ strip := by
      by_contra h0
      exact hp ((k 0 : sectionSubmodule d).2.1.1 p h0)
    obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hp
    let Q : (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] Fin 1 → ℝ :=
      LinearMap.pi fun _ => ℓ.toLinearMap ∘ₗ LinearMap.proj p
    have hs : IsSplit k c Fin.elim0 Q := ⟨fun j => j.elim0, fun i => funext fun j => by
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      simpa [Q] using hℓ⟩
    have hb : (border Fin.elim0 Q : StripBorder d).IsFraming (r.operator J) (stripSections d)
        (stripTargets d) (stripForms d) :=
      ⟨(isFraming_split hs).1, fun _ => ⟨p, ℓ, hps, rfl⟩, (isFraming_split hs).2.2⟩
    refine ⟨hJ, hO, u, hu, r, _, hr, hmap, hlin, rfl, rfl, hb,
      ⟨_, (k 0 : sectionSubmodule d).2, hvel, fun _ => ?_⟩, (h φ J r _ hJ hr.1 hb ε).2 ?_⟩
    · exact one_pos.trans_eq hℓ.symm
    · rw [hν, smul_smul, Int.units_mul_self, one_smul]
      exact isInducedBy_split hs

end HeegaardFloer
