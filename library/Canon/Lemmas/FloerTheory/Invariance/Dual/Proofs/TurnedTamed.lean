/-
Lemmas only: systems for tamed paths of the interchanged diagram, turned.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.Count
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram

/-!
# Turned systems for tamed paths

A system for the tamed paths of the interchanged diagram turns into one for those of the diagram.
The turn keeps the ratios of systems over each class, and at the reversed path its counts of each
multiplicity are the transposed ones times signs of the ends that change along every non-zero
count (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Sections 3.6 and 9).

## Main definitions

* `FloerTheory.turnedTamed`: the system of the interchanged diagram, turned by framings of its tori.

## Main results

* `FloerTheory.isTamedPath_revPath`: reversed tamed paths are tamed.
* `FloerTheory.exists_signs_tamedCount_turnedTamed`: the counts of a turned system.
* `FloerTheory.exists_turnedTamed`: a turn, with its ratios and counts.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.Degeneration
open FarFloer.Signs (revPath turnedOrientation turnSign levelSum)

noncomputable section

namespace FloerTheory

/-- A reversed tamed path is tamed for the two sets in the other order. -/
theorem isTamedPath_revPath {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (h : IsTamedPath Tα Tβ J) :
    IsTamedPath Tβ Tα (revPath J) := by
  refine ⟨Duality.isAlmostComplexPath_reversePath _ h.1, fun x => ?_⟩
  obtain ⟨β, hβ, hpos, hα, hb⟩ := h.2 x
  exact ⟨β, hβ, fun s hs v hv => hpos (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ v hv, hb,
    hα⟩

variable (D : PointedDiagram)

/-- The generators of the interchanged diagram in a set of generators of the diagram. -/
abbrev dualSet (S : Set D.Generator) : Set (Duality.dual D).Generator :=
  Duality.dualGenerator D ⁻¹' S

/-- A generator of a set as one of the interchanged diagram. -/
abbrev toDualSet (S : Set D.Generator) : S ≃ ↥(dualSet D S) :=
  ((Duality.dualGenerator D).subtypeEquiv fun _ => Iff.rfl).symm

variable {D}

section Framed

variable {F : FramedTori (d := D.d) (torus (range ∘ D.upper)) (torus (range ∘ D.lower))}
  (hF : F.ExtendsLocally) (õ : TamedOrientations (Duality.dual D))

/-- The system of the interchanged diagram, turned by framings of its tori. -/
abbrev turnedTamed : TamedOrientations D :=
  turnedOrientation õ hF (fun _ h => h) fun _ h => isTamedPath_revPath h

/-- The turn keeps ratios. -/
theorem hasSignRatio_turnedTamed {õ õ' : TamedOrientations (Duality.dual D)} {x y : D.Generator}
    {φ : Cls D.lower D.upper x y} {ε : ℤˣ} (h : HasSignRatio (x := (Duality.dualGenerator D).symm y)
      (y := (Duality.dualGenerator D).symm x) õ õ' (Duality.classEquiv φ) ε) :
    HasSignRatio (turnedTamed hF õ) (turnedTamed hF õ') φ ε := fun J r hJ hr b hb => by
  have hJ' := isTamedPath_revPath hJ
  have key := h (revPath J) _ hJ' (FarFloer.Signs.isOver_turnRep hr) _
    ((FarFloer.Signs.turnChange D.d).isFraming
      (FarFloer.Signs.intertwines_turnRep_swap (φ := φ) hF hJ' hr) hb)
  show turnSign _ _ * _ = (ε : ℤ) * (turnSign _ _ * _)
  rw [mul_left_comm]
  exact congrArg (turnSign _ _ * ·) key

/-- The turn transposes the counts up to signs that change along them. -/
theorem exists_signs_tamedCount_turnedTamed
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : IsTamedPath (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) J) (m : Fin D.k)
    (S : Set D.Generator) : ∃ s : S → ℤˣ, ∀ (a b : S) n,
      tamedCount (turnedTamed hF õ) m (revPath (d := D.d) J) S a b n =
          (s b : ℤ) * tamedCount õ m J (dualSet D S) (toDualSet D S b) (toDualSet D S a) n ∧
        (tamedCount õ m J (dualSet D S) (toDualSet D S b) (toDualSet D S a) n ≠ 0 →
          s b = -s a) := by
  classical
  let E := Duality.dual D
  let g : E.Generator → ℤˣ := fun x => if Odd (levelSum F x.1) then 1 else -1
  refine ⟨fun b => g (toDualSet D S b).1, fun a b n => ?_⟩
  set o' := turnedTamed hF õ
  set x := (toDualSet D S b).1
  set y := (toDualSet D S a).1
  -- the sign of one turned disc
  have hsign : ∀ (φ : Cls E.lower E.upper x y) O,
      o'.diskSign (x := a.1) (y := b.1) (revPath J) (Duality.classEquiv φ)
          (Duality.halfTurn '' O) = (g x : ℤ) * õ.diskSign J φ O ∧
        (õ.diskSign J φ O ≠ 0 → g x = -g y) := by
    intro φ O
    have e := FarFloer.Signs.diskSign_turnedOrientation õ hF (fun _ h => h)
      (𝒥' := {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J})
      (fun _ h => isTamedPath_revPath h) hJ (isTamedPath_revPath hJ) φ O
    refine (and_congr_left fun _ => Eq.congr_left e).2 ?_
    rcases eq_or_ne (õ.diskSign J φ O) 0 with h0 | h0
    · simp [h0]
    have he := FarFloer.Signs.even_one_add_levels_of_diskSign_ne_zero õ hF (fun _ h => h) h0
    rcases Int.even_or_odd (levelSum F x.1) with hx | hx <;>
      rcases Int.even_or_odd (levelSum F y.1) with hy | hy <;>
      simp_all [turnSign, g, Int.even_add, ← Int.not_even_iff_odd]
  -- the discs of one multiplicity, turned
  let e : DiscLevels.Counted (fun x y (t : Disc E.lower E.upper J x y) => t.1.1) (D.w m) x y n ≃
      DiscLevels.Counted (fun x y (t : Disc D.lower D.upper (revPath J) x y) => t.1.1) (D.w m)
        a.1 b.1 n :=
    Equiv.ofBijective (fun t => ⟨⟨⟨Duality.classEquiv t.1.1.1,
        (Duality.hasClassMaslovIndex_classEquiv_iff
          (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') E.isCurveFamily_lower
          E.isCurveFamily_upper E.crosses _ 1).2 t.1.1.2⟩,
      ⟨Duality.halfTurn '' t.1.2.1,
        (Duality.unparametrizedModuli_reverse 𝓘(ℝ, Fin D.d → ℂ) (J := J) (x := x.1) (y := y.1)
          (φ := t.1.1.1)).symm.subset (mem_image_of_mem _ t.1.2.2)⟩⟩,
      (Duality.hasClassMultiplicity_classEquiv_iff _ n).2 t.2⟩) ⟨?_, ?_⟩
  rotate_left
  · rintro ⟨⟨⟨φ, hφ⟩, O, hO⟩, hn⟩ ⟨⟨⟨φ', hφ'⟩, O', hO'⟩, hn'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (congrArg Subtype.val h)
    obtain rfl : φ = φ' := Duality.classEquiv.injective (Subtype.mk.inj h1)
    have h3 : Duality.halfTurn '' O = Duality.halfTurn '' O' :=
      congrArg Subtype.val (eq_of_heq h2)
    obtain rfl : O = O' := image_injective.2
      (Function.LeftInverse.injective Duality.halfTurn_halfTurn) h3
    rfl
  · rintro ⟨⟨⟨ψ, hψ⟩, O, hO⟩, hn⟩
    obtain ⟨φ, rfl⟩ := (Duality.classEquiv (Tα := torus (range ∘ E.lower))
      (Tβ := torus (range ∘ E.upper)) (x := x.1) (y := y.1)).surjective ψ
    obtain ⟨O₀, hO₀, rfl⟩ :=
      (Duality.unparametrizedModuli_reverse 𝓘(ℝ, Fin D.d → ℂ) (J := J) (x := x.1) (y := y.1)
        (φ := φ)).subset hO
    exact ⟨⟨⟨⟨φ, (Duality.hasClassMaslovIndex_classEquiv_iff
      (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') E.isCurveFamily_lower
      E.isCurveFamily_upper E.crosses _ 1).1 hψ⟩, O₀, hO₀⟩,
      (Duality.hasClassMultiplicity_classEquiv_iff _ n).1 hn⟩, rfl⟩
  simp only [tamedCount, DiscLevels.weightCount]
  refine ⟨?_, fun hne => ?_⟩
  · rw [mul_finsum, ← finsum_comp_equiv e]
    exact finsum_congr fun t => (hsign _ _).1
  · obtain ⟨t, ht⟩ := not_forall.1 fun hall => hne (finsum_eq_zero_of_forall_eq_zero hall)
    exact (hsign _ _).2 ht

end Framed

variable (D) in
/-- **Turned systems.**  A map of the systems of the interchanged diagram to those of the diagram
that keeps ratios and transposes the counts up to signs that change along them. -/
theorem exists_turnedTamed :
    ∃ turn : TamedOrientations (Duality.dual D) → TamedOrientations D,
      (∀ õ õ' (x y : D.Generator) (φ : Cls D.lower D.upper x y) ε,
        HasSignRatio (x := (Duality.dualGenerator D).symm y)
          (y := (Duality.dualGenerator D).symm x) õ õ' (Duality.classEquiv φ) ε →
        HasSignRatio (turn õ) (turn õ') φ ε) ∧
      ∀ (õ : TamedOrientations (Duality.dual D))
        (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
        IsTamedPath (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) J →
        ∀ (m : Fin D.k) (S : Set D.Generator), ∃ s : S → ℤˣ, ∀ (a b : S) n,
          tamedCount (turn õ) m (revPath (d := D.d) J) S a b n =
              (s b : ℤ) * tamedCount õ m J (dualSet D S) (toDualSet D S b) (toDualSet D S a) n ∧
            (tamedCount õ m J (dualSet D S) (toDualSet D S b) (toDualSet D S a) n ≠ 0 →
              s b = -s a) :=
  let ⟨_, hF⟩ := exists_framedTori (Duality.dual D).isCurveFamily_lower
    (Duality.dual D).isCurveFamily_upper (Duality.dual D).crosses (Duality.dual D).contMDiff_lower
    (Duality.dual D).contMDiff_upper
  ⟨turnedTamed hF, fun _ _ _ _ _ _ => hasSignRatio_turnedTamed hF,
    fun õ _ => exists_signs_tamedCount_turnedTamed hF õ⟩

end FloerTheory

end
