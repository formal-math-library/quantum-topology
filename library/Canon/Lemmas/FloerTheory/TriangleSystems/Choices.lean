/-
The choices in a coherent system of orientations of triangles.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleSignUnique
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Degree

/-!
# The choices in a coherent system of orientations of triangles

A system of orientations of triangles has a degree modulo two of first corners and covers all
classes of triangles at once.  Neither is an extra choice that matters.  Two degrees differ by a
function that is constant along disks, and where the index of disks of the middle pair is a
change of a parity, each system has a partner with any other degree and the same signs up to a
unit that depends on the corners only.  A set of classes that splicing preserves can be oriented
by one system and its complement by another, so the systems are the independent choices of a
system on each such set, as on the classes of one Spin^c structure.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Definition 8.6 and Lemma 8.7.

## Main results

* `FloerTheory.TriangleSystems.isConstantAlongDisks_sub`: two degrees differ by a constant along
  disks.
* `FloerTheory.TriangleSystems.isTriangleDegree_add`: a degree moved by a constant along disks.
* `FloerTheory.TriangleSystems.isIndexParity_endParity`: for a tamed middle path the index is the
  change of a parity.
* `FloerTheory.TriangleSystems.exists_same_degree`: the degree does not matter.
* `FloerTheory.TriangleSystems.exists_piecewise`: systems combine over sets preserved by splicing.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis SingularInstanton
open FarFloer.ContactIndependence FarFloer.ContactIndependence.TriangleOrientation

noncomputable section

namespace FloerTheory.TriangleSystems

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}

/-- A function of first corners is *constant along disks* for the path `Jab`: it has one value at
the two ends of each disk whose operator has a framing. -/
def IsConstantAlongDisks (Tα Tβ : Set X) (Jab : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (δ : ↥(Tα ∩ Tβ) → ZMod 2) : Prop :=
  ∀ ⦃x' x : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x' : X) x) (r : StripRep d X)
    (b : StripBorder d), r.IsOver φ →
    b.IsFraming (r.operator Jab) (stripSections d) (stripTargets d) (stripForms d) →
      δ x' = δ x

/-- A function of middle corners is a *parity of the index* for the path `Jbc`: along each disk it
changes by the sign of the index. -/
def IsIndexParity (Tβ Tγ : Set X) (Jbc : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (g : ↥(Tβ ∩ Tγ) → ℤˣ) : Prop :=
  ∀ ⦃y' y : ↥(Tβ ∩ Tγ)⦄ (φ : WhitneyClass Tβ Tγ (y' : X) y) (r : StripRep d X)
    (b : StripBorder d), r.IsOver φ →
    b.IsFraming (r.operator Jbc) (stripSections d) (stripTargets d) (stripForms d) →
      ((g y' * g y : ℤˣ) : ℤ) = (-1) ^ (b.m + b.n)

theorem neg_one_pow_zmod_add (a b : ZMod 2) (n : ℕ) :
    (-1 : ℤ) ^ ((a + b).val * n) = (-1) ^ (a.val * n) * (-1) ^ (b.val * n) := by
  have h : ∀ a b : ZMod 2, (-1 : ℤ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by decide
  rw [pow_mul, pow_mul, pow_mul, h, mul_pow]

/-- **Two degrees differ by a constant along disks.** -/
theorem isConstantAlongDisks_sub {o o' : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦}
    {a a' : ↥(Tα ∩ Tβ) → ZMod 2} (h : IsTriangleDegree o oab obc oac Jab Jbc Jac a)
    (h' : IsTriangleDegree o' oab obc oac Jab Jbc Jac a') :
    IsConstantAlongDisks Tα Tβ Jab fun x => a' x - a x := by
  intro x' x φ r b hr hb
  show a' x' - a x' = a' x - a x
  rw [h'.of_framing φ r b hr hb, h.of_framing φ r b hr hb]
  ring

/-- **A degree moved by a constant along disks** is a degree for the signs times a unit that depends
on the first and middle corners only; the systems of disks are the same. -/
theorem isTriangleDegree_add {o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦}
    {a δ : ↥(Tα ∩ Tβ) → ZMod 2} (h : IsTriangleDegree o oab obc oac Jab Jbc Jac a)
    {g : ↥(Tβ ∩ Tγ) → ℤˣ} (hg : IsIndexParity Tβ Tγ Jbc g)
    (hδ : IsConstantAlongDisks Tα Tβ Jab δ) :
    IsTriangleDegree (o.twist fun x y _ _ => g y ^ (δ x).val) oab obc oac Jab Jbc Jac
      fun x => a x + δ x where
  of_framing x' x φ r' b' h1 h2 := by
    rw [h.of_framing φ r' b' h1 h2, hδ φ r' b' h1 h2]
    ring
  incoming x' x y v φ ψ K r' r b' b R h1 h2 h3 h4 h5 h6 h7 h8 h9 := by
    obtain ⟨T₀, hT⟩ := h.incoming φ ψ K r' r b' b R h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨T₀, fun T hT' χ hχ => ?_⟩
    simp only [TriangleDeterminantOrientation.twist]
    rw [hT T hT' χ hχ, hδ φ r' b' h3 h8, ← gluingSign_mul]
    congr 1
    ring
  outgoing x y v v' ψ φ K r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8 h9 := by
    obtain ⟨T₀, hT⟩ := h.outgoing ψ φ K r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨T₀, fun T hT' χ hχ => ?_⟩
    simp only [TriangleDeterminantOrientation.twist]
    rw [hT T hT' χ hχ, ← gluingSign_mul]
    congr 1
    ring
  corner x y' y v ψ φ K r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8 h9 := by
    obtain ⟨T₀, hT⟩ := h.corner x ψ φ K r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨T₀, fun T hT' χ hχ => ?_⟩
    simp only [TriangleDeterminantOrientation.twist]
    rw [hT T hT' χ hχ, ← gluingSign_mul]
    congr 1
    rw [neg_one_pow_zmod_add, mul_comm (δ x).val, pow_mul, pow_mul, ← hg φ r' b' h4 h9]
    rcases Int.units_eq_one_or (g y) with e | e <;>
      rcases Int.units_eq_one_or (g y') with e' | e' <;>
      rcases (show ∀ a : ZMod 2, a.val = 0 ∨ a.val = 1 by decide) (δ x) with a | a <;>
        simp [e, e', a]

/-- **The degree is not a choice that matters.**  For a system and a degree of another one over the
same systems of disks, some system with that degree has the signs of the given one up to a unit that
depends on the first and middle corners only. -/
theorem exists_same_degree (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦)
    {o' : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦} {a : ↥(Tα ∩ Tβ) → ZMod 2}
    (ha : IsTriangleDegree o' oab obc oac Jab Jbc Jac a) {g : ↥(Tβ ∩ Tγ) → ℤˣ}
    (hg : IsIndexParity Tβ Tγ Jbc g) :
    ∃ (o'' : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦)
      (c : ↥(Tα ∩ Tβ) → ↥(Tβ ∩ Tγ) → ℤˣ),
      IsTriangleDegree o''.toTriangleDeterminantOrientation oab obc oac Jab Jbc Jac a ∧
      (∀ (x : ↥(Tα ∩ Tβ)) (y : ↥(Tβ ∩ Tγ)) (v : ↥(Tα ∩ Tγ))
        (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) K r b,
        o''.sign ψ K r b = (c x y : ℤ) * o.sign ψ K r b) ∧
      ∀ (x : ↥(Tα ∩ Tβ)) (y : ↥(Tβ ∩ Tγ)) (v : ↥(Tα ∩ Tγ))
        (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
        (u : C(Metric.closedBall (0 : ℂ) 1, X)) (ε : ℤ),
        o.HasTriangleSign K ψ u ε → o''.HasTriangleSign K ψ u ((c x y : ℤ) * ε) := by
  obtain ⟨a₀, h₀⟩ := o.exists_isTriangleDegree
  have h := isTriangleDegree_add h₀ hg (isConstantAlongDisks_sub h₀ ha)
  simp only [add_sub_cancel] at h
  refine ⟨.ofDegree _ h fun _ hx => hx.elim, _, h, fun _ _ _ _ _ _ _ => rfl,
    fun x y v ψ K u ε => ?_⟩
  rintro ⟨h1, h2, r, b, h3, h4, h5, h6, h7, h8, rfl⟩
  exact ⟨h1, h2, r, b, h3, h4, h5, h6, h7, h8, rfl⟩

/-- **For a tamed middle path the index is the change of a parity**, that of the half turns of
the angles of framed tori. -/
theorem isIndexParity_endParity [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    (F : FloerAnalysis.Orientation.FramedTori (d := d) Tβ Tγ) (hF : F.ExtendsLocally)
    (hJ : FloerAnalysis.Orientation.IsTamedPath Tβ Tγ Jbc) :
    IsIndexParity Tβ Tγ Jbc fun y => (-1) ^ (FarFloer.Signs.endParity (F.angle y)).val := by
  intro y' y φ r b hr hb
  simp only []
  rw [FarFloer.Signs.endParity_eq_add hJ hF hr hb]
  generalize FarFloer.Signs.endParity (F.angle (y : X)) = a
  have key : ∀ (a : ZMod 2) (e : ZMod 2),
      (((-1 : ℤˣ) ^ (a + e).val * (-1) ^ a.val : ℤˣ) : ℤ) = (-1) ^ e.val := by decide
  rw [key, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

/-- A set of classes of triangles is *preserved by splicing*: late enough a spliced class is in
it exactly if the triangle is, at each of the three corners. -/
structure IsPreservedBySplicing (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (P : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄,
      TriangleClass Tα Tβ Tγ (x : X) y v → Prop) : Prop where
  incoming : ∀ ⦃x' x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
    (φ : WhitneyClass Tα Tβ (x' : X) x) (ψ : TriangleClass Tα Tβ Tγ (x : X) y v)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r' r : StripRep d X) (R : ℝ),
    r'.IsOver φ → IsOverTriangle r K ψ → r'.IsStaticBeyond R →
    IsTriangleStatic r K Jab Jbc Jac R →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x' : X) y v,
        IsOverTriangle (glueIncoming r' r T) K χ → (P χ ↔ P ψ)
  outgoing : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v v' : ↥(Tα ∩ Tγ)⦄
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (φ : WhitneyClass Tα Tγ (v : X) v')
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X) (R : ℝ),
    IsOverTriangle r K ψ → r'.IsOver φ → IsTriangleStatic r K Jab Jbc Jac R →
    r'.IsStaticBeyond R →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y v',
        IsOverTriangle (glueOutgoing r r' T) K χ → (P χ ↔ P ψ)
  corner : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y' y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (φ : WhitneyClass Tβ Tγ (y' : X) y)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X) (R : ℝ),
    IsOverTriangle r K ψ → r'.IsOver φ → IsTriangleStatic r K Jab Jbc Jac R →
    r'.IsStaticBeyond R →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y' v,
        IsOverTriangle (glueCorner r r' Jbc T) K χ → (P χ ↔ P ψ)

/-- **Systems combine over a set preserved by splicing.**  Two systems with one degree give a
system that is the one on the set and the other off it. -/
theorem exists_piecewise (o o' : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    {a : ↥(Tα ∩ Tβ) → ZMod 2}
    (ho : IsTriangleDegree o.toTriangleDeterminantOrientation oab obc oac Jab Jbc Jac a)
    (ho' : IsTriangleDegree o'.toTriangleDeterminantOrientation oab obc oac Jab Jbc Jac a)
    {P : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄,
      TriangleClass Tα Tβ Tγ (x : X) y v → Prop}
    (hP : IsPreservedBySplicing Jab Jbc Jac P) :
    ∃ o'' : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G,
      IsTriangleDegree o''.toTriangleDeterminantOrientation oab obc oac Jab Jbc Jac a ∧
      ∀ (x : ↥(Tα ∩ Tβ)) (y : ↥(Tβ ∩ Tγ)) (v : ↥(Tα ∩ Tγ))
        (ψ : TriangleClass Tα Tβ Tγ (x : X) y v),
        (P ψ → o''.sign ψ = o.sign ψ) ∧ (¬ P ψ → o''.sign ψ = o'.sign ψ) := by
  classical
  let s : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦 :=
    { sign := fun x y v ψ => if P ψ then o.sign ψ else o'.sign ψ
      eq_one_or := fun x y v ψ K r b hb => by
        split_ifs
        · exact o.toTriangleDeterminantOrientation.eq_one_or ψ K r b hb
        · exact o'.toTriangleDeterminantOrientation.eq_one_or ψ K r b hb
      eq_mul := fun x y v ψ K r b K' r' b' σ hσ => by
        split_ifs
        · exact o.toTriangleDeterminantOrientation.eq_mul ψ K r b K' r' b' σ hσ
        · exact o'.toTriangleDeterminantOrientation.eq_mul ψ K r b K' r' b' σ hσ }
  have hs : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
      (ψ : TriangleClass Tα Tβ Tγ (x : X) y v), P ψ → s.sign ψ = o.sign ψ :=
    fun x y v ψ h => if_pos h
  have hs' : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
      (ψ : TriangleClass Tα Tβ Tγ (x : X) y v), ¬ P ψ → s.sign ψ = o'.sign ψ :=
    fun x y v ψ h => if_neg h
  have hcorner (x : ↥(Tα ∩ Tβ)) (e : ZMod 2)
      (h : o.toTriangleDeterminantOrientation.HasCornerLaw obc Jab Jbc Jac x e)
      (h' : o'.toTriangleDeterminantOrientation.HasCornerLaw obc Jab Jbc Jac x e) :
      s.HasCornerLaw obc Jab Jbc Jac x e := by
    intro y' y v ψ φ K r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8 h9
    obtain ⟨T₁, hT₁⟩ := h ψ φ K r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8 h9
    obtain ⟨T₂, hT₂⟩ := h' ψ φ K r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8 h9
    obtain ⟨T₃, hT₃⟩ := hP.corner ψ φ K r r' R h3 h4 h5 h6
    refine ⟨max T₁ (max T₂ T₃), fun T hT χ hχ => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hT
    by_cases h : P ψ
    · rw [hs ψ h, hs χ ((hT₃ T hT.2.2 χ hχ).2 h)]
      exact hT₁ T hT.1 χ hχ
    · rw [hs' ψ h, hs' χ (mt (hT₃ T hT.2.2 χ hχ).1 h)]
      exact hT₂ T hT.2.1 χ hχ
  have hd : IsTriangleDegree s oab obc oac Jab Jbc Jac a :=
    { of_framing := ho.of_framing
      incoming := fun x' x y v φ ψ K r' r b' b R h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
        obtain ⟨T₁, hT₁⟩ := ho.incoming φ ψ K r' r b' b R h1 h2 h3 h4 h5 h6 h7 h8 h9
        obtain ⟨T₂, hT₂⟩ := ho'.incoming φ ψ K r' r b' b R h1 h2 h3 h4 h5 h6 h7 h8 h9
        obtain ⟨T₃, hT₃⟩ := hP.incoming φ ψ K r' r R h3 h4 h5 h6
        refine ⟨max T₁ (max T₂ T₃), fun T hT χ hχ => ?_⟩
        simp only [ge_iff_le, max_le_iff] at hT
        by_cases h : P ψ
        · rw [hs ψ h, hs χ ((hT₃ T hT.2.2 χ hχ).2 h)]
          exact hT₁ T hT.1 χ hχ
        · rw [hs' ψ h, hs' χ (mt (hT₃ T hT.2.2 χ hχ).1 h)]
          exact hT₂ T hT.2.1 χ hχ
      outgoing := fun x y v v' ψ φ K r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
        obtain ⟨T₁, hT₁⟩ := ho.outgoing ψ φ K r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8 h9
        obtain ⟨T₂, hT₂⟩ := ho'.outgoing ψ φ K r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8 h9
        obtain ⟨T₃, hT₃⟩ := hP.outgoing ψ φ K r r' R h3 h4 h5 h6
        refine ⟨max T₁ (max T₂ T₃), fun T hT χ hχ => ?_⟩
        simp only [ge_iff_le, max_le_iff] at hT
        by_cases h : P ψ
        · rw [hs ψ h, hs χ ((hT₃ T hT.2.2 χ hχ).2 h)]
          exact hT₁ T hT.1 χ hχ
        · rw [hs' ψ h, hs' χ (mt (hT₃ T hT.2.2 χ hχ).1 h)]
          exact hT₂ T hT.2.1 χ hχ
      corner := fun x => hcorner x _ (ho.corner x) (ho'.corner x) }
  exact ⟨.ofDegree s hd fun x hx => hcorner x 0 (o.hasCornerLaw_zero hx) (o'.hasCornerLaw_zero hx),
    hd, fun x y v ψ => ⟨hs ψ, hs' ψ⟩⟩

/-- The classes with corners in given sets of corners that no disk leaves are preserved by
splicing, as those of one Spin^c structure at each corner. -/
theorem isPreservedBySplicing_corners {A : Set ↥(Tα ∩ Tβ)} {B : Set ↥(Tβ ∩ Tγ)}
    {C : Set ↥(Tα ∩ Tγ)}
    (hA : ∀ x' x : ↥(Tα ∩ Tβ), Nonempty (WhitneyClass Tα Tβ (x' : X) x) → (x' ∈ A ↔ x ∈ A))
    (hB : ∀ y' y : ↥(Tβ ∩ Tγ), Nonempty (WhitneyClass Tβ Tγ (y' : X) y) → (y' ∈ B ↔ y ∈ B))
    (hC : ∀ v v' : ↥(Tα ∩ Tγ), Nonempty (WhitneyClass Tα Tγ (v : X) v') → (v ∈ C ↔ v' ∈ C)) :
    IsPreservedBySplicing (Tα := Tα) (Tβ := Tβ) (Tγ := Tγ) Jab Jbc Jac
      (fun x y v _ => x ∈ A ∧ y ∈ B ∧ v ∈ C) where
  incoming x' x _ _ φ _ _ _ _ _ _ _ _ _ := ⟨0, fun _ _ _ _ =>
    and_congr (hA x' x ⟨φ⟩) Iff.rfl⟩
  outgoing _ _ v v' _ φ _ _ _ _ _ _ _ _ := ⟨0, fun _ _ _ _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (hC v v' ⟨φ⟩).symm)⟩
  corner _ y' y _ _ φ _ _ _ _ _ _ _ _ := ⟨0, fun _ _ _ _ =>
    and_congr Iff.rfl (and_congr (hB y' y ⟨φ⟩) Iff.rfl)⟩

end FloerTheory.TriangleSystems

end
