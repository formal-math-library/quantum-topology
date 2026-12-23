/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.Spanning.DiagramSwitch
import Canon.Lemmas.Skein.CoverRegular

/-!
# Links of a thickened surface covered by `ℝ³` in general position

Let `π : ℝ³ → F × ℝ` be a covering whose deck vectors are horizontal, which keeps the height and
whose surface component does not depend on the height.  Every link of `F × ℝ` which lifts is
isotopic, by a horizontal shear upstairs, to one whose centre lines project to a diagram on `F`.

## Main results

* `Skein.IsLatticeCover.isDiagram_coreShadow`: cores in general position project to a diagram.
* `Skein.IsLatticeCover.exists_isDiagram_coreShadow`: every link has such a representative.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.IsLatticeCover

open Goldman Diagram Knot.RegularProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {π : EuclideanSpace ℝ (Fin 3) → F × ℝ} {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))}

/-- A change of the height, up to a deck vector, does not change the surface component, nor its
differential. -/
theorem mfderiv_fst_comp_eq (hπ : IsLatticeCover (J.prod 𝓘(ℝ, ℝ)) π Γ)
    (hπ1 : ∀ x y, vertProj x = vertProj y → (π x).1 = (π y).1)
    {x y g : EuclideanSpace ℝ (Fin 3)} (hg : g ∈ Γ) (hxy : vertProj x = vertProj (y + g))
    (v : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J (fun z => (π z).1) x v : E) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J (fun z => (π z).1) y v := by
  set d := x - y with hd
  have hinv : (fun z => (π z).1) ∘ (fun z => z + d) = fun z => (π z).1 := by
    funext z
    rw [comp_apply, hπ1 (z + d) (z + g) (by
      simp only [← vertProjL_apply, map_add, hd, map_sub] at hxy ⊢
      rw [hxy]
      abel)]
    exact congrArg Prod.fst ((hπ.2.2.2 _ _).2 (by simpa using hg))
  have hT : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun z => z + d) y (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
    ((hasFDerivAt_id y).add_const d).hasMFDerivAt
  have hf : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J (fun z => (π z).1) (y + d) :=
    (contMDiff_fst.comp hπ.1).mdifferentiableAt (by simp)
  have h := (hf.hasMFDerivAt.comp y hT).mfderiv
  rw [hinv] at h
  rw [h, show y + d = x by simp [hd]]
  rfl

/-- The surface component of the covering kills vertical vectors only. -/
theorem vertProj_eq_zero_of_mfderiv_fst_eq_zero (hπ : IsLatticeCover (J.prod 𝓘(ℝ, ℝ)) π Γ)
    (hπ2 : ∀ x, (π x).2 = x 2) (hπ1 : ∀ x y, vertProj x = vertProj y → (π x).1 = (π y).1)
    {x v : EuclideanSpace ℝ (Fin 3)}
    (h : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J (fun z => (π z).1) x v : E) = 0) :
    vertProj v = 0 := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1 with he
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J (fun z => (π z).1) x with hL
  have hf : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J (fun z => (π z).1) x :=
    (contMDiff_fst.comp hπ.1).mdifferentiableAt (by simp)
  have hzero : L e = 0 := by
    have hline : HasDerivAt (fun r : ℝ => x + r • e) e (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hf0 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J (fun z => (π z).1)
        (x + (0 : ℝ) • e) L := by
      rw [zero_smul, add_zero]
      exact hf.hasMFDerivAt
    have hcomp := hf0.comp (0 : ℝ) hline.hasFDerivAt.hasMFDerivAt
    have hconst : ((fun z => (π z).1) ∘ fun r : ℝ => x + r • e) = fun _ => (π x).1 := by
      funext r
      refine hπ1 _ _ ?_
      ext k
      fin_cases k <;> simp [vertProj, he]
    rw [hconst] at hcomp
    have h0 := hcomp.mfderiv.symm.trans mfderiv_const
    have h1 := congrArg (fun M : ℝ →L[ℝ] E => M 1) h0
    exact (congrArg L (one_smul ℝ e)).symm.trans h1
  set w : EuclideanSpace ℝ (Fin 3) := v - v 2 • e with hw
  have hw2 : w 2 = 0 := by simp [hw, he]
  have hLw : L w = 0 := by
    rw [hw, map_sub, map_smul, hzero, smul_zero, sub_zero]
    exact h
  have hsnd : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) (fun z => (π z).2) x
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
    rw [show (fun z => (π z).2) = fun z => z 2 from funext hπ2]
    exact (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt
  have hprod := (hf.hasMFDerivAt.prodMk hsnd).mfderiv
  have hval : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod 𝓘(ℝ, ℝ)) π x w = 0 := by
    show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod 𝓘(ℝ, ℝ))
      (fun z => ((π z).1, (π z).2)) x w = 0
    rw [hprod]
    exact Prod.ext hLw hw2
  have hw0 : w = 0 := hπ.2.1 x (hval.trans (map_zero _).symm)
  rw [hw, sub_eq_zero] at hw0
  rw [hw0]
  ext k
  fin_cases k <;> simp [vertProj, he]

variable [BoundarylessManifold J F]

/-- **Cores in general position project to a diagram.** -/
theorem isDiagram_coreShadow (hπ : IsLatticeCover (J.prod 𝓘(ℝ, ℝ)) π Γ)
    (hπ2 : ∀ x, (π x).2 = x 2) (hπ1 : ∀ x y, vertProj x = vertProj y → (π x).1 = (π y).1)
    {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamilyMod Γ b)
    (hreg : IsRegularMod Γ fun i s => b i (s, 0)) :
    IsDiagram J (coreShadow fun i p => π (b i p)) := by
  have hB := hπ.isBandFamily hb
  have hsm : ∀ i, ContDiff ℝ ∞ fun s => b i (s, 0) := fun i =>
    (hb.1 i).comp (contDiff_id.prodMk contDiff_const)
  set f : EuclideanSpace ℝ (Fin 3) → F := fun z => (π z).1 with hf
  have hvel : ∀ i s, pathVelocity J (coreShadow (fun i p => π (b i p)) i) s =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J f (b i (s, 0))
        (deriv (fun s => b i (s, 0)) s) := fun i s => by
    have h := ((contMDiff_fst.comp hπ.1).mdifferentiableAt (by simp) :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J f (b i (s, 0))).hasMFDerivAt.comp s
      (((hsm i).differentiable (by simp) s).hasDerivAt.hasFDerivAt.hasMFDerivAt)
    show mfderiv 𝓘(ℝ, ℝ) J (f ∘ fun s => b i (s, 0)) s (1 : ℝ) = _
    rw [show f = Prod.fst ∘ π from rfl, h.mfderiv]
    exact congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J (Prod.fst ∘ π) (b i (s, 0)))
      (one_smul ℝ _)
  -- two points over one point of the surface
  have hover : ∀ i s j t, coreShadow (fun i p => π (b i p)) i s =
      coreShadow (fun i p => π (b i p)) j t →
      ∃ g ∈ Γ, vertProj (b i (s, 0)) = vertProj (b j (t, 0) + g) := by
    intro i s j t he
    set x := b i (s, 0)
    set y := b j (t, 0)
    set x' : EuclideanSpace ℝ (Fin 3) := !₂[x 0, x 1, y 2]
    have hxx : vertProj x' = vertProj x := by
      ext k
      fin_cases k <;> simp [vertProj, x']
    have hfe : π x' = π y :=
      Prod.ext ((hπ1 x' x hxx).trans he) (by rw [hπ2, hπ2]; simp [x'])
    exact ⟨x' - y, (hπ.2.2.2 _ _).1 hfe, by rw [← hxx, add_sub_cancel]⟩
  have hsame : ∀ i s j t g, g ∈ Γ → b i (s, 0) = b j (t, 0) + g → SameParam i s j t := by
    intro i s j t g hg he
    obtain ⟨h1, -, h2⟩ := hb.2.2.2 i j s 0 t 0 (by simp) (by simp)
      (by rw [he, add_sub_cancel_left]; exact hg)
    exact ⟨h1, h2⟩
  refine ⟨fun i => (contMDiff_fst.comp hπ.1).comp (hsm i).contMDiff,
    fun i s => congrArg Prod.fst (hB.2.1 i s 0), fun i s h0 => hreg.1 i s ?_,
    fun _ _ => BoundarylessManifold.isInteriorPoint, fun i s j t he hne => ?_,
    fun i s j t l u he he' hne => ?_⟩
  · exact vertProj_eq_zero_of_mfderiv_fst_eq_zero hπ hπ2 hπ1 ((hvel i s).symm.trans h0)
  · obtain ⟨g, hg, hv⟩ := hover i s j t he
    have hli := hreg.2.1 i j s t g hg hv fun h => hne (hsame i s j t g hg h)
    rw [hvel, hvel]
    refine LinearIndependent.pair_iff.2 fun a c hac => LinearIndependent.pair_iff.1 hli a c ?_
    simp only [← vertProjL_apply, ← map_smul, ← map_add]
    rw [vertProjL_apply]
    refine vertProj_eq_zero_of_mfderiv_fst_eq_zero hπ hπ2 hπ1 (x := b j (t, 0)) ?_
    have hlin : ∀ (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E) (v v' : EuclideanSpace ℝ (Fin 3)),
        L (a • v + c • v') = a • L v + c • L v' := fun L v v' => by simp
    refine (hlin (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J f (b j (t, 0))) _ _).trans
      (Eq.trans ?_ hac)
    exact congrArg (fun e : E => a • e + _) (mfderiv_fst_comp_eq hπ hπ1 hg hv _).symm
  · obtain ⟨g, hg, hv⟩ := hover i s j t he
    obtain ⟨g', hg', hv'⟩ := hover j t l u (he.symm.trans he')
    rcases hreg.2.2 i j l s t u g hg g' hg' hv hv' with h | h | h
    · exact absurd (hsame i s j t g hg h) hne
    · exact Or.inr (hsame j t l u g' hg' h)
    · exact Or.inl (hsame i s l u _ (Γ.add_mem hg' hg) h)

/-- **General position.**  The link of a family of bands modulo the deck group is isotopic to one
whose centre lines project to a diagram. -/
theorem exists_isDiagram_coreShadow (hπ : IsLatticeCover (J.prod 𝓘(ℝ, ℝ)) π Γ)
    (hΓc : (Γ : Set (EuclideanSpace ℝ (Fin 3))).Countable) (hΓ : ∀ g ∈ Γ, g 2 = 0)
    (hπ2 : ∀ x, (π x).2 = x 2) (hπ1 : ∀ x y, vertProj x = vertProj y → (π x).1 = (π y).1)
    {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamilyMod Γ b) :
    ∃ (b' : Fin n → ℝ × ℝ → F × ℝ) (hb' : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) b'),
      OrientedLinkClass.mk _ (hπ.isBandFamily hb) = OrientedLinkClass.mk b' hb' ∧
      IsDiagram J (coreShadow b') := by
  obtain ⟨w, hw, hreg⟩ := hb.exists_isRegularMod_shear hΓc hΓ
  refine ⟨fun i p => π (shear w 1 (b i p)), hπ.isBandFamily (hb.horizontalShear hΓ hw 1),
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨fun u i p => π (shear w u (b i p)), Equiv.refl _,
      fun _ => 1, fun i => hπ.1.comp (contDiff_shear_band hb.1 w i).contMDiff,
      fun u _ => hπ.isBandFamily (hb.horizontalShear hΓ hw u), fun _ => abs_one, ?_,
      fun i s t => by simp⟩),
    hπ.isDiagram_coreShadow hπ2 hπ1 (hb.horizontalShear hΓ hw 1) hreg⟩
  funext i p
  simp [shear_apply]

end Skein.IsLatticeCover
