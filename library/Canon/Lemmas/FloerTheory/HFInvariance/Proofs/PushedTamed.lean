/-
Lemmas only: systems for tamed paths carried to the image of a pointed diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.PushedSystem
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge

/-!
# Carried systems of orientations

Let `h` be a diffeomorphism of the surface of a pointed diagram and `Φ` one of the symmetric
products that is entrywise `h` on the tori and homotopic to it on Whitney discs, and let the
pullbacks of the paths of some data of the image be tamed.  Then every system for tamed paths
gives one on the image with the same ratios over corresponding classes and the same signs of
corresponding framings, and at the paths of the data the orbits of a class keep their signed sum.

## Main definitions and results

* `HeegaardFloer.tamedCount_eq_signedCount`: a count by multiplicity as a sum over classes.
* `HeegaardFloer.IsCarried`: the signs of corresponding framings at the complex structure agree.
* `HeegaardFloer.exists_pushedTamed`: the carried systems.
-/

open scoped Manifold ContDiff Topology
open Set Function FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Orientation
open HeegaardFloer.ModuliTransport FloerAnalysis.SymFamily

noncomputable section

namespace HeegaardFloer

/-- **The count of a multiplicity is the signed count of its classes.** -/
theorem tamedCount_eq_signedCount {D : PointedDiagram} (õ : TamedOrientations D) (m : Fin D.k)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {S : Set D.Generator} (a b : S) (n : ℤ)
    (hfin : Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J a.1 b.1 n)) :
    tamedCount õ m J S a b n =
      õ.signedCount J a.1 b.1 fun φ => IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n := by
  classical
  let T := Σ φ : {φ : Cls D.lower D.upper a.1 b.1 //
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n},
      ↥(Orbits D.lower D.upper J φ.1)
  let e : T ≃ DiscLevels.LevelDisc D.lower D.upper (D.w m) J a.1 b.1 n :=
    { toFun := fun t => ⟨⟨⟨t.1.1, t.1.2.1⟩, t.2⟩, t.1.2.2⟩
      invFun := fun t => ⟨⟨t.1.1.1, t.1.1.2, t.2⟩, t.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := hfin
  have := Finite.of_equiv _ e.symm
  have := Fintype.ofFinite T
  unfold tamedCount DiscLevels.weightCount DiscLevels.Counted CoherentOrientation.signedCount
  rw [← finsum_comp_equiv e]
  conv_lhs => rw [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset T).image fun t => t.1.1)
      (g := fun t => t.1.1) fun t ht => Finset.mem_image_of_mem _ ht,
    finsum_eq_sum_of_support_subset]
  · refine (Finset.sum_congr rfl fun φ hφ => ?_).symm
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hφ
    rw [if_pos t.1.2, ← finsum_set_coe_eq_finsum_mem,
      Finset.sum_subtype (p := fun t' => t'.1.1 = t.1.1) _ (by simp), ← finsum_eq_sum_of_fintype]
    let e' : ↥(Orbits D.lower D.upper J t.1.1) ≃ {t' : T // t'.1.1 = t.1.1} :=
      Equiv.ofBijective (fun O => ⟨⟨t.1, O⟩, rfl⟩) ⟨fun O O' h =>
        eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val h)).2, by
        obtain ⟨⟨φ', hφ'⟩, O'⟩ := t
        rintro ⟨⟨⟨φ, hφ⟩, O⟩, h⟩
        obtain rfl : φ = φ' := h
        exact ⟨O, rfl⟩⟩
    rw [← finsum_comp_equiv e']
    exact finsum_congr fun O => rfl
  · intro φ hne
    rw [Function.mem_support] at hne
    split_ifs at hne with hφ
    · obtain ⟨O, hO, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hne
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨⟨φ, hφ⟩, O, hO⟩, Finset.mem_univ _, rfl⟩)
    · exact absurd rfl hne

variable {D : PointedDiagram} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] {h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
  {hh : IsOrientationPreservingOn h univ}
  {Φ : SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace T D.d}

variable (Φ) in
/-- The system `o'` of the image is *carried* from `o` by `Φ`: at the complex structure of the
image the carried representatives have the signs of `o` for the pulled back structure. -/
def IsCarried (o : TamedOrientations D) (o' : TamedOrientations (D.pushforward h hh)) : Prop :=
  ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y)
    (r : StripRep D.d (SymmetricProductSpace D.Surface D.d)) (b : StripBorder D.d), r.IsOver φ →
    b.IsFraming (r.operator (pullbackPath Φ (complexPath _ _))) (stripSections D.d)
      (stripTargets D.d) (stripForms D.d) →
    o'.sign (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y)
        (D.pushClass h hh x.1 y.1 φ) (complexPath _ _) (FarFloer.Sutured.pushRep Φ r) b =
      o.sign φ (pullbackPath Φ (complexPath _ _)) r b

variable (hA : ∀ s ∈ torus (range ∘ D.lower), Φ s = symmetricHomeomorph h s)
  (hB : ∀ s ∈ torus (range ∘ D.upper), Φ s = symmetricHomeomorph h s)
  (hΦ : ∀ (x y : D.Generator)
    (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
    IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y u →
      ((Φ.toHomeomorph : C(_, _)).comp u).HomotopicWith
        ((symmetricMap h).comp u)
        (IsWhitneyDisk (torus (range ∘ (D.pushforward h hh).lower))
          (torus (range ∘ (D.pushforward h hh).upper))
          (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1)))

include hA hB hΦ

/-- **The carried systems**: the same ratios over corresponding classes and, at the paths of the
data of the image, the same signed sums of orbits. -/
theorem exists_pushedTamed (A' : AnalyticData (D.pushforward h hh))
    (hP : ∀ K, A'.IsPath K → IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (pullbackPath Φ K)) :
    ∃ μ : TamedOrientations D → TamedOrientations (D.pushforward h hh),
      (∀ õ õ₂ (x y : D.Generator) (φ : Cls D.lower D.upper x y) ε, HasSignRatio õ õ₂ φ ε →
        HasSignRatio (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) (μ õ) (μ õ₂)
          (D.pushClass h hh x.1 y.1 φ) ε) ∧
      (∀ õ, IsCarried Φ õ (μ õ)) ∧
      ∀ K, A'.IsPath K → ∀ (õ : TamedOrientations D) (x y : D.Generator)
        (φ : Cls D.lower D.upper x y),
        ((Orbits (D.pushforward h hh).lower (D.pushforward h hh).upper
            (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) K
            (D.pushClass h hh x.1 y.1 φ)).Finite →
          (Orbits D.lower D.upper (pullbackPath Φ K) φ).Finite) ∧
        ∑ᶠ O ∈ Orbits (D.pushforward h hh).lower (D.pushforward h hh).upper
            (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) K
            (D.pushClass h hh x.1 y.1 φ),
            (μ õ).diskSign (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) K
              (D.pushClass h hh x.1 y.1 φ) O =
          ∑ᶠ O ∈ Orbits D.lower D.upper (pullbackPath Φ K) φ,
            õ.diskSign (pullbackPath Φ K) φ O := by
  have hα := FarFloer.Signs.image_torus_of_entrywise hA
  have hβ := FarFloer.Signs.image_torus_of_entrywise hB
  have hα' := FarFloer.Sutured.image_symm_eq hα
  have hβ' := FarFloer.Sutured.image_symm_eq hβ
  let 𝒥 := {K | A'.IsPath K}
  have hPc : ContinuousOn (pullbackPath Φ) 𝒥 := fun K hK =>
    (tendsto_pullbackPath Φ hK.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  have hPi : ∀ K ∈ 𝒥, Intertwines Φ.symm K (pullbackPath Φ K) := fun K _ =>
    (intertwines_pullbackPath Φ K).symm
  have hP' : MapsTo (pullbackPath Φ) 𝒥
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} := hP
  let pulled : TamedOrientations D → CoherentOrientation 𝒥
      (torus (range ∘ (D.pushforward h hh).lower)) (torus (range ∘ (D.pushforward h hh).upper)) :=
    fun õ => FarFloer.Sutured.pullbackOrientation hα' hβ' hP' hPc hPi õ
  choose μ hμ using fun õ => exists_tamedExtension (A := A') (pulled õ)
  -- the classes correspond
  have hx : ∀ x : D.Generator, Φ.symm (D.pushGenerator h hh x).1 = x.1 := fun x =>
    (congrArg Φ.symm (hA _ x.2.1).symm).trans (Φ.symm_apply_apply _)
  have hcls : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
      FarFloer.Sutured.classImage hα' hβ' (hx x) (hx y) (D.pushClass h hh x.1 y.1 φ) = φ := by
    intro x y φ
    induction φ using Quot.ind with
    | mk u =>
      have e : D.pushClass h hh x.1 y.1 (Quot.mk _ u) = FarFloer.Sutured.classImage hα hβ
          (hA _ x.2.1) (hA _ y.2.1) (Quot.mk _ u) := (Quot.sound (hΦ x y u.1 u.2)).symm
      rw [e]
      exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun w => Φ.symm_apply_apply _))
  refine ⟨μ, fun õ õ₂ x y φ ε hε => ?_, fun õ x y φ r b hr hb => ?_, fun K hK õ x y φ => ?_⟩
  · suffices key : ∀ (x' y' : (D.pushforward h hh).Generator)
        (ψ : Cls (D.pushforward h hh).lower (D.pushforward h hh).upper x' y') (x y : D.Generator)
        (hx : Φ.symm x'.1 = x.1) (hy : Φ.symm y'.1 = y.1),
        HasSignRatio õ õ₂ (FarFloer.Sutured.classImage hα' hβ' hx hy ψ) ε →
          HasSignRatio (μ õ) (μ õ₂) ψ ε from
      key _ _ _ x y (hx x) (hx y) ((hcls x y φ).symm ▸ hε)
    intro x' y' ψ x y hx hy hε
    obtain rfl : x = FarFloer.Sutured.intersectionImage hα' hβ' x' := Subtype.ext hx.symm
    obtain rfl : y = FarFloer.Sutured.intersectionImage hα' hβ' y' := Subtype.ext hy.symm
    refine hasSignRatio_of_complexPath fun r b hr hb => ?_
    have hJ : A'.IsPath (complexPath _ _) :=
      A'.toNearlySymmetricData.isPath_complexStructurePath
    rw [hμ õ₂ ψ _ r b hJ hr hb, hμ õ ψ _ r b hJ hr hb]
    exact hε _ _ (hP' hJ) (FarFloer.Sutured.isOver_pushRep hα' hβ' rfl rfl hr) b
      ((FarFloer.Sutured.operator_pushRep (hPi _ hJ) r).symm ▸ hb)
  · suffices key : ∀ (x' y' : (D.pushforward h hh).Generator)
        (ψ : Cls (D.pushforward h hh).lower (D.pushforward h hh).upper x' y') (x y : D.Generator)
        (hx : Φ.symm x'.1 = x.1) (hy : Φ.symm y'.1 = y.1),
        r.IsOver (FarFloer.Sutured.classImage hα' hβ' hx hy ψ) →
        (μ õ).sign ψ (complexPath _ _) (FarFloer.Sutured.pushRep Φ r) b =
          õ.sign (FarFloer.Sutured.classImage hα' hβ' hx hy ψ) (pullbackPath Φ (complexPath _ _))
            r b by
      have := key _ _ (D.pushClass h hh x.1 y.1 φ) x y (hx x) (hx y)
      rw [hcls x y φ] at this
      exact this hr
    intro x' y' ψ x y hx hy hr
    obtain rfl : x = FarFloer.Sutured.intersectionImage hα' hβ' x' := Subtype.ext hx.symm
    obtain rfl : y = FarFloer.Sutured.intersectionImage hα' hβ' y' := Subtype.ext hy.symm
    have hJ : A'.IsPath (complexPath _ _) :=
      A'.toNearlySymmetricData.isPath_complexStructurePath
    have hback : FarFloer.Sutured.classImage hα hβ (Φ.apply_symm_apply x'.1)
        (Φ.apply_symm_apply y'.1) (FarFloer.Sutured.classImage hα' hβ' rfl rfl ψ) = ψ := by
      induction ψ using Quot.ind with
      | mk u =>
        exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun w =>
          Φ.apply_symm_apply _))
    refine (hμ õ ψ _ (FarFloer.Sutured.pushRep Φ r) b hJ (hback ▸ FarFloer.Sutured.isOver_pushRep
      hα hβ (Φ.apply_symm_apply x'.1) (Φ.apply_symm_apply y'.1) hr) ?_).trans ?_
    · exact (FarFloer.Sutured.operator_pushRep (intertwines_pullbackPath Φ _) r).symm ▸ hb
    · exact congrArg (fun r' => õ.sign (x := FarFloer.Sutured.intersectionImage hα' hβ' x')
        (y := FarFloer.Sutured.intersectionImage hα' hβ' y')
        (FarFloer.Sutured.classImage hα' hβ' rfl rfl ψ) (pullbackPath Φ (complexPath _ _)) r' b)
          (FarFloer.Sutured.pushRep_pushRep_symm (Φ := Φ.symm) r)
  · suffices key : ∀ (x' y' : (D.pushforward h hh).Generator)
        (ψ : Cls (D.pushforward h hh).lower (D.pushforward h hh).upper x' y') (x y : D.Generator)
        (hx : Φ.symm x'.1 = x.1) (hy : Φ.symm y'.1 = y.1),
        ((Orbits (D.pushforward h hh).lower (D.pushforward h hh).upper K ψ).Finite →
          (Orbits D.lower D.upper (pullbackPath Φ K)
            (FarFloer.Sutured.classImage hα' hβ' hx hy ψ)).Finite) ∧
        ∑ᶠ O ∈ Orbits (D.pushforward h hh).lower (D.pushforward h hh).upper K ψ,
            (μ õ).diskSign K ψ O =
          ∑ᶠ O ∈ Orbits D.lower D.upper (pullbackPath Φ K)
              (FarFloer.Sutured.classImage hα' hβ' hx hy ψ),
            õ.diskSign (pullbackPath Φ K) (FarFloer.Sutured.classImage hα' hβ' hx hy ψ) O by
      have := key _ _ (D.pushClass h hh x.1 y.1 φ) x y (hx x) (hx y)
      rwa [hcls x y φ] at this
    intro x' y' ψ x y hx hy
    obtain rfl : x = FarFloer.Sutured.intersectionImage hα' hβ' x' := Subtype.ext hx.symm
    obtain rfl : y = FarFloer.Sutured.intersectionImage hα' hβ' y' := Subtype.ext hy.symm
    have himg := FarFloer.Sutured.unparametrizedModuli_classImage hα' hβ' (hPi K hK) ψ
    refine ⟨fun hfin => (hfin.image _).subset himg.le, Eq.symm ?_⟩
    refine (finsum_mem_congr himg fun _ _ => rfl).trans ?_
    rw [finsum_mem_image (Set.image_injective.2 (compEquiv Φ.symm).injective).injOn]
    refine finsum_mem_congr rfl fun O _ => ?_
    rw [FarFloer.Signs.diskSign_eq_of_sign_eq (o := pulled õ) (o' := μ õ) hK
      (FarFloer.Signs.isTamedPath_of_isPath hK) (fun r b hr hb => hμ õ ψ K r b hK hr hb) O]
    simp only [pulled, CoherentOrientation.diskSign]
    classical
    refine if_congr ?_ rfl (if_congr ?_ rfl rfl) <;>
      exact (FarFloer.Sutured.hasDiskSign_pullback_iff hα' hβ' hP' hPc hPi õ hK).symm

end HeegaardFloer
