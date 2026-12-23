/-
The complex of two subsets under a diffeomorphism that carries the structures near the discs.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.DiscComplex
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Naturality

/-!
# Diffeomorphisms and the complex of two subsets

A diffeomorphism that carries a path of almost complex structures to another one near the
holomorphic discs between two subsets carries the complex of the subsets to that of their images.

## Main results

* `SeidelSmith.isRegularFor_of_image`
* `SeidelSmith.nonempty_discCohomology_equiv_image`
-/

open Set Metric HeegaardFloer EmbeddedKahler HeegaardFloer.ModuliTransport
  HeegaardFloer.NearlySymmetricTransport FarFloer.Sutured
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

/-- Isomorphic graded complexes have isomorphic cohomology. -/
theorem nonempty_gradedCohomology_equiv {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {D : V →ₗ[R] V} {D' : W →ₗ[R] W} {C : ℤ → Submodule R V}
    {C' : ℤ → Submodule R W} (e : V ≃ₗ[R] W) (he : ∀ v, D' (e v) = e (D v))
    (hC : ∀ k v, e v ∈ C' k ↔ v ∈ C k) (k : ℤ) :
    Nonempty (gradedCohomology D C k ≃ₗ[R] gradedCohomology D' C' k) := by
  have h1 : ∀ v, e v ∈ C' k ⊓ LinearMap.ker D' ↔ v ∈ C k ⊓ LinearMap.ker D := fun v =>
    and_congr (hC k v) (by
      rw [SetLike.mem_coe, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mem_ker, he,
        e.map_eq_zero_iff])
  have h2 : (C k ⊓ LinearMap.ker D).map (e : V →ₗ[R] W) = C' k ⊓ LinearMap.ker D' := by
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [h1]
    exact e.injective.mem_set_image
  let f := e.ofSubmodules _ _ h2
  refine ⟨Submodule.Quotient.equiv _ _ f ?_⟩
  ext w
  obtain ⟨v, rfl⟩ := f.surjective w
  refine (f.injective.mem_set_image (s := (((C (k - 1)).map D).comap
    (C k ⊓ LinearMap.ker D).subtype : Set ↥(C k ⊓ LinearMap.ker D)))).trans ⟨?_, ?_⟩
  · rintro ⟨u, hu, huv⟩
    exact ⟨e u, (hC _ u).2 hu, (he u).trans (congrArg e huv)⟩
  · rintro ⟨u, hu, huv⟩
    obtain ⟨u, rfl⟩ := e.surjective u
    exact ⟨u, (hC _ u).1 hu, e.injective ((he u).symm.trans huv)⟩

/-- An endomorphism given by numbers is carried to one given by the same numbers. -/
theorem linearCombination_domLCongr {R A A' : Type*} [CommRing R] (σ : A ≃ A') {n : A → A → R}
    {n' : A' → A' → R} (h : ∀ x y, n' (σ x) (σ y) = n x y) (v : A →₀ R) :
    Finsupp.linearCombination R (fun y => ∑ᶠ x, Finsupp.single x (n' x y))
      ((Finsupp.domLCongr σ : (A →₀ R) ≃ₗ[R] (A' →₀ R)) v) =
        (Finsupp.domLCongr σ : (A →₀ R) ≃ₗ[R] (A' →₀ R))
          (Finsupp.linearCombination R (fun y => ∑ᶠ x, Finsupp.single x (n x y)) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, map_add, map_add, hv, hw]
  | single y c =>
    rw [Finsupp.domLCongr_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, map_smul]
    congr 1
    refine Eq.trans ?_
      ((Finsupp.domLCongr σ : (A →₀ R) ≃ₗ[R] (A' →₀ R)).toAddEquiv.map_finsum _).symm
    rw [← finsum_comp_equiv σ]
    refine finsum_congr fun x => ?_
    rw [h]
    exact (Finsupp.domLCongr_single (R := R) σ x (n x y)).symm

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] (g : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X') {O : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
  {Tα Tβ : Set X}

/-- Discs are cut out if their images are. -/
theorem isRegularFor_of_image (hO : IsOpen O) (hJ : IntertwinesOn g O J J')
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hJ₁ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (h : ContainsDiscs J Tα Tβ O) (hr : IsRegularFor J' (g '' Tα) (g '' Tβ)) :
    IsRegularFor J Tα Tβ := by
  rintro x hx y hy _ u ⟨-, hw, rfl, hh⟩
  have hK := intertwines_transport g J
  have huO : ∀ z, compEquiv g u z ∈ g '' O := fun z => mem_image_of_mem g (h x hx y hy u hw hh z)
  have hw' : IsWhitneyDisk (g '' Tα) (g '' Tβ) (g x) (g y) (compEquiv g u) :=
    MaslovTransport.isWhitneyDisk_comp (g.toHomeomorph : C(X, X')) (mapsTo_image g Tα)
      (mapsTo_image g Tβ) rfl rfl hw
  obtain ⟨n, hn⟩ := hr (g x) ⟨mem_image_of_mem g hx.1, mem_image_of_mem g hx.2⟩ (g y)
    ⟨mem_image_of_mem g hy.1, mem_image_of_mem g hy.2⟩ (Quot.mk _ ⟨_, hw'⟩) (compEquiv g u)
    ⟨hJ₁, hw', rfl, isHolomorphicDisk_congr (hJ.transport_eq g) huO (isHolomorphicDisk_comp hK hh)⟩
  have h1 := isCutOutWithIndex_classImage hK.symm (image_symm_eq (Φ := g) (T := Tα) rfl)
    (image_symm_eq (Φ := g) (T := Tβ) rfl) (g.symm_apply_apply x) (g.symm_apply_apply y)
    ⟨isAlmostComplexPath_of_intertwines hK hJ₀, hw', rfl, isHolomorphicDisk_comp hK hh⟩
    (isCutOutWithIndex_congr (g.toHomeomorph.isOpenMap O hO)
      (fun s hs p hp => (hJ.transport_eq g s hs p hp).symm) huO hn)
  have h2 : ∀ v (hv : IsWhitneyDisk Tα Tβ x y v), v = u →
      IsCutOutWithIndex J (Quot.mk _ ⟨v, hv⟩ : WhitneyClass Tα Tβ x y) v n →
        IsCutOutWithIndex J (Quot.mk _ ⟨u, hw⟩ : WhitneyClass Tα Tβ x y) u n := by
    rintro v hv rfl h
    exact h
  exact ⟨n, h2 _ _ ((compEquiv g).symm_apply_apply u) h1⟩

/-- **Diffeomorphisms carry the complex of two subsets** to that of their images. -/
theorem nonempty_discCohomology_equiv_image (hO : IsOpen O) (hJ : IntertwinesOn g O J J')
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hJ₁ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (h : ContainsDiscs J Tα Tβ O) (h' : ContainsDiscs J' (g '' Tα) (g '' Tβ) (g '' O))
    {deg : X → ℤ} {deg' : X' → ℤ} (hd : ∀ x ∈ Tα ∩ Tβ, deg' (g x) = deg x) (k : ℤ) :
    Nonempty (DiscCohomology J Tα Tβ deg k ≃ₗ[ZMod 2]
      DiscCohomology J' (g '' Tα) (g '' Tβ) deg' k) := by
  let σ : ↥(Tα ∩ Tβ) ≃ ↥(g '' Tα ∩ g '' Tβ) := intersectionImage (Φ := g) rfl rfl
  have hσ : ∀ x, (σ x : X') = g x := fun _ => rfl
  refine nonempty_gradedCohomology_equiv (Finsupp.domLCongr σ) (fun v => ?_) (fun i v => ?_) k
  · exact linearCombination_domLCongr σ
      (n := fun x y => ((rigidStrips J Tα Tβ x.1 y.1).ncard : ZMod 2))
      (n' := fun x y => ((rigidStrips J' (g '' Tα) (g '' Tβ) x.1 y.1).ncard : ZMod 2))
      (fun x y => congrArg Nat.cast (ncard_rigidStrips_image g hO hJ hJ₀ hJ₁ h h' x.2 y.2)) v
  · rw [Finsupp.mem_supported', Finsupp.mem_supported', ← σ.forall_congr_right]
    refine forall_congr' fun x => ?_
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      σ.symm_apply_apply]
    exact imp_congr_left (not_congr (by rw [mem_ofPred, mem_ofPred, hσ, hd x x.2]))

end SeidelSmith
