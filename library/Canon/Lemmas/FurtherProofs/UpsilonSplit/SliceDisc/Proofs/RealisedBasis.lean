/-
Symplectic bases of the Seifert form are realised by curves of the surface.
-/
import Canon.Lemmas.Knot.AlexanderOne.SeifertBilinear
import Canon.Lemmas.Knot.SurfaceAtlas
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.SymplecticRealisation
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.RigidFrames
import Canon.Lemmas.Surface.PairedCurves.Proofs.CutModel
import Canon.Lemmas.Surface.TypeOrientable

/-!
# Realised symplectic bases

Let `F` be a Seifert surface of genus `g` with Seifert matrix `S`, and `w` a family of `2 g`
classes on which `S - Sᵀ` is the standard symplectic form.  Then `F` is the standard surface
without its cap, by an embedding under which the rims and the ovals of the standard surface come
from smooth closed curves with the classes `w`; their linking numbers with push-offs are the
values of `S`.

Route: a rigidity argument in place of intersection numbers.  The form `S - Sᵀ` is symplectic up
to signs on the rims and ovals and on their images under all diffeomorphisms, hence proportional
to the standard form of a marking, whose isometries are realised by diffeomorphisms.

## Main results

* `Knot.exists_diffeomorph_of_symplectic`: the diffeomorphism of the surface.
* `Knot.exists_embedding_standardCut_of_symplectic`: the realisation.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open Matrix (fromBlocks)

noncomputable section

namespace FurtherProofs.UpsilonSplit

/-- Representatives of free loops are carried along by maps fixing the base point up to equality. -/
theorem FundamentalGroup.RepresentsLoop.mapOfEq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x : X} {y : Y} {g : FundamentalGroup X x} {γ : C(Circle, X)}
    (hg : FundamentalGroup.RepresentsLoop g γ) (f : C(X, Y)) (h : f x = y) :
    FundamentalGroup.RepresentsLoop (FundamentalGroup.mapOfEq f h g) (f.comp γ) := by
  subst h
  simpa [FundamentalGroup.mapOfEq_apply] using hg.map f

end FurtherProofs.UpsilonSplit

namespace FurtherProofs.UpsilonSplit.Knot

open _root_.Knot
open FurtherProofs.UpsilonSplit
open Surface.Johnson (Homology form)
open StableMappingClass.Unimodular (isometries)

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The diffeomorphism.**  On a compact surface `F` of `ℝ³` with unit normal `ν` let paired
curves `c` be given and classes `w` on which the antisymmetrised Seifert form is standard
symplectic.  Some diffeomorphism carries `c`, after the reversal of some of its first curves, to
curves with the classes `w`. -/
theorem exists_diffeomorph_of_symplectic (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (hval : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3)))
    (hinj : ∀ x : F, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) x))
    [PathConnectedSpace F] {g : ℕ} (hg : Surface.IsOfType F g 1 0) {x₀ : F} {r : ℕ}
    (a : Fin r → C(Circle, F)) (γ : Fin r → FundamentalGroup F x₀)
    (hrep : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (a i))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, b i = Additive.ofMul (Abelianization.of (γ i)))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : IsSeifertMatrix.OfCurves ν
      (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S)
    {c : Fin g ⊕ Fin g → C(Circle, F)} (hc : Surface.IsPairedCurves (𝓡∂ 2) c)
    (w : Fin g ⊕ Fin g → Additive (Abelianization (FundamentalGroup F x₀)))
    (hw : ∀ x y, Matrix.toLinearMap₂ b b (S - S.transpose) (w x) (w y) =
      (fromBlocks 0 1 (-1) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) x y) :
    ∃ (f : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (c' : Fin g ⊕ Fin g → C(Circle, F)),
      Surface.IsPairedCurves (𝓡∂ 2) c' ∧ (∀ k, c' (.inr k) = c (.inr k)) ∧
      (∀ k, c' (.inl k) = c (.inl k) ∨ ∀ z, c' (.inl k) z = c (.inl k) z⁻¹) ∧
      ∀ x, ∃ u : FundamentalGroup F x₀,
        FundamentalGroup.RepresentsLoop u ((⟨f, f.continuous⟩ : C(F, F)).comp (c' x)) ∧
          Additive.ofMul (Abelianization.of u) = w x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg1
  · exact ⟨Diffeomorph.refl _ _ _, c, hc, fun _ => rfl, fun _ => Or.inl rfl,
      fun x => x.elim (fun i => i.elim0) fun i => i.elim0⟩
  classical
  have : IsManifold (𝓡∂ 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := hg.isOrientable
  obtain ⟨x₁, Θ, hΘ⟩ := StableMappingClass.exists_coordinates_realising_isometries o hg hg1
  -- move the data to the new base point
  obtain ⟨p⟩ : Nonempty (Path x₀ x₁) := ⟨PathConnectedSpace.somePath _ _⟩
  let P := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let T : Additive (Abelianization (FundamentalGroup F x₀)) ≃ₗ[ℤ]
      Additive (Abelianization (FundamentalGroup F x₁)) :=
    (MulEquiv.toAdditive P.abelianizationCongr).toIntLinearEquiv
  have hT : ∀ u, T (Additive.ofMul (Abelianization.of u)) =
      Additive.ofMul (Abelianization.of (P u)) := fun u => rfl
  set b₁ := b.map T with hb₁
  set J := Matrix.toLinearMap₂ b₁ b₁ (S - S.transpose) with hJ
  have hJT : ∀ u v, J (T u) (T v) = Matrix.toLinearMap₂ b b (S - S.transpose) u v := fun u v => by
    simp [hJ, hb₁, Matrix.toLinearMap₂_apply]
  set B : Homology g →ₗ[ℤ] Homology g →ₗ[ℤ] ℤ := J.compl₁₂ (Θ.symm : Homology g →ₗ[ℤ] _)
    (Θ.symm : Homology g →ₗ[ℤ] _) with hBdef
  have hBΘ : ∀ u v, B (Θ u) (Θ v) = J u v := fun u v => by simp [hBdef]
  have hBalt : ∀ u, B u u = 0 := fun u => by
    simp only [hBdef, hJ, LinearMap.compl₁₂_apply, map_sub, LinearMap.sub_apply,
      Matrix.toLinearMap₂_apply, Matrix.transpose_apply]
    rw [sub_eq_zero, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  -- the classes of a family of paired curves have symplectic shape up to signs
  have hγ₁ : ∀ i, FundamentalGroup.RepresentsLoop (P (γ i)) (a i) := fun i =>
    (FundamentalGroup.representsLoop_mulEquivOfPath_iff p).2 (hrep i)
  have hb₁' : ∀ i, b₁ i = Additive.ofMul (Abelianization.of (P (γ i))) := fun i => by
    rw [hb₁, Module.Basis.map_apply, hb, hT]
  let vC : C(F, EuclideanSpace ℝ (Fin 3)) := ⟨Subtype.val, continuous_subtype_val⟩
  have shape : ∀ (d : Fin g ⊕ Fin g → C(Circle, F)) (u : Fin g ⊕ Fin g → FundamentalGroup F x₁),
      Surface.IsPairedCurves (𝓡∂ 2) d →
      (∀ x, FundamentalGroup.RepresentsLoop (u x) (d x)) →
      ∃ σ : Fin g → ℤ, (∀ k, σ k = 1 ∨ σ k = -1) ∧ ∀ x y,
        B (Θ (Additive.ofMul (Abelianization.of (u x))))
            (Θ (Additive.ofMul (Abelianization.of (u y)))) =
          fromBlocks 0 (Matrix.diagonal σ) (-Matrix.diagonal σ) 0 x y := by
    intro d u hd hu
    obtain ⟨σ, hσ, h⟩ := exists_signs_toLinearMap₂_sub_transpose hF hint hedge hν hunit ho a
      (fun i => P (γ i)) hγ₁ hsm b₁ hb₁' S hS d
      (hd.map vC hval Subtype.val_injective hinj) u hu
    exact ⟨σ, hσ, fun x y => by rw [hBΘ]; exact h x y⟩
  -- reverse first curves to make all signs positive
  choose u₀ hu₀ using fun x => FundamentalGroup.exists_representsLoop x₁ (c x)
  obtain ⟨σ₀, hσ₀, hval₀⟩ := shape c u₀ hc hu₀
  let neg : C(Circle, Circle) := ⟨fun z => z⁻¹, continuous_inv⟩
  let c' : Fin g ⊕ Fin g → C(Circle, F) := Sum.elim
    (fun k => if σ₀ k = 1 then c (.inl k) else (c (.inl k)).comp neg) fun k => c (.inr k)
  have hrev : ∀ k, c' (.inl k) = c (.inl k) ∨ ∀ z, c' (.inl k) z = c (.inl k) z⁻¹ := fun k => by
    by_cases h : σ₀ k = 1
    · exact Or.inl (if_pos h)
    · exact Or.inr fun z => by simp only [c', Sum.elim_inl, if_neg h]; rfl
  have hc' : Surface.IsPairedCurves (𝓡∂ 2) c' :=
    hc.of_inv fun x => x.rec hrev fun k => Or.inl rfl
  let u₁ : Fin g ⊕ Fin g → FundamentalGroup F x₁ := Sum.elim
    (fun k => if σ₀ k = 1 then u₀ (.inl k) else (u₀ (.inl k))⁻¹) fun k => u₀ (.inr k)
  have hu₁ : ∀ x, FundamentalGroup.RepresentsLoop (u₁ x) (c' x) := by
    rintro (k | k)
    · by_cases h : σ₀ k = 1
      · simp only [u₁, c', Sum.elim_inl, if_pos h]
        exact hu₀ _
      · simp only [u₁, c', Sum.elim_inl, if_neg h]
        exact (hu₀ _).inv fun z => rfl
    · exact hu₀ _
  set v : Fin g ⊕ Fin g → Homology g :=
    fun x => Θ (Additive.ofMul (Abelianization.of (u₁ x))) with hv
  have hv1 : ∀ x y, B (v x) (v y) =
      (fromBlocks 0 1 (-1) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) x y := by
    obtain ⟨σ₁, hσ₁, hval₁⟩ := shape c' u₁ hc' hu₁
    have h1 : σ₁ = fun _ => 1 := funext fun k => by
      have e := hval₁ (.inl k) (.inr k)
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply_eq] at e
      have e₀ := hval₀ (.inl k) (.inr k)
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply_eq] at e₀
      rw [← e]
      rcases hσ₀ k with h | h
      · simp only [u₁, Sum.elim_inl, Sum.elim_inr, if_pos h]
        rw [e₀, h]
      · simp only [u₁, Sum.elim_inl, Sum.elim_inr, h, if_neg (show ¬(-1 : ℤ) = 1 by decide),
          map_inv, ofMul_inv, map_neg, LinearMap.neg_apply]
        rw [e₀, h, neg_neg]
    subst h1
    intro x y
    rw [hval₁, Matrix.diagonal_one]
  -- an isometry of the standard form, realised by a diffeomorphism
  obtain ⟨A, hA, hAw⟩ := StableMappingClass.Unimodular.exists_isometry_map_eq hg1 hBalt v
    (fun x => Θ (T (w x))) hv1 (fun x y => by rw [hBΘ, hJT]; exact hw x y) fun A hA => by
      obtain ⟨f, hf, hact⟩ := hΘ A hA
      obtain ⟨σ, hσ, h⟩ := shape (fun x => (⟨f, f.continuous⟩ : C(F, F)).comp (c' x))
        (fun x => FundamentalGroup.mapOfEq (⟨f, f.continuous⟩ : C(F, F)) hf (u₁ x))
        (hc'.map _ f.contMDiff f.injective fun x =>
          (f.mfderivToContinuousLinearEquiv (by simp) x).injective)
        fun x => (hu₁ x).mapOfEq _ hf
      refine ⟨σ, hσ, fun x y => ?_⟩
      rw [← h x y, hact, hact]
  obtain ⟨f, hf, hact⟩ := hΘ A hA
  refine ⟨f, c', hc', fun k => rfl, hrev,
    fun x => ⟨P.symm (FundamentalGroup.mapOfEq (⟨f, f.continuous⟩ : C(F, F)) hf (u₁ x)), ?_, ?_⟩⟩
  · rw [← FundamentalGroup.representsLoop_mulEquivOfPath_iff p, P.apply_symm_apply]
    exact (hu₁ x).mapOfEq _ hf
  · apply T.injective
    apply Θ.injective
    rw [hT, P.apply_symm_apply, hact, ← hAw]

/-- **Realised symplectic bases.**  A Seifert surface `F` of genus `g` of a knot, with Seifert
matrix `S` in the basis `b`, and classes `w` on which `S - Sᵀ` is standard symplectic: in a
smooth structure of `F` some embedding onto the standard surface without its cap has the ovals
as images of curves with the classes `w (inr k)` and the rims, up to direction, as images of
curves with the classes `w (inl k)`.  These curves are paired curves of `ℝ³` off the knot, and
the linking numbers with their push-offs are the values of `S` on `w`. -/
theorem exists_embedding_standardCut_of_symplectic
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hor : IsSeifertMatrix.IsOrientedSurface K F ν) {g : ℕ} (hg : Surface.IsOfType F g 1 0)
    {x₀ : F} {r : ℕ} (a : Fin r → C(Circle, F)) (γ : Fin r → FundamentalGroup F x₀)
    (hrep : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (a i))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, b i = Additive.ofMul (Abelianization.of (γ i)))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : IsSeifertMatrix.OfCurves ν
      (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S)
    (w : Fin g ⊕ Fin g → Additive (Abelianization (FundamentalGroup F x₀)))
    (hw : ∀ x y, Matrix.toLinearMap₂ b b (S - S.transpose) (w x) (w y) =
      (fromBlocks 0 1 (-1) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) x y) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 2) F, letI := cs
      IsManifold (𝓡∂ 2) ∞ F ∧
      Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) ∧
      (∀ x : F, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) x)) ∧
      (𝓡∂ 2).boundary F = Subtype.val ⁻¹' K.carrier ∧
      ∃ (j : F → Surface.standard g) (c : Fin g ⊕ Fin g → C(Circle, F)),
        ContMDiff (𝓡∂ 2) (𝓡 2) ∞ j ∧ IsEmbedding j ∧
        (∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) j x)) ∧
        range j = {q : Surface.standard g |
          (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ Surface.StandardCut.level g} ∧
        j '' (𝓡∂ 2).boundary F = {q : Surface.standard g |
          (q : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level g} ∧
        (∀ k z, j (c (.inr k) z) = Surface.standardPairs g (.inr k) z) ∧
        (∀ x, j '' range (c x) = range (Surface.standardPairs g x)) ∧
        Surface.IsPairedCurves 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun x => (⟨Subtype.val, continuous_subtype_val⟩ :
            C(F, EuclideanSpace ℝ (Fin 3))).comp (c x)) ∧
        (∀ x z, (c x z : EuclideanSpace ℝ (Fin 3)) ∉ K.carrier) ∧
        (∀ x, ∃ u : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop u (c x) ∧
          Additive.ofMul (Abelianization.of u) = w x) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y,
          curveLinkingNumber (fun t => (c x (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
              (IsSeifertMatrix.pushOff ν ε
                fun t => (c y (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) =
            Matrix.toLinearMap₂ b b S (w x) (w y) := by
  obtain ⟨-, hint, hedge, hν, hunit, ho'⟩ := hor
  have ho := fun γ w h1 h2 => (ho' γ w h1 h2).1
  have : CompactSpace F := hg.compactSpace
  have hF : IsCompact F := isCompact_iff_compactSpace.2 inferInstance
  have : ConnectedSpace F := hg.connectedSpace
  have : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  obtain ⟨cs, hm, hsd, hinj, hbd⟩ := exists_chartedSpace_of_isSurfaceAt hint hedge
  let _ := cs
  have : IsManifold (𝓡∂ 2) ∞ F := hm
  have : IsManifold (𝓡∂ 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := hg.isOrientable
  obtain ⟨j₀, hj, hje, hjd, hjr, hjb⟩ := Surface.exists_embedding_standardCut o hg
  obtain ⟨c₀, hc₀, hc₀b, hc₀v⟩ := Surface.exists_lift_standardPairs hj hje hjd hjr hjb
  obtain ⟨f, c', hc', hinr, hinl, hcls⟩ := exists_diffeomorph_of_symplectic hF hint hedge hν hunit
    ho hsd.contMDiff hinj hg a γ hrep hsm b hb S hS hc₀ w hw
  let fC : C(F, F) := ⟨f, f.continuous⟩
  let c := fun x => fC.comp (c' x)
  have hrange : ∀ x, range (c' x) = range (c₀ x) := by
    rintro (k | k)
    · rcases hinl k with h | h
      · rw [h]
      · rw [show (c' (.inl k) : Circle → F) = c₀ (.inl k) ∘ Inv.inv from funext h, range_comp,
          inv_surjective.range_eq, image_univ]
    · rw [hinr]
  have hbd' : ∀ x z, c x z ∉ (𝓡∂ 2).boundary F := fun x z h => by
    obtain ⟨z', hz'⟩ : c' x z ∈ range (c₀ x) := hrange x ▸ mem_range_self z
    refine hc₀b x z' ?_
    rw [hz']
    exact ((Set.ext_iff.1 (f.isLocalDiffeomorph.preimage_boundary (by simp))) (c' x z)).1 h
  have hd : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x) := fun x =>
    (f.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hpair := (hc'.map fC f.contMDiff f.injective hd).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(F, EuclideanSpace ℝ (Fin 3))) hsd.contMDiff
    Subtype.val_injective hinj
  choose u hu huw using hcls
  have hlk := eventually_curveLinkingNumber_eq_toLinearMap₂ hF hint hedge hν hunit ho a γ hrep
    hsm b hb S hS c u hu fun x => (hpair.contMDiff x).contDiff
  refine ⟨cs, hm, hsd, hinj, hbd, j₀ ∘ f.symm, c, hj.comp f.symm.contMDiff,
    hje.comp f.symm.toHomeomorph.isEmbedding, fun x => ?_, ?_, ?_, fun k z => ?_, fun x => ?_,
    hpair, fun x z h => hbd' x z ?_, fun x => ⟨u x, hu x, huw x⟩, ?_⟩
  · rw [mfderiv_comp x (hj.mdifferentiable (by simp) _) (f.symm.mdifferentiable (by simp) x)]
    exact (hjd _).comp ((f.symm.isLocalDiffeomorph x).bijective_mfderiv (by simp))
  · rw [range_comp, (show Surjective f.symm from f.symm.toHomeomorph.surjective).range_eq,
      image_univ, hjr]
  · rw [image_comp, ← f.symm.isLocalDiffeomorph.preimage_boundary (by simp),
      image_preimage_eq _ (show Surjective f.symm from f.symm.toHomeomorph.surjective), hjb]
  · show j₀ (f.symm (f (c' (.inr k) z))) = _
    rw [f.symm_apply_apply, hinr, hc₀v]
  · rw [← range_comp,
      show (j₀ ∘ f.symm) ∘ (c x : Circle → F) = j₀ ∘ c' x from funext fun z =>
        congrArg j₀ (f.symm_apply_apply _), range_comp, hrange, ← range_comp]
    exact congrArg range (funext fun z => hc₀v x z)
  · rw [hbd]
    exact h
  · filter_upwards [hlk] with ε hε x y
    rw [hε x y, huw x, huw y]

end FurtherProofs.UpsilonSplit.Knot
