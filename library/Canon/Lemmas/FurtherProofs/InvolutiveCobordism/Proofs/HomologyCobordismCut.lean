/-
A homology cobordism cut at a three-manifold without classes modulo two.
-/
import Canon.Lemmas.FurtherTheory.OddTheory.GluingTriangle
import Canon.Lemmas.GaugeAnalysis.HomologySphereFrame.Proofs.ModTwoCohomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTermInvariance.CobordismBordism
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.RationalSphereOfCohomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.TwoThree
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Proofs.HandleCut
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Proofs.ModPrimeEnds
import Canon.Lemmas.SingularHomology.AugmentationIso
import Canon.Manifold.HomologyCobordant

/-!
# The middle level of a homology cobordism

A homology cobordism between integral homology spheres has no classes of degree one and two modulo
two.  Cut between its handles it becomes two bordisms of the same kind, with handles of index one
and two, from the ends to one connected three-manifold without classes of degree one modulo two; so
this is a rational homology sphere of odd order.

## Main results

* `FurtherProofs.InvolutiveCobordism.isRationalHomologySphere_of_modTwo`: such three-manifolds are
  rational homology spheres.
* `FurtherProofs.InvolutiveCobordism.exists_oneTwo_bordisms`: the two bordisms.
-/

open scoped Manifold ContDiff
open Set CategoryTheory AlgebraicTopology
open FurtherProofs.DInvariant.FloerAnalysis
open FurtherProofs.DInvariant

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

section Acyclic

variable {X : Type} [TopologicalSpace X]

/-- Cocycles of degree one are coboundaries when every cycle of degree one bounds. -/
theorem exists_coboundary_eq_one [PathConnectedSpace X] {A : Type*} [CommRing A]
    (h₁ : ∀ z : singularChain X 1, singularChainBoundary X 1 z = 0 →
      ∃ a, singularChainBoundary X 2 a = z)
    {φ : singularCochain X A 1} (hφ : φ ∈ singularCocyclesB A X A 1) :
    ∃ ψ, singularCoboundary A X A 0 ψ = φ := by
  obtain ⟨s, hs⟩ := GaugeAnalysis.HomologySphereFrame.exists_cone (X := X)
  let ev : singularChain X 1 →ₗ[ℤ] A := Finsupp.linearCombination ℤ φ
  refine ⟨fun v => ev (s (Finsupp.single v 1)), funext fun σ => ?_⟩
  obtain ⟨b, hb⟩ := h₁ _ (hs (Finsupp.single σ 1))
  have h0 : ev (singularChainBoundary X 2 b) = 0 := by
    refine (linearCombination_singularCoboundary_eq (R := A) 1 φ b).symm.trans ?_
    rw [mem_singularCocycles_iff.1 hφ]
    exact LinearMap.congr_fun (Finsupp.linearCombination_zero _ _ _) b
  rw [hb, map_sub, sub_eq_zero, singularChainBoundary_single_succ, map_sum, map_sum] at h0
  rw [singularCoboundary_apply_eq_sum]
  refine Eq.trans ?_ (h0.symm.trans (by simp [ev, Finsupp.linearCombination_single]))
  simp only [map_zsmul]

/-- The cycles of a degree without homology bound. -/
theorem exists_boundary_eq_of_subsingleton {n : ℕ}
    (h : Subsingleton ((singularChainComplexB ℤ X).homology n)) {z : singularChain X n}
    (hz : singularChainBoundary X n z = 0) : ∃ a, singularChainBoundary X (n + 1) a = z := by
  obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff z 0 hz (map_zero _)).1 (Subsingleton.elim _ _)
  exact ⟨a, ha.trans (sub_zero z)⟩

/-- A space in which all cycles of degree one and two bound has no classes of these degrees. -/
theorem subsingleton_singularCohomologyB_of_acyclic [PathConnectedSpace X] (K : Type) [CommRing K]
    (h₁ : Subsingleton ((singularChainComplexB ℤ X).homology 1))
    (h₂ : Subsingleton ((singularChainComplexB ℤ X).homology 2)) :
    Subsingleton (singularCohomologyB K X K 1) ∧ Subsingleton (singularCohomologyB K X K 2) := by
  constructor <;> refine subsingleton_of_forall_eq 0 fun a => ?_ <;>
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a <;>
    refine singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ?_)
  · exact exists_coboundary_eq_one (fun z => exists_boundary_eq_of_subsingleton h₁) φ.2
  · exact GaugeAnalysis.HomologySphereFrame.exists_coboundary_eq_of_acyclic
      (fun z => exists_boundary_eq_of_subsingleton h₁)
      (fun z => exists_boundary_eq_of_subsingleton h₂) φ.2

/-- An oriented integral homology sphere has no second homology. -/
theorem subsingleton_homology_two {M : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) :
    Subsingleton ((singularChainComplexB ℤ M.carrier).homology 2) := by
  obtain ⟨-, -, -, -, hconn, hH⟩ := hM
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 hconn
  have : Subsingleton (singularCohomologyB ℤ M.carrier ℤ 1) :=
    subsingleton_of_forall_eq 0 fun a => by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      exact singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2
        (exists_coboundary_eq_one (fun z => exists_boundary_eq_of_subsingleton hH) φ.2))
  exact (M.bijective_poincareDualMap (q := 1) (p := 0)).2.subsingleton

end Acyclic

/-- A finitely generated group all of whose elements are even has rank zero. -/
theorem finrank_eq_zero_of_forall_even {A : Type*} [AddCommGroup A] [Module ℤ A]
    [Module.Finite ℤ A] (h : ∀ a : A, ∃ b : A, a = b + b) : Module.finrank ℤ A = 0 := by
  obtain rfl : ‹Module ℤ A› = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  obtain ⟨r, hr, hA⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(2 : ℤ)}) (⊤ : Submodule ℤ A) Module.Finite.fg_top fun a _ => by
      obtain ⟨b, rfl⟩ := h a
      rw [← two_smul ℤ b]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 2) trivial
  have hr0 : r ≠ 0 := fun h0 => by
    rw [h0, zero_sub, Ideal.mem_span_singleton] at hr
    omega
  exact Module.finrank_eq_zero_iff.2 fun a => ⟨r, hr0, hA a trivial⟩

/-- A connected closed oriented three-manifold without classes of degree one modulo two is a
rational homology sphere. -/
theorem isRationalHomologySphere_of_modTwo (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier]
    (hM : Subsingleton (singularCohomologyB (ZMod 2) M.carrier (ZMod 2) 1)) :
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier := by
  have : Module.Finite ℤ (singularCohomologyB ℤ M.carrier ℤ 1) :=
    M.finite_singularCohomologyB_of_pos (q := 1) (p := 0)
  -- every integral class is divisible by two
  have hdiv : ∀ a : singularCohomologyB ℤ M.carrier ℤ 1, ∃ b, a = b + b := fun a => by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    have hcast : ∀ (n : ℕ) (ψ : singularCochain M.carrier ℤ n),
        singularCoboundary (ZMod 2) M.carrier (ZMod 2) n (fun s => (ψ s : ZMod 2)) =
          fun s => ((singularCoboundary ℤ M.carrier ℤ n ψ s : ℤ) : ZMod 2) := fun n ψ =>
      funext fun s => by
        simp only [singularCoboundary_apply_eq_sum, Int.cast_sum, zsmul_eq_mul, Int.cast_mul,
          Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hφ : (fun s => ((φ.1 s : ℤ) : ZMod 2)) ∈
        singularCocyclesB (ZMod 2) M.carrier (ZMod 2) 1 := mem_singularCocycles_iff.2 (by
      rw [hcast, mem_singularCocycles_iff.1 φ.2]
      exact funext fun s => Int.cast_zero)
    obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
      (Subsingleton.elim (α := singularCohomologyB (ZMod 2) M.carrier (ZMod 2) 1)
        (Submodule.Quotient.mk ⟨_, hφ⟩) 0))
    choose ψ hψ using fun s => ZMod.intCast_surjective (η s)
    obtain rfl : (fun s => (ψ s : ZMod 2)) = η := funext hψ
    rw [hcast] at hη
    have hdvd : ∀ s, (2 : ℤ) ∣ φ.1 s - singularCoboundary ℤ M.carrier ℤ 0 ψ s := fun s =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (congrFun hη s)
    choose γ hγ using hdvd
    have hγ' : φ.1 - singularCoboundary ℤ M.carrier ℤ 0 ψ = (2 : ℤ) • γ := funext hγ
    have hγc : γ ∈ singularCocyclesB ℤ M.carrier ℤ 1 := mem_singularCocycles_iff.2 (by
      have h := congrArg (singularCoboundary ℤ M.carrier ℤ 1) hγ'
      rw [map_sub, mem_singularCocycles_iff.1 φ.2, singularCoboundary_sq_apply, sub_zero,
        map_zsmul] at h
      exact (smul_eq_zero.1 h.symm).resolve_left two_ne_zero)
    refine ⟨Submodule.Quotient.mk ⟨γ, hγc⟩, ?_⟩
    refine singularCohomologyB.mk_eq_mk_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨ψ, ?_⟩)
    show _ = φ.1 - (γ + γ)
    rw [← two_zsmul, ← hγ', sub_sub_cancel]
  have : Subsingleton (singularCohomologyB ℚ M.carrier ℚ 1) := by
    obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 3) M.carrier
    have := hn.finite_singularCohomologyB_rat 1
    exact Module.finrank_zero_iff.1
      ((finrank_singularCohomologyB_int_of_compactSpace (𝓡 3) M.carrier 0).symm.trans
        (finrank_eq_zero_of_forall_even hdiv))
  exact Manifold3.isRationalHomologySphere_of_subsingleton_singularCohomologyB_one

variable {Y₀ Y₁ : BordismB.ClosedOrientedManifold 3}

/-- Handles of index two and three are, read from the outgoing end, handles of index one and
two. -/
theorem hasHandlesIn_reverse {W : BordismB Y₀ Y₁} (h : HasHandlesIn W {2, 3}) :
    HasHandlesIn W.reverse {1, 2} := by
  obtain ⟨F, hF⟩ := hasHandlesIn_upsideDown h
  let F' : BordismB.AdaptedMorseFunction W.reverse :=
    { toFun := F.toFun
      contMDiff_toFun := F.contMDiff_toFun
      preimage_zero := F.preimage_zero
      preimage_one := F.preimage_one
      mem_Icc := F.mem_Icc
      nondegenerate := F.nondegenerate
      isInteriorPoint := F.isInteriorPoint
      injOn := F.injOn }
  exact ⟨F', hF⟩

open FurtherTheory.OddTheory in
/-- **The second piece of a gluing** has no homology in a degree in which neither the seam nor the
gluing has any. -/
theorem subsingleton_homology_right (K : Type) [CommRing K]
    {A B C : BordismB.ClosedOrientedManifold 3} {W₁ : BordismB A B} {W₂ : BordismB B C}
    {W : BordismB A C} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
    (h : W₁.IsGluing W₂ W j₁ j₂) (n : ℕ)
    [Subsingleton ((singularChainComplexB K B.carrier).homology n)]
    [Subsingleton ((singularChainComplexB K W.carrier).homology n)] :
    Subsingleton ((singularChainComplexB K W₂.carrier).homology n) := by
  have hd₁ : (range W₁.outCollar).DeformsInto (range W₁.outEnd) := by
    rw [← image_univ, show range W₁.outEnd =
      W₁.outCollar '' range fun y => (Manifold.halfLineMk 0, y) from range_comp W₁.outCollar _]
    exact (deformsInto_halfLine_zero B.carrier).image W₁.isOpenEmbedding_outCollar.isEmbedding
  have hd₂ : (range W₂.inCollar).DeformsInto (range W₂.inEnd) := by
    rw [← image_univ, show range W₂.inEnd =
      W₂.inCollar '' range fun y => (Manifold.halfLineMk 0, y) from range_comp W₂.inCollar _]
    exact (deformsInto_halfLine_zero B.carrier).image W₂.isOpenEmbedding_inCollar.isEmbedding
  have hMV := (SingularHomology.mayerVietoris_of_pieces (ModuleCat.of K (ULift.{0} K))
    (e₁ := ⟨j₁, h.continuous_left⟩) (e₂ := ⟨j₂, h.continuous_right⟩)
    (h.continuous_left.isClosedEmbedding h.injective_left)
    (h.continuous_right.isClosedEmbedding h.injective_right) h.range_union
    (s₁ := W₁.outEnd) (s₂ := W₂.inEnd)
    W₁.isClosedEmbedding_outCollar_zero.isEmbedding
    (fun p => (h.eq_iff _ _).2 ⟨p, rfl, rfl⟩)
    (fun x y hxy => by
      obtain ⟨p, hx, hy⟩ := (h.eq_iff x y).1 hxy
      exact ⟨p, hx.symm, hy.symm⟩)
    W₁.isOpenEmbedding_outCollar.isOpen_range W₂.isOpenEmbedding_inCollar.isOpen_range
    (range_subset_iff.2 fun y => ⟨(_, y), rfl⟩) (range_subset_iff.2 fun y => ⟨(_, y), rfl⟩) hd₁
    hd₂).1 n
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨z, -, hz⟩ := (hMV 0 v).1 (Subsingleton.elim
    (α := (singularChainComplexB K W.carrier).homology n) _ _)
  rw [← hz, Subsingleton.elim (α := (singularChainComplexB K B.carrier).homology n) z 0]
  exact map_zero _

/-- **The middle level of a homology cobordism.** -/
theorem exists_oneTwo_bordisms (h₀ : Manifold3.IsIntegralHomologySphere (𝓡 3) Y₀.carrier)
    (h₁ : Manifold3.IsIntegralHomologySphere (𝓡 3) Y₁.carrier)
    (h : Manifold.AreHomologyCobordant ℤ Y₀.orientation Y₁.orientation) :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (W₀ : BordismB Y₀ M) (W₁ : BordismB Y₁ M),
      ConnectedSpace M.carrier ∧ Subsingleton (singularCohomologyB (ZMod 2) M.carrier (ZMod 2) 1) ∧
        (HasHandlesIn W₀ {1, 2} ∧ ∀ k ∈ ({1, 2} : Set ℕ),
          Subsingleton ((singularChainComplexB (ZMod 2) W₀.carrier).homology k)) ∧
        HasHandlesIn W₁ {1, 2} ∧ ∀ k ∈ ({1, 2} : Set ℕ),
          Subsingleton ((singularChainComplexB (ZMod 2) W₁.carrier).homology k) := by
  obtain ⟨W, _, _, _, _, _, oW, j, hj, hiso⟩ := h
  obtain ⟨c, hc, hci, hc0, hrev⟩ := FloerTheory.CorrectionTermInvariance.exists_collar
    (M := Y₀) (N := Y₁) hj
  let V : BordismB Y₀ Y₁ :=
    FloerTheory.CorrectionTermInvariance.bordismOfCollar hj hc hci hc0 hrev
  have hc₀ := h₀.2.2.2.2.1
  have hc₁ := h₁.2.2.2.2.1
  have : LocallyPathConnectedSpace Y₀.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y₀.carrier
  have : PathConnectedSpace Y₀.carrier := pathConnectedSpace_iff_connectedSpace.2 hc₀
  have : PathConnectedSpace W := by
    refine TopCat.pathConnectedSpace_of_isIso_singularHomology₀ε ℤ W ?_
    have h := singularHomologyFunctor_map_singularHomology₀ε
      (TopCat.ofHom (j.comp ⟨Sum.inl, continuous_inl⟩)) (ModuleCat.of ℤ ℤ)
    have := (hiso 0).1
    have h' : IsIso ((TopCat.of Y₀.carrier).singularHomology₀ε (ModuleCat.of ℤ ℤ)) := inferInstance
    rw [← h] at h'
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ this h'
  have hW : ∀ k, Subsingleton ((singularChainComplexB ℤ Y₀.carrier).homology k) →
      Subsingleton ((singularChainComplexB ℤ W).homology k) := fun k hk => by
    have e := fun X : Type => fun _ : TopologicalSpace X =>
      singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ ℤ)
        (B := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv.symm k X
    have := (hiso k).1
    have h1 := @Equiv.subsingleton _ _ (e Y₀.carrier _).toEquiv hk
    have h2 := (asIso (((singularHomologyFunctor (ModuleCat ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (j.comp ⟨Sum.inl, continuous_inl⟩)))).toLinearEquiv.symm.toEquiv.subsingleton
    exact (e W _).symm.toEquiv.subsingleton
  have hY₁ : Subsingleton ((singularChainComplexB ℤ Y₀.carrier).homology 1) := h₀.2.2.2.2.2
  have hY₂ := subsingleton_homology_two h₀
  obtain ⟨hV₁, hV₂⟩ := subsingleton_singularCohomologyB_of_acyclic (X := W) (ZMod 2)
    (hW 1 hY₁) (hW 2 hY₂)
  have : ConnectedSpace V.carrier := inferInstanceAs (ConnectedSpace W)
  obtain ⟨M, W₀, W₁, k₀, k₁, hG, hM, hI₀, hI₁, -, hH₁, hk⟩ := exists_handle_cut_of_field (ZMod 2) V
    (subsingleton_singularCohomologyB_of_acyclic (ZMod 2) hY₁ hY₂).2 hV₁ (P := ∅) finite_empty
  have : Subsingleton (singularCohomologyB (ZMod 2) V.carrier (ZMod 2) 1) := hV₁
  have : Subsingleton (singularCohomologyB (ZMod 2) V.carrier (ZMod 2) 2) := hV₂
  have hH₂ : Subsingleton (singularCohomologyB (ZMod 2) W₀.carrier (ZMod 2) 2) := hk.2.subsingleton
  have hM₁ := subsingleton_singularCohomologyB_outEnd (ℓ := 2) W₀
  obtain ⟨μ, hμ⟩ := M.exists_isFundamentalCycle
  have hM₂ := subsingleton_singularCohomologyB_complement (ℓ := 2) hμ (p := 0) (q := 0) rfl
  refine ⟨M, W₀, W₁.reverse, hM, hM₁, ⟨hI₀, ?_⟩, hasHandlesIn_reverse hI₁, ?_⟩ <;>
    rintro k (rfl | rfl)
  · exact subsingleton_homology (ZMod 2) 1
  · exact subsingleton_homology (ZMod 2) 2
  · have := subsingleton_homology (ZMod 2) (A := M.carrier) 1
    have := subsingleton_homology (ZMod 2) (A := V.carrier) 1
    exact subsingleton_homology_right (ZMod 2) hG 1
  · have := subsingleton_homology (ZMod 2) (A := M.carrier) 2
    have := subsingleton_homology (ZMod 2) (A := V.carrier) 2
    exact subsingleton_homology_right (ZMod 2) hG 2

end FurtherProofs.InvolutiveCobordism

end
