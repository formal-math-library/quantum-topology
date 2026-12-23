/-
The mapping classes of a punctured surface in its markings.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.SurfaceGroup
import Canon.Lemmas.Surface.PunctureOrientation
import Canon.QuantumRep.SUn.MappingClassRep
import Canon.Surface.ExtensionAut

/-!
# Mapping classes and markings

In a marking of a punctured surface every mapping class that fixes the puncture induces an
automorphism of the extended surface group, up to conjugation.  Some marking sends the boundary of
an oriented disc about the puncture to the central generator.

## Main results

* `FurtherTheory.Faithful.Marking.exists_conj`: the automorphism is unique up to conjugation.
* `FurtherTheory.Faithful.Marking.exists_inducesExtensionAut`: it exists.
* `FurtherTheory.Faithful.Marking.exists_marking_disc`: markings that fit an oriented disc.
-/

open FlatConnection QuantumRep.SUn Surface Surface.PunctureMarking Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful.Marking

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} {Sg : ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
  {μ : PuncturedExtension p q ≃* SurfaceGroupExtension g}

/-- The identity class induces the identity. -/
theorem inducesExtensionAut_one : Mod.InducesExtensionAut Sg μ 1 1 :=
  map_one (Mod.extensionOuterAction Sg μ)

/-- Products of mapping classes induce the products. -/
theorem inducesExtensionAut_mul {φ ψ : Mod Sg.orientation ({p} : Set S)}
    {α β : SurfaceGroupExtension.centreAut g} (hφ : Mod.InducesExtensionAut Sg μ φ α)
    (hψ : Mod.InducesExtensionAut Sg μ ψ β) : Mod.InducesExtensionAut Sg μ (φ * ψ) (α * β) := by
  rw [Mod.InducesExtensionAut, map_mul, hφ, hψ]
  rfl

/-- Two automorphisms induced by one class differ by a conjugation. -/
theorem exists_conj {φ : Mod Sg.orientation ({p} : Set S)}
    {α β : SurfaceGroupExtension.centreAut g} (hα : Mod.InducesExtensionAut Sg μ φ α)
    (hβ : Mod.InducesExtensionAut Sg μ φ β) : ∃ x, β = innerCentreAut g x * α := by
  obtain ⟨x, hx⟩ := QuotientGroup.eq.1 (hα.symm.trans hβ)
  refine ⟨α.1 x, Subtype.ext (MulEquiv.ext fun y => ?_)⟩
  have h : α.1 (x * y * x⁻¹) = β.1 y :=
    (congrArg α.1 (DFunLike.congr_fun hx y)).trans (α.1.apply_symm_apply _)
  rw [← h, map_mul, map_mul, map_inv]
  rfl

/-- A marking over one of the closed surface lets every mapping class act: a diffeomorphism that
preserves the orientation at the puncture fixes the central generator. -/
theorem exists_inducesExtensionAut
    {m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)}}
    (hl : LiesOver μ m) (φ : Mod Sg.orientation ({p} : Set S)) :
    ∃ α : SurfaceGroupExtension.centreAut g, Mod.InducesExtensionAut Sg μ φ α := by
  induction φ using QuotientGroup.induction_on with
  | _ f =>
    have : PathConnectedSpace ({p}ᶜ : Set S) :=
      (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
    have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
    have hfp : (f : S ≃ₜ S) p = p := by
      have h : (f : S ≃ₜ S) '' ({p} : Set S) = {p} := f.2.2
      rwa [Set.image_singleton, Set.singleton_eq_singleton_iff] at h
    let γ := PathConnectedSpace.somePath (puncturedHomeo f q) q
    exact ⟨⟨_, congr_puncturedExtensionAut_centre hl Sg.orientation f.2.1.1.1
      (f.2.1.1.2.2 p) hfp (puncturedHomeo f) (fun _ => rfl) γ⟩, diffeoExtensionClass_eq Sg μ f γ⟩

/-- A change of the marking by `τ` conjugates the induced automorphisms by `τ`. -/
theorem inducesExtensionAut_trans (τ : MulAut (SurfaceGroupExtension g))
    {φ : Mod Sg.orientation ({p} : Set S)} {α β : SurfaceGroupExtension.centreAut g}
    (hβ : (β : MulAut (SurfaceGroupExtension g)) = τ * α * τ⁻¹)
    (hφ : Mod.InducesExtensionAut Sg μ φ α) :
    Mod.InducesExtensionAut Sg (μ.trans τ) φ β := by
  induction φ using QuotientGroup.induction_on with
  | _ f =>
    have : PathConnectedSpace ({p}ᶜ : Set S) :=
      (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
    let γ := PathConnectedSpace.somePath (puncturedHomeo f q) q
    set e := puncturedExtensionAut (puncturedHomeo f) f (fun _ => rfl) γ with he
    have hα : (QuotientGroup.mk (MulAut.congr μ e) : OuterMulAut (SurfaceGroupExtension g)) =
        QuotientGroup.mk (α : MulAut (SurfaceGroupExtension g)) :=
      (diffeoExtensionClass_eq Sg μ f γ).symm.trans hφ
    have hcongr : MulAut.congr (μ.trans τ) e = τ * MulAut.congr μ e * τ⁻¹ :=
      MulEquiv.ext fun x => rfl
    change diffeoExtensionClass Sg (μ.trans τ) f = _
    rw [diffeoExtensionClass_eq Sg (μ.trans τ) f γ, ← he, hcongr, hβ, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hα]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- The loops that die in the closed surface become powers of the loop round the puncture. -/
theorem mk_mem_zpowers [T2Space S] [PathConnectedSpace ({p}ᶜ : Set S)]
    {D : EuclideanSpace ℝ (Fin 2) → S} (hD : IsOpenEmbedding D) (h0 : D 0 = p)
    (c : C(Circle, ({p}ᶜ : Set S))) (hc : ∀ z, (c z : S) = D (circlePlane z))
    (δ : Path (c 1) q) {z : FundamentalGroup.Concat ({p}ᶜ : Set S) q}
    (hz : z ∈ punctureKernel p q) : (QuotientGroup.mk z : PuncturedExtension p q) ∈
      Subgroup.zpowers (QuotientGroup.mk (loopClass c δ) : PuncturedExtension p q) := by
  have hK := punctureKernel_eq_normalClosure hD h0 c hc δ
  have hl : loopClass c δ ∈ punctureKernel p q := hK ▸ Subgroup.subset_normalClosure rfl
  have hcen : (QuotientGroup.mk (loopClass c δ) : PuncturedExtension p q) ∈ Subgroup.center _ := by
    refine Subgroup.mem_center_iff.2 fun x => ?_
    induction x using QuotientGroup.induction_on with
    | H y =>
      rw [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_def, ← QuotientGroup.mk_inv,
        ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, ← commutatorElement_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hl
  set w : PuncturedExtension p q := QuotientGroup.mk (loopClass c δ) with hw
  have : (Subgroup.zpowers w).Normal := ⟨fun v hv x => by
    rwa [Subgroup.mem_center_iff.1 (Subgroup.zpowers_le.2 hcen hv) x, mul_inv_cancel_right]⟩
  rw [hK] at hz
  exact Subgroup.normalClosure_le_normal
    (N := (Subgroup.zpowers w).comap (QuotientGroup.mk' _))
    (Set.singleton_subset_iff.2 (Subgroup.mem_zpowers w)) hz

/-- **Some marking fits an oriented disc**: it sends the anticlockwise boundary of a disc about the
puncture to the central generator. -/
theorem exists_marking_disc (Sg : ClosedOriented S g) (hg : 0 < g) (p : S) (q : ({p}ᶜ : Set S)) :
    ∃ (μ : PuncturedExtension p q ≃* SurfaceGroupExtension g)
      (D : EuclideanSpace ℝ (Fin 2) → S) (c : C(Circle, ({p}ᶜ : Set S))) (δ : Path (c 1) q),
      IsOpenEmbedding D ∧ D 0 = p ∧
        (Manifold.Orientation.euclidean 2).PreservesAt Sg.orientation D 0 ∧
        (∀ z, (c z : S) = D (circlePlane z)) ∧
        μ (QuotientGroup.mk (loopClass c δ)) = SurfaceGroupExtension.centre g := by
  have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
  have : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  obtain ⟨D, c, hD, h0, ho, hc⟩ := exists_preservesAt_disc Sg.orientation p
  let δ := PathConnectedSpace.somePath (c 1) q
  obtain ⟨μ, m, hl⟩ := exists_liesOver hg Sg.isOfType p q
  have hz : loopClass c δ ∈ punctureKernel p q :=
    punctureKernel_eq_normalClosure hD h0 c hc δ ▸ Subgroup.subset_normalClosure rfl
  set z : PuncturedExtension p q := QuotientGroup.mk (loopClass c δ)
  obtain ⟨j, hj⟩ : ∃ j : ℤ, SurfaceGroupExtension.centre g ^ j = μ z := by
    rw [← Subgroup.mem_zpowers_iff, ← ker_toSurfaceGroup, MonoidHom.mem_ker]
    refine (hl _).trans ?_
    rw [mem_punctureKernel.1 hz]
    exact map_one m
  obtain ⟨i, hi⟩ : ∃ i : ℤ, μ z ^ i = SurfaceGroupExtension.centre g := by
    obtain ⟨w, hw⟩ := μ.surjective (SurfaceGroupExtension.centre g)
    induction w using QuotientGroup.induction_on with
    | _ y =>
      have hy : y ∈ punctureKernel p q := by
        refine mem_punctureKernel.2 (m.map_eq_one_iff.1 ((hl y).symm.trans ?_))
        rw [hw, toSurfaceGroup_centre]
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (mk_mem_zpowers hD h0 c hc δ hy)
      exact ⟨i, by rw [← map_zpow, hi, hw]⟩
  have hij : j * i = 1 := centre_zpow_injective g hg (by
    dsimp only
    rw [zpow_mul, hj, hi, zpow_one])
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hij with rfl | rfl
  · exact ⟨μ, D, c, δ, hD, h0, ho, hc, by rw [zpow_one] at hj; exact hj.symm⟩
  · obtain ⟨τ, hτ⟩ := exists_centre_inv g
    refine ⟨μ.trans τ, D, c, δ, hD, h0, ho, hc, ?_⟩
    rw [zpow_neg_one] at hj
    rw [MulEquiv.trans_apply, ← hj, map_inv, hτ, inv_inv]

end FurtherTheory.Faithful.Marking

end
