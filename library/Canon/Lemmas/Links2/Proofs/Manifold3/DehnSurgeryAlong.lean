/-
Dehn surgery along an embedded solid torus: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Knot.HalvedTube
import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Lemmas.Manifold3.SolidTorusSurgeryHomeomorph
import Canon.Manifold3.DehnSurgeryAlong
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.SmoothTube
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior

/-!
# Dehn surgery along a solid torus: the two notions agree

`Canon.IsDehnSurgery τ s N` takes a tube `τ`, that is a solid torus with an open collar, in any
space, and a slope `s` given as an isotopy class of curves on the torus.  The official
`Manifold3.IsDehnSurgeryAlong ν p q W` takes an embedded solid torus with open interior whose
exterior is a 3-manifold, and a slope given by two coprime integers.

## Main results

* `Published2.Links.DehnSurgery.isDehnFilling_ofCoprime_iff`: the Dehn fillings of a 3-manifold
  along parametrised tori of its boundary agree.
* `Published2.Links.DehnSurgery.isDehnSurgeryAlong_iff`: along a tube of a Hausdorff space the
  official surgery is that of the proofs together with the condition that the exterior is a
  3-manifold.
* `Published2.Links.DehnSurgery.isDehnSurgery_iff`: in a 3-manifold the surgeries of the proofs, for
  all slopes, are the official surgeries along tubes, for all pairs of coprime integers.
* `Published2.Links.DehnSurgery.isDehnSurgeryAlong_iff_shrink`: an official surgery along a solid
  torus without a collar is a surgery of the proofs along the solid torus of half the thickness.
-/

open Set Metric Topology

noncomputable section

namespace Published2.Links.DehnSurgery

section Filling

variable {ι M N : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]

/-- Dehn filling of a 3-manifold along parametrised tori in its boundary, with slopes `p μ + q λ`:
the notion of the proofs, which takes slopes as isotopy classes of curves, is the official one,
which takes the curves themselves. -/
theorem isDehnFilling_ofCoprime_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    {e : ι → Canon.Torus → M} (he : ∀ i, IsEmbedding (e i))
    (hb : ∀ i, range (e i) ⊆ TopManifold.boundary 3 M) {p q : ι → ℤ}
    (hpq : ∀ i, IsCoprime (p i) (q i)) :
    Canon.IsDehnFilling e (fun i => Canon.Slope.ofCoprime (p i) (q i) (hpq i)) N ↔
      Manifold3.IsDehnFilling M (fun i => range (e i))
        (fun i u => e i (Canon.torusCurve (p i) (q i) u)) N := by
  constructor
  · rintro ⟨j, h, hf⟩
    obtain ⟨g, hg⟩ := hf.exists_isDehnFillingGluing
    exact hg.isDehnFilling_of_subset_boundary hM hb
  · rintro ⟨-, -, j, g, hg⟩
    exact ⟨j, _, hg.isDehnFillingBy he (fun _ => rfl) (fun _ _ => rfl)
      fun i => Canon.Slope.ofCoprime_isRepresentedBy (hpq i) rfl⟩

/-- Dehn fillings do not depend on the name of the single torus along which one fills. -/
theorem isDehnFilling_fin_one_iff {T : Set M} {c : Circle → M} :
    Manifold3.IsDehnFilling M (fun _ : Fin 1 => T) (fun _ => c) N ↔
      Manifold3.IsDehnFilling M (fun _ : Unit => T) (fun _ => c) N := by
  constructor
  · rintro ⟨hM, hT, j, g, hj, hg, -, hcov, hint, hbd, hmer⟩
    refine ⟨hM, fun _ => hT 0, j, fun _ => g 0, hj, fun _ => hg 0,
      fun i k hik => (hik (Subsingleton.elim i k)).elim, ?_, fun _ => hint 0, fun _ => hbd 0,
      fun _ => hmer 0⟩
    rwa [iUnion_const, ← show (⋃ i, range (g i)) = range (g 0) from iSup_unique _]
  · rintro ⟨hM, hT, j, g, hj, hg, -, hcov, hint, hbd, hmer⟩
    refine ⟨hM, fun _ => hT (), j, fun _ => g (), hj, fun _ => hg (),
      fun i k hik => (hik (Subsingleton.elim i k)).elim, ?_, fun _ => hint (), fun _ => hbd (),
      fun _ => hmer ()⟩
    rwa [iUnion_const, ← show (⋃ i, range (g i)) = range (g ()) from iSup_unique _]

end Filling

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] {τ : Canon.SolidTorus → X}
  {p q : ℤ}

/-- The image of the open solid torus under a tube is open. -/
theorem isOpen_image_openPart (hτ : Canon.IsTube τ) : IsOpen (τ '' {x | ‖(x.2 : ℂ)‖ < 1}) := by
  obtain ⟨f, hf, hfτ⟩ := hτ
  have h : τ '' {x | ‖(x.2 : ℂ)‖ < 1} = f '' {x | ‖x.2‖ < 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x.1, x.2), hx, (hfτ x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x.1, ⟨x.2, mem_closedBall_zero_iff.2 (le_of_lt hx)⟩), hx, hfτ _⟩
  rw [h]
  exact hf.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)

/-- A tube is the restriction to half the thickness of another tube. -/
theorem exists_isTube_comp_solidTorusShrink (hτ : Canon.IsTube τ) :
    ∃ ν : Canon.SolidTorus → X, Canon.IsTube ν ∧ τ = ν ∘ Manifold3.solidTorusShrink := by
  obtain ⟨f, hf, hfτ⟩ := hτ
  refine ⟨fun x => f (x.1, 2 * (x.2 : ℂ)), ⟨fun x => f (x.1, 2 * x.2), hf.comp
    (IsOpenEmbedding.id.prodMap (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).isOpenEmbedding),
    fun _ => rfl⟩, funext fun x => ?_⟩
  rw [hfτ]
  exact congrArg (fun w => f (x.1, w)) (mul_div_cancel₀ (x.2 : ℂ) two_ne_zero).symm

/-- The boundary torus of a tube is embedded in the exterior. -/
theorem isEmbedding_boundaryTorus (hτ : Canon.IsTube τ) :
    IsEmbedding (hτ.isTubeFamily.boundaryTorus ()) :=
  IsEmbedding.of_comp ((hτ.isEmbedding.continuous.comp
    Canon.SolidTorus.continuous_boundaryMap).subtype_mk _) continuous_subtype_val
    (hτ.isEmbedding.comp (Canon.SolidTorus.continuous_boundaryMap.isClosedEmbedding
      Canon.SolidTorus.boundaryMap_injective).isEmbedding)

/-- The boundary torus of a tube, in the exterior, is the image of the boundary torus. -/
theorem range_boundaryTorus (hτ : Canon.IsTube τ) :
    range (hτ.isTubeFamily.boundaryTorus ()) =
      Subtype.val ⁻¹' (τ '' {x | ‖(x.2 : ℂ)‖ = 1}) := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, Circle.norm_coe t.2, rfl⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨(x.1, ⟨x.2, mem_sphere_zero_iff_norm.2 hx⟩), Subtype.ext hy⟩

omit [TopologicalSpace X] in
/-- The exterior of a tube is the complement of the image of the open solid torus. -/
theorem knotExterior_eq (τ : Canon.SolidTorus → X) :
    Canon.knotExterior τ = (τ '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ :=
  congrArg compl (iUnion_const _)

/-- In a Hausdorff space the boundary torus of a tube lies in the boundary of the exterior. -/
theorem range_boundaryTorus_subset_boundary [T2Space X] (hτ : Canon.IsTube τ) :
    range (hτ.isTubeFamily.boundaryTorus ()) ⊆
      TopManifold.boundary 3 ↥(Canon.knotExterior τ) := by
  have h : ∀ A : Set X, A = (τ '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ →
      Subtype.val ⁻¹' (τ '' {x | ‖(x.2 : ℂ)‖ = 1}) ⊆ TopManifold.boundary 3 ↥A := by
    obtain ⟨ν, hν, rfl⟩ := exists_isTube_comp_solidTorusShrink hτ
    rintro _ rfl
    exact Manifold3.preimage_image_comp_solidTorusShrink_subset_boundary hν.isEmbedding
      (isOpen_image_openPart hν)
  rw [range_boundaryTorus hτ]
  exact h _ (knotExterior_eq τ)

/-- **Dehn surgery along a tube of a Hausdorff space.**  The official notion is the one of the
proofs together with the condition that the exterior of the tube is a 3-manifold. -/
theorem isDehnSurgeryAlong_iff [T2Space X] (hτ : Canon.IsTube τ) (hpq : IsCoprime p q) :
    Manifold3.IsDehnSurgeryAlong τ p q N ↔
      TopManifold.IsTopologicalManifold 3 ↥(Canon.knotExterior τ) ∧
        Canon.IsDehnSurgery τ (Canon.Slope.ofCoprime p q hpq) N := by
  have key : ∀ c : Circle → ↥(τ '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : X) = τ (Manifold3.IsDehnSurgeryAlong.slope p q u)) →
      (Manifold3.IsDehnFilling ↥(τ '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 => Subtype.val ⁻¹' (τ '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) N ↔
        Manifold3.IsDehnFilling ↥(Canon.knotExterior τ)
          (fun _ : Unit => range (hτ.isTubeFamily.boundaryTorus ()))
          (fun _ u => hτ.isTubeFamily.boundaryTorus () (Canon.torusCurve p q u)) N) := by
    intro c hc
    rw [range_boundaryTorus hτ, ← isDehnFilling_fin_one_iff]
    exact Manifold3.isDehnFilling_subtype_congr (knotExterior_eq τ).symm _ _ _
      (fun _ u => hc u) N
  constructor
  · rintro ⟨-, -, -, c, hc, hf⟩
    have hf' := (key c hc).1 hf
    exact ⟨hf'.1, hτ.isTubeFamily, (isDehnFilling_ofCoprime_iff hf'.1
      (fun _ => isEmbedding_boundaryTorus hτ) (fun _ => range_boundaryTorus_subset_boundary hτ)
      fun _ => hpq).2 hf'⟩
  · rintro ⟨hM, h, hf⟩
    refine ⟨hτ.isEmbedding, isOpen_image_openPart hτ, hpq, fun u =>
      ⟨τ (Manifold3.IsDehnSurgeryAlong.slope p q u),
        Manifold3.apply_mem_compl_image_of_norm_eq_one hτ.isEmbedding.injective
          (Circle.norm_coe (u ^ p))⟩, fun _ => rfl, (key _ fun _ => rfl).2 ?_⟩
    exact (isDehnFilling_ofCoprime_iff hM (fun _ => isEmbedding_boundaryTorus hτ)
      (fun _ => range_boundaryTorus_subset_boundary hτ) fun _ => hpq).1 hf

/-- In a 3-manifold the exterior of a tube is a 3-manifold. -/
theorem isTopologicalManifold_knotExterior (hX : TopManifold.IsTopologicalManifold 3 X)
    (hτ : Canon.IsTube τ) : TopManifold.IsTopologicalManifold 3 ↥(Canon.knotExterior τ) := by
  obtain ⟨ν, hν, rfl⟩ := exists_isTube_comp_solidTorusShrink hτ
  rw [knotExterior_eq]
  exact Manifold3.isTopologicalManifold_compl_image_comp_solidTorusShrink hX hν.isEmbedding
    (isOpen_image_openPart hν)

/-- **Dehn surgery along a tube of a 3-manifold** with slope `p μ + q λ`: the two notions agree. -/
theorem isDehnSurgery_ofCoprime_iff (hX : TopManifold.IsTopologicalManifold 3 X)
    (hτ : Canon.IsTube τ) (hpq : IsCoprime p q) :
    Canon.IsDehnSurgery τ (Canon.Slope.ofCoprime p q hpq) N ↔
      Manifold3.IsDehnSurgeryAlong τ p q N := by
  have := hX.t2Space
  rw [isDehnSurgeryAlong_iff hτ hpq, and_iff_right (isTopologicalManifold_knotExterior hX hτ)]

/-- Every slope on the torus is that of some curve `p μ + q λ`. -/
theorem exists_eq_ofCoprime (s : Canon.Slope) :
    ∃ (p q : ℤ) (h : IsCoprime p q), s = Canon.Slope.ofCoprime p q h := by
  obtain ⟨r, rfl⟩ := s.exists_eq_ofRat
  induction r using OnePoint.rec with
  | infty => exact ⟨1, 0, isCoprime_one_left, rfl⟩
  | coe r => exact ⟨r.num, r.den, Rat.isCoprime_num_den r, rfl⟩

/-- **The surgeries of the proofs are the official surgeries along tubes.**  In a 3-manifold `N` is
the result of surgery along `τ` with the slope `s`, in the sense of the proofs, exactly if `τ` is a
tube, `s` is the slope of a curve `p μ + q λ`, and `N` is the result of the official surgery with
the integers `p` and `q`. -/
theorem isDehnSurgery_iff (hX : TopManifold.IsTopologicalManifold 3 X) {s : Canon.Slope} :
    Canon.IsDehnSurgery τ s N ↔
      Canon.IsTube τ ∧ ∃ (p q : ℤ) (h : IsCoprime p q), s = Canon.Slope.ofCoprime p q h ∧
        Manifold3.IsDehnSurgeryAlong τ p q N := by
  constructor
  · intro h
    have hτ : Canon.IsTube τ := h.choose.isTube ()
    obtain ⟨p, q, hpq, rfl⟩ := exists_eq_ofCoprime s
    exact ⟨hτ, p, q, hpq, rfl, (isDehnSurgery_ofCoprime_iff hX hτ hpq).1 h⟩
  · rintro ⟨hτ, p, q, hpq, rfl, h⟩
    exact (isDehnSurgery_ofCoprime_iff hX hτ hpq).2 h

/-- **Solid tori without a collar.**  Let `ν` embed the solid torus in a 3-manifold with open
interior, such that the exterior is a 3-manifold with the image of the boundary torus in its
boundary.  The results of the official surgery along `ν` are those of the surgery of the proofs
along the solid torus of half the thickness, which is a tube. -/
theorem isDehnSurgeryAlong_iff_shrink (hX : TopManifold.IsTopologicalManifold 3 X)
    {ν : Circle × closedBall (0 : ℂ) 1 → X} (hν : IsEmbedding ν)
    (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1}))
    (hN : TopManifold.IsTopologicalManifold 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ)
    (hbd : Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) ⊆
      TopManifold.boundary 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) (hpq : IsCoprime p q) :
    Manifold3.IsDehnSurgeryAlong ν p q N ↔
      Canon.IsDehnSurgery (ν ∘ Manifold3.solidTorusShrink) (Canon.Slope.ofCoprime p q hpq) N := by
  have hτ := Knot.isTubeBridge_comp_solidTorusShrink hν hopen
  rw [isDehnSurgery_ofCoprime_iff hX hτ hpq]
  have h := Manifold3.exists_isDehnFilling_compl_image_shrink_iff hX hν hopen hN hbd p q N
  constructor
  · rintro ⟨-, -, -, hf⟩
    exact ⟨hτ.isEmbedding, isOpen_image_openPart hτ, hpq, h.2 hf⟩
  · rintro ⟨-, -, -, hf⟩
    exact ⟨hν, hopen, hpq, h.1 hf⟩

end Published2.Links.DehnSurgery
