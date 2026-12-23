/-
Standard generators of a closed surface group, lifted to the surface without a point.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SurfaceAutomorphism.Hyperbolic
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SurfaceAutomorphism.Torus
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.PunctureGroup
import Canon.Lemmas.Surface.StandardGroup

/-!
# Generators of a surface group lifted to the punctured surface

Standard generators of the fundamental group of a closed orientable surface are the images of free
generators of the group of the surface without a point, in which the surface relator is the loop
around the point.

For one disc and one choice of generators this comes from the model with bands.  Any other choice
differs from it by an automorphism of the surface group, which is induced by a homeomorphism up to
an inner automorphism.

## Main results

* `FurtherTheory.LagrangianFloer.exists_puncturedGenerators`
-/

open Set Metric Topology FundamentalGroup
open Surface hiding standard

noncomputable section

namespace FurtherTheory.LagrangianFloer

universe u v

variable {S : Type u} [TopologicalSpace S] {T : Type v} [TopologicalSpace T] {g : ℕ} {s₀ : S}

/-- The homomorphism `φ` from a free group lifts to an isomorphism with the group of the surface
without the centre of a disc, in which the surface relator is the loop around the disc. -/
def HasPuncturedLift (φ : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S s₀) : Prop :=
  ∃ (f : ℂ → S) (h₀ : s₀ ∈ ({f 0}ᶜ : Set S))
    (ψ : FreeGroup (Fin g ⊕ Fin g) ≃* FundamentalGroup ({f 0}ᶜ : Set S) ⟨s₀, h₀⟩)
    (m : C(Circle, ({f 0}ᶜ : Set S))), IsOpenEmbedding f ∧
    (∀ u, (m u : S) = f (star (u : ℂ))) ∧
    (∀ y, map (⟨Subtype.val, continuous_subtype_val⟩ : C(({f 0}ᶜ : Set S), S)) ⟨s₀, h₀⟩ (ψ y) =
      φ y) ∧
    RepresentsLoop (ψ (surfaceRelator g)) m

/-- A homeomorphism induces an isomorphism of fundamental groups, base points equal up to a
proof. -/
private theorem bijective_mapOfEq (F : S ≃ₜ T) {t₀ : T} (hF : F s₀ = t₀) :
    Function.Bijective (mapOfEq (F : C(S, T)) hF) := by
  subst hF
  exact (funext fun p => mapOfEq_rfl_apply (F : C(S, T)) p :
    ⇑(mapOfEq (F : C(S, T)) rfl) = map (F : C(S, T)) s₀) ▸ map_homeomorph_bijective F s₀

/-- Lifts are carried along by homeomorphisms. -/
theorem HasPuncturedLift.comp_mapOfEq {φ : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S s₀}
    (h : HasPuncturedLift φ) (F : S ≃ₜ T) {t₀ : T} (hF : F s₀ = t₀) :
    HasPuncturedLift ((mapOfEq (F : C(S, T)) hF).comp φ) := by
  subst hF
  obtain ⟨f, h₀, ψ, m, hf, hm, hψ, hr⟩ := h
  let H : ({f 0}ᶜ : Set S) ≃ₜ ({F (f 0)}ᶜ : Set T) :=
    F.subtype fun x => not_congr F.injective.eq_iff.symm
  let H' : C(({f 0}ᶜ : Set S), ({(F ∘ f) 0}ᶜ : Set T)) := (H : C(_, ({F (f 0)}ᶜ : Set T)))
  refine ⟨F ∘ f, (H ⟨s₀, h₀⟩).2, ψ.trans (MulEquiv.ofBijective (map H' ⟨s₀, h₀⟩)
    (map_homeomorph_bijective H ⟨s₀, h₀⟩)), H'.comp m, F.isOpenEmbedding.comp hf,
    fun u => congrArg F (hm u), fun y => ?_, hr.map H'⟩
  rw [MonoidHom.comp_apply, mapOfEq_rfl_apply, ← hψ]
  exact (map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(({(F ∘ f) 0}ᶜ : Set T), T))
    H' ⟨s₀, h₀⟩ (ψ y)).symm.trans (map_comp_apply (F : C(S, T))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(({f 0}ᶜ : Set S), S)) ⟨s₀, h₀⟩ (ψ y))

/-- A surjective homomorphism lifts when a conjugate of it does. -/
theorem HasPuncturedLift.of_conj {φ : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S s₀}
    {b : FundamentalGroup S s₀} (h : HasPuncturedLift ((MulAut.conj b).toMonoidHom.comp φ))
    (hφ : Function.Surjective φ) : HasPuncturedLift φ := by
  obtain ⟨f, h₀, ψ, m, hf, hm, hψ, hr⟩ := h
  obtain ⟨y, rfl⟩ := hφ b
  have hψ' : ∀ z, map (⟨Subtype.val, continuous_subtype_val⟩ : C(({f 0}ᶜ : Set S), S)) ⟨s₀, h₀⟩
      (ψ z) = φ y * φ z * (φ y)⁻¹ := hψ
  refine ⟨f, h₀, ψ.trans (MulAut.conj (ψ y)⁻¹), m, hf, hm, fun z => ?_, hr.conj _⟩
  rw [MulEquiv.trans_apply, MulAut.conj_apply, inv_inv, map_mul, map_mul, map_inv, hψ', hψ']
  group

/-- Standard generators of the model surface of positive genus, at one base point, lift. -/
theorem exists_hasPuncturedLift_standard (hg : 0 < g) :
    ∃ (q : Surface.standard g)
      (e : FundamentalGroup (Surface.standard g) q ≃* PresentedGroup {surfaceRelator g}),
      HasPuncturedLift (e.symm.toMonoidHom.comp (PresentedGroup.mk {surfaceRelator g})) := by
  classical
  obtain ⟨D, Hh, hD, -, hH⟩ := (BandModel.isMarked_carrier hg).exists_homeomorph_compl_discs
  have hset : (⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = D 0 '' ball 0 1 := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      rwa [show j = 0 from Fin.ext (by omega)] at hj
    · exact fun h => ⟨0, h⟩
  have hmem : ∀ z : Circle, D 0 (circlePlane z) ∈
      (⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
    intro z
    rw [hset]
    rintro ⟨v, hv, hvz⟩
    rw [(hD 0).injective hvz, mem_ball_zero_iff, norm_circlePlane] at hv
    exact lt_irrefl _ hv
  let ι : C(↥(BandModel.carrier g), Surface.standard g) :=
    ⟨fun a => (Hh a : Surface.standard g), by fun_prop⟩
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp Hh.isEmbedding
  have hrange : range ι = (D 0 '' ball 0 1)ᶜ := by
    rw [← hset]
    ext x
    exact ⟨by rintro ⟨a, rfl⟩; exact (Hh a).2, fun hx => ⟨Hh.symm ⟨x, hx⟩, by simp [ι]⟩⟩
  let c : C(Circle, ↥(BandModel.carrier g)) :=
    ⟨fun z => Hh.symm ⟨D 0 (circlePlane z), hmem z⟩,
      Hh.symm.continuous.comp (Continuous.subtype_mk
        ((hD 0).continuous.comp continuous_circlePlane) _)⟩
  have hc : ∀ z, ι (c z) = D 0 (circlePlane z) := fun z => by simp [ι, c]
  obtain ⟨ψ, hψ⟩ := BandModel.exists_mulEquiv_circleLoop hg c fun i hi s => by
    have hs : (BandModel.chain g)[i] s ∈ BandModel.carrier g :=
      (BandModel.isMarked_carrier hg).subset _ (List.getElem_mem hi) ⟨s, rfl⟩
    have h2 : c (Circle.exp (2 * Real.pi * ((i + s) / (BandModel.chain g).length))) =
        ⟨(BandModel.chain g)[i] s, hs⟩ := by
      show Hh.symm ⟨D 0 (circlePlane _), hmem _⟩ = _
      rw [Homeomorph.symm_apply_eq]
      refine Subtype.ext ?_
      rw [hH i hi s hs, mul_div_assoc]
    rw [h2]
  -- the isomorphism with the presented group
  have : PathConnectedSpace ↥(BandModel.carrier g) :=
    isPathConnected_iff_pathConnectedSpace.1 (BandModel.isPathConnected_carrier g)
  obtain ⟨hkill, hfill⟩ := existsUnique_monoidHom_of_compl_disc (D 0) (hD 0) ι hι hrange c hc
    (circleLoop c) fun _ => rfl
  have key := exists_mulEquiv_presentedGroup_of_existsUnique ψ (map ι (c 1))
    (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) hkill
    (fun f hf => (hfill f hf).exists) fun Ψ₁ Ψ₂ h =>
      (hfill (Ψ₂.comp (map ι (c 1))) (by rw [MonoidHom.comp_apply, hkill]; exact map_one Ψ₂)).unique
        h rfl
  rw [hψ] at key
  obtain ⟨e, he⟩ := key
  -- the disc, run through in the other direction
  let r : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Complex.conjLIE.trans Complex.orthonormalBasisOneI.repr).toHomeomorph
  have hr : ∀ u : Circle, r (star (u : ℂ)) = circlePlane u := fun u => by
    ext i
    fin_cases i <;> simp [r, circlePlane]
  have hr0 : r 0 = 0 := by simp [r]
  have hf0 : (D 0 ∘ r) 0 = D 0 0 := congrArg (D 0) hr0
  have hne : ∀ a, ι a ∈ ({(D 0 ∘ r) 0}ᶜ : Set (Surface.standard g)) := fun a e => by
    have h : ι a ∈ range ι := ⟨a, rfl⟩
    rw [hrange] at h
    exact h ⟨0, mem_ball_self one_pos, (hf0.symm.trans e.symm)⟩
  let ι' : C(↥(BandModel.carrier g), ({(D 0 ∘ r) 0}ᶜ : Set (Surface.standard g))) :=
    ⟨fun a => ⟨ι a, hne a⟩, ι.continuous.subtype_mk _⟩
  have hbij : ∀ (p : Surface.standard g) (_ : D 0 0 = p) (k : C(↥(BandModel.carrier g),
      ({p}ᶜ : Set (Surface.standard g)))), (∀ a, (k a : Surface.standard g) = ι a) →
      Function.Bijective (map k (c 1)) := by
    rintro _ rfl k hk
    have hk' : (fun a => (k a : Surface.standard g)) = ι := funext hk
    exact PunctureGroup.bijective_map_compl_disc (hD 0) k (hk' ▸ hι) (hk' ▸ hrange) (c 1)
  refine ⟨ι (c 1), e, D 0 ∘ r, hne _, ψ.symm.trans (MulEquiv.ofBijective _
    (hbij _ hf0.symm ι' fun _ => rfl)), ι'.comp c,
    (hD 0).comp r.isOpenEmbedding, fun u => (hc u).trans (congrArg (D 0) (hr u).symm),
    fun y => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := ψ.surjective y
    rw [MonoidHom.comp_apply, ← he, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    exact (map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ :
      C(({(D 0 ∘ r) 0}ᶜ : Set (Surface.standard g)), Surface.standard g)) ι' (c 1) y).symm.trans
      (e.symm_apply_apply _).symm
  · rw [← hψ]
    change RepresentsLoop (map ι' (c 1) (ψ.symm (ψ _))) _
    rw [MulEquiv.symm_apply_apply]
    exact (representsLoop_circleClass c).map ι'

/-- The sphere without a point is simply connected. -/
private theorem simplyConnectedSpace_compl_singleton_sphere
    (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    SimplyConnectedSpace ({w}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let e : ({w}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.setCongr (stereographic'_source (n := 2) w).symm).trans
      ((stereographic' 2 w).toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target w)).trans (Homeomorph.Set.univ _)))
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- **Lifted generators.** Standard generators of the fundamental group of a closed orientable
surface are images of free generators of the group of the surface without a point, in which the
surface relator is the loop around the point. -/
theorem exists_puncturedGenerators (hS : Surface.IsOfType S g 0 0) (s₀ : S)
    (φ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
      FundamentalGroup S s₀) :
    ∃ (f : ℂ → S) (h₀ : s₀ ∈ ({f 0}ᶜ : Set S))
      (ψ : FreeGroup (Fin g ⊕ Fin g) ≃* FundamentalGroup ({f 0}ᶜ : Set S) ⟨s₀, h₀⟩)
      (m : C(Circle, ({f 0}ᶜ : Set S))), IsOpenEmbedding f ∧
      (∀ u, (m u : S) = f (star (u : ℂ))) ∧
      (∀ s, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({f 0}ᶜ : Set S), S))
        ⟨s₀, h₀⟩ (ψ (.of s)) = φ (.of s)) ∧
      FundamentalGroup.RepresentsLoop (ψ (Surface.surfaceRelator g)) m := by
  have hS' := hS
  obtain ⟨D₀, P, -, -, -, hP, ⟨e₀⟩⟩ := hS'
  obtain rfl := Finset.card_eq_zero.1 hP
  let e : S ≃ₜ Surface.standard g :=
    e₀.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · -- the sphere
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    let e' : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      e.trans (Homeomorph.setCongr standard_zero_eq_sphere)
    let f : ℂ → S := fun z =>
      e'.symm ((stereographic' 2 (e' s₀)).symm (Complex.orthonormalBasisOneI.repr z))
    have hf : IsOpenEmbedding f := e'.symm.isOpenEmbedding.comp
      (((stereographic' 2 (e' s₀)).symm.isOpenEmbedding (stereographic'_target _)).comp
        Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding)
    have h₀ : s₀ ∈ ({f 0}ᶜ : Set S) := fun h => by
      have h1 := (stereographic' 2 (e' s₀)).map_target
        (x := Complex.orthonormalBasisOneI.repr 0) (by rw [stereographic'_target]; trivial)
      rw [stereographic'_source] at h1
      exact h1 ((e'.symm_apply_eq.1 (mem_singleton_iff.1 h).symm))
    have : SimplyConnectedSpace ({f 0}ᶜ : Set S) := by
      have := simplyConnectedSpace_compl_singleton_sphere (e' (f 0))
      exact (e'.subtype (p := (· ∈ ({f 0}ᶜ : Set S))) (q := (· ∈ ({e' (f 0)}ᶜ : Set _)))
        fun x => not_congr e'.injective.eq_iff.symm).toHomotopyEquiv.simplyConnectedSpace
    let m : C(Circle, ({f 0}ᶜ : Set S)) :=
      ⟨fun u => ⟨f (star (u : ℂ)), fun h => by simpa using hf.injective h⟩,
        (hf.continuous.comp (by fun_prop)).subtype_mk _⟩
    obtain ⟨a, ha⟩ := exists_representsLoop (⟨s₀, h₀⟩ : ({f 0}ᶜ : Set S)) m
    have : Unique (FundamentalGroup ({f 0}ᶜ : Set S) ⟨s₀, h₀⟩) := uniqueOfSubsingleton 1
    exact ⟨f, h₀, MulEquiv.ofUnique, m, hf, fun _ => rfl, fun s => s.elim (Fin.elim0 ·)
      (Fin.elim0 ·), by rwa [Subsingleton.elim (MulEquiv.ofUnique _) a]⟩
  · -- generators that lift, at the base point
    obtain ⟨q, e₁, h₁⟩ := exists_hasPuncturedLift_standard hg
    have : ConnectedSpace (Surface.standard g) :=
      isConnected_iff_connectedSpace.1 (StandardModel.isPathConnected_carrier g).isConnected
    have hM : ∀ x : Surface.standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
    obtain ⟨k, hk, -⟩ := exists_homeomorph_map_eq_of_finite hM finite_empty (notMem_empty q)
      (notMem_empty (e s₀))
    have hks : (k.trans e.symm) q = s₀ := (congrArg e.symm hk).trans (e.symm_apply_apply s₀)
    let φ₁ := e₁.symm.trans (MulEquiv.ofBijective _ (bijective_mapOfEq (k.trans e.symm) hks))
    -- the difference is an automorphism of the surface group
    obtain ⟨F, hF, b, hb⟩ : ∃ (F : S ≃ₜ S) (hF : F s₀ = s₀) (b : FundamentalGroup S s₀), ∀ a,
        mapOfEq (F : C(S, S)) hF a = MulAut.conj b ((φ₁.symm.trans φ) a) := by
      rcases (Nat.succ_le_of_lt hg).eq_or_lt with rfl | hg
      · obtain ⟨F, hF, h⟩ := exists_homeomorph_map_eq_of_torus hS (φ₁.symm.trans φ)
        exact ⟨F, hF, 1, fun a => (h a).trans (by rw [map_one, MulAut.one_apply])⟩
      · exact exists_homeomorph_map_eq_conj_of_two_le hS hg _
    have h₂ := (h₁.comp_mapOfEq (k.trans e.symm) hks).comp_mapOfEq F hF
    have h₃ : HasPuncturedLift ((MulAut.conj b).toMonoidHom.comp
        (φ.toMonoidHom.comp (PresentedGroup.mk {surfaceRelator g}))) := by
      convert h₂ using 1
      refine MonoidHom.ext fun y => ?_
      refine Eq.trans ?_ (hb (φ₁ (PresentedGroup.mk _ y))).symm
      change _ = MulAut.conj b (φ (φ₁.symm (φ₁ _)))
      rw [φ₁.symm_apply_apply]
      rfl
    obtain ⟨f, h₀, ψ, m, hf, hm, hψ, hr⟩ :=
      h₃.of_conj (φ.surjective.comp (PresentedGroup.mk_surjective _))
    exact ⟨f, h₀, ψ, m, hf, hm, fun s => hψ (.of s), hr⟩

end FurtherTheory.LagrangianFloer
