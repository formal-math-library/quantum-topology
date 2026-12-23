import Canon.Lemmas.GarsideBaxter.GroupImage.Congruence
import Canon.Lemmas.GarsideBaxter.GroupImage.Isotopy
import Canon.Lemmas.GarsideBaxter.GroupImage.PlaneSystems

/-!
# Mapping classes, Weyl groups and the involution in any order

An image under an element `(h, w, *)` of the product is defined by the homeomorphism first, the
Weyl element next and the involution last.  Every other order of the three gives the same images,
if `w` is carried along by `h` and conjugated by the longest element across `*`; and an isotopy of
`h` that preserves the marked points changes an image by an isomorphism.

## Main statements

* `GarsideBaxter.exists_isGroupImage_of_isotopy`: the image depends on the mapping class alone.
* `GarsideBaxter.isGroupImage_false_iff`: the two orders of `h` and `w`.
* `GarsideBaxter.isGroupImage_true_tfae`: the six orders of `h`, `w` and `*`.
-/

open Filter Topology CategoryTheory FockGoncharov
open scoped MatrixGroups unitInterval

namespace GarsideBaxter

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {h : M ≃ₜ M} {hh : ∀ x, h x ∈ P ↔ x ∈ P} {w : P → Equiv.Perm (Fin m)}
  {L L' L₁ L₂ : FramedLocalSystem K m P}

/-- **The image depends only on the mapping class**: the two ends of an isotopy that preserves the
marked points give isomorphic images. -/
theorem exists_isGroupImage_of_isotopy [T1Space M] (F : I → M ≃ₜ M)
    (hF : Continuous fun x : I × M => F x.1 x.2) (hP : ∀ t x, F t x ∈ P ↔ x ∈ P) {dual : Bool}
    (hL : IsGroupImage (F 0) (hP 0) w dual L L') :
    ∃ L'', IsGroupImage (F 1) (hP 1) w dual L L'' ∧ L'.IsIsomorphic L'' := by
  obtain ⟨L₁, hW, hd⟩ := hL
  obtain ⟨L₂, hW₂, h12⟩ :=
    exists_isWeylImage_of_isIsomorphic (isIsomorphic_pushforward_of_isotopy F hF hP L) hW
  cases dual with
  | false =>
    obtain rfl : L' = L₁ := hd
    exact ⟨L₂, ⟨L₂, hW₂, rfl⟩, h12⟩
  | true =>
    obtain ⟨L₃, hd₃, h13⟩ := exists_isDualSystem_of_isIsomorphic h12 hd
    exact ⟨L₃, ⟨L₂, hW₂, hd₃⟩, h13⟩

/-! ### Homeomorphisms and the two other factors -/

/-- Near `p` the preimages under a homeomorphism are near the preimage of `p`. -/
theorem tendsto_restrictHomeomorph_symm (h : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P) (p : M) :
    Tendsto (FramedLocalSystem.restrictHomeomorph h hh).symm
      (comap Subtype.val (𝓝 p)) (comap Subtype.val (𝓝 (h.symm p))) :=
  tendsto_comap_iff.2 ((h.symm.continuous.tendsto p).comp tendsto_comap)

/-- Duality of systems is symmetric. -/
theorem isDualSystem_symm (h0 : IsDualSystem L L') : IsDualSystem L' L :=
  ⟨fun x y γ => by rw [h0.1, contragredient_contragredient],
    fun p => (h0.2 p).mono fun _ hz => hz.symm⟩

/-- A homeomorphism carries a dual to a dual. -/
theorem isDualSystem_pushforward (h : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P)
    (h0 : IsDualSystem L L') : IsDualSystem (L.pushforward h hh) (L'.pushforward h hh) :=
  ⟨fun _ _ γ => h0.1 _ _ (γ.map (FramedLocalSystem.restrictHomeomorph h hh).symm.continuous),
    fun p => (tendsto_restrictHomeomorph_symm h hh p).eventually
      (h0.2 ⟨h.symm p, (hh _).1 (by simp)⟩)⟩

/-- A homeomorphism carries an image under `w ∘ h` to one under `w`. -/
theorem isWeylImage_pushforward (h : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P)
    (h0 : IsWeylImage (fun p => w ⟨h p, (hh p).2 p.2⟩) L L') :
    IsWeylImage w (L.pushforward h hh) (L'.pushforward h hh) := by
  refine ⟨congrArg (FundamentalGroupoid.map _ ⋙ ·) h0.1, fun p => ?_⟩
  have hb := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2) h.symm.isOpenEmbedding (p : M)
  refine ((tendsto_restrictHomeomorph_symm h hh p).eventually
    (h0.2 ⟨h.symm p, (hh _).1 (by simp)⟩)).mono fun z hz => ⟨fun hp => hz.1 (hb.2 hp), fun hp => ?_⟩
  have := hz.2 (mt hb.1 hp)
  dsimp only at this
  rwa [show (⟨h (h.symm p), _⟩ : P) = p from Subtype.ext (h.apply_symm_apply _)] at this

/-- Transport by `h` and back. -/
theorem pushforward_symm_pushforward (h : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P)
    (hs : ∀ x, h.symm x ∈ P ↔ x ∈ P) (L : FramedLocalSystem K m P) :
    (L.pushforward h hh).pushforward h.symm hs = L := by
  rw [pushforward_trans_eq]
  simp only [Homeomorph.self_trans_symm]
  exact pushforward_refl_eq L

/-- The images of a transported system under `w` are the transported images under `w ∘ h`. -/
theorem isWeylImage_pushforward_iff :
    IsWeylImage w (L.pushforward h hh) L' ↔
      ∃ L₁, IsWeylImage (fun p => w ⟨h p, (hh p).2 p.2⟩) L L₁ ∧ L' = L₁.pushforward h hh := by
  have hs : ∀ x, h.symm x ∈ P ↔ x ∈ P := fun x => by simpa using (hh (h.symm x)).symm
  refine ⟨fun h0 => ⟨L'.pushforward h.symm hs, ?_, ?_⟩, ?_⟩
  · have h1 : IsWeylImage (fun p : P => w ⟨h (h.symm p), by simp⟩) (L.pushforward h hh) L' := by
      simpa using h0
    have := isWeylImage_pushforward (w := fun p => w ⟨h p, (hh p).2 p.2⟩) h.symm hs h1
    rwa [pushforward_symm_pushforward] at this
  · exact (pushforward_symm_pushforward h.symm hs hh L').symm
  · rintro ⟨L₁, h0, rfl⟩
    exact isWeylImage_pushforward h hh h0

/-- The duals of a transported system are the transported duals. -/
theorem isDualSystem_pushforward_iff :
    IsDualSystem (L.pushforward h hh) L' ↔ ∃ L₁, IsDualSystem L L₁ ∧ L' = L₁.pushforward h hh := by
  have hs : ∀ x, h.symm x ∈ P ↔ x ∈ P := fun x => by simpa using (hh (h.symm x)).symm
  refine ⟨fun h0 => ⟨L'.pushforward h.symm hs, ?_, ?_⟩, ?_⟩
  · have := isDualSystem_pushforward h.symm hs h0
    rwa [pushforward_symm_pushforward] at this
  · exact (pushforward_symm_pushforward h.symm hs hh L').symm
  · rintro ⟨L₁, h0, rfl⟩
    exact isDualSystem_pushforward h hh h0

/-- **The two orders of a homeomorphism and a Weyl element**: an image under `(h, w)` is the
transport by `h` of an image under `w ∘ h`. -/
theorem isGroupImage_false_iff :
    IsGroupImage h hh w false L L' ↔
      ∃ L₁, IsWeylImage (fun p => w ⟨h p, (hh p).2 p.2⟩) L L₁ ∧ L' = L₁.pushforward h hh := by
  rw [← isWeylImage_pushforward_iff]
  exact ⟨fun ⟨_, h0, e⟩ => (show L' = _ from e) ▸ h0, fun h0 => ⟨L', h0, rfl⟩⟩

/-! ### The involution and the Weyl groups -/

theorem revPerm_mul_revPerm : (Fin.revPerm * Fin.revPerm : Equiv.Perm (Fin m)) = 1 :=
  Equiv.ext fun x => Fin.rev_rev x

/-- Flags in position `w` have duals in position `w₀ w w₀`, for the longest element `w₀`. -/
theorem hasRelativePosition_dual {F G F' G' : Flag K m} {w : Equiv.Perm (Fin m)}
    (h : HasRelativePosition F G w) (hF : IsDualFlag F F') (hG : IsDualFlag G G') :
    HasRelativePosition F' G' (Fin.revPerm * w * Fin.revPerm) := by
  obtain ⟨g, g', rfl, rfl, e⟩ := h
  obtain rfl : g' = g * permGL w := Units.ext (e.trans (mul_permGL g w).symm)
  rw [hF.unique (isDualFlag_contragredientGL g), hG.unique (isDualFlag_contragredientGL _)]
  refine ⟨_, _, rfl, rfl, ?_⟩
  rw [map_mul, PlaneSystems.contragredientGL_permGL, mul_assoc, PlaneSystems.permGL_mul,
    show contragredientGL g * permGL (w * Fin.revPerm) =
        contragredientGL g * permGL Fin.revPerm * permGL (Fin.revPerm * w * Fin.revPerm) by
      rw [mul_assoc, PlaneSystems.permGL_mul, ← mul_assoc Fin.revPerm, ← mul_assoc Fin.revPerm,
        revPerm_mul_revPerm, one_mul],
    mul_permGL]

/-- Duals of systems in position `w` are in position `w₀ w w₀`. -/
theorem isWeylImage_dual (hW : IsWeylImage w L₁ L₂) (h₁ : IsDualSystem L₁ L)
    (h₂ : IsDualSystem L₂ L') : IsWeylImage (fun p => Fin.revPerm * w p * Fin.revPerm) L L' := by
  refine ⟨CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => ?_, fun p => ?_⟩
  · simp only [eqToHom_refl]
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    induction f using Quotient.ind with
    | _ γ => exact (h₂.1 _ _ γ).trans (by rw [hW.1]; exact (h₁.1 _ _ γ).symm)
  · filter_upwards [hW.2 p, h₁.2 p, h₂.2 p] with z hw ha hb
    exact ⟨fun hp => hb.unique (by rw [hw.1 hp]; exact ha),
      fun hp => hasRelativePosition_dual (hw.2 hp) ha hb⟩

/-- The duals of the images under `w` are the images of the dual under `w₀ w w₀`. -/
theorem exists_isWeylImage_isDualSystem_iff :
    (∃ L₁, IsWeylImage w L L₁ ∧ IsDualSystem L₁ L') ↔
      ∃ L₁, IsDualSystem L L₁ ∧
        IsWeylImage (fun p => Fin.revPerm * w p * Fin.revPerm) L₁ L' := by
  constructor
  · rintro ⟨L₁, hW, hd⟩
    exact ⟨_, isDualSystem_dualSystem L, isWeylImage_dual hW (isDualSystem_dualSystem L) hd⟩
  · rintro ⟨L₁, hd, hW⟩
    refine ⟨_, ?_, isDualSystem_symm (isDualSystem_dualSystem L')⟩
    have := isWeylImage_dual hW (isDualSystem_symm hd) (isDualSystem_dualSystem L')
    simpa only [mul_assoc, revPerm_mul_revPerm, mul_one,
      ← mul_assoc Fin.revPerm Fin.revPerm, one_mul] using this

/-- **The three factors in any order**: the images under `(h, w, *)` are those by the six orders
of a homeomorphism, a Weyl element and the involution, where the Weyl element is carried along
by `h` and conjugated by the longest element across the involution. -/
theorem isGroupImage_true_tfae : [
    IsGroupImage h hh w true L L',
    ∃ L₁, IsWeylImage (fun p => w ⟨h p, (hh p).2 p.2⟩) L L₁ ∧
      IsDualSystem (L₁.pushforward h hh) L',
    ∃ L₁ L₂, IsWeylImage (fun p => w ⟨h p, (hh p).2 p.2⟩) L L₁ ∧ IsDualSystem L₁ L₂ ∧
      L' = L₂.pushforward h hh,
    ∃ L₁, IsDualSystem (L.pushforward h hh) L₁ ∧
      IsWeylImage (fun p => Fin.revPerm * w p * Fin.revPerm) L₁ L',
    ∃ L₁, IsDualSystem L L₁ ∧
      IsWeylImage (fun p => Fin.revPerm * w p * Fin.revPerm) (L₁.pushforward h hh) L',
    ∃ L₁ L₂, IsDualSystem L L₁ ∧
      IsWeylImage (fun p => Fin.revPerm * w ⟨h p, (hh p).2 p.2⟩ * Fin.revPerm) L₁ L₂ ∧
      L' = L₂.pushforward h hh].TFAE := by
  tfae_have 1 ↔ 2 := by
    constructor
    · rintro ⟨L₁, hW, hd : IsDualSystem L₁ L'⟩
      obtain ⟨L₂, hW', rfl⟩ := isWeylImage_pushforward_iff.1 hW
      exact ⟨L₂, hW', hd⟩
    · rintro ⟨L₁, hW, hd⟩
      exact ⟨_, isWeylImage_pushforward h hh hW, hd⟩
  tfae_have 2 ↔ 3 := by simp only [isDualSystem_pushforward_iff, exists_and_left]
  tfae_have 1 ↔ 4 := exists_isWeylImage_isDualSystem_iff
  tfae_have 4 ↔ 5 := by
    constructor
    · rintro ⟨L₁, hd, hW⟩
      obtain ⟨L₂, hd', rfl⟩ := isDualSystem_pushforward_iff.1 hd
      exact ⟨L₂, hd', hW⟩
    · rintro ⟨L₁, hd, hW⟩
      exact ⟨_, isDualSystem_pushforward h hh hd, hW⟩
  tfae_have 5 ↔ 6 := by simp only [isWeylImage_pushforward_iff, exists_and_left]
  tfae_finish

end GarsideBaxter
