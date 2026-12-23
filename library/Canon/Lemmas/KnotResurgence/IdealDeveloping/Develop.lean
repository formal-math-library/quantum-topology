/-
The orientation of straightened tetrahedra placed by a complete structure.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Fitted
import Canon.Lemmas.Hyperbolic.ConjugateModel

/-!
# Developments of ideal triangulations

When straightened tetrahedra with fitting decorations are placed over the interior of the
triangulation by a complete structure, the translates of equal orientation fill open disjoint sets
of hyperbolic space.  So they all have one orientation and the group preserves it; after a
reflection the placements are Möbius transformations.

## Main definitions

* `TuraevViro.IdealDeveloping.IsDevelopment`: an orientation preserving placement.

## Main results

* `TuraevViro.IdealDeveloping.IsPlacement.exists_development`: a placement gives a development.
-/

noncomputable section

open Set Topology
open Hyperbolic Hyperbolic.UpperHalfSpace

namespace TuraevViro.IdealDeveloping

open GluedTetrahedra

/-- Two isometries that carry decorations at the vertices of the support of a point to the same
vectors carry the straightened points to one point. -/
theorem apply_straighten_eq {E E' : Fin 4 → Fin 4 → ℝ} (hE : IsDecoration E)
    (hE' : IsDecoration E') {f g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} {π :
        Equiv.Perm (Fin 4)}
    {x : OpenTruncated} (h : ∀ a, x.1 a ≠ 0 → linearOf f (E a) = linearOf g (E' (π a))) :
    f (straighten hE x) = g (straighten hE' (permTruncated π x)) := by
  have hk : (g⁻¹ * f) (straighten hE x) = straighten hE' (permTruncated π x) :=
    straighten_map hE hE' fun a ha => by
      rw [linearOf_mul, LinearMap.comp_apply, h a ha, ← LinearMap.comp_apply, ← linearOf_mul,
        inv_mul_cancel, linearOf_one, LinearMap.id_apply]
  rw [← hk, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self]

/-- A complete structure can be conjugated by an isometry, keeping the space. -/
theorem exists_conjugate_structure {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) : ∃ S' : CompleteStructure X,
      S'.Γ = S.Γ.map (MulAut.conj g).toMonoidHom ∧ S'.volume = S.volume ∧
        ∀ p, S'.proj (g p) = S.proj p := by
  have h1 : ∀ p q : Hyperbolic.UpperHalfSpace, MulAction.orbitRel S.Γ Hyperbolic.UpperHalfSpace p q
      →
      MulAction.orbitRel (S.Γ.map (MulAut.conj g).toMonoidHom) Hyperbolic.UpperHalfSpace (g p) (g
          q) := by
    rintro p q ⟨⟨γ, hγ⟩, rfl⟩
    refine ⟨⟨g * γ * g⁻¹, γ, hγ, rfl⟩, ?_⟩
    show (g * γ * g⁻¹) (g q) = g (γ q)
    simp [IsometryEquiv.mul_apply]
  have h2 : ∀ p q : Hyperbolic.UpperHalfSpace, MulAction.orbitRel (S.Γ.map (MulAut.conj
      g).toMonoidHom)
      Hyperbolic.UpperHalfSpace p q →
      MulAction.orbitRel S.Γ Hyperbolic.UpperHalfSpace (g⁻¹ p) (g⁻¹ q) := by
    rintro p q ⟨⟨_, γ, hγ, rfl⟩, rfl⟩
    refine ⟨⟨γ, hγ⟩, ?_⟩
    show γ (g⁻¹ q) = g⁻¹ ((g * γ * g⁻¹) q)
    simp [IsometryEquiv.mul_apply]
  let e : MulAction.orbitRel.Quotient S.Γ Hyperbolic.UpperHalfSpace ≃ₜ
      MulAction.orbitRel.Quotient (S.Γ.map (MulAut.conj g).toMonoidHom) Hyperbolic.UpperHalfSpace :=
    { toFun := Quotient.map g h1
      invFun := Quotient.map (g⁻¹ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) h2
      left_inv := fun q => Quotient.inductionOn q fun p =>
        congrArg (Quotient.mk _) (g.symm_apply_apply p)
      right_inv := fun q => Quotient.inductionOn q fun p =>
        congrArg (Quotient.mk _) (g.apply_symm_apply p)
      continuous_toFun := g.continuous.quotient_map' h1
      continuous_invFun := (g⁻¹ : Hyperbolic.UpperHalfSpace ≃ᵢ
          Hyperbolic.UpperHalfSpace).continuous.quotient_map' h2 }
  refine ⟨(S.conjugate g).transport (S.homeomorph.trans e), rfl,
    (CompleteStructure.transport_volume _ _).trans (S.conjugate_volume g), fun p => ?_⟩
  show S.homeomorph.symm (e.symm (Quotient.mk _ (g p))) = _
  exact congrArg S.homeomorph.symm (congrArg (Quotient.mk _) (g.symm_apply_apply p))

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}
  {hI : ∀ t a, T.ideal t a}

variable (hI) in
/-- An orientation preserving placement. -/
structure IsDevelopment (F : FittedDecoration T z) (S : CompleteStructure (InteriorSpace T))
    (G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) : Prop where
  /-- The tetrahedra lie over the interior. -/
  isPlacement : IsPlacement hI F S G
  /-- The group preserves the orientation. -/
  group_le : S.Γ ≤ orientationPreserving
  /-- The placements preserve the orientation. -/
  mem : ∀ t, G t ∈ orientationPreserving

variable {F : FittedDecoration T z} {S : CompleteStructure (InteriorSpace T)}
  {G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

/-- The group element of a face carries the straightened side. -/
theorem IsPlacement.exists_crossing_straighten (hG : IsPlacement hI F S G) (f : T.Face)
    (hsign : Equiv.Perm.sign (T.perm f) = -1) :
    ∃ γ ∈ S.Γ,
      (γ * G (T.side (f, false)).1 ∈ orientationPreserving ↔
        G (T.side (f, true)).1 ∈ orientationPreserving) ∧
      ∀ x : OpenTruncated, x.1 (T.side (f, false)).2 = 0 →
        γ (G (T.side (f, false)).1 (straighten (F.isDecoration (T.side (f, false)).1) x)) =
          G (T.side (f, true)).1
            (straighten (F.isDecoration (T.side (f, true)).1) (permTruncated (T.perm f) x)) := by
  obtain ⟨γ, hγ, hor, hmap⟩ := hG.exists_crossing f hsign
  exact ⟨γ, hγ, hor, fun x hx => apply_straighten_eq (f := γ * G _) _ _ fun a ha =>
    hmap a fun h => ha (h ▸ hx)⟩

/-- Translates of straightened tetrahedra through one point have one orientation. -/
theorem IsPlacement.orientation_eq (hG : IsPlacement hI F S G)
    (hsign : ∀ f, Equiv.Perm.sign (T.perm f) = -1) {g g' : Hyperbolic.UpperHalfSpace ≃ᵢ
        Hyperbolic.UpperHalfSpace}
    (hg : g ∈ S.Γ)
    (hg' : g' ∈ S.Γ) {t t' : T.Tet} {x y : OpenTruncated}
    (h : g (G t (straighten (F.isDecoration t) x)) =
      g' (G t' (straighten (F.isDecoration t') y))) :
    (g * G t ∈ orientationPreserving ↔ g' * G t' ∈ orientationPreserving) := by
  have hchain : ∀ p q, Relation.EqvGen (OpenStep T) p q → ∃ k ∈ S.Γ,
      k (G p.1 (straighten (F.isDecoration p.1) p.2)) =
        G q.1 (straighten (F.isDecoration q.1) q.2) ∧
      (k * G p.1 ∈ orientationPreserving ↔ G q.1 ∈ orientationPreserving) := by
    intro p q hpq
    induction hpq with
    | rel p q h =>
      obtain ⟨f, h1, h2, h3, h4⟩ := h
      obtain ⟨γ, hγ, hor, hγx⟩ := hG.exists_crossing_straighten f (hsign f)
      obtain ⟨pt, px⟩ := p
      obtain ⟨qt, qx⟩ := q
      subst h1 h3 h4
      exact ⟨γ, hγ, hγx _ h2, hor⟩
    | refl => exact ⟨1, S.Γ.one_mem, rfl, by rw [one_mul]⟩
    | symm p q _ ih =>
      obtain ⟨k, hk, hkx, hor⟩ := ih
      refine ⟨k⁻¹, S.Γ.inv_mem hk, by rw [← hkx, IsometryEquiv.inv_apply_self], ?_⟩
      simp only [mul_mem_orientationPreserving_iff, inv_mem_iff] at hor ⊢
      tauto
    | trans p q r _ _ ih ih' =>
      obtain ⟨k, hk, hkx, hor⟩ := ih
      obtain ⟨l, hl, hlx, hor'⟩ := ih'
      refine ⟨l * k, S.Γ.mul_mem hl hk, by rw [IsometryEquiv.mul_apply, hkx, hlx], ?_⟩
      simp only [mul_mem_orientationPreserving_iff] at hor hor' ⊢
      tauto
  have heq : interiorPoint hI t x = interiorPoint hI t' y := by
    rw [← hG, ← hG, ← S.proj_apply_of_mem hg, h, S.proj_apply_of_mem hg']
  obtain ⟨k, hk, hkx, hor⟩ := hchain _ _ ((interiorPoint_eq_iff hI).1 heq)
  simp only at hkx
  have hkg : g = g' * k := by
    have h1 : (k⁻¹ * g'⁻¹ * g) (G t (straighten (F.isDecoration t) x)) =
        G t (straighten (F.isDecoration t) x) := by
      simp only [IsometryEquiv.mul_apply, h, IsometryEquiv.inv_apply_self]
      rw [← hkx, IsometryEquiv.inv_apply_self]
    have h2 := S.free _ (S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.inv_mem hk) (S.Γ.inv_mem hg')) hg) _ h1
    rwa [← mul_inv_rev, inv_mul_eq_one, eq_comm] at h2
  subst hkg
  simp only [mul_mem_orientationPreserving_iff] at hor ⊢
  tauto

/-- The translates of one orientation cover an open set. -/
theorem IsPlacement.isOpen_orientation (hG : IsPlacement hI F S G)
    (hsign : ∀ f, Equiv.Perm.sign (T.perm f) = -1) (P : Prop) :
    IsOpen {Y : Hyperbolic.UpperHalfSpace | ∃ g ∈ S.Γ, ∃ t x, g (G t (straighten (F.isDecoration t)
        x)) = Y ∧
      (g * G t ∈ orientationPreserving ↔ P)} := by
  set A := {Y : Hyperbolic.UpperHalfSpace | ∃ g ∈ S.Γ, ∃ t x, g (G t (straighten (F.isDecoration t)
      x)) = Y ∧
      (g * G t ∈ orientationPreserving ↔ P)}
  have hcov := S.proj_isQuotientCoveringMap
  refine isOpen_iff_mem_nhds.2 fun Y hY => ?_
  obtain ⟨e, hYe, he⟩ := hcov.isCoveringMap.isLocalHomeomorph Y
  have hW : IsOpen (S.proj '' (A ∩ e.source)) := by
    refine (isOpen_iff_interiorPoint hI).2 fun t => ?_
    have e' : interiorPoint hI t ⁻¹' (S.proj '' (A ∩ e.source)) =
        ⋃ g ∈ {g | g ∈ S.Γ ∧ (g * G t ∈ orientationPreserving ↔ P)},
          (fun x => g (G t (straighten (F.isDecoration t) x))) ⁻¹' e.source := by
      ext x
      simp only [mem_preimage, mem_image, mem_inter_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨Z, ⟨⟨g, hg, t', x', hZ, hP⟩, hZe⟩, hZx⟩
        obtain ⟨k, hk⟩ := hcov.apply_eq_iff_mem_orbit.1 (hZx.trans (hG t x).symm)
        have hk' : k.1 (G t (straighten (F.isDecoration t) x)) = Z := hk
        refine ⟨k.1, ⟨k.2, (hG.orientation_eq hsign k.2 hg (x := x) (y := x') ?_).trans hP⟩,
          hk' ▸ hZe⟩
        rw [hk', hZ]
      · rintro ⟨g, ⟨hg, hP⟩, hge⟩
        exact ⟨_, ⟨⟨g, hg, t, x, rfl, hP⟩, hge⟩, by rw [S.proj_apply_of_mem hg, hG]⟩
    rw [e']
    exact isOpen_biUnion fun g _ => e.open_source.preimage
      (g.continuous.comp ((G t).continuous.comp (continuous_straighten _)))
  have hA : A ∩ e.source = e.source ∩ S.proj ⁻¹' (S.proj '' (A ∩ e.source)) := by
    ext Z
    refine ⟨fun h => ⟨h.2, mem_image_of_mem _ h⟩, fun ⟨hZ, Z', hZ', hZZ⟩ => ?_⟩
    rw [he] at hZZ
    rw [← e.injOn hZ'.2 hZ hZZ]
    exact hZ'
  have hopen : IsOpen (A ∩ e.source) := by
    rw [hA]
    exact e.open_source.inter (hW.preimage hcov.continuous)
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨hY, hYe⟩) inter_subset_left

/-- **A placement gives a development**, after a reflection when the orientations differ. -/
theorem IsPlacement.exists_development (hG : IsPlacement hI F S G)
    (hsign : ∀ f, Equiv.Perm.sign (T.perm f) = -1) :
    ∃ (S' : CompleteStructure (InteriorSpace T)) (G' : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ
        Hyperbolic.UpperHalfSpace),
      S'.volume = S.volume ∧ IsDevelopment hI F S' G' := by
  obtain ⟨t₀, -, -⟩ := exists_interiorPoint_eq hI (S.proj (Hyperbolic.UpperHalfSpace.mk 0 1
      one_pos))
  set P := G t₀ ∈ orientationPreserving
  set A := fun Q : Prop => {Y : Hyperbolic.UpperHalfSpace | ∃ g ∈ S.Γ, ∃ t x,
    g (G t (straighten (F.isDecoration t) x)) = Y ∧ (g * G t ∈ orientationPreserving ↔ Q)}
  have hall : ∀ g ∈ S.Γ, ∀ t, g * G t ∈ orientationPreserving ↔ P := by
    intro g hg t
    by_contra hne
    have hne' : g * G t ∈ orientationPreserving ↔ ¬P := by tauto
    have hcover : (univ : Set Hyperbolic.UpperHalfSpace) ⊆ A P ∪ A (¬P) := fun Y _ => by
      obtain ⟨t', x', h⟩ := exists_interiorPoint_eq hI (S.proj Y)
      obtain ⟨k, hk⟩ :=
        S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 (h.symm.trans (hG t' x').symm)
      by_cases hP : k.1 * G t' ∈ orientationPreserving ↔ P
      · exact Or.inl ⟨k.1, k.2, t', x', hk, hP⟩
      · exact Or.inr ⟨k.1, k.2, t', x', hk, by tauto⟩
    obtain ⟨Y, -, ⟨g₁, hg₁, t₁, x₁, h₁, o₁⟩, g₂, hg₂, t₂, x₂, h₂, o₂⟩ :=
      isPreconnected_univ _ _ (hG.isOpen_orientation hsign P) (hG.isOpen_orientation hsign (¬P))
        hcover ⟨_, trivial, 1, S.Γ.one_mem, t₀, middle, rfl, by rw [one_mul]⟩
        ⟨_, trivial, g, hg, t, middle, rfl, hne'⟩
    have := hG.orientation_eq hsign hg₁ hg₂ (h₁.trans h₂.symm)
    tauto
  have hle : S.Γ ≤ orientationPreserving := fun g hg => by
    have := hall g hg t₀
    rw [mul_mem_orientationPreserving_iff] at this
    tauto
  have hG' : ∀ t, G t ∈ orientationPreserving ↔ P := fun t => by
    simpa using hall 1 S.Γ.one_mem t
  by_cases hP : P
  · exact ⟨S, G, rfl, hG, hle, fun t => (hG' t).2 hP⟩
  obtain ⟨S', hΓ, hvol, hproj⟩ := exists_conjugate_structure S reflection
  have hr : reflection ∉ orientationPreserving := by
    rw [orientationPreserving, ← det_linearOf_pos_iff,
      linearMap_ext_sheetVector (L := linearOf reflection) (L' := reflectionLinear) fun X => by
        rw [linearOf_sheetVector, reflectionLinear_sheetVector], det_reflectionLinear]
    norm_num
  refine ⟨S', fun t => reflection * G t, hvol, fun t x => (hproj _).trans (hG t x), ?_, fun t => ?_⟩
  · rw [hΓ]
    rintro _ ⟨g, hg, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_mem_orientationPreserving_iff,
      inv_mem_iff]
    have := hle hg
    tauto
  · rw [mul_mem_orientationPreserving_iff]
    exact iff_of_false hr fun h => hP ((hG' t).1 h)

end TuraevViro.IdealDeveloping
