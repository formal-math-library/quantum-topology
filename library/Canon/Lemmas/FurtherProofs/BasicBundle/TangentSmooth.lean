/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.Deformation
import Canon.Lemmas.AlgebraicGeometry.SmoothLifting
import Canon.Lemmas.FurtherProofs.LoopAtlas.TangentLift
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# The smooth locus of a morphism and tangent vectors

A morphism of schemes smooth over a field is smooth at a rational point exactly if the tangent
vectors of the target at its image lift.

## Main results

* `AlgebraicGeometry.exists_tangent_lift`: tangent vectors lift at a point of the smooth locus.
* `AlgebraicGeometry.mem_smoothLocus_of_tangent`: the converse.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The closed point of the spectrum of the dual numbers. -/
abbrev dualNumbersPoint (k : Type u) [Field k] :
    Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (TrivSqZeroExt k k)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)

/-- The map from the smooth locus is smooth. -/
theorem smooth_smoothLocus_ι_comp [LocallyOfFinitePresentation f] :
    Smooth (f.smoothLocus.ι ≫ f) := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq f.smoothLocus.ι f,
    Scheme.Opens.ι_preimage_self]

/-- The dual numbers are a square-zero extension. -/
theorem isNilpotent_ker_fstHom :
    IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom) := by
  refine ⟨2, (pow_two (RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom)).trans
    (le_bot_iff.1 (Ideal.mul_le.2 fun x hx y hy => ?_))⟩
  rw [RingHom.mem_ker] at hx hy
  refine Ideal.mem_bot.2 (TrivSqZeroExt.ext ?_ ?_)
  · rw [TrivSqZeroExt.fst_mul, show x.fst = 0 from hx, zero_mul, TrivSqZeroExt.fst_zero]
  · rw [TrivSqZeroExt.snd_mul, show x.fst = 0 from hx, show y.fst = 0 from hy, zero_smul,
      MulOpposite.op_zero, zero_smul, add_zero, TrivSqZeroExt.snd_zero]

/-- The spectrum of the dual numbers has one point. -/
theorem surjective_dualNumbersPoint : Function.Surjective (dualNumbersPoint k) := fun s => by
  obtain ⟨t, ht⟩ := (range_comap_of_surjective _ _
    (fun c => ⟨.inl c, rfl⟩ : Function.Surjective (TrivSqZeroExt.fstHom k k k).toRingHom)).ge
      (show s ∈ PrimeSpectrum.zeroLocus _ from fun x hx => by
        obtain ⟨n, hn⟩ := isNilpotent_ker_fstHom (k := k)
        exact s.2.mem_of_pow_mem n (by
          have := Ideal.pow_mem_pow hx n
          rw [hn] at this
          rw [Ideal.mem_bot.1 this]
          exact s.asIdeal.zero_mem))
  exact ⟨t, ht⟩

/-- **Tangent vectors lift** at a rational point of the smooth locus. -/
theorem exists_tangent_lift [LocallyOfFinitePresentation f] {z : Spec (.of k) ⟶ X}
    (hz : ∀ s, z s ∈ f.smoothLocus) {u : Spec (.of (TrivSqZeroExt k k)) ⟶ Y}
    (hu : dualNumbersPoint k ≫ u = z ≫ f) :
    ∃ v : Spec (.of (TrivSqZeroExt k k)) ⟶ X, dualNumbersPoint k ≫ v = z ∧ v ≫ f = u := by
  let s₀ : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  obtain ⟨_, ⟨(W : X.Opens), hW, rfl⟩, hzW, hWf⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (hz s₀) f.smoothLocus.2
  have hrange : Set.range z ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨s, rfl⟩
    rwa [Subsingleton.elim s s₀]
  have : IsAffine W := hW
  have : Smooth (W.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq W.ι f, eq_top_iff]
    exact fun w _ => hWf w.2
  have : IsSeparated ((W.ι ≫ f) ≫ terminal.from Y) := by
    rw [terminal.comp_from]
    infer_instance
  have : IsSeparated (W.ι ≫ f) := .of_comp _ (terminal.from Y)
  obtain ⟨l, hl, hlf⟩ := Smooth.exists_lift_of_surjective (W.ι ≫ f)
    (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
    (fun c => ⟨.inl c, rfl⟩) isNilpotent_ker_fstHom (IsOpenImmersion.lift W.ι z hrange) u
    (by rw [← Category.assoc, IsOpenImmersion.lift_fac, hu])
  exact ⟨l ≫ W.ι, by rw [← Category.assoc, hl, IsOpenImmersion.lift_fac],
    by rw [Category.assoc, hlf]⟩

/-- **A morphism of smooth schemes is smooth at a rational point at which tangent vectors lift.** -/
theorem mem_smoothLocus_of_tangent (q : Y ⟶ Spec (.of k)) [Smooth q] [Smooth (f ≫ q)]
    [LocallyOfFinitePresentation f] (z : Spec (.of k) ⟶ X) (hz : z ≫ f ≫ q = 𝟙 _)
    (h : ∀ u : Spec (.of (TrivSqZeroExt k k)) ⟶ Y,
      u ≫ q = Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k))) →
        dualNumbersPoint k ≫ u = z ≫ f → ∃ v : Spec (.of (TrivSqZeroExt k k)) ⟶ X,
          dualNumbersPoint k ≫ v = z ∧ v ≫ f = u) (s : Spec (.of k)) :
    z s ∈ f.smoothLocus := by
  obtain ⟨_, ⟨(U : Y.Opens), (hU : IsAffineOpen U), rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f (z s))) isOpen_univ
  obtain ⟨_, ⟨(V : X.Opens), (hV : IsAffineOpen V), rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage f.continuous)
  let φ : Γ(Y, U) ⟶ Γ(X, V) := f.appLE U V hVU
  have hφ : Spec.map φ ≫ hU.fromSpec = hV.fromSpec ≫ f := hU.SpecMap_appLE_fromSpec f hV hVU
  let a : CommRingCat.of k ⟶ Γ(Y, U) := Spec.preimage (hU.fromSpec ≫ q)
  have ha : Spec.map a = hU.fromSpec ≫ q := Spec.map_preimage _
  have hb : Spec.map (a ≫ φ) = hV.fromSpec ≫ f ≫ q := by
    rw [Spec.map_comp, ha, ← Category.assoc, hφ, Category.assoc]
  have hVrange (t : Spec (.of k)) : z t ∈ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec, Subsingleton.elim t s]
    exact hxV
  let z' : Spec (.of k) ⟶ Spec Γ(X, V) :=
    IsOpenImmersion.lift hV.fromSpec z (by rintro _ ⟨t, rfl⟩; exact hVrange t)
  have hz' : z' ≫ hV.fromSpec = z := IsOpenImmersion.lift_fac _ _ _
  let ζ : Γ(X, V) ⟶ CommRingCat.of k := Spec.preimage z'
  have hζ : Spec.map ζ = z' := Spec.map_preimage _
  have haζ : (a ≫ φ) ≫ ζ = 𝟙 _ := Spec.map_injective <| by
    rw [Spec.map_comp, hζ, hb, ← Category.assoc, hz', hz, Spec.map_id]
  let _ := a.hom.toAlgebra
  let _ := (a ≫ φ).hom.toAlgebra
  let _ := φ.hom.toAlgebra
  have : IsScalarTower k Γ(Y, U) Γ(X, V) := .of_algebraMap_eq' rfl
  have : Algebra.Smooth k Γ(Y, U) := by
    have : Smooth (Spec.map a) := by rw [ha]; infer_instance
    exact RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 this)
  have : Algebra.Smooth k Γ(X, V) := by
    have : Smooth (Spec.map (a ≫ φ)) := by rw [hb]; infer_instance
    exact RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 this)
  let ζ' : Γ(X, V) →ₐ[k] k := ⟨ζ.hom, fun c => congrArg (fun m => m.hom c) haζ⟩
  obtain ⟨g, hg, hsm⟩ := Algebra.isSmoothAt_of_tangent (A := Γ(Y, U)) ζ' fun u hu => by
    have hau : a ≫ CommRingCat.ofHom u.toRingHom =
        CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)) :=
      CommRingCat.hom_ext (RingHom.ext u.commutes)
    have huφ : CommRingCat.ofHom u.toRingHom ≫
        CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom = φ ≫ ζ :=
      CommRingCat.hom_ext (RingHom.ext fun c => DFunLike.congr_fun hu c)
    obtain ⟨v, hv, hvf⟩ := h (Spec.map (CommRingCat.ofHom u.toRingHom) ≫ hU.fromSpec)
      (by rw [Category.assoc, ← ha, ← Spec.map_comp, hau])
      (by rw [← Category.assoc, ← Spec.map_comp, huφ, Spec.map_comp, Category.assoc, hφ, hζ,
        ← Category.assoc, hz'])
    have hvr : Set.range v ⊆ Set.range hV.fromSpec := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨t, rfl⟩ := surjective_dualNumbersPoint t
      rw [← Scheme.Hom.comp_apply, hv]
      exact hVrange t
    let ν : Γ(X, V) ⟶ CommRingCat.of (TrivSqZeroExt k k) :=
      Spec.preimage (IsOpenImmersion.lift hV.fromSpec v hvr)
    have hν : Spec.map ν ≫ hV.fromSpec = v := by
      rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
    have hφν : φ ≫ ν = CommRingCat.ofHom u.toRingHom := Spec.map_injective <| by
      rw [← cancel_mono hU.fromSpec, Spec.map_comp, Category.assoc, hφ, ← Category.assoc, hν, hvf]
    have haν : (a ≫ φ) ≫ ν = CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)) := by
      rw [Category.assoc, hφν, hau]
    have hνζ : ν ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom = ζ :=
      Spec.map_injective <| by
        rw [← cancel_mono hV.fromSpec, Spec.map_comp, Category.assoc, hν, hv, hζ, hz']
    exact ⟨⟨ν.hom, fun c => congrArg (fun m => m.hom c) haν⟩,
      AlgHom.ext fun c => congrArg (fun m => m.hom c) hνζ,
      AlgHom.ext fun c => congrArg (fun m => m.hom c) hφν⟩
  -- an affine neighbourhood of the point on which the morphism is smooth
  let γ : Γ(X, V) ⟶ CommRingCat.of (Localization.Away g) :=
    CommRingCat.ofHom (algebraMap Γ(X, V) (Localization.Away g))
  have : IsOpenImmersion (Spec.map γ) := IsOpenImmersion.of_isLocalization g
  have hsm' : Smooth ((Spec.map γ ≫ hV.fromSpec) ≫ f) := by
    have : Smooth (Spec.map (φ ≫ γ)) :=
      (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 hsm)
    rw [Category.assoc, ← hφ, ← Category.assoc, ← Spec.map_comp]
    infer_instance
  have hmem (t : Spec (CommRingCat.of (Localization.Away g))) :
      (Spec.map γ ≫ hV.fromSpec) t ∈ f.smoothLocus := by
    have := (Spec.map γ ≫ hV.fromSpec).preimage_smoothLocus_eq f
    rw [Scheme.Hom.smoothLocus_eq_top ((Spec.map γ ≫ hV.fromSpec) ≫ f)] at this
    exact this.ge (Set.mem_univ t)
  have hzr : z' s ∈ Set.range (Spec.map γ) := by
    refine (PrimeSpectrum.localization_away_comap_range (Localization.Away g) g).ge ?_
    rw [← hζ]
    exact fun (h : ζ.hom g ∈ s.asIdeal) => s.2.ne_top (s.asIdeal.eq_top_of_isUnit_mem h
      (isUnit_iff_ne_zero.2 hg))
  obtain ⟨t, ht⟩ := hzr
  rw [← hz', Scheme.Hom.comp_apply, ← ht, ← Scheme.Hom.comp_apply]
  exact hmem t

end AlgebraicGeometry
