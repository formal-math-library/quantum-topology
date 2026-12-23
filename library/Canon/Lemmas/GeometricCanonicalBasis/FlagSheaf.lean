import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Canon.Lemmas.GeometricCanonicalBasis.BundleFlag

/-!
# Flags of subbundles glue

Partial flags in a trivial vector bundle, and pairs of a family of representations of a graph and a
flag that it stabilises, are sheaves for the Zariski topology on the category of schemes.
-/

universe v u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A bijective homomorphism of rings carries spans to spans. -/
theorem comp_mem_span_image_iff {R S : Type*} [CommRing R] [CommRing S] {κ : Type*} {φ : R →+* S}
    (hφ : Function.Bijective φ) (s : Set (κ → R)) (v : κ → R) :
    φ ∘ v ∈ Submodule.span S ((φ ∘ ·) '' s) ↔ v ∈ Submodule.span R s := by
  constructor
  · have key : ∀ w ∈ Submodule.span S ((φ ∘ ·) '' s), ∃ u ∈ Submodule.span R s, φ ∘ u = w := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨u, hu, rfl⟩ := hw
        exact ⟨u, Submodule.subset_span hu, rfl⟩
      | zero => exact ⟨0, zero_mem _, funext fun _ => map_zero _⟩
      | add v w _ _ hv hw =>
        obtain ⟨v', hv', rfl⟩ := hv
        obtain ⟨w', hw', rfl⟩ := hw
        exact ⟨v' + w', add_mem hv' hw', funext fun _ => map_add _ _ _⟩
      | smul c w _ hw =>
        obtain ⟨w', hw', rfl⟩ := hw
        obtain ⟨c, rfl⟩ := hφ.2 c
        exact ⟨c • w', Submodule.smul_mem _ _ hw', funext fun _ => map_mul _ _ _⟩
    intro h
    obtain ⟨u, hu, e⟩ := key _ h
    rwa [← hφ.1.comp_left e]
  · intro h
    rw [← span_comp_image_span]
    exact Submodule.subset_span ⟨v, h, rfl⟩

section StalkMap

variable {T T' T'' : Scheme.{u}}

/-- The map of stalks at a point `s`, from the stalk at any name of its image. -/
noncomputable def stalkMapOfEq (f : T' ⟶ T) {s : T'} {t : T} (h : f s = t) :
    T.presheaf.stalk t →+* T'.presheaf.stalk s :=
  (T.presheaf.stalkSpecializes (specializes_of_eq h) ≫ f.stalkMap s).hom

/-- At the image itself `stalkMapOfEq` is the map of stalks. -/
theorem stalkMapOfEq_rfl (f : T' ⟶ T) (s : T') :
    stalkMapOfEq f (rfl : f s = f s) = (f.stalkMap s).hom := by
  simp [stalkMapOfEq]

/-- The maps of stalks of two morphisms compose to that of their composition. -/
theorem stalkMapOfEq_comp (g : T'' ⟶ T') (f : T' ⟶ T) {s : T''} {t : T} (h : f (g s) = t) :
    (g.stalkMap s).hom.comp (stalkMapOfEq f h) = stalkMapOfEq (g ≫ f) h := by
  subst h
  rw [stalkMapOfEq_rfl, ← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
  exact (stalkMapOfEq_rfl _ _).symm

end StalkMap

namespace BundleFlag

variable {m : ℕ} {n : ℕ} {μ : Fin m → ℕ} {T T' T'' : Scheme.{u}}

/-- For an open immersion `f` a vector lies in a step of a flag if and only if its image lies in
this step of the pull-back. -/
theorem comp_mem_pullback_iff (f : T' ⟶ T) [IsOpenImmersion f] (V : BundleFlag n μ T) (t : T')
    (r : Fin (m + 1)) (v : Fin n → T.presheaf.stalk (f t)) :
    f.stalkMap t ∘ v ∈ (V.pullback f).sub t r ↔ v ∈ V.sub (f t) r :=
  (comp_mem_span_image_iff (ConcreteCategory.bijective_of_isIso (f.stalkMap t)) _ v).trans
    (by rw [Submodule.span_eq])

open Limits

variable (𝒰 : T.OpenCover) (V : ∀ i, BundleFlag n μ (𝒰.X i))

/-- If the flags `V i` agree on the intersections of an open cover, then two of them contain the
same vectors at a common point. -/
theorem mem_iff_of_compatible
    (hV : ∀ i j, (V i).pullback (pullback.fst (𝒰.f i) (𝒰.f j)) =
      (V j).pullback (pullback.snd (𝒰.f i) (𝒰.f j)))
    {i j : 𝒰.I₀} {y : 𝒰.X i} {z : 𝒰.X j} {t : T} (hy : 𝒰.f i y = t) (hz : 𝒰.f j z = t)
    (r : Fin (m + 1)) (v : Fin n → T.presheaf.stalk t) :
    stalkMapOfEq (𝒰.f i) hy ∘ v ∈ (V i).sub y r ↔ stalkMapOfEq (𝒰.f j) hz ∘ v ∈ (V j).sub z r := by
  obtain ⟨w, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback y z (hy.trans hz.symm)
  rw [← comp_mem_pullback_iff, ← comp_mem_pullback_iff, hV]
  have h : ((pullback.fst (𝒰.f i) (𝒰.f j)).stalkMap w).hom.comp (stalkMapOfEq (𝒰.f i) hy) =
      ((pullback.snd (𝒰.f i) (𝒰.f j)).stalkMap w).hom.comp (stalkMapOfEq (𝒰.f j) hz) := by
    rw [stalkMapOfEq_comp, stalkMapOfEq_comp]
    simp only [pullback.condition]
  exact iff_of_eq (congrArg (· ∈ ((V j).pullback (pullback.snd (𝒰.f i) (𝒰.f j))).sub w r)
    (congrArg (fun φ : _ →+* _ => φ ∘ v) h))

/-- Partial flags on the members of an open cover that agree on the intersections come from a
partial flag. -/
theorem exists_pullback_eq
    (hV : ∀ i j, (V i).pullback (pullback.fst (𝒰.f i) (𝒰.f j)) =
      (V j).pullback (pullback.snd (𝒰.f i) (𝒰.f j))) :
    ∃ W : BundleFlag n μ T, ∀ i, W.pullback (𝒰.f i) = V i := by
  let S (t : T) (r : Fin (m + 1)) : Submodule (T.presheaf.stalk t) (Fin n → T.presheaf.stalk t) :=
    { carrier := {v | ∀ (i : 𝒰.I₀) (y : 𝒰.X i) (h : 𝒰.f i y = t),
        stalkMapOfEq (𝒰.f i) h ∘ v ∈ (V i).sub y r}
      add_mem' := fun {v w} hv hw i y h => by
        rw [show stalkMapOfEq (𝒰.f i) h ∘ (v + w) =
          stalkMapOfEq (𝒰.f i) h ∘ v + stalkMapOfEq (𝒰.f i) h ∘ w from
            funext fun _ => map_add _ _ _]
        exact add_mem (hv i y h) (hw i y h)
      zero_mem' := fun i y h => by
        rw [show stalkMapOfEq (𝒰.f i) h ∘ (0 : Fin n → _) = 0 from funext fun _ => map_zero _]
        exact zero_mem _
      smul_mem' := fun c v hv i y h => by
        rw [show stalkMapOfEq (𝒰.f i) h ∘ (c • v) =
          stalkMapOfEq (𝒰.f i) h c • stalkMapOfEq (𝒰.f i) h ∘ v from funext fun _ => map_mul _ _ _]
        exact Submodule.smul_mem _ _ (hv i y h) }
  have hS : ∀ (i : 𝒰.I₀) (y : 𝒰.X i) (r : Fin (m + 1)) (v : Fin n → T.presheaf.stalk (𝒰.f i y)),
      v ∈ S (𝒰.f i y) r ↔ (𝒰.f i).stalkMap y ∘ v ∈ (V i).sub y r := fun i y r v => by
    have h0 : stalkMapOfEq (𝒰.f i) rfl ∘ v = (𝒰.f i).stalkMap y ∘ v :=
      congrArg (fun φ : _ →+* _ => φ ∘ v) (stalkMapOfEq_rfl (𝒰.f i) y)
    refine ⟨fun h => h0 ▸ h i y rfl, fun h j z hz => ?_⟩
    exact (mem_iff_of_compatible 𝒰 V hV rfl hz r v).1 (h0 ▸ h)
  refine ⟨⟨S, fun t => ?_⟩, fun i => ?_⟩
  · obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq t
    obtain ⟨U, hU, b, hb⟩ := (V i).exists_basis y
    obtain ⟨b', hb'⟩ := exists_basis_comp ((𝒰.f i).appIso U).inv.hom b
    have key : ∀ (y' : 𝒰.X i) (hy' : y' ∈ U) (hs : 𝒰.f i y' ∈ (𝒰.f i) ''ᵁ U) (r : Fin (m + 1)),
        S (𝒰.f i y') r = Submodule.span _
          ((fun j => T.presheaf.germ ((𝒰.f i) ''ᵁ U) (𝒰.f i y') hs ∘ b' j) ''
            {j | r.1 ≤ j.1.1}) := fun y' hy' hs r => by
      have himg : (fun j => (𝒰.X i).presheaf.germ U y' hy' ∘ b j) '' {j | r.1 ≤ j.1.1} =
          ((𝒰.f i).stalkMap y' ∘ ·) '' ((fun j => T.presheaf.germ ((𝒰.f i) ''ᵁ U) (𝒰.f i y') hs ∘
            b' j) '' {j | r.1 ≤ j.1.1}) := by
        rw [Set.image_image]
        refine Set.image_congr fun j _ => funext fun a => ?_
        simp only [Function.comp_apply, hb']
        refine Eq.trans ?_ (Scheme.Hom.germ_stalkMap_apply (𝒰.f i) _ y' hs _).symm
        have h1 := congrArg (fun φ => φ.hom (b j a)) ((𝒰.f i).appIso_inv_app U)
        refine Eq.trans ?_ (congrArg _ h1).symm
        exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
      ext v
      rw [hS, hb y' hy' r, himg]
      exact comp_mem_span_image_iff (ConcreteCategory.bijective_of_isIso ((𝒰.f i).stalkMap y')) _ v
    refine ⟨(𝒰.f i) ''ᵁ U, ⟨y, hU, rfl⟩, b', fun s hs r => ?_⟩
    obtain ⟨y', hy', h⟩ := id hs
    subst h
    exact key y' hy' hs r
  · ext t r u
    obtain ⟨v, rfl⟩ : ∃ v, (𝒰.f i).stalkMap t ∘ v = u :=
      (ConcreteCategory.bijective_of_isIso ((𝒰.f i).stalkMap t)).2.comp_left u
    rw [comp_mem_pullback_iff]
    exact hS i t r v

/-- Partial flags that agree on the members of an open cover are equal. -/
theorem ext_of_openCover {W W' : BundleFlag n μ T}
    (h : ∀ i, W.pullback (𝒰.f i) = W'.pullback (𝒰.f i)) : W = W' := by
  ext t r v
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq t
  rw [← comp_mem_pullback_iff, h, comp_mem_pullback_iff]

end BundleFlag

/-- A presheaf is a sheaf for the Zariski topology if its sections on open covers glue uniquely. -/
theorem isSheaf_zariskiTopology_of_existsUnique {F : Scheme.{u}ᵒᵖ ⥤ Type v}
    (h : ∀ (T : Scheme.{u}) (𝒰 : Scheme.OpenCover.{u + 1, u} T) (x : ∀ i, F.obj (op (𝒰.X i))),
      (∀ i j, F.map (Limits.pullback.fst (𝒰.f i) (𝒰.f j)).op (x i) =
        F.map (Limits.pullback.snd (𝒰.f i) (𝒰.f j)).op (x j)) →
      ∃! y, ∀ i, F.map (𝒰.f i).op y = x i) :
    Presheaf.IsSheaf Scheme.zariskiTopology F := by
  rw [isSheaf_iff_isSheaf_of_type,
    Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  intro _ S hS
  obtain ⟨𝒰, rfl⟩ := Scheme.exists_cover_of_mem_pretopology hS
  exact (Presieve.isSheafFor_arrows_iff_pullbacks _ _).2 fun x hx => h _ 𝒰 x hx

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k]

theorem isStableFlag_of_openCover {m : ℕ} {d : I → ℕ} {ν : Fin m → I → ℕ} {T : Scheme.{u}}
    (𝒰 : T.OpenCover) {x : T ⟶ repSpace out inn k d} {V : ∀ i, BundleFlag (d i) (fun r => ν r i) T}
    (h : ∀ j, IsStableFlag (𝒰.f j ≫ x) fun i => (V i).pullback (𝒰.f j)) : IsStableFlag x V := by
  intro t r a v hv
  obtain ⟨j, y, rfl⟩ := 𝒰.exists_eq t
  rw [← BundleFlag.comp_mem_pullback_iff] at hv ⊢
  have := h j y r a _ hv
  rw [← map_pointMatrix_stalkMap] at this
  convert this using 1
  exact funext fun b => RingHom.map_mulVec ((𝒰.f j).stalkMap y).hom _ _ b

theorem isSheaf_flagFamilyFunctor {m : ℕ} (d : I → ℕ) (ν : Fin m → I → ℕ) :
    Presheaf.IsSheaf Scheme.zariskiTopology (flagFamilyFunctor out inn k d ν) := by
  refine isSheaf_zariskiTopology_of_existsUnique fun T 𝒰 p hp => ?_
  have hx : ∀ i j, Limits.pullback.fst (𝒰.f i) (𝒰.f j) ≫ (p i).1.1 =
      Limits.pullback.snd (𝒰.f i) (𝒰.f j) ≫ (p j).1.1 := fun i j =>
    congrArg (fun q => q.1.1) (hp i j)
  choose W hW using fun a => BundleFlag.exists_pullback_eq 𝒰 (fun i => (p i).1.2 a) fun i j =>
    congrArg (fun q => q.1.2 a) (hp i j)
  have h1 : ∀ j, 𝒰.f j ≫ 𝒰.glueMorphisms _ hx = (p j).1.1 := 𝒰.ι_glueMorphisms _ hx
  have h2 : ∀ j, (fun a => (W a).pullback (𝒰.f j)) = (p j).1.2 := fun j => funext fun a => hW a j
  refine ⟨⟨(𝒰.glueMorphisms _ hx, W), isStableFlag_of_openCover 𝒰 fun j => ?_⟩, fun j => ?_,
    fun q hq => ?_⟩
  · rw [h1, h2]
    exact (p j).2
  · exact Subtype.ext (Prod.ext (h1 j) (h2 j))
  · refine Subtype.ext (Prod.ext (𝒰.hom_ext _ _ fun j => ?_) (funext fun a =>
      BundleFlag.ext_of_openCover 𝒰 fun j => ?_))
    · exact (congrArg (fun q => q.1.1) (hq j)).trans (h1 j).symm
    · exact (congrArg (fun q => q.1.2 a) (hq j)).trans (hW a j).symm

end ComparisonTheorems.GeometricCanonicalBasis
