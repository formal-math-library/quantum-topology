import Canon.Lemmas.LanglandsSpectral.LS.HorizontalValues
import Canon.Lemmas.LanglandsSpectral.LS.ZeroLocus

/-!
# The points of a torsor where a coadjoint vector kills a set of vectors

The closed subscheme of a torsor where the values of a coadjoint vector on a set of vectors
vanish.  If the set is stable under a closed subgroup and two points of the subscheme over one
point differ by a point of the subgroup, and the subscheme is faithfully flat of finite
presentation over the base, it is a torsor of the subgroup.

## Main definitions

* `LanglandsSpectral.solutions`, `LanglandsSpectral.solutionsι`: the subscheme.
* `LanglandsSpectral.solutionTorsor`: the torsor of the subgroup.

## Main results

* `LanglandsSpectral.exists_lift_solutions`: the universal property.
* `LanglandsSpectral.pointValue_solutionsι`: the vector kills the set there.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  TopologicalSpace HopfAlgebra ClassicalLanglands WithConv
open scoped TensorProduct

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {B : Type u} [CommRing B] [Algebra k B]

omit [Algebra.FiniteType k H] in
/-- A function vanishes at a point exactly when its inverse image does. -/
theorem evalPoint_eq_zero_iff (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot)
    (a : totalSections Y.hom P.proj.left ⊤) :
    evalPoint p a = 0 ↔ p.left.appTop (show Γ(P.tot.left, ⊤) from a) = 0 := by
  have h : p.left.appTop (show Γ(P.tot.left, ⊤) from a) =
      toSpecSections (k := k) B (evalPoint p a) := by
    refine Eq.trans ?_ (BunG.toSpecSections_specPullback a).symm
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  rw [h]
  exact ⟨fun h0 => (congrArg (toSpecSections (k := k) B) h0).trans (map_zero _),
    fun h0 => BunG.bijective_toSpecSections_algebra.1 (h0.trans (map_zero _).symm)⟩

variable (s : totalSections Y.hom P.proj.left ⊤ ⊗[k] coadjointComodule k H)
  (W : Set (PointDerivation k H))

/-- The functions whose zeros are the points where the vector kills the set. -/
def equationSet : Set Γ(P.tot.left, ⊤) :=
  (fun ξ => (show Γ(P.tot.left, ⊤) from coadjointValue s ξ)) '' W

/-- The closed subscheme where the vector kills the set. -/
def solutions : Over (Spec (CommRingCat.of k)) :=
  Over.mk ((Scheme.IdealSheafData.ofIdealTop (Ideal.span (equationSet s W))).subschemeι ≫
    P.tot.hom)

/-- Its inclusion. -/
def solutionsι : solutions s W ⟶ P.tot :=
  Over.homMk (Scheme.IdealSheafData.ofIdealTop (Ideal.span (equationSet s W))).subschemeι rfl

instance : IsClosedImmersion (solutionsι s W).left :=
  inferInstanceAs (IsClosedImmersion
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span (equationSet s W))).subschemeι)

instance : Mono (solutionsι s W) :=
  have : Mono ((Over.forget _).map (solutionsι s W)) :=
    inferInstanceAs (Mono (solutionsι s W).left)
  (Over.forget _).mono_of_mono_map this

/-- **The vector kills the set on the subscheme.** -/
theorem pointValue_solutionsι {ξ : PointDerivation k H} (hv : ξ ∈ W)
    (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ solutions s W) :
    pointValue s (x ≫ solutionsι s W) ξ = 0 := by
  rw [pointValue_apply, evalPoint_eq_zero_iff]
  have h := appTop_subschemeι_eq_zero (equationSet s W) ⟨ξ, hv, rfl⟩
  exact (congrArg x.left.appTop h).trans (map_zero _)

omit [Algebra.FiniteType k H] in
/-- A global function on a scheme over the base vanishes if it does at all affine points. -/
theorem eq_zero_of_forall_point {Z : Over (Spec (CommRingCat.of k))} {a : Γ(Z.left, ⊤)}
    (h : ∀ (B : Type u) [CommRing B] [Algebra k B]
      (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Z), x.left.appTop a = 0) : a = 0 :=
  eq_zero_of_forall_spec fun U hU => by
    let φ := Spec.preimage (hU.fromSpec ≫ Z.hom)
    let _ : Algebra k Γ(Z.left, U) := φ.hom.toAlgebra
    exact h Γ(Z.left, U) (Over.homMk hU.fromSpec (Spec.map_preimage _).symm)

variable {s W}

/-- **A map to the torsor along which the vector kills the set factors through the
subscheme.** -/
theorem exists_lift_solutions {Z : Over (Spec (CommRingCat.of k))} (z : Z ⟶ P.tot)
    (h : ∀ (B : Type u) [CommRing B] [Algebra k B]
      (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Z), ∀ ξ ∈ W, pointValue s (x ≫ z) ξ = 0) :
    ∃ w, w ≫ solutionsι s W = z := by
  obtain ⟨w, hw⟩ := exists_lift_subscheme (equationSet s W) z.left fun a ha => by
    obtain ⟨ξ, hv, rfl⟩ := ha
    refine eq_zero_of_forall_point fun B _ _ x => ?_
    exact (evalPoint_eq_zero_iff (x ≫ z) _).1 (h B x ξ hv)
  exact ⟨Over.homMk w
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.tot.hom) hw).trans (Over.w z))),
    Over.OverMorphism.ext hw⟩

omit [HopfAlgebra k H] [Algebra.FiniteType k H] in
/-- A map to the spectrum of an algebra factors through that of a quotient if its affine points
kill what the quotient kills. -/
theorem exists_lift_of_surjective {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] (f : A →ₐ[k] A') (hf : Function.Surjective f)
    {Z : Over (Spec (CommRingCat.of k))}
    (g : Z ⟶ (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)))
    (h : ∀ (B : Type u) [CommRing B] [Algebra k B]
      (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Z) (a : A), f a = 0 →
        algHomEquivSpec.symm (x ≫ g) a = 0) :
    ∃ w, w ≫ algHomEquivSpec f = g := by
  let i := Spec.map (CommRingCat.ofHom f.toRingHom)
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ hf
  have hnat : ∀ {C : Type u} [CommRing C] (f : A →+* C) (a : A),
      (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of A)).inv a) =
        (Scheme.ΓSpecIso (.of C)).inv (f a) := fun f a =>
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)) a).symm
  obtain ⟨w, hw⟩ := exists_lift_of_isAffine i g.left fun a ha => by
    obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).2 a
    have hb : f b = 0 := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A')).inv).1
      (((hnat _ b).symm.trans ha).trans (map_zero _).symm)
    refine eq_zero_of_forall_point fun B _ _ x => ?_
    have hx : (x ≫ g).left =
        Spec.map (CommRingCat.ofHom (algHomEquivSpec.symm (x ≫ g)).toRingHom) :=
      (congrArg CommaMorphism.left (algHomEquivSpec.apply_symm_apply (x ≫ g))).symm
    refine (congrArg (fun f => Scheme.Hom.appTop f ((Scheme.ΓSpecIso (.of A)).inv b)) hx).trans ?_
    exact ((hnat _ b).trans (congrArg _ (h B x b hb))).trans (map_zero _)
  refine ⟨Over.homMk w ?_, Over.OverMorphism.ext hw⟩
  refine Eq.trans ?_ ((congrArg (· ≫ _) hw).trans (Over.w g))
  exact ((congrArg (w ≫ ·) (Over.w (algHomEquivSpec f))).symm).trans (Category.assoc _ _ _).symm

variable {H' : Type u} [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H')

variable (hs : s ∈ equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
    (coadjointComodule k H) ⊤)
  (hW : ∀ {B : Type u} [CommRing B] [Algebra k B] (χ : PointDerivation k H →ₗ[k] B),
    (∀ ξ ∈ W, χ ξ = 0) → ∀ (u : H' →ₐ[k] B), ∀ ξ ∈ W,
      TensorProduct.lift ((LinearMap.mul k B).compl₁₂ χ (u.comp (π : H →ₐ[k] H')).toLinearMap)
        (show PointDerivation k H ⊗[k] H from
          (adjointComodule k H).toRightComodule.coact ξ) = 0)

include hs hW in
/-- The subgroup preserves the subscheme. -/
theorem exists_action :
    ∃ w, w ≫ solutionsι s W = lift (fst _ _ ≫ solutionsι s W)
      (snd _ ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) ≫
        algHomEquivSpec (π : H →ₐ[k] H')) ≫ P.act := by
  refine exists_lift_solutions _ fun B _ _ x ξ hv => ?_
  have hx : x ≫ lift (fst _ _ ≫ solutionsι s W) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫
      P.act = lift ((x ≫ fst _ _) ≫ solutionsι s W) (algHomEquivSpec
        (toConv ((algHomEquivSpec.symm (x ≫ snd _ _)).comp (π : H →ₐ[k] H'))).ofConv) ≫
          P.act := by
    rw [comp_lift_assoc, ← Category.assoc x (fst _ _), ← Category.assoc x (snd _ _),
      WithConv.ofConv_toConv, algHomEquivSpec_comp, Equiv.apply_symm_apply]
  rw [hx, pointValue_act hs]
  exact hW _ (fun ζ hζ => pointValue_solutionsι s W hζ (x ≫ fst _ _)) _ ξ hv

/-- The action of the subgroup on the subscheme. -/
def solutionsAction :
    GrpObj.RightAction ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
      (solutions s W) :=
  haveI : IsMonHom (algHomEquivSpec (π : H →ₐ[k] H')) :=
    ((bialgSpec (CommRingCat.of k)).map (CommBialgCat.ofHom π).op).isMonHom_hom
  .ofPoints (exists_action π hs hW).choose
    (fun x => by
      rw [← cancel_mono (solutionsι s W), Category.assoc, (exists_action π hs hW).choose_spec,
        comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, MonObj.one_comp,
        P.action.act_one_point])
    (fun x g h => by
      rw [← cancel_mono (solutionsι s W), Category.assoc, Category.assoc,
        (exists_action π hs hW).choose_spec, comp_lift_assoc, comp_lift_assoc, lift_fst_assoc,
        lift_snd_assoc, lift_fst_assoc, lift_snd_assoc, MonObj.mul_comp, P.action.act_mul,
        Category.assoc, (exists_action π hs hW).choose_spec, comp_lift_assoc, lift_fst_assoc,
        lift_snd_assoc])

/-- The action is the restriction of that on the torsor. -/
@[reassoc]
theorem solutionsAction_comp : (solutionsAction π hs hW).act ≫ solutionsι s W =
    lift (fst _ _ ≫ solutionsι s W)
      (snd _ ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) ≫
        algHomEquivSpec (π : H →ₐ[k] H')) ≫ P.act :=
  (exists_action π hs hW).choose_spec

variable (hπ : Function.Surjective π)
  (htrans : ∀ (B : Type u) [CommRing B] [Algebra k B]
    (x y : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot),
    (∀ ξ ∈ W, pointValue s x ξ = 0) → (∀ ξ ∈ W, pointValue s y ξ = 0) →
    ∀ g : H →ₐ[k] B, lift x (algHomEquivSpec g) ≫ P.act = y → ∀ a, π a = 0 → g a = 0)

include hπ htrans in
/-- **The action is simply transitive on the fibres.** -/
theorem isPullback_solutionsAction :
    IsPullback (solutionsAction π hs hW).act
      (fst (solutions s W) ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))))
      (solutionsι s W ≫ P.proj) (solutionsι s W ≫ P.proj) := by
  let π' := algHomEquivSpec (π : H →ₐ[k] H')
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (π : H →ₐ[k] H').toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hπ
  have hmono : Mono π' :=
    have : Mono ((Over.forget _).map π') :=
      inferInstanceAs (Mono (Spec.map (CommRingCat.ofHom (π : H →ₐ[k] H').toRingHom)))
    (Over.forget _).mono_of_mono_map this
  have hw : (solutionsAction π hs hW).act ≫ solutionsι s W ≫ P.proj =
      fst _ _ ≫ solutionsι s W ≫ P.proj := by
    rw [solutionsAction_comp_assoc, P.act_proj, lift_fst_assoc, Category.assoc]
  have key : ∀ (c : Limits.PullbackCone (solutionsι s W ≫ P.proj) (solutionsι s W ≫ P.proj)),
      ∃ m, m ≫ (solutionsAction π hs hW).act = c.fst ∧ m ≫ fst _ _ = c.snd := fun c => by
    have hc : (c.fst ≫ solutionsι s W) ≫ P.proj = (c.snd ≫ solutionsι s W) ≫ P.proj := by
      simpa only [Category.assoc] using c.condition
    let w := P.isPullback.lift (c.fst ≫ solutionsι s W) (c.snd ≫ solutionsι s W) hc
    have hw₁ : w ≫ P.act = c.fst ≫ solutionsι s W := IsPullback.lift_fst _ _ _ _
    have hw₂ : w ≫ fst _ _ = c.snd ≫ solutionsι s W := IsPullback.lift_snd _ _ _ _
    obtain ⟨g', hg'⟩ := exists_lift_of_surjective (π : H →ₐ[k] H') hπ (w ≫ snd _ _)
        fun B _ _ x a ha => by
      refine htrans B (x ≫ c.snd ≫ solutionsι s W) (x ≫ c.fst ≫ solutionsι s W)
        (fun ξ hv => ?_) (fun ξ hv => ?_) _ ?_ a ha
      · rw [← Category.assoc]
        exact pointValue_solutionsι s W hv _
      · rw [← Category.assoc]
        exact pointValue_solutionsι s W hv _
      · rw [Equiv.apply_symm_apply, ← hw₁, ← hw₂, ← comp_lift, ← comp_lift, Category.assoc,
          Category.assoc, lift_fst_snd, Category.id_comp]
    refine ⟨lift c.snd g', ?_, lift_fst _ _⟩
    rw [← cancel_mono (solutionsι s W), Category.assoc, solutionsAction_comp, comp_lift_assoc,
      lift_fst_assoc, lift_snd_assoc, hg', ← hw₂, ← hw₁, ← comp_lift, lift_fst_snd,
      Category.comp_id]
  choose m hm₁ hm₂ using key
  refine ⟨⟨hw⟩, ⟨Limits.PullbackCone.IsLimit.mk _ m hm₁ hm₂ fun c n h₁ h₂ => ?_⟩⟩
  have hP : ∀ t : c.pt ⟶ solutions s W ⊗ (Spec (CommRingCat.of H')).asOver _,
      lift ((t ≫ fst _ _) ≫ solutionsι s W) ((t ≫ snd _ _) ≫ π') ≫ P.act =
        (t ≫ (solutionsAction π hs hW).act) ≫ solutionsι s W := fun t => by
    rw [Category.assoc t (solutionsAction π hs hW).act, solutionsAction_comp, comp_lift_assoc]
    simp only [Category.assoc, π']
  refine CartesianMonoidalCategory.hom_ext _ _ (h₂.trans (hm₂ c).symm) ((cancel_mono π').1 ?_)
  have h : lift ((n ≫ fst _ _) ≫ solutionsι s W) ((n ≫ snd _ _) ≫ π') =
      lift ((m c ≫ fst _ _) ≫ solutionsι s W) ((m c ≫ snd _ _) ≫ π') := by
    refine P.isPullback.hom_ext ?_ ?_
    · rw [hP, hP, h₁, hm₁]
    · rw [lift_fst, lift_fst, h₂, hm₂]
  exact (lift_snd _ _).symm.trans ((congrArg (· ≫ snd _ _) h).trans (lift_snd _ _))

/-- **The subscheme as a torsor of the subgroup.** -/
def solutionTorsor (hflat : Flat (solutionsι s W ≫ P.proj).left)
    (hsurj : Surjective (solutionsι s W ≫ P.proj).left)
    (hlfp : LocallyOfFinitePresentation (solutionsι s W ≫ P.proj).left) :
    SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y where
  tot := solutions s W
  proj := solutionsι s W ≫ P.proj
  action := solutionsAction π hs hW
  act_proj := (isPullback_solutionsAction π hs hW hπ htrans).w
  isPullback := isPullback_solutionsAction π hs hW hπ htrans
  flat := hflat
  surjective := hsurj
  locallyOfFinitePresentation := hlfp

end LanglandsSpectral
