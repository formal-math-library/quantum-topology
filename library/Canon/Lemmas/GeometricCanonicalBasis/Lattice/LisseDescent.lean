import Canon.Lemmas.GeometricCanonicalBasis.AdicPullbackSections
import Canon.Lemmas.GeometricCanonicalBasis.Lattice.Coordinates
import Canon.Lemmas.GeometricCanonicalBasis.Lisse
import Mathlib.Topology.Instances.Matrix

/-!
# Descent of lisse sheaves along closed surjective morphisms

Let `f : Y ⟶ X` be a universally closed surjective morphism of schemes, for example an integral
one, and `F` a sheaf of `ℚ̄_ℓ`-modules on `X` whose inverse image is free of finite rank. We show
that `F` is lisse.

Let `U` be weakly étale over `X`. Sections of `F` over `U` whose images in the inverse image are a
basis at one point of the fibre over a point `u` of `U` are a basis at all points of this fibre
(`IsLocalBasis.det_matrix_eq_zero`). As `f` is universally closed, the points `u` with this property
form an open subset. There the sections are a local basis of `F` (`IsLocalBasis.of_det_ne_zero`).

## Main result

* `AdicSheaf.IsLisse.of_pullback_iso_free`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {X : Scheme.{u}} {U : X.Opens} {x : X}

/-- The morphism from the spectrum of a local ring of a scheme is flat. -/
theorem flat_fromSpecStalk_of_isAffineOpen (hU : IsAffineOpen U) (hx : x ∈ U) :
    Flat (hU.fromSpecStalk hx) := by
  unfold IsAffineOpen.fromSpecStalk
  have : Flat (Spec.map (X.presheaf.germ U x hx)) := by
    rw [Flat.SpecMap_iff]
    let _ := X.presheaf.algebra_section_stalk ⟨x, hx⟩
    have := hU.isLocalization_stalk ⟨x, hx⟩
    exact RingHom.flat_algebraMap_iff.2
      (IsLocalization.flat _ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
  infer_instance

instance : Flat (X.fromSpecStalk x) := flat_fromSpecStalk_of_isAffineOpen _ _

instance : WeaklyEtale (X.fromSpecStalk x) where

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {f : Y ⟶ X} {F : AdicSheaf ℓ X} {I : Type*}
  [Fintype I] {e : I → ((AdicSheaf.pullback ℓ f).obj F).val.obj (op (.mk (𝟙 Y)))}
  (he : IsLocalBasis e)

set_option backward.isDefEq.respectTransparency false in
/-- If the image in the inverse image of a section vanishes at a point, then it vanishes at all
points of the base change with the same projection. -/
theorem IsLocalBasis.value_pullbackMap_eq_zero {U : X.ProEt} (n : F.val.obj (op U))
    {y y' : ((proEtBaseChange f).obj U).left}
    (hy : proEtBaseChangeFst f U y = proEtBaseChangeFst f U y')
    (h : he.value (proEtToTop _) y' (F.pullbackMap f (𝟙 _) n) = 0) :
    he.value (proEtToTop _) y (F.pullbackMap f (𝟙 _) n) = 0 := by
  let V := (proEtBaseChange f).obj U
  let i := proEtOver V (V.left.fromSpecStalk y')
  have h₁ : F.pullbackMap f i n = 0 := by
    have : restrictHom _ i (F.pullbackMap f (𝟙 _) n) = 0 := he.eq_of_value (proEtToTop _) fun x ↦ by
      rw [he.value_proEtToTop_restrict, he.value_zero, ← h]
      refine he.value_eq_of_specializes _ ?_ _
      have h₂ := (IsLocalRing.specializes_closedPoint x).map i.left.continuous
      rwa [show i.left (IsLocalRing.closedPoint _) = y' from Scheme.fromSpecStalk_closedPoint]
        at h₂
    rwa [F.restrict_pullbackMap, Category.comp_id] at this
  obtain ⟨T, hT, h₂⟩ := AdicSheaf.exists_restrict_eq_zero h₁
  have : CompactSpace (Scheme.ProEt.mk (S := Y) (V.left.fromSpecStalk y' ≫ V.hom)).left :=
    inferInstanceAs (CompactSpace (Spec _))
  obtain ⟨m, W, j, hj, hW⟩ := exists_finite_of_mem_topology hT
  obtain ⟨a, w, hw⟩ := hW (IsLocalRing.closedPoint _)
  obtain ⟨U', k, h', hk, hn⟩ := h₂ (j a) (hj a)
  have h₃ : proEtBaseChangeFst f U y = k.left (proEtBaseChangeFst f U' (h'.left w)) := by
    have h₄ : h'.left ≫ proEtBaseChangeFst f U' ≫ k.left =
        (j a).left ≫ V.left.fromSpecStalk y' ≫ proEtBaseChangeFst f U := by
      rw [← (isPullback_proEtBaseChangeFst f k).w, ← Category.assoc]
      exact (congrArg (fun b : W a ⟶ V ↦ b.left ≫ proEtBaseChangeFst f U) hk).trans
        (Category.assoc _ _ _)
    refine hy.trans (Eq.trans ?_ (congrArg (fun b : (W a).left ⟶ U.left ↦ b w) h₄).symm)
    change _ = proEtBaseChangeFst f U (V.left.fromSpecStalk y' ((j a).left w))
    rw [hw, Scheme.fromSpecStalk_closedPoint]
  obtain ⟨z, hz, -⟩ :=
    Scheme.exists_preimage_of_isPullback (isPullback_proEtBaseChangeFst f k) _ _ h₃
  rw [← show ((proEtBaseChange f).map k).left z = y from hz, ← he.value_proEtToTop_restrict,
    F.restrict_pullbackMap, Category.comp_id, ← Category.id_comp ((proEtBaseChange f).map k),
    ← F.pullbackMap_restrict, hn, map_zero, he.value_zero]

set_option backward.isDefEq.respectTransparency false in
instance [UniversallyClosed f] (V : X.ProEt) : UniversallyClosed (proEtBaseChangeFst f V) :=
  inferInstanceAs (UniversallyClosed (pullback.fst V.hom f))

/-- A function on a base change along a universally closed surjective morphism comes from a section
if it is constant on the fibres. -/
theorem exists_coefficientPullback_eq [UniversallyClosed f] [Surjective f] {U : X.ProEt}
    {r : (coefficientSheaf ℓ Y).obj.obj (op ((proEtBaseChange f).obj U))}
    (hr : ∀ y y', proEtBaseChangeFst f U y = proEtBaseChangeFst f U y' →
      coefficientValue r y = coefficientValue r y') :
    ∃ c : (coefficientSheaf ℓ X).obj.obj (op U), coefficientPullback f (𝟙 _) c = r := by
  let p := proEtBaseChangeFst f U
  let g (u : U.left) : PadicAlgCl ℓ := coefficientValue r (p.surjective u).choose
  have hg (y : ((proEtBaseChange f).obj U).left) : g (p y) = coefficientValue r y :=
    hr _ _ (p.surjective (p y)).choose_spec
  have hg' : Continuous g :=
    (p.isClosedMap.isQuotientMap p.continuous p.surjective).continuous_iff.2
      ((funext hg : g ∘ p = _) ▸ continuous_coefficientValue r)
  refine ⟨⟨⟨⟨g, hg'⟩, fun u ↦ ?_⟩⟩, coefficientSection_ext fun y ↦ hg y⟩
  obtain ⟨O, hO, hu, -⟩ := exists_isAffineOpen_mem_and_subset (x := u) (U := ⊤) trivial
  have : CompactSpace (p ⁻¹ᵁ O) :=
    isCompact_iff_compactSpace.1 (p.isCompact_preimage hO.isCompact)
  obtain ⟨E, hE, h⟩ := exists_finiteDimensional_forall_mem ℓ
    (adicFunctionsComp ℓ (p ⁻¹ᵁ O).ι.base.hom r).down.2
  refine ⟨E, hE, Filter.eventually_of_mem (O.2.mem_nhds hu) fun v hv ↦ ?_⟩
  obtain ⟨y, rfl⟩ := p.surjective v
  exact Set.mem_of_eq_of_mem (hg y) (h ⟨y, hv⟩)

section Basis

/-- The coordinates at a point of the images in the inverse image of sections of a sheaf. -/
noncomputable def IsLocalBasis.matrix {U : X.ProEt} (m : I → F.val.obj (op U))
    (y : ((proEtBaseChange f).obj U).left) : Matrix I I (PadicAlgCl ℓ) :=
  .of fun i ↦ he.value (proEtToTop _) y (F.pullbackMap f (𝟙 _) (m i))

variable {U : X.ProEt} (m : I → F.val.obj (op U)) {y y' : ((proEtBaseChange f).obj U).left}

/-- The matrix depends continuously on the point. -/
theorem IsLocalBasis.continuous_matrix : Continuous (he.matrix m) :=
  _root_.continuous_matrix fun i j ↦
    continuous_coefficientValue (he.coord (proEtToTop _) (F.pullbackMap f (𝟙 _) (m i)) j)

/-- The coordinates of the inverse image of a combination of the sections: the matrix applied to the
values of the coefficients. -/
theorem IsLocalBasis.value_pullbackMap_sum (a : I → (coefficientSheaf ℓ X).obj.obj (op U)) :
    he.value (proEtToTop _) y (F.pullbackMap f (𝟙 _) (∑ i, a i • m i)) = Matrix.vecMul
      (fun i ↦ coefficientValue (a i) (proEtBaseChangeFst f U y)) (he.matrix m y) := by
  have h (s : Finset I) : he.value (proEtToTop _) y (F.pullbackMap f (𝟙 _) (∑ i ∈ s, a i • m i)) =
      ∑ i ∈ s, coefficientValue (a i) (proEtBaseChangeFst f U y) •
        he.value (proEtToTop _) y (F.pullbackMap f (𝟙 _) (m i)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [he.value_zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, map_add, he.value_add, ih, F.pullbackMap_smul, he.value_smul,
        Finset.sum_insert hi]
      rfl
  rw [h]
  exact (Matrix.vecMul_eq_sum _ _).symm

variable [DecidableEq I]

/-- If the matrix is singular at one point of a fibre, it is singular at all of them. -/
theorem IsLocalBasis.det_matrix_eq_zero
    (hy : proEtBaseChangeFst f U y = proEtBaseChangeFst f U y') (h : (he.matrix m y').det = 0) :
    (he.matrix m y).det = 0 := by
  obtain ⟨v, hv, h⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨v, hv, ?_⟩
  have h' := he.value_pullbackMap_eq_zero (∑ i, coefficientConst U (v i) • m i) hy
    ((he.value_pullbackMap_sum m _).trans h)
  exact (he.value_pullbackMap_sum m _).symm.trans h'

variable {m}

/-- If the images of sections are a basis at every point, then they are a basis. -/
theorem IsLocalBasis.exists_coefficient_eq (h : ∀ y, (he.matrix m y).det ≠ 0)
    (s : ((AdicSheaf.pullback ℓ f).obj F).val.obj (op ((proEtBaseChange f).obj U))) :
    ∃ d : I → (coefficientSheaf ℓ Y).obj.obj (op ((proEtBaseChange f).obj U)), ∀ y,
      Matrix.vecMul (fun i ↦ coefficientValue (d i) y) (he.matrix m y) =
        he.value (proEtToTop _) y s := by
  let V := (proEtBaseChange f).obj U
  let R := ULift.{u + 1} (adicFunctions ℓ V.left)
  let A : Matrix I I R := .of fun i ↦ he.coord (proEtToTop _) (F.pullbackMap f (𝟙 _) (m i))
  let ev (y : V.left) : R →+* PadicAlgCl ℓ := coefficientEval V y
  have hev (y : V.left) : A.map (ev y) = he.matrix m y := rfl
  have hA : IsUnit A.det := by
    have h₁ : IsUnit A.det.down := isUnit_adicFunctions fun y ↦ by
      have h₂ : ev y A.det = (he.matrix m y).det := (ev y).map_det A
      exact ne_of_eq_of_ne h₂ (h y)
    exact h₁.map ULift.ringEquiv.symm
  obtain ⟨d, h₁⟩ := Matrix.vecMul_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det A).2 hA)
    (he.coord (proEtToTop _) s)
  refine ⟨d, fun y ↦ ?_⟩
  rw [← hev]
  refine Eq.trans ?_ (congrArg (fun t : I → R ↦ ev y ∘ t) h₁)
  exact funext fun i ↦ ((ev y).map_vecMul A _ i).symm

/-- If the matrix is invertible everywhere, every section is a unique combination of the given ones.
-/
theorem IsLocalBasis.bijective_of_det_ne_zero [UniversallyClosed f] [Surjective f]
    (h : ∀ y, (he.matrix m y).det ≠ 0) : Function.Bijective
      fun a : I → (coefficientSheaf ℓ X).obj.obj (op U) ↦ ∑ i, a i • m i := by
  have h₁ {v w : I → PadicAlgCl ℓ} (y) (h' : Matrix.vecMul v (he.matrix m y) =
      Matrix.vecMul w (he.matrix m y)) : v = w := by
    refine sub_eq_zero.1 (Matrix.eq_zero_of_vecMul_eq_zero (h y) ?_)
    rw [Matrix.sub_vecMul, h', sub_self]
  refine ⟨fun a b hab ↦ funext fun i ↦ coefficientSection_ext fun u ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (proEtBaseChangeFst f U).surjective u
    refine congrFun (h₁ y (v := fun i ↦ coefficientValue (a i) (proEtBaseChangeFst f U y))
      (w := fun i ↦ coefficientValue (b i) (proEtBaseChangeFst f U y)) ?_) i
    rw [← he.value_pullbackMap_sum, ← he.value_pullbackMap_sum]
    exact congrArg _ (congrArg _ hab)
  · obtain ⟨d, hd⟩ := he.exists_coefficient_eq h (F.pullbackMap f (𝟙 _) s)
    have hd' (y y') (hy : proEtBaseChangeFst f U y = proEtBaseChangeFst f U y') (i : I) :
        coefficientValue (d i) y = coefficientValue (d i) y' := by
      refine congrFun (h₁ y (v := fun i ↦ coefficientValue (d i) y)
        (w := fun i ↦ coefficientValue (d i) y') ?_) i
      let t := ∑ i, coefficientConst U (coefficientValue (d i) y') • m i
      have h₂ := he.value_pullbackMap_eq_zero (s - t) hy <| by
        rw [map_sub, he.value_sub, he.value_pullbackMap_sum, ← hd]
        exact sub_self _
      rw [map_sub, he.value_sub, sub_eq_zero, he.value_pullbackMap_sum, ← hd] at h₂
      exact h₂
    choose c hc using fun i ↦ exists_coefficientPullback_eq fun y y' hy ↦ hd' y y' hy i
    refine ⟨c, AdicSheaf.injective_pullbackMap (f := f) U
      (he.eq_of_value (proEtToTop _) fun y ↦ ?_)⟩
    rw [← hd, he.value_pullbackMap_sum]
    simp only [← hc]
    rfl

omit [DecidableEq I] in
/-- The matrix of the restrictions at a point is the matrix at its image. -/
theorem IsLocalBasis.matrix_restrict {V : X.ProEt} (g : V ⟶ U)
    (y : ((proEtBaseChange f).obj V).left) :
    he.matrix (fun i ↦ restrictHom F g (m i)) y =
      he.matrix m (((proEtBaseChange f).map g).left y) := by
  refine congrArg Matrix.of (funext fun i ↦ ?_)
  rw [F.pullbackMap_restrict, Category.id_comp, ← Category.comp_id ((proEtBaseChange f).map g),
    ← F.restrict_pullbackMap, he.value_proEtToTop_restrict, Category.comp_id]

/-- Sections of a sheaf are a local basis if their images in the inverse image are a basis at every
point. -/
theorem IsLocalBasis.of_det_ne_zero [UniversallyClosed f] [Surjective f]
    (h : ∀ y, (he.matrix m y).det ≠ 0) : IsLocalBasis m :=
  isLocalBasis_iff.2 fun V g ↦ he.bijective_of_det_ne_zero (m := fun i ↦ restrictHom F g (m i))
    fun y ↦ by
      rw [he.matrix_restrict]
      exact h _

/-- The coordinates at a point are the unit matrix if the sections induce the basis there. -/
theorem IsLocalBasis.matrix_eq_one {W : Y.ProEt} {g : W ⟶ (proEtBaseChange f).obj U}
    (hm : ∀ i, F.pullbackMap f g (m i) = restrictHom _ (proEtToTop W) (e i)) (w : W.left) :
    he.matrix m (g.left w) = 1 := by
  refine Matrix.ext fun i j ↦ Eq.trans (congrFun ?_ j) Matrix.one_eq_pi_single.symm
  change he.value (proEtToTop _) (g.left w) _ = Pi.single i 1
  rw [← he.value_proEtToTop_restrict, F.restrict_pullbackMap, Category.comp_id, hm, he.value_basis]

/-- The sieve of the morphisms to `V` over whose source there are sections that are a basis at every
point of the base change. -/
def IsLocalBasis.basisSieve (V : X.ProEt) : Sieve V where
  arrows U _ := ∃ m : I → F.val.obj (op U), ∀ y, (he.matrix m y).det ≠ 0
  downward_closed {U U'} _ := fun ⟨m, hm⟩ g ↦ ⟨fun i ↦ restrictHom F g (m i), fun y ↦ by
    rw [he.matrix_restrict]
    exact hm _⟩

/-- Let `f` be universally closed and surjective. Locally there are sections of `F` that are a basis
at every point of the base change. -/
theorem IsLocalBasis.basisSieve_mem [UniversallyClosed f] [Surjective f] (V : X.ProEt) :
    he.basisSieve V ∈ Scheme.ProEt.topology X V := by
  obtain ⟨S, hS, h⟩ := AdicSheaf.exists_pullbackMap_eq_family (𝟙 ((proEtBaseChange f).obj V))
    fun i ↦ restrictHom _ (proEtToTop ((proEtBaseChange f).obj V)) (e i)
  refine mem_topology_of_baseChange hS fun W i hi ↦ ?_
  obtain ⟨U, k, g, m, hk, hm⟩ := h i hi
  let Z : Set ((proEtBaseChange f).obj U).left := {y | (he.matrix m y).det = 0}
  have hZ : IsClosed Z := isClosed_singleton.preimage (he.continuous_matrix m).matrix_det
  let O : U.left.Opens := ⟨(proEtBaseChangeFst f U '' Z)ᶜ,
    ((proEtBaseChangeFst f U).isClosedMap Z hZ).isOpen_compl⟩
  have hO (w : W.left) : proEtBaseChangeFst f U (g.left w) ∈ O := by
    rintro ⟨y, hy, h⟩
    have h₁ := he.det_matrix_eq_zero m h.symm hy
    rw [he.matrix_eq_one (fun j ↦ (hm j).trans ?_) w, Matrix.det_one] at h₁
    · exact one_ne_zero h₁
    · rw [restrictHom_restrictHom, proEtToTop_unique (i ≫ proEtToTop _)]
  let a : W.left ⟶ (proEtOpen U O).left :=
    IsOpenImmersion.lift (proEtOpenι U O).left (g.left ≫ proEtBaseChangeFst f U) (by
      rintro _ ⟨w, rfl⟩
      exact ⟨⟨_, hO w⟩, rfl⟩)
  have ha : a ≫ (proEtOpenι U O).left = g.left ≫ proEtBaseChangeFst f U :=
    IsOpenImmersion.lift_fac _ _ _
  let b : W ⟶ (proEtBaseChange f).obj (proEtOpen U O) := proEtLift f a <| by
    rw [← show (proEtOpenι U O).left ≫ U.hom = (proEtOpen U O).hom from Over.w _, ← Category.assoc,
      ha, Category.assoc, show proEtBaseChangeFst f U ≫ U.hom = ((proEtBaseChange f).obj U).hom ≫ f
        from pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ f) (Over.w g.hom)
  have hb : b ≫ (proEtBaseChange f).map (proEtOpenι U O) = g := proEtBaseChange_hom_ext f <| by
    refine (Category.assoc _ _ _).trans ?_
    rw [(isPullback_proEtBaseChangeFst f (proEtOpenι U O)).w, ← Category.assoc, proEtLift_fst, ha]
  refine ⟨_, proEtOpenι U O ≫ k, b, ?_, fun i ↦ restrictHom F (proEtOpenι U O) (m i), fun y h ↦ ?_⟩
  · rw [Functor.map_comp, ← Category.assoc, hb, hk, Category.comp_id]
  · rw [he.matrix_restrict] at h
    refine (proEtBaseChangeFst f (proEtOpen U O) y).2 ⟨_, h, ?_⟩
    exact congrArg (fun c : ((proEtBaseChange f).obj (proEtOpen U O)).left ⟶ U.left ↦ c y)
      (isPullback_proEtBaseChangeFst f (proEtOpenι U O)).w

end Basis

/-- A free sheaf of finite rank has a local basis over the scheme. -/
theorem exists_isLocalBasis_of_iso_free {F : AdicSheaf ℓ X} {I : Type (u + 1)} [Fintype I]
    (φ : F ≅ SheafOfModules.free I) :
    ∃ e : I → F.val.obj (op (.mk (𝟙 X))), IsLocalBasis e :=
  (nonempty_over_iso_free_iff (M := F) (V := Scheme.ProEt.mk (𝟙 X))).1
    ⟨(SheafOfModules.overFunctor _ _).mapIso φ ≪≫ overFreeIso (R := coefficientSheaf ℓ X) _ I⟩

/-- A sheaf is lisse if its inverse image along a universally closed surjective morphism is free of
finite rank. -/
theorem AdicSheaf.IsLisse.of_pullback_iso_free [UniversallyClosed f] [Surjective f]
    {I : Type (u + 1)} [Finite I] (φ : (AdicSheaf.pullback ℓ f).obj F ≅ SheafOfModules.free I) :
    F.IsLisse := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨e, he⟩ := exists_isLocalBasis_of_iso_free φ
  refine isLisse_iff_forall_mem.2 fun V ↦
    (Scheme.ProEt.topology X).superset_covering ?_ (he.basisSieve_mem V)
  exact fun U k ⟨m, hm⟩ ↦ ⟨_, _, (he.of_det_ne_zero hm).reindex (Fintype.equivFin I).symm⟩

end ComparisonTheorems.GeometricCanonicalBasis
