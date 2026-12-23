/-
Vanishing of the relative cohomology of an open set in one degree.
-/
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.MicrolocalSheaf.Manifold.OpenEmbedding
import Canon.Lemmas.MicrolocalSheaf.Manifold.ProjectionModel

/-!
# Relative cohomology in one degree

The relative cohomology of an open set in one degree, with coefficients in an object of the derived
category of sheaves, can be computed by K-injective complexes and by bounded below complexes of
flasque sheaves.

## Main definitions

* `FurtherNotions.VanishingExt.ClassesVanish K i Ω V`: the cohomology of `V` relative to `V ⊓ Ω` with
  coefficients in `K` is zero in degree `i`.

## Main results

* `FurtherNotions.VanishingExt.classesVanish_Q_iff`: this by a K-injective complex.
* `FurtherNotions.VanishingExt.classesVanish_inverseImage_iff`: open embeddings.
* `FurtherNotions.VanishingExt.forall_isRelCoboundary_iff`: surjectivity of restriction in the degree
  below and injectivity in the degree itself.
* `FurtherNotions.VanishingExt.ClassesVanish.isRelCoboundary`,
  `FurtherNotions.VanishingExt.relAcyclicAt_of_supportStalkVanishes`: complexes of flasque sheaves.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite Topology TopCat.SheafComplex
open TopCat.Sheaf.Microlocal CochainComplex MicrolocalSheaf

noncomputable section

namespace FurtherNotions.VanishingExt

section Derived

variable {k : Type u} [Ring k] {X Y : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) Y)]

/-- The cohomology of `V` relative to `V ⊓ Ω` with coefficients in `K` is zero in degree `i`. -/
def ClassesVanish (K : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)) (i : ℤ)
    (Ω V : Opens X) : Prop :=
  ∀ s : (DerivedCategory.singleFunctor _ 0).obj (relativeOpenSheaf k Ω V) ⟶ K⟦i⟧, s = 0

variable {K L : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)} {i : ℤ} {Ω V : Opens X}

/-- It only depends on the object up to isomorphism. -/
theorem ClassesVanish.of_iso (h : ClassesVanish K i Ω V) (e : K ≅ L) : ClassesVanish L i Ω V :=
  fun s => by
    rw [← cancel_mono ((CategoryTheory.shiftFunctor _ i).map e.inv), zero_comp]
    exact h _

/-- There are no classes in negative degrees. -/
theorem classesVanish_of_neg (hK : K.IsGE 0) (hi : i < 0) : ClassesVanish K i Ω V := fun s =>
  have : (K⟦i⟧).IsGE (-i) := DerivedCategory.TStructure.t.isGE_shift _ 0 i (-i) (by lia)
  DerivedCategory.TStructure.t.zero s 0 (-i) (by lia)

/-- For a K-injective complex the classes are the relative cocycles modulo coboundaries. -/
theorem classesVanish_Q_iff {I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ}
    [I.IsKInjective] : ClassesVanish (DerivedCategory.Q.obj I) i Ω V ↔
      ∀ c : sec I i V, IsRelCocycle Ω c → IsRelCoboundary Ω c := by
  constructor
  · intro h c hc
    obtain ⟨f, rfl⟩ := exists_relSection hc.2
    obtain ⟨g, hg⟩ := (DerivedCategory.homClass_eq_zero_iff f
      ((isRelCocycle_relSection_iff f).1 hc)).1 (h _)
    exact ⟨relSection I g, isRel_relSection g, by rw [← relSection_comp_d, hg]⟩
  · intro h s
    obtain ⟨f, hf, rfl⟩ := DerivedCategory.homClass_surjective s
    obtain ⟨b, hb, hdb⟩ := h _ ((isRelCocycle_relSection_iff f).2 hf)
    obtain ⟨g, rfl⟩ := exists_relSection hb
    exact (DerivedCategory.homClass_eq_zero_iff f hf).2
      ⟨g, relSection_injective (by rw [relSection_comp_d, hdb])⟩

/-- Relative classes of an inverse image along an open embedding are those on the image. -/
theorem classesVanish_inverseImage_iff {j : X ⟶ Y} {Ω' : Opens Y}
    (hΩ : (Opens.map j).obj Ω' = Ω) (hj : IsOpenEmbedding j)
    (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) Y)) :
    ClassesVanish ((derivedInverseImage k j).obj F) i Ω V ↔
      ClassesVanish F i Ω' (hj.functor.obj V) := by
  have := hj.functor_isContinuous
  subst hΩ
  let e := relativeClassEquiv (Ω := (Opens.map j).obj Ω') (Ω' := Ω') hj.functor
    (fun V => Opens.ext (Set.image_inter_preimage _ _ _)) (extendByZeroAdjunction hj) (Iso.refl _)
    V F i
  have he : e 0 = 0 := relativeClassEquiv_zero ..
  exact ⟨fun h s => e.injective ((h _).trans he.symm), fun h s =>
    (e.apply_symm_apply s).symm.trans ((congrArg e (h _)).trans he)⟩

variable {F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ} {W : Opens X}

omit [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)] in
/-- Vanishing of the relative cohomology is surjectivity of restriction in the degree below and
injectivity in the degree itself. -/
theorem forall_isRelCoboundary_iff (hfl : ∀ i, (F.X i).IsFlasque) {V₀ : Opens X} (h : V₀ ≤ V)
    (hΩ : V ⊓ Ω = V₀) :
    (∀ c : sec F (i + 1) V, IsRelCocycle Ω c → IsRelCoboundary Ω c) ↔
      Function.Injective (cohomologyRes F (i := i + 1) h) ∧
        Function.Surjective (cohomologyRes F (i := i) h) := by
  subst hΩ
  rw [← resInjective_iff, ← resSurjective_iff]
  constructor
  · refine fun hv => ⟨fun c hc hb => ?_, fun c hc => ?_⟩
    · obtain ⟨b, -, hb⟩ := hb
      have := hfl (i + 1 - 1)
      obtain ⟨b', rfl⟩ := res_surjective (F := F) h b
      obtain ⟨e, he, hde⟩ := hv (c - diff F (i + 1 - 1) (i + 1) V b') ⟨fun j => by
        rw [map_sub, hc.1, diff_diff, sub_zero], by
          rw [IsRel, map_sub, res_diff, hb, sub_self]⟩
      exact ⟨e + b', isRel_bot _, by rw [map_add, hde, sub_add_cancel]⟩
    · have := hfl i
      obtain ⟨c', rfl⟩ := res_surjective (F := F) h c
      obtain ⟨e, he, hde⟩ := (hv (diff F i (i + 1) V c') ⟨fun j => diff_diff _, by
        rw [IsRel, res_diff, hc.1]⟩).exists_diff rfl
      refine ⟨c' - e, ⟨fun j => ?_, isRel_bot _⟩, ?_⟩
      · by_cases hj : i + 1 = j
        · subst hj
          rw [map_sub, hde, sub_self]
        · exact diff_of_ne hj _
      · rw [map_sub, show res F h e = 0 from he, sub_zero, sub_self]
        exact isRelCoboundary_zero
  · rintro ⟨hinj, hsurj⟩ c hc
    obtain ⟨b, -, hb⟩ := (hinj c ⟨hc.1, isRel_bot _⟩ (by
      rw [show res F h c = 0 from hc.2]
      exact isRelCoboundary_zero)).exists_diff (i := i) rfl
    obtain ⟨z, hz, hzb⟩ := hsurj (res F h b) ⟨fun j => by
      by_cases hj : i + 1 = j
      · subst hj
        rw [← res_diff, hb]
        exact hc.2
      · exact diff_of_ne hj _, isRel_bot _⟩
    obtain ⟨e, -, he⟩ := hzb
    have := hfl (i - 1)
    obtain ⟨e', rfl⟩ := res_surjective (F := F) h e
    have hrel : IsRel Ω (b - z + diff F (i - 1) i V e') := by
      rw [IsRel, map_add, map_sub, res_diff, he]
      abel
    have := hrel.isRelCoboundary_diff (k := i + 1)
    rwa [map_add, map_sub, hb, hz.1, sub_zero, diff_diff, add_zero] at this

end Derived

/-! ### Complexes of flasque sheaves

A quasi-isomorphism of bounded below complexes of flasque sheaves is injective on relative cocycles
modulo relative coboundaries, as its mapping cone has no relative cohomology.  So a bounded below
complex of flasque sheaves whose object of the derived category has no relative classes in a degree
has no relative cohomology in that degree. -/

variable {k : Type u} [Ring k] {X : TopCat.{u}} {A B : TopCat.Sheaf (ModuleCat.{u} k) X}
  {V W : Opens X}

/-- The map on the sections over an open set. -/
abbrev onSections (f : A ⟶ B) (V : Opens X) : A.presheaf.obj (op V) →ₗ[k] B.presheaf.obj (op V) :=
  (f.hom.app (op V)).hom

/-- The maps on sections commute with restriction. -/
theorem map_onSections (f : A ⟶ B) (h : V ≤ W) (s : A.presheaf.obj (op W)) :
    B.presheaf.map (homOfLE h).op (onSections f W s) =
      onSections f V (A.presheaf.map (homOfLE h).op s) :=
  (ConcreteCategory.congr_hom (f.hom.naturality (homOfLE h).op) s).symm

variable {F I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ} (u : F ⟶ I)

/-- A section of the mapping cone is the sum of its two parts. -/
theorem mappingCone_section_eq (n : ℤ) (s : sec (mappingCone u) n V) :
    onSections ((mappingCone.inl u).v (n + 1) n (by lia)) V
        (onSections ((mappingCone.fst u).1.v n (n + 1) rfl) V s) +
      onSections ((mappingCone.inr u).f n) V
        (onSections ((mappingCone.snd u).v n n (add_zero n)) V s) = s :=
  congrArg (fun f => onSections f V s) (mappingCone.id_X u n (n + 1) rfl)

/-- The mapping cone of a map of complexes of flasque sheaves consists of flasque sheaves. -/
theorem isFlasque_mappingCone_X (hF : ∀ i, (F.X i).IsFlasque) (hI : ∀ i, (I.X i).IsFlasque)
    (n : ℤ) : ((mappingCone u).X n).IsFlasque := by
  refine ⟨fun {U V} i => (ModuleCat.epi_iff_surjective _).2 fun s => ?_⟩
  have := hF (n + 1)
  have := hI n
  obtain ⟨a, ha⟩ := res_surjective (F := F) (i := n + 1) i.unop.le
    (onSections ((mappingCone.fst u).1.v n (n + 1) rfl) V.unop s)
  obtain ⟨b, hb⟩ := res_surjective (F := I) (i := n) i.unop.le
    (onSections ((mappingCone.snd u).v n n (add_zero n)) V.unop s)
  refine ⟨onSections ((mappingCone.inl u).v (n + 1) n (by lia)) U.unop a +
    onSections ((mappingCone.inr u).f n) U.unop b, ?_⟩
  refine (map_add _ _ _).trans (Eq.trans ?_ (mappingCone_section_eq u n s))
  exact congrArg₂ (· + ·) ((map_onSections _ i.unop.le a).trans (congrArg _ ha))
    ((map_onSections _ i.unop.le b).trans (congrArg _ hb))

variable {u} {i j : ℤ} {Ω : Opens X}

/-- A relative primitive of the image of a cocycle is a relative cocycle of the mapping cone. -/
theorem isRelCocycle_inl_sub_inr (hj : j + 1 = i) {c : sec F i V} (hc : IsRelCocycle Ω c)
    {b : sec I j V} (hb : IsRel Ω b) (hdb : diff I j i V b = onSections (u.f i) V c) :
    IsRelCocycle Ω (onSections ((mappingCone.inl u).v i j (by lia)) V c -
      onSections ((mappingCone.inr u).f j) V b : sec (mappingCone u) j V) := by
  refine ⟨fun l => ?_, IsRel.sub
    ((map_onSections _ _ _).trans ((congrArg _ hc.2).trans (map_zero _)))
    ((map_onSections _ _ _).trans ((congrArg _ hb).trans (map_zero _)))⟩
  by_cases hl : j + 1 = l
  · obtain rfl : i = l := by omega
    have h₁ : diff (mappingCone u) j i V (onSections ((mappingCone.inl u).v i j (by lia)) V c) =
        onSections ((mappingCone.inr u).f i) V (onSections (u.f i) V c) -
          onSections ((mappingCone.inl u).v (i + 1) i (by lia)) V (diff F i (i + 1) V c) :=
      congrArg (fun f => onSections f V c)
        (mappingCone.inl_v_d u i j (i + 1) (by lia) (by lia))
    have h₂ : diff (mappingCone u) j i V (onSections ((mappingCone.inr u).f j) V b) =
        onSections ((mappingCone.inr u).f i) V (diff I j i V b) :=
      congrArg (fun f => onSections f V b) (mappingCone.inr_f_d u j i)
    rw [map_sub, h₁, h₂, hdb, hc.1, map_zero, sub_zero, sub_self]
  · exact diff_of_ne hl _

/-- A relative coboundary of the mapping cone gives one of the source. -/
theorem isRelCoboundary_of_inl_sub_inr (hj : j + 1 = i) {c : sec F i V} {b : sec I j V}
    (h : IsRelCoboundary Ω (onSections ((mappingCone.inl u).v i j (by lia)) V c -
      onSections ((mappingCone.inr u).f j) V b : sec (mappingCone u) j V)) :
    IsRelCoboundary Ω c := by
  obtain ⟨l, hl⟩ : ∃ l, l + 1 = j := ⟨j - 1, by omega⟩
  obtain ⟨y, hy, hdy⟩ := h.exists_diff hl
  have h₁ := congrArg (onSections ((mappingCone.fst u).1.v j i hj) V) hdy
  have h₂ : onSections ((mappingCone.fst u).1.v j i hj) V (diff (mappingCone u) l j V y) =
      -diff F j i V (onSections ((mappingCone.fst u).1.v l j hl) V y) :=
    congrArg (fun f => onSections f V y) (mappingCone.d_fst_v u l j i hl hj)
  have h₃ : onSections ((mappingCone.fst u).1.v j i hj) V
      (onSections ((mappingCone.inl u).v i j (by lia)) V c) = c :=
    congrArg (fun f => onSections f V c) (mappingCone.inl_v_fst_v u i j hj)
  have h₄ : onSections ((mappingCone.fst u).1.v j i hj) V
      (onSections ((mappingCone.inr u).f j) V b) = 0 :=
    congrArg (fun f => onSections f V b) (mappingCone.inr_f_fst_v u j i hj)
  rw [h₂, map_sub, h₃, h₄, sub_zero, ← map_neg] at h₁
  rw [← h₁]
  exact IsRel.isRelCoboundary_diff ((map_neg _ _).trans (neg_eq_zero.2
    ((map_onSections _ _ _).trans ((congrArg _ hy).trans (map_zero _)))))

variable {n₀ m₀ : ℤ} (hF : ∀ i, (F.X i).IsFlasque) (hFb : ∀ i < n₀, IsZero (F.X i))
  (hI : ∀ i, (I.X i).IsFlasque) (hIb : ∀ i < m₀, IsZero (I.X i))

/-- An acyclic bounded below complex of flasque sheaves has no relative cohomology. -/
theorem isRelCoboundary_of_acyclic {n₀ : ℤ} (hF : ∀ i, (F.X i).IsFlasque)
    (hFb : ∀ i < n₀, IsZero (F.X i)) (h : F.Acyclic) {c : sec F i V} (hc : IsRelCocycle Ω c) :
    IsRelCoboundary Ω c :=
  isRelCoboundary_of_forall_relAcyclicAt hF hFb _ _ le_top
    (fun _ _ => relAcyclicAt_of_forall_relAcyclicAt_bot hF hFb (O := ⊤)
      (fun x _ => (relAcyclicAt_bot_iff x).2 fun j => ShortComplex.Exact.map (h j)
        (TopCat.Sheaf.Microlocal.moduleStalk k x)) Ω trivial) c hc

include hF hFb hI hIb in
/-- A quasi-isomorphism of bounded below complexes of flasque sheaves detects relative
coboundaries. -/
theorem isRelCoboundary_of_quasiIso [QuasiIso u] {c : sec F i V} (hc : IsRelCocycle Ω c)
    (h : IsRelCoboundary (F := I) Ω (onSections (u.f i) V c)) : IsRelCoboundary Ω c := by
  have hFb' : F.IsStrictlyGE n₀ := (isStrictlyGE_iff _ _).2 hFb
  have hIb' : I.IsStrictlyGE m₀ := (isStrictlyGE_iff _ _).2 hIb
  have := isStrictlyGE_mappingCone u n₀ m₀ (min (n₀ - 1) m₀)
  obtain ⟨b, hb, hdb⟩ := h
  exact isRelCoboundary_of_inl_sub_inr (u := u) (sub_add_cancel i 1)
    (isRelCoboundary_of_acyclic (isFlasque_mappingCone_X u hF hI)
      (fun i hi => (mappingCone u).isZero_of_isStrictlyGE (min (n₀ - 1) m₀) i hi)
      ((quasiIso_iff_acyclic_mappingCone u).1 inferInstance)
      (isRelCocycle_inl_sub_inr (sub_add_cancel i 1) hc hb hdb))

/-- The image of a relative cocycle is one. -/
theorem isRelCocycle_map (u : F ⟶ I) {c : sec F i V} (hc : IsRelCocycle Ω c) :
    IsRelCocycle (F := I) Ω (onSections (u.f i) V c) := by
  refine ⟨fun j => ?_, (map_onSections _ _ _).trans ((congrArg _ hc.2).trans (map_zero _))⟩
  have h : diff I i j V (onSections (u.f i) V c) = onSections (u.f j) V (diff F i j V c) :=
    congrArg (fun f => onSections f V c) (u.comm i j)
  rw [h, hc.1, map_zero]

variable [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

include hFb in
/-- A bounded below complex has a quasi-isomorphism to a K-injective complex of flasque sheaves. -/
theorem exists_quasiIso_injective : ∃ (I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ)
    (m₀ : ℤ) (u : F ⟶ I), (∀ i < m₀, IsZero (I.X i)) ∧ (∀ i, (I.X i).IsFlasque) ∧
      I.IsKInjective ∧ QuasiIso u := by
  have hFb' : F.IsStrictlyGE n₀ := (isStrictlyGE_iff _ _).2 hFb
  obtain ⟨I, m₀, hIb, hIi, hIK, ⟨e⟩⟩ :=
    exists_injective_complex ⟨DerivedCategory.Q.obj F, n₀, inferInstance⟩
  obtain ⟨u, hu⟩ := DerivedCategory.Q_map_surjective_of_isKInjective F I e.inv
  have : IsIso (DerivedCategory.Q.map u) := by
    rw [show DerivedCategory.Q.map u = e.inv from hu]
    infer_instance
  exact ⟨I, m₀, u, hIb, fun i => isFlasque_of_injective (I.X i), hIK,
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ u).1 this⟩

include hF hFb in
/-- A bounded below complex of flasque sheaves whose object of the derived category has no relative
classes in a degree has no relative cohomology in that degree. -/
theorem ClassesVanish.isRelCoboundary (h : ClassesVanish (DerivedCategory.Q.obj F) i Ω V)
    {c : sec F i V} (hc : IsRelCocycle Ω c) : IsRelCoboundary Ω c := by
  obtain ⟨I, m₀, u, hIb, hI, hIK, hu⟩ := exists_quasiIso_injective hFb
  exact isRelCoboundary_of_quasiIso (u := u) hF hFb hI hIb hc (classesVanish_Q_iff.1
    (h.of_iso (asIso (DerivedCategory.Q.map u))) _ (isRelCocycle_map u hc))

include hF hFb in
/-- A bounded below complex of flasque sheaves is acyclic relative to an open set at a point at
which the stalk of its sections supported outside that set vanishes. -/
theorem relAcyclicAt_of_supportStalkVanishes {x : X}
    (h : SupportStalkVanishes Ω x (DerivedCategory.Q.obj F)) : RelAcyclicAt F Ω ⊤ x := by
  obtain ⟨I, m₀, u, hIb, hI, hIK, hu⟩ := exists_quasiIso_injective hFb
  intro i V hxV c hc
  obtain ⟨W, hW, hxW, hb⟩ := (supportStalkVanishes_iff_relAcyclicAt Ω x).1
    (h.of_iso (asIso (DerivedCategory.Q.map u))) i V hxV _ (isRelCocycle_map u hc)
  refine ⟨W, hW, hxW, isRelCoboundary_of_quasiIso (u := u) hF hFb hI hIb (hc.res _) ?_⟩
  exact (map_onSections (u.f i) (inf_le_inf_right ⊤ hW) c).subst
    (motive := fun s => IsRelCoboundary (F := I) Ω s) hb

end FurtherNotions.VanishingExt

end
