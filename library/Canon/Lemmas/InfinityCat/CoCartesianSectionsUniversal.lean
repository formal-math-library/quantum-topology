import Canon.Lemmas.InfinityCat.CoCartesianSectionsHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestriction
import Canon.Lemmas.InfinityCat.LocalAlongExistence
import Canon.Lemmas.InfinityCat.MarkedFamiliesLocal

/-!
# CoCartesian sections do not see universal maps

Let `q : X ⟶ S` be a coCartesian fibration over a quasicategory, `χ : D ⊗ Z ⟶ S` with `Z` a
quasicategory and `a : K ⟶ L` any map over `D`.  If every left fibration of marked families over
`D` is local along `a`, restriction of coCartesian sections along `a` is an equivalence.  In
particular it is one along every left anodyne map, and along the unit of a sheafification when
coCartesian sections descend along the covers.  The map need not be a monomorphism: it factors
through its cylinder, whose base is left anodyne in it.

## Main results

* `InfinityCat.isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong`: the criterion.
* `InfinityCat.isEquivalence_coCartesianSectionsRestrict_of_leftAnodyne`: left anodyne maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S D K L M Z : SSet.{u}} {q : X ⟶ S}

/-- Restriction along a composite is the composite of the restrictions. -/
theorem coCartesianSectionsRestrict_comp (g : M ⊗ Z ⟶ S) (j : K ⟶ L) (r : L ⟶ M) :
    coCartesianSectionsRestrict q g r ≫ coCartesianSectionsRestrict q (r ▷ Z ≫ g) j =
      coCartesianSectionsRestrict q g (j ≫ r) ≫
        Subcomplex.homOfLE (le_of_eq (by rw [comp_whiskerRight, Category.assoc])) := by
  rw [← cancel_mono (coCartesianSections q (j ▷ Z ≫ r ▷ Z ≫ g)).ι, Category.assoc,
    Category.assoc, Subcomplex.homOfLE_ι, coCartesianSectionsRestrict, coCartesianSectionsRestrict,
    coCartesianSectionsRestrict, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Subcomplex.lift_ι,
    MonoidalClosed.pre_map, NatTrans.comp_app, comp_whiskerRight, Category.assoc]

/-- The identification of the coCartesian sections over equal families is an equivalence. -/
theorem isEquivalence_homOfLE_of_eq [Quasicategory Z] [InnerFibration q] {g g' : L ⊗ Z ⟶ S}
    (h : g = g') (hle : coCartesianSections q g ≤ coCartesianSections q g') :
    IsEquivalence (Subcomplex.homOfLE hle) := by
  subst h
  have := quasicategory_coCartesianSections_of_innerFibration q g
  rw [show Subcomplex.homOfLE hle = 𝟙 _ from rfl]
  exact ⟨‹_›, ‹_›, 𝟙 _, by rw [Category.comp_id]; exact areNaturallyEquivalent_refl _,
    by rw [Category.comp_id]; exact areNaturallyEquivalent_refl _⟩

/-- Restriction along a map with an inverse is an equivalence. -/
theorem isEquivalence_coCartesianSectionsRestrict_of_inverse [Quasicategory Z] [InnerFibration q]
    [Quasicategory X] (g : L ⊗ Z ⟶ S) (a : K ⟶ L) (b : L ⟶ K) (hab : a ≫ b = 𝟙 K)
    (hba : b ≫ a = 𝟙 L) : IsEquivalence (coCartesianSectionsRestrict q g a) :=
  (isEquivalence_of_homotopyEquivalence_over q (g' := a ▷ Z ≫ g) (b := b)
    (by rw [← comp_whiskerRight_assoc, hba, id_whiskerRight, Category.id_comp])
    (fst L Δ[1]) (ι₀_fst _) (by rw [ι₁_fst, hba]) rfl
    (fst K Δ[1]) (by rw [ι₀_fst, hab]) (ι₁_fst _) rfl
    (coCartesianSectionsRestrict q g a) (Subcomplex.lift_ι _ _)).1

/-- A left fibration local along a composite and along the second map is local along the first. -/
theorem isLocalAlong_of_comp {B : SSet.{u}} {T T' T'' : Over B} {i : T ⟶ T'} {r : T' ⟶ T''}
    {W : Over B} (h : IsLocalAlong (i ≫ r) W) (hr : IsLocalAlong r W) : IsLocalAlong i W := by
  have e : overSHomPrecomp (i ≫ r) W = overSHomPrecomp r W ≫ overSHomPrecomp i W := by
    ext n σ
    rfl
  rw [IsLocalAlong, e] at h
  exact IsEquivalence.of_comp_left hr h

variable [Quasicategory S] [Quasicategory Z] {χ : D ⊗ Z ⟶ S}

/-- Restriction along a monomorphism over `D` along which the marked families are local is an
equivalence. -/
theorem isEquivalence_coCartesianSectionsRestrict_of_mono (hq : IsCoCartesianFibration q)
    (c : L ⟶ D) (j : K ⟶ L) [Mono j]
    (h : ∀ (z : Z _⦋0⦌) (T : SSet.{u}),
      IsLocalAlong (Over.homMk j : Over.mk (j ≫ c) ⟶ Over.mk c)
        (Over.mk (markedFamiliesProj q (lift (𝟙 D) (SSet.const z) ≫ χ) T))) :
    IsEquivalence (coCartesianSectionsRestrict q (c ▷ Z ≫ χ) j) := by
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  let R := Subcomplex.range j
  let e : K ⟶ (R : SSet.{u}) := Subcomplex.toRange j
  have he : e ≫ R.ι = j := Subcomplex.toRange_ι j
  have hR : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (coCartesianSectionsRestrict q (c ▷ Z ≫ χ) R.ι) := by
    refine rlp_coCartesianSectionsRestrict hq fun z => ?_
    have hz : lift (𝟙 L) (SSet.const z) ≫ c ▷ Z ≫ χ =
        c ≫ lift (𝟙 D) (SSet.const z) ≫ χ := by
      rw [lift_whiskerRight_assoc, Category.id_comp, ← Category.assoc c, comp_lift,
        Category.comp_id, comp_const]
    rw [hz]
    refine isStablyExtendable_of_restricts hq fun T => ?_
    have hV := leftFibrations_markedFamiliesProj hq (lift (𝟙 D) (SSet.const z) ≫ χ) T
    let g : Over.mk (R.ι ≫ c) ⟶ Over.mk c := Over.homMk R.ι
    let g' : Over.mk c ⟶ Over.mk c := 𝟙 _
    let p : Over.mk (j ≫ c) ⟶ Over.mk (R.ι ≫ c) :=
      Over.homMk e (by change e ≫ R.ι ≫ c = j ≫ c; rw [reassoc_of% he])
    let W : Over D := Over.mk (markedFamiliesProj q (lift (𝟙 D) (SSet.const z) ≫ χ) T)
    refine (isLocalAlong_iff_restricts g hV).1 ?_
    have hp : IsLocalAlong p W :=
      isLocalAlong_of_leftAnodyne p (show leftAnodyne e from MorphismProperty.llp_of_isIso _ _) hV
    have hpg : p ≫ g = Over.homMk j := Over.OverMorphism.ext he
    have hj : IsLocalAlong (p ≫ g) W := hpg ▸ h z T
    have e' : overSHomPrecomp (p ≫ g) W = overSHomPrecomp g W ≫ overSHomPrecomp p W := by
      ext n σ
      rfl
    rw [IsLocalAlong, e'] at hj
    exact IsEquivalence.of_comp_right hp hj
  have h₁ : IsEquivalence (coCartesianSectionsRestrict q (c ▷ Z ≫ χ) R.ι) := by
    have := quasicategory_coCartesianSections_of_innerFibration q (c ▷ Z ≫ χ)
    have := quasicategory_coCartesianSections_of_innerFibration q (R.ι ▷ Z ≫ c ▷ Z ≫ χ)
    exact isEquivalence_of_trivialFibration _
      fun n => hR _ (MorphismProperty.monomorphisms.infer_property _)
  have h₂ := isEquivalence_coCartesianSectionsRestrict_of_inverse (q := q)
    (R.ι ▷ Z ≫ c ▷ Z ≫ χ) e (inv e) (IsIso.hom_inv_id e) (IsIso.inv_hom_id e)
  have h₃ := h₁.comp h₂
  rw [coCartesianSectionsRestrict_comp] at h₃
  have h₄ := IsEquivalence.of_comp_right (isEquivalence_homOfLE_of_eq
    (by rw [comp_whiskerRight, Category.assoc]) _) h₃
  rw [he] at h₄
  exact h₄

/-- The start of a cylinder is left anodyne. -/
theorem leftAnodyne_ι₀ (K : SSet.{u}) : leftAnodyne (ι₀ : K ⟶ K ⊗ Δ[1]) := by
  intro V T p hp
  refine ⟨fun {u v} sq => ?_⟩
  let u₀ : ((⊥ : K.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ V :=
    { app := fun Δ => ↾fun x => (x.1.2 : False).elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => (x.1.2 : False).elim }
  obtain ⟨l, hl, -, hl₀⟩ := hp.exists_homotopy_lift (⊥ : K.Subcomplex).ι v u₀ u
    (NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => (x.1.2 : False).elim))
    sq.w
    (NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => (x.2 : False).elim))
  exact ⟨⟨⟨l, hl₀, hl⟩⟩⟩

/-- The free end of a mapping cylinder is a monomorphism. -/
theorem mono_ι₁_inr (a : K ⟶ L) :
    Mono (ι₁ ≫ pushout.inr a (ι₀ : K ⟶ K ⊗ Δ[1])) := by
  have : ∀ Δ, Mono ((ι₁ ≫ pushout.inr a (ι₀ : K ⟶ K ⊗ Δ[1])).app Δ) := fun Δ => by
    refine (mono_iff_injective _).2 fun x y hxy => ?_
    classical
    let one : (Δ[1] : SSet.{u}).obj Δ := stdSimplex.const 1 1 Δ
    have sq := (IsPushout.of_hasPushout a (ι₀ : K ⟶ K ⊗ Δ[1])).map
      ((evaluation SimplexCategoryᵒᵖ (Type u)).obj Δ)
    let g : (pushout a (ι₀ : K ⟶ K ⊗ Δ[1])).obj Δ ⟶ Option (K.obj Δ) :=
      sq.desc (↾fun _ => none) (↾fun z => if z.2 = one then some z.1 else none)
        (ConcreteCategory.hom_ext _ _ fun z => by
          change none = if ((ι₀ : K ⟶ K ⊗ Δ[1]).app Δ z).2 = one then _ else none
          rw [if_neg]
          intro h
          exact zero_ne_one (α := Fin 2) (congrArg (fun w => stdSimplex.asOrderHom w 0) h))
    have hg : ∀ z : K.obj Δ, g ((ι₁ ≫ pushout.inr a (ι₀ : K ⟶ K ⊗ Δ[1])).app Δ z) = some z :=
      fun z => by
      refine (ConcreteCategory.congr_hom (sq.inr_desc _ _ _)
        ((ι₁ : K ⟶ K ⊗ Δ[1]).app Δ z)).trans ?_
      exact if_pos rfl
    exact Option.some_injective _ ((hg x).symm.trans ((congrArg g hxy).trans (hg y)))
  exact NatTrans.mono_of_mono_app _

/-- **Restriction of coCartesian sections along a map over `D` along which all left fibrations of
marked families are local is an equivalence.** -/
theorem isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong (hq : IsCoCartesianFibration q)
    (c : L ⟶ D) (a : K ⟶ L)
    (h : ∀ (z : Z _⦋0⦌) (T : SSet.{u}),
      IsLocalAlong (Over.homMk a : Over.mk (a ≫ c) ⟶ Over.mk c)
        (Over.mk (markedFamiliesProj q (lift (𝟙 D) (SSet.const z) ≫ χ) T))) :
    IsEquivalence (coCartesianSectionsRestrict q (c ▷ Z ≫ χ) a) := by
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  let M : SSet.{u} := pushout a (ι₀ : K ⟶ K ⊗ Δ[1])
  let s : L ⟶ M := pushout.inl _ _
  let j : K ⟶ M := ι₁ ≫ pushout.inr _ _
  have : Mono j := mono_ι₁_inr a
  let r : M ⟶ L := pushout.desc (𝟙 L) (fst K Δ[1] ≫ a)
    (by rw [Category.comp_id, ι₀_fst_assoc])
  have hsr : s ≫ r = 𝟙 L := pushout.inl_desc _ _ _
  have hjr : j ≫ r = a := by rw [Category.assoc, pushout.inr_desc, ι₁_fst_assoc]
  have : IsSplitMono s := IsSplitMono.mk' ⟨r, hsr⟩
  have hs : leftAnodyne s :=
    MorphismProperty.of_isPushout (P := SSet.leftFibrations.{u}.llp)
      (IsPushout.of_hasPushout a (ι₀ : K ⟶ K ⊗ Δ[1])) (leftAnodyne_ι₀ K)
  have hV := fun z T => leftFibrations_markedFamiliesProj hq (lift (𝟙 D) (SSet.const z) ≫ χ) T
  have hs' := isEquivalence_coCartesianSectionsRestrict_of_mono (χ := χ) hq (r ≫ c) s fun z T =>
    isLocalAlong_of_leftAnodyne _ hs (hV z T)
  have hj' := isEquivalence_coCartesianSectionsRestrict_of_mono (χ := χ) hq (r ≫ c) j fun z T => by
    let sO : Over.mk c ⟶ Over.mk (r ≫ c) :=
      Over.homMk s (by change s ≫ r ≫ c = c; rw [reassoc_of% hsr])
    let rO : Over.mk (r ≫ c) ⟶ Over.mk c := Over.homMk r
    let W : Over D := Over.mk (markedFamiliesProj q (lift (𝟙 D) (SSet.const z) ≫ χ) T)
    have hsW : IsLocalAlong sO W := isLocalAlong_of_leftAnodyne sO hs (hV z T)
    have hid : IsLocalAlong (sO ≫ rO) W :=
      isLocalAlong_of_leftAnodyne _
        (show leftAnodyne (s ≫ r) from hsr ▸ MorphismProperty.llp_of_isIso _ _) (hV z T)
    have e : overSHomPrecomp (sO ≫ rO) W = overSHomPrecomp rO W ≫ overSHomPrecomp sO W := by
      ext n σ
      rfl
    rw [IsLocalAlong, e] at hid
    have hrW : IsLocalAlong rO W := IsEquivalence.of_comp_right hsW hid
    let aO : Over.mk (j ≫ r ≫ c) ⟶ Over.mk c := Over.homMk a (by
      change a ≫ c = j ≫ r ≫ c
      rw [reassoc_of% hjr])
    refine isLocalAlong_of_comp (r := rO) ?_ hrW
    have e₂ : j ≫ r ≫ c = a ≫ c := by rw [reassoc_of% hjr]
    have haO : IsLocalAlong aO W := by
      have hp : IsLocalAlong (Over.homMk (𝟙 K) (by simpa using e₂.symm) :
          Over.mk (j ≫ r ≫ c) ⟶ Over.mk (a ≫ c)) W :=
        isLocalAlong_of_leftAnodyne _
          (show leftAnodyne (𝟙 K) from MorphismProperty.llp_of_isIso _ _) (hV z T)
      have hc := IsEquivalence.comp (h z T) hp
      refine cast (congrArg IsEquivalence ?_) hc
      ext n σ
      rfl
    exact (Over.OverMorphism.ext hjr : Over.homMk j ≫ rO = aO) ▸ haO
  have hr : IsEquivalence (coCartesianSectionsRestrict q (c ▷ Z ≫ χ) r) := by
    have h₁ := isEquivalence_coCartesianSectionsRestrict_of_inverse (q := q) (c ▷ Z ≫ χ) (s ≫ r)
      (𝟙 L) (by rw [hsr, Category.comp_id]) (by rw [hsr, Category.comp_id])
    have h₂ := h₁.comp (isEquivalence_homOfLE_of_eq
      (g' := s ▷ Z ≫ r ▷ Z ≫ c ▷ Z ≫ χ) (by rw [comp_whiskerRight, Category.assoc])
      (le_of_eq (by rw [comp_whiskerRight, Category.assoc])))
    rw [← coCartesianSectionsRestrict_comp] at h₂
    refine IsEquivalence.of_comp_right ?_ h₂
    rw [comp_whiskerRight_assoc] at hs'
    exact hs'
  have hj : IsEquivalence (coCartesianSectionsRestrict q (r ▷ Z ≫ c ▷ Z ≫ χ) j) := by
    rw [comp_whiskerRight_assoc] at hj'
    exact hj'
  have h₃ := hr.comp hj
  rw [coCartesianSectionsRestrict_comp] at h₃
  have h₄ := IsEquivalence.of_comp_right (isEquivalence_homOfLE_of_eq
    (by rw [comp_whiskerRight, Category.assoc]) _) h₃
  rw [hjr] at h₄
  exact h₄

/-- Restriction of coCartesian sections along a left anodyne map is an equivalence. -/
theorem isEquivalence_coCartesianSectionsRestrict_of_leftAnodyne (hq : IsCoCartesianFibration q)
    (g : L ⊗ Z ⟶ S) (a : K ⟶ L) (ha : leftAnodyne a) :
    IsEquivalence (coCartesianSectionsRestrict q g a) := by
  have h := isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong (χ := g) hq (𝟙 L) a
    fun z T => isLocalAlong_of_leftAnodyne _ ha
      (leftFibrations_markedFamiliesProj hq (lift (𝟙 L) (SSet.const z) ≫ g) T)
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

end InfinityCat
