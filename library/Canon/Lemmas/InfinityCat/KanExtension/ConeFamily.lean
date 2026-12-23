import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.KanExtension.InitialSection
import Canon.Lemmas.InfinityCat.KanExtension.Transitivity

/-!
# Families of cones that start at a colimit cone

A boundary of cones on `K` over a fixed cone in the base, with a filling of the family of their
diagrams, fills as soon as its first cone is a colimit cone over the base: restriction from cones
to diagrams is initial at colimit cones (Lurie, *Higher topos theory*, Definition 4.3.1.1 and
Proposition 4.3.2.15).

## Main results

* `InfinityCat.NerveCone.exists_family_extension`
-/

universe u

open CategoryTheory Simplicial SSet Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.NerveCone

open KanExtension

variable {K : Type u} [Category.{0} K]

/-- The objects of `K` in the join with a point. -/
abbrev isBase (z : Join K (Fin 1)) : Prop := ∃ a, z = Join.left a

/-- The objects of `K` over the apex. -/
def toBelowApex : K ⥤ Below (isBase (K := K)) (Join.right (0 : Fin 1)) where
  obj a := CostructuredArrow.mk (S := ObjectProperty.ι isBase)
    (Y := (⟨Join.left a, ⟨a, rfl⟩⟩ : ObjectProperty.FullSubcategory (isBase (K := K))))
    (Join.edge a 0)
  map f := CostructuredArrow.homMk (ObjectProperty.homMk ((Join.inclLeft K (Fin 1)).map f))
    (Subsingleton.elim (α := PUnit) _ _)
  map_id _ := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    ((Join.inclLeft K (Fin 1)).map_id _))
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    ((Join.inclLeft K (Fin 1)).map_comp _ _))

instance : (toBelowApex (K := K)).Faithful where
  map_injective h := (Join.inclLeft K (Fin 1)).map_injective
    (congrArg (fun φ ↦ φ.left.hom) h)

instance : (toBelowApex (K := K)).Full where
  map_surjective ψ := ⟨(Join.inclLeft K (Fin 1)).preimage ψ.left.hom,
    CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
      ((Join.inclLeft K (Fin 1)).map_preimage _))⟩

/-- Only the objects of `K` lie over the apex. -/
theorem toBelowApex_bijective : Function.Bijective (toBelowApex (K := K)).obj := by
  constructor
  · intro a b h
    exact Join.left.inj (congrArg (fun z ↦ z.left.obj) h)
  · intro b
    obtain ⟨⟨z, a, rfl⟩, f, rfl⟩ := b.mk_surjective
    exact ⟨a, congrArg CostructuredArrow.mk (Subsingleton.elim (α := PUnit) _ _)⟩

/-- The cone at the apex is the whole join. -/
theorem mapPair_toBelowApex_comp_cone :
    Join.mapPair toBelowApex (𝟭 (Fin 1)) ⋙
        cone (isBase (K := K)) (ComposableArrows.mk₀ (Join.right (0 : Fin 1))) =
      𝟭 (Join K (Fin 1)) := by
  refine CategoryTheory.Functor.hext (fun z ↦ ?_) fun z z' φ ↦ ?_
  · rcases z with a | i
    · rfl
    · exact congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _)
  · rcases z with a | i <;> rcases z' with b | j
    · exact HEq.rfl
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact heq_of_eq (Subsingleton.elim (α := PUnit) _ _)
    · exact (Join.false_of_right_to_left φ).elim
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact heq_of_eq (ULift.down_injective (Subsingleton.elim _ _))

/-- The chains of `K`, as the chains in the objects of `K`. -/
def toChainsIn : nerve K ⟶
    (chainsIn (fun b : (Join K (Fin 1))ᵒᵖ ↦ isBase b.unop) : SSet.{u}) :=
  Subcomplex.lift (nerveMap (Join.inclLeft K (Fin 1))) (by
    rintro d _ ⟨y, rfl⟩ i
    exact ⟨_, rfl⟩)

/-- The chains in the objects of `K` are the chains of `K`. -/
instance : IsIso (toChainsIn (K := K)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨d⟩⟩
  rw [isIso_iff_bijective]
  exact ⟨fun y y' h ↦ comp_inclLeft_injective (congrArg Subtype.val h),
    fun x ↦ (exists_comp_inclLeft_eq x.1 x.2).imp fun _ h ↦ Subtype.ext h⟩

variable {X S : SSet.{u}} {q : X ⟶ S}

/-- **A boundary of cones that starts at a colimit cone fills**, with a given filling of the
diagrams. -/
theorem exists_family_extension [InnerFibration q] (v : nerve (Join K (Fin 1)) ⟶ S) {k : ℕ}
    (P : nerve (Join K (Fin 1)) ⊗ (∂Δ[k + 1] : SSet.{u}) ⟶ X) (B : nerve K ⊗ Δ[k + 1] ⟶ X)
    (hP : P ≫ q = fst _ _ ≫ v)
    (hB : B ≫ q = fst _ _ ≫ nerveMap (Join.inclLeft K (Fin 1)) ≫ v)
    (hcompat : nerveMap (Join.inclLeft K (Fin 1)) ▷ _ ≫ P = _ ◁ ∂Δ[k + 1].ι ≫ B)
    (hcolim : IsColimitOver q (lift (𝟙 _) (const (boundaryVertex k 0)) ≫ P)) :
    ∃ G : nerve (Join K (Fin 1)) ⊗ Δ[k + 1] ⟶ X, _ ◁ ∂Δ[k + 1].ι ≫ G = P ∧
      nerveMap (Join.inclLeft K (Fin 1)) ▷ Δ[k + 1] ≫ G = B ∧ G ≫ q = fst _ _ ≫ v := by
  let i := inv (toChainsIn (K := K))
  have hi : i ≫ nerveMap (Join.inclLeft K (Fin 1)) = (chainsIn _).ι :=
    (IsIso.inv_comp_eq _).2 (Subcomplex.lift_ι _ _).symm
  obtain ⟨G, hG₁, hG₂, hG₃⟩ := KanExtension.exists_extension_of_isColimitOver.{0, u}
    (isBase (K := K)) v P (i ▷ Δ[k + 1] ≫ B) hP
    (by rw [Category.assoc, hB, whiskerRight_fst_assoc, reassoc_of% hi])
    (by rw [← hi, comp_whiskerRight, Category.assoc, hcompat, whisker_exchange_assoc])
    fun b hb ↦ by
      obtain rfl : b = Join.right 0 := by
        rcases b with a | j
        · exact absurd ⟨a, rfl⟩ hb
        · exact congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _)
      refine (isColimitOver_comp_iff.{0, u} toBelowApex toBelowApex_bijective).1 ?_
      have e : nerveMap (Join.mapPair toBelowApex (𝟭 (Fin 1))) ≫
          nerveMap (cone (isBase (K := K)) (ComposableArrows.mk₀ (Join.right (0 : Fin 1)))) =
          𝟙 (nerve (Join K (Fin 1))) :=
        congrArg nerveMap mapPair_toBelowApex_comp_cone
      refine (congrArg (IsColimitOver q) ?_).mpr hcolim
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.id_comp _))
  refine ⟨G, hG₁, ?_, hG₃⟩
  have : nerveMap (Join.inclLeft K (Fin 1)) = toChainsIn ≫ (chainsIn _).ι :=
    (Subcomplex.lift_ι _ _).symm
  rw [this, comp_whiskerRight, Category.assoc, hG₂, ← comp_whiskerRight_assoc]
  simp [i]

end InfinityCat.NerveCone
