import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.FibrewiseTrivialFibration

/-!
# Restriction of coCartesian sections as a trivial fibration

Let `q : X ⟶ S` be a coCartesian fibration over a quasicategory, `K ⊆ L` and `g : L ⊗ Z ⟶ S` a
family parametrised by a quasicategory `Z`.  If marked maps extend stably from `K` to `L` over
every vertex of `Z`, restriction of coCartesian sections from `L` to `K` is a trivial fibration,
over all of `Z`.

## Main results

* `InfinityCat.exists_lift_coCartesianSectionsRestrict`: lifting problems for restriction.
* `InfinityCat.rlp_coCartesianSectionsRestrict`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S L Z Q : SSet.{u}} {q : X ⟶ S} {K : L.Subcomplex} {g : L ⊗ Z ⟶ S}

/-- The family of a restriction is the restricted family. -/
theorem uncurry_comp_coCartesianSectionsRestrict {K' W : SSet.{u}} (a : K' ⟶ L)
    (h : W ⟶ (coCartesianSections q g : SSet.{u})) :
    MonoidalClosed.uncurry ((h ≫ coCartesianSectionsRestrict q g a) ≫
        (coCartesianSections q (a ▷ Z ≫ g)).ι ≫ fst _ _) =
      a ▷ W ≫ MonoidalClosed.uncurry (h ≫ (coCartesianSections q g).ι ≫ fst _ _) := by
  have e : (h ≫ coCartesianSectionsRestrict q g a) ≫
      (coCartesianSections q (a ▷ Z ≫ g)).ι ≫ fst _ _ =
        (h ≫ (coCartesianSections q g).ι ≫ fst _ _) ≫ (MonoidalClosed.pre a).app X := by
    rw [coCartesianSectionsRestrict, Category.assoc h, Subcomplex.lift_ι_assoc, Category.assoc,
      whiskerRight_fst, Category.assoc h, Category.assoc]
  rw [e, MonoidalClosed.uncurry_pre_app]

/-- A lifting problem for restriction of coCartesian sections is a problem of extending marked
maps. -/
theorem exists_lift_coCartesianSectionsRestrict (P : Q.Subcomplex)
    (a : (P : SSet.{u}) ⟶ (coCartesianSections q g : SSet.{u}))
    (b : Q ⟶ (coCartesianSections q (K.ι ▷ Z ≫ g) : SSet.{u}))
    (w : a ≫ coCartesianSectionsRestrict q g K.ι = P.ι ≫ b)
    (h : HasMarkedExtensions q (K.unionProd P)
      (markProd (Set.univ : Set (L _⦋1⦌)) (∅ : Set (Q _⦋1⦌)))
      (L ◁ (b ≫ coCartesianSectionsProj q (K.ι ▷ Z ≫ g)) ≫ g)) :
    ∃ l : Q ⟶ (coCartesianSections q g : SSet.{u}),
      P.ι ≫ l = a ∧ l ≫ coCartesianSectionsRestrict q g K.ι = b := by
  let Fa := MonoidalClosed.uncurry (a ≫ (coCartesianSections q g).ι ≫ fst _ _)
  let Fb := MonoidalClosed.uncurry
    (b ≫ (coCartesianSections q (K.ι ▷ Z ≫ g)).ι ≫ fst _ _)
  let z : Q ⟶ Z := b ≫ coCartesianSectionsProj q (K.ι ▷ Z ≫ g)
  have hz : a ≫ coCartesianSectionsProj q g = P.ι ≫ z := by
    rw [← coCartesianSectionsRestrict_proj q g K.ι, reassoc_of% w]
  let sq := Subcomplex.unionProd.isPushout K P
  have hab : K.ι ▷ _ ≫ Fa = (K : SSet.{u}) ◁ P.ι ≫ Fb := by
    rw [← uncurry_comp_coCartesianSectionsRestrict, ← MonoidalClosed.uncurry_natural_left, w,
      Category.assoc]
  let u := sq.desc Fa Fb hab
  obtain ⟨F, hF, hFq, hFM⟩ := h u
    (by
      apply sq.hom_ext
      · rw [IsPushout.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, ← hz]
        exact uncurry_coCartesianFamilies_comp a
      · rw [IsPushout.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc, ← whisker_exchange_assoc]
        exact uncurry_coCartesianFamilies_comp b)
    (by
      rintro ⟨⟨l, y⟩, hly⟩ (⟨-, y', hy'⟩ | h')
      · obtain rfl : y = Q.σ 0 y' := hy'
        rcases (Subcomplex.mem_unionProd_iff K P (l, Q.σ 0 y')).1 hly with hy | hl
        · have hy₀ : y' ∈ P.obj (op ⦋0⦌) := by
            have := P.map (SimplexCategory.δ (0 : Fin 2)).op hy
            exact (δ_comp_σ_self_apply (i := (0 : Fin 1)) y') ▸ this
          have key : u.app _ ⟨(l, Q.σ 0 y'), hly⟩ =
              Fa.app _ (l, (P : SSet.{u}).σ 0 ⟨y', hy₀⟩) :=
            ConcreteCategory.congr_hom (NatTrans.congr_app (sq.inl_desc Fa Fb hab) _)
              ((l, (P : SSet.{u}).σ 0 ⟨y', hy₀⟩) : (L ⊗ (P : SSet.{u})) _⦋1⦌)
          rw [key]
          exact isCoCartesianEdge_uncurry_coCartesianFamilies a l _
        · have key : u.app _ ⟨(l, Q.σ 0 y'), hly⟩ = Fb.app _ (⟨l, hl⟩, Q.σ 0 y') :=
            ConcreteCategory.congr_hom (NatTrans.congr_app (sq.inr_desc Fa Fb hab) _)
              (((⟨l, hl⟩ : (K : SSet.{u}) _⦋1⦌), Q.σ 0 y') : ((K : SSet.{u}) ⊗ Q) _⦋1⦌)
          rw [key]
          exact isCoCartesianEdge_uncurry_coCartesianFamilies b _ _
      · exact absurd h'.1 (Set.notMem_empty _))
  obtain ⟨l, hl, hlz⟩ := exists_hom_coCartesianFamilies F z hFq
    fun e y => hFM (e, Q.σ 0 y) (Or.inl ⟨Set.mem_univ _, y, rfl⟩)
  refine ⟨l, coCartesianFamilies_hom_ext ?_ ?_, coCartesianFamilies_hom_ext ?_ ?_⟩
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hl,
      ← Subcomplex.unionProd.ι₁_ι_assoc, hF]
    exact sq.inl_desc _ _ _
  · rw [Category.assoc, hlz]
    exact hz.symm
  · rw [uncurry_comp_coCartesianSectionsRestrict, hl, ← Subcomplex.unionProd.ι₂_ι_assoc, hF]
    exact sq.inr_desc _ _ _
  · exact ((congrArg (l ≫ ·) (coCartesianSectionsRestrict_proj q g K.ι)).trans hlz :)

/-- Restriction of coCartesian sections along an inclusion is an inner fibration. -/
theorem innerFibration_coCartesianSectionsRestrict (hq : InnerFibration q) :
    InnerFibration (coCartesianSectionsRestrict q g K.ι) := by
  rw [innerFibration_iff]
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {a b} w => ?_⟩
  obtain ⟨l, hl, hl'⟩ := exists_lift_coCartesianSectionsRestrict _ a b w.w (by
    intro f hf hfM
    have := innerAnodyneExtensions_unionProd_ι K (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex)
      (fun _ _ _ hr => hr _ (horn_ι_mem_innerHornInclusions h0 hn)) q hq.mem
    have sq : CommSq f (K.unionProd Λ[_, i]).ι q _ := ⟨hf⟩
    refine ⟨sq.lift, sq.fac_left, sq.fac_right, ?_⟩
    rintro ⟨e, y⟩ (⟨-, y', hy⟩ | h')
    · obtain rfl : y = (Δ[_] : SSet.{u}).σ 0 y' := hy
      have hmem : (e, (Δ[_] : SSet.{u}).σ 0 y') ∈
          (K.unionProd (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex)).obj (op ⦋1⦌) := by
        refine (Subcomplex.mem_unionProd_iff K _ _).2 (Or.inl ?_)
        refine (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).map (SimplexCategory.σ 0).op ?_
        rw [horn_obj_eq_univ i 0]
        exact Set.mem_univ _
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left _) ⟨_, hmem⟩).symm ▸
        hfM ⟨_, hmem⟩ (Or.inl ⟨Set.mem_univ _, y', rfl⟩)
    · exact absurd h'.1 (Set.notMem_empty _))
  exact ⟨⟨⟨l, hl, hl'⟩⟩⟩

/-- Restriction of coCartesian sections preserves coCartesian edges. -/
theorem isCoCartesianEdge_coCartesianSectionsRestrict [Quasicategory S] [Quasicategory Z]
    (hq : IsCoCartesianFibration q) (e : (coCartesianSections q g : SSet.{u}) _⦋1⦌)
    (he : IsCoCartesianEdge (coCartesianSectionsProj q g) e) :
    IsCoCartesianEdge (coCartesianSectionsProj q (K.ι ▷ Z ≫ g))
      ((coCartesianSectionsRestrict q g K.ι).app _ e) := by
  refine (hq.isCoCartesianEdge_familiesProj_iff _).2 fun k => ?_
  have e₂ := uncurry_comp_coCartesianSectionsRestrict (q := q) (g := g) K.ι (𝟙 _)
  rw [Category.id_comp, Category.id_comp, uncurry_eq_familiesMap] at e₂
  have e₃ := ConcreteCategory.congr_hom (NatTrans.congr_app e₂ (op ⦋1⦌))
    (((K : SSet.{u}).σ 0 k, e) : ((K : SSet.{u}) ⊗ _) _⦋1⦌)
  refine (congrArg (IsCoCartesianEdge q) e₃).mpr ?_
  exact (hq.isCoCartesianEdge_familiesProj_iff e).1 he k.1

/-- **Restriction of coCartesian sections is a trivial fibration** when marked maps extend stably
over every vertex of the parameters. -/
theorem rlp_coCartesianSectionsRestrict [Quasicategory S] [Quasicategory Z]
    (hq : IsCoCartesianFibration q)
    (h : ∀ z : Z _⦋0⦌, IsStablyExtendable q K (Set.univ : Set (L _⦋1⦌))
      (lift (𝟙 L) (SSet.const z) ≫ g)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coCartesianSectionsRestrict q g K.ι) := by
  have := hq.1
  have := innerFibration_coCartesianSectionsRestrict (K := K) (g := g) hq.1
  refine rlp_monomorphisms_of_fibrewise (coCartesianSectionsRestrict_proj q g K.ι)
    hq.isCoCartesianFibration_familiesProj hq.isCoCartesianFibration_familiesProj
    (isCoCartesianEdge_coCartesianSectionsRestrict hq) fun z => ?_
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} w => ?_⟩
  let T := fibre (coCartesianSectionsProj q (K.ι ▷ Z ≫ g)) z
  let T' := fibre (coCartesianSectionsProj q g) z
  have hb : (b ≫ T.ι) ≫ coCartesianSectionsProj q (K.ι ▷ Z ≫ g) = SSet.const z := by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  obtain ⟨l, hl, hl'⟩ := exists_lift_coCartesianSectionsRestrict _ (a ≫ T'.ι) (b ≫ T.ι)
    (by
      have e := congrArg (· ≫ T.ι) w.w
      simp only [Category.assoc, fibreMap] at e
      rw [Category.assoc]
      exact e)
    (by
      have e : L ◁ SSet.const z ≫ g = fst L Δ[n] ≫ lift (𝟙 L) (SSet.const z) ≫ g := by
        ext Δ x
        rfl
      rw [hb, e]
      exact h z Δ[n] _)
  have hlz : l ≫ coCartesianSectionsProj q g = SSet.const z :=
    ((congrArg (l ≫ ·) (coCartesianSectionsRestrict_proj q g K.ι)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl').trans hb)) :)
  refine ⟨⟨⟨Subcomplex.lift l (range_le_fibre _ z _ hlz), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono T'.ι, Category.assoc, Subcomplex.lift_ι, hl]
  · rw [← cancel_mono T.ι, Category.assoc, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
      hl']

end InfinityCat
