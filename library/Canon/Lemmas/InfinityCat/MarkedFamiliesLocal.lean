import Canon.Lemmas.InfinityCat.LeftLocalizationExistence
import Canon.Lemmas.InfinityCat.MarkedFamilies

/-!
# Descent for coCartesian sections is inherited along universal maps

Let `q : X ⟶ S` be a coCartesian fibration over a quasicategory and `χ : D ⟶ S`.  For `K ⊆ L` over
`D`, restriction of coCartesian sections from `L` to `K` is a trivial fibration exactly when
restriction from `L` to `K` of maps over `D` into every left fibration of marked families is one.
So if coCartesian sections descend along some maps over `D`, the marked families are local for
these maps, and coCartesian sections descend along every map along which all local left
fibrations restrict trivially: a sheaf of infinity-categories does not see sheafification.

## Main results

* `InfinityCat.isStablyExtendable_of_restricts`: trivial restriction into marked families gives
  descent for coCartesian sections.
* `InfinityCat.restricts_markedFamilies`: descent gives trivial restriction into marked families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open LeftLocalization (restr Restricts)

variable {X S D L T Q : SSet.{u}} {q : X ⟶ S} {χ : D ⟶ S} {c : L ⟶ D} {K : L.Subcomplex}

/-- A lifting property of restriction into marked families extends marked maps. -/
theorem hasMarkedExtensions_of_hasLiftingProperty (P : Q.Subcomplex)
    (h : HasLiftingProperty P.ι (restr (Over.homMk K.ι : Over.mk (K.ι ≫ c) ⟶ Over.mk c)
      (Over.mk (markedFamiliesProj q χ T)))) :
    HasMarkedExtensions q ((K.unionProd P).unionProd (⊥ : T.Subcomplex))
      (markProd (Set.univ : Set ((L ⊗ Q) _⦋1⦌)) (∅ : Set (T _⦋1⦌)))
      (fst _ _ ≫ fst L Q ≫ c ≫ χ) := by
  intro f hf hfM
  let U := (K.unionProd P).unionProd (⊥ : T.Subcomplex)
  have hU : ∀ {Δ : SimplexCategoryᵒᵖ} (x : ((L ⊗ Q) ⊗ T).obj Δ),
      (x.1.2 ∈ P.obj Δ ∨ x.1.1 ∈ K.obj Δ) → x ∈ U.obj Δ := fun x hx =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 hx))
  let r₁ : T ⊗ (L ⊗ (P : SSet.{u})) ⟶ (U : SSet.{u}) :=
    Subcomplex.lift (lift (snd _ _ ≫ L ◁ P.ι) (fst _ _)) (by
      rintro Δ _ ⟨x, rfl⟩
      exact hU _ (Or.inl x.2.2.2))
  let r₂ : T ⊗ ((K : SSet.{u}) ⊗ Q) ⟶ (U : SSet.{u}) :=
    Subcomplex.lift (lift (snd _ _ ≫ K.ι ▷ Q) (fst _ _)) (by
      rintro Δ _ ⟨x, rfl⟩
      exact hU _ (Or.inr x.2.1.2))
  obtain ⟨u, hu, hup⟩ := exists_hom_markedFamilies (χ := χ) (r₁ ≫ f) (fst _ _ ≫ c)
    (by rw [Category.assoc, hf]; rfl)
    (fun t e => hfM _ (Or.inl ⟨Set.mem_univ _, t, rfl⟩))
  obtain ⟨v, hv, hvp⟩ := exists_hom_markedFamilies (χ := χ) (r₂ ≫ f) (fst _ _ ≫ K.ι ≫ c)
    (by rw [Category.assoc, hf]; rfl)
    (fun t e => hfM _ (Or.inl ⟨Set.mem_univ _, t, rfl⟩))
  obtain ⟨w, hwp, hwu, hwv⟩ := LeftLocalization.exists_extension h u v hup hvp (by
    refine markedFamilies_hom_ext ?_ ?_
    · rw [markedFamiliesMap_whiskerLeft, markedFamiliesMap_whiskerLeft, hu, hv]
      ext Δ x
      rfl
    · rw [Category.assoc, Category.assoc, hup, hvp]
      rfl)
  replace hwu : L ◁ P.ι ≫ w = u := hwu
  replace hwv : K.ι ▷ Q ≫ w = v := hwv
  replace hwp : w ≫ markedFamiliesProj q χ T = fst L Q ≫ c := hwp
  refine ⟨lift (snd _ _) (fst _ _) ≫ markedFamiliesMap w, ?_, ?_, ?_⟩
  · ext Δ ⟨⟨⟨l, p⟩, t⟩, hx⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with ht | hx'
    · exact ht.elim
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx' with hp | hl
    · have e := ConcreteCategory.congr_hom (NatTrans.congr_app
        ((markedFamiliesMap_whiskerLeft _ w).symm.trans (by rw [hwu, hu])) Δ)
        ((t, (l, ⟨p, hp⟩)) : (T ⊗ (L ⊗ (P : SSet.{u}))).obj Δ)
      exact e
    · have e := ConcreteCategory.congr_hom (NatTrans.congr_app
        ((markedFamiliesMap_whiskerLeft _ w).symm.trans (by rw [hwv, hv])) Δ)
        ((t, (⟨l, hl⟩, p)) : (T ⊗ ((K : SSet.{u}) ⊗ Q)).obj Δ)
      exact e
  · rw [Category.assoc, markedFamiliesMap_comp, hwp, lift_snd_assoc, Category.assoc]
  · rintro ⟨x, t⟩ (⟨-, t', ht'⟩ | h')
    · obtain rfl : t = T.σ 0 t' := ht'
      exact isCoCartesianEdge_markedFamiliesMap w t' x
    · exact absurd h'.1 (Set.notMem_empty _)

/-- Extension of marked maps gives a lifting property of restriction into marked families. -/
theorem hasLiftingProperty_of_hasMarkedExtensions (P : Q.Subcomplex)
    (h : HasMarkedExtensions q ((K.unionProd P).unionProd (⊥ : T.Subcomplex))
      (markProd (Set.univ : Set ((L ⊗ Q) _⦋1⦌)) (∅ : Set (T _⦋1⦌)))
      (fst _ _ ≫ fst L Q ≫ c ≫ χ)) :
    HasLiftingProperty P.ι (restr (Over.homMk K.ι : Over.mk (K.ι ≫ c) ⟶ Over.mk c)
      (Over.mk (markedFamiliesProj q χ T))) := by
  refine LeftLocalization.hasLiftingProperty_restr _ _ _ fun u' v' hu' hv' huv' => ?_
  let V : SSet.{u} := markedFamilies q χ T
  let u : L ⊗ (P : SSet.{u}) ⟶ V := u'
  let v : (K : SSet.{u}) ⊗ Q ⟶ V := v'
  have hu : u ≫ markedFamiliesProj q χ T = fst _ _ ≫ c := hu'
  have hv : v ≫ markedFamiliesProj q χ T = fst _ _ ≫ K.ι ≫ c := hv'
  let sq := Subcomplex.unionProd.isPushout K P
  let h₀ : (K.unionProd P : SSet.{u}) ⟶ V := sq.desc u v huv'
  have hl : Subcomplex.unionProd.ι₁ K P ≫ h₀ = u := sq.inl_desc _ _ _
  have hr : Subcomplex.unionProd.ι₂ K P ≫ h₀ = v := sq.inr_desc _ _ _
  have h₀p : h₀ ≫ markedFamiliesProj q χ T = (K.unionProd P).ι ≫ fst L Q ≫ c := by
    apply sq.hom_ext
    · rw [reassoc_of% hl, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc]
      exact hu
    · rw [reassoc_of% hr, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_fst_assoc]
      exact hv
  let U := (K.unionProd P).unionProd (⊥ : T.Subcomplex)
  let r : (U : SSet.{u}) ⟶ T ⊗ (K.unionProd P : SSet.{u}) :=
    lift (U.ι ≫ snd _ _) (Subcomplex.lift (U.ι ≫ fst _ _) (by
      rintro Δ _ ⟨x, rfl⟩
      exact ((Subcomplex.mem_unionProd_iff _ _ _).1 x.2).resolve_left fun h => h))
  obtain ⟨F, hF, hFq, hFM⟩ := h (r ≫ markedFamiliesMap h₀)
    (by rw [Category.assoc, markedFamiliesMap_comp, h₀p]; rfl)
    (by
      rintro ⟨⟨x, t⟩, hx⟩ (⟨-, t', ht'⟩ | h')
      · obtain rfl : t = T.σ 0 t' := ht'
        exact isCoCartesianEdge_markedFamiliesMap h₀ t' _
      · exact absurd h'.1 (Set.notMem_empty _))
  obtain ⟨w, hw, hwp⟩ := exists_hom_markedFamilies (χ := χ) (lift (snd _ _) (fst _ _) ≫ F)
    (fst L Q ≫ c)
    (by rw [Category.assoc, hFq, lift_fst_assoc, Category.assoc])
    (fun t e => hFM (e, T.σ 0 t) (Or.inl ⟨Set.mem_univ _, t, rfl⟩))
  have key : ∀ {W : SSet.{u}} (a : W ⟶ (K.unionProd P : SSet.{u})) (b : W ⟶ L ⊗ Q),
      a ≫ (K.unionProd P).ι = b → b ≫ w = a ≫ h₀ := by
    rintro W a b rfl
    refine markedFamilies_hom_ext ?_ ?_
    · rw [markedFamiliesMap_whiskerLeft, markedFamiliesMap_whiskerLeft, hw]
      ext Δ ⟨t, x⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hF Δ)
        ⟨((a.app Δ x).1, t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (a.app Δ x).2)⟩
    · rw [Category.assoc, Category.assoc, hwp]
      exact ((Category.assoc a (h₀) _).trans (congrArg (a ≫ ·) h₀p)).symm
  refine ⟨w, hwp, ?_, ?_⟩
  · exact (key _ _ (Subcomplex.unionProd.ι₁_ι K P)).trans (sq.inl_desc _ _ _)
  · exact (key _ _ (Subcomplex.unionProd.ι₂_ι K P)).trans (sq.inr_desc _ _ _)

/-- **Descent passes to universal maps.**  If restriction from `L` to `K` of maps over `D` into
the left fibrations of marked families is a trivial fibration, then coCartesian sections over `L`
restrict to those over `K` by a trivial fibration. -/
theorem isStablyExtendable_of_restricts [Quasicategory S] (hq : IsCoCartesianFibration q)
    (h : ∀ T : SSet.{u}, Restricts (Over.homMk K.ι : Over.mk (K.ι ≫ c) ⟶ Over.mk c)
      (Over.mk (markedFamiliesProj q χ T))) :
    IsStablyExtendable q K (Set.univ : Set (L _⦋1⦌)) (c ≫ χ) := by
  intro T T' f hf hfM
  let g : L ⊗ T ⟶ S := fst _ _ ≫ c ≫ χ
  let N := markProd (Set.univ : Set (L _⦋1⦌)) (∅ : Set (T _⦋1⦌))
  have hext : ∀ (T : SSet.{u}) {Q : SSet.{u}} (P : Q.Subcomplex),
      HasMarkedExtensions q ((K.unionProd P).unionProd (⊥ : T.Subcomplex))
        (markProd (Set.univ : Set ((L ⊗ Q) _⦋1⦌)) (∅ : Set (T _⦋1⦌)))
        (fst _ _ ≫ fst L Q ≫ c ≫ χ) := fun T {Q} P =>
    hasMarkedExtensions_of_hasLiftingProperty P (h T P.ι (MorphismProperty.monomorphisms.infer_property _))
  -- an extension over `K ⊗ T`
  have hpoint : HasMarkedExtensions q (K.unionProd (⊥ : T.Subcomplex)) N g :=
    HasMarkedExtensions.of_inverse
      (lift (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (snd _ _))
      (lift (fst _ _ ≫ fst L (Δ[0] : SSet.{u})) (snd _ _))
      (by ext <;> rfl)
      (by
        ext Δ ⟨⟨l, z⟩, t⟩ <;> rfl)
      (by
        ext Δ x
        refine (Subcomplex.mem_unionProd_iff K ⊥ x).trans ?_
        refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff _ (⊥ : T.Subcomplex) _).symm
        constructor
        · rintro (h | h)
          · exact h.elim
          · exact Or.inr ((Subcomplex.mem_unionProd_iff K _ _).2 (Or.inr h))
        · rintro (h | h)
          · exact h.elim
          · exact Or.inr (((Subcomplex.mem_unionProd_iff K _ _).1 h).resolve_left fun h => h))
      (fun e => ⟨fun he => Or.inl ⟨Set.mem_univ _, (he.resolve_right fun h => h.1).2⟩,
        fun he => Or.inl ⟨Set.mem_univ _, (he.resolve_right fun h => h.1).2⟩⟩)
      rfl (hext T (⊥ : (Δ[0] : SSet.{u}).Subcomplex))
  have hle : K.unionProd (⊥ : T.Subcomplex) ≤ K.unionProd T' := fun Δ x hx =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp
      (fun h => h.elim) id)
  obtain ⟨F, hF, hFq, hFM⟩ := hpoint (Subcomplex.homOfLE hle ≫ f)
    (by rw [Category.assoc, hf]; rfl) (fun e he => hfM _ he)
  have hagree : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (K.unionProd T' : SSet.{u}).obj Δ),
      x.1.1 ∈ K.obj Δ → F.app Δ x.1 = f.app Δ x := fun Δ x hx =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hF Δ)
      ⟨x.1, (Subcomplex.mem_unionProd_iff K _ _).2 (Or.inr hx)⟩
  -- the homotopy over `T'`, from universality
  obtain ⟨H, hH, hHval⟩ := exists_twoPoints_family q K N g T'
    (markProd (Set.univ : Set ((L ⊗ twoPoints) _⦋1⦌)) (∅ : Set ((T' : SSet.{u}) _⦋1⦌)))
    (by
      rintro x (⟨-, t, ht⟩ | h')
      · exact Or.inl ⟨Set.mem_univ _, t.1, congrArg Subtype.val ht⟩
      · exact absurd h'.1 (Set.notMem_empty _))
    (hext (T' : SSet.{u}) _) f hf hfM F hFq hFM hagree
  obtain ⟨G, hG₀, hG₁, hGq, hGe⟩ :=
    exists_homotopy_of_family q hq.1 K g T' f hf F hagree H hH hHval
  obtain ⟨l, hlq, hlG, hl₀, hle'⟩ := hq.exists_transport_of_mono (K.unionProd T').ι F
    (snd _ _ ≫ g) G (by rw [lift_snd_assoc, Category.id_comp, hFq])
    hGq hG₀
    (fun k => by
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const]
      exact hGe k)
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l, ?_, ?_, fun e he => ?_⟩
  · refine Eq.trans ?_ hG₁
    rw [← hlG]
    ext Δ x
    rfl
  · rw [Category.assoc, hlq, lift_snd_assoc, Category.id_comp]
  · have h₁ := isCoCartesianEdge_end_one hq.1 l e
      (fun i => by
        have h := hle' ((L ⊗ T).δ i e)
        rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const] at h
        exact h)
      (by
        refine (congrArg (IsCoCartesianEdge q) ?_).mp (hFM e he)
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ _) e).symm.trans ?_
        refine congrArg (fun w => l.app _ w) (Prod.ext ?_ rfl)
        exact const_app_one (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) e)
    refine (congrArg (fun w => IsCoCartesianEdge q (l.app _ w)) (Prod.ext ?_ rfl)).mp h₁
    exact (const_app_one (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) e).symm

/-- A map out of a product that sends the edges along either factor to coCartesian edges sends
every edge to a coCartesian edge. -/
theorem isCoCartesianEdge_app_pair [Quasicategory S] (hq : InnerFibration q) {A B : SSet.{u}}
    (F : A ⊗ B ⟶ X) (hA : ∀ (e : A _⦋1⦌) (b : B _⦋0⦌), IsCoCartesianEdge q (F.app _ (e, B.σ 0 b)))
    (hB : ∀ (a : A _⦋0⦌) (e : B _⦋1⦌), IsCoCartesianEdge q (F.app _ (A.σ 0 a, e)))
    (a : A _⦋1⦌) (b : B _⦋1⦌) : IsCoCartesianEdge q (F.app _ (a, b)) := by
  have h := IsCoCartesianEdge.long_of_triangle hq (F.app _ (A.σ 1 a, B.σ 0 b))
    (by
      refine (congrArg (IsCoCartesianEdge q) (δ_naturality_apply F (2 : Fin 3) _)).mp ?_
      refine (congrArg (fun w => IsCoCartesianEdge q (F.app _ w)) (Prod.ext ?_ ?_)).mp
        (hA a (B.δ 1 b))
      · exact (δ_comp_σ_succ_apply (i := 1) a).symm
      · exact (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) b).symm)
    (by
      refine (congrArg (IsCoCartesianEdge q) (δ_naturality_apply F (0 : Fin 3) _)).mp ?_
      refine (congrArg (fun w => IsCoCartesianEdge q (F.app _ w)) (Prod.ext ?_ ?_)).mp
        (hB (A.δ 0 a) b)
      · exact (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl a).symm
      · exact (δ_comp_σ_self_apply (i := 0) b).symm)
  replace h := (congrArg (IsCoCartesianEdge q) (δ_naturality_apply F (1 : Fin 3) _)).mpr h
  refine (congrArg (fun w => IsCoCartesianEdge q (F.app _ w)) (Prod.ext ?_ ?_)).mp h
  · exact δ_comp_σ_self_apply (i := 1) a
  · exact δ_comp_σ_succ_apply (i := 0) b

/-- **Descent makes marked families local.**  If coCartesian sections over `L` restrict to those
over `K` by a trivial fibration, so do maps over `D` into the left fibrations of marked families.
-/
theorem restricts_markedFamilies [Quasicategory S] (hq : IsCoCartesianFibration q)
    (h : IsStablyExtendable q K (Set.univ : Set (L _⦋1⦌)) (c ≫ χ)) (T : SSet.{u}) :
    Restricts (Over.homMk K.ι : Over.mk (K.ι ≫ c) ⟶ Over.mk c)
      (Over.mk (markedFamiliesProj q χ T)) := by
  refine LeftLocalization.restricts_of_boundary fun n =>
    hasLiftingProperty_of_hasMarkedExtensions _ ?_
  let φ : (L ⊗ Δ[n]) ⊗ T ⟶ (L ⊗ T) ⊗ Δ[n] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  rcases n with _ | n
  · refine HasMarkedExtensions.of_inverse (lift (fst _ _ ≫ fst L (Δ[0] : SSet.{u})) (snd _ _))
      (lift (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (snd _ _))
      (by
        ext Δ ⟨⟨l, z⟩, t⟩ <;> rfl)
      (by ext <;> rfl)
      (by
        rw [boundary_zero]
        ext Δ x
        refine (Subcomplex.mem_unionProd_iff _ (⊥ : T.Subcomplex) _).trans ?_
        refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff K ⊥ _).symm
        constructor
        · rintro (h | h)
          · exact h.elim
          · exact Or.inr (((Subcomplex.mem_unionProd_iff K _ _).1 h).resolve_left fun h => h)
        · rintro (h | h)
          · exact h.elim
          · exact Or.inr ((Subcomplex.mem_unionProd_iff K _ _).2 (Or.inr h)))
      (fun e => ⟨fun he => Or.inl ⟨Set.mem_univ _, (he.resolve_right fun h => h.1).2⟩,
        fun he => Or.inl ⟨Set.mem_univ _, (he.resolve_right fun h => h.1).2⟩⟩)
      rfl (h T ⊥)
  · intro f hf hfM
    let A := K.unionProd (⊥ : T.Subcomplex)
    let r : (A.unionProd ∂Δ[n + 1] : SSet.{u}) ⟶
        ((K.unionProd ∂Δ[n + 1]).unionProd (⊥ : T.Subcomplex) : SSet.{u}) :=
      Subcomplex.lift ((A.unionProd ∂Δ[n + 1]).ι ≫
        lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)) (by
        rintro Δ _ ⟨x, rfl⟩
        refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
        refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
        exact ((Subcomplex.mem_unionProd_iff A ∂Δ[n + 1] x.1).1 x.2).imp id fun h =>
          ((Subcomplex.mem_unionProd_iff K (⊥ : T.Subcomplex) x.1.1).1 h).resolve_left fun h => h)
    obtain ⟨F, hF, hFq, hFM⟩ := hasMarkedExtensions_unionProd_boundary hq n A
      (markProd (Set.univ : Set (L _⦋1⦌)) (∅ : Set (T _⦋1⦌))) (fst _ _ ≫ fst L T ≫ c ≫ χ)
      (fun y => by
        rw [lift_fst_assoc, Category.id_comp]
        exact h.unionProd ⊥)
      (r ≫ f) (by rw [Category.assoc, hf]; rfl)
      (by
        rintro ⟨⟨⟨l, t⟩, y⟩, hx⟩ he
        refine hfM _ (Or.inl ⟨Set.mem_univ _, ?_⟩)
        rcases he with ⟨he, -⟩ | ⟨-, b, hb⟩
        · exact (he.resolve_right fun h => h.1).2
        · exact ⟨b.2, congrArg Prod.snd hb⟩)
    refine ⟨φ ≫ F, ?_, by rw [Category.assoc, hFq]; rfl, ?_⟩
    · ext Δ ⟨⟨⟨l, y⟩, t⟩, hx⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hF Δ) ⟨((l, t), y),
        (Subcomplex.mem_unionProd_iff _ _ _).2 ((((Subcomplex.mem_unionProd_iff _ _ _).1
          (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).resolve_left fun h => h))).imp id
          fun h => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))⟩
    · rintro ⟨⟨l, y⟩, t⟩ (⟨-, t', ht⟩ | h')
      · obtain rfl : t = T.σ 0 t' := ht
        refine (congrArg (IsCoCartesianEdge q) ?_).mp (isCoCartesianEdge_app_pair hq.1
          (lift (lift (fst L Δ[n + 1]) (SSet.const t')) (snd _ _) ≫ F)
          (fun e b => hFM _ (Or.inl ⟨Or.inl ⟨Set.mem_univ _, t',
            const_app_one (A := L ⊗ Δ[n + 1]) t' (e, (Δ[n + 1] : SSet.{u}).σ 0 b)⟩, b, rfl⟩))
          (fun a e => hFM _ (Or.inr ⟨Set.mem_univ _, (a, t'),
            Prod.ext rfl (const_app_one (A := L ⊗ Δ[n + 1]) t' (L.σ 0 a, e))⟩)) l y)
        exact congrArg (fun w => F.app _ ((l, w), y))
          (const_app_one (A := L ⊗ Δ[n + 1]) t' (l, y))
      · exact absurd h'.1 (Set.notMem_empty _)

end InfinityCat
