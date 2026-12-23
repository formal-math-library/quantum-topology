/-
Restriction maps shift the dimensions from which a Kan fibration lifts against boundaries.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Prism
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Kan fibrations that lift against boundaries in high dimensions

Let a Kan fibration lift against `∂Δ[m] ⟶ Δ[m]` for `m ≥ N`. For a subcomplex `L` all of whose
missing nondegenerate simplices have dimension at least `d`, the map to the fibre product induced
by restriction to `L` lifts against these inclusions for `m ≥ N - d`.

* `FusionFieldTheory.LiftsFrom p N`: the hypothesis.
* `FusionFieldTheory.restrictFib S p`: the map to the fibre product.
* `FusionFieldTheory.LiftsFrom.restrictFib`: the shift.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra MonoidalClosed

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {E B : SSet.{u}}

/-- The map lifts against the boundary inclusions of all dimensions from `N` on. -/
def LiftsFrom (p : E ⟶ B) (N : ℕ) : Prop :=
  ∀ m, N ≤ m → HasLiftingProperty (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι p

section Restrict

variable {X Y : SSet.{u}}

/-- The source `E^X` and the target of the restriction map of `p` along a subcomplex. -/
noncomputable def restrictSquare (S : X.Subcomplex) (p : E ⟶ B) :
    MonoidalClosed.internalHom.PullbackObjObj S.ι p :=
  Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom S.ι p

/-- The map from `E^X` to the fibre product of `E^S` and `B^X` over `B^S`. -/
noncomputable def restrictFib (S : X.Subcomplex) (p : E ⟶ B) :=
  (restrictSquare S p).π

instance fibration_restrictFib (S : X.Subcomplex) (p : E ⟶ B) [Fibration p] :
    Fibration (restrictFib S p) :=
  SSet.fibration_pullbackObjObjπ (restrictSquare S p)

/-- Lifting against the restriction map is lifting of the union product against the map. -/
theorem hasLiftingProperty_unionProd_iff (S : X.Subcomplex) (T : Y.Subcomplex) (p : E ⟶ B) :
    HasLiftingProperty (S.unionProd T).ι p ↔ HasLiftingProperty T.ι (restrictFib S p) :=
  internalHomAdjunction₂.hasLiftingProperty_iff
    (SSet.Subcomplex.unionProd.pushoutObjObj S T) (restrictSquare S p)

/-- The lifting property passes to the preimage of a subcomplex under an isomorphism. -/
theorem hasLiftingProperty_preimage_of_isIso (e : Y ⟶ X) [IsIso e] (S : X.Subcomplex)
    (p : E ⟶ B) (h : HasLiftingProperty S.ι p) : HasLiftingProperty (S.preimage e).ι p := by
  have : Mono (S.fromPreimage e) := mono_of_mono_fac (SSet.Subcomplex.fromPreimage_ι S e)
  have : Epi (S.fromPreimage e) := by
    rw [← SSet.Subcomplex.range_eq_top_iff]
    refine top_le_iff.1 fun n x _ => ⟨⟨(inv e).app n x.1, ?_⟩, Subtype.ext ?_⟩
    · change e.app n ((inv e).app n x.1) ∈ S.obj n
      rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id]
      exact x.2
    · change e.app n ((inv e).app n x.1) = x.1
      rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id]
      rfl
  have : IsIso (S.fromPreimage e) := isIso_of_mono_of_epi _
  exact HasLiftingProperty.of_arrow_iso_left
    (Arrow.isoMk' S.ι (S.preimage e).ι (asIso (S.fromPreimage e)).symm (asIso e).symm
      (by simp [IsIso.eq_comp_inv])) p

/-- The two restriction maps of a union product can be exchanged. -/
theorem hasLiftingProperty_restrictFib_swap (S : X.Subcomplex) (T : Y.Subcomplex) (p : E ⟶ B) :
    HasLiftingProperty T.ι (restrictFib S p) ↔ HasLiftingProperty S.ι (restrictFib T p) := by
  rw [← hasLiftingProperty_unionProd_iff, ← hasLiftingProperty_unionProd_iff]
  constructor <;> intro h
  · rw [← SSet.Subcomplex.unionProd.preimage_β_hom (S := S) (T := T)]
    exact hasLiftingProperty_preimage_of_isIso _ _ p h
  · rw [← SSet.Subcomplex.unionProd.preimage_β_hom (S := T) (T := S)]
    exact hasLiftingProperty_preimage_of_isIso _ _ p h

end Restrict

/-- If the composite of two inclusions lifts against a Kan fibration and the first one lifts
against the restriction map of the fibration to the ends of an interval, then the second one
lifts against the fibration. -/
theorem hasLiftingProperty_of_comp_of_interval {A₀ A K : SSet.{u}} (a : A₀ ⟶ A) (b : A ⟶ K)
    [Mono b] (p : E ⟶ B) [Fibration p] (hab : HasLiftingProperty (a ≫ b) p)
    (ha : HasLiftingProperty a
      (restrictFib (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) p)) :
    HasLiftingProperty b p := by
  refine ⟨fun {u v} sq => ?_⟩
  have sq₁ : CommSq (a ≫ u) (a ≫ b) p v :=
    ⟨by rw [Category.assoc, Category.assoc, sq.w]⟩
  let x := sq₁.lift
  have hx₁ : a ≫ b ≫ x = a ≫ u := (Category.assoc _ _ _).symm.trans sq₁.fac_left
  have hx₂ : x ≫ p = v := sq₁.fac_right
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι a
  have hlift : HasLiftingProperty sq₁₂.ι p :=
    (internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂ (restrictSquare _ p)).2 ha
  have w : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ A₀ ≫ snd _ _ ≫ a ≫ u =
      (∂Δ[1] : SSet.{u}) ◁ a ≫ HigherCat.boundaryOneTensorDesc (b ≫ x) u := by
    rw [HigherCat.whiskerLeft_boundaryOneTensorDesc, hx₁, whiskerRight_snd_assoc]
    ext n s
    change (a ≫ u).app n s.2 = if _ then (a ≫ u).app n s.2 else (a ≫ u).app n s.2
    split_ifs <;> rfl
  let d : sq₁₂.pt ⟶ E := sq₁₂.isPushout.desc (snd _ _ ≫ a ≫ u)
    (HigherCat.boundaryOneTensorDesc (b ≫ x) u) w
  have hd : CommSq d sq₁₂.ι p (snd (Δ[1] : SSet.{u}) A ≫ b ≫ v) := by
    refine ⟨sq₁₂.isPushout.hom_ext ?_ ?_⟩
    · rw [sq₁₂.isPushout.inl_desc_assoc, Functor.PushoutObjObj.inl_ι_assoc]
      simp only [Category.assoc, sq.w]
      exact (whiskerLeft_snd_assoc _ _ _).symm
    · rw [sq₁₂.isPushout.inr_desc_assoc, Functor.PushoutObjObj.inr_ι_assoc]
      ext n s
      have e0 : p.app n (x.app n (b.app n s.2)) = v.app n (b.app n s.2) :=
        congrArg (fun φ => φ.app n (b.app n s.2)) hx₂
      have e1 : p.app n (u.app n s.2) = v.app n (b.app n s.2) :=
        congrArg (fun φ => φ.app n s.2) sq.w
      change p.app n (if _ then x.app n (b.app n s.2) else u.app n s.2) = v.app n (b.app n s.2)
      split_ifs
      · exact e0
      · exact e1
  have hG : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ A ≫ hd.lift =
      HigherCat.boundaryOneTensorDesc (b ≫ x) u := by
    have h := congrArg (sq₁₂.inr ≫ ·) hd.fac_left
    simp only [Functor.PushoutObjObj.inr_ι_assoc] at h
    exact h.trans (sq₁₂.isPushout.inr_desc _ _ _)
  obtain ⟨e₀, e₁⟩ := HigherCat.incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hG
  have hincl : ∀ i : Fin 2, lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
      (β_ A (Δ[1] : SSet.{u})).hom = HigherCat.pathSpace.incl A i := fun i => by
    ext n y <;> rfl
  obtain ⟨G, hG₁, hG₂, -⟩ := HigherCat.exists_lift_cylinder_of_mono b (fst K _ ≫ v)
    ((β_ A (Δ[1] : SSet.{u})).hom ≫ hd.lift) 0 x
    (by rw [Category.assoc, hd.fac_right]
        ext n y
        rfl)
    (by rw [hx₂, lift_fst_assoc, Category.id_comp])
    (by rw [← Category.assoc, hincl, e₀])
  refine CommSq.HasLift.mk'
    { l := lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ G
      fac_left := ?_
      fac_right := by rw [Category.assoc, hG₁, lift_fst_assoc, Category.id_comp] }
  rw [← Category.assoc, HigherCat.lift_id_const_whiskerRight, Category.assoc, hG₂,
    ← Category.assoc, hincl, e₁]

/-- A Kan fibration that lifts against the boundaries from dimension `N` on lifts against the
union products of boundaries of total dimension at least `N`. -/
theorem LiftsFrom.hasLiftingProperty_unionProd (d : ℕ) :
    ∀ {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {N : ℕ}, LiftsFrom p N → ∀ m, N ≤ m + d →
      HasLiftingProperty
        (SSet.Subcomplex.unionProd (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) ∂Δ[d]).ι p := by
  induction d with
  | zero =>
    intro E B p _ N hp m hm
    have : IsIso (fst (Δ[m] : SSet.{u}) (Δ[0] : SSet.{u})) := by
      refine ⟨lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _), ?_, lift_fst _ _⟩
      ext1
      · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    have e : (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).preimage (fst _ (Δ[0] : SSet.{u})) =
        SSet.Subcomplex.unionProd ∂Δ[m] ∂Δ[0] := by
      ext n x
      refine Iff.trans ?_ (SSet.Subcomplex.mem_unionProd_iff _ _ x).symm
      rw [SSet.boundary_zero]
      exact ⟨Or.inr, fun h => h.resolve_left id⟩
    rw [← e]
    exact hasLiftingProperty_preimage_of_isIso _ _ p (hp m (by omega))
  | succ d ih =>
    intro E B p _ N hp m hm
    let L : (Δ[d + 1] : SSet.{u}).Subcomplex := Λ[d + 1, 0]
    let U₀ := SSet.Subcomplex.unionProd (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) L
    let U := SSet.Subcomplex.unionProd (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) ∂Δ[d + 1]
    have hq : LiftsFrom (restrictFib (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) p) (N - 1) := by
      intro j hj
      rw [← hasLiftingProperty_restrictFib_swap, ← hasLiftingProperty_unionProd_iff]
      exact hasLiftingProperty_prism p (hp (j + 1) (by omega))
    have hδ : ∀ {n : SimplexCategoryᵒᵖ} (z : (Δ[d + 1] : SSet.{u}).obj n),
        (∀ a, SSet.stdSimplex.asOrderHom z a ≠ 0) →
          z ∈ (SSet.Subcomplex.range (SSet.stdSimplex.δ (0 : Fin (d + 2)))).obj n := by
      intro n z hz
      refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun a => (SSet.stdSimplex.asOrderHom z a).pred (hz a), fun a a' h =>
          Fin.pred_le_pred_iff.2 ((SSet.stdSimplex.asOrderHom z).monotone h)⟩), ?_⟩
      apply SSet.stdSimplex.objEquiv.injective
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
      exact Fin.succ_pred _ (hz a)
    have hsucc : ∀ {n : SimplexCategoryᵒᵖ} (z : (Δ[d] : SSet.{u}).obj n) (a),
        SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (0 : Fin (d + 2))).app n z) a =
          (SSet.stdSimplex.asOrderHom z a).succ := fun z a => rfl
    have hT : U = U₀ ⊔ SSet.Subcomplex.range
        ((Δ[m] : SSet.{u}) ◁ SSet.stdSimplex.δ (0 : Fin (d + 2))) := by
      ext n x
      refine (SSet.Subcomplex.mem_unionProd_iff _ _ x).trans
        (Iff.trans ?_ (or_congr (SSet.Subcomplex.mem_unionProd_iff _ _ x).symm Iff.rfl))
      constructor
      · rintro (h2 | h1)
        · by_cases hz : ∀ a, SSet.stdSimplex.asOrderHom x.2 a ≠ 0
          · obtain ⟨t, ht⟩ := hδ x.2 hz
            exact Or.inr ⟨(x.1, t), Prod.ext rfl ht⟩
          · push Not at hz
            obtain ⟨a, ha⟩ := hz
            refine Or.inl (Or.inl ?_)
            change _ ∈ (Λ[d + 1, (0 : Fin (d + 2))] : (Δ[d + 1] : SSet.{u}).Subcomplex).obj n
            rw [SSet.mem_horn_iff]
            intro hu
            refine h2 fun b => ?_
            rcases (Set.eq_univ_iff_forall.1 hu b) with hb | hb
            · exact hb
            · exact ⟨a, ha.trans (Set.mem_singleton_iff.1 hb).symm⟩
        · exact Or.inl (Or.inr h1)
      · rintro ((h2 | h1) | ⟨t, rfl⟩)
        · exact Or.inl fun hs => (SSet.mem_horn_iff _ _).1 h2
            (Set.eq_univ_iff_forall.2 fun b => Or.inl (hs b))
        · exact Or.inr h1
        · refine Or.inl fun hs => ?_
          obtain ⟨a, ha⟩ := hs 0
          exact Fin.succ_ne_zero _ ((hsucc t.2 a).symm.trans ha)
    have : Mono ((Δ[m] : SSet.{u}) ◁ SSet.stdSimplex.δ (0 : Fin (d + 2))) := by
      refine ⟨fun f g h => ?_⟩
      apply CartesianMonoidalCategory.hom_ext
      · simpa using congrArg (· ≫ fst _ _) h
      · have := congrArg (· ≫ snd _ _) h
        simp only [Category.assoc, whiskerLeft_snd] at this
        exact (cancel_mono (SSet.stdSimplex.δ (0 : Fin (d + 2)))).1
          (by simpa only [Category.assoc] using this)
    have hA : U₀.preimage ((Δ[m] : SSet.{u}) ◁ SSet.stdSimplex.δ (0 : Fin (d + 2))) =
        SSet.Subcomplex.unionProd (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) ∂Δ[d] := by
      ext n x
      refine (SSet.Subcomplex.mem_unionProd_iff _ _ _).trans
        (Iff.trans ?_ (SSet.Subcomplex.mem_unionProd_iff _ _ x).symm)
      refine or_congr ?_ Iff.rfl
      refine (SSet.mem_horn_iff _ _).trans ?_
      change _ ↔ ¬ Function.Surjective (SSet.stdSimplex.asOrderHom x.2)
      rw [ne_eq, Set.eq_univ_iff_forall, not_iff_not]
      constructor
      · intro h b
        rcases h b.succ with ⟨a, ha⟩ | hb
        · exact ⟨a, Fin.succ_injective _ ((hsucc x.2 a).symm.trans ha)⟩
        · exact absurd (Set.mem_singleton_iff.1 hb) (Fin.succ_ne_zero b)
      · intro h b
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
        · exact Or.inr rfl
        · obtain ⟨a, ha⟩ := h b
          exact Or.inl ⟨a, (hsucc x.2 a).trans (congrArg Fin.succ ha)⟩
    have hle : U₀ ≤ U := hT ▸ le_sup_left
    refine hasLiftingProperty_of_comp_of_interval (SSet.Subcomplex.homOfLE hle) U.ι p ?_ ?_
    · exact (SSet.anodyneExtensions_unionProd_ι _ L (SSet.anodyneExtensions.horn_ι 0)) p
        ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
    · exact hasLiftingProperty_homOfLE_attach _ hT hA _ (ih _ hq m (by omega)) hle

/-- The inclusion of a subcomplex lifts against a map when every boundary inclusion of the
dimension of a nondegenerate simplex outside it does. -/
theorem hasLiftingProperty_subcomplex_of_cells {X : SSet.{u}} (L : X.Subcomplex) (p : E ⟶ B)
    (h : ∀ (n : ℕ) (x : X.nonDegenerate n), x.1 ∉ L.obj _ →
      HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p) :
    HasLiftingProperty L.ι p := by
  let I : MorphismProperty SSet.{u} := fun _ _ f => HasLiftingProperty f p
  have hmem : I.rlp p := fun _ _ i hi => hi
  refine MorphismProperty.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp.{u}
    I ℕ L.ι ⟨(SSet.relativeCellComplexOfMono L.ι).transfiniteCompositionOfShape' fun s => ?_⟩
    p hmem
  refine h s.j ⟨s.k.simplex, s.k.nonDegenerate⟩ fun hx => s.k.notMem ⟨⟨_, hx⟩, rfl⟩

/-- Restriction to a subcomplex with all missing nondegenerate simplices of dimension at least
`d` lowers by `d` the dimension from which boundaries lift. -/
theorem LiftsFrom.restrictFib {p : E ⟶ B} [Fibration p] {N : ℕ} (hp : LiftsFrom p N)
    {X : SSet.{u}} (L : X.Subcomplex) (d : ℕ)
    (hL : ∀ (n : ℕ) (x : X.nonDegenerate n), x.1 ∉ L.obj _ → d ≤ n) :
    LiftsFrom (FusionFieldTheory.restrictFib L p) (N - d) := by
  intro m hm
  rw [← hasLiftingProperty_restrictFib_swap]
  refine hasLiftingProperty_subcomplex_of_cells L _ fun n x hx => ?_
  rw [← hasLiftingProperty_unionProd_iff]
  have := hL n x hx
  exact hp.hasLiftingProperty_unionProd n p m (by omega)

end FusionFieldTheory
